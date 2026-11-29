import hashlib
import subprocess
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path
from unittest.mock import Mock, patch

from merge_proofs import PrivateProof, SkipMerge, TRUST_FILES, private_batch
from proof_git import ProofGit


class ProofGitTests(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.base = root / "base"
        (self.base / "lean").mkdir(parents=True)
        for name in TRUST_FILES:
            (self.base / "lean" / name).write_text("pinned")
        self.remote = root / "remote.git"
        subprocess.run(["git", "init", "-q", "--bare", "-b", "main", self.remote], check=True)
        self.git("add", "lean")
        self.git("commit", "-qm", "Initial")
        self.start = self.git("rev-parse", "main").decode().strip()
        self.app = Mock()
        self.repo = ProofGit(root / "cache.git", root / "index", self.app)
        self.repo.url = self.remote.as_uri()

    def git(self, *args):
        return subprocess.check_output(["git", "--git-dir", self.remote, "--work-tree", self.base,
                                        "-c", "user.name=Test", "-c", "user.email=test@example.org", *args])

    def proof(self, number):
        content = f"-- Verified proof {number}\n".encode()
        return PrivateProof(f"lean/Conjectures/Proof{number}.lean", {}, hashlib.sha256(content).hexdigest(),
                            content, f"author{number}", f"{number}@example.org", f"Run {number}")

    def test_warm_fetch_retries_timeout_then_uses_fetched_revision(self):
        self.repo.fetch()
        real_git = self.repo.git
        deadlines = []

        def git(*args, **kwargs):
            if args[0] == "fetch":
                deadlines.append(kwargs["deadline"])
                if len(deadlines) == 1:
                    return subprocess.CompletedProcess(args, 124, b"", b"")
            return real_git(*args, **kwargs)

        with patch.object(self.repo, "git", side_effect=git), patch("proof_git.time.sleep") as sleep:
            self.assertEqual(self.repo.fetch(), self.start)
        self.assertEqual(deadlines, [15, 120])
        sleep.assert_called_once_with(1)

    def test_cold_fetch_retries_transient_errors_once(self):
        failure = subprocess.CompletedProcess(["git", "fetch"], 128, b"", b"fatal: Failed to connect to github.com")
        with patch.object(self.repo, "git", return_value=failure) as git, patch("proof_git.time.sleep") as sleep:
            with self.assertRaisesRegex(OSError, "failed twice"):
                self.repo.fetch()
        self.assertEqual([call.kwargs["deadline"] for call in git.call_args_list], [120, 120])
        sleep.assert_called_once_with(1)

    def test_fetch_does_not_retry_auth_error(self):
        failure = subprocess.CompletedProcess(["git", "fetch"], 128, b"", b"fatal: The requested URL returned error: 403")
        with patch.object(self.repo, "git", return_value=failure) as git, patch("proof_git.time.sleep") as sleep:
            with self.assertRaises(subprocess.CalledProcessError):
                self.repo.fetch()
        git.assert_called_once()
        sleep.assert_not_called()

    def test_sixteen_authored_commits_one_push_and_exact_bytes(self):
        uploads = [(n, self.proof(n)) for n in range(16)]
        with patch.object(self.repo, "push", wraps=self.repo.push) as push:
            results = private_batch(self.repo, self.app, uploads, self.base, False)
        push.assert_called_once()
        self.assertEqual(self.git("rev-list", "--count", self.start + "..main").strip(), b"16")
        for n, proof in uploads:
            revision, path, content = results[n]
            self.assertEqual(self.git("show", f"{revision}:{path}"), content)
            self.assertEqual(self.git("log", "-1", "--format=%an", revision).decode().strip(), proof.author)

    def test_duplicates_share_commit_and_conflicting_source_is_skipped_after_push(self):
        proof = self.proof(1)
        conflict = replace(self.proof(2), path=proof.path)
        result = private_batch(self.repo, self.app, [(1, proof), (2, proof), (3, conflict)], self.base, False)
        self.assertEqual(result[1], result[2])
        self.assertIsInstance(result[3], SkipMerge)
        self.assertEqual(self.git("rev-list", "--count", self.start + "..main").strip(), b"1")

    def test_racing_main_rebuilds_and_rechecks_dependencies(self):
        proof = self.proof(1)
        dependency = "Conjectures.Dependency"
        dep = self.base / "lean/Conjectures/Dependency.lean"
        dep.parent.mkdir()
        dep.write_bytes(b"old")
        self.git("add", "lean")
        self.git("commit", "-qm", "Dependency")
        dependent = replace(self.proof(2), hashes={dependency: hashlib.sha256(b"old").hexdigest()})
        real_push = self.repo.push
        pushes = []

        def race(candidate):
            if not pushes:
                dep.write_bytes(b"new")
                self.git("add", "lean")
                self.git("commit", "-qm", "Concurrent update")
                dep.write_bytes(b"old")  # Jenkins still has its original trusted snapshot
            pushes.append(candidate)
            real_push(candidate)

        with patch.object(self.repo, "push", side_effect=race):
            results = private_batch(self.repo, self.app, [(1, proof), (2, dependent)], self.base, False)
        self.assertEqual(len(pushes), 2)
        self.assertNotEqual(*pushes)
        self.assertEqual(self.git("rev-parse", "main").decode().strip(), results[1][0])
        self.assertEqual(self.git("show", "main:lean/Conjectures/Dependency.lean"), b"new")
        self.assertIsInstance(results[2], ValueError)
        self.assertFalse(self.git("ls-tree", "main", "--", dependent.path))

    def test_dry_run_leaves_remote_at_original_commit(self):
        with patch.object(self.repo, "push") as push:
            result = private_batch(self.repo, self.app, [(1, self.proof(1))], self.base, True)
        push.assert_not_called()
        self.assertIsNone(result[1][0])
        self.assertEqual(self.git("rev-parse", "main").decode().strip(), self.start)

import hashlib
import json
import os
import subprocess
import threading
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import assemble
import desk_verdict
import verify_proof
from verdict_manifest import module_path
from verify_proof import DependencyConflict


class AssemblyConflicts(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("GOLDBACH_TEST_LEAN"), "set GOLDBACH_TEST_LEAN to the pinned Lean executable")
    def test_native_lean_needs_the_derived_instance_inside_the_unique_namespace(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def lean(*args):
                return subprocess.run([os.environ["GOLDBACH_TEST_LEAN"], "-j1", *args], cwd=root,
                                      env={**os.environ, "LEAN_PATH": directory}, text=True,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30)

            def build(module, scoped):
                ns = module + "Tiles"
                source = f"namespace {ns}\nstructure TileOut where\n  x : Nat\n  y : Nat\n"
                if scoped:
                    source += f"  deriving DecidableEq\nend {ns}\n"
                else:
                    source += f"end {ns}\nderiving instance DecidableEq for {ns}.TileOut\n"
                (root / f"{module}.lean").write_text(source)
                lean("-o", f"{module}.olean", f"{module}.lean").check_returncode()

            def probe(*imports):
                path = root / "Probe.lean"
                path.write_text("".join(f"import {n}\n" for n in imports))
                return lean(str(path))

            build("Left", False)
            build("Right", False)
            for n in ("Left", "Right"):
                probe(n).check_returncode()
            for pair in (("Left", "Right"), ("Right", "Left")):
                result = probe(*pair)
                self.assertEqual(result.returncode, 1, result.stdout)
                conflict = verify_proof.dependency_conflict(result.stdout, "Probe.lean", pair, root=directory)
                self.assertIsNotNone(conflict, result.stdout)
            build("Right", True)
            for pair in (("Left", "Right"), ("Right", "Left")):
                probe(*pair).check_returncode()

    def test_peer_hints_only_on_positive_signed_authorization(self):
        replies = [({"authorized": True}, None),
                   ({"authorized": True, "cut_peers": [["Conjectures.Test.Left"]]}, [["Conjectures.Test.Left"]])]
        with tempfile.TemporaryDirectory() as directory:
            target = Path(directory) / "peers"
            for reply, expected in replies:
                with patch.object(desk_verdict, "signed_request", return_value=reply):
                    desk_verdict._post_authorize("https://desk.invalid", b"key", b"{}", peer_file=target)
                self.assertEqual(json.loads(target.read_text()) if target.exists() else None, expected)
            for invalid in ({"authorized": False}, {"authorized": True, "cut_peers": [["../untrusted"]]}):
                with patch.object(desk_verdict, "signed_request", return_value=invalid), self.assertRaises(RuntimeError):
                    desk_verdict._post_authorize("https://desk.invalid", b"key", b"{}", peer_file=target)

    def test_peer_check_uses_only_published_warm_artifacts_and_confirms_candidate_ownership(self):
        own, peer = "Conjectures.Test.Left", "Conjectures.Test.Right"
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            project = work / "lean"
            source = project / module_path(peer)
            source.parent.mkdir(parents=True)
            source.write_bytes(b"import Mathlib")
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            (work / "verified-imports.json").write_text(json.dumps({peer: digest}))
            (work / "cut-peers.json").write_text(json.dumps([[peer, "Conjectures.Test.Unpublished"]]))
            leaf = work / "compiled" / Path(module_path(own)).with_suffix(".olean")
            leaf.parent.mkdir(parents=True)
            leaf.touch()

            def guard(_base, stage, *_args, **_kwargs):
                self.assertEqual(json.loads((stage / "imports.json").read_bytes()), [peer])
                (stage / "outside-build-order.txt").write_text(peer)

            current = None
            probes = []

            def run(args, *, capture):
                self.assertTrue(capture)
                stage = Path(next(a for a in args if a.endswith("target=/peer-check,readonly")).split(",")[1][7:])
                probes.append((stage / "Probe.lean").read_text())
                return subprocess.CompletedProcess([], 1 if current else 0, current or "")

            def check():
                verify_proof.check_cut_peers(work, project, work, own, {own}, [], ["LEAN_PATH=/project"], run)

            with patch.object(verify_proof, "guard", side_effect=guard), patch.object(verify_proof.os, "chown"), \
                    patch.object(verify_proof.PinnedInputs, "read"), patch.object(verify_proof, "pinned_scopes", return_value={peer: []}), \
                    patch.object(verify_proof, "compiled_key", return_value="key"):
                check()
                self.assertEqual(probes, [])
                (work / "key.olean").touch()
                check()
                current = f"/peer-check/Probe.lean:1:0: error: import {peer} failed, environment already contains 'x' from {own}"
                with self.assertRaises(DependencyConflict):
                    check()
                current = current.replace(own, "Unrelated")
                check()
                self.assertEqual(probes, [f"import {own}\nimport {peer}\n"] * 3)

    def test_same_plan_backs_off_while_a_new_plan_proceeds_and_expiry_allows_retry(self):
        failed = {"parent": "P", "run": 1, "proof": {"sha256": "old"}}
        repaired = {**failed, "proof": {"sha256": "new"}}
        plans = [failed, None, failed, repaired, failed]
        replies = [{"plan": p, "cursor": ["p", i]} for i, p in enumerate(plans)]
        conflict = DependencyConflict("Conjectures.Test.A", "Conjectures.Test.B", "shared")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            secret = root / "secret"
            secret.write_bytes(b"test")
            with patch.object(assemble, "signed_request", side_effect=[*replies, StopIteration]), \
                    patch.object(assemble, "signed_post") as post, \
                    patch.object(assemble, "assemble", side_effect=[conflict, {"ok": 1}, conflict]) as build, \
                    patch.object(assemble.time, "sleep"), \
                    patch.object(assemble.time, "monotonic", side_effect=[0, 50, 51, 3700]), \
                    self.assertLogs(level="ERROR") as logs, self.assertRaises(StopIteration):
                assemble.poll(threading.Semaphore(1), root, root, "https://desk.invalid", secret)
        self.assertEqual([call.args[0] for call in build.call_args_list], [failed, repaired, failed])
        self.assertEqual(len(logs.output), 2)
        post.assert_called_once()

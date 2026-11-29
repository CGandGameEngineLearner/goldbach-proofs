"""Build one-file proof commits in a bare cache and fast-forward main once."""

import base64
import logging
import os
import re
import subprocess
import time
from pathlib import Path

from github_revision import REPO, SHA


class MainMoved(ValueError):
    pass


class ProofGit:
    url = "https://github.com/" + REPO.removeprefix("/repos/") + ".git"

    def __init__(self, cache, index, app):
        self.cache = Path(cache)
        self.app = app
        self.env = {**os.environ, "GIT_INDEX_FILE": str(index), "GIT_TERMINAL_PROMPT": "0",
                    "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1",
                    "GIT_COMMITTER_NAME": "Goldbach CI", "GIT_COMMITTER_EMAIL": "goldbach-ci@users.noreply.github.com"}
        self.cache.mkdir(mode=0o700, parents=True, exist_ok=True)
        self.git("init", "--bare", "--quiet")

    def git(self, *args, data=None, env=None, remote=False, check=True, deadline=None):
        variables = self.env | (env or {})
        if remote and self.url.startswith("https://"):
            value = base64.b64encode(("x-access-token:" + self.app.installation_token()).encode()).decode()
            variables.update(GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="http.https://github.com/.extraHeader",
                             GIT_CONFIG_VALUE_0="Authorization: Basic " + value)
        command = ["git", "-c", "core.hooksPath=" + os.devnull, "-c", "credential.helper=",
                   "--literal-pathspecs", *args]
        if deadline is not None:
            # GNU timeout signals Git and its transport helpers together before we reuse the cache.
            command = ["timeout", "--kill-after=2", str(deadline), *command]
        return subprocess.run(command, cwd=self.cache, env=variables, input=data, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, timeout=deadline + 5 if deadline is not None else 120,
                              check=check)

    def fetch(self):
        first_deadline = 15 if (self.cache / "shallow").is_file() else 120
        for attempt, deadline in enumerate((first_deadline, 120), start=1):
            result = self.git("fetch", "--quiet", "--no-tags", "--depth=1", self.url,
                              "+refs/heads/main:refs/heads/upstream", remote=True, check=False,
                              deadline=deadline, env={"LC_ALL": "C"})
            if result.returncode == 0:
                if attempt == 2:
                    logging.info("Git fetch of main recovered on retry")
                break
            if result.returncode == 124:
                reason = f"timed out after {deadline}s"
            elif re.search(rb"could not resolve host|failed to connect to|timed out|connection reset|"
                           rb"early eof|tls connection was non-properly terminated|empty reply from server|"
                           rb"curl (?:18|28|52|55|56|92)\b|returned error: (?:500|502|503|504)\b",
                           result.stderr.lower()):
                reason = "temporary network or HTTP error"
            else:
                result.check_returncode()
            if attempt == 2:
                raise OSError(f"Git fetch of main failed twice ({reason})")
            logging.warning("Git fetch of main failed (%s); retrying in 1s", reason)
            time.sleep(1)
        revision = self.git("rev-parse", "refs/heads/upstream").stdout.decode().strip()
        self.git("read-tree", revision)
        return revision

    def entries(self, revision, paths):
        wanted = set(paths)
        for path in paths:
            wanted.update(str(parent) for parent in Path(path).parents)
        result = self.git("ls-tree", "-rtz", revision, "--", "lean")
        entries = {}
        for line in result.stdout.split(b"\0"):
            if line:
                info, path = line.split(b"\t", 1)
                name = os.fsdecode(path)
                if name not in wanted:
                    continue
                mode, kind, sha = info.decode().split()
                entries[name] = {"mode": mode, "type": kind, "sha": sha}
        return entries

    def append(self, parent, path, content, expected_blob, message, author, email):
        blob = self.git("hash-object", "-w", "--stdin", data=content).stdout.decode().strip()
        if blob != expected_blob:
            raise OSError("Git did not preserve the verified bytes")
        self.git("update-index", "--add", "--cacheinfo", f"100644,{blob},{path}")
        tree = self.git("write-tree").stdout.decode().strip()
        sha = self.git("commit-tree", tree, "-p", parent, "-F", "-", data=message.encode(),
                       env={"GIT_AUTHOR_NAME": author, "GIT_AUTHOR_EMAIL": email}).stdout.decode().strip()
        change = self.git("diff-tree", "--no-commit-id", "--name-status", "-r", parent, sha).stdout
        if not SHA.fullmatch(sha) or change != f"A\t{path}\n".encode():
            raise OSError("Proof commit must add exactly its verified file")
        return sha

    def push(self, revision):
        result = self.git("push", "--porcelain", self.url, revision + ":refs/heads/main", remote=True, check=False)
        if result.returncode:
            if b"[rejected]" in result.stdout and (b"fetch first" in result.stdout or b"non-fast-forward" in result.stdout):
                raise MainMoved("main advanced before the proof batch was pushed")
            raise OSError("Git push failed; the next attempt will reconcile against main")

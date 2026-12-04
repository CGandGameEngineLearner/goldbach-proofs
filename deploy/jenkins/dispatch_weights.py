"""Scheduling hints. The runner independently charges the actual guarded closure."""

import json
import logging
import os
import re
import subprocess
from pathlib import Path

import submission_queue


def update(db, database, first_job, batch=64):
    base = Path(os.environ.get("GOLDBACH_TRUSTED_BASE", "/opt/goldbach-ci/proof-bases/current")).resolve()
    if not (base / ".github/scripts/outside-guard.mjs").is_file():
        return
    bundles = Path(os.environ.get("GOLDBACH_SUBMISSIONS_DIR", Path(database).resolve().with_name("submissions")))
    rows = db.execute("""SELECT j.id,j.sha FROM ci_jobs j
        LEFT JOIN jenkins_dispatches d ON d.job_id=j.id
        WHERE j.kind='authoritative' AND j.pr=0 AND j.id>=? AND d.result IS NULL
        AND NOT EXISTS (SELECT 1 FROM proof_weights w WHERE w.job_id=j.id AND w.snapshot=?)
        ORDER BY j.id LIMIT ?""", (first_job, str(base), batch)).fetchall()
    roots = {}
    tickets = []
    for job, head in rows:
        roots[str(job)] = None
        if not re.fullmatch(r"[0-9a-f]{40}", head):
            continue
        try:
            folder = bundles / head
            ticket = json.loads((folder / "ticket.json").read_bytes())
            if not isinstance(ticket, dict):
                continue
            tickets.append((head, ticket))
            source = folder / "proof.lean"
            if source.is_symlink() or not source.is_file() or source.stat().st_size > 2 * 1024**2:
                continue
            imports = set(ticket["imports"])
            for line in source.read_bytes().splitlines():
                if not line.strip():
                    continue
                match = re.fullmatch(rb"import ([A-Za-z][A-Za-z0-9_.]*)[ \t]*", line)
                if not match:
                    break
                imports.add(match[1].decode("ascii"))
            roots[str(job)] = sorted(imports)
        except (OSError, TypeError, ValueError, KeyError):
            continue
    with db:
        # Rebuild identities for pre-upgrade uploads without holding the intake
        # write lock while reading proof files.
        for head, ticket in tickets:
            submission_queue.remember(db, head, ticket)
    if not roots:
        return
    script = Path(__file__).with_name("dispatch-weights.mjs").resolve()
    try:
        result = subprocess.run(["docker", "run", "--rm", "-i", "--pull", "never", "--runtime", "runc",
            "--network", "none", "--read-only", "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
            "--memory", "512m", "--cpus", "1", "--mount", f"type=bind,source={base},target=/base,readonly",
            "--mount", f"type=bind,source={script},target=/weights.mjs,readonly", "--entrypoint", "node",
            "goldbach-site-agent:site-check", "/weights.mjs"], input=json.dumps(roots), capture_output=True,
            text=True, timeout=60, check=True)
        weights = json.loads(result.stdout)
        if set(weights) != set(roots) or any(type(n) is not int or n not in (1, 3) for n in weights.values()):
            raise ValueError("Invalid dispatch weights")
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        logging.warning("Dispatch weight hints unavailable (%s); using guarded admission", type(exc).__name__)
        return
    with db:
        db.executemany("INSERT OR REPLACE INTO proof_weights VALUES(?,?,?)",
                       [(int(k), str(base), n) for k, n in weights.items()])

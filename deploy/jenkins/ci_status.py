"""Sample aggregate CI metrics, optionally delivering them to the public website."""

import argparse
import json
import sqlite3
import sys
import time
from contextlib import closing
from http.client import HTTPException
from pathlib import Path

from desk_outbox import ACTIVE_HEARTBEAT_TTL
from desk_verdict import signed_post
from jenkins_client import Jenkins

# In a checkout presence.py is in deploy/. On the CI host it is installed beside this script.
sys.path.append(str(Path(__file__).resolve().parent.parent))
from presence import host_load


def proof_counts(db, now, first_formal, first_production):
    db.execute("BEGIN")
    # These tables are created on first use. Empty temporary tables cover a new installation.
    tables = {name for name, in db.execute("SELECT name FROM sqlite_master WHERE type='table'")}
    for name, columns in (("active_formal_jobs", "job_id, heartbeat_at"),
                          ("desk_outbox", "run, attempt, delivered, payload"),
                          ("proof_merges", "job_id, state"), ("proof_refusals", "job_id")):
        if name not in tables:
            db.execute(f"CREATE TEMP TABLE {name} ({columns})")
    waiting, running = db.execute("""
        SELECT count(*) - count(a.job_id), count(a.job_id)
        FROM ci_jobs j LEFT JOIN jenkins_dispatches d ON d.job_id=j.id
        LEFT JOIN active_formal_jobs a ON a.job_id=j.id AND a.heartbeat_at>?
        LEFT JOIN desk_runs r ON r.job_id=j.id
        LEFT JOIN desk_outbox o ON o.run=r.run_id AND o.attempt=1
        LEFT JOIN proof_refusals f ON f.job_id=j.id
        WHERE j.kind='authoritative' AND j.id>=? AND d.result IS NULL
          AND o.run IS NULL AND f.job_id IS NULL
        """, (now - ACTIVE_HEARTBEAT_TTL, first_formal)).fetchone()
    # Same publication gate as merge_proofs. Include retries still in backoff.
    pending, retrying = db.execute("""
        SELECT count(*), count(m.job_id)
        FROM ci_jobs j JOIN jenkins_dispatches d ON d.job_id=j.id AND d.result='SUCCESS'
        LEFT JOIN proof_merges m ON m.job_id=j.id
        JOIN desk_runs r ON r.job_id=j.id
        JOIN desk_outbox o ON o.run=r.run_id AND o.attempt=1 AND o.delivered=1
        WHERE j.kind='authoritative' AND j.pr>=0 AND j.id>=?
          AND (m.job_id IS NULL OR m.state='retry') AND json_extract(o.payload,'$.verdict')='ACCEPTED'
        """, (first_production,)).fetchone()
    return dict(waiting=waiting, running=running, pending=pending, retrying=retrying)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--database", type=Path, required=True)
    parser.add_argument("--jenkins-credential", type=Path, required=True)
    parser.add_argument("--first-formal-job", type=int, required=True)
    parser.add_argument("--first-production-job", type=int, required=True)
    parser.add_argument("--report-url")
    parser.add_argument("--secret-file", type=Path)
    args = parser.parse_args()
    if bool(args.report_url) != bool(args.secret_file):
        parser.error("--report-url and --secret-file must be supplied together")
    client = Jenkins("http://127.0.0.1:18080", "goldbach-admin", args.jenkins_credential.read_text().strip())
    try:
        queue = len(client.get("/queue/api/json?tree=items[id]")["items"])
    except (OSError, HTTPException, ValueError, KeyError):
        print("Jenkins queue unavailable", file=sys.stderr)
        queue = None
    sample = host_load()
    with closing(sqlite3.connect(args.database.resolve().as_uri() + "?mode=ro", uri=True, timeout=3)) as db:
        now = int(time.time())
        sample.update(proof_counts(db, now, args.first_formal_job, args.first_production_job))
    sample.update(sampled_at=now, jenkins_queue=queue)
    payload = json.dumps(sample).encode()
    if args.report_url:
        signed_post(args.report_url, args.secret_file.read_bytes().strip(), payload, {"status": "stored"})
    else:
        print(payload.decode())


if __name__ == "__main__":
    main()

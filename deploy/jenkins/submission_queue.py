"""Durable identity and neutral dispositions for private CI submissions."""

import json
import logging
import re


class SubmissionSkipped(Exception):
    """The desk or a later eligible upload retired this job without a Lean verdict."""


def initialize(db):
    db.execute("""CREATE TABLE IF NOT EXISTS submission_revisions (
        head TEXT PRIMARY KEY, seq INTEGER NOT NULL, uid INTEGER NOT NULL, desk TEXT NOT NULL,
        gap TEXT NOT NULL, version TEXT NOT NULL, qualified INTEGER NOT NULL DEFAULT 0)""")
    db.execute("""CREATE INDEX IF NOT EXISTS revision_group
        ON submission_revisions(uid,desk,gap,version,seq)""")
    db.execute("""CREATE TABLE IF NOT EXISTS proof_skips (
        job_id INTEGER PRIMARY KEY, reason TEXT NOT NULL, replacement TEXT,
        delivered INTEGER NOT NULL DEFAULT 0, retry_at INTEGER NOT NULL DEFAULT 0)""")
    db.execute("""CREATE TABLE IF NOT EXISTS proof_weights (
        job_id INTEGER PRIMARY KEY, snapshot TEXT NOT NULL, units INTEGER NOT NULL CHECK(units IN (1,3)))""")
    db.execute("CREATE TABLE IF NOT EXISTS proof_dispatch_wait(job_id INTEGER PRIMARY KEY, since INTEGER NOT NULL)")
    db.execute("CREATE TABLE IF NOT EXISTS revision_probes(job_id INTEGER PRIMARY KEY, retry_at INTEGER NOT NULL)")


def exists(db, table):
    return db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name=?", (table,)).fetchone() is not None


def remember(db, head, ticket):
    uid = ticket.get("github_uid")
    version = ticket.get("statement_sha256", "")
    if type(uid) is not int or uid < 1 or not isinstance(version, str) or not re.fullmatch(r"[0-9a-f]{64}", version):
        return
    db.execute("""INSERT OR IGNORE INTO submission_revisions(head,seq,uid,desk,gap,version)
        SELECT submission,seq,?,?,gap,? FROM reward_intake WHERE submission=?""",
        (uid, ticket.get("problem") or "goldbach", version, head))


def skipped(db, job):
    if exists(db, "proof_skips"):
        return db.execute("SELECT reason FROM proof_skips WHERE job_id=?", (job,)).fetchone()
    return None


def pending_replacement(db, active, now):
    """One queued replacement to guard even if all Jenkins executors are occupied."""
    if not active:
        return None
    slots = ",".join("?" for _ in active)
    with db:
        if not db.in_transaction:
            db.execute("BEGIN IMMEDIATE")
        row = db.execute(f"""SELECT i.job_id,n.head FROM submission_revisions old
            JOIN submission_revisions n ON n.uid=old.uid AND n.desk=old.desk AND n.gap=old.gap
                AND n.version=old.version AND n.seq>old.seq
            JOIN reward_intake i ON i.submission=n.head
            LEFT JOIN revision_probes p ON p.job_id=i.job_id
            LEFT JOIN jenkins_dispatches d ON d.job_id=i.job_id
            WHERE old.head IN ({slots}) AND n.head NOT IN ({slots}) AND n.qualified=0
                AND d.result IS NULL AND COALESCE(p.retry_at,0)<=?
                AND NOT EXISTS (SELECT 1 FROM proof_skips k WHERE k.job_id=i.job_id)
            ORDER BY n.seq DESC LIMIT 1""", (*active, *active, now)).fetchone()
        if row:
            db.execute("INSERT OR REPLACE INTO revision_probes VALUES(?,?)", (row[0], now + 60))
    return row


def qualify(db, job, head, ticket):
    """Compare CI receipt order, independent of dispatch, retries or KProof priority."""
    with db:
        if not db.in_transaction:
            db.execute("BEGIN IMMEDIATE")
        initialize(db)
        if not exists(db, "reward_intake"):
            return []
        remember(db, head, ticket)
        db.execute("UPDATE submission_revisions SET qualified=1 WHERE head=?", (head,))
        db.execute("DELETE FROM revision_probes WHERE job_id=?", (job,))
        group = db.execute("SELECT uid,desk,gap,version FROM submission_revisions WHERE head=?", (head,)).fetchone()
        if not group:
            return []
        winner, seq = db.execute("""SELECT head,seq FROM submission_revisions
            WHERE uid=? AND desk=? AND gap=? AND version=? AND qualified=1
            ORDER BY seq DESC LIMIT 1""", tuple(group)).fetchone()
        unfinished = ""
        if exists(db, "proof_refusals"):
            unfinished += " AND NOT EXISTS (SELECT 1 FROM proof_refusals f WHERE f.job_id=j.id)"
        if exists(db, "jenkins_dispatches"):
            unfinished += " AND NOT EXISTS (SELECT 1 FROM jenkins_dispatches d WHERE d.job_id=j.id AND d.result IS NOT NULL)"
        older = db.execute(f"""SELECT j.id,s.head FROM submission_revisions s JOIN ci_jobs j ON j.sha=s.head
            WHERE s.uid=? AND s.desk=? AND s.gap=? AND s.version=? AND s.seq<?
            AND j.pr=0 AND j.kind='authoritative'
            AND NOT EXISTS (SELECT 1 FROM proof_skips k WHERE k.job_id=j.id)
            AND NOT EXISTS (SELECT 1 FROM desk_runs r JOIN desk_outbox o ON o.run=r.run_id AND o.attempt=1
                            WHERE r.job_id=j.id) {unfinished}""", (*group, seq)).fetchall()
        db.executemany("""INSERT OR IGNORE INTO proof_skips(job_id,reason,replacement)
            VALUES (?,'newer_submission',?)""", [(i, winner) for i, _ in older])
    return [h for _, h in older]


def upload_receipt(db, submission):
    row = db.execute("""SELECT j.id,j.trigger,r.run_id FROM reward_intake i JOIN ci_jobs j ON j.id=i.job_id
        LEFT JOIN desk_runs r ON r.job_id=j.id WHERE i.submission=?""", (submission,)).fetchone()
    if row is None:
        return None
    job, trigger, run = row
    retry = db.execute("""SELECT j.id,r.run_id FROM ci_jobs j LEFT JOIN desk_runs r ON r.job_id=j.id
        WHERE j.kind='authoritative' AND j.sha=? AND j.pr=0 AND j.trigger LIKE ?
        ORDER BY j.id DESC LIMIT 1""", (submission, f"bundle:slow:{submission}:retry:%")).fetchone()
    attempt = job
    if retry is not None:
        attempt, run = retry
    state = "checking" if run else "queued"
    if run and exists(db, "jenkins_dispatches") and not db.execute(
            "SELECT 1 FROM jenkins_dispatches WHERE job_id=?", (attempt,)).fetchone():
        state = "queued"
    if skipped(db, attempt):
        state = "superseded"
    elif run and exists(db, "desk_outbox"):
        verdict = db.execute("SELECT payload FROM desk_outbox WHERE run=? AND attempt=1", (run,)).fetchone()
        if verdict:
            state = json.loads(verdict[0])["verdict"].lower()
    if state in ("queued", "checking") and exists(db, "proof_refusals") and db.execute(
            "SELECT 1 FROM proof_refusals WHERE job_id=?", (attempt,)).fetchone():
        state = "refused"
    return {"accepted": True, "submission_id": submission, "job_id": job, "run_id": run,
            "state": state, "fast_track": trigger.startswith("bundle:fast:"),
            **({"attempt_job_id": attempt} if retry is not None else {})}


def deliver_skips(db, post):
    if not exists(db, "proof_skips"):
        return
    rows = db.execute("""SELECT k.job_id,j.sha,k.replacement,s.gap,s.seq,n.seq FROM proof_skips k
        JOIN ci_jobs j ON j.id=k.job_id JOIN submission_revisions s ON s.head=j.sha
        JOIN submission_revisions n ON n.head=k.replacement
        WHERE k.reason='newer_submission' AND k.delivered=0 AND k.retry_at<=unixepoch()
        ORDER BY k.retry_at,k.job_id LIMIT 64""").fetchall()
    for job, old, new, gap, old_seq, new_seq in rows:
        try:
            reply = post("submission-superseded", {"gap": gap, "submission": old, "replacement": new,
                         "submission_seq": old_seq, "replacement_seq": new_seq})
            if reply != {"stored": True}:
                raise ValueError("Desk did not acknowledge the superseded upload")
        except (OSError, RuntimeError, ValueError) as exc:
            logging.warning("Supersession receipt for job %s deferred (%s)", job, type(exc).__name__)
            with db:
                db.execute("UPDATE proof_skips SET retry_at=unixepoch()+60 WHERE job_id=?", (job,))
            continue
        with db:
            db.execute("UPDATE proof_skips SET delivered=1 WHERE job_id=?", (job,))

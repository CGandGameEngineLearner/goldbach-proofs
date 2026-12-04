"""Persist Jenkins dispatches and collect results for queued CI tasks."""

import logging
import os
import time
from urllib.error import HTTPError, URLError

import submission_queue
from source_admission import CAPACITY, GRH_UNITS

# Jenkins confirms an enqueue with a queue item and then a build. A dispatch that never
# reaches either would hold its slot forever, so an unconfirmed dispatch expires after this.
UNCONFIRMED_TTL = 8 * 3600


def initialize(db):
    submission_queue.initialize(db)
    db.execute("""CREATE TABLE IF NOT EXISTS jenkins_dispatches (
        job_id INTEGER PRIMARY KEY, jenkins_job TEXT NOT NULL,
        queue_id INTEGER, build_number INTEGER, result TEXT
    )""")
    db.execute("""CREATE TABLE IF NOT EXISTS jenkins_dispatch_times (
        job_id INTEGER PRIMARY KEY, dispatched_at INTEGER NOT NULL
    )""")


FAST_TRACK_RESERVE = 1  # one Jenkins executor for early authorization/KProof, outside the source budget
TOTAL_AUTHORITATIVE_SLOTS = CAPACITY + FAST_TRACK_RESERVE
MAX_SLOW_AUTHORITATIVE_INFLIGHT = TOTAL_AUTHORITATIVE_SLOTS - FAST_TRACK_RESERVE
# Temporary slots that only pull request checks may use, to drain a backlog. Unset or 0
# keeps the normal schedule, so removing the override closes them again.
PR_BACKLOG_SLOTS = max(0, int(os.environ.get("GOLDBACH_PR_BACKLOG_SLOTS", "0")))


def slow_authoritative_cap(fast_inflight):
    """Leave an executor for early KProof even when twelve light source jobs are running."""
    return min(MAX_SLOW_AUTHORITATIVE_INFLIGHT, max(0, TOTAL_AUTHORITATIVE_SLOTS - fast_inflight))


def fast_authoritative_cap(slow_inflight):
    """Fast jobs use their reserved slots first and only then borrow idle slow slots."""
    return max(0, TOTAL_AUTHORITATIVE_SLOTS - slow_inflight)


def pr_backlog_cap(fast_inflight, slow_inflight):
    """Pull request checks may also use the temporary backlog slots; private bundles may not."""
    return min(MAX_SLOW_AUTHORITATIVE_INFLIGHT + PR_BACKLOG_SLOTS,
               max(0, TOTAL_AUTHORITATIVE_SLOTS + PR_BACKLOG_SLOTS - fast_inflight))


def is_fast_bundle(pr, trigger):
    return pr == 0 and isinstance(trigger, str) and trigger.startswith("bundle:fast:")


def dispatch(db, client, job_names, prepare=None, *, first_job_id=1):
    """Dispatch configured jobs. An ambiguous enqueue requires reconciliation."""
    fast_inflight, slow_inflight = db.execute("""
        SELECT
            COALESCE(SUM(CASE WHEN j.pr = 0 AND j.trigger LIKE 'bundle:fast:%' THEN 1 ELSE 0 END), 0),
            COALESCE(SUM(CASE WHEN NOT (j.pr = 0 AND j.trigger LIKE 'bundle:fast:%') THEN 1 ELSE 0 END), 0)
        FROM jenkins_dispatches d
        JOIN ci_jobs j ON j.id = d.job_id
        WHERE d.result IS NULL AND j.kind = 'authoritative'
    """).fetchone()
    rows = db.execute("""SELECT id,kind,sha,pr,trigger FROM ci_jobs j
                         WHERE j.id>=? AND NOT EXISTS (
                             SELECT 1 FROM jenkins_dispatches d WHERE d.job_id=j.id)
                         ORDER BY
                             CASE
                                 WHEN j.kind = 'authoritative' AND j.pr = 0 AND j.trigger LIKE 'bundle:fast:%' THEN 2
                                 WHEN j.kind = 'authoritative' AND j.pr = 0 THEN 1
                                 ELSE 0
                             END DESC,
                             j.id""",
                      (first_job_id,)).fetchall()
    snapshot = os.path.realpath(os.environ.get("GOLDBACH_TRUSTED_BASE", "/opt/goldbach-ci/proof-bases/current"))
    weights = dict(db.execute("""SELECT w.job_id,w.units FROM proof_weights w
        LEFT JOIN jenkins_dispatches d ON d.job_id=w.job_id WHERE d.result IS NULL AND w.snapshot=?""", (snapshot,)))
    active = [j for j, in db.execute("""SELECT d.job_id FROM jenkins_dispatches d JOIN ci_jobs j ON j.id=d.job_id
                                     WHERE j.kind='authoritative' AND d.result IS NULL""")]
    used = sum(weights.get(j, GRH_UNITS) for j in active)
    probing = any(j not in weights for j in active)
    # A newly uploaded revision must reach the desk even while its author's old proof runs.
    replacements = {h for h, in db.execute("""SELECT n.head FROM submission_revisions n
        JOIN ci_jobs j ON j.sha=n.head AND j.pr=0 AND j.kind='authoritative'
        WHERE j.id>=? AND NOT EXISTS (SELECT 1 FROM jenkins_dispatches d WHERE d.job_id=j.id)
        AND EXISTS (SELECT 1 FROM submission_revisions s JOIN ci_jobs o ON o.sha=s.head AND o.pr=0
            LEFT JOIN jenkins_dispatches d ON d.job_id=o.id
            WHERE s.uid=n.uid AND s.desk=n.desk AND s.gap=n.gap AND s.version=n.version
            AND s.seq<n.seq AND d.result IS NULL)
        AND NOT EXISTS (SELECT 1 FROM submission_revisions s JOIN ci_jobs newer ON newer.sha=s.head
            LEFT JOIN jenkins_dispatches d ON d.job_id=newer.id
            WHERE s.uid=n.uid AND s.desk=n.desk AND s.gap=n.gap AND s.version=n.version
            AND s.seq>n.seq AND newer.pr=0 AND newer.kind='authoritative' AND d.result IS NULL
            AND NOT EXISTS (SELECT 1 FROM proof_skips k WHERE k.job_id=newer.id))""", (first_job_id,))}
    rows.sort(key=lambda r: (not is_fast_bundle(r[3], r[4]), r[2] not in replacements))
    hold_for = None
    for job_id, kind, sha, pr, trigger in rows:
        name = job_names.get(kind + '-pr', job_names.get(kind)) if pr else job_names.get(kind)
        if name is None:
            continue
        is_fast_auth = kind == "authoritative" and is_fast_bundle(pr, trigger)
        is_slow_auth = kind == "authoritative" and not is_fast_auth
        is_pr_auth = is_slow_auth and pr > 0
        if kind == "authoritative" and submission_queue.skipped(db, job_id):
            with db:
                db.execute("DELETE FROM proof_dispatch_wait WHERE job_id=?", (job_id,))
                db.execute("INSERT OR IGNORE INTO jenkins_dispatches(job_id,jenkins_job,result) VALUES(?,?,'NOT_BUILT')",
                           (job_id, name))
            continue
        units = weights.get(job_id, GRH_UNITS)
        replacement = sha in replacements and fast_inflight + slow_inflight < TOTAL_AUTHORITATIVE_SLOTS
        if is_slow_auth and not replacement:
            if hold_for is not None:
                continue
            if used + units > CAPACITY:
                if job_id in weights or used >= CAPACITY or probing:
                    # Allow smaller jobs to pass briefly, then accumulate enough capacity.
                    with db:
                        db.execute("INSERT OR IGNORE INTO proof_dispatch_wait VALUES(?,unixepoch())", (job_id,))
                    since, = db.execute("SELECT since FROM proof_dispatch_wait WHERE job_id=?", (job_id,)).fetchone()
                    if time.time() - since >= 60:
                        hold_for = job_id
                    continue
        if is_fast_auth and fast_inflight >= fast_authoritative_cap(slow_inflight):
            continue
        if is_slow_auth and not replacement and not is_pr_auth and slow_inflight >= slow_authoritative_cap(fast_inflight):
            continue
        if is_pr_auth and slow_inflight >= pr_backlog_cap(fast_inflight, slow_inflight):
            continue
        if prepare is not None and prepare(job_id, kind, sha, pr, name) is False:
            continue
        with db:
            claimed = db.execute(
                "INSERT OR IGNORE INTO jenkins_dispatches (job_id,jenkins_job) VALUES (?,?)",
                (job_id, name),
            ).rowcount
            if claimed:
                db.execute("DELETE FROM proof_dispatch_wait WHERE job_id=?", (job_id,))
                db.execute(
                    "INSERT OR REPLACE INTO jenkins_dispatch_times (job_id,dispatched_at) VALUES (?,?)",
                    (job_id, int(time.time())),
                )
        if not claimed:
            continue
        if kind == "authoritative":
            used += units
            probing |= job_id not in weights
        if is_fast_auth:
            fast_inflight += 1
        elif is_slow_auth:
            slow_inflight += 1
        try:
            queue = client.enqueue(name, {"CI_JOB_ID": job_id, "CI_HEAD": sha,
                                          "CI_PR": pr, "CI_TRIGGER": trigger})
        except HTTPError as error:
            if error.code in (400, 401, 403, 404, 405):
                # Jenkins explicitly refused the request. Retry after the job or access is fixed.
                with db:
                    db.execute("DELETE FROM jenkins_dispatches WHERE job_id=? AND queue_id IS NULL",
                               (job_id,))
                if is_fast_auth:
                    fast_inflight -= 1
                elif is_slow_auth:
                    slow_inflight -= 1
                if kind == "authoritative":
                    used -= units
            logging.warning("Jenkins enqueue for job %s returned HTTP %s", job_id, error.code)
            continue
        except (URLError, TimeoutError, RuntimeError) as error:
            # Jenkins may have received the request. Reconcile instead of submitting again.
            logging.warning("Jenkins enqueue for job %s is unconfirmed (%s)", job_id, type(error).__name__)
            continue
        with db:
            db.execute("UPDATE jenkins_dispatches SET queue_id=? WHERE job_id=?", (queue, job_id))


def collect(db, client):
    rows = db.execute("""SELECT d.job_id,d.jenkins_job,d.queue_id,d.build_number,t.dispatched_at
                         FROM jenkins_dispatches d
                         LEFT JOIN jenkins_dispatch_times t ON t.job_id=d.job_id
                         WHERE d.queue_id IS NOT NULL AND d.result IS NULL ORDER BY d.job_id""").fetchall()
    for job_id, name, queue, build, dispatched_at in rows:
        if build is None:
            try:
                item = client.queued(queue)
            except HTTPError as error:
                if error.code != 404:
                    raise
                # Jenkins expires queue items. Recover using the job's recorded queue ID.
                builds = client.get(f"{client.job_path(name)}/api/json?tree=builds[number,queueId]")["builds"]
                build = next((entry["number"] for entry in builds if entry["queueId"] == queue), None)
                if build is None:
                    if dispatched_at is not None and time.time() - dispatched_at > UNCONFIRMED_TTL:
                        # The queue item and its build are both gone; release the slot.
                        with db:
                            db.execute("UPDATE jenkins_dispatches SET result='ABORTED' WHERE job_id=?",
                                       (job_id,))
                    continue
            else:
                if item.get("cancelled"):
                    with db:
                        db.execute("UPDATE jenkins_dispatches SET result='CANCELLED' WHERE job_id=?",
                                   (job_id,))
                    continue
                if not item.get("executable"):
                    continue
                build = item["executable"]["number"]
            with db:
                db.execute("UPDATE jenkins_dispatches SET build_number=? WHERE job_id=?", (build, job_id))
        result = client.result(name, build)
        if result["queueId"] != queue:
            raise ValueError("Jenkins build does not match the recorded queue item")
        if result.get("result"):
            with db:
                db.execute("UPDATE jenkins_dispatches SET result=? WHERE job_id=?",
                           (result["result"], job_id))


def reconcile(db, client):
    with db:
        # Rows recorded before dispatch times existed start their expiry window now.
        db.execute("""INSERT OR IGNORE INTO jenkins_dispatch_times (job_id, dispatched_at)
                      SELECT job_id, ? FROM jenkins_dispatches WHERE queue_id IS NULL AND result IS NULL""",
                   (int(time.time()),))
    rows = db.execute("""SELECT d.job_id,d.jenkins_job,j.sha,j.pr,j.trigger,t.dispatched_at
                         FROM jenkins_dispatches d JOIN ci_jobs j ON j.id=d.job_id
                         LEFT JOIN jenkins_dispatch_times t ON t.job_id=d.job_id
                         WHERE d.queue_id IS NULL AND d.result IS NULL ORDER BY d.job_id""").fetchall()
    if not rows:
        return
    queued = client.get("/queue/api/json?tree=items[id,task[name],actions[parameters[name,value]]]")["items"]

    def matches(item, expected):
        params = {param["name"]: str(param["value"])
                  for action in item.get("actions", ()) if action
                  for param in action.get("parameters", ())}
        return all(params.get(key) == value for key, value in expected.items())

    for job_id, name, sha, pr, trigger, dispatched_at in rows:
        expected = {"CI_JOB_ID": str(job_id), "CI_HEAD": sha, "CI_PR": str(pr), "CI_TRIGGER": trigger}
        queues = {item["id"] for item in queued
                  if item.get("task", {}).get("name") == name and matches(item, expected)}
        builds = client.get(f"{client.job_path(name)}/api/json?tree=builds[number,queueId,actions[parameters[name,value]]]")["builds"]
        queues.update(item["queueId"] for item in builds if matches(item, expected))
        if len(queues) > 1:
            raise ValueError("Multiple Jenkins queue items match a single CI task")
        if queues:
            with db:
                db.execute("UPDATE jenkins_dispatches SET queue_id=? WHERE job_id=? AND queue_id IS NULL",
                           (queues.pop(), job_id))
        elif dispatched_at is not None and time.time() - dispatched_at > UNCONFIRMED_TTL:
            # Jenkins never confirmed this enqueue and holds no build for it; release the slot.
            with db:
                db.execute("""UPDATE jenkins_dispatches SET result='ABORTED'
                              WHERE job_id=? AND queue_id IS NULL""", (job_id,))

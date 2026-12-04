import hashlib
import hmac
import json
import os
import sqlite3
import tempfile
import time
import unittest
from io import BytesIO
from pathlib import Path
from unittest.mock import MagicMock, patch
from urllib.error import HTTPError

import desk_outbox
import dispatch_cycle
import event_jobs
import failure_archive
import jenkins_dispatch
from dispatch_queue import (
    FifoQueuePolicy,
    QueuedJob,
    UserProblemRoundRobinPolicy,
    build_policy,
)


def make_job(
    job_id,
    user,
    problem,
    *,
    lane="slow_bundle",
    kind="authoritative",
    pr=0,
    dedup=True,
):
    sha = f"{job_id:040x}"
    trigger = f"bundle:{'fast' if lane == 'fast' else 'slow'}:{sha}" if pr == 0 else str(9000 + job_id)
    return QueuedJob(
        job_id=job_id,
        kind=kind,
        sha=sha,
        pr=pr,
        trigger=trigger,
        name="goldbach-formal-isolated",
        lane=lane,
        user=user,
        problem=problem,
        dedup=dedup,
    )


class DispatchQueuePolicyUnitTests(unittest.TestCase):
    def test_round_robin_ordered_map_fairness_and_empty_user_eviction(self):
        policy = UserProblemRoundRobinPolicy()
        for job in (
            make_job(1, "user:alice", "G1"),
            make_job(2, "user:alice", "G2"),
            make_job(3, "user:alice", "G3"),
            make_job(4, "user:bob", "H1"),
            make_job(5, "user:carol", "R1"),
            make_job(6, "user:carol", "R2"),
        ):
            self.assertEqual(policy.enqueue(job), [])

        self.assertEqual(policy.user_order(), ["user:alice", "user:bob", "user:carol"])
        self.assertEqual(len(policy), 6)

        self.assertEqual(policy.pop_next().job_id, 1)
        self.assertEqual(policy.user_order(), ["user:bob", "user:carol", "user:alice"])

        self.assertEqual(policy.pop_next().job_id, 4)
        self.assertEqual(policy.user_order(), ["user:carol", "user:alice"])

        self.assertEqual(policy.pop_next().job_id, 5)
        self.assertEqual(policy.user_order(), ["user:alice", "user:carol"])

        self.assertEqual(policy.enqueue(make_job(7, "user:bob", "H2")), [])
        self.assertEqual(policy.user_order(), ["user:alice", "user:carol", "user:bob"])

        remaining = []
        while not policy.is_empty():
            remaining.append(policy.pop_next().job_id)
        self.assertEqual(remaining, [2, 6, 7, 3])
        self.assertEqual(policy.user_order(), [])
        self.assertIsNone(policy.pop_next())
        self.assertIsNone(policy.peek_next())

    def test_duplicate_user_problem_overwrites_in_place_and_returns_superseded(self):
        policy = UserProblemRoundRobinPolicy()
        j1 = make_job(10, "user:saladday", "L-gap-1")
        j2 = make_job(11, "user:saladday", "L-gap-2")
        j3 = make_job(12, "user:saladday", "L-gap-1")
        j4 = make_job(13, "user:saladday", "L-gap-1")

        self.assertEqual(policy.enqueue(j1), [])
        self.assertEqual(policy.enqueue(j2), [])
        self.assertEqual(policy.enqueue(j3), [j1])
        self.assertEqual(policy.enqueue(j4), [j3])
        self.assertEqual(len(policy), 2)

        self.assertEqual(policy.pop_next().job_id, 13)
        self.assertEqual(policy.pop_next().job_id, 11)
        self.assertTrue(policy.is_empty())

        newer = make_job(20, "user:saladday", "L-gap-3")
        older = make_job(19, "user:saladday", "L-gap-3")
        self.assertEqual(policy.enqueue(newer), [])
        self.assertEqual(policy.enqueue(older), [older])
        self.assertEqual(policy.pop_next().job_id, 20)

    def test_non_dedup_jobs_are_not_overwritten(self):
        policy = UserProblemRoundRobinPolicy()
        j1 = make_job(1, "user:alice", "L-shared", dedup=False)
        j2 = make_job(2, "user:alice", "L-shared", dedup=False)
        self.assertEqual(policy.enqueue(j1), [])
        self.assertEqual(policy.enqueue(j2), [])
        self.assertEqual(len(policy), 2)
        self.assertEqual([policy.pop_next().job_id, policy.pop_next().job_id], [1, 2])

    def test_skip_next_drops_head_without_losing_user_turn(self):
        policy = UserProblemRoundRobinPolicy()
        policy.enqueue(make_job(1, "user:alice", "G1"))
        policy.enqueue(make_job(2, "user:alice", "G2"))
        policy.enqueue(make_job(3, "user:bob", "H1"))

        skipped = policy.skip_next()
        self.assertEqual(skipped.job_id, 1)
        self.assertEqual(policy.user_order(), ["user:alice", "user:bob"])
        self.assertEqual(policy.pop_next().job_id, 2)
        self.assertEqual(policy.user_order(), ["user:bob"])
        self.assertEqual(policy.pop_next().job_id, 3)

    def test_snapshot_and_restore_preserves_user_and_problem_order_across_cycles(self):
        cycle1 = UserProblemRoundRobinPolicy()
        cycle1.enqueue(make_job(10, "user:alice", "X"))
        cycle1.enqueue(make_job(11, "user:alice", "Y"))
        cycle1.enqueue(make_job(12, "user:alice", "X"))
        cycle1.enqueue(make_job(13, "user:bob", "B1"))
        saved = cycle1.snapshot_state()
        self.assertEqual(
            saved,
            {
                "user_order": ["user:alice", "user:bob"],
                "problem_orders": {"user:alice": ["X", "Y"], "user:bob": ["B1"]},
            },
        )

        # Next cycle reloads remaining jobs ordered by job_id (Y#11 before X#12).
        cycle2 = UserProblemRoundRobinPolicy()
        cycle2.restore_state(saved)
        cycle2.enqueue(make_job(11, "user:alice", "Y"))
        cycle2.enqueue(make_job(12, "user:alice", "X"))
        cycle2.enqueue(make_job(13, "user:bob", "B1"))
        self.assertEqual(cycle2.problem_order("user:alice"), ["X", "Y"])
        self.assertEqual([cycle2.pop_next().job_id, cycle2.pop_next().job_id, cycle2.pop_next().job_id], [12, 13, 11])

    def test_fifo_policy_and_factory(self):
        fifo = FifoQueuePolicy()
        self.assertEqual(fifo.enqueue(make_job(1, "user:a", "G1")), [])
        self.assertEqual(fifo.enqueue(make_job(2, "user:a", "G1")), [])
        self.assertEqual(fifo.enqueue(make_job(3, "user:b", "G2")), [])
        self.assertEqual([fifo.pop_next().job_id for _ in range(3)], [1, 2, 3])

        self.assertIsInstance(build_policy("round_robin"), UserProblemRoundRobinPolicy)
        self.assertIsInstance(build_policy("fifo"), FifoQueuePolicy)
        with patch.dict(os.environ, {"GOLDBACH_DISPATCH_QUEUE_POLICY": "fifo"}):
            self.assertIsInstance(build_policy(), FifoQueuePolicy)
        with self.assertRaises(ValueError):
            build_policy("unknown_strategy")


class JenkinsDispatchQueueIntegrationTests(unittest.TestCase):
    def _write_bundle(
        self,
        db,
        submissions_dir,
        job_id,
        handle,
        gap,
        *,
        lane="slow",
        task_kind="prove",
        module="Conjectures.Goldbach.Demo",
        statement_sha256="a" * 64,
        shared_in_ticket=False,
        shared_in_db=False,
        write_metadata=True,
    ):
        sub = f"{job_id:040x}"
        bdir = Path(submissions_dir) / sub
        bdir.mkdir(parents=True, exist_ok=True)
        (bdir / "proof.lean").write_text("theorem demo : True := trivial\n", encoding="utf-8")
        ticket = {
            "v": 1,
            "handle": handle,
            "gap": gap,
            "kind": task_kind,
            "module": module,
            "statement_sha256": statement_sha256,
            "submission_id": sub,
            "shared_rewards": shared_in_ticket,
        }
        (bdir / "ticket.json").write_text(json.dumps(ticket), encoding="utf-8")
        with db:
            db.execute(
                "INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                (job_id, sub, f"bundle:{lane}:{sub}", f"upload:{sub}"),
            )
            if write_metadata:
                event_jobs.record_job_metadata(
                    db, job_id,
                    handle=handle, gap=gap, task_kind=task_kind,
                    module=module, statement_sha256=statement_sha256,
                )
            if shared_in_db:
                db.execute(
                    "INSERT INTO reward_intake(submission,gap,source_sha256,received_at,shared,job_id) VALUES (?,?,?,?,1,?)",
                    (sub, gap, "f" * 64, 100 + job_id, job_id),
                )
        return sub

    def test_dispatch_deduplicates_backlog_and_round_robins_users(self):
        with tempfile.TemporaryDirectory() as folder:
            submissions = Path(folder) / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)

            self._write_bundle(db, submissions, 101, "saladday", "L-gap-1", module="Conjectures.G1")
            self._write_bundle(db, submissions, 102, "SaladDay", "L-gap-1", module="Conjectures.G1")
            self._write_bundle(db, submissions, 103, "saladday", "L-gap-2", module="Conjectures.G2")
            self._write_bundle(db, submissions, 104, "saladday", "L-gap-1", module="Conjectures.G1")
            self._write_bundle(db, submissions, 105, "saladday", "L-gap-2", module="Conjectures.G2")
            self._write_bundle(db, submissions, 106, "shihaoyang0423", "L-gap-h1", module="Conjectures.H1")
            self._write_bundle(db, submissions, 107, "shihaoyang0423", "L-gap-h2", module="Conjectures.H2")
            self._write_bundle(db, submissions, 108, "ranxu10", "L-gap-r1", module="Conjectures.R1")

            dispatched = []
            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: (
                dispatched.append(params["CI_JOB_ID"]) or (1000 + params["CI_JOB_ID"])
            )

            jenkins_dispatch.dispatch(
                db, client,
                {"authoritative": "goldbach-formal-isolated"},
                submissions_dir=submissions,
            )

            self.assertEqual(dispatched, [104, 106, 108, 105, 107])

            results = dict(db.execute("SELECT job_id, result FROM jenkins_dispatches").fetchall())
            self.assertEqual(results[101], "SUPERSEDED")
            self.assertEqual(results[102], "SUPERSEDED")
            self.assertEqual(results[103], "SUPERSEDED")
            for live_id in (104, 105, 106, 107, 108):
                self.assertIsNone(results[live_id])

            # reconcile() ignores SUPERSEDED rows even after UNCONFIRMED_TTL.
            with db:
                db.execute(
                    "INSERT OR REPLACE INTO jenkins_dispatch_times VALUES (101, ?)",
                    (int(time.time()) - jenkins_dispatch.UNCONFIRMED_TTL - 60,),
                )
            reconcile_client = MagicMock()
            jenkins_dispatch.reconcile(db, reconcile_client)
            reconcile_client.get.assert_not_called()
            self.assertEqual(
                db.execute("SELECT result FROM jenkins_dispatches WHERE job_id=101").fetchone()[0],
                "SUPERSEDED",
            )
            db.close()

    def test_same_gap_distinct_kind_or_module_never_supersede_each_other(self):
        """P1 #1: prove vs refute and distinct cut modules under the same (user, gap) are independent targets."""
        with tempfile.TemporaryDirectory() as folder:
            submissions = Path(folder) / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)

            self._write_bundle(
                db, submissions, 1, "alice", "L-goldbach-demo",
                task_kind="prove", module="Conjectures.Cuts.Task111111111111111111111111",
            )
            self._write_bundle(
                db, submissions, 2, "alice", "L-goldbach-demo",
                task_kind="refute", module="Conjectures.Cuts.Refute111111111111111111111111",
            )
            self._write_bundle(
                db, submissions, 3, "alice", "L-goldbach-demo",
                task_kind="cut", module="Conjectures.Cuts.Cut222222222222222222222222",
            )
            # Duplicate of prove target supersedes only job 1.
            self._write_bundle(
                db, submissions, 4, "alice", "L-goldbach-demo",
                task_kind="prove", module="Conjectures.Cuts.Task111111111111111111111111",
            )

            dispatched = []
            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: (
                dispatched.append(params["CI_JOB_ID"]) or (100 + params["CI_JOB_ID"])
            )
            jenkins_dispatch.dispatch(
                db, client, {"authoritative": "goldbach-formal-isolated"}, submissions_dir=submissions,
            )
            self.assertEqual(dispatched, [4, 2, 3])
            self.assertEqual(
                db.execute("SELECT job_id, result FROM jenkins_dispatches WHERE result='SUPERSEDED'").fetchall(),
                [(1, "SUPERSEDED")],
            )
            db.close()

    def test_distinct_prs_for_same_user_and_gap_never_supersede_each_other(self):
        """P1 #2: an unregistered PR comment for the same gap must not supersede another PR."""
        db = sqlite3.connect(":memory:")
        event_jobs.initialize(db)
        jenkins_dispatch.initialize(db)
        db.execute("CREATE TABLE deliveries (id TEXT PRIMARY KEY, event TEXT NOT NULL, body BLOB NOT NULL)")

        def add_pr(job_id, pr, login, gap):
            delivery_id = f"del-{job_id}"
            payload = {
                "issue": {"number": pr, "user": {"login": login}},
                "comment": {"id": 9000 + job_id, "user": {"login": login}, "body": f"/goldbach-check {gap}"},
            }
            with db:
                db.execute("INSERT INTO deliveries VALUES (?, 'issue_comment', ?)",
                           (delivery_id, json.dumps(payload).encode()))
                db.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, ?, ?, ?)",
                           (job_id, f"{job_id:040x}", pr, str(9000 + job_id), delivery_id))

        add_pr(1, 501, "alice", "L-gap-same")
        add_pr(2, 502, "alice", "L-gap-same")  # Different PR -> must NOT supersede PR 501.
        add_pr(3, 501, "alice", "L-gap-same")  # Same PR 501 -> supersedes job 1 only.
        add_pr(4, 503, "bob", "L-gap-same")

        dispatched = []
        client = MagicMock()
        client.enqueue.side_effect = lambda name, params: (
            dispatched.append(params["CI_JOB_ID"]) or (800 + params["CI_JOB_ID"])
        )
        jenkins_dispatch.dispatch(
            db, client,
            {"authoritative": "goldbach-formal-isolated", "authoritative-pr": "goldbach-formal-isolated"},
        )
        # Round-robin across users: alice(PR 501 latest=3), bob(PR 503=4), alice(PR 502=2).
        self.assertEqual(dispatched, [3, 4, 2])
        self.assertEqual(
            db.execute("SELECT job_id, result FROM jenkins_dispatches WHERE result='SUPERSEDED'").fetchall(),
            [(1, "SUPERSEDED")],
        )
        db.close()

    def test_canary_and_first_formal_job_id_filter_before_dedup(self):
        """P1 #3: out-of-scope canary or pre-cutoff jobs must never mark/be marked SUPERSEDED."""
        db = sqlite3.connect(":memory:")
        event_jobs.initialize(db)
        jenkins_dispatch.initialize(db)
        with db:
            db.execute("INSERT INTO ci_jobs VALUES (1, 'authoritative', ?, 501, '101', 'd1')", ("1" * 40,))
            db.execute("INSERT INTO ci_jobs VALUES (2, 'authoritative', ?, 501, '102', 'd2')", ("1" * 40,))
            db.execute("INSERT INTO ci_jobs VALUES (3, 'authoritative', ?, 502, '103', 'd3')", ("3" * 40,))
            event_jobs.record_job_metadata(db, 1, handle="alice", gap="L-gap-1")
            event_jobs.record_job_metadata(db, 2, handle="alice", gap="L-gap-1")
            event_jobs.record_job_metadata(db, 3, handle="alice", gap="L-gap-1")

        client = MagicMock()
        client.enqueue.side_effect = lambda name, params: 100 + params["CI_JOB_ID"]

        # Pre-cutoff jobs (1, 2 < first_formal_job_id=3) must stay completely untouched so poll_desk can promote them.
        with patch.object(dispatch_cycle, "process"), patch.object(jenkins_dispatch, "reconcile"), patch.object(jenkins_dispatch, "collect"):
            dispatch_cycle.cycle(
                db, None, client,
                {"authoritative": "goldbach-formal-isolated", "authoritative-pr": "goldbach-formal-isolated"},
                first_formal_job_id=3,
                formal_canary_pr=501,
            )
        self.assertEqual(db.execute("SELECT job_id, result FROM jenkins_dispatches").fetchall(), [])

        # Canary PR 501 with first_formal_job_id=1 dispatches 2 (superseding 1) without touching PR 502.
        enqueued = []
        client2 = MagicMock()
        client2.enqueue.side_effect = lambda name, params: (
            enqueued.append(params["CI_JOB_ID"]) or (200 + params["CI_JOB_ID"])
        )
        with patch.object(dispatch_cycle, "process"), patch.object(jenkins_dispatch, "reconcile"), patch.object(jenkins_dispatch, "collect"):
            dispatch_cycle.cycle(
                db, None, client2,
                {"authoritative": "goldbach-formal-isolated", "authoritative-pr": "goldbach-formal-isolated"},
                first_formal_job_id=1,
                formal_canary_pr=501,
            )
        self.assertEqual(enqueued, [2])
        rows = dict(db.execute("SELECT job_id, result FROM jenkins_dispatches").fetchall())
        self.assertEqual(rows[1], "SUPERSEDED")
        self.assertNotIn(3, rows)
        db.close()

    def test_cross_lane_fast_and_slow_bundles_deduplicate_to_newest(self):
        """P1 #5: newer fast bundle supersedes older slow bundle so old slow cannot cancel new fast."""
        with tempfile.TemporaryDirectory() as folder:
            submissions = Path(folder) / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)

            self._write_bundle(db, submissions, 1, "alice", "L-gap-cross", lane="slow", module="Conjectures.Cross")
            self._write_bundle(db, submissions, 2, "alice", "L-gap-cross", lane="fast", module="Conjectures.Cross")
            self._write_bundle(db, submissions, 3, "bob", "L-gap-other", lane="slow", module="Conjectures.Other")

            dispatched = []
            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: (
                dispatched.append(params["CI_JOB_ID"]) or (300 + params["CI_JOB_ID"])
            )
            jenkins_dispatch.dispatch(
                db, client, {"authoritative": "goldbach-formal-isolated"}, submissions_dir=submissions,
            )
            self.assertEqual(dispatched, [2, 3])
            self.assertEqual(
                db.execute("SELECT job_id, result FROM jenkins_dispatches WHERE result='SUPERSEDED'").fetchall(),
                [(1, "SUPERSEDED")],
            )
            db.close()

    def test_cross_cycle_problem_order_preserved_after_full_slot_in_place_replacement(self):
        """P1 #6: under full slots, Alice X#10, Y#11, X#12 must dispatch [12, 11] across later cycles."""
        with tempfile.TemporaryDirectory() as folder:
            submissions = Path(folder) / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)

            # Saturate all 9 slow slots.
            for idx in range(1, 10):
                sub = f"{idx:040x}"
                with db:
                    db.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                               (idx, sub, f"bundle:slow:{sub}", f"upload:{sub}"))
                    db.execute("INSERT INTO jenkins_dispatches VALUES (?, 'goldbach-formal-isolated', ?, ?, NULL)",
                               (idx, 100 + idx, 200 + idx))

            self._write_bundle(db, submissions, 10, "alice", "L-gap-x", module="Conjectures.X")
            self._write_bundle(db, submissions, 11, "alice", "L-gap-y", module="Conjectures.Y")
            self._write_bundle(db, submissions, 12, "alice", "L-gap-x", module="Conjectures.X")

            jobs_cfg = {"authoritative": "goldbach-formal-isolated"}
            dispatched = []
            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: (
                dispatched.append(params["CI_JOB_ID"]) or (500 + params["CI_JOB_ID"])
            )

            # Cycle 1: 0 free slots -> 10 superseded by 12, problem order [X, Y] persisted.
            jenkins_dispatch.dispatch(db, client, jobs_cfg, submissions_dir=submissions)
            self.assertEqual(dispatched, [])
            self.assertEqual(
                db.execute("SELECT result FROM jenkins_dispatches WHERE job_id=10").fetchone()[0],
                "SUPERSEDED",
            )

            # Cycle 2 & 3: free 1 slot per cycle -> X#12 runs before Y#11.
            for freed in (1, 2):
                with db:
                    db.execute("UPDATE jenkins_dispatches SET result='SUCCESS' WHERE job_id=?", (freed,))
                jenkins_dispatch.dispatch(db, client, jobs_cfg, submissions_dir=submissions)
            self.assertEqual(dispatched, [12, 11])
            db.close()

    def test_poll_desk_enqueue_delivery_persists_metadata_for_user_round_robin(self):
        """P1 #7: poll_desk synthetic events without deliveries rows still share per-user round-robin."""
        db = sqlite3.connect(":memory:")
        event_jobs.initialize(db)
        jenkins_dispatch.initialize(db)

        for pr, comment_id, handle, gap in (
            (501, 701, "alice", "L-gap-a1"),
            (502, 702, "alice", "L-gap-a2"),
            (503, 703, "bob", "L-gap-b1"),
        ):
            head = f"{pr:040x}"
            user = {"login": handle, "type": "User"}
            event = {
                "action": "created",
                "issue": {"number": pr, "pull_request": True, "user": user},
                "comment": {"id": comment_id, "user": user, "body": f"/goldbach-check {gap}"},
            }
            self.assertEqual(
                event_jobs.enqueue_delivery(db, f"desk:{comment_id}:{head}", "issue_comment", event, (), comment_head=head),
                1,
            )

        dispatched_prs = []
        client = MagicMock()
        client.enqueue.side_effect = lambda name, params: (
            dispatched_prs.append(params["CI_PR"]) or (900 + params["CI_JOB_ID"])
        )
        jenkins_dispatch.dispatch(
            db, client,
            {"authoritative": "goldbach-formal-isolated", "authoritative-pr": "goldbach-formal-isolated"},
        )
        self.assertEqual(dispatched_prs, [501, 503, 502])
        db.close()

    def test_superseded_bundle_notifies_real_desk_and_cleans_unreferenced_directory(self):
        """P1 #4: superseded private bundle releases old Desk lease and removes old submissions/<sha>."""
        from deploy.desk import Desk

        secret = b"desk-secret-32-bytes-minimum-key!!"
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            submissions = root / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)
            desk_outbox.initialize(db)
            failure_archive.setup(db)

            old_sha = self._write_bundle(db, submissions, 501, "alice", "L-goldbach-demo", module="Conjectures.Goldbach.Demo")
            new_sha = self._write_bundle(db, submissions, 502, "alice", "L-goldbach-demo", module="Conjectures.Goldbach.Demo")
            self.assertTrue((submissions / old_sha).is_dir())
            self.assertTrue((submissions / new_sha).is_dir())

            # Create a real Desk instance with an unstarted submitted lease for old_sha.
            desk = Desk(
                root / "desk.db",
                [{
                    "id": "L-goldbach-demo",
                    "module": "Conjectures.Goldbach.Demo",
                    "file": "lean/Conjectures/Goldbach/Demo.lean",
                    "statement": "True",
                    "kind": "prove",
                }],
                secret=secret,
                slug="goldbach",
            )
            now = int(time.time())
            lease_token = "a" * 43
            token_hash = desk.token_hash(lease_token)
            with desk.transaction(write=True) as conn:
                conn.execute(
                    """INSERT INTO goldbach_leases
                       (token_hash, gap, kind, handle, ip_key, claimed_at, expires_at, absolute_expires_at,
                        pr, head, submitted_at, statement_sha256, target_module)
                       VALUES (?, 'L-goldbach-demo', 'prove', 'alice', '127.0.0.1', ?, ?, ?, 0, ?, ?, ?, 'Conjectures.Goldbach.Demo')""",
                    (token_hash, now - 60, now + 3600, now + 7200, old_sha, now - 30, "a" * 64),
                )

            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: 1000 + params["CI_JOB_ID"]
            jenkins_dispatch.dispatch(
                db, client, {"authoritative": "goldbach-formal-isolated"}, submissions_dir=submissions,
            )

            # Route desk_outbox.reconcile_superseded directly into real Desk.dispatch.
            def fake_report_superseded(url, sec, *, pr, gap, head, handle, superseded_head, diagnostic=None):
                body = {
                    "pr": pr, "gap": gap, "head": head, "handle": handle,
                    "superseded_head": superseded_head, "diagnostic": diagnostic,
                }
                raw = json.dumps(body, ensure_ascii=False).encode("utf-8")
                sig = "sha256=" + hmac.new(sec, raw, hashlib.sha256).hexdigest()
                status, reply = desk.dispatch("/api/desk/supersede", body, {"X-Goldbach-Signature": sig}, "127.0.0.1", raw)
                self.assertEqual(status, 200)
                return reply

            with patch.object(desk_outbox, "report_superseded", side_effect=fake_report_superseded):
                desk_outbox.reconcile_superseded(
                    db, "https://desk.example/api/verdict", secret, submissions_dir=submissions,
                )

            status_code, lease_payload = desk.lease_status(f"Bearer {lease_token}", now)
            self.assertEqual(status_code, 200)
            self.assertEqual(lease_payload["state"], "released")
            self.assertEqual(lease_payload["release_reason"], "superseded")
            self.assertEqual(lease_payload["superseded_head"], new_sha)
            self.assertFalse((submissions / old_sha).exists())
            self.assertTrue((submissions / new_sha).is_dir())
            self.assertEqual(db.execute("SELECT count(*) FROM failure_archive_queue").fetchone()[0], 0)
            self.assertEqual(db.execute("SELECT count(*) FROM desk_outbox").fetchone()[0], 0)
            db.close()

    def test_explicit_http_400_refusal_preserves_user_turn_for_next_cycle(self):
        """P2 #1: HTTP 400 refusal must not rotate away Alice's turn ahead of Bob's second job."""
        with tempfile.TemporaryDirectory() as folder:
            submissions = Path(folder) / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)

            # Occupy 8 of 9 slow slots -> 1 free slot per cycle.
            for idx in range(1, 9):
                sub = f"{idx:040x}"
                with db:
                    db.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                               (idx, sub, f"bundle:slow:{sub}", f"upload:{sub}"))
                    db.execute("INSERT INTO jenkins_dispatches VALUES (?, 'goldbach-formal-isolated', ?, ?, NULL)",
                               (idx, 100 + idx, 200 + idx))

            self._write_bundle(db, submissions, 9, "alice", "L-a1", module="Conjectures.A1")
            self._write_bundle(db, submissions, 10, "bob", "L-b1", module="Conjectures.B1")
            self._write_bundle(db, submissions, 11, "bob", "L-b2", module="Conjectures.B2")

            jobs_cfg = {"authoritative": "goldbach-formal-isolated"}
            attempts_c1 = []

            def enqueue_c1(name, params):
                jid = params["CI_JOB_ID"]
                attempts_c1.append(jid)
                if jid == 9:
                    raise HTTPError("http://jenkins/build", 400, "Bad Request", {}, BytesIO(b""))
                return 500 + jid

            client1 = MagicMock()
            client1.enqueue.side_effect = enqueue_c1
            with self.assertLogs(level="WARNING"):
                jenkins_dispatch.dispatch(db, client1, jobs_cfg, submissions_dir=submissions)
            self.assertEqual(attempts_c1, [9, 10])

            # Next cycle: free 1 slot and Jenkins succeeds -> Alice's 9 must go before Bob's 11.
            with db:
                db.execute("UPDATE jenkins_dispatches SET result='SUCCESS' WHERE job_id=1")
            attempts_c2 = []
            client2 = MagicMock()
            client2.enqueue.side_effect = lambda name, params: (
                attempts_c2.append(params["CI_JOB_ID"]) or (600 + params["CI_JOB_ID"])
            )
            jenkins_dispatch.dispatch(db, client2, jobs_cfg, submissions_dir=submissions)
            self.assertEqual(attempts_c2, [9])
            db.close()

    def test_atomic_claim_and_state_survives_mid_cycle_crash(self):
        """P2 #2: interrupting right after enqueueing job 10 still persists rotation so Bob goes next."""
        with tempfile.TemporaryDirectory() as folder:
            submissions = Path(folder) / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)

            self._write_bundle(db, submissions, 10, "alice", "L-a1", module="Conjectures.A1")
            self._write_bundle(db, submissions, 11, "alice", "L-a2", module="Conjectures.A2")
            self._write_bundle(db, submissions, 12, "bob", "L-b1", module="Conjectures.B1")

            jobs_cfg = {"authoritative": "goldbach-formal-isolated"}
            seen = []

            def crash_after_first(name, params):
                jid = params["CI_JOB_ID"]
                seen.append(jid)
                if jid == 10:
                    raise SystemExit("simulated crash after claim")
                return 500 + jid

            client1 = MagicMock()
            client1.enqueue.side_effect = crash_after_first
            with self.assertRaises(SystemExit):
                jenkins_dispatch.dispatch(db, client1, jobs_cfg, submissions_dir=submissions)
            self.assertEqual(seen, [10])

            # Restart next cycle -> Bob (12) must run before Alice's second job (11).
            seen2 = []
            client2 = MagicMock()
            client2.enqueue.side_effect = lambda name, params: (
                seen2.append(params["CI_JOB_ID"]) or (600 + params["CI_JOB_ID"])
            )
            jenkins_dispatch.dispatch(db, client2, jobs_cfg, submissions_dir=submissions)
            self.assertEqual(seen2, [12, 11])
            db.close()

    def test_fifo_preserves_legacy_mixed_tier0_order_and_clears_stale_rr_state(self):
        """P2 #3: FIFO keeps site/PR/advisory interleaved by job id and clears stale RR snapshots."""
        with tempfile.TemporaryDirectory() as folder:
            submissions = Path(folder) / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)

            # Seed stale RR state (bob ahead of alice).
            with db:
                db.execute(
                    "INSERT INTO jenkins_dispatch_queue_state VALUES ('slow_bundle', ?)",
                    (json.dumps({"user_order": ["user:bob", "user:alice"]}),),
                )
                db.execute("INSERT INTO ci_jobs VALUES (1, 'site', ?, 0, '', 'push:1')", ("1" * 40,))
                db.execute("INSERT INTO ci_jobs VALUES (2, 'authoritative', ?, 501, '901', 'pr:1')", ("2" * 40,))
                db.execute("INSERT INTO ci_jobs VALUES (3, 'advisory', ?, 502, '', 'pr:2')", ("3" * 40,))

            order = []
            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: (
                order.append((name, params["CI_JOB_ID"])) or (100 + params["CI_JOB_ID"])
            )
            with patch.dict(os.environ, {"GOLDBACH_DISPATCH_QUEUE_POLICY": "fifo"}):
                jenkins_dispatch.dispatch(
                    db, client,
                    {
                        "site": "goldbach-site-revision",
                        "authoritative-pr": "goldbach-formal-isolated",
                        "advisory-pr": "goldbach-proof-isolated",
                    },
                    submissions_dir=submissions,
                )
            self.assertEqual(
                order,
                [
                    ("goldbach-site-revision", 1),
                    ("goldbach-formal-isolated", 2),
                    ("goldbach-proof-isolated", 3),
                ],
            )
            self.assertEqual(db.execute("SELECT count(*) FROM jenkins_dispatch_queue_state").fetchone()[0], 0)

            # Re-enabling RR starts clean without stale [bob, alice] bias.
            self._write_bundle(db, submissions, 12, "alice", "L-a", module="Conjectures.A")
            self._write_bundle(db, submissions, 13, "bob", "L-b", module="Conjectures.B")
            rr_order = []
            client2 = MagicMock()
            client2.enqueue.side_effect = lambda name, params: (
                rr_order.append(params["CI_JOB_ID"]) or (200 + params["CI_JOB_ID"])
            )
            jenkins_dispatch.dispatch(
                db, client2, {"authoritative": "goldbach-formal-isolated"}, submissions_dir=submissions,
            )
            self.assertEqual(rr_order, [12, 13])
            db.close()

    def test_shared_reward_only_in_ticket_or_only_in_db_both_avoid_superseding(self):
        with tempfile.TemporaryDirectory() as folder:
            submissions = Path(folder) / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)

            # Shared only in ticket.json.
            self._write_bundle(
                db, submissions, 301, "alice", "L-shared-ticket",
                module="Conjectures.ST", shared_in_ticket=True, shared_in_db=False,
            )
            self._write_bundle(
                db, submissions, 302, "alice", "L-shared-ticket",
                module="Conjectures.ST", shared_in_ticket=True, shared_in_db=False,
            )
            # Shared only in reward_intake table.
            self._write_bundle(
                db, submissions, 303, "bob", "L-shared-db",
                module="Conjectures.SD", shared_in_ticket=False, shared_in_db=True,
            )
            self._write_bundle(
                db, submissions, 304, "bob", "L-shared-db",
                module="Conjectures.SD", shared_in_ticket=False, shared_in_db=True,
            )

            dispatched = []
            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: (
                dispatched.append(params["CI_JOB_ID"]) or (700 + params["CI_JOB_ID"])
            )
            jenkins_dispatch.dispatch(
                db, client, {"authoritative": "goldbach-formal-isolated"}, submissions_dir=submissions,
            )
            self.assertEqual(dispatched, [301, 303, 302, 304])
            self.assertEqual(
                db.execute("SELECT count(*) FROM jenkins_dispatches WHERE result='SUPERSEDED'").fetchone()[0],
                0,
            )
            db.close()

    def test_ticket_permission_error_falls_back_cleanly(self):
        """P2 #4: PermissionError from ticket_path.is_file() (Python 3.11) must not crash dispatch."""
        db = sqlite3.connect(":memory:")
        event_jobs.initialize(db)
        jenkins_dispatch.initialize(db)
        sub = "e" * 40
        with db:
            db.execute("INSERT INTO ci_jobs VALUES (1, 'authoritative', ?, 0, ?, 'u1')", (sub, f"bundle:slow:{sub}"))
            db.execute("INSERT INTO ci_jobs VALUES (2, 'site', ?, 0, '', 'push:1')", ("2" * 40,))

        dispatched = []
        client = MagicMock()
        client.enqueue.side_effect = lambda name, params: (
            dispatched.append(params["CI_JOB_ID"]) or (100 + params["CI_JOB_ID"])
        )
        with patch.object(Path, "is_file", side_effect=PermissionError("no traverse")):
            jenkins_dispatch.dispatch(
                db, client,
                {"authoritative": "goldbach-formal-isolated", "site": "goldbach-site-revision"},
                submissions_dir=Path("/nonexistent/submissions"),
            )
        self.assertEqual(dispatched, [1, 2])
        db.close()

    def test_superseded_log_skipped_when_job_already_claimed_concurrently(self):
        """Nit: do not log 'Superseded pending job' if INSERT OR IGNORE did not insert."""
        db = sqlite3.connect(":memory:")
        event_jobs.initialize(db)
        jenkins_dispatch.initialize(db)
        with db:
            db.execute("INSERT INTO jenkins_dispatches VALUES (1, 'goldbach-formal-isolated', 1001, NULL, NULL)")
        stale = make_job(1, "user:alice", "L-x")
        replacement = make_job(2, "user:alice", "L-x")
        with self.assertNoLogs(level="INFO"):
            jenkins_dispatch._record_superseded_jobs(db, [(stale, replacement)])
        self.assertEqual(
            db.execute("SELECT queue_id, result FROM jenkins_dispatches WHERE job_id=1").fetchone(),
            (1001, None),
        )
        db.close()

    def test_cross_cycle_round_robin_persists_under_slot_contention(self):
        with tempfile.TemporaryDirectory() as folder:
            submissions = Path(folder) / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)

            for idx in range(1, 9):
                sub = f"{idx:040x}"
                with db:
                    db.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                               (idx, sub, f"bundle:slow:{sub}", f"upload:{sub}"))
                    db.execute("INSERT INTO jenkins_dispatches VALUES (?, 'goldbach-formal-isolated', ?, ?, NULL)",
                               (idx, 100 + idx, 200 + idx))

            self._write_bundle(db, submissions, 201, "alice", "L-a1", module="Conjectures.A1")
            self._write_bundle(db, submissions, 202, "alice", "L-a2", module="Conjectures.A2")
            self._write_bundle(db, submissions, 203, "bob", "L-b1", module="Conjectures.B1")
            self._write_bundle(db, submissions, 204, "carol", "L-c1", module="Conjectures.C1")
            self._write_bundle(db, submissions, 205, "carol", "L-c2", module="Conjectures.C2")

            jobs_cfg = {"authoritative": "goldbach-formal-isolated"}
            dispatched = []
            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: (
                dispatched.append(params["CI_JOB_ID"]) or (500 + params["CI_JOB_ID"])
            )

            for step in range(5):
                if step > 0:
                    with db:
                        db.execute("UPDATE jenkins_dispatches SET result='SUCCESS' WHERE job_id=?", (step,))
                jenkins_dispatch.dispatch(db, client, jobs_cfg, submissions_dir=submissions)

            self.assertEqual(dispatched, [201, 203, 204, 202, 205])
            db.close()


if __name__ == "__main__":
    unittest.main()

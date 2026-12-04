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
            def fake_report_superseded(url, sec, *, pr, gap, head, handle, superseded_head,
                                       diagnostic=None, task_kind="", module="", statement_sha256=""):
                body = {
                    "pr": pr, "gap": gap, "head": head, "handle": handle,
                    "superseded_head": superseded_head, "diagnostic": diagnostic,
                }
                if task_kind:
                    body["kind"] = task_kind
                if module:
                    body["module"] = module
                if statement_sha256:
                    body["statement_sha256"] = statement_sha256
                raw = json.dumps(body, ensure_ascii=False).encode("utf-8")
                sig = "sha256=" + hmac.new(sec, raw, hashlib.sha256).hexdigest()
                status, reply = desk.dispatch("/api/desk/supersede", body, {"X-Goldbach-Signature": sig}, "127.0.0.1", raw)
                self.assertEqual(status, 200)
                return reply

            with patch.object(desk_outbox, "report_superseded", side_effect=fake_report_superseded):
                desk_outbox.reconcile_superseded(
                    db, "https://desk.example/api/verdict", secret,
                )

            status_code, lease_payload = desk.lease_status(f"Bearer {lease_token}", now)
            self.assertEqual(status_code, 200)
            self.assertEqual(lease_payload["state"], "released")
            self.assertEqual(lease_payload["release_reason"], "superseded")
            self.assertEqual(lease_payload["superseded_head"], new_sha)
            # Fresh superseded directory is retained until age-based GC passes min_age_seconds.
            self.assertTrue((submissions / old_sha).is_dir())
            self.assertEqual(desk_outbox.prune_stale_submissions(db, submissions, now=time.time()), 0)
            self.assertTrue((submissions / old_sha).is_dir())
            self.assertEqual(
                desk_outbox.prune_stale_submissions(db, submissions, now=time.time() + 25 * 3600),
                1,
            )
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

    def test_pr_head_aba_does_not_release_final_winning_lease_and_target_fields_scope_desk_supersede(self):
        """v2 P1 #1: PR head A -> B -> A must never release A's lease, and Desk supersede filters target fields."""
        from deploy.desk import Desk

        secret = b"desk-secret-32-bytes-minimum-key!!"
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)
            desk_outbox.initialize(db)

            head_a = "a" * 40
            head_b = "b" * 40
            with db:
                for jid, sha in ((1, head_a), (2, head_b), (3, head_a)):
                    db.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 501, ?, ?)",
                               (jid, sha, str(900 + jid), f"d{jid}"))
                    event_jobs.record_job_metadata(db, jid, handle="alice", gap="L-goldbach-aba")

            desk = Desk(
                root / "desk.db",
                [{
                    "id": "L-goldbach-aba",
                    "module": "Conjectures.Goldbach.ABA",
                    "file": "lean/Conjectures/Goldbach/ABA.lean",
                    "statement": "True",
                    "kind": "prove",
                }],
                secret=secret,
                slug="goldbach",
            )
            now = int(time.time())
            tok_a = "a" * 43
            tok_b = "b" * 43
            with desk.transaction(write=True) as conn:
                for tok, sha, mod in (
                    (tok_a, head_a, "Conjectures.Goldbach.ABA"),
                    (tok_b, head_b, "Conjectures.Goldbach.ABA"),
                ):
                    conn.execute(
                        """INSERT INTO goldbach_leases
                           (token_hash, gap, kind, handle, ip_key, claimed_at, expires_at, absolute_expires_at,
                            pr, head, submitted_at, statement_sha256, target_module)
                           VALUES (?, 'L-goldbach-aba', 'prove', 'alice', '127.0.0.1', ?, ?, ?, 501, ?, ?, ?, ?)""",
                        (desk.token_hash(tok), now - 60, now + 3600, now + 7200, sha, now - 30, "1" * 64, mod),
                    )

            dispatched = []
            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: (
                dispatched.append(params["CI_JOB_ID"]) or (100 + params["CI_JOB_ID"])
            )
            jenkins_dispatch.dispatch(
                db, client,
                {"authoritative": "goldbach-formal-isolated", "authoritative-pr": "goldbach-formal-isolated"},
            )
            self.assertEqual(dispatched, [3])

            def call_desk(url, sec, *, pr, gap, head, handle, superseded_head,
                          diagnostic=None, task_kind="", module="", statement_sha256=""):
                body = {
                    "pr": pr, "gap": gap, "head": head, "handle": handle,
                    "superseded_head": superseded_head, "diagnostic": diagnostic,
                }
                if task_kind:
                    body["kind"] = task_kind
                if module:
                    body["module"] = module
                if statement_sha256:
                    body["statement_sha256"] = statement_sha256
                raw = json.dumps(body, ensure_ascii=False).encode("utf-8")
                sig = "sha256=" + hmac.new(sec, raw, hashlib.sha256).hexdigest()
                status, reply = desk.dispatch("/api/desk/supersede", body, {"X-Goldbach-Signature": sig}, "127.0.0.1", raw)
                self.assertEqual(status, 200)
                return reply

            with patch.object(desk_outbox, "report_superseded", side_effect=call_desk) as sup_mock:
                desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", secret)

            # PR (pr > 0) jobs never call /api/desk/supersede so A->B->A can never release A's lease.
            sup_mock.assert_not_called()
            _, status_a = desk.lease_status(f"Bearer {tok_a}", now)
            self.assertEqual(status_a["state"], "submitted")

            # Two unstarted pr=0 leases sharing (head, handle, gap) with different kind/module:
            # superseding only 'prove' must release 1 lease and leave 'refute' untouched.
            tok_p = "p" * 43
            tok_r = "r" * 43
            head_x = "c" * 40
            head_y = "d" * 40
            with desk.transaction(write=True) as conn:
                conn.execute(
                    """INSERT INTO goldbach_leases
                       (token_hash, gap, kind, handle, ip_key, claimed_at, expires_at, absolute_expires_at,
                        pr, head, submitted_at, statement_sha256, target_module)
                       VALUES (?, 'L-goldbach-aba', 'prove', 'alice', '127.0.0.1', ?, ?, ?, 0, ?, ?, ?, 'Mod.Prove')""",
                    (desk.token_hash(tok_p), now - 60, now + 3600, now + 7200, head_x, now - 30, "2" * 64),
                )
                conn.execute(
                    """INSERT INTO goldbach_leases
                       (token_hash, gap, kind, handle, ip_key, claimed_at, expires_at, absolute_expires_at,
                        pr, head, submitted_at, statement_sha256, target_module)
                       VALUES (?, 'L-goldbach-aba', 'refute', 'alice', '127.0.0.1', ?, ?, ?, 0, ?, ?, ?, 'Mod.Refute')""",
                    (desk.token_hash(tok_r), now - 60, now + 3600, now + 7200, head_x, now - 30, "3" * 64),
                )
            reply = call_desk(
                "https://desk.example/api/desk", secret,
                pr=0, gap="L-goldbach-aba", head=head_x, handle="alice", superseded_head=head_y,
                task_kind="prove", module="Mod.Prove", statement_sha256="2" * 64,
            )
            self.assertEqual(reply["released"], 1)
            self.assertFalse(reply["protected"])
            self.assertEqual(desk.lease_status(f"Bearer {tok_p}", now)[1]["state"], "released")
            self.assertEqual(desk.lease_status(f"Bearer {tok_r}", now)[1]["state"], "submitted")

            # Legacy private lease with target_module=NULL and an active run_id must report protected=True.
            tok_leg = "l" * 43
            head_leg = "e" * 40
            with desk.transaction(write=True) as conn:
                conn.execute(
                    """INSERT INTO goldbach_leases
                       (token_hash, gap, kind, handle, ip_key, claimed_at, expires_at, absolute_expires_at,
                        pr, head, submitted_at, run_id, statement_sha256, target_module)
                       VALUES (?, 'L-goldbach-aba', 'prove', 'alice', '127.0.0.1', ?, ?, ?, 0, ?, ?, 777, ?, NULL)""",
                    (desk.token_hash(tok_leg), now - 60, now + 3600, now + 7200, head_leg, now - 30, "4" * 64),
                )
            leg_reply = call_desk(
                "https://desk.example/api/desk", secret,
                pr=0, gap="L-goldbach-aba", head=head_leg, handle="alice", superseded_head=head_y,
                task_kind="prove", module="Conjectures.Goldbach.ABA", statement_sha256="4" * 64,
            )
            self.assertEqual(leg_reply["released"], 0)
            self.assertTrue(leg_reply["protected"])
            db.close()

    def test_concurrent_fast_arrival_before_slow_claim_supersedes_slow_bundle(self):
        """v2 P1 #2: a fast bundle inserted after dispatch SELECT and before slow claim supersedes the slow job."""
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            db_path = root / "deliveries.db"
            submissions = root / "submissions"
            db = sqlite3.connect(str(db_path), timeout=15)
            db2 = sqlite3.connect(str(db_path), timeout=15)
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)

            self._write_bundle(db, submissions, 1, "alice", "L-race", lane="slow", module="Conjectures.Race")

            inserted_fast = False

            def prepare_inject_fast(job_id, kind, sha, pr, name):
                nonlocal inserted_fast
                if job_id == 1 and not inserted_fast:
                    inserted_fast = True
                    # Simulate concurrent upload receiver committing fast bundle #2 before slow #1 is claimed.
                    self._write_bundle(db2, submissions, 2, "alice", "L-race", lane="fast", module="Conjectures.Race")
                return True

            enqueued = []
            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: (
                enqueued.append(params["CI_JOB_ID"]) or (100 + params["CI_JOB_ID"])
            )
            jobs_cfg = {"authoritative": "goldbach-formal-isolated"}
            jenkins_dispatch.dispatch(db, client, jobs_cfg, prepare=prepare_inject_fast, submissions_dir=submissions)
            # Slow #1 was superseded instead of dispatched; next cycle dispatches only fast #2.
            self.assertEqual(enqueued, [])
            self.assertEqual(
                db.execute("SELECT result FROM jenkins_dispatches WHERE job_id=1").fetchone()[0],
                "SUPERSEDED",
            )
            jenkins_dispatch.dispatch(db, client, jobs_cfg, submissions_dir=submissions)
            self.assertEqual(enqueued, [2])
            db.close()
            db2.close()

    def test_cross_lane_preserves_original_slot_and_crash_preserves_slow_lane_order(self):
        """v2 P2 #1 & #2: slow X#1 -> fast X#3 stays ahead of fast Y#2; crash in fast preserves slow order."""
        with tempfile.TemporaryDirectory() as folder:
            submissions = Path(folder) / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)

            self._write_bundle(db, submissions, 1, "alice", "L-x", lane="slow", module="Mod.X")
            self._write_bundle(db, submissions, 2, "alice", "L-y", lane="fast", module="Mod.Y")
            self._write_bundle(db, submissions, 3, "alice", "L-x", lane="fast", module="Mod.X")

            enqueued = []
            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: (
                enqueued.append(params["CI_JOB_ID"]) or (100 + params["CI_JOB_ID"])
            )
            jenkins_dispatch.dispatch(db, client, {"authoritative": "goldbach-formal-isolated"}, submissions_dir=submissions)
            self.assertEqual(enqueued, [3, 2])
            db.close()

        # P2 #2: crash during fast #13 after SUPERSEDED is committed still preserves slow [12, 11] order.
        with tempfile.TemporaryDirectory() as folder:
            submissions = Path(folder) / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)

            self._write_bundle(db, submissions, 10, "alice", "L-x", lane="slow", module="Mod.X")
            self._write_bundle(db, submissions, 11, "alice", "L-y", lane="slow", module="Mod.Y")
            self._write_bundle(db, submissions, 12, "alice", "L-x", lane="slow", module="Mod.X")
            self._write_bundle(db, submissions, 13, "bob", "L-f", lane="fast", module="Mod.F")

            def crash_on_fast(name, params):
                if params["CI_JOB_ID"] == 13:
                    raise SystemExit("crash in fast lane")
                return 100 + params["CI_JOB_ID"]

            client1 = MagicMock()
            client1.enqueue.side_effect = crash_on_fast
            with self.assertRaises(SystemExit):
                jenkins_dispatch.dispatch(db, client1, {"authoritative": "goldbach-formal-isolated"}, submissions_dir=submissions)

            restarted = []
            client2 = MagicMock()
            client2.enqueue.side_effect = lambda name, params: (
                restarted.append(params["CI_JOB_ID"]) or (200 + params["CI_JOB_ID"])
            )
            jenkins_dispatch.dispatch(db, client2, {"authoritative": "goldbach-formal-isolated"}, submissions_dir=submissions)
            self.assertEqual(restarted, [12, 11])
            db.close()

    def test_http_400_after_earlier_success_still_preserves_user_turn(self):
        """v2 P2 #3: A1 ok, B1 ok, A2 HTTP 400, B2 ok -> next cycle serves A2 before B3."""
        with tempfile.TemporaryDirectory() as folder:
            submissions = Path(folder) / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)

            # 6 slow slots busy -> 3 free slots in cycle 1 (A1, B1, B2 after A2 fails with 400).
            for idx in range(1, 7):
                sub = f"{idx:040x}"
                with db:
                    db.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                               (idx, sub, f"bundle:slow:{sub}", f"upload:{sub}"))
                    db.execute("INSERT INTO jenkins_dispatches VALUES (?, 'goldbach-formal-isolated', ?, ?, NULL)",
                               (idx, 100 + idx, 200 + idx))

            self._write_bundle(db, submissions, 10, "alice", "L-a1", module="Mod.A1")
            self._write_bundle(db, submissions, 11, "alice", "L-a2", module="Mod.A2")
            self._write_bundle(db, submissions, 12, "bob", "L-b1", module="Mod.B1")
            self._write_bundle(db, submissions, 13, "bob", "L-b2", module="Mod.B2")
            self._write_bundle(db, submissions, 14, "bob", "L-b3", module="Mod.B3")

            jobs_cfg = {"authoritative": "goldbach-formal-isolated"}
            attempts_c1 = []

            def enqueue_c1(name, params):
                jid = params["CI_JOB_ID"]
                attempts_c1.append(jid)
                if jid == 11:
                    raise HTTPError("http://jenkins/build", 400, "Bad Request", {}, BytesIO(b""))
                return 500 + jid

            client1 = MagicMock()
            client1.enqueue.side_effect = enqueue_c1
            with self.assertLogs(level="WARNING"):
                jenkins_dispatch.dispatch(db, client1, jobs_cfg, submissions_dir=submissions)
            self.assertEqual(attempts_c1, [10, 12, 11, 13])

            with db:
                db.execute("UPDATE jenkins_dispatches SET result='SUCCESS' WHERE job_id=1")
            attempts_c2 = []
            client2 = MagicMock()
            client2.enqueue.side_effect = lambda name, params: (
                attempts_c2.append(params["CI_JOB_ID"]) or (600 + params["CI_JOB_ID"])
            )
            jenkins_dispatch.dispatch(db, client2, jobs_cfg, submissions_dir=submissions)
            self.assertEqual(attempts_c2, [11])
            db.close()

    def test_outbox_404_protected_and_age_based_submission_gc(self):
        """404 retries supersede; missing/true protected fail closed; age-based GC only prunes old settled bundles."""
        secret = b"desk-secret-32-bytes-minimum-key!!"
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            submissions = root / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)
            desk_outbox.initialize(db)
            failure_archive.setup(db)

            old_sha = self._write_bundle(db, submissions, 601, "alice", "L-p", module="Mod.P")
            new_sha = self._write_bundle(db, submissions, 602, "alice", "L-p", module="Mod.P")
            jenkins_dispatch._record_superseded_jobs(
                db,
                [(make_job(601, "user:alice", "bundle:L-p"), make_job(602, "user:alice", "bundle:L-p"))],
            )
            with db:
                db.execute(
                    """INSERT OR REPLACE INTO jenkins_dispatch_superseded
                       (old_job_id, new_job_id, pr, old_head, new_head, handle, gap,
                        task_kind, module, statement_sha256)
                       VALUES (601, 602, 0, ?, ?, 'alice', 'L-p', 'prove', 'Mod.P', ?)""",
                    (old_sha, new_sha, "a" * 64),
                )

            future_now = time.time() + 25 * 3600

            # 1) 404 from old Desk sends diagnostic once, keeps notified=0; GC refuses to prune unnotified bundle.
            with patch.object(
                desk_outbox, "report_superseded",
                side_effect=HTTPError("https://desk/api/desk/supersede", 404, "Not Found", {}, BytesIO(b"")),
            ), patch.object(desk_outbox, "report_diagnostic", return_value={"stored": True}) as diag_mock:
                desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", secret)
            diag_mock.assert_called_once()
            self.assertEqual(
                db.execute("SELECT notified, protected, diag_sent FROM jenkins_dispatch_superseded WHERE old_job_id=601").fetchone(),
                (0, 1, 1),
            )
            self.assertEqual(desk_outbox.prune_stale_submissions(db, submissions, now=future_now), 0)
            self.assertTrue((submissions / old_sha).is_dir())

            # 2) Once Desk confirms protected=False, GC waits if failure_archive_queue has done=0,
            # handles rmtree OSError cleanly, then prunes once unblocked.
            with db:
                db.execute("UPDATE jenkins_dispatch_superseded SET retry_at=0 WHERE old_job_id=601")
                db.execute("INSERT OR IGNORE INTO failure_archive_queue VALUES (601, 100, 0)")
            with patch.object(desk_outbox, "report_superseded", return_value={"stored": True, "released": 1, "protected": False}):
                desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", secret)
            self.assertEqual(
                db.execute("SELECT notified, protected FROM jenkins_dispatch_superseded WHERE old_job_id=601").fetchone(),
                (1, 0),
            )
            self.assertEqual(desk_outbox.prune_stale_submissions(db, submissions, now=future_now), 0)
            with db:
                db.execute("UPDATE failure_archive_queue SET done=1 WHERE job_id=601")
            with patch.object(Path, "rename", side_effect=PermissionError("read-only")):
                self.assertEqual(desk_outbox.prune_stale_submissions(db, submissions, now=future_now), 0)
            self.assertTrue((submissions / old_sha).is_dir())
            self.assertEqual(desk_outbox.prune_stale_submissions(db, submissions, now=future_now), 1)
            self.assertFalse((submissions / old_sha).exists())

            # 3) Missing "protected" key in older Desk HTTP 200 reply fails closed (protected=1, GC keeps dir).
            v2_old = self._write_bundle(db, submissions, 605, "carol", "L-v2", module="Mod.V2")
            v2_new = self._write_bundle(db, submissions, 606, "carol", "L-v2", module="Mod.V2")
            with db:
                db.execute("INSERT INTO jenkins_dispatches VALUES (605, 'goldbach-formal-isolated', NULL, NULL, 'SUPERSEDED')")
                db.execute(
                    """INSERT INTO jenkins_dispatch_superseded
                       (old_job_id, new_job_id, pr, old_head, new_head, handle, gap,
                        task_kind, module, statement_sha256)
                       VALUES (605, 606, 0, ?, ?, 'carol', 'L-v2', 'prove', 'Mod.V2', ?)""",
                    (v2_old, v2_new, "a" * 64),
                )
            with patch.object(desk_outbox, "report_superseded", return_value={"stored": True, "released": 0}):
                desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", secret)
            self.assertEqual(
                db.execute("SELECT notified, protected FROM jenkins_dispatch_superseded WHERE old_job_id=605").fetchone(),
                (1, 1),
            )
            self.assertEqual(desk_outbox.prune_stale_submissions(db, submissions, now=future_now), 0)
            self.assertTrue((submissions / v2_old).is_dir())

            # 4) Explicit protected=True preserves the bundle directory even after 24h.
            prot_old = self._write_bundle(db, submissions, 603, "bob", "L-q", module="Mod.Q")
            prot_new = self._write_bundle(db, submissions, 604, "bob", "L-q", module="Mod.Q")
            with db:
                db.execute("INSERT INTO jenkins_dispatches VALUES (603, 'goldbach-formal-isolated', NULL, NULL, 'SUPERSEDED')")
                db.execute(
                    """INSERT INTO jenkins_dispatch_superseded
                       (old_job_id, new_job_id, pr, old_head, new_head, handle, gap,
                        task_kind, module, statement_sha256)
                       VALUES (603, 604, 0, ?, ?, 'bob', 'L-q', 'prove', 'Mod.Q', ?)""",
                    (prot_old, prot_new, "a" * 64),
                )
            with patch.object(desk_outbox, "report_superseded", return_value={"stored": True, "released": 0, "protected": True}):
                desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", secret)
            self.assertEqual(
                db.execute("SELECT notified, protected FROM jenkins_dispatch_superseded WHERE old_job_id=603").fetchone(),
                (1, 1),
            )
            self.assertEqual(desk_outbox.prune_stale_submissions(db, submissions, now=future_now), 0)
            self.assertTrue((submissions / prot_old).is_dir())
            # Missing submissions root returns 0 cleanly.
            self.assertEqual(desk_outbox.prune_stale_submissions(db, root / "missing-root", now=future_now), 0)
            db.close()

    def test_v3_regressions_three_bundles_already_claimed_fast_and_cross_round_switch(self):
        """v3 regressions: 3 same-lane bundles, already-claimed fast concurrent check, cross-round lane switch."""
        # 1) Three consecutive same-lane private bundles 1, 2, 3 -> BOTH 1->3 and 2->3 recorded in outbox.
        with tempfile.TemporaryDirectory() as folder:
            submissions = Path(folder) / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)
            self._write_bundle(db, submissions, 1, "alice", "L-tri", lane="slow", module="Mod.Tri")
            self._write_bundle(db, submissions, 2, "alice", "L-tri", lane="slow", module="Mod.Tri")
            self._write_bundle(db, submissions, 3, "alice", "L-tri", lane="slow", module="Mod.Tri")

            enqueued = []
            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: (
                enqueued.append(params["CI_JOB_ID"]) or (100 + params["CI_JOB_ID"])
            )
            jenkins_dispatch.dispatch(db, client, {"authoritative": "goldbach-formal-isolated"}, submissions_dir=submissions)
            self.assertEqual(enqueued, [3])
            sup = db.execute(
                "SELECT old_job_id, new_job_id FROM jenkins_dispatch_superseded ORDER BY old_job_id"
            ).fetchall()
            self.assertEqual(sup, [(1, 3), (2, 3)])
            db.close()

        # 2) Another scheduler ALREADY claimed fast #2 before slow #1 claims -> slow #1 is superseded.
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            db_path = root / "deliveries.db"
            submissions = root / "submissions"
            db = sqlite3.connect(str(db_path), timeout=15)
            db2 = sqlite3.connect(str(db_path), timeout=15)
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)
            self._write_bundle(db, submissions, 1, "alice", "L-claim", lane="slow", module="Mod.Claim")

            def inject_claimed_fast(job_id, kind, sha, pr, name):
                if job_id == 1:
                    self._write_bundle(db2, submissions, 2, "alice", "L-claim", lane="fast", module="Mod.Claim")
                    with db2:
                        db2.execute("INSERT INTO jenkins_dispatches VALUES (2, 'goldbach-formal-isolated', 202, NULL, NULL)")
                return True

            enqueued = []
            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: (
                enqueued.append(params["CI_JOB_ID"]) or (100 + params["CI_JOB_ID"])
            )
            jenkins_dispatch.dispatch(
                db, client, {"authoritative": "goldbach-formal-isolated"},
                prepare=inject_claimed_fast, submissions_dir=submissions,
            )
            self.assertEqual(enqueued, [])
            self.assertEqual(
                db.execute("SELECT result FROM jenkins_dispatches WHERE job_id=1").fetchone()[0],
                "SUPERSEDED",
            )
            db.close()
            db2.close()

        # 3) Cross-round lane switch: slow X#21 + fast Y#22 saved while full; next round fast X#23 beats Y#22.
        with tempfile.TemporaryDirectory() as folder:
            submissions = Path(folder) / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)
            # Fill 4 fast + 9 slow = 13 slots.
            for idx in range(1, 5):
                sub = f"{idx:040x}"
                with db:
                    db.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                               (idx, sub, f"bundle:fast:{sub}", f"u:{idx}"))
                    db.execute("INSERT INTO jenkins_dispatches VALUES (?, 'goldbach-formal-isolated', ?, ?, NULL)",
                               (idx, 100 + idx, 200 + idx))
            for idx in range(5, 14):
                sub = f"{idx:040x}"
                with db:
                    db.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                               (idx, sub, f"bundle:slow:{sub}", f"u:{idx}"))
                    db.execute("INSERT INTO jenkins_dispatches VALUES (?, 'goldbach-formal-isolated', ?, ?, NULL)",
                               (idx, 100 + idx, 200 + idx))

            self._write_bundle(db, submissions, 21, "alice", "L-x", lane="slow", module="Mod.X")
            self._write_bundle(db, submissions, 22, "alice", "L-y", lane="fast", module="Mod.Y")
            jobs_cfg = {"authoritative": "goldbach-formal-isolated"}
            enqueued = []
            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: (
                enqueued.append(params["CI_JOB_ID"]) or (300 + params["CI_JOB_ID"])
            )
            jenkins_dispatch.dispatch(db, client, jobs_cfg, submissions_dir=submissions)
            self.assertEqual(enqueued, [])

            # Round 2: fast X#23 supersedes slow X#21; free 1 fast slot -> X#23 runs before Y#22.
            self._write_bundle(db, submissions, 23, "alice", "L-x", lane="fast", module="Mod.X")
            with db:
                db.execute("UPDATE jenkins_dispatches SET result='SUCCESS' WHERE job_id=1")
            jenkins_dispatch.dispatch(db, client, jobs_cfg, submissions_dir=submissions)
            self.assertEqual(enqueued, [23])
            db.close()

    def test_v5_invariants_monotonic_superseded_desk_strict_int_ticket_oserror_shared_promote_and_archive(self):
        """First-principles invariants:
        1) Desk /api/desk/supersede rejects non-int/non-zero pr (501, -1, False, 0.0).
        2) Legacy protected migration defaults to 1 (fail-closed in prune_stale_submissions).
        3) Monotonic SQLite trigger prevents a dead SUPERSEDED submission_id from resurrecting concurrently.
        4) ticket.json OSError fails closed (dedup=False) even when ci_job_metadata exists.
        5) Cross-round promote_problem orders fast X#23 ahead of shared fast Y#22 when slow X#21 arrived first.
        6) failure_archive.reconcile converges stray SUPERSEDED without run/outcome, preserving ones with a run.
        """
        from deploy.desk import Desk

        secret = b"desk-secret-32-bytes-minimum-key!!"
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            submissions = root / "submissions"
            submissions.mkdir(mode=0o700, parents=True)

            # 1) Desk /api/desk/supersede rejects 501, -1, False, 0.0 with HTTP 400.
            desk = Desk(
                root / "desk.db",
                [{
                    "id": "L-v5",
                    "module": "Conjectures.V5",
                    "file": "lean/Conjectures/V5.lean",
                    "statement": "True",
                    "kind": "prove",
                }],
                secret=secret,
                slug="goldbach",
            )
            for bad_pr in (501, -1, False, 0.0):
                body = {
                    "pr": bad_pr, "gap": "L-v5", "head": "1" * 40,
                    "handle": "alice", "superseded_head": "2" * 40,
                }
                raw = json.dumps(body).encode("utf-8")
                sig = "sha256=" + hmac.new(secret, raw, hashlib.sha256).hexdigest()
                status, _ = desk.dispatch("/api/desk/supersede", body, {"X-Goldbach-Signature": sig}, "127.0.0.1", raw)
                self.assertEqual(status, 400, f"expected 400 for pr={bad_pr!r}")

            # 2) Legacy table without 'protected' migrates with DEFAULT 1 so GC keeps its directory.
            db_leg = sqlite3.connect(":memory:")
            event_jobs.initialize(db_leg)
            jenkins_dispatch.initialize(db_leg)
            db_leg.execute("DROP TABLE jenkins_dispatch_superseded")
            db_leg.execute("""CREATE TABLE jenkins_dispatch_superseded (
                old_job_id INTEGER PRIMARY KEY, new_job_id INTEGER NOT NULL,
                pr INTEGER NOT NULL, old_head TEXT NOT NULL, new_head TEXT NOT NULL,
                handle TEXT NOT NULL, gap TEXT NOT NULL,
                retries INTEGER NOT NULL DEFAULT 0, retry_at INTEGER NOT NULL DEFAULT 0,
                notified INTEGER NOT NULL DEFAULT 0, error TEXT
            )""")
            leg_sha = "f" * 40
            (submissions / leg_sha).mkdir(parents=True, exist_ok=True)
            (submissions / leg_sha / "proof.lean").write_text("demo\n", encoding="utf-8")
            with db_leg:
                db_leg.execute(
                    "INSERT INTO ci_jobs(id, kind, sha, pr, trigger, source_delivery) VALUES (801, 'authoritative', ?, 0, ?, 'u')",
                    (leg_sha, f"bundle:slow:{leg_sha}"),
                )
                db_leg.execute("INSERT INTO jenkins_dispatches VALUES (801, 'goldbach-formal-isolated', NULL, NULL, 'SUPERSEDED')")
                db_leg.execute(
                    """INSERT INTO jenkins_dispatch_superseded
                       (old_job_id, new_job_id, pr, old_head, new_head, handle, gap, notified)
                       VALUES (801, 802, 0, ?, ?, 'alice', 'L-v5', 1)""",
                    (leg_sha, "2" * 40),
                )
            self.assertEqual(desk_outbox.prune_stale_submissions(db_leg, submissions, now=time.time() + 25 * 3600), 0)
            self.assertEqual(
                db_leg.execute("SELECT protected FROM jenkins_dispatch_superseded WHERE old_job_id=801").fetchone()[0],
                1,
            )
            self.assertTrue((submissions / leg_sha).is_dir())
            db_leg.close()

            # 3) Monotonic SQLite trigger blocks concurrent resurrection of dead SUPERSEDED submission_id A.
            race_db_path = root / "race.db"
            outbox_conn = sqlite3.connect(str(race_db_path), timeout=15)
            intake_conn = sqlite3.connect(str(race_db_path), timeout=15)
            event_jobs.initialize(outbox_conn)
            jenkins_dispatch.initialize(outbox_conn)
            desk_outbox.initialize(outbox_conn)
            head_a, head_b = "a" * 40, "b" * 40
            with outbox_conn:
                outbox_conn.execute(
                    "INSERT INTO ci_jobs VALUES (1, 'authoritative', ?, 0, ?, 'u1')",
                    (head_a, f"bundle:slow:{head_a}"),
                )
                outbox_conn.execute(
                    "INSERT INTO ci_jobs VALUES (2, 'authoritative', ?, 0, ?, 'u2')",
                    (head_b, f"bundle:slow:{head_b}"),
                )
                outbox_conn.execute("INSERT INTO jenkins_dispatches VALUES (1, 'auth', NULL, NULL, 'SUPERSEDED')")
                outbox_conn.execute(
                    """INSERT INTO jenkins_dispatch_superseded
                       (old_job_id, new_job_id, pr, old_head, new_head, handle, gap,
                        task_kind, module, statement_sha256)
                       VALUES (1, 2, 0, ?, ?, 'alice', 'L-v5', 'prove', 'Conjectures.V5', ?)""",
                    (head_a, head_b, "a" * 64),
                )
            resurrection_active = []

            def concurrent_transport(url, sec, **kwargs):
                with intake_conn:
                    intake_conn.execute(
                        "INSERT INTO ci_jobs VALUES (3, 'authoritative', ?, 0, ?, 'u3')",
                        (head_a, f"bundle:fast:{head_a}"),
                    )
                resurrection_active.append(desk_outbox._head_has_active_job(intake_conn, 0, head_a))
                return {"stored": True, "released": 1, "protected": False}

            with patch.object(desk_outbox, "report_superseded", side_effect=concurrent_transport):
                desk_outbox.reconcile_superseded(outbox_conn, "https://desk.example/api/verdict", secret)
            self.assertEqual(resurrection_active, [False])
            self.assertEqual(
                intake_conn.execute("SELECT id FROM ci_jobs WHERE sha=?", (head_a,)).fetchall(),
                [(1,)],
            )
            outbox_conn.close()
            intake_conn.close()

            # 4) ticket.json OSError fails closed (dedup=False) even with ci_job_metadata present.
            db_t = sqlite3.connect(":memory:")
            event_jobs.initialize(db_t)
            jenkins_dispatch.initialize(db_t)
            sha1 = self._write_bundle(db_t, submissions, 11, "alice", "L-share", module="Mod.S", shared_in_ticket=True)
            sha2 = self._write_bundle(db_t, submissions, 12, "alice", "L-share", module="Mod.S", shared_in_ticket=False)
            orig_read_text = Path.read_text

            def flaky_read_text(path_obj, *args, **kwargs):
                if path_obj.parent.name == sha1 and path_obj.name == "ticket.json":
                    raise OSError("transient read error")
                return orig_read_text(path_obj, *args, **kwargs)

            enqueued_t = []
            client_t = MagicMock()
            client_t.enqueue.side_effect = lambda name, params: (
                enqueued_t.append(params["CI_JOB_ID"]) or (500 + params["CI_JOB_ID"])
            )
            with patch.object(Path, "read_text", autospec=True, side_effect=flaky_read_text):
                jenkins_dispatch.dispatch(
                    db_t, client_t, {"authoritative": "goldbach-formal-isolated"}, submissions_dir=submissions,
                )
            self.assertEqual(enqueued_t, [11, 12])
            self.assertEqual(
                db_t.execute("SELECT count(*) FROM jenkins_dispatches WHERE result='SUPERSEDED'").fetchone()[0],
                0,
            )
            db_t.close()

            # 5) Cross-round promote_problem orders fast X#23 ahead of shared fast Y#22 when slow X#21 arrived first.
            db_p = sqlite3.connect(":memory:")
            event_jobs.initialize(db_p)
            jenkins_dispatch.initialize(db_p)
            with db_p:
                for i in range(1, 5):
                    s = f"{i:040x}"
                    db_p.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, 'u')", (i, s, f"bundle:fast:{s}"))
                    db_p.execute("INSERT INTO jenkins_dispatches VALUES (?, 'goldbach-formal-isolated', ?, ?, NULL)", (i, 100 + i, i))
                for i in range(5, 14):
                    s = f"{i:040x}"
                    db_p.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, 'u')", (i, s, f"bundle:slow:{s}"))
                    db_p.execute("INSERT INTO jenkins_dispatches VALUES (?, 'goldbach-formal-isolated', ?, ?, NULL)", (i, 100 + i, i))
            self._write_bundle(db_p, submissions, 21, "alice", "L-x", lane="slow", module="Mod.X")
            self._write_bundle(db_p, submissions, 22, "alice", "L-y", lane="fast", module="Mod.Y", shared_in_ticket=True)
            enqueued_p = []
            client_p = MagicMock()
            client_p.enqueue.side_effect = lambda name, params: (
                enqueued_p.append(params["CI_JOB_ID"]) or (300 + params["CI_JOB_ID"])
            )
            jobs_cfg = {"authoritative": "goldbach-formal-isolated"}
            jenkins_dispatch.dispatch(db_p, client_p, jobs_cfg, submissions_dir=submissions)
            self.assertEqual(enqueued_p, [])
            self._write_bundle(db_p, submissions, 23, "alice", "L-x", lane="fast", module="Mod.X")
            with db_p:
                db_p.execute("UPDATE jenkins_dispatches SET result='SUCCESS' WHERE job_id=1")
            jenkins_dispatch.dispatch(db_p, client_p, jobs_cfg, submissions_dir=submissions)
            self.assertEqual(enqueued_p, [23])
            db_p.close()

            # 6) failure_archive.reconcile converges stray SUPERSEDED without run/outcome, keeps ones with a run.
            archive_root = root / "failures"
            db_a = sqlite3.connect(":memory:")
            event_jobs.initialize(db_a)
            jenkins_dispatch.initialize(db_a)
            desk_outbox.initialize(db_a)
            failure_archive.setup(db_a)
            sha_a1, sha_a2 = "c" * 40, "d" * 40
            with db_a:
                db_a.execute(
                    "INSERT INTO ci_jobs(id, kind, sha, pr, trigger, source_delivery) VALUES (901, 'authoritative', ?, 0, ?, 'u')",
                    (sha_a1, f"bundle:slow:{sha_a1}"),
                )
                db_a.execute("INSERT INTO jenkins_dispatches VALUES (901, 'goldbach-formal-isolated', NULL, NULL, 'SUPERSEDED')")
                db_a.execute("INSERT INTO failure_archive_queue(job_id, observed_at, done) VALUES (901, 1700000000, 0)")
                db_a.execute(
                    "INSERT INTO ci_jobs(id, kind, sha, pr, trigger, source_delivery) VALUES (902, 'authoritative', ?, 0, ?, 'u')",
                    (sha_a2, f"bundle:slow:{sha_a2}"),
                )
                db_a.execute("INSERT INTO jenkins_dispatches VALUES (902, 'goldbach-formal-isolated', NULL, NULL, 'SUPERSEDED')")
                db_a.execute("INSERT INTO desk_runs(job_id, run_id) VALUES (902, 7777)")
                db_a.execute("INSERT INTO failure_archive_queue(job_id, observed_at, done) VALUES (902, 1700000000, 0)")
            archive_root.mkdir(mode=0o700)
            (archive_root / ".pending").mkdir(mode=0o700)
            for jid in ("901", "902"):
                pdir = archive_root / ".pending" / jid
                pdir.mkdir(mode=0o700)
                (pdir / "context.json").write_text("{}", encoding="utf-8")
            with patch.dict(os.environ, {"GOLDBACH_FAILURE_ARCHIVE": str(archive_root)}):
                failure_archive.reconcile(db_a, submissions)
            self.assertEqual(
                db_a.execute("SELECT job_id, done FROM failure_archive_queue ORDER BY job_id").fetchall(),
                [(901, 1), (902, 0)],
            )
            self.assertFalse((archive_root / ".pending" / "901").exists())
            self.assertTrue((archive_root / ".pending" / "902").exists())
            db_a.close()

    def test_v6_regressions_gc_strict_settlement_shared_ticket_identity_3round_webhook_and_io(self):
        """v6 regressions (all 3 P1s, 6 P2s, 1 Nit):
        1) GC requires positive settled row in jenkins_dispatch_superseded; Desk reply requires stored=True & protected=False.
        2) GC preserves all 3 shared-reward sources (reward_intake, ci_job_metadata.shared=1, ticket.json shared_rewards).
        3) Legacy shared=NULL ticket identity validation (empty dict, wrong submission_id, PermissionError) fails closed.
        4) GC checks real proof_merges table and serializes against active_formal_jobs under BEGIN IMMEDIATE.
        5) 3-round cross-lane switch (slow X#21, shared fast Y#22 -> slow X#23 -> fast X#24) dispatches X#24 first.
        6) receive-webhook returns 409 submission_superseded when monotonic trigger blocks dead head resurrection.
        7) Desk /api/desk/supersede rejects missing kind/module/statement_sha256 (no wildcard lease release).
        8) Complete ci_job_metadata (shared=0) performs 0 ticket.json reads inside BEGIN IMMEDIATE claim transactions.
        9) failure_archive preserves SUPERSEDED row when desk_runs has run_id=0.
        """
        from types import SimpleNamespace
        from deploy.desk import Desk
        from test_private_pipeline import receive_webhook as webhook_mod, make_upload_ticket, SECRET as WEBHOOK_SECRET

        secret = b"desk-secret-32-bytes-minimum-key!!"
        future_now = time.time() + 25 * 3600
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            submissions = root / "submissions"
            submissions.mkdir(mode=0o700, parents=True)

            # 1 & 2 & 4) Strict GC positive settlement, Desk reply validation, all 3 shared markers, and proof_merges.
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)
            desk_outbox.initialize(db)
            db.execute("CREATE TABLE proof_merges (job_id INTEGER PRIMARY KEY, state TEXT NOT NULL)")

            # Zero rows in jenkins_dispatch_superseded -> GC MUST NOT delete.
            h_unset = self._write_bundle(db, submissions, 1, "alice", "L-g", module="Mod.G")
            with db:
                db.execute("INSERT INTO jenkins_dispatches VALUES (1, 'ci', NULL, NULL, 'SUPERSEDED')")
            self.assertEqual(desk_outbox.prune_stale_submissions(db, submissions, now=future_now), 0)
            self.assertTrue((submissions / h_unset).is_dir())

            # stored=False retries (notified=0); stored=True with protected=None fails closed (protected=1).
            h_rep = self._write_bundle(db, submissions, 2, "alice", "L-g", module="Mod.G")
            with db:
                db.execute("INSERT INTO jenkins_dispatches VALUES (2, 'ci', NULL, NULL, 'SUPERSEDED')")
                db.execute(
                    """INSERT INTO jenkins_dispatch_superseded
                       (old_job_id, new_job_id, pr, old_head, new_head, handle, gap, task_kind, module, statement_sha256)
                       VALUES (2, 9, 0, ?, ?, 'alice', 'L-g', 'prove', 'Mod.G', ?)""",
                    (h_rep, "9" * 40, "a" * 64),
                )
            with patch.object(desk_outbox, "report_superseded", return_value={"stored": False, "protected": False}):
                desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", secret)
            self.assertEqual(
                db.execute("SELECT notified, protected FROM jenkins_dispatch_superseded WHERE old_job_id=2").fetchone(),
                (0, 1),
            )
            with db:
                db.execute("UPDATE jenkins_dispatch_superseded SET retry_at=0 WHERE old_job_id=2")
            with patch.object(desk_outbox, "report_superseded", return_value={"stored": True, "protected": None}):
                desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", secret)
            self.assertEqual(
                db.execute("SELECT notified, protected FROM jenkins_dispatch_superseded WHERE old_job_id=2").fetchone(),
                (1, 1),
            )
            self.assertEqual(desk_outbox.prune_stale_submissions(db, submissions, now=future_now), 0)

            # All 3 shared markers (ci_job_metadata.shared=1, ticket.json shared_rewards, reward_intake.shared=1) + proof_merges retry.
            h_meta_sh = self._write_bundle(db, submissions, 3, "alice", "L-s", module="Mod.S")
            h_tick_sh = self._write_bundle(db, submissions, 4, "alice", "L-s", module="Mod.S", shared_in_ticket=True)
            h_db_sh = self._write_bundle(db, submissions, 5, "alice", "L-s", module="Mod.S", shared_in_db=True)
            h_merge = self._write_bundle(db, submissions, 6, "alice", "L-s", module="Mod.S")
            with db:
                db.execute("UPDATE ci_job_metadata SET shared=1 WHERE job_id=3")
                for jid, h in ((3, h_meta_sh), (4, h_tick_sh), (5, h_db_sh), (6, h_merge)):
                    db.execute("INSERT INTO jenkins_dispatches VALUES (?, 'ci', NULL, NULL, 'SUPERSEDED')", (jid,))
                    db.execute(
                        """INSERT INTO jenkins_dispatch_superseded
                           (old_job_id, new_job_id, pr, old_head, new_head, handle, gap,
                            task_kind, module, statement_sha256, notified, protected)
                           VALUES (?, 99, 0, ?, ?, 'alice', 'L-s', 'prove', 'Mod.S', ?, 1, 0)""",
                        (jid, h, "9" * 40, "a" * 64),
                    )
                db.execute("INSERT INTO proof_merges VALUES (6, 'retry')")
            self.assertEqual(desk_outbox.prune_stale_submissions(db, submissions, now=future_now), 0)
            for h in (h_meta_sh, h_tick_sh, h_db_sh, h_merge):
                self.assertTrue((submissions / h).is_dir())
            db.close()

            # 3) Legacy shared=NULL with empty {} ticket or wrong submission_id fails closed (dedup=False).
            for bad_ticket in ({}, {"submission_id": "f" * 40, "handle": "alice", "gap": "L-id", "shared_rewards": False}):
                db_id = sqlite3.connect(":memory:")
                event_jobs.initialize(db_id)
                jenkins_dispatch.initialize(db_id)
                s1 = self._write_bundle(db_id, submissions, 101, "alice", "L-id", module="Mod.Id")
                self._write_bundle(db_id, submissions, 102, "alice", "L-id", module="Mod.Id")
                (submissions / s1 / "ticket.json").write_text(json.dumps(bad_ticket), encoding="utf-8")
                enq = []
                cl = MagicMock()
                cl.enqueue.side_effect = lambda name, params: enq.append(params["CI_JOB_ID"]) or 1
                jenkins_dispatch.dispatch(db_id, cl, {"authoritative": "ci"}, submissions_dir=submissions)
                self.assertEqual(enq, [101, 102])
                db_id.close()

            # 5) 3-round cross-lane switch: slow X#21, shared fast Y#22 -> slow X#23 -> fast X#24 -> dispatches 24 first.
            db_3r = sqlite3.connect(":memory:")
            event_jobs.initialize(db_3r)
            jenkins_dispatch.initialize(db_3r)
            with db_3r:
                for i in range(1, 5):
                    s = f"{i:040x}"
                    db_3r.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, 'u')", (i, s, f"bundle:fast:{s}"))
                    db_3r.execute("INSERT INTO jenkins_dispatches VALUES (?, 'ci', ?, ?, NULL)", (i, 100 + i, i))
                for i in range(5, 14):
                    s = f"{i:040x}"
                    db_3r.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, 'u')", (i, s, f"bundle:slow:{s}"))
                    db_3r.execute("INSERT INTO jenkins_dispatches VALUES (?, 'ci', ?, ?, NULL)", (i, 100 + i, i))
            self._write_bundle(db_3r, submissions, 21, "alice", "L-3r-x", lane="slow", module="Mod.X")
            self._write_bundle(db_3r, submissions, 22, "alice", "L-3r-y", lane="fast", module="Mod.Y", shared_in_ticket=True)
            enq_3r = []
            cl_3r = MagicMock()
            cl_3r.enqueue.side_effect = lambda name, params: enq_3r.append(params["CI_JOB_ID"]) or 1
            jenkins_dispatch.dispatch(db_3r, cl_3r, {"authoritative": "ci"}, submissions_dir=submissions)
            self._write_bundle(db_3r, submissions, 23, "alice", "L-3r-x", lane="slow", module="Mod.X")
            jenkins_dispatch.dispatch(db_3r, cl_3r, {"authoritative": "ci"}, submissions_dir=submissions)
            self._write_bundle(db_3r, submissions, 24, "alice", "L-3r-x", lane="fast", module="Mod.X")
            with db_3r:
                db_3r.execute("UPDATE jenkins_dispatches SET result='SUCCESS' WHERE job_id=1")
            jenkins_dispatch.dispatch(db_3r, cl_3r, {"authoritative": "ci"}, submissions_dir=submissions)
            self.assertEqual(enq_3r, [24])
            db_3r.close()

            # 6) receive-webhook returns HTTP 409 when trigger blocks resurrection of a dead SUPERSEDED head.
            wh_db = root / "wh.db"
            wh_subs = root / "wh_subs"
            head_dead = "7" * 40
            proof_bytes = b"example : True := trivial\n"
            kproof_bytes = b"KPRF\x01\x00\x01\x02\x03"
            with sqlite3.connect(str(wh_db)) as wconn:
                event_jobs.initialize(wconn)
                jenkins_dispatch.initialize(wconn)
                wconn.execute(
                    "INSERT INTO ci_jobs VALUES (1, 'authoritative', ?, 0, ?, 'u1')",
                    (head_dead, f"bundle:slow:{head_dead}"),
                )
                wconn.execute("INSERT INTO jenkins_dispatches VALUES (1, 'ci', NULL, NULL, 'SUPERSEDED')")
            ticket_fast = {
                "v": 1, "submission_id": head_dead,
                "source_sha256": hashlib.sha256(proof_bytes).hexdigest(),
                "kproof_sha256": hashlib.sha256(kproof_bytes).hexdigest(),
                "expires_at": int(time.time()) + 300,
                "gap": "L-wh", "handle": "alice", "kind": "prove",
                "module": "Mod.WH", "statement_sha256": "a" * 64, "throttled": False,
            }
            blob = webhook_mod.pack_submission_bundle(proof_bytes, kproof_bytes)
            replies = []
            handler = SimpleNamespace(
                path="/submissions/upload",
                server=SimpleNamespace(database=str(wh_db), desk_secret=WEBHOOK_SECRET, submissions_dir=wh_subs),
                headers={
                    "Content-Length": str(len(blob)),
                    "X-Goldbach-Upload-Ticket": make_upload_ticket(WEBHOOK_SECRET, ticket_fast),
                },
                rfile=BytesIO(blob),
                connection=SimpleNamespace(settimeout=lambda _t: None),
                respond_json=lambda status, body: replies.append((status, body)),
            )
            webhook_mod.Receiver.do_PUT(handler)
            self.assertEqual(len(replies), 1)
            self.assertEqual(replies[0][0], 409)
            self.assertFalse(replies[0][1]["accepted"])
            self.assertEqual(replies[0][1]["error"], "submission_superseded")

            # 7) Desk /api/desk/supersede rejects omitted kind/module/statement_sha256 (no wildcard).
            desk = Desk(
                root / "desk_v6.db",
                [{"id": "L-v6", "module": "Mod.V6", "file": "lean/Mod/V6.lean", "statement": "True", "kind": "prove"}],
                secret=secret, slug="goldbach",
            )
            bad_body = {"pr": 0, "gap": "L-v6", "head": "1" * 40, "handle": "alice", "superseded_head": "2" * 40}
            bad_raw = json.dumps(bad_body).encode("utf-8")
            bad_sig = "sha256=" + hmac.new(secret, bad_raw, hashlib.sha256).hexdigest()
            st, _ = desk.dispatch("/api/desk/supersede", bad_body, {"X-Goldbach-Signature": bad_sig}, "127.0.0.1", bad_raw)
            self.assertEqual(st, 400)

            # 8) 200-job backlog with complete ci_job_metadata (shared=0) performs 0 ticket.json reads inside BEGIN IMMEDIATE.
            db_io = sqlite3.connect(":memory:")
            event_jobs.initialize(db_io)
            jenkins_dispatch.initialize(db_io)
            io_subs = root / "io_subs"
            for i in range(1, 201):
                self._write_bundle(db_io, io_subs, i, "alice", f"L-io-{i}", module=f"Mod.IO{i}")
            with db_io:
                db_io.execute("UPDATE ci_job_metadata SET shared=0")
            reads = [0, 0]
            raw_read_text = Path.read_text

            def count_reads(path_obj, *args, **kwargs):
                if path_obj.name == "ticket.json":
                    reads[int(db_io.in_transaction)] += 1
                return raw_read_text(path_obj, *args, **kwargs)

            cl_io = MagicMock()
            cl_io.enqueue.return_value = 1
            with patch.object(Path, "read_text", autospec=True, side_effect=count_reads):
                jenkins_dispatch.dispatch(db_io, cl_io, {"authoritative": "ci"}, submissions_dir=io_subs)
            self.assertEqual(cl_io.enqueue.call_count, 9)
            self.assertEqual(reads, [0, 0])
            db_io.close()

            # 9) failure_archive preserves SUPERSEDED row when desk_runs has run_id=0.
            arc_root = root / "arc_v6"
            arc_root.mkdir(mode=0o700)
            (arc_root / ".pending").mkdir(mode=0o700)
            p0 = arc_root / ".pending" / "1"
            p0.mkdir(mode=0o700)
            (p0 / "context.json").write_text("{}", encoding="utf-8")
            db_f = sqlite3.connect(":memory:")
            event_jobs.initialize(db_f)
            jenkins_dispatch.initialize(db_f)
            desk_outbox.initialize(db_f)
            failure_archive.setup(db_f)
            with db_f:
                db_f.execute("INSERT INTO ci_jobs VALUES (1, 'authoritative', ?, 0, 'bundle:slow', 'u')", ("1" * 40,))
                db_f.execute("INSERT INTO jenkins_dispatches VALUES (1, 'ci', NULL, NULL, 'SUPERSEDED')")
                db_f.execute("INSERT INTO desk_runs VALUES (1, 0)")
                db_f.execute("INSERT INTO failure_archive_queue VALUES (1, 1700000000, 0)")
            with patch.dict(os.environ, {"GOLDBACH_FAILURE_ARCHIVE": str(arc_root)}):
                failure_archive.reconcile(db_f, submissions)
            self.assertEqual(db_f.execute("SELECT done FROM failure_archive_queue WHERE job_id=1").fetchone()[0], 0)
            self.assertTrue(p0.is_dir())
            db_f.close()

    def test_v7_regressions_missing_ticket_gc_incomplete_target_utf8_open_tx_and_dead_retry(self):
        """v7 regressions (2 P1s + 4 P2s):
        1) GC preserves directory when ticket.json is missing.
        2) Legacy private bundles missing statement_sha256 are never deduplicated against each other.
        3) UnicodeDecodeError in Desk reply backs off row 1 without aborting row 2.
        4) prune_stale_submissions refuses to delete when caller holds an open BEGIN DEFERRED transaction.
        5) Concurrent candidate with empty legacy ci_job_metadata handle/gap still falls back to ticket.json.
        6) Retrying a dead SUPERSEDED head whose directory was already GC'd returns 409 without restoring proof.lean.
        """
        from types import SimpleNamespace
        from test_private_pipeline import receive_webhook as webhook_mod, make_upload_ticket, SECRET as WEBHOOK_SECRET

        secret = b"desk-secret-32-bytes-minimum-key!!"
        future_now = time.time() + 25 * 3600
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            submissions = root / "submissions"
            submissions.mkdir(mode=0o700, parents=True)

            # 1 & 4) Missing ticket.json kept by GC; open BEGIN DEFERRED transaction blocks GC.
            db_path = root / "gc.db"
            db = sqlite3.connect(str(db_path), timeout=15)
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)
            desk_outbox.initialize(db)
            h_noticket = self._write_bundle(db, submissions, 1, "alice", "L-nt", module="Mod.NT")
            h_opentx = self._write_bundle(db, submissions, 2, "alice", "L-ot", module="Mod.OT")
            with db:
                for jid, h in ((1, h_noticket), (2, h_opentx)):
                    db.execute("INSERT INTO jenkins_dispatches VALUES (?, 'ci', NULL, NULL, 'SUPERSEDED')", (jid,))
                    db.execute(
                        """INSERT INTO jenkins_dispatch_superseded
                           (old_job_id, new_job_id, pr, old_head, new_head, handle, gap,
                            task_kind, module, statement_sha256, notified, protected)
                           VALUES (?, 99, 0, ?, ?, 'alice', 'L-nt', 'prove', 'Mod.NT', ?, 1, 0)""",
                        (jid, h, "9" * 40, "a" * 64),
                    )
            (submissions / h_noticket / "ticket.json").unlink()
            # Open a DEFERRED read transaction -> GC must fail closed (0 deleted).
            db.execute("BEGIN DEFERRED")
            db.execute("SELECT 1 FROM ci_jobs LIMIT 1").fetchone()
            self.assertEqual(desk_outbox.prune_stale_submissions(db, submissions, now=future_now), 0)
            self.assertTrue((submissions / h_opentx).is_dir())
            db.rollback()
            # Once idle, h_opentx (with valid ticket) is pruned while h_noticket (missing ticket) stays.
            self.assertEqual(desk_outbox.prune_stale_submissions(db, submissions, now=future_now), 1)
            self.assertTrue((submissions / h_noticket).is_dir())
            self.assertFalse((submissions / h_opentx).exists())
            db.close()

            # 2) Legacy private bundles missing statement_sha256 are NOT deduplicated.
            db_inc = sqlite3.connect(":memory:")
            event_jobs.initialize(db_inc)
            jenkins_dispatch.initialize(db_inc)
            self._write_bundle(db_inc, submissions, 11, "alice", "L-inc", module="Mod.Inc", statement_sha256="")
            self._write_bundle(db_inc, submissions, 12, "alice", "L-inc", module="Mod.Inc", statement_sha256="")
            enq_inc = []
            cl_inc = MagicMock()
            cl_inc.enqueue.side_effect = lambda name, params: enq_inc.append(params["CI_JOB_ID"]) or 1
            jenkins_dispatch.dispatch(db_inc, cl_inc, {"authoritative": "ci"}, submissions_dir=submissions)
            self.assertEqual(enq_inc, [11, 12])
            self.assertEqual(
                db_inc.execute("SELECT count(*) FROM jenkins_dispatches WHERE result='SUPERSEDED'").fetchone()[0],
                0,
            )
            db_inc.close()

            # 3) UnicodeDecodeError on row 1 backs off cleanly and still processes row 2.
            db_u = sqlite3.connect(":memory:")
            event_jobs.initialize(db_u)
            jenkins_dispatch.initialize(db_u)
            desk_outbox.initialize(db_u)
            with db_u:
                for jid, h in ((1, "1" * 40), (2, "2" * 40)):
                    db_u.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, 'u')", (jid, h, f"bundle:slow:{h}"))
                    db_u.execute("INSERT INTO jenkins_dispatches VALUES (?, 'ci', NULL, NULL, 'SUPERSEDED')", (jid,))
                    db_u.execute(
                        """INSERT INTO jenkins_dispatch_superseded
                           (old_job_id, new_job_id, pr, old_head, new_head, handle, gap,
                            task_kind, module, statement_sha256)
                           VALUES (?, 9, 0, ?, ?, 'alice', 'L-u', 'prove', 'Mod.U', ?)""",
                        (jid, h, "9" * 40, "a" * 64),
                    )
            calls = []

            def flaky_utf8(url, sec, **kwargs):
                calls.append(kwargs["head"])
                if kwargs["head"] == "1" * 40:
                    raise UnicodeDecodeError("utf-8", b"\xff", 0, 1, "invalid start byte")
                return {"stored": True, "released": 1, "protected": False}

            with patch.object(desk_outbox, "report_superseded", side_effect=flaky_utf8):
                desk_outbox.reconcile_superseded(db_u, "https://desk.example/api/verdict", secret)
            self.assertEqual(calls, ["1" * 40, "2" * 40])
            self.assertEqual(
                db_u.execute("SELECT old_job_id, notified, retries, error FROM jenkins_dispatch_superseded ORDER BY old_job_id").fetchall(),
                [(1, 0, 1, "UnicodeDecodeError"), (2, 1, 0, None)],
            )
            db_u.close()

            # 5) Concurrent candidate with empty legacy ci_job_metadata handle still falls back to ticket.json.
            db_pre = sqlite3.connect(str(root / "pre.db"), timeout=15)
            db_pre2 = sqlite3.connect(str(root / "pre.db"), timeout=15)
            event_jobs.initialize(db_pre)
            jenkins_dispatch.initialize(db_pre)
            self._write_bundle(db_pre, submissions, 1, "alice", "L-pre", lane="slow", module="Mod.Pre")
            injected = False

            def inject_empty_meta_candidate(job_id, kind, sha, pr, name):
                nonlocal injected
                if job_id == 1 and not injected:
                    injected = True
                    self._write_bundle(db_pre2, submissions, 2, "alice", "L-pre", lane="fast", module="Mod.Pre", write_metadata=False)
                    with db_pre2:
                        db_pre2.execute(
                            "INSERT INTO ci_job_metadata (job_id, handle, gap) VALUES (2, '', '')"
                        )
                return True

            enq_pre = []
            cl_pre = MagicMock()
            cl_pre.enqueue.side_effect = lambda name, params: enq_pre.append(params["CI_JOB_ID"]) or 1
            jenkins_dispatch.dispatch(
                db_pre, cl_pre, {"authoritative": "ci"}, prepare=inject_empty_meta_candidate, submissions_dir=submissions,
            )
            self.assertEqual(enq_pre, [])
            self.assertEqual(
                db_pre.execute("SELECT result FROM jenkins_dispatches WHERE job_id=1").fetchone()[0],
                "SUPERSEDED",
            )
            db_pre.close()
            db_pre2.close()

            # 6) Retrying a dead SUPERSEDED head whose dir was already GC'd returns 409 without restoring proof.lean.
            wh_db = root / "wh_dead.db"
            wh_subs = root / "wh_dead_subs"
            head_gc = "8" * 40
            proof_bytes = b"example : True := trivial\n"
            with sqlite3.connect(str(wh_db)) as wconn:
                event_jobs.initialize(wconn)
                jenkins_dispatch.initialize(wconn)
                wconn.execute(
                    "INSERT INTO ci_jobs VALUES (1, 'authoritative', ?, 0, ?, 'u1')",
                    (head_gc, f"bundle:slow:{head_gc}"),
                )
                wconn.execute("INSERT INTO jenkins_dispatches VALUES (1, 'ci', NULL, NULL, 'SUPERSEDED')")
            ticket_retry = {
                "v": 1, "submission_id": head_gc,
                "source_sha256": hashlib.sha256(proof_bytes).hexdigest(),
                "expires_at": int(time.time()) + 300,
                "gap": "L-gc", "handle": "alice", "kind": "prove",
                "module": "Mod.GC", "statement_sha256": "a" * 64, "throttled": False,
            }
            blob = webhook_mod.pack_submission_bundle(proof_bytes)
            replies = []
            handler = SimpleNamespace(
                path="/submissions/upload",
                server=SimpleNamespace(database=str(wh_db), desk_secret=WEBHOOK_SECRET, submissions_dir=wh_subs),
                headers={
                    "Content-Length": str(len(blob)),
                    "X-Goldbach-Upload-Ticket": make_upload_ticket(WEBHOOK_SECRET, ticket_retry),
                },
                rfile=BytesIO(blob),
                connection=SimpleNamespace(settimeout=lambda _t: None),
                respond_json=lambda status, body: replies.append((status, body)),
            )
            webhook_mod.Receiver.do_PUT(handler)
            self.assertEqual(replies[0][0], 409)
            self.assertFalse((wh_subs / head_gc).exists())

    def test_v8_regressions_whitespace_metadata_and_gc_upload_interleaving(self):
        """v8 regressions:
        1) Legacy ci_job_metadata with whitespace-only statement_sha256 (shared=0) falls back to ticket.json
           so distinct statement_sha256 submissions are not deduplicated.
        2) Legacy ci_job_metadata with whitespace-only handle/gap falls back to ticket.json in concurrent check.
        3) GC finishing between receive-webhook's two final_dir.exists() checks (or probe_db sqlite3.Error)
           leaves no restored directory after returning 409 / 503.
        """
        from types import SimpleNamespace
        from test_private_pipeline import receive_webhook as webhook_mod, make_upload_ticket, SECRET as WEBHOOK_SECRET

        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            submissions = root / "submissions"
            submissions.mkdir(mode=0o700, parents=True)

            # 1) Whitespace-only statement_sha256 with shared=0 must NOT take fast-path or dedup distinct statements.
            db_ws = sqlite3.connect(":memory:")
            event_jobs.initialize(db_ws)
            jenkins_dispatch.initialize(db_ws)
            self._write_bundle(db_ws, submissions, 1, "alice", "L-ws", module="Mod.WS", statement_sha256="1" * 64)
            self._write_bundle(db_ws, submissions, 2, "alice", "L-ws", module="Mod.WS", statement_sha256="2" * 64)
            with db_ws:
                db_ws.execute("UPDATE ci_job_metadata SET statement_sha256='   ', shared=0")
            enq_ws = []
            cl_ws = MagicMock()
            cl_ws.enqueue.side_effect = lambda name, params: enq_ws.append(params["CI_JOB_ID"]) or 1
            jenkins_dispatch.dispatch(db_ws, cl_ws, {"authoritative": "ci"}, submissions_dir=submissions)
            self.assertEqual(enq_ws, [1, 2])
            self.assertEqual(
                db_ws.execute("SELECT count(*) FROM jenkins_dispatches WHERE result='SUPERSEDED'").fetchone()[0],
                0,
            )
            db_ws.close()

            # 2) Whitespace-only handle/gap in concurrent candidate falls back to ticket.json and supersedes #1.
            db_c1 = sqlite3.connect(str(root / "ws_conc.db"), timeout=15)
            db_c2 = sqlite3.connect(str(root / "ws_conc.db"), timeout=15)
            event_jobs.initialize(db_c1)
            jenkins_dispatch.initialize(db_c1)
            self._write_bundle(db_c1, submissions, 1, "alice", "L-ws2", lane="slow", module="Mod.WS2")
            injected = False

            def inject_ws_meta(job_id, kind, sha, pr, name):
                nonlocal injected
                if job_id == 1 and not injected:
                    injected = True
                    self._write_bundle(db_c2, submissions, 2, "alice", "L-ws2", lane="fast", module="Mod.WS2", write_metadata=False)
                    with db_c2:
                        db_c2.execute("INSERT INTO ci_job_metadata (job_id, handle, gap) VALUES (2, '   ', '  ')")
                return True

            enq_c = []
            cl_c = MagicMock()
            cl_c.enqueue.side_effect = lambda name, params: enq_c.append(params["CI_JOB_ID"]) or 1
            jenkins_dispatch.dispatch(db_c1, cl_c, {"authoritative": "ci"}, prepare=inject_ws_meta, submissions_dir=submissions)
            self.assertEqual(enq_c, [])
            self.assertEqual(
                db_c1.execute("SELECT result FROM jenkins_dispatches WHERE job_id=1").fetchone()[0],
                "SUPERSEDED",
            )
            db_c1.close()
            db_c2.close()

            # 3a) GC runs right between receive-webhook's two final_dir.exists() checks -> 409 and directory stays gone.
            wh_db = root / "wh_interleave.db"
            wh_subs = root / "wh_interleave_subs"
            head_dead = "6" * 40
            proof_bytes = b"example : True := trivial\n"
            with sqlite3.connect(str(wh_db), timeout=15) as wconn:
                event_jobs.initialize(wconn)
                jenkins_dispatch.initialize(wconn)
                desk_outbox.initialize(wconn)
                self._write_bundle(wconn, wh_subs, 1, "alice", "L-il", module="Mod.IL")
                old_sha = f"{1:040x}"
                (wh_subs / old_sha).rename(wh_subs / head_dead)
                ticket_data = json.loads((wh_subs / head_dead / "ticket.json").read_text(encoding="utf-8"))
                ticket_data["submission_id"] = head_dead
                (wh_subs / head_dead / "ticket.json").write_text(json.dumps(ticket_data), encoding="utf-8")
                wconn.execute("UPDATE ci_jobs SET sha=?, trigger=? WHERE id=1", (head_dead, f"bundle:slow:{head_dead}"))
                wconn.execute("INSERT INTO jenkins_dispatches VALUES (1, 'ci', NULL, NULL, 'SUPERSEDED')")
                wconn.execute(
                    """INSERT INTO jenkins_dispatch_superseded
                       (old_job_id, new_job_id, pr, old_head, new_head, handle, gap,
                        task_kind, module, statement_sha256, notified, protected)
                       VALUES (1, 2, 0, ?, ?, 'alice', 'L-il', 'prove', 'Mod.IL', ?, 1, 0)""",
                    (head_dead, "9" * 40, "a" * 64),
                )
            ticket_retry = {
                "v": 1, "submission_id": head_dead,
                "source_sha256": hashlib.sha256(proof_bytes).hexdigest(),
                "expires_at": int(time.time()) + 300,
                "gap": "L-il", "handle": "alice", "kind": "prove",
                "module": "Mod.IL", "statement_sha256": "a" * 64, "throttled": False,
            }
            blob = webhook_mod.pack_submission_bundle(proof_bytes)
            orig_exists = Path.exists
            seen_final_checks = 0

            def interleave_gc_on_first_check(path_obj):
                nonlocal seen_final_checks
                res = orig_exists(path_obj)
                if path_obj == (wh_subs / head_dead):
                    seen_final_checks += 1
                    if seen_final_checks == 1 and res:
                        with sqlite3.connect(str(wh_db), timeout=15) as gc_conn:
                            self.assertEqual(
                                desk_outbox.prune_stale_submissions(gc_conn, wh_subs, now=time.time() + 25 * 3600),
                                1,
                            )
                return res

            replies = []
            handler = SimpleNamespace(
                path="/submissions/upload",
                server=SimpleNamespace(database=str(wh_db), desk_secret=WEBHOOK_SECRET, submissions_dir=wh_subs),
                headers={
                    "Content-Length": str(len(blob)),
                    "X-Goldbach-Upload-Ticket": make_upload_ticket(WEBHOOK_SECRET, ticket_retry),
                },
                rfile=BytesIO(blob),
                connection=SimpleNamespace(settimeout=lambda _t: None),
                respond_json=lambda status, body: replies.append((status, body)),
            )
            with patch.object(Path, "exists", autospec=True, side_effect=interleave_gc_on_first_check):
                webhook_mod.Receiver.do_PUT(handler)
            self.assertEqual(replies[0][0], 409)
            self.assertFalse((wh_subs / head_dead).exists())

            # 3b) Transient sqlite3.Error during probe_db returns 503 without promoting stage_dir.
            replies_err = []
            handler_err = SimpleNamespace(
                path="/submissions/upload",
                server=SimpleNamespace(database=str(wh_db), desk_secret=WEBHOOK_SECRET, submissions_dir=wh_subs),
                headers={
                    "Content-Length": str(len(blob)),
                    "X-Goldbach-Upload-Ticket": make_upload_ticket(WEBHOOK_SECRET, ticket_retry),
                },
                rfile=BytesIO(blob),
                connection=SimpleNamespace(settimeout=lambda _t: None),
                respond_json=lambda status, body: replies_err.append((status, body)),
            )
            with patch.object(webhook_mod.sqlite3, "connect", side_effect=sqlite3.OperationalError("locked")):
                webhook_mod.Receiver.do_PUT(handler_err)
            self.assertEqual(replies_err[0][0], 503)
            self.assertFalse((wh_subs / head_dead).exists())

    def test_v9_regressions_unsettled_original_preserved_post_503_reclaim_and_partial_trash_sweep(self):
        """v9 regressions (1 P1 + 2 P2):
        1) P1: Upload 1 promotes dir, Upload 2 gets 202, B supersedes A (notified=0, protected=1);
           Upload 1 returns 409 and MUST preserve final_dir (proof.lean + ticket.json) until Desk settles.
        2) P2: After real GC, Upload 1 promotes during interleaving then hits write-lock 503;
           subsequent retry returns 409 and reclaims final_dir immediately.
        3) P2: Partial rmtree I/O failure on proof.lean still atomically removes final_dir to .trash-*,
           and the next prune_stale_submissions sweeps .trash-* leaving zero residual files.
        """
        from types import SimpleNamespace
        from test_private_pipeline import receive_webhook as webhook_mod, make_upload_ticket, SECRET as WEBHOOK_SECRET

        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            proof_bytes = b"example : True := trivial\n"

            def make_handler(db_path, subs_dir, ticket_dict, blob_bytes, replies_out):
                return SimpleNamespace(
                    path="/submissions/upload",
                    server=SimpleNamespace(database=str(db_path), desk_secret=WEBHOOK_SECRET, submissions_dir=subs_dir),
                    headers={
                        "Content-Length": str(len(blob_bytes)),
                        "X-Goldbach-Upload-Ticket": make_upload_ticket(WEBHOOK_SECRET, ticket_dict),
                    },
                    rfile=BytesIO(blob_bytes),
                    connection=SimpleNamespace(settimeout=lambda _t: None),
                    respond_json=lambda status, body: replies_out.append((status, body)),
                )

            # 1) P1: Unsettled (notified=0, protected=1) original preserved when first upload resumes after retry+supersede.
            db1 = root / "p1.db"
            subs1 = root / "subs1"
            head_a, head_b = "a" * 40, "b" * 40
            ticket_a = {
                "v": 1, "submission_id": head_a,
                "source_sha256": hashlib.sha256(proof_bytes).hexdigest(),
                "expires_at": int(time.time()) + 300,
                "gap": "L-p1", "handle": "alice", "kind": "prove",
                "module": "Mod.P1", "statement_sha256": "a" * 64, "throttled": False,
            }
            ticket_b = dict(ticket_a, submission_id=head_b)
            blob = webhook_mod.pack_submission_bundle(proof_bytes)
            orig_rename = Path.rename
            intercepted = False

            def after_first_promote_run_retry_and_supersede(path_obj, target):
                nonlocal intercepted
                res = orig_rename(path_obj, target)
                if not intercepted and target == (subs1 / head_a):
                    intercepted = True
                    r2 = []
                    webhook_mod.Receiver.do_PUT(make_handler(db1, subs1, ticket_a, blob, r2))
                    self.assertEqual(r2[0][0], 202)
                    rb = []
                    webhook_mod.Receiver.do_PUT(make_handler(db1, subs1, ticket_b, blob, rb))
                    self.assertEqual(rb[0][0], 202)
                    with sqlite3.connect(str(db1), timeout=15) as dconn:
                        jenkins_dispatch.initialize(dconn)
                        cl = MagicMock()
                        cl.enqueue.return_value = 1
                        jenkins_dispatch.dispatch(dconn, cl, {"authoritative": "ci"}, submissions_dir=subs1)
                return res

            r1 = []
            with patch.object(Path, "rename", autospec=True, side_effect=after_first_promote_run_retry_and_supersede):
                webhook_mod.Receiver.do_PUT(make_handler(db1, subs1, ticket_a, blob, r1))
            self.assertEqual(r1[0][0], 409)
            self.assertTrue((subs1 / head_a / "proof.lean").is_file())
            self.assertTrue((subs1 / head_a / "ticket.json").is_file())

            # 2) Fresh settled originals (<24h, pruned=0) MUST keep their 24h retention on 409 retry (both fast & slow lanes);
            # once real 24h GC marks pruned=1, a post-503 recreated orphan IS reclaimed cleanly on next 409 retry.
            db2 = root / "p2.db"
            subs2 = root / "subs2"
            head_c, head_fast = "c" * 40, "d" * 40
            kproof_bytes = b"KPRF\x01\x00\x01\x02\x03"
            ticket_c = dict(ticket_a, submission_id=head_c)
            ticket_fast = dict(
                ticket_a,
                submission_id=head_fast,
                kproof_sha256=hashlib.sha256(kproof_bytes).hexdigest(),
            )
            blob_fast = webhook_mod.pack_submission_bundle(proof_bytes, kproof_bytes)
            with sqlite3.connect(str(db2), timeout=15) as c2:
                event_jobs.initialize(c2)
                jenkins_dispatch.initialize(c2)
                desk_outbox.initialize(c2)
                c2.execute("INSERT INTO ci_jobs VALUES (1, 'authoritative', ?, 0, ?, 'u1')", (head_c, f"bundle:slow:{head_c}"))
                c2.execute("INSERT INTO jenkins_dispatches VALUES (1, 'ci', NULL, NULL, 'SUPERSEDED')")
                c2.execute(
                    """INSERT INTO jenkins_dispatch_superseded
                       (old_job_id, new_job_id, pr, old_head, new_head, handle, gap,
                        task_kind, module, statement_sha256, notified, protected)
                       VALUES (1, 2, 0, ?, ?, 'alice', 'L-p1', 'prove', 'Mod.P1', ?, 1, 0)""",
                    (head_c, head_b, "a" * 64),
                )
                c2.execute("INSERT INTO ci_jobs VALUES (3, 'authoritative', ?, 0, ?, 'u3')", (head_fast, f"bundle:fast:{head_fast}"))
                c2.execute("INSERT INTO jenkins_dispatches VALUES (3, 'ci', NULL, NULL, 'SUPERSEDED')")
                c2.execute(
                    """INSERT INTO jenkins_dispatch_superseded
                       (old_job_id, new_job_id, pr, old_head, new_head, handle, gap,
                        task_kind, module, statement_sha256, notified, protected)
                       VALUES (3, 4, 0, ?, ?, 'alice', 'L-p1', 'prove', 'Mod.P1', ?, 1, 0)""",
                    (head_fast, head_b, "a" * 64),
                )
            for h, t, kp in ((head_c, ticket_c, None), (head_fast, ticket_fast, kproof_bytes)):
                (subs2 / h).mkdir(parents=True)
                (subs2 / h / "proof.lean").write_bytes(proof_bytes)
                if kp is not None:
                    (subs2 / h / "proof.kproof").write_bytes(kp)
                (subs2 / h / "ticket.json").write_text(json.dumps(t), encoding="utf-8")
            # At T=0 and T=23h, scheduled GC removes 0; 409 retries on both slow and fast lanes preserve all files.
            with sqlite3.connect(str(db2), timeout=15) as c2:
                self.assertEqual(desk_outbox.prune_stale_submissions(c2, subs2, now=time.time()), 0)
                self.assertEqual(desk_outbox.prune_stale_submissions(c2, subs2, now=time.time() + 23 * 3600), 0)
            for h, t, b_payload, has_kp in (
                (head_c, ticket_c, blob, False),
                (head_fast, ticket_fast, blob_fast, True),
            ):
                r_fresh = []
                webhook_mod.Receiver.do_PUT(make_handler(db2, subs2, t, b_payload, r_fresh))
                self.assertEqual(r_fresh[0][0], 409)
                self.assertTrue((subs2 / h / "proof.lean").is_file())
                self.assertTrue((subs2 / h / "ticket.json").is_file())
                if has_kp:
                    self.assertTrue((subs2 / h / "proof.kproof").is_file())
            # Now run real 24h GC -> removes both originals and sets pruned=1.
            with sqlite3.connect(str(db2), timeout=15) as c2:
                self.assertEqual(desk_outbox.prune_stale_submissions(c2, subs2, now=time.time() + 25 * 3600), 2)
                self.assertEqual(
                    c2.execute("SELECT old_job_id, pruned FROM jenkins_dispatch_superseded ORDER BY old_job_id").fetchall(),
                    [(1, 1), (3, 1)],
                )
            self.assertFalse((subs2 / head_c).exists())
            self.assertFalse((subs2 / head_fast).exists())
            # Simulate an orphan directory left behind by an interleaved 503 after real GC -> next 409 reclaims it.
            (subs2 / head_c).mkdir(parents=True)
            (subs2 / head_c / "proof.lean").write_bytes(proof_bytes)
            (subs2 / head_c / "ticket.json").write_text(json.dumps(ticket_c), encoding="utf-8")
            rc = []
            webhook_mod.Receiver.do_PUT(make_handler(db2, subs2, ticket_c, blob, rc))
            self.assertEqual(rc[0][0], 409)
            self.assertFalse((subs2 / head_c).exists())

            # 3) P2: Partial rmtree I/O failure still atomically removes final_dir to .trash-*, and GC sweeps .trash-*.
            (subs2 / head_c).mkdir(parents=True)
            (subs2 / head_c / "proof.lean").write_bytes(proof_bytes)
            (subs2 / head_c / "ticket.json").write_text(json.dumps(ticket_c), encoding="utf-8")
            rc2 = []
            real_rmtree = desk_outbox.shutil.rmtree

            def fail_trash_rmtree(path_arg, *args, **kwargs):
                if Path(path_arg).name.startswith(".trash-"):
                    raise PermissionError("proof.lean busy")
                return real_rmtree(path_arg, *args, **kwargs)

            with patch.object(desk_outbox.shutil, "rmtree", side_effect=fail_trash_rmtree):
                webhook_mod.Receiver.do_PUT(make_handler(db2, subs2, ticket_c, blob, rc2))
            self.assertEqual(rc2[0][0], 409)
            self.assertFalse((subs2 / head_c).exists())
            trash_entries = [p for p in subs2.iterdir() if p.name.startswith(".trash-")]
            self.assertEqual(len(trash_entries), 1)
            with sqlite3.connect(str(db2), timeout=15) as c2:
                desk_outbox.prune_stale_submissions(c2, subs2)
            self.assertEqual([p for p in subs2.iterdir() if p.name.startswith(".trash-")], [])


if __name__ == "__main__":
    unittest.main()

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

    def test_active_proof_registry_isolates_distinct_targets_and_shared_rewards(self):
        """v2 P1 #3: site_runner ActiveProofRegistry does not cancel prove vs cut or shared-reward bundles."""
        import site_runner

        reg = site_runner.ActiveProofRegistry()
        h1, h2 = "1" * 40, "2" * 40
        with reg.track(0, h1) as (_, cancel1), reg.track(0, h2) as (_, cancel2):
            reg.register_bundle("alice", "L-gap-1", h1, task_kind="prove", module="Mod.Task1", shared=False)
            reg.register_bundle("alice", "L-gap-1", h2, task_kind="cut", module="Mod.Cut2", shared=False)
            self.assertFalse(cancel1.is_set())
            self.assertFalse(cancel2.is_set())

        with reg.track(0, h1) as (_, cancel1), reg.track(0, h2) as (_, cancel2):
            reg.register_bundle("alice", "L-gap-1", h1, task_kind="prove", module="Mod.Task1", shared=True)
            reg.register_bundle("alice", "L-gap-1", h2, task_kind="prove", module="Mod.Task1", shared=True)
            self.assertFalse(cancel1.is_set())
            self.assertFalse(cancel2.is_set())

        with reg.track(0, h1) as (_, cancel1), reg.track(0, h2) as (_, cancel2):
            reg.register_bundle("alice", "L-gap-1", h1, task_kind="prove", module="Mod.Task1", shared=False)
            reg.register_bundle("alice", "L-gap-1", h2, task_kind="prove", module="Mod.Task1", shared=False)
            self.assertTrue(cancel1.is_set())
            self.assertFalse(cancel2.is_set())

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

    def test_outbox_404_protected_deferred_archive_and_rmtree_oserror_retry(self):
        """v2 P1 #4, P2 #5, P2 #6: protected Desk reply keeps files; 404/defer/OSError stay retryable."""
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
                       (old_job_id, new_job_id, pr, old_head, new_head, handle, gap)
                       VALUES (601, 602, 0, ?, ?, 'alice', 'L-p')""",
                    (old_sha, new_sha),
                )

            # 1) 404 from old Desk sends diagnostic once for pr=0, keeps notified=0 so upgrade retries supersede.
            with patch.object(
                desk_outbox, "report_superseded",
                side_effect=HTTPError("https://desk/api/desk/supersede", 404, "Not Found", {}, BytesIO(b"")),
            ), patch.object(desk_outbox, "report_diagnostic", return_value={"stored": True}) as diag_mock:
                desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", secret, submissions_dir=submissions)
            diag_mock.assert_called_once()
            row = db.execute(
                "SELECT notified, cleaned, diag_sent FROM jenkins_dispatch_superseded WHERE old_job_id=601"
            ).fetchone()
            self.assertEqual(row, (0, 0, 1))
            self.assertTrue((submissions / old_sha).is_dir())

            # 2) Stray failure_archive_queue row on SUPERSEDED job 601 does NOT wedge cleanup;
            # OSError during rmtree keeps cleaned=0 until retry succeeds.
            with db:
                db.execute("UPDATE jenkins_dispatch_superseded SET retry_at=0 WHERE old_job_id=601")
                db.execute("INSERT OR IGNORE INTO failure_archive_queue VALUES (601, 100, 0)")
            with patch.object(desk_outbox, "report_superseded", return_value={"stored": True, "released": 1, "protected": False}):
                with patch.object(desk_outbox.shutil, "rmtree", side_effect=PermissionError("read-only")):
                    desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", secret, submissions_dir=submissions)
            # Stray failure_archive_queue row on SUPERSEDED job 601 does NOT wedge cleanup; OSError keeps cleaned=0.
            self.assertEqual(
                db.execute("SELECT notified, cleaned FROM jenkins_dispatch_superseded WHERE old_job_id=601").fetchone(),
                (1, 0),
            )
            self.assertTrue((submissions / old_sha).is_dir())

            with db:
                db.execute("UPDATE jenkins_dispatch_superseded SET retry_at=0 WHERE old_job_id=601")
            desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", secret, submissions_dir=submissions)
            self.assertEqual(
                db.execute("SELECT cleaned FROM jenkins_dispatch_superseded WHERE old_job_id=601").fetchone()[0],
                1,
            )
            self.assertFalse((submissions / old_sha).exists())

            # 3) Missing "protected" key in older Desk HTTP 200 reply fails closed (keeps bundle on disk).
            v2_old = self._write_bundle(db, submissions, 605, "carol", "L-v2", module="Mod.V2")
            v2_new = self._write_bundle(db, submissions, 606, "carol", "L-v2", module="Mod.V2")
            with db:
                db.execute("INSERT INTO jenkins_dispatches VALUES (605, 'goldbach-formal-isolated', NULL, NULL, 'SUPERSEDED')")
                db.execute(
                    """INSERT INTO jenkins_dispatch_superseded
                       (old_job_id, new_job_id, pr, old_head, new_head, handle, gap)
                       VALUES (605, 606, 0, ?, ?, 'carol', 'L-v2')""",
                    (v2_old, v2_new),
                )
            with patch.object(desk_outbox, "report_superseded", return_value={"stored": True, "released": 0}):
                desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", secret, submissions_dir=submissions)
            self.assertEqual(
                db.execute("SELECT notified, cleaned, protected FROM jenkins_dispatch_superseded WHERE old_job_id=605").fetchone(),
                (1, 1, 1),
            )
            self.assertTrue((submissions / v2_old).is_dir())

            # 4) Protected Desk reply preserves the bundle directory on disk.
            prot_old = self._write_bundle(db, submissions, 603, "bob", "L-q", module="Mod.Q")
            prot_new = self._write_bundle(db, submissions, 604, "bob", "L-q", module="Mod.Q")
            with db:
                db.execute("INSERT INTO jenkins_dispatches VALUES (603, 'goldbach-formal-isolated', NULL, NULL, 'SUPERSEDED')")
                db.execute(
                    """INSERT INTO jenkins_dispatch_superseded
                       (old_job_id, new_job_id, pr, old_head, new_head, handle, gap)
                       VALUES (603, 604, 0, ?, ?, 'bob', 'L-q')""",
                    (prot_old, prot_new),
                )
            with patch.object(desk_outbox, "report_superseded", return_value={"stored": True, "released": 0, "protected": True}):
                desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", secret, submissions_dir=submissions)
            self.assertEqual(
                db.execute("SELECT notified, cleaned, protected FROM jenkins_dispatch_superseded WHERE old_job_id=603").fetchone(),
                (1, 1, 1),
            )
            self.assertTrue((submissions / prot_old).is_dir())
            db.close()

    def test_v3_regressions_three_bundles_already_claimed_fast_cross_round_and_runner_ordering(self):
        """v3 P1 #3, #4, #5 and P2 #1: 3 same-lane bundles, already-claimed fast, cross-round lane switch, runner order."""
        import site_runner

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

        # 4) ActiveProofRegistry: older job registering after newer job cancels older, not newer;
        # distinct statement_sha256 never cancel each other.
        reg = site_runner.ActiveProofRegistry()
        h1, h2 = "1" * 40, "2" * 40
        with reg.track(0, h1) as (_, c1), reg.track(0, h2) as (_, c2):
            reg.register_bundle("alice", "L-g", h2, task_kind="prove", module="M", statement_sha256="s1", job_id=2)
            reg.register_bundle("alice", "L-g", h1, task_kind="prove", module="M", statement_sha256="s1", job_id=1)
            self.assertTrue(c1.is_set())
            self.assertFalse(c2.is_set())

        with reg.track(0, h1) as (_, c1), reg.track(0, h2) as (_, c2):
            reg.register_bundle("alice", "L-g", h1, task_kind="prove", module="M", statement_sha256="s1", job_id=1)
            reg.register_bundle("alice", "L-g", h2, task_kind="prove", module="M", statement_sha256="s2", job_id=2)
            self.assertFalse(c1.is_set())
            self.assertFalse(c2.is_set())

    def test_v4_regressions_desk_rejects_pr_lock_fail_closed_legacy_protected_and_track_job_id(self):
        """v4 P1s: Desk rejects pr>0, lock open OSError retries instead of deleting unlocked,
        legacy migration defaults protected=1, and ActiveProofRegistry.track isolates same-head job_ids."""
        import site_runner
        from deploy.desk import Desk

        secret = b"desk-secret-32-bytes-minimum-key!!"
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            submissions = root / "submissions"

            # 1) Desk /api/desk/supersede rejects positive PR with HTTP 400.
            desk = Desk(
                root / "desk.db",
                [{
                    "id": "L-v4",
                    "module": "Conjectures.V4",
                    "file": "lean/Conjectures/V4.lean",
                    "statement": "True",
                    "kind": "prove",
                }],
                secret=secret,
                slug="goldbach",
            )
            body = {
                "pr": 501, "gap": "L-v4", "head": "1" * 40,
                "handle": "alice", "superseded_head": "2" * 40,
            }
            raw = json.dumps(body).encode("utf-8")
            sig = "sha256=" + hmac.new(secret, raw, hashlib.sha256).hexdigest()
            status, _ = desk.dispatch("/api/desk/supersede", body, {"X-Goldbach-Signature": sig}, "127.0.0.1", raw)
            self.assertEqual(status, 400)

            # 2) Lock open OSError keeps cleaned=0 instead of deleting unlocked.
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)
            desk_outbox.initialize(db)
            old_sha = self._write_bundle(db, submissions, 701, "alice", "L-v4", module="Conjectures.V4")
            new_sha = self._write_bundle(db, submissions, 702, "alice", "L-v4", module="Conjectures.V4")
            with db:
                db.execute("INSERT INTO jenkins_dispatches VALUES (701, 'goldbach-formal-isolated', NULL, NULL, 'SUPERSEDED')")
                db.execute(
                    """INSERT INTO jenkins_dispatch_superseded
                       (old_job_id, new_job_id, pr, old_head, new_head, handle, gap, notified, cleaned, protected)
                       VALUES (701, 702, 0, ?, ?, 'alice', 'L-v4', 1, 0, 0)""",
                    (old_sha, new_sha),
                )
            with patch.object(desk_outbox.os, "open", side_effect=PermissionError("lock denied")):
                desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", secret, submissions_dir=submissions)
            self.assertEqual(
                db.execute("SELECT cleaned FROM jenkins_dispatch_superseded WHERE old_job_id=701").fetchone()[0],
                0,
            )
            self.assertTrue((submissions / old_sha).is_dir())
            db.close()

            # 3) Legacy table without 'protected' migrates with DEFAULT 1 (fail-closed, keeps dir).
            db_leg = sqlite3.connect(":memory:")
            event_jobs.initialize(db_leg)
            db_leg.execute("""CREATE TABLE jenkins_dispatch_superseded (
                old_job_id INTEGER PRIMARY KEY, new_job_id INTEGER NOT NULL,
                pr INTEGER NOT NULL, old_head TEXT NOT NULL, new_head TEXT NOT NULL,
                handle TEXT NOT NULL, gap TEXT NOT NULL,
                retries INTEGER NOT NULL DEFAULT 0, retry_at INTEGER NOT NULL DEFAULT 0,
                notified INTEGER NOT NULL DEFAULT 0, cleaned INTEGER NOT NULL DEFAULT 0,
                error TEXT
            )""")
            leg_sha = "f" * 40
            (submissions / leg_sha).mkdir(parents=True, exist_ok=True)
            (submissions / leg_sha / "proof.lean").write_text("demo\n", encoding="utf-8")
            with db_leg:
                db_leg.execute(
                    """INSERT INTO jenkins_dispatch_superseded
                       (old_job_id, new_job_id, pr, old_head, new_head, handle, gap, notified, cleaned)
                       VALUES (801, 802, 0, ?, ?, 'alice', 'L-v4', 1, 0)""",
                    (leg_sha, new_sha),
                )
            desk_outbox.reconcile_superseded(db_leg, "https://desk.example/api/verdict", secret, submissions_dir=submissions)
            self.assertEqual(
                db_leg.execute("SELECT protected, cleaned FROM jenkins_dispatch_superseded WHERE old_job_id=801").fetchone(),
                (1, 1),
            )
            self.assertTrue((submissions / leg_sha).is_dir())
            db_leg.close()

        # 4) ActiveProofRegistry.track(..., job_id=...) isolates 1:A, 2:B, 3:A registered in order 3, 1, 2.
        reg = site_runner.ActiveProofRegistry()
        head_a, head_b = "a" * 40, "b" * 40
        with reg.track(0, head_a, job_id=1) as (_, c1), \
             reg.track(0, head_b, job_id=2) as (_, c2), \
             reg.track(0, head_a, job_id=3) as (_, c3):
            reg.register_bundle("alice", "L-g", head_a, task_kind="prove", module="M", statement_sha256="s", job_id=3)
            reg.register_bundle("alice", "L-g", head_a, task_kind="prove", module="M", statement_sha256="s", job_id=1)
            reg.register_bundle("alice", "L-g", head_b, task_kind="prove", module="M", statement_sha256="s", job_id=2)
            self.assertTrue(c1.is_set())
            self.assertTrue(c2.is_set())
            self.assertFalse(c3.is_set())

    def test_v4_regressions_failure_archive_superseded_and_formal_proof_cancel_and_shared_kproof(self):
        """v4 P1 #5/#6 & P2 #4: failure_archive converges on SUPERSEDED; formal_proof checks cancelled
        before authorize/KProof, preserves proof.kproof on DB-shared bundles, and handles positional-only on_bundle."""
        import threading
        import failure_archive
        import formal_proof

        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            archive_root = root / "failures"
            submissions = root / "submissions"
            submissions.mkdir(mode=0o700, parents=True)

            # 1) failure_archive.reconcile marks stray SUPERSEDED row done=1 and cleans .pending/<job>.
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)
            desk_outbox.initialize(db)
            failure_archive.setup(db)
            sha = "e" * 40
            with db:
                db.execute(
                    "INSERT INTO ci_jobs(id, kind, sha, pr, trigger, source_delivery) VALUES (901, 'authoritative', ?, 0, ?, 'u')",
                    (sha, f"bundle:slow:{sha}"),
                )
                db.execute("INSERT INTO jenkins_dispatches VALUES (901, 'goldbach-formal-isolated', NULL, NULL, 'SUPERSEDED')")
                db.execute("INSERT INTO failure_archive_queue(job_id, observed_at, done) VALUES (901, 1700000000, 0)")
            pending_dir = archive_root / ".pending" / "901"
            archive_root.mkdir(mode=0o700)
            (archive_root / ".pending").mkdir(mode=0o700)
            pending_dir.mkdir(mode=0o700)
            (pending_dir / "context.json").write_text("{}", encoding="utf-8")
            with patch.dict(os.environ, {"GOLDBACH_FAILURE_ARCHIVE": str(archive_root)}):
                failure_archive.reconcile(db, submissions)
            self.assertEqual(
                db.execute("SELECT done FROM failure_archive_queue WHERE job_id=901").fetchone()[0],
                1,
            )
            self.assertFalse(pending_dir.exists())
            db.close()

            # 2) formal_proof._judge_bundle: positional-only on_bundle sets cancelled -> ProofCancelled before authorize.
            db2 = sqlite3.connect(":memory:")
            event_jobs.initialize(db2)
            desk_outbox.initialize(db2)
            with db2:
                db2.execute(
                    """INSERT INTO reward_intake(submission, gap, source_sha256, received_at, job_id, shared)
                       VALUES (?, 'L-1', ?, 1700000000, 903, 1)""",
                    (sha, "0" * 64),
                )
            bundle_dir = submissions / sha
            bundle_dir.mkdir(mode=0o700)
            (bundle_dir / "proof.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
            (bundle_dir / "proof.kproof").write_bytes(b"kproof-bytes")
            (bundle_dir / "ticket.json").write_text(
                json.dumps({
                    "handle": "alice", "github_uid": 1, "gap": "L-1",
                    "kind": "prove", "module": "M", "file": "lean/M.lean",
                    "statement": "True", "statement_sha256": "s" * 64,
                }),
                encoding="utf-8",
            )
            work = root / "work1"
            work.mkdir()
            cancelled = threading.Event()
            seen_pos = []

            def pos_only_on_bundle(h, g, head, /, task_kind=""):
                seen_pos.append((h, g, head, task_kind))
                cancelled.set()

            def fake_prepare(bdir, base, wdir):
                (wdir / "gap.id").write_text("L-1", encoding="utf-8")
                (wdir / "statement.txt").write_bytes(b"True")
                (wdir / "task.kind").write_text("prove", encoding="utf-8")
                (wdir / "pr.module").write_text("M", encoding="utf-8")
                (wdir / "proof.kproof").write_bytes(b"kproof-bytes")
                return "lean/M.lean"

            with patch.object(formal_proof, "precheck"), \
                 patch.object(formal_proof, "prepare_bundle", side_effect=fake_prepare), \
                 patch.object(formal_proof, "authorize") as mock_auth:
                with self.assertRaises(formal_proof.ProofCancelled):
                    formal_proof._judge_bundle(
                        db2, 902, 1001, sha, work, root, root, root / "own.sh",
                        desk_url="https://desk.example", secret=b"sec",
                        submissions_dir=str(submissions),
                        kproof_worker=None, slow_slots=None, throttled_slots=None,
                        on_container=None, cancelled=cancelled,
                        on_bundle=pos_only_on_bundle,
                    )
                mock_auth.assert_not_called()
            self.assertEqual(seen_pos, [("alice", "L-1", sha, "prove")])

            # 3) DB-only reward_intake.shared=1 preserves bundle_dir/proof.kproof even when ticket lacks shared_rewards.
            work2 = root / "work2"
            work2.mkdir()
            with patch.object(formal_proof, "precheck"), \
                 patch.object(formal_proof, "prepare_bundle", side_effect=fake_prepare), \
                 patch.object(formal_proof, "authorize"), \
                 patch.object(formal_proof, "source_verify", return_value={"ok": True}), \
                 patch.object(formal_proof, "_safe_desk_call"):
                formal_proof._judge_bundle(
                    db2, 903, 1002, sha, work2, root, root, root / "own.sh",
                    desk_url="https://desk.example", secret=b"sec",
                    submissions_dir=str(submissions),
                    kproof_worker=None, slow_slots=None, throttled_slots=None,
                    on_container=None, cancelled=None,
                )
            self.assertTrue((bundle_dir / "proof.kproof").is_file())
            self.assertFalse((work2 / "proof.kproof").exists())
            db2.close()


if __name__ == "__main__":
    unittest.main()

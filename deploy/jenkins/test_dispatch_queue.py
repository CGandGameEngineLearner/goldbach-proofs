import json
import os
import sqlite3
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import MagicMock, patch

import event_jobs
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
        # User A has 3 problems, User B has 1 problem, User C has 2 problems.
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

        # Pop 1: alice:G1, alice moves to back.
        self.assertEqual(policy.pop_next().job_id, 1)
        self.assertEqual(policy.user_order(), ["user:bob", "user:carol", "user:alice"])

        # Pop 2: bob:H1, bob's inner map becomes empty -> bob entry removed.
        self.assertEqual(policy.pop_next().job_id, 4)
        self.assertEqual(policy.user_order(), ["user:carol", "user:alice"])

        # Pop 3: carol:R1, carol moves to back.
        self.assertEqual(policy.pop_next().job_id, 5)
        self.assertEqual(policy.user_order(), ["user:alice", "user:carol"])

        # Bob submits again after eviction -> joins at the back of the outer ordered map.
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

        # In-place replacement keeps L-gap-1 ahead of L-gap-2 while running the latest job (13).
        self.assertEqual(policy.pop_next().job_id, 13)
        self.assertEqual(policy.pop_next().job_id, 11)
        self.assertTrue(policy.is_empty())

        # Out-of-order older job_id is treated as superseded rather than overwriting newer job.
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

    def test_snapshot_and_restore_preserves_round_robin_across_cycles(self):
        cycle1 = UserProblemRoundRobinPolicy()
        for job in (
            make_job(1, "user:alice", "A1"),
            make_job(2, "user:alice", "A2"),
            make_job(3, "user:bob", "B1"),
            make_job(4, "user:carol", "C1"),
        ):
            cycle1.enqueue(job)
        self.assertEqual(cycle1.pop_next().job_id, 1)
        saved = cycle1.snapshot_state()
        self.assertEqual(saved, {"user_order": ["user:bob", "user:carol", "user:alice"]})

        # Next oneshot cycle reloads remaining rows plus a new user dave, while carol already left.
        cycle2 = UserProblemRoundRobinPolicy()
        cycle2.restore_state(saved)
        for job in (
            make_job(2, "user:alice", "A2"),
            make_job(3, "user:bob", "B1"),
            make_job(5, "user:dave", "D1"),
        ):
            cycle2.enqueue(job)
        self.assertEqual(cycle2.user_order(), ["user:bob", "user:alice", "user:dave"])
        self.assertEqual(
            [cycle2.pop_next().job_id, cycle2.pop_next().job_id, cycle2.pop_next().job_id],
            [3, 2, 5],
        )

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
    def _write_bundle(self, db, submissions_dir, job_id, handle, gap, *, lane="slow", shared=False):
        sub = f"{job_id:040x}"
        bdir = Path(submissions_dir) / sub
        bdir.mkdir(parents=True, exist_ok=True)
        ticket = {
            "v": 1,
            "handle": handle,
            "gap": gap,
            "submission_id": sub,
            "shared_rewards": shared,
        }
        (bdir / "ticket.json").write_text(json.dumps(ticket), encoding="utf-8")
        with db:
            db.execute(
                "INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                (job_id, sub, f"bundle:{lane}:{sub}", f"upload:{sub}"),
            )
            if shared:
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

            # saladday floods G1 (3x, mixed case handle) and G2 (2x); shihaoyang0423 submits H1, H2; ranxu10 submits R1.
            self._write_bundle(db, submissions, 101, "saladday", "L-gap-1")
            self._write_bundle(db, submissions, 102, "SaladDay", "L-gap-1")
            self._write_bundle(db, submissions, 103, "saladday", "L-gap-2")
            self._write_bundle(db, submissions, 104, "saladday", "L-gap-1")
            self._write_bundle(db, submissions, 105, "saladday", "L-gap-2")
            self._write_bundle(db, submissions, 106, "shihaoyang0423", "L-gap-h1")
            self._write_bundle(db, submissions, 107, "shihaoyang0423", "L-gap-h2")
            self._write_bundle(db, submissions, 108, "ranxu10", "L-gap-r1")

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

            # Latest submission per (user, gap), fair round-robin across users.
            self.assertEqual(dispatched, [104, 106, 108, 105, 107])

            results = dict(db.execute("SELECT job_id, result FROM jenkins_dispatches").fetchall())
            self.assertEqual(results[101], "SUPERSEDED")
            self.assertEqual(results[102], "SUPERSEDED")
            self.assertEqual(results[103], "SUPERSEDED")
            for live_id in (104, 105, 106, 107, 108):
                self.assertIsNone(results[live_id])

            # reconcile() must ignore SUPERSEDED rows even after UNCONFIRMED_TTL.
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

    def test_cross_cycle_round_robin_persists_under_slot_contention(self):
        with tempfile.TemporaryDirectory() as folder:
            submissions = Path(folder) / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)

            # Occupy 8 of 9 slow slots so only 1 slow job can enter per cycle.
            for idx in range(1, 9):
                sub = f"{idx:040x}"
                with db:
                    db.execute(
                        "INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                        (idx, sub, f"bundle:slow:{sub}", f"upload:{sub}"),
                    )
                    db.execute(
                        "INSERT INTO jenkins_dispatches VALUES (?, 'goldbach-formal-isolated', ?, ?, NULL)",
                        (idx, 100 + idx, 200 + idx),
                    )

            # Pending queue: alice has 2 gaps, bob has 1 gap, carol has 2 gaps.
            self._write_bundle(db, submissions, 201, "alice", "L-a1")
            self._write_bundle(db, submissions, 202, "alice", "L-a2")
            self._write_bundle(db, submissions, 203, "bob", "L-b1")
            self._write_bundle(db, submissions, 204, "carol", "L-c1")
            self._write_bundle(db, submissions, 205, "carol", "L-c2")

            jobs_cfg = {"authoritative": "goldbach-formal-isolated"}
            dispatched = []
            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: (
                dispatched.append(params["CI_JOB_ID"]) or (500 + params["CI_JOB_ID"])
            )

            # Simulate 5 separate oneshot cycles, freeing 1 occupied slot before cycles 2..5.
            for step in range(5):
                if step > 0:
                    with db:
                        db.execute("UPDATE jenkins_dispatches SET result='SUCCESS' WHERE job_id=?", (step,))
                jenkins_dispatch.dispatch(db, client, jobs_cfg, submissions_dir=submissions)

            # Fair round-robin across separate cycles: alice -> bob -> carol -> alice -> carol.
            self.assertEqual(dispatched, [201, 203, 204, 202, 205])
            db.close()

    def test_shared_reward_submissions_are_not_superseded(self):
        with tempfile.TemporaryDirectory() as folder:
            submissions = Path(folder) / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)

            self._write_bundle(db, submissions, 301, "alice", "L-shared-gap", shared=True)
            self._write_bundle(db, submissions, 302, "alice", "L-shared-gap", shared=True)
            self._write_bundle(db, submissions, 303, "bob", "L-other-gap", shared=False)

            dispatched = []
            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: (
                dispatched.append(params["CI_JOB_ID"]) or (700 + params["CI_JOB_ID"])
            )
            jenkins_dispatch.dispatch(
                db, client,
                {"authoritative": "goldbach-formal-isolated"},
                submissions_dir=submissions,
            )
            self.assertEqual(dispatched, [301, 303, 302])
            self.assertEqual(
                db.execute("SELECT count(*) FROM jenkins_dispatches WHERE result='SUPERSEDED'").fetchone()[0],
                0,
            )
            db.close()

    def test_pr_authoritative_jobs_use_delivery_identity_and_fifo_fallback(self):
        db = sqlite3.connect(":memory:")
        event_jobs.initialize(db)
        jenkins_dispatch.initialize(db)
        db.execute("CREATE TABLE deliveries (id TEXT PRIMARY KEY, event TEXT NOT NULL, body BLOB NOT NULL)")

        def add_pr_job(job_id, pr, login, gap):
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

        add_pr_job(1, 501, "alice", "L-pr-a1")
        add_pr_job(2, 501, "alice", "L-pr-a1")  # duplicate for same (alice, L-pr-a1)
        add_pr_job(3, 502, "alice", "L-pr-a2")
        add_pr_job(4, 503, "bob", "L-pr-b1")

        dispatched = []
        client = MagicMock()
        client.enqueue.side_effect = lambda name, params: (
            dispatched.append(params["CI_JOB_ID"]) or (800 + params["CI_JOB_ID"])
        )
        jenkins_dispatch.dispatch(
            db, client,
            {"authoritative": "goldbach-formal-isolated", "authoritative-pr": "goldbach-formal-isolated"},
        )
        self.assertEqual(dispatched, [2, 4, 3])
        self.assertEqual(
            db.execute("SELECT result FROM jenkins_dispatches WHERE job_id=1").fetchone()[0],
            "SUPERSEDED",
        )
        db.close()

        # Explicit FIFO policy factory preserves all rows in FIFO order without superseding.
        db_fifo = sqlite3.connect(":memory:")
        event_jobs.initialize(db_fifo)
        jenkins_dispatch.initialize(db_fifo)
        db_fifo.execute("CREATE TABLE deliveries (id TEXT PRIMARY KEY, event TEXT NOT NULL, body BLOB NOT NULL)")
        for jid, pr, login, gap in (
            (1, 501, "alice", "L-pr-a1"),
            (2, 501, "alice", "L-pr-a1"),
            (3, 503, "bob", "L-pr-b1"),
        ):
            payload = {
                "issue": {"number": pr, "user": {"login": login}},
                "comment": {"id": 9000 + jid, "user": {"login": login}, "body": f"/goldbach-check {gap}"},
            }
            with db_fifo:
                db_fifo.execute("INSERT INTO deliveries VALUES (?, 'issue_comment', ?)",
                                (f"del-{jid}", json.dumps(payload).encode()))
                db_fifo.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, ?, ?, ?)",
                                (jid, f"{jid:040x}", pr, str(9000 + jid), f"del-{jid}"))
        fifo_order = []
        client_fifo = MagicMock()
        client_fifo.enqueue.side_effect = lambda name, params: (
            fifo_order.append(params["CI_JOB_ID"]) or (800 + params["CI_JOB_ID"])
        )
        jenkins_dispatch.dispatch(
            db_fifo, client_fifo,
            {"authoritative": "goldbach-formal-isolated", "authoritative-pr": "goldbach-formal-isolated"},
            policy_factory=lambda _lane: FifoQueuePolicy(),
        )
        self.assertEqual(fifo_order, [1, 2, 3])
        db_fifo.close()

    def test_file_backed_db_auto_resolves_submissions_and_superseded_ignores_failure_hooks(self):
        import desk_outbox
        import failure_archive

        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            db_path = root / "deliveries.db"
            submissions = root / "submissions"
            db = sqlite3.connect(str(db_path))
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)
            desk_outbox.initialize(db)
            failure_archive.setup(db)

            self._write_bundle(db, submissions, 401, "alice", "L-gap-x")
            self._write_bundle(db, submissions, 402, "alice", "L-gap-x")
            self._write_bundle(db, submissions, 403, "bob", "L-gap-y")
            # Non-authoritative job alongside authoritative bundles stays FIFO.
            with db:
                db.execute(
                    "INSERT INTO ci_jobs VALUES (404, 'site', ?, 0, '', 'push:1')",
                    ("4" * 40,),
                )

            dispatched = []
            client = MagicMock()
            client.enqueue.side_effect = lambda name, params: (
                dispatched.append((name, params["CI_JOB_ID"])) or (900 + params["CI_JOB_ID"])
            )
            # Omit submissions_dir explicitly to exercise auto-discovery next to deliveries.db.
            jenkins_dispatch.dispatch(
                db, client,
                {"authoritative": "goldbach-formal-isolated", "site": "goldbach-site-revision"},
            )
            self.assertEqual(
                dispatched,
                [
                    ("goldbach-formal-isolated", 402),
                    ("goldbach-formal-isolated", 403),
                    ("goldbach-site-revision", 404),
                ],
            )
            self.assertEqual(
                db.execute("SELECT result FROM jenkins_dispatches WHERE job_id=401").fetchone()[0],
                "SUPERSEDED",
            )
            # Neither failure_archive_queue nor desk_outbox should react to SUPERSEDED.
            desk_outbox.enqueue_runner_failures(db, since=0)
            self.assertEqual(db.execute("SELECT count(*) FROM failure_archive_queue").fetchone()[0], 0)
            self.assertEqual(db.execute("SELECT count(*) FROM desk_outbox").fetchone()[0], 0)
            db.close()


if __name__ == "__main__":
    unittest.main()

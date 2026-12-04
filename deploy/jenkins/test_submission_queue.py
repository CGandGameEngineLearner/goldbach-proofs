import json
import os
import sqlite3
import tempfile
import threading
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, closing
from pathlib import Path
from unittest.mock import Mock, patch

import assemble
import desk_outbox
import event_jobs
import formal_proof
import jenkins_dispatch
import submission_queue as queue
from source_admission import CAPACITY, ProofCancelled, Request, SourceBudget
from site_runner import ActiveProofRegistry


class SourceAdmissionTests(unittest.TestCase):
    def test_automatic_cut_assembly_shares_the_same_weighted_slots(self):
        budget = SourceBudget(memory=lambda: 248)
        with tempfile.TemporaryDirectory() as directory, ExitStack() as mocks:
            root = Path(directory)
            mocks.enter_context(patch("assemble.prepare_assembly", return_value=("key", "target", "source")))
            mocks.enter_context(patch("assemble.os.chown"))
            mocks.enter_context(patch("assemble.guard"))
            mocks.enter_context(patch("assemble.verify", side_effect=lambda *args: budget.used))
            for imports, units in [("Main", 3), ("ResearchSupport.Defs", 1)]:
                (root / "base-imports.txt").write_text(imports)
                result = assemble.assemble({"parent": "L-demo", "run": 1}, root, root, root, root, source_budget=budget)
                self.assertEqual(result["manifest"], units)
                self.assertEqual(budget.used, 0)

    def test_all_five_full_mixes_and_release_on_error(self):
        for grh in range(5):
            with self.subTest(grh=grh):
                budget = SourceBudget(memory=lambda: 248)
                with self.assertRaisesRegex(ValueError, "compile failed"), ExitStack() as stack:
                    for i in range(grh):
                        stack.enter_context(budget.slot(True, str(i)))
                    for i in range(12 - 3 * grh):
                        stack.enter_context(budget.slot(False, str(i)))
                    self.assertEqual(budget.used, CAPACITY)
                    with budget.changed:
                        self.assertIsNone(budget.next_request())
                    raise ValueError("compile failed")
                self.assertEqual((budget.used, budget.running, budget.waiting), (0, {}, []))

    def test_concurrent_fifth_grh_waits_and_cancellation_returns_all_units(self):
        budget = SourceBudget(memory=lambda: 248)
        stop, full = threading.Event(), threading.Event()
        cancel = threading.Event()

        def heavy(i):
            with budget.slot(True, str(i)):
                with budget.changed:
                    if budget.used == 12:
                        full.set()
                self.assertTrue(stop.wait(8))

        def extra():
            with budget.slot(True, "fifth", cancelled=cancel):
                self.fail("fifth heavy proof entered a full budget")

        with ThreadPoolExecutor(max_workers=5) as pool:
            heavy_jobs = [pool.submit(heavy, i) for i in range(4)]
            try:
                self.assertTrue(full.wait(5))
                fifth = pool.submit(extra)
                end = time.monotonic() + 5
                while time.monotonic() < end:
                    with budget.changed:
                        if budget.waiting:
                            self.assertEqual(budget.waiting[0].gap, "fifth")
                            cancel.set()
                            budget.changed.notify_all()
                            break
                    time.sleep(0.005)
                with self.assertRaises(ProofCancelled):
                    fifth.result(1)
            finally:
                stop.set()
            for task in heavy_jobs:
                task.result(2)
        self.assertEqual((budget.used, budget.running, budget.waiting), (0, {}, []))

    def test_physical_memory_backfill_priority_and_aging(self):
        memory, now = [63], [10]
        budget = SourceBudget(memory=lambda: memory[0], clock=lambda: now[0])
        heavy = Request(3, "busy", False, False, 0)
        ordinary = Request(1, "free", False, False, 1)
        fast = Request(1, "busy", True, False, 2)
        budget.waiting = [heavy, ordinary, fast]
        budget.running["busy"] = 1
        self.assertIs(budget.next_request(), fast)
        fast.fast = False
        self.assertIs(budget.next_request(), ordinary)
        now[0] = 61
        self.assertIsNone(budget.next_request())
        memory[0] = 64
        self.assertIs(budget.next_request(), heavy)
        heavy.throttled, budget.throttled = True, 2
        self.assertIs(budget.next_request(), ordinary)
        memory[0] = 31
        self.assertIsNone(budget.next_request())


class SubmissionOrderTests(unittest.TestCase):
    def setUp(self):
        self.db = self.enterContext(closing(sqlite3.connect(":memory:")))
        event_jobs.initialize(self.db)
        jenkins_dispatch.initialize(self.db)
        desk_outbox.initialize(self.db)
        self.tickets = {}
        self.snapshot = os.path.realpath(os.environ.get("GOLDBACH_TRUSTED_BASE", "/opt/goldbach-ci/proof-bases/current"))

    def receive(self, job, uid=7, version="a", desk="goldbach", gap="L-goldbach-demo", fast=False, units=1):
        head = f"{job:040x}"
        ticket = {"github_uid": uid, "problem": desk, "statement_sha256": version * 64}
        with self.db:
            trigger = f"bundle:{'fast' if fast else 'slow'}:{head}"
            self.db.execute("INSERT INTO ci_jobs VALUES(?,'authoritative',?,0,?,?)", (job, head, trigger, "upload:" + head))
            self.db.execute("""INSERT INTO reward_intake(submission,gap,source_sha256,received_at,job_id,shared)
                               VALUES(?,?,?,1000,?,0)""", (head, gap, "a" * 64, job))
            queue.remember(self.db, head, ticket)
            self.db.execute("INSERT INTO proof_weights VALUES(?,?,?)", (job, self.snapshot, units))
        self.tickets[job] = ticket
        return head

    def qualify(self, job):
        return queue.qualify(self.db, job, f"{job:040x}", self.tickets[job])

    def complete(self, job, verdict):
        run = event_jobs.desk_run_id(self.db, job)
        desk_outbox.enqueue(self.db, {"run_id": run, "run_attempt": 1, "verdict": verdict})
        return run

    def test_latest_eligible_receipt_wins_even_when_dispatched_in_reverse(self):
        old = self.receive(90)
        mid = self.receive(50)
        new = self.receive(31, fast=True)
        other = self.receive(2, uid=8)
        updated = self.receive(3, version="b")
        self.receive(4, desk="erdos")
        self.receive(5, gap="L-goldbach-other")
        self.assertCountEqual(self.qualify(31), [old, mid])
        self.assertEqual(self.qualify(90), [])
        for job in (2, 3, 4, 5):
            self.assertEqual(self.qualify(job), [])
        self.assertEqual([queue.upload_receipt(self.db, h)["state"] for h in (old, mid, new, other, updated)],
                         ["superseded", "superseded", "queued", "queued", "queued"])
        with self.assertRaises(queue.SubmissionSkipped):
            self.complete(90, "REJECTED")
        desk_outbox.enqueue_runner_failures(self.db, 1)
        self.assertEqual(self.db.execute("SELECT count(*) FROM desk_outbox").fetchone()[0], 0)
        calls = []
        def post(action, body):
            calls.append((action, body))
            return {"stored": True}
        queue.deliver_skips(self.db, post)
        queue.deliver_skips(self.db, post)
        self.assertEqual({(b["submission"], b["replacement"]) for _, b in calls}, {(old, new), (mid, new)})
        self.assertTrue(all(b["submission_seq"] < b["replacement_seq"] for _, b in calls))

    def test_unqualified_newer_upload_and_terminal_results_are_preserved(self):
        old = self.receive(1)
        self.qualify(1)
        self.receive(2)
        self.assertIsNone(queue.skipped(self.db, 1))
        run = self.complete(1, "ACCEPTED")
        self.assertEqual(self.qualify(2), [])
        self.assertEqual(queue.upload_receipt(self.db, old)["run_id"], run)
        self.assertEqual(queue.upload_receipt(self.db, old)["state"], "accepted")
        self.complete(2, "REJECTED")
        self.receive(3)
        self.assertEqual(self.qualify(3), [])
        self.assertEqual([json.loads(r[0])["verdict"] for r in self.db.execute("SELECT payload FROM desk_outbox ORDER BY run")],
                         ["ACCEPTED", "REJECTED"])

    def test_reupload_keeps_original_job_and_reports_completed_infrastructure_retry(self):
        head = self.receive(1)
        original_run = event_jobs.desk_run_id(self.db, 1)
        with self.db:
            self.db.execute("INSERT INTO desk_outbox(run,attempt,payload) VALUES(?,1,?)",
                            (original_run, json.dumps({"verdict": "ERROR"})))
            self.db.execute("INSERT INTO ci_jobs VALUES(2,'authoritative',?,0,?,?)",
                            (head, f"bundle:slow:{head}:retry:1", "upload:" + head))
        self.assertEqual(queue.upload_receipt(self.db, head)["state"], "queued")
        run = self.complete(2, "ACCEPTED")
        receipt = queue.upload_receipt(self.db, head)
        self.assertEqual((receipt["job_id"], receipt["attempt_job_id"], receipt["run_id"], receipt["state"]),
                         (1, 2, run, "accepted"))

    def test_replacement_can_stop_a_running_job_with_all_thirteen_executors_busy(self):
        old = self.receive(1)
        active = {old}
        for job in range(2, 14):
            active.add(self.receive(job, uid=100 + job))
        new = self.receive(14)
        invalid = self.receive(15)
        with self.db:
            self.db.executemany("INSERT INTO jenkins_dispatches(job_id,jenkins_job) VALUES(?,'formal')",
                                [(i,) for i in range(1, 14)])
        registry = ActiveProofRegistry()
        with tempfile.TemporaryDirectory() as directory, registry.track(0, old) as (register, stopped):
            root = Path(directory)
            for head, job in [(new, 14), (invalid, 15)]:
                (root / head).mkdir()
                (root / head / "ticket.json").write_text(json.dumps(self.tickets[job] | {"handle": "author", "gap": "L-goldbach-demo"}))

            def attempt(now):
                candidate = queue.pending_replacement(self.db, active, now)
                formal_proof.prequalify_replacement(self.db, *candidate, root, root, root, "https://desk", b"key",
                                                     registry.retire_bundles)
                return candidate

            with patch("formal_proof.precheck", side_effect=formal_proof.DeskUnavailable("503")):
                with self.assertRaises(formal_proof.DeskUnavailable):
                    attempt(1000)
            self.assertFalse(stopped.is_set())
            with patch("formal_proof.precheck", return_value=True), patch("formal_proof.prepare_bundle",
                       side_effect=formal_proof.ProofRefused("invalid source")):
                self.assertEqual(attempt(1060), (15, invalid))
            self.assertFalse(stopped.is_set())
            with patch("formal_proof.precheck", return_value=True), patch("formal_proof.prepare_bundle"), \
                 patch("formal_proof.authorize") as bind, patch("formal_proof.source_verify") as lean:
                self.assertEqual(attempt(1061), (14, new))
                bind.assert_not_called()
                lean.assert_not_called()
            self.assertTrue(stopped.is_set())
            self.assertEqual(queue.upload_receipt(self.db, old)["state"], "superseded")
            self.assertEqual(self.db.execute("SELECT count(*) FROM desk_outbox").fetchone()[0], 0)

    def test_heavy_queue_backfills_light_and_still_admits_superseding_upload(self):
        for job in range(1, 5):
            self.receive(job, uid=job, units=3)
        self.receive(5, uid=5, units=3)
        client = Mock()
        client.enqueue.side_effect = lambda name, params: params["CI_JOB_ID"]
        names = {"authoritative": "formal"}
        jenkins_dispatch.dispatch(self.db, client, names)
        self.assertEqual([call.args[1]["CI_JOB_ID"] for call in client.enqueue.call_args_list], [1, 2, 3, 4])
        new = self.receive(6, uid=1, units=3)
        jenkins_dispatch.dispatch(self.db, client, names)
        self.assertEqual(client.enqueue.call_args.args[1]["CI_JOB_ID"], 6)
        self.assertEqual(self.qualify(6), [f"{1:040x}"])
        with self.db:
            self.db.execute("UPDATE jenkins_dispatches SET result='NOT_BUILT' WHERE job_id=1")
            self.db.execute("UPDATE jenkins_dispatches SET result='SUCCESS' WHERE job_id=4")
        self.receive(7, uid=7, units=1)
        self.receive(8, uid=8, units=1)
        with self.db:
            self.db.execute("UPDATE proof_weights SET units=1 WHERE job_id=3")
        client.reset_mock()
        jenkins_dispatch.dispatch(self.db, client, names)
        self.assertEqual([call.args[1]["CI_JOB_ID"] for call in client.enqueue.call_args_list], [5, 7, 8])
        self.assertEqual(queue.upload_receipt(self.db, new)["state"], "queued")

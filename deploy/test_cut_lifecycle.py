"""Lifecycle of registered cuts: adoption identity, settlement propagation and dedup policy.

Every verdict is delivered directly through the signed /api/verdict endpoint exactly as the
production CI would, so the whole lifecycle runs without a Lean toolchain. The suites assert
the durable database invariant that pairs the `reductions` state machine with `cut_premises`:
an attempt keeps premises exactly while its `reason` stays NULL.
"""
import hashlib
import json
import os
import sqlite3
from contextlib import closing

os.environ["GOLDBACH_CUTS_ENABLED"] = "1"

from deploy import reductions
from deploy.test_desk_scale import DeskServerTestCase

DESK = "/api/desk/"
PARENT = "L-goldbach-cut-integration"
OTHER = PARENT + "-other"
P = "∀ k : ℕ, 0 + k = k"
A = "∀ n : ℕ, n = 0"
B = "∀ n : ℕ, n + 0 = n"
C = "∀ n : ℕ, n + 1 = n + 1"
D = "∀ n : ℕ, 1 * n = n"


class CutLifecycle(DeskServerTestCase):
    def configure_catalogue(self, folder):
        data = json.loads((folder / "gaps.json").read_bytes())
        root = {**data["gaps"][0], "id": PARENT, "statement": P, "parallel": True,
                "module": "Conjectures.Fixtures.Parent", "file": "lean/Conjectures/Fixtures/Parent.lean",
                "reductions": True}
        data["gaps"].append(root)
        data["gaps"].append({**root, "id": OTHER, "statement": "True",
                             "module": "Conjectures.Fixtures.Other",
                             "file": "lean/Conjectures/Fixtures/Other.lean"})
        (folder / "gaps.json").write_text(json.dumps(data))
        self.i = 0

    def lease(self, ident, kind, handle, children=None):
        """Claim, submit and authorize one lease; return a callable delivering its verdict."""
        self.i += 1
        i = self.i
        receipt = self.request(DESK + "claim", {"gap": ident, "kind": kind, "handle": handle},
                               ip=f"10.9.{i}.1", expected=201)
        gap, token = receipt["gap"], receipt["lease"]["token"]
        head = f"{i:040x}"
        submission = {"pr": i, "head": head, "agent": {"model": "test", "harness": "codex"}}
        self.request(DESK + "submit", submission, token=token)
        self.request(DESK + "authorize", {**submission, "gap": ident, "handle": handle, "kind": kind,
                                          "module": gap["module"], "run_id": i,
                                          "statement_sha256": hashlib.sha256(gap["statement"].encode()).hexdigest()},
                     signed=True)
        manifest = {"rests_on": [{"module": gap["module"], "sha256": head.zfill(64)}], "defs": []}
        if children is not None:
            manifest["children"] = children
        record = {"lemma_id": ident, "run_id": i, "run_attempt": 1, "head_sha": head, "kind": kind,
                  "module": gap["module"], "manifest": manifest, "verdict": "ACCEPTED"}
        return lambda expected=200: self.request("/api/verdict", record, signed=True, expected=expected)

    def board(self):
        return {g["id"]: g for g in self.request("/fixture-status")["gaps"]}

    def connect(self):
        return closing(sqlite3.connect(f"file:{(self.folder / 'verdicts.sqlite3').as_posix()}?mode=ro", uri=True))

    def reductions_rows(self):
        with self.connect() as conn:
            return conn.execute("""
                SELECT r.run, r.state, r.reason, l.kind, l.verdict,
                       (SELECT count(*) FROM cut_premises p WHERE p.run = r.run)
                FROM reductions r LEFT JOIN goldbach_leases l ON l.run_id = r.run
                ORDER BY r.run""").fetchall()

    def assert_lifecycle_invariant(self):
        """reason IS NULL exactly on premise-bearing rows, which only accepted cut leases write."""
        rows = self.reductions_rows()
        self.assertTrue(rows)
        for run, state, reason, kind, verdict, premises in rows:
            self.assertEqual(reason is None, bool(premises), f"run {run}: {state}/{reason}")
            if premises:
                self.assertEqual((kind, verdict), ("cut", "ACCEPTED"), f"run {run}")
        return rows

    def adopted_identity(self, parent):
        """The runs whose decomposition identity is durable: adopted, whether live or not."""
        with self.connect() as conn:
            return [run for run, in conn.execute("""
                SELECT r.run FROM reductions r JOIN goldbach_leases l ON l.run_id = r.run
                WHERE r.parent = ? AND r.reason IS NULL AND l.kind = 'cut' AND l.verdict = 'ACCEPTED'
                  AND EXISTS (SELECT 1 FROM cut_premises p WHERE p.run = r.run)""", (parent,))]

    def db_counts(self):
        with self.connect() as conn:
            return {name: conn.execute(f"SELECT count(*) FROM {name}").fetchone()[0]
                    for name in ("cut_tasks", "cut_premises", "assembled_proofs")}

    def scores(self):
        return {r["handle"]: r for r in self.request("/fixture-status")["desk"]["rankings"]["all_time"]}

    def test_state_lifecycle_and_premise_invariant(self):
        first = self.lease(PARENT, "cut", "route-one", [A, B])
        first()
        first()  # redelivering the same attempt stays inert
        self.lease(PARENT, "cut", "twin", [B, A])()
        self.lease(PARENT, "cut", "route-two", [C, D])()
        cuts = self.board()[PARENT]["cuts"]
        self.assertEqual([(c["status"], c.get("reason")) for c in cuts],
                         [("live", None), ("surplus", "duplicate_cut"), ("live", None)])
        a, _ = cuts[0]["children"]
        self.lease(a, "refute", "refuter", None)()
        self.lease(PARENT, "prove", "direct", None)()
        cuts = self.board()[PARENT]["cuts"]
        self.assertEqual([(c["status"], c.get("reason"), len(c["children"])) for c in cuts],
                         [("refuted", None, 2), ("surplus", "duplicate_cut", 0), ("superseded", None, 2)])
        rows = self.assert_lifecycle_invariant()
        self.assertEqual([(row[1], row[2], row[5]) for row in rows],
                         [("refuted", None, 2), ("surplus", "duplicate_cut", 0), ("superseded", None, 2)])
        self.assertEqual(self.adopted_identity(PARENT), [cuts[0]["run_id"], cuts[2]["run_id"]])
        scores = self.scores()
        self.assertEqual(scores["route-one"]["cuts"], 1)
        self.assertEqual(scores["route-two"]["cuts"], 1)
        self.assertNotIn("cuts", scores["direct"])
        self.assertNotIn("twin", scores)

    def test_completed_cut_identity_survives_but_is_not_re_adoptable(self):
        first = self.lease(PARENT, "cut", "split", [A, B])
        first()
        a, b = self.board()[PARENT]["cuts"][0]["children"]
        second = self.lease(PARENT, "cut", "rerun", [B, A])  # authorized, verdict withheld
        self.lease(a, "prove", "a-proof", None)()
        self.lease(b, "prove", "b-proof", None)()
        plan = self.request(DESK + "assembly-next", {}, signed=True)["plan"]
        self.assertEqual((plan["parent"], plan["run"]), (PARENT, 1))
        self.assertEqual([p["handle"] for p in plan["proof"]["premises"]], ["a-proof", "b-proof"])
        plan_hash = reductions.plan_hash(plan)
        source = "-- assembled fixture proof\n"
        completion = {"parent": PARENT, "run": plan["run"], "plan_hash": plan_hash, "source": source,
                      "manifest": {"rests_on": [{"module": "Conjectures.Cuts.Assembly" + plan_hash[:24],
                                                 "sha256": reductions.digest(source)}], "defs": []}}
        for _ in range(2):
            self.request(DESK + "assembly-complete", completion, signed=True)
        parent = self.board()[PARENT]
        self.assertTrue(parent["proved"])
        self.assertIsNone(self.request(DESK + "assembly-next", {}, signed=True)["plan"])
        second()
        cuts = self.board()[PARENT]["cuts"]
        self.assertEqual([(c["status"], c.get("reason"), c["handle"], len(c["children"])) for c in cuts],
                         [("completed", None, "split", 2), ("surplus", "settled", "rerun", 0)])
        rows = self.assert_lifecycle_invariant()
        self.assertEqual([(row[1], row[2], row[5]) for row in rows],
                         [("completed", None, 2), ("surplus", "settled", 0)])
        # The decomposition identity is durable in the database: the adopted-identity query still
        # matches the completed run while the register query (live only) matches nothing. The late
        # verdict therefore cannot adopt a second copy, so neither scoring nor publishing moves.
        self.assertEqual(self.adopted_identity(PARENT), [cuts[0]["run_id"]])
        with self.connect() as conn:
            live = [run for run, in conn.execute(
                "SELECT run FROM reductions WHERE parent=? AND state='live'", (PARENT,))]
        self.assertEqual(live, [])
        self.assertEqual(self.db_counts(), {"cut_tasks": 2, "cut_premises": 2, "assembled_proofs": 1})
        scores = self.scores()
        self.assertEqual((scores["split"]["points"], scores["split"]["cuts"]), (1, 1))
        self.assertNotIn("rerun", scores)

    def test_refuted_premise_blocks_reroute_without_dedup(self):
        self.lease(PARENT, "cut", "route", [A, B])()
        self.lease(PARENT, "cut", "spare", [C, D])()
        a, _ = self.board()[PARENT]["cuts"][0]["children"]
        self.lease(a, "refute", "refuter", None)()
        self.lease(PARENT, "cut", "reroute", [B, A])()
        cuts = self.board()[PARENT]["cuts"]
        self.assertEqual([(c["status"], c.get("reason"), len(c["children"])) for c in cuts],
                         [("refuted", None, 2), ("live", None, 2), ("refuted", "premise_refuted", 0)])
        self.assert_lifecycle_invariant()
        self.assertEqual(self.adopted_identity(PARENT), [cuts[0]["run_id"], cuts[1]["run_id"]])
        scores = self.scores()
        # The initial adoption is durable even though the refutation closed the cut.
        self.assertEqual((scores["route"]["points"], scores["route"]["cuts"]), (1, 1))
        self.assertNotIn("reroute", scores)

    def test_cross_parent_sets_are_independent(self):
        self.lease(PARENT, "cut", "left", [A, B])()
        self.lease(OTHER, "cut", "right", [A, B])()
        cuts = self.board()
        self.assertEqual(cuts[PARENT]["cuts"][0]["children"], cuts[OTHER]["cuts"][0]["children"])
        self.assertEqual([c["status"] for c in cuts[PARENT]["cuts"]], ["live"])
        self.assertEqual([c["status"] for c in cuts[OTHER]["cuts"]], ["live"])
        self.assertEqual(len(self.adopted_identity(PARENT)), 1)
        self.assertEqual(len(self.adopted_identity(OTHER)), 1)
        scores = self.scores()
        self.assertEqual((scores["left"]["cuts"], scores["right"]["cuts"]), (1, 1))

    def test_duplicate_label_takes_priority_over_cut_limit(self):
        leases = [self.lease(PARENT, "cut", handle, children) for handle, children in
                  (("one", [A, B]), ("two", [A, C]), ("three", [A, D]), ("echo", [B, A]))]
        for lease in leases[:3]:
            lease()
        leases[3]()
        cuts = self.board()[PARENT]["cuts"]
        # The echo attempt matched a live decomposition, so the more specific duplicate_cut
        # reason replaces cut_limit. Both are terminal surpluses with no published premises.
        self.assertEqual([(c["status"], c.get("reason"), len(c["children"])) for c in cuts],
                         [("live", None, 2), ("live", None, 2), ("live", None, 2),
                          ("surplus", "duplicate_cut", 0)])
        self.assert_lifecycle_invariant()
        self.assertNotIn("echo", self.scores())


if __name__ == "__main__":
    import unittest
    unittest.main()

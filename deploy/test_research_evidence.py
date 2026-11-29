"""Evidence classes, failed inputs and task workload must stay distinct."""
import hashlib
import json
from deploy.test_desk_scale import DeskServerTestCase


class ResearchEvidenceTest(DeskServerTestCase):
    def configure_catalogue(self, folder):
        path = folder / "gaps.json"
        data = json.loads(path.read_text())
        template = data["gaps"][0]
        for suffix, deps, extra in (
            ("failed", [], {"refutation": {"status": "verified", "pr": 1}}),
            ("dependent", ["L-goldbach-evidence-failed"], {}),
            ("transitive", ["L-goldbach-evidence-dependent"], {}),
            ("parent", [], {}),
            ("child", [], {"refutation": {"status": "verified", "pr": 2},
                            "route_parent": "L-goldbach-evidence-parent", "cut_origin": {"run": 2}}),
        ):
            data["gaps"].append({**template, "id": "L-goldbach-evidence-" + suffix,
                                 "depends_on": deps, "track": "arc-budget", "role": "conditional",
                                 "evidence": {"category": "conditional_reduction", "review_status": "needs_theorem_review"},
                                 **extra})
        path.write_text(json.dumps(data))

    def test_failed_inputs_warn_without_refuting_the_parent(self):
        overview = self.request("/api/overview?lang=zh")
        self.assertFalse(overview["research_progress"]["measured_by_task_counts"])
        warning = overview["route_warnings"]["arc-budget"]
        self.assertIn("L-goldbach-evidence-failed", warning["refuted"])
        self.assertIn("L-goldbach-evidence-transitive", warning["affected"])
        detail = self.request("/api/task?lemma=L-goldbach-evidence-transitive")
        self.assertEqual(detail["affected_inputs"], ["L-goldbach-evidence-failed"])
        self.assertIsNone(detail["refutation"])
        parent = self.request("/api/task?lemma=L-goldbach-evidence-parent")
        self.assertIsNone(parent["refutation"])
        self.assertEqual(parent["affected_inputs"], [])
        self.assertFalse(parent["proved"])
        page = self.request("/api/task-page?category=conditional_reduction")
        self.assertTrue(page["gaps"])
        self.assertTrue(all(g["research_category"] == "conditional_reduction" for g in page["gaps"]))
        child = self.request("/api/task?lemma=L-goldbach-evidence-child")
        self.assertEqual(child["research_category"], "generated_premise")

    def test_reviews_are_bound_to_the_statement_and_no_completion_bar(self):
        detail = self.request("/api/task?lemma=L-goldbach-rh-short-interval-large")
        self.assertEqual(detail["research_category"], "literature_result")
        self.assertEqual(detail["evidence"]["statement_sha256"], hashlib.sha256(detail["statement"].encode()).hexdigest())
        self.assertEqual(detail["evidence"]["review_status"], "theorem_match")
        for lang in ("zh", "en"):
            html = self.request("/?lang=" + lang, text=True)
            self.assertNotIn('id="proof-progress"', html)
            self.assertIn('id="research-endpoint-status"', html)


import hashlib
import json
from pathlib import Path
import unittest
from research.audit_sources import review

ROOT = Path(__file__).resolve().parent


class SourceReviewTests(unittest.TestCase):
    def test_every_published_review_matches_the_frozen_statement(self):
        gaps = json.loads((ROOT / "gaps.json").read_text())["gaps"]
        reviews = json.loads((ROOT / "source-reviews.json").read_text())["tasks"]
        self.assertEqual(set(reviews), {g["id"] for g in gaps})
        for gap in gaps:
            evidence = reviews[gap["id"]]
            self.assertEqual(evidence, gap["evidence"])
            self.assertEqual(evidence["statement_sha256"], hashlib.sha256(gap["statement"].encode()).hexdigest())
            if evidence["category"] == "literature_result":
                self.assertEqual(evidence["review_status"], "theorem_match")
                self.assertTrue(evidence["references"])
                for reference in evidence["references"]:
                    self.assertTrue(reference["locator"])
                    self.assertTrue(reference["comparison"])

    def test_reachable_url_does_not_certify_a_theorem(self):
        gap = {"id": "example", "statement": "False", "source": "https://arxiv.org/abs/example"}
        result = review(gap, {gap["source"]: {"availability": "reachable"}}, {}, "2026-11-30")
        self.assertEqual(result["review_status"], "needs_theorem_review")
        self.assertEqual(result["category"], "unreviewed")
        with self.assertRaises(ValueError):
            review(gap, {}, {"example": {"statement_sha256": "0" * 64}}, "2026-11-30")

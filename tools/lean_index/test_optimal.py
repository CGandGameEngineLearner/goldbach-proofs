"""Tiny offline examples for the optional coverage optimizer."""
import contextlib
import io
import json
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import optimal  # noqa: E402

try:
    from scipy.optimize import milp
except ImportError:
    milp = None


def example():
    return {
        "fields": ["clean", "deps", "module", "known_oss", "wire"],
        "mods": [
            None, [1, 0, "Base", 1, 5, []], [1, 1, "Root", 2, 100, [1]],
            [0, 1, "Dirty", 2, 100, [1]], [1, 1, "Missing", 1, None, [1]],
        ],
        "tasks": {str(i): [f"T{i}", 1, ""] for i in range(1, 5)},
        "need": [[2, 1], [3, 1], [4, 1]],
        "seed": [1],
    }


@unittest.skipUnless(milp, "scipy.optimize.milp unavailable")
class OptimalTests(unittest.TestCase):
    def test_strict_roots_and_members(self):
        data = example()
        self.assertEqual(optimal.prepare(data), ({"T2": {1}}, {1: 5, 2: 100}, {1}))
        with patch.dict(sys.modules, atlas=unittest.mock.Mock(load_snapshot=lambda: data)):
            for extra in ([], ["--members"]):
                output = io.StringIO()
                with contextlib.redirect_stdout(output):
                    optimal.main(["--mib", "1", *extra])
                info = json.loads(output.getvalue())
                self.assertEqual(info["billed_bytes"], 5)
                if extra:
                    self.assertEqual((info["ids"], info["names"], info["tasks"]), ([1], ["Base"], ["T2"]))
                else:
                    self.assertFalse({"ids", "names", "tasks"} & info.keys())

    def test_shared_cost_and_tiebreak(self):
        tasks = {"A": {1, 2}, "B": {1, 3}, "C": {4}}
        fees = {1: 5, 2: 2, 3: 2, 4: 8}
        both = optimal.solve(tasks, fees, set(), 9)
        self.assertEqual((both["tasks"], both["billed_bytes"]), (["A", "B"], 9))
        one = optimal.solve(tasks, fees, set(), 8)
        self.assertEqual((one["complete"], one["billed_bytes"], one["partial_or_full"]), (1, 7, 2))
        self.assertTrue(one["maximum_verified_by_solver"] and one["minimum_bytes_verified_by_solver"])

    def test_seed_consumes_budget(self):
        tasks, fees, seed = optimal.prepare(example())
        with self.assertRaises(ValueError):
            optimal.solve(tasks, fees, seed, 4)
        self.assertEqual(optimal.solve(tasks, fees, seed, 5)["complete"], 1)
        self.assertEqual(optimal.solve(tasks, fees, set(), 0)["complete"], 0)


if __name__ == "__main__":
    unittest.main()

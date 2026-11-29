import importlib.util
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch


MODULE_PATH = Path(__file__).with_name("goldbach.py")
SPEC = importlib.util.spec_from_file_location("goldbach_client", MODULE_PATH)
GOLDBACH = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(GOLDBACH)

TOKEN = "a" * 43


class StaleLeaseTests(unittest.TestCase):
    def make_lease(self, directory, state=None):
        path = Path(directory) / "goldbach-lease.json"
        path.write_text(json.dumps(state or {"token": TOKEN, "problem": "goldbach"}), encoding="utf-8")
        return path

    def test_released_and_expired_states_are_cleared(self):
        for state_name in ("released", "expired"):
            with self.subTest(state=state_name), tempfile.TemporaryDirectory() as directory:
                path = self.make_lease(directory)
                with patch.object(GOLDBACH, "desk", return_value={"state": state_name}), \
                        patch.object(GOLDBACH, "forget_user_lease") as forget:
                    stale = GOLDBACH.clear_stale_lease(path)
                self.assertEqual(stale["token"], TOKEN)
                self.assertFalse(path.exists())
                forget.assert_called_once_with(TOKEN)

    def test_working_and_error_states_are_preserved(self):
        for state_name in ("working", "checking", "accepted", "rejected", "error"):
            with self.subTest(state=state_name), tempfile.TemporaryDirectory() as directory:
                path = self.make_lease(directory)
                with patch.object(GOLDBACH, "desk", return_value={"state": state_name}), \
                        patch.object(GOLDBACH, "forget_user_lease") as forget:
                    self.assertIsNone(GOLDBACH.clear_stale_lease(path))
                self.assertTrue(path.exists())
                forget.assert_not_called()

    def test_invalid_lease_refusal_is_cleared(self):
        with tempfile.TemporaryDirectory() as directory:
            path = self.make_lease(directory)
            refusal = GOLDBACH.DeskRefusal("status", 404, "invalid_lease")
            with patch.object(GOLDBACH, "desk", side_effect=refusal), \
                    patch.object(GOLDBACH, "forget_user_lease"):
                self.assertEqual(GOLDBACH.clear_stale_lease(path)["token"], TOKEN)
            self.assertFalse(path.exists())

    def test_server_error_and_network_failure_are_preserved(self):
        with tempfile.TemporaryDirectory() as directory:
            path = self.make_lease(directory)
            refusal = GOLDBACH.DeskRefusal("status", 503, "github_unavailable")
            with patch.object(GOLDBACH, "desk", side_effect=refusal), \
                    patch.object(GOLDBACH, "forget_user_lease") as forget:
                self.assertIsNone(GOLDBACH.clear_stale_lease(path))
            self.assertTrue(path.exists())
            forget.assert_not_called()

        with tempfile.TemporaryDirectory() as directory:
            path = self.make_lease(directory)
            with patch.object(GOLDBACH, "desk", side_effect=SystemExit("network down")), \
                    patch.object(GOLDBACH, "forget_user_lease") as forget:
                self.assertIsNone(GOLDBACH.clear_stale_lease(path))
            self.assertTrue(path.exists())
            forget.assert_not_called()

    def test_malformed_state_is_preserved(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "goldbach-lease.json"
            path.write_text("not-json", encoding="utf-8")
            with patch.object(GOLDBACH, "desk") as desk, \
                    patch.object(GOLDBACH, "forget_user_lease") as forget:
                self.assertIsNone(GOLDBACH.clear_stale_lease(path))
            self.assertTrue(path.exists())
            desk.assert_not_called()
            forget.assert_not_called()

    def test_recovery_only_runs_for_server_errors(self):
        path = Path("unused.json")
        with patch.object(GOLDBACH, "clear_stale_lease", return_value={"token": TOKEN}) as clear:
            self.assertTrue(GOLDBACH.recover_stale_after_refusal(
                path, GOLDBACH.DeskRefusal("submit", 503, "github_unavailable")
            ))
            clear.assert_called_once_with(path)
        with patch.object(GOLDBACH, "clear_stale_lease") as clear:
            self.assertFalse(GOLDBACH.recover_stale_after_refusal(
                path, GOLDBACH.DeskRefusal("submit", 400, "bad_request")
            ))
            clear.assert_not_called()

    def test_claim_clears_stale_lease_but_preserves_local_commits(self):
        with tempfile.TemporaryDirectory() as directory:
            path = self.make_lease(directory, {"token": TOKEN, "base": "old-base"})
            with patch.object(GOLDBACH, "clear_stale_lease", return_value={"base": "old-base"}), \
                    patch.object(GOLDBACH, "command", return_value="new-head"):
                with self.assertRaisesRegex(SystemExit, "local commits"):
                    GOLDBACH.claim(path, None, "goldbach")


if __name__ == "__main__":
    unittest.main()

"""Unit tests for Jenkins dynamic task lookup and /check-statement endpoint."""

import importlib.util
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import MagicMock, patch

JENKINS_DIR = Path(__file__).resolve().parent
if str(JENKINS_DIR) not in sys.path:
    sys.path.insert(0, str(JENKINS_DIR))

import merge_proofs
import prepare_proof

_RW_SPEC = importlib.util.spec_from_file_location("receive_webhook", JENKINS_DIR / "receive-webhook.py")
receive_webhook = importlib.util.module_from_spec(_RW_SPEC)
_RW_SPEC.loader.exec_module(receive_webhook)


class JenkinsDynamicTaskHooksTests(unittest.TestCase):
    def test_prepare_proof_generated_task_accepts_dynamic_module(self):
        payload = {
            "kind": "prove",
            "gap": {
                "id": "L-goldbach-square-split",
                "module": "Conjectures.Goldbach.SquareSplit",
                "file": "lean/Conjectures/Goldbach/SquareSplit.lean",
                "statement": "∀ n : ℕ, n = n",
                "dynamic": True,
            },
        }
        with patch.object(prepare_proof, "open_with_retry", return_value=(200, json.dumps(payload).encode())):
            receipt = prepare_proof.generated_task("Conjectures.Goldbach.SquareSplit")
        self.assertEqual(receipt["gap"]["id"], "L-goldbach-square-split")

        # Non-dynamic task returned for non-Cut module is rejected.
        bad = {**payload, "gap": {**payload["gap"], "dynamic": False}}
        with patch.object(prepare_proof, "open_with_retry", return_value=(200, json.dumps(bad).encode())):
            with self.assertRaises(ValueError):
                prepare_proof.generated_task("Conjectures.Goldbach.SquareSplit")

    def test_merge_proofs_resolves_dynamic_task_when_missing_from_static_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            (base / "research").mkdir()
            (base / "research" / "gaps.json").write_text('{"gaps": []}', encoding="utf-8")
            (base / "research" / "problems.json").write_text("{}", encoding="utf-8")
            desk_reply = {
                "kind": "prove",
                "gap": {
                    "id": "L-goldbach-square-split",
                    "module": "Conjectures.Goldbach.SquareSplit",
                    "file": "lean/Conjectures/Goldbach/SquareSplit.lean",
                    "dynamic": True,
                },
            }
            fake_resp = MagicMock()
            fake_resp.__enter__.return_value.read.return_value = json.dumps(desk_reply).encode()
            record = {
                "lemma_id": "L-goldbach-square-split",
                "module": "Conjectures.Goldbach.SquareSplit",
                "kind": "prove",
            }
            with patch.object(merge_proofs, "urlopen", return_value=fake_resp):
                path, module = merge_proofs.resolve_record_target(record, base)
            self.assertEqual(path, "lean/Conjectures/Goldbach/SquareSplit.lean")
            self.assertEqual(module, "Conjectures.Goldbach.SquareSplit")

    def test_receive_webhook_run_statement_check_invokes_lean_command(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            (base / "lean").mkdir()
            (base / "research").mkdir()
            (base / "research" / "check-statement-scope.lean").write_text("-- scope stub\n", encoding="utf-8")

            ok_proc = MagicMock(returncode=0, stdout="")
            with patch.dict(os.environ, {"GOLDBACH_TRUSTED_BASE": str(base), "GOLDBACH_STATEMENT_CHECK_CMD": "lean-stub"}), \
                 patch.object(receive_webhook.subprocess, "run", return_value=ok_proc) as mocked_run:
                status, res = receive_webhook.run_statement_check("∀ n : ℕ, n = n")
            self.assertEqual(status, 200)
            self.assertTrue(res["ok"])
            self.assertEqual(mocked_run.call_args.args[0][0], "lean-stub")

            fail_proc = MagicMock(returncode=1, stdout="error: unknown identifier 'Bad'")
            with patch.dict(os.environ, {"GOLDBACH_TRUSTED_BASE": str(base), "GOLDBACH_STATEMENT_CHECK_CMD": "lean-stub"}), \
                 patch.object(receive_webhook.subprocess, "run", return_value=fail_proc):
                status, res = receive_webhook.run_statement_check("Bad")
            self.assertEqual(status, 422)
            self.assertFalse(res["ok"])
            self.assertIn("Bad", res["diagnostic"])

    def test_receive_webhook_http_check_statement_hmac_verification(self):
        import hashlib
        import hmac
        import io
        from email.message import Message
        from types import SimpleNamespace

        secret = b"s" * 40
        body = json.dumps({"statement": "∀ n : ℕ, n = n", "imports": []}).encode("utf-8")
        good_sig = "sha256=" + hmac.new(secret, body, hashlib.sha256).hexdigest()

        def invoke(sig):
            handler = object.__new__(receive_webhook.Receiver)
            handler.path = "/check-statement"
            handler.rfile = io.BytesIO(body)
            handler.connection = MagicMock()
            handler.server = SimpleNamespace(desk_secret=secret)
            hdrs = Message()
            hdrs["Content-Length"] = str(len(body))
            if sig is not None:
                hdrs["X-Goldbach-Signature"] = sig
            handler.headers = hdrs
            captured = {}

            def capture(status, payload):
                captured["status"] = status
                captured["payload"] = payload

            handler.respond_json = capture
            handler.do_POST()
            return captured["status"], captured["payload"]

        st, res = invoke("sha256=" + "0" * 64)
        self.assertEqual(st, 401)
        self.assertEqual(res["error"], "invalid_signature")

        with patch.object(receive_webhook, "run_statement_check", return_value=(200, {"ok": True, "elapsed_ms": 42})):
            st, res = invoke(good_sig)
        self.assertEqual(st, 200)
        self.assertTrue(res["ok"])


if __name__ == "__main__":
    unittest.main()

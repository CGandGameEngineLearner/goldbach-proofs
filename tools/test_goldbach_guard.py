"""The static proof guard must not refuse ordinary English inside comments.

`tools/goldbach.py::local_check_proof` scans comments as well as code, so a
forbidden token that is also a substring of a normal English word used to fail
whole submissions.  Every "false positive" case below is a valid proof file
whose only unusual feature is such a word in a comment; every "still refused"
case is the actual thing the token is meant to catch.
"""

from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import goldbach  # noqa: E402

GAP = {"imports": [], "module": "Conjectures.Goldbach.GuardProbe"}


def refusal(source: str) -> str | None:
    try:
        goldbach.local_check_proof(source.encode("utf-8"), GAP, ROOT)
    except SystemExit as exc:
        return str(exc)
    return None


def proof(comment: str) -> str:
    return f"import Mathlib\ntheorem probe : (1 : Nat) = 1 := by\n  -- {comment}\n  rfl\n"


class GuardPlainEnglishTest(unittest.TestCase):
    """Words that merely contain a forbidden substring must be accepted."""

    def test_alternative(self):
        self.assertIsNone(refusal(proof("an alternative proof closes the goal by rfl")))

    def test_natively(self):
        self.assertIsNone(refusal(proof("this reduces natively to the previous case")))

    def test_external(self):
        self.assertIsNone(refusal(proof("the external inputs are irrelevant here")))

    def test_annotation(self):
        self.assertIsNone(refusal(proof("the annotation is only for the reader")))

    def test_denotation(self):
        self.assertIsNone(refusal(proof("the denotation of the constant is fixed")))

    def test_initialized(self):
        self.assertIsNone(refusal(proof("the state is initialized by the tactic monad")))

    def test_unsealed(self):
        self.assertIsNone(refusal(proof("the structure is unsealed once and for all")))


class GuardStillRefusesTest(unittest.TestCase):
    """Spelling out the variants must not let the real tokens through."""

    def assert_refused(self, source: str, needle: str):
        message = refusal(source)
        self.assertIsNotNone(message, f"expected a refusal mentioning {needle!r}")
        self.assertIn(needle, message)

    def test_sorry(self):
        self.assert_refused("import Mathlib\ntheorem probe : True := by sorry\n", "sorry")

    def test_admit(self):
        self.assert_refused("import Mathlib\ntheorem probe : True := by admit\n", "admit")

    def test_axiom(self):
        self.assert_refused(
            "import Mathlib\naxiom probeAx : False\ntheorem probe : False := probeAx\n",
            "axiom",
        )

    def test_opaque(self):
        self.assert_refused(
            "import Mathlib\nopaque probeOp : Nat\ntheorem probe : probeOp = probeOp := rfl\n",
            "opaque",
        )

    def test_partial(self):
        self.assert_refused(
            "import Mathlib\npartial def probeLoop : Nat -> Nat\n  | n => probeLoop n\n"
            "theorem probe : (1 : Nat) = 1 := rfl\n",
            "partial",
        )

    def test_unsafe(self):
        self.assert_refused(
            "import Mathlib\nunsafe def probeUnsafe : Nat := 0\n"
            "theorem probe : (1 : Nat) = 1 := rfl\n",
            "unsafe",
        )

    def test_native_decide(self):
        self.assert_refused(
            "import Mathlib\ntheorem probe : (1 : Nat) = 1 := by native_decide\n",
            "native",
        )

    def test_notation(self):
        self.assert_refused(
            'import Mathlib\nnotation "probeZero" => (0 : Nat)\n'
            "theorem probe : probeZero = 0 := rfl\n",
            "notation",
        )

    def test_notation3(self):
        self.assert_refused(
            'import Mathlib\nnotation3 "probeZero" => (0 : Nat)\n'
            "theorem probe : probeZero = 0 := rfl\n",
            "notation",
        )

    def test_initialize(self):
        self.assert_refused(
            "import Mathlib\ninitialize probeRef : IO.Ref Nat <- IO.mkRef 0\n"
            "theorem probe : (1 : Nat) = 1 := rfl\n",
            "initialize",
        )

    def test_initialize_simps_projections(self):
        self.assert_refused(
            "import Mathlib\ninitialize_simps_projections probeStruct\n"
            "theorem probe : (1 : Nat) = 1 := rfl\n",
            "initialize",
        )

    def test_simproc(self):
        self.assert_refused(
            "import Mathlib\nsimproc probeSimproc (_) := fun _ => Pure.pure (.done)\n"
            "theorem probe : (1 : Nat) = 1 := rfl\n",
            "simproc",
        )

    def test_dsimproc(self):
        self.assert_refused(
            "import Mathlib\ndsimproc probeSimproc (_) := fun _ => Pure.pure (.done)\n"
            "theorem probe : (1 : Nat) = 1 := rfl\n",
            "simproc",
        )

    def test_extern(self):
        # `@[extern ...]` is already blocked by the `@[` rule, so the token is
        # exercised on its own; it is not an English word and must stay banned.
        self.assert_refused(proof("extern probe_impl"), "extern")

    def test_unseal(self):
        self.assert_refused(
            "import Mathlib\ndef probeDef : Nat := 0\nunseal probeDef\n"
            "theorem probe : (1 : Nat) = 1 := rfl\n",
            "unseal",
        )

    def test_set_option(self):
        self.assert_refused("import Mathlib\nset_option trace.Meta.Tactic.simp true\n"
                            "theorem probe : (1 : Nat) = 1 := rfl\n", "set_option")

    def test_modulo_percent(self):
        self.assert_refused(
            "import Mathlib\ntheorem probe : 5%2 = 1 := by decide\n", "%"
        )

    def test_hash_command(self):
        self.assert_refused(
            "import Mathlib\ntheorem probe : (1 : Nat) = 1 := rfl\n#eval probe\n", "#eval"
        )

    def test_implemented_by(self):
        self.assert_refused(proof("implemented_by probeImpl"), "implemented_by")

    def test_root_namespace(self):
        self.assert_refused(
            "import Mathlib\ntheorem probe : (1 : Nat) = 1 := _root_.rfl\n", "_root_"
        )


class GuardBaselineTest(unittest.TestCase):
    """The rest of the file-level contract still holds."""

    def test_plain_file_passes(self):
        self.assertIsNone(refusal(proof("elementary")))

    def test_missing_theorem_refused(self):
        self.assertIn(
            "no theorem",
            refusal("import Mathlib\nnamespace Probe\nend Probe\n") or "",
        )

    def test_import_after_header_refused(self):
        message = refusal("theorem probe : True := trivial\nimport Mathlib\n")
        self.assertIn("import", message or "")


if __name__ == "__main__":
    unittest.main()

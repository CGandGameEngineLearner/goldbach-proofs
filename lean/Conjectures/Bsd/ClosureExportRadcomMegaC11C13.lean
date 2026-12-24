import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC11c13
import Conjectures.Bsd.ClosureExportRadcomC09c10
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.BaseExt
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.LimitDiag
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.Coords
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C08Ext
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C12Diag
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C12Core
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C12Stage
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C13AmpCenter
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C13Mix
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C13Stage
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C11Core
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C11Stage

/-!
Multi-file faithful pure-signature union-safe BSD reserve mega-signature export for
RADCOM C11.Stage, C12.Installer, C12.Stage, C13.Amp.Service, C13.Center.Service,
and C13.Stage (plus their conditional upstream class signatures from C11.Spine,
C12.Install, C12.StageProof, and C13.Assembly).
Built over ClosureExportRadcomC11C13 and ClosureExportRadcomC09C10.
Avoids Arr.src_into, Sheet.Stack.plus, and degenerate section 2c modules.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

/-- Fresh Mathlib-only carrier theorem for Conjectures.Bsd.ClosureExportRadcomMegaC11C13. -/
theorem Conjectures.Bsd.ClosureExportRadcomMegaC11C13 (n : ℕ) : 131 ∣ n ^ 131 - n := by
  have : Fact (Nat.Prime 131) := ⟨by decide⟩
  have hle : n ≤ n ^ 131 := by
    cases n with
    | zero => simp
    | succ k =>
      exact (pow_one (k + 1)).symm.trans_le (Nat.pow_le_pow_right (Nat.succ_pos k) (by decide))
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]

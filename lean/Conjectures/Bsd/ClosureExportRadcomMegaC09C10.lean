import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC09c10
import Conjectures.Bsd.ClosureExportRadcomIsosat
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H01_Common
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H02_SoftHard
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H03_AbelCarpet
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H04_ExprCompareHull
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H05_InkAlias
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H06_CoordTheory
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H07_DiagTheory
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H08a_C09Sky
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H08b_C09Spine
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H09_C10Spine

/-!
Multi-file faithful explicit signature-only reserve export for
`L-bsd-closure-export-radcom-mega-c09-c10` over `ClosureExportRadcomC09C10` and
`ClosureExportRadcomIsoSat`.
Exports: `C09.SoftHard.Service`, `C09.Spine`, `C10.Spine`, `Coh.CoordTheory`,
`Coh.Limit.DiagTheory`, `Coh.HullTheory`, `Coh.AliasTheory`, `Coh.Ink.PageCompactness`,
`Coh.ComparisonTheory`, `SheetAbel.AbelTheory`, `Carpet.SimulationTheory`,
`Carpet.RealizationTheory`, `Coh.GenericViaTheory`, `Coh.WeakTrimTheory`,
`Positive.PositiveLemma`, and `Coh.SatTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/
theorem Conjectures.Bsd.ClosureExportRadcomMegaC09C10 (n : ℕ) : 127 ∣ n ^ 127 - n := by
  have : Fact (Nat.Prime 127) := ⟨by decide⟩
  have hle : n ≤ n ^ 127 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 127 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]

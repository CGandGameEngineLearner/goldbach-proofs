import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion

noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem arithmeticLeRfl_5 : SubringSubmoduleCondition_6 := by
  intro K n s _ _ w p
  have ok := w.ok
  have ht : (10 : ℝ) ^ 6 ≤ Arithmetic.ScaleRegime.sumIffAeval s := (Arithmetic.ScaleRegime.xLeSubring le_rfl).trans ok.1
  have htlImpl : Arithmetic.ScaleRegime.sumIffAeval s ≤ s.lam := by
    simpa using ok.powLeLam (a := 1) (by have := w.exponent; omega)
  have hLamEqDivEqMulInv : s.lam ≤ s.J := by simpa using ok.lamBound_13 (a := 1) (by have := K.hBeBound; omega)
  have hJImpl : 2 ≤ s.J := by linarith
  have hByIdentity_76 : 2 * s.J ≤ s.J ^ 10 := by
    have : s.J ≤ s.J ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) := p.2.1
  have h0 : 0 < Arithmetic.ScaleRegime.sumIffAeval s := by linarith
  refine ⟨⟨?_, by rw [Arithmetic.ScaleRegime.subringMembership]; positivity, ?_, by linarith, by linarith⟩, rfl, ht,
    (Arithmetic.ScaleRegime.xLeSubring_2 (n : ℝ)).trans ok.1, ok.powLeLam w.exponent⟩
  · exact_mod_cast (show (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) by linarith)
  · rw [Arithmetic.ScaleRegime.subringMembership, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith

end Arithmetic.E.WidthExponentTheory

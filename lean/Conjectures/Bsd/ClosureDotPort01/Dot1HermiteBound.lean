import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Hartley
import Conjectures.Bsd.ClosureShaSeed01.GaloisAmbient
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/- [NEED-PC1] Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   ShaFiniteness/Descent/Bounded.lean, blob 6864d247293e18559cdd9ef0be1c2896cd577e19.
   Apache-2.0, original finite_bounded_rdLog lemma; private namespace only. -/
noncomputable section
namespace Dot1ShaHermite
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits Real Module NumberField

theorem finite_bounded_rdLog (d : ℕ) (r : ℝ) :
    {K : Amb | ∃ _ : NumberField K, finrank ℚ K ≤ d ∧ rdLog K ≤ r}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (|r| * d))
  apply ((finite_of_discr_bdd ℂ N).image Subtype.val).subset
  rintro K ⟨_,hK,h⟩
  have hlog : log |(discr K : ℝ)| ≤ |r| * d := by
    apply le_trans (div_le_iff₀ (Nat.cast_pos.mpr finrank_pos) |>.mp (h.trans (le_abs_self r)))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK) (abs_nonneg _)
  rw [log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))] at hlog
  have : |discr K| ≤ N := by exact_mod_cast hlog.trans hN.le
  exact ⟨⟨K,inferInstance⟩,this,rfl⟩

end Dot1ShaHermite

import Conjectures.Collatz.AffineEntryTable.ScaleRotation
import Conjectures.Collatz.AffineEntryTable.LogRatioMain

noncomputable section
namespace EntryTable

/-- Scale both indices by a single threshold, including the small denominators. -/
theorem separate : ∃ c : ℝ, 0 < c ∧ Sep c := by
  obtain ⟨Q,hQ,approx⟩ := LogarithmExtension.LogRatio.Main.logRatio_eventual_lower_bound
    (7/2) (by norm_num)
  have hQp : 0 < Q := by omega
  have hQr : 0 < (Q:ℝ) := by positivity
  refine ⟨((Q:ℝ)^(7/2:ℝ))⁻¹,by positivity,fun q hq p => ?_⟩
  have hqr : 0 < (q:ℝ) := by positivity
  have e := approx ((Q:ℤ)*p) (Q*q) (Nat.le_mul_of_pos_right _ hq)
  rw [Nat.cast_mul,Int.cast_mul,Int.cast_natCast,Real.rpow_neg (by positivity)] at e
  have eg : α - (Q:ℝ) * p / (Q*q) = ((q:ℝ)*α - p) / q := by field_simp
  change (((Q:ℝ)*q)^(7/2:ℝ))⁻¹ ≤ |α-(Q:ℝ)*p/(Q*q)| at e
  have cv : (q:ℝ)^(7/2:ℝ) = (q:ℝ)^3 * Real.sqrt q := by
    rw [show (7:ℝ)/2 = (3:ℕ) + (1:ℝ)/2 by norm_num,Real.rpow_add hqr,
      Real.rpow_natCast,Real.sqrt_eq_rpow]
  rw [eg,abs_div,abs_of_pos hqr,Real.mul_rpow hQr.le hqr.le,cv] at e
  have hp : 0 < (Q:ℝ)^(7/2:ℝ) := by positivity
  have hr : 0 < Real.sqrt q := by positivity
  field_simp at e ⊢
  nlinarith only [e]

end EntryTable
end

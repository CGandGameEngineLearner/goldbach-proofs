-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps

open Filter Complex RamanujanSelberg GeneralLinearForms.SatakeSystemBackground

noncomputable section
namespace GeneralLinearForms.B.euler

def HasAbsLogNormLe (c : ℝ) (w : ℂ) : Prop := ‖w‖ ∈ Set.Icc (Real.exp (-c)) (Real.exp c)
variable {c d : ℝ} {w z : ℂ}

theorem HasAbsLogNormLe.iff : HasAbsLogNormLe c w ↔ w ≠ 0 ∧ |Real.log ‖w‖| ≤ c := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have p := (Real.exp_pos _).trans_le h.1
    exact ⟨norm_pos_iff.1 p, abs_le.2 ⟨(Real.le_log_iff_exp_le p).2 h.1, (Real.log_le_iff_le_exp p).2 h.2⟩⟩
  · have p := norm_pos_iff.2 h.1
    exact ⟨(Real.le_log_iff_exp_le p).1 (abs_le.1 h.2).1, (Real.log_le_iff_le_exp p).1 (abs_le.1 h.2).2⟩

theorem HasAbsLogNormLe.mono (h : HasAbsLogNormLe c w) (l : c ≤ d) : HasAbsLogNormLe d w := HasAbsLogNormLe.iff.2 ⟨(HasAbsLogNormLe.iff.1 h).1, (HasAbsLogNormLe.iff.1 h).2.trans l⟩

theorem HasAbsLogNormLe.inv (h : HasAbsLogNormLe c w) : HasAbsLogNormLe c w⁻¹ := by simpa [HasAbsLogNormLe.iff] using h

theorem HasAbsLogNormLe.mul (h : HasAbsLogNormLe c w) (k : HasAbsLogNormLe d z) : HasAbsLogNormLe (c + d) (w * z) := by
  rw [HasAbsLogNormLe.iff] at *
  refine ⟨mul_ne_zero h.1 k.1, ?_⟩
  rw [norm_mul, Real.log_mul (by simpa using h.1) (by simpa using k.1)]
  exact (abs_add_le ..).trans (add_le_add h.2 k.2)

theorem HasAbsLogNormLe.prod {ι : Type} {μ : Multiset ι} {f : ι → ℂ} {D : ℕ} (hc : 0 ≤ c) (hD : μ.card ≤ D) (h : ∀ m ∈ μ, HasAbsLogNormLe c (f m)) : HasAbsLogNormLe (c * D) (μ.map f).prod := by
  refine HasAbsLogNormLe.mono (c := c * μ.card) ?_ (by gcongr)
  clear hD
  induction μ using Multiset.induction_on with
  | empty => simp [HasAbsLogNormLe]
  | cons m μ ih => simpa [mul_add, add_comm] using (h m (by simp)).mul (ih fun x hx => h x (by simp [hx]))

theorem HasAbsLogNormLe.one_sub (h : ‖w‖ ≤ c) (l : c ≤ 1 / 2) : HasAbsLogNormLe (2 * c) (1 - w) := by
  have p := (norm_nonneg w).trans h
  have e := Real.add_one_le_exp (2 * c)
  have a := norm_sub_le 1 w
  have b := norm_sub_norm_le 1 w
  rw [norm_one] at a b
  refine ⟨?_, by linarith⟩
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [mul_le_mul (show 1 - c ≤ ‖1 - w‖ by linarith) e (by linarith) (norm_nonneg _)]

end GeneralLinearForms.B.euler
open GeneralLinearForms.B.euler


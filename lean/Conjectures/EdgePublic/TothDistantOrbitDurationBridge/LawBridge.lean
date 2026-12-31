import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Base
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.LawGaussian
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Heat

namespace DistantBridge

open MeasureTheory

theorem bridge_exists {d : ℕ} (_hd : 3 ≤ d) :
    ∃ κ : Measure (W d), IsProbabilityMeasure κ ∧ IsBridge κ := by
  refine ⟨DistantLaw.law d, DistantLaw.law_probability d, ?_⟩
  intro n t u
  simpa only [Fin.sum_univ_one] using DistantLaw.law_eval t (fun j => u j 0)

private lemma kernel_scale (x y a b k : ℝ) (hk : 0 < k) :
    a * Real.sqrt k * (b * Real.sqrt k) * (min (x / k) (y / k) - x / k * (y / k)) =
      a * b * (min x y - x * y / k) := by
  rw [min_div_div_right hk.le, show a * Real.sqrt k * (b * Real.sqrt k) =
    a * b * (Real.sqrt k)^2 by ring, Real.sq_sqrt hk.le]
  field_simp

theorem law_char {d : ℕ} {κ : Measure (W d)} [IsProbabilityMeasure κ] (h : IsBridge κ)
    (k n : ℕ) (t : Fin n → ℚ) (u : Fin n → Fin d → ℝ) (hk : 0 < k)
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ k) :
    (∫ w, TothFarBridge.test t u (rescale k w) ∂κ) =
      (TothFarBridge.gaussian k t u : ℂ) := by
  let s : Fin n → Q := fun j =>
    ⟨min 1 (max 0 (t j / k)), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hs (j : Fin n) : ((s j).val : ℝ) = (t j : ℝ) / k := by
    have hp : (0 : ℚ) < k := by exact_mod_cast hk
    have hm : t j / k ≤ 1 := (div_le_one hp).mpr (ht j).2
    simp [s, max_eq_right (div_nonneg (ht j).1 hp.le), min_eq_right hm]
  have e := h n s (fun j _ a => u j a * Real.sqrt k)
  simp only [Fin.sum_univ_one, hs, kernel_scale _ _ _ _ (k : ℝ) (by exact_mod_cast hk)] at e
  unfold TothFarBridge.test TothFarBridge.gaussian
  simp only [mul_assoc] at e
  simpa only [rescale, s, mul_assoc] using e

end DistantBridge

import Mathlib

namespace AffineZero

set_option maxRecDepth 4000 in
theorem numeric {x s J E t b η : ℝ} (hx : 0 < x) (hs : 1 ≤ s) (ht : 2 ≤ t)
    (he : 0 < η) (he1 : 30/η ≤ t) (he2 : 6*|b|/η ≤ t)
    (hj : |J-E| ≤ 10/t) (hb : |E/s - b| ≤ η/3) :
    |(x-2*(x/t^300))/t^2 * J / (s*x/t^2) - b| ≤ η := by
  have ht' : 0 < t := by linarith
  have hp : 0 < s := by linarith
  have ht1 : 10/t ≤ η/3 := (div_le_iff₀ ht').mpr (by linarith [(div_le_iff₀ he).mp he1])
  have hjs : |J/s - b| ≤ η/3 + η/3 := by
    apply (abs_sub_le _ (E/s) _).trans
    apply add_le_add _ hb
    rw [← sub_div,abs_div,abs_of_pos hp]
    exact (div_le_self (abs_nonneg _) hs).trans (hj.trans ht1)
  have hl : t ≤ t^300 := le_self_pow₀ (by linarith) (by decide)
  have hα : |1-2/t^300| ≤ 1 := by
    have h : 2/t^300 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact abs_le.mpr ⟨by linarith,by linarith [show 0 ≤ 2/t^300 by positivity]⟩
  have hβ : |2/t^300*b| ≤ η/3 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2/t^300),div_mul_eq_mul_div]
    apply (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*|b|) ht' hl).trans
    exact (div_le_iff₀ ht').mpr (by linarith [(div_le_iff₀ he).mp he2])
  have heq : (x-2*(x/t^300))/t^2 * J / (s*x/t^2) - b =
      (1 - 2 / t^300) * (J/s - b) - 2/t^300*b := by field_simp; ring
  rw [heq]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have hf := mul_le_mul hα hjs (abs_nonneg _) zero_le_one
  linarith

end AffineZero

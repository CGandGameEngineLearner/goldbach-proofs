import Conjectures.TriangleLogSaving.Mbr10.Cost

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset Filter MBarLog
open scoped Classical RealInnerProductSpace
noncomputable section
namespace MBR

variable {K : ℕ}

theorem wave_lip' {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    ‖wave a x - wave a y‖ ≤ a * |x-y| := by
  have he (z : ℝ) : wave a z = GammaSketch.E (a*z) := by
    rw [wave,GammaSketch.E,mul_comm _ Complex.I]
  rw [he,he]
  apply (Kernel.E_lip _ _).trans
  rw [←mul_sub,abs_mul,abs_of_nonneg ha]

theorem pairC_bound {v : Freq K → ℂ} {C : ℝ} (hc : 0 ≤ C) (h : ∀ k, ‖v k‖ ≤ C) :
    ‖pairC v‖ ≤ √(K:ℝ) * C := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [pairC_norm,mul_pow,sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : Freq K, C^2 := sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (h k) _
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (grid_size K) (sq_nonneg _)

theorem moment_bound (hK : 2 ≤ K) (x y : ℝ) :
    ‖moment K x - moment K y‖ ≤ √(K:ℝ) * (log (ht K) * |x-y|) := by
  have hl := log_pos (ht_gt hK)
  rw [moment,moment,pairC_sub]
  apply pairC_bound (by positivity)
  intro k
  have hf := (fracFreq_range hK k).1
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hf)]
  apply (mul_le_mul_of_nonneg_left (wave_lip' (freq_range k).1.le x y) (inv_pos.mpr hf).le).trans
  have he : (fracFreq k)⁻¹ * freq k = log (ht K) := by
    have h := (freq_range k).1
    rw [fracFreq,inv_div,div_mul_cancel₀ _ h.ne']
  rw [←mul_assoc,he]

theorem small_move (hK : 2 ≤ K) {x y z : ℝ} (hx : |x-z| ≤ 1/log (ht K))
    (hy : |y-z| ≤ 1/log (ht K)) :
    ‖moment K x - moment K y‖ ≤ 2*√(K:ℝ) := by
  have hl := log_pos (ht_gt hK)
  apply (moment_bound hK x y).trans
  rw [mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  rw [mul_comm,←le_div_iff₀ hl]
  rw [show (2:ℝ) = 1+1 by norm_num,add_div]
  exact (abs_sub_le x z y).trans (add_le_add hx ((abs_sub_comm z y).le.trans hy))


end MBR
end

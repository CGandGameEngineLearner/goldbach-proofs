import Mathlib

namespace F8Direct.EM10
open Finset
noncomputable section

theorem norm_factor_sq_le {σ : ℝ} (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4)
    {j : ℕ} (hj : j < 10) :
    ‖((σ : ℂ) + 1000 * Complex.I) + j‖ ^ 2 ≤ 1000121 := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj9 : (j : ℝ) ≤ 9 := by exact_mod_cast (show j ≤ 9 by omega)
  have hlow : 0 ≤ σ + j := by linarith
  have hhigh : σ + j ≤ 11 := by linarith
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im]
  norm_num
  nlinarith [mul_nonneg hlow (sub_nonneg.mpr hhigh)]

theorem norm_rising_ten_le {σ : ℝ} (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) :
    ‖∏ j ∈ Finset.range 10, (((σ : ℂ) + 1000 * Complex.I) + j)‖ ≤
      (1000121 : ℝ)^5 := by
  let f : ℕ → ℂ := fun j => ((σ : ℂ) + 1000 * Complex.I) + j
  have hprod : (∏ j ∈ Finset.range 10, ‖f j‖ ^ 2) ≤ (1000121 : ℝ)^10 := by
    calc (∏ j ∈ Finset.range 10, ‖f j‖ ^ 2)
        ≤ ∏ _j ∈ Finset.range 10, (1000121 : ℝ) := by
          exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j hj =>
            norm_factor_sq_le hσ0 hσ1 (Finset.mem_range.mp hj))
      _ = (1000121 : ℝ)^10 := by simp
  have hs : ‖∏ j ∈ Finset.range 10, f j‖ ^ 2 ≤ ((1000121 : ℝ)^5)^2 := by
    rw [norm_prod, ← Finset.prod_pow]
    convert hprod using 1 <;> norm_num [← pow_mul]
  have hp : (0 : ℝ) ≤ (1000121 : ℝ)^5 := by positivity
  nlinarith [norm_nonneg (∏ j ∈ Finset.range 10, f j)]

theorem ascPochhammer_eq_prod (n : ℕ) (s : ℂ) :
    (ascPochhammer ℂ n).eval s = ∏ j ∈ Finset.range n, (s + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

theorem norm_ascPochhammer_ten_le {σ : ℝ}
    (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) :
    ‖(ascPochhammer ℂ 10).eval ((σ : ℂ) + 1000 * Complex.I)‖ ≤
      (1000121 : ℝ)^5 := by
  rw [ascPochhammer_eq_prod]
  exact norm_rising_ten_le hσ0 hσ1

end
end F8Direct.EM10

import Conjectures.Goldbach.F8Direct.EMD2Rising
import Conjectures.Goldbach.F8Direct.EMD2Bernoulli

namespace F8Direct.EM10
open Finset
noncomputable section

theorem correction_power_norm_le {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    ‖((400 : ℂ)+a)^(-(2*k-1 : ℂ))‖ ≤ 1 / (400 : ℝ)^(2*k-1) := by
  have hm : 1 ≤ 2*k := by omega
  have he : (2*k-1 : ℂ) = ((2*k-1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [he, Complex.cpow_neg, Complex.cpow_natCast, norm_inv, norm_pow]
  have hz : ‖(400 : ℂ)+a‖ = (400 : ℝ)+a := by
    rw [← Complex.ofReal_ofNat 400, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [hz, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by norm_num) (by linarith) _)

theorem correction_coeff_norm (k : ℕ) :
    ‖(bernoulli (2*k) : ℂ)/(Nat.factorial (2*k) : ℂ)‖ =
      |(bernoulli (2*k) : ℝ)/(Nat.factorial (2*k) : ℝ)| := by
  have he : (bernoulli (2*k) : ℂ)/(Nat.factorial (2*k) : ℂ) =
      Complex.ofReal ((bernoulli (2*k) : ℝ)/(Nat.factorial (2*k) : ℝ)) := by push_cast; rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs]

theorem scaled_polynomial_term_bound {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : 1 ≤ k)
    (v : ℂ) {c : ℝ} (hc : 0 ≤ c) (hv : ‖v‖ ≤ c * (1200 : ℝ)^(2*k-1)) :
    ‖((bernoulli (2*k) : ℂ)/(Nat.factorial (2*k) : ℂ)) * v *
      ((400 : ℂ)+a)^(-(2*k-1 : ℂ))‖ ≤ c * bernoulliWeight k := by
  rw [norm_mul, norm_mul, correction_coeff_norm]
  calc _ ≤ (|(bernoulli (2*k) : ℝ)/(Nat.factorial (2*k) : ℝ)| *
      (c * (1200 : ℝ)^(2*k-1))) * (1/(400 : ℝ)^(2*k-1)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
          (correction_power_norm_le ha hk) (norm_nonneg _) (by positivity)
    _ = c * bernoulliWeight k := by
      unfold bernoulliWeight
      have hp : (1200 : ℝ)^(2*k-1) / (400 : ℝ)^(2*k-1) = (3 : ℝ)^(2*k-1) := by
        rw [← div_pow]
        norm_num
      calc _ = c * |(bernoulli (2*k) : ℝ)/(Nat.factorial (2*k) : ℝ)| *
          ((1200 : ℝ)^(2*k-1)/(400 : ℝ)^(2*k-1)) := by ring
        _ = _ := by rw [hp]; ring

theorem correction_term_three_bounds {σ a : ℝ}
    (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) (ha : 0 ≤ a)
    {k : ℕ} (hk : k ∈ Icc (1 : ℕ) 5) :
    let s := (σ : ℂ)+1000*Complex.I
    let b := (bernoulli (2*k) : ℂ)/(Nat.factorial (2*k) : ℂ)
    let z := ((400 : ℂ)+a)^(-(2*k-1 : ℂ))
    ‖b*(ascPochhammer ℂ (2*k-1)).eval s*z‖ ≤ bernoulliWeight k ∧
    ‖b*((ascPochhammer ℂ (2*k-1)).derivative).eval s*z‖ ≤
      (9/1200 : ℝ)*bernoulliWeight k ∧
    ‖b*((ascPochhammer ℂ (2*k-1)).derivative.derivative).eval s*z‖ ≤
      (72/1200^2 : ℝ)*bernoulliWeight k := by
  obtain ⟨hk0,hk5⟩ := mem_Icc.mp hk
  have hm0 : 1 ≤ 2*k-1 := by omega
  have hm9 : 2*k-1 ≤ 9 := by omega
  have hm0r : (1 : ℝ) ≤ (2*k-1 : ℕ) := by exact_mod_cast hm0
  have hm9r : ((2*k-1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast hm9
  obtain ⟨h0,h1,h2⟩ := rising_derivative_norm_bounds_on_line hσ0 hσ1 hm9
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul] using scaled_polynomial_term_bound ha hk0
      ((ascPochhammer ℂ (2*k-1)).eval ((σ : ℂ)+1000*Complex.I))
      (c := 1) (by norm_num) (by simpa using h0)
  · apply scaled_polynomial_term_bound ha hk0 _ (by norm_num : (0 : ℝ) ≤ 9/1200)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · apply scaled_polynomial_term_bound ha hk0 _ (by norm_num : (0 : ℝ) ≤ 72/1200^2)
    apply h2.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hm : ((2*k-1 : ℕ) : ℝ)*(((2*k-1 : ℕ) : ℝ)-1) ≤ 72 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm0r) (sub_nonneg.mpr hm9r)]
    exact div_le_div_of_nonneg_right hm (by norm_num)

end
end F8Direct.EM10

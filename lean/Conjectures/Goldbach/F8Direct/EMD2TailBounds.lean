import Conjectures.Goldbach.F8Direct.EMD2TermBounds
import Conjectures.Goldbach.F8Direct.EMD2TailDerivatives

namespace F8Direct.EM10
open Finset
noncomputable section

theorem norm_line_sub_one_ge (σ : ℝ) :
    (1000 : ℝ) ≤ ‖((σ : ℂ)+1000*Complex.I)-1‖ := by
  have h := Complex.abs_im_le_norm (((σ : ℂ)+1000*Complex.I)-1)
  norm_num at h
  exact h

theorem line_ne_one (σ : ℝ) : (σ : ℂ)+1000*Complex.I ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  norm_num at this

theorem weighted_correction_sum_norm_le (v : ℕ → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k ∈ Icc (1 : ℕ) 5, ‖v k‖ ≤ c*bernoulliWeight k) :
    ‖∑ k ∈ Icc (1 : ℕ) 5, v k‖ ≤ c*(3/10 : ℝ) := by
  calc _ ≤ ∑ k ∈ Icc (1 : ℕ) 5, ‖v k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Icc (1 : ℕ) 5, c*bernoulliWeight k := sum_le_sum h
    _ = c * ∑ k ∈ Icc (1 : ℕ) 5, bernoulliWeight k := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left bernoulliWeight_sum_le hc

theorem correction_rational_norms {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (σ : ℝ) :
    let s := (σ : ℂ)+1000*Complex.I
    ‖((400 : ℂ)+a)/(s-1)‖ ≤ (401/1000 : ℝ) ∧
    ‖-((400 : ℂ)+a)/(s-1)^2‖ ≤ (401/1000^2 : ℝ) ∧
    ‖2*((400 : ℂ)+a)/(s-1)^3‖ ≤ (802/1000^3 : ℝ) := by
  have hz : ‖(400 : ℂ)+a‖ ≤ (401 : ℝ) := by
    rw [← Complex.ofReal_ofNat 400, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hd := norm_line_sub_one_ge σ
  have hd2 : (1000 : ℝ)^2 ≤ ‖((σ : ℂ)+1000*Complex.I)-1‖^2 :=
    pow_le_pow_left₀ (by norm_num) hd 2
  have hd3 : (1000 : ℝ)^3 ≤ ‖((σ : ℂ)+1000*Complex.I)-1‖^3 :=
    pow_le_pow_left₀ (by norm_num) hd 3
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_div]
    exact div_le_div₀ (by norm_num) hz (by norm_num) hd
  · rw [norm_div, norm_neg, norm_pow]
    exact div_le_div₀ (by norm_num) hz (by norm_num) hd2
  · rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
    exact div_le_div₀ (by positivity) (by linarith) (by norm_num) hd3

theorem correctionPolynomial_three_norm_bounds {σ a : ℝ}
    (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    let s := (σ : ℂ)+1000*Complex.I
    ‖correctionPolynomial s a‖ ≤ (5/4 : ℝ) ∧
    ‖correctionPolynomialD1 s a‖ ≤ (3/1000 : ℝ) ∧
    ‖correctionPolynomialD2 s a‖ ≤ (1/50000 : ℝ) := by
  let s := (σ : ℂ)+1000*Complex.I
  let b : ℕ → ℂ := fun k => (bernoulli (2*k) : ℂ)/(Nat.factorial (2*k) : ℂ)
  let z : ℕ → ℂ := fun k => ((400 : ℂ)+a)^(-(2*k-1 : ℂ))
  have h0 : ‖∑ k ∈ Icc (1 : ℕ) 5, b k*(ascPochhammer ℂ (2*k-1)).eval s*z k‖ ≤
      (3/10 : ℝ) := by
    apply le_trans (weighted_correction_sum_norm_le _ (c := 1) (by norm_num) _) (by norm_num)
    intro k hk
    simpa only [one_mul] using (correction_term_three_bounds hσ0 hσ1 ha0 hk).1
  have h1 : ‖∑ k ∈ Icc (1 : ℕ) 5, b k*((ascPochhammer ℂ (2*k-1)).derivative).eval s*z k‖ ≤
      (9/1200 : ℝ)*(3/10) := by
    apply weighted_correction_sum_norm_le _ (by norm_num)
    intro k hk
    exact (correction_term_three_bounds hσ0 hσ1 ha0 hk).2.1
  have h2 : ‖∑ k ∈ Icc (1 : ℕ) 5, b k*((ascPochhammer ℂ (2*k-1)).derivative.derivative).eval s*z k‖ ≤
      (72/1200^2 : ℝ)*(3/10) := by
    apply weighted_correction_sum_norm_le _ (by norm_num)
    intro k hk
    exact (correction_term_three_bounds hσ0 hσ1 ha0 hk).2.2
  obtain ⟨hr0,hr1,hr2⟩ := correction_rational_norms ha0 ha1 σ
  change ‖correctionPolynomial s a‖ ≤ _ ∧ ‖correctionPolynomialD1 s a‖ ≤ _ ∧
    ‖correctionPolynomialD2 s a‖ ≤ _
  refine ⟨?_, ?_, ?_⟩
  · unfold correctionPolynomial
    have ha := norm_add_le (((400 : ℂ)+a)/(s-1)+1/2)
      (∑ k ∈ Icc (1 : ℕ) 5, b k*(ascPochhammer ℂ (2*k-1)).eval s*z k)
    have hb := norm_add_le (((400 : ℂ)+a)/(s-1)) (1/2 : ℂ)
    rw [show ‖(1/2 : ℂ)‖ = (1/2 : ℝ) by norm_num] at hb
    change ‖((400 : ℂ)+a)/(s-1)‖ ≤ _ at hr0
    linarith
  · unfold correctionPolynomialD1
    have ha := norm_add_le (-((400 : ℂ)+a)/(s-1)^2)
      (∑ k ∈ Icc (1 : ℕ) 5, b k*((ascPochhammer ℂ (2*k-1)).derivative).eval s*z k)
    change ‖-((400 : ℂ)+a)/(s-1)^2‖ ≤ _ at hr1
    linarith
  · unfold correctionPolynomialD2
    have ha := norm_add_le (2*((400 : ℂ)+a)/(s-1)^3)
      (∑ k ∈ Icc (1 : ℕ) 5, b k*((ascPochhammer ℂ (2*k-1)).derivative.derivative).eval s*z k)
    change ‖2*((400 : ℂ)+a)/(s-1)^3‖ ≤ _ at hr2
    linarith

end
end F8Direct.EM10

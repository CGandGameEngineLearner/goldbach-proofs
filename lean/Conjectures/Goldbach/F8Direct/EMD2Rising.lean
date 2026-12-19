import Conjectures.Goldbach.F8Direct.EM10Rising

namespace F8Direct.EM10
noncomputable section

theorem rising_derivative_succ (m : ℕ) (s : ℂ) :
    ((ascPochhammer ℂ (m+1)).derivative).eval s =
      ((ascPochhammer ℂ m).derivative).eval s * (s+m) +
        (ascPochhammer ℂ m).eval s := by
  rw [ascPochhammer_succ_right]
  simp [Polynomial.derivative_mul, Polynomial.eval_mul, Polynomial.eval_add]

theorem rising_second_derivative_succ (m : ℕ) (s : ℂ) :
    ((ascPochhammer ℂ (m+1)).derivative.derivative).eval s =
      ((ascPochhammer ℂ m).derivative.derivative).eval s * (s+m) +
        2 * ((ascPochhammer ℂ m).derivative).eval s := by
  rw [ascPochhammer_succ_right]
  simp [Polynomial.derivative_mul, Polynomial.eval_mul, Polynomial.eval_add]
  ring

theorem rising_derivative_norm_bounds (m : ℕ) (s : ℂ)
    (hf : ∀ j < m, ‖s+(j : ℂ)‖ ≤ 1200) :
    ‖(ascPochhammer ℂ m).eval s‖ ≤ (1200 : ℝ)^m ∧
    ‖((ascPochhammer ℂ m).derivative).eval s‖ ≤ (m : ℝ)/1200 * (1200 : ℝ)^m ∧
    ‖((ascPochhammer ℂ m).derivative.derivative).eval s‖ ≤
      ((m : ℝ)*((m : ℝ)-1)/1200^2) * (1200 : ℝ)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h0,h1,h2⟩ := ih (fun j hj => hf j (Nat.lt_trans hj (Nat.lt_succ_self m)))
    have hm := hf m (Nat.lt_succ_self m)
    have b0 : ‖(ascPochhammer ℂ m).eval s * (s+m)‖ ≤ (1200 : ℝ)^m * 1200 := by
      rw [norm_mul]
      exact mul_le_mul h0 hm (norm_nonneg _) (by positivity)
    have b1 : ‖((ascPochhammer ℂ m).derivative).eval s * (s+m)‖ ≤
        ((m : ℝ)/1200 * (1200 : ℝ)^m) * 1200 := by
      rw [norm_mul]
      exact mul_le_mul h1 hm (norm_nonneg _) (by positivity)
    have b2 : ‖((ascPochhammer ℂ m).derivative.derivative).eval s * (s+m)‖ ≤
        (((m : ℝ)*((m : ℝ)-1)/1200^2) * (1200 : ℝ)^m) * 1200 := by
      rw [norm_mul]
      apply mul_le_mul h2 hm (norm_nonneg _)
      exact (norm_nonneg _).trans h2
    refine ⟨?_, ?_, ?_⟩
    · simpa only [ascPochhammer_succ_eval, pow_succ] using b0
    · rw [rising_derivative_succ]
      calc _ ≤ ‖((ascPochhammer ℂ m).derivative).eval s * (s+m)‖ +
          ‖(ascPochhammer ℂ m).eval s‖ := norm_add_le _ _
        _ ≤ ((m : ℝ)/1200 * (1200 : ℝ)^m) * 1200 + (1200 : ℝ)^m := add_le_add b1 h0
        _ = _ := by push_cast; rw [pow_succ]; ring
    · rw [rising_second_derivative_succ]
      calc _ ≤ ‖((ascPochhammer ℂ m).derivative.derivative).eval s * (s+m)‖ +
          ‖2 * ((ascPochhammer ℂ m).derivative).eval s‖ := norm_add_le _ _
        _ ≤ (((m : ℝ)*((m : ℝ)-1)/1200^2) * (1200 : ℝ)^m) * 1200 +
          2 * ((m : ℝ)/1200 * (1200 : ℝ)^m) := by
            have hn : ‖(2 : ℂ) * ((ascPochhammer ℂ m).derivative).eval s‖ ≤
                2 * ((m : ℝ)/1200 * (1200 : ℝ)^m) := by
              simpa only [norm_mul, Complex.norm_ofNat] using
                mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 by norm_num)
            exact add_le_add b2 hn
        _ = _ := by push_cast; rw [pow_succ]; ring

theorem norm_factor_le_1200 {σ : ℝ} (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4)
    {j : ℕ} (hj : j < 10) : ‖((σ : ℂ)+1000*Complex.I)+(j : ℂ)‖ ≤ 1200 := by
  have h := norm_factor_sq_le hσ0 hσ1 hj
  nlinarith [norm_nonneg (((σ : ℂ)+1000*Complex.I)+(j : ℂ))]

theorem rising_derivative_norm_bounds_on_line {σ : ℝ}
    (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) {m : ℕ} (hm : m ≤ 9) :
    ‖(ascPochhammer ℂ m).eval ((σ : ℂ)+1000*Complex.I)‖ ≤ (1200 : ℝ)^m ∧
    ‖((ascPochhammer ℂ m).derivative).eval ((σ : ℂ)+1000*Complex.I)‖ ≤
      (m : ℝ)/1200 * (1200 : ℝ)^m ∧
    ‖((ascPochhammer ℂ m).derivative.derivative).eval ((σ : ℂ)+1000*Complex.I)‖ ≤
      ((m : ℝ)*((m : ℝ)-1)/1200^2) * (1200 : ℝ)^m := by
  apply rising_derivative_norm_bounds
  intro j hj
  exact norm_factor_le_1200 hσ0 hσ1 (by omega)

end
end F8Direct.EM10

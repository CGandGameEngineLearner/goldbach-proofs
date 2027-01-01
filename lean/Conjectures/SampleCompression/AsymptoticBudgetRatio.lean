import Mathlib

set_option maxHeartbeats 2000000 in
theorem Conjectures.SampleCompression.AsymptoticBudgetRatio : (by
  classical
  exact ∀ F : ℕ → ℕ, Monotone F →
    (∀ m t : ℕ, 2 ≤ m → t * F m ≤ F (m^t)) →
    ∀ c : ℝ, 0 ≤ c →
      ((∃ m : ℕ, 2 ≤ m ∧ c * Real.log m < (F m : ℝ) * Real.log 2) ↔
      ∃ N : ℕ, ∀ n ≥ N, 2 ≤ n ∧ c * Real.log n < (F n : ℝ) * Real.log 2)) := by
  classical
  intro F mono rep c pos
  constructor
  · rintro ⟨m,hm,gap⟩
    let D := (F m:ℝ)*Real.log 2 - c*Real.log m
    have pd : 0 < D := sub_pos.mpr gap
    obtain ⟨r,hr⟩ := exists_nat_gt (c*Real.log m / D)
    have hi := (div_lt_iff₀ pd).mp hr
    refine ⟨max 2 (m^r),?_⟩
    intro n hn
    obtain ⟨nn,rn⟩ := max_le_iff.mp hn
    refine ⟨nn,?_⟩
    let t := Nat.log m n
    have rt : r ≤ t := Nat.le_log_of_pow_le (by omega) rn
    have lo : m^t ≤ n := Nat.pow_log_le_self m (by omega)
    have top : n < m^(t+1) := Nat.lt_pow_succ_log_self (by omega) n
    have b : (n:ℝ) < (m:ℝ)^(t+1) := by exact_mod_cast top
    have logb := Real.log_lt_log (by exact_mod_cast (show 0 < n by omega)) b
    rw [Real.log_pow] at logb
    push_cast at logb
    have up := mul_le_mul_of_nonneg_left logb.le pos
    have hl : (t:ℝ) * F m ≤ F n := by exact_mod_cast (rep m t hm).trans (mono lo)
    have l := mul_le_mul_of_nonneg_right hl (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    have m1 := hi.trans_le (mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ t by exact_mod_cast rt) pd.le)
    unfold D at m1
    linarith
  · rintro ⟨N,hN⟩
    exact ⟨N,hN N le_rfl⟩

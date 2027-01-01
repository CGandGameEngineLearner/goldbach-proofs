import Mathlib

theorem Conjectures.Goldbach.CutMiddleDivisorMajorDenominator : (∀ n m a d q u b2 b3 s t : ℕ,
  Even n → 4 ≤ n → m ≤ n → u < b2 → b2 < a → a ≤ b3 →
  u < d → d ≤ a → u < q → 1 ≤ s → s ≤ b2 → t ≤ s → Nat.Coprime t s →
  u + 1 ≤ d ∧ d ≤ a ∧ a ≤ b3 ∧ u + 1 ≤ q ∧ 2 * u + 2 ≤ d + q ∧
  s < a ∧ t < a ∧ s ≤ b2 ∧ b2 < b3 ∧ m ≤ n ∧ Nat.Coprime t s) := by
  intro n m a d q u b2 b3 s t hy_1 hy_2 hy_3 hy_4 hy_5 hy_6 hy_7 hy_8 hy_9 hy_10 hy_11 hy_12 hy_13
  have h_1 : (u + 1 ≤ d) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | assumption
        | (omega)
        | omega
        | (exact Nat.le_of_dvd (by omega) (by assumption))
        | (exact Nat.le_of_dvd (by assumption) (by assumption))
        | (exact Nat.gcd_le_left _ (by omega))
        | (exact Nat.gcd_le_right _ (by omega))
        | (exact Nat.gcd_pos_of_pos_left _ (by omega))
        | (exact Nat.gcd_pos_of_pos_right _ (by omega))
        | (exact Nat.pos_of_dvd_of_pos (by assumption) (by omega))
        | (exact Nat.pos_of_dvd_of_pos (by assumption) (by assumption))
        | (exact Nat.Prime.two_le (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.le_of_dvd (by omega) (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.le_of_dvd (by assumption) (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.mul_le_mul_right _ (by omega))
        | (apply le_trans ?_ (by assumption); exact Nat.mul_le_mul_right _ (by assumption))
        | (exact le_trans (Nat.mul_le_mul_left _ (by omega)) (le_of_eq (Nat.mul_div_cancel' (by assumption))))
        | (exact le_trans (Nat.mul_le_mul_left _ (by assumption)) (by assumption))
        | (exact Nat.mul_le_mul (by assumption) (by assumption))
        | (rw [pow_two]; exact Nat.mul_le_mul (by assumption) (by assumption))
        | (exact le_trans (by assumption) (by assumption))
        | (exact le_of_lt (by assumption))
        | (exact Nat.le_of_eq (by assumption))
        | (positivity; done)
        | nlinarith
        | (simp_all)
  have h_2 : (d ≤ a) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | exact hy_8
        | assumption
        | (omega)
        | omega
        | (exact Nat.le_of_dvd (by omega) (by assumption))
        | (exact Nat.le_of_dvd (by assumption) (by assumption))
        | (exact Nat.gcd_le_left _ (by omega))
        | (exact Nat.gcd_le_right _ (by omega))
        | (exact Nat.gcd_pos_of_pos_left _ (by omega))
        | (exact Nat.gcd_pos_of_pos_right _ (by omega))
        | (exact Nat.pos_of_dvd_of_pos (by assumption) (by omega))
        | (exact Nat.pos_of_dvd_of_pos (by assumption) (by assumption))
        | (exact Nat.Prime.two_le (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.le_of_dvd (by omega) (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.le_of_dvd (by assumption) (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.mul_le_mul_right _ (by omega))
        | (apply le_trans ?_ (by assumption); exact Nat.mul_le_mul_right _ (by assumption))
        | (exact le_trans (Nat.mul_le_mul_left _ (by omega)) (le_of_eq (Nat.mul_div_cancel' (by assumption))))
        | (exact le_trans (Nat.mul_le_mul_left _ (by assumption)) (by assumption))
        | (exact Nat.mul_le_mul (by assumption) (by assumption))
        | (rw [pow_two]; exact Nat.mul_le_mul (by assumption) (by assumption))
        | (exact le_trans (by assumption) (by assumption))
        | (exact le_of_lt (by assumption))
        | (exact Nat.le_of_eq (by assumption))
        | (positivity; done)
        | nlinarith
        | (simp_all)
  have h_3 : (a ≤ b3) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | exact hy_6
        | assumption
        | (omega)
        | omega
        | (exact Nat.le_of_dvd (by omega) (by assumption))
        | (exact Nat.le_of_dvd (by assumption) (by assumption))
        | (exact Nat.gcd_le_left _ (by omega))
        | (exact Nat.gcd_le_right _ (by omega))
        | (exact Nat.gcd_pos_of_pos_left _ (by omega))
        | (exact Nat.gcd_pos_of_pos_right _ (by omega))
        | (exact Nat.pos_of_dvd_of_pos (by assumption) (by omega))
        | (exact Nat.pos_of_dvd_of_pos (by assumption) (by assumption))
        | (exact Nat.Prime.two_le (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.le_of_dvd (by omega) (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.le_of_dvd (by assumption) (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.mul_le_mul_right _ (by omega))
        | (apply le_trans ?_ (by assumption); exact Nat.mul_le_mul_right _ (by assumption))
        | (exact le_trans (Nat.mul_le_mul_left _ (by omega)) (le_of_eq (Nat.mul_div_cancel' (by assumption))))
        | (exact le_trans (Nat.mul_le_mul_left _ (by assumption)) (by assumption))
        | (exact Nat.mul_le_mul (by assumption) (by assumption))
        | (rw [pow_two]; exact Nat.mul_le_mul (by assumption) (by assumption))
        | (exact le_trans (by assumption) (by assumption))
        | (exact le_of_lt (by assumption))
        | (exact Nat.le_of_eq (by assumption))
        | (positivity; done)
        | nlinarith
        | (simp_all)
  have h_4 : (u + 1 ≤ q) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | assumption
        | (omega)
        | omega
        | (exact Nat.le_of_dvd (by omega) (by assumption))
        | (exact Nat.le_of_dvd (by assumption) (by assumption))
        | (exact Nat.gcd_le_left _ (by omega))
        | (exact Nat.gcd_le_right _ (by omega))
        | (exact Nat.gcd_pos_of_pos_left _ (by omega))
        | (exact Nat.gcd_pos_of_pos_right _ (by omega))
        | (exact Nat.pos_of_dvd_of_pos (by assumption) (by omega))
        | (exact Nat.pos_of_dvd_of_pos (by assumption) (by assumption))
        | (exact Nat.Prime.two_le (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.le_of_dvd (by omega) (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.le_of_dvd (by assumption) (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.mul_le_mul_right _ (by omega))
        | (apply le_trans ?_ (by assumption); exact Nat.mul_le_mul_right _ (by assumption))
        | (exact le_trans (Nat.mul_le_mul_left _ (by omega)) (le_of_eq (Nat.mul_div_cancel' (by assumption))))
        | (exact le_trans (Nat.mul_le_mul_left _ (by assumption)) (by assumption))
        | (exact Nat.mul_le_mul (by assumption) (by assumption))
        | (rw [pow_two]; exact Nat.mul_le_mul (by assumption) (by assumption))
        | (exact le_trans (by assumption) (by assumption))
        | (exact le_of_lt (by assumption))
        | (exact Nat.le_of_eq (by assumption))
        | (positivity; done)
        | nlinarith
        | (simp_all)
  have h_5 : (2 * u + 2 ≤ d + q) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | assumption
        | (omega)
        | omega
        | (exact Nat.le_of_dvd (by omega) (by assumption))
        | (exact Nat.le_of_dvd (by assumption) (by assumption))
        | (exact Nat.gcd_le_left _ (by omega))
        | (exact Nat.gcd_le_right _ (by omega))
        | (exact Nat.gcd_pos_of_pos_left _ (by omega))
        | (exact Nat.gcd_pos_of_pos_right _ (by omega))
        | (exact Nat.pos_of_dvd_of_pos (by assumption) (by omega))
        | (exact Nat.pos_of_dvd_of_pos (by assumption) (by assumption))
        | (exact Nat.Prime.two_le (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.le_of_dvd (by omega) (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.le_of_dvd (by assumption) (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.mul_le_mul_right _ (by omega))
        | (apply le_trans ?_ (by assumption); exact Nat.mul_le_mul_right _ (by assumption))
        | (exact le_trans (Nat.mul_le_mul_left _ (by omega)) (le_of_eq (Nat.mul_div_cancel' (by assumption))))
        | (exact le_trans (Nat.mul_le_mul_left _ (by assumption)) (by assumption))
        | (exact Nat.mul_le_mul (by assumption) (by assumption))
        | (rw [pow_two]; exact Nat.mul_le_mul (by assumption) (by assumption))
        | (exact le_trans (by assumption) (by assumption))
        | (exact le_of_lt (by assumption))
        | (exact Nat.le_of_eq (by assumption))
        | (positivity; done)
        | nlinarith
        | (simp_all)
  have h_6 : (s < a) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | (simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using (lt_of_le_of_lt hy_11 hy_5))
        | (simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using (lt_of_le_of_lt hy_11 (lt_of_lt_of_le hy_5 hy_6)))
        | (simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using (lt_of_lt_of_le (lt_of_le_of_lt hy_11 hy_5) hy_6))
        | exact (lt_of_le_of_lt hy_11 hy_5)
        | assumption
        | (exact lt_of_le_of_ne (by omega) (by omega))
        | (omega)
        | omega
        | (exact lt_of_le_of_lt (by assumption) (by assumption))
        | (exact lt_of_lt_of_le (by assumption) (by assumption))
        | (exact lt_of_lt_of_le (by assumption) (Nat.mul_le_mul_right _ (by assumption)))
        | (exact lt_of_lt_of_le (by assumption) (Nat.mul_le_mul_right _ (by omega)))
        | (apply lt_of_le_of_lt ?_ (by assumption); exact Nat.le_of_dvd (by omega) (by assumption))
        | (apply lt_of_le_of_lt ?_ (by assumption); exact Nat.le_of_dvd (by assumption) (by assumption))
        | (apply lt_of_le_of_lt ?_ (by assumption); exact Nat.mul_le_mul_left _ (by omega))
        | (apply lt_of_le_of_lt ?_ (by assumption); exact Nat.mul_le_mul_left _ (by assumption))
        | (apply lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)); intro heq; rw [heq] at *; contradiction)
        | (apply Nat.pos_of_ne_zero; intro hm; simp only [hm, Nat.zero_div] at *; omega)
        | (exact Nat.pos_of_ne_zero (by intro hm; simp only [hm, Nat.zero_div] at *; omega))
        | (by_contra h; push_neg at h; nlinarith)
        | nlinarith
        | (simp_all)
  have h_7 : (t < a) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | (simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using (lt_of_le_of_lt hy_12 (lt_of_le_of_lt hy_11 hy_5)))
        | (simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using (lt_of_le_of_lt (le_trans hy_12 hy_11) hy_5))
        | (simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using (lt_of_le_of_lt hy_12 (lt_of_le_of_lt hy_11 (lt_of_lt_of_le hy_5 hy_6))))
        | (simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using (lt_of_le_of_lt (le_trans hy_12 hy_11) (lt_of_lt_of_le hy_5 hy_6)))
        | exact (lt_of_le_of_lt hy_12 (lt_of_le_of_lt hy_11 hy_5))
        | exact (lt_of_le_of_lt (le_trans hy_12 hy_11) hy_5)
        | exact (lt_of_le_of_lt hy_12 h_6)
        | assumption
        | (exact lt_of_le_of_ne (by omega) (by omega))
        | (omega)
        | omega
        | (exact lt_of_le_of_lt (by assumption) (by assumption))
        | (exact lt_of_lt_of_le (by assumption) (by assumption))
        | (exact lt_of_lt_of_le (by assumption) (Nat.mul_le_mul_right _ (by assumption)))
        | (exact lt_of_lt_of_le (by assumption) (Nat.mul_le_mul_right _ (by omega)))
        | (apply lt_of_le_of_lt ?_ (by assumption); exact Nat.le_of_dvd (by omega) (by assumption))
        | (apply lt_of_le_of_lt ?_ (by assumption); exact Nat.le_of_dvd (by assumption) (by assumption))
        | (apply lt_of_le_of_lt ?_ (by assumption); exact Nat.mul_le_mul_left _ (by omega))
        | (apply lt_of_le_of_lt ?_ (by assumption); exact Nat.mul_le_mul_left _ (by assumption))
        | (apply lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)); intro heq; rw [heq] at *; contradiction)
        | (apply Nat.pos_of_ne_zero; intro hm; simp only [hm, Nat.zero_div] at *; omega)
        | (exact Nat.pos_of_ne_zero (by intro hm; simp only [hm, Nat.zero_div] at *; omega))
        | (by_contra h; push_neg at h; nlinarith)
        | nlinarith
        | (simp_all)
  have h_8 : (s ≤ b2) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | exact hy_11
        | assumption
        | (omega)
        | omega
        | (exact Nat.le_of_dvd (by omega) (by assumption))
        | (exact Nat.le_of_dvd (by assumption) (by assumption))
        | (exact Nat.gcd_le_left _ (by omega))
        | (exact Nat.gcd_le_right _ (by omega))
        | (exact Nat.gcd_pos_of_pos_left _ (by omega))
        | (exact Nat.gcd_pos_of_pos_right _ (by omega))
        | (exact Nat.pos_of_dvd_of_pos (by assumption) (by omega))
        | (exact Nat.pos_of_dvd_of_pos (by assumption) (by assumption))
        | (exact Nat.Prime.two_le (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.le_of_dvd (by omega) (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.le_of_dvd (by assumption) (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.mul_le_mul_right _ (by omega))
        | (apply le_trans ?_ (by assumption); exact Nat.mul_le_mul_right _ (by assumption))
        | (exact le_trans (Nat.mul_le_mul_left _ (by omega)) (le_of_eq (Nat.mul_div_cancel' (by assumption))))
        | (exact le_trans (Nat.mul_le_mul_left _ (by assumption)) (by assumption))
        | (exact Nat.mul_le_mul (by assumption) (by assumption))
        | (rw [pow_two]; exact Nat.mul_le_mul (by assumption) (by assumption))
        | (exact le_trans (by assumption) (by assumption))
        | (exact le_of_lt (by assumption))
        | (exact Nat.le_of_eq (by assumption))
        | (positivity; done)
        | nlinarith
        | (simp_all)
  have h_9 : (b2 < b3) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | (simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hy_5)
        | (simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using (lt_of_lt_of_le hy_5 hy_6))
        | exact (lt_of_lt_of_le hy_5 hy_6)
        | assumption
        | (exact lt_of_le_of_ne (by omega) (by omega))
        | (omega)
        | omega
        | (exact lt_of_le_of_lt (by assumption) (by assumption))
        | (exact lt_of_lt_of_le (by assumption) (by assumption))
        | (exact lt_of_lt_of_le (by assumption) (Nat.mul_le_mul_right _ (by assumption)))
        | (exact lt_of_lt_of_le (by assumption) (Nat.mul_le_mul_right _ (by omega)))
        | (apply lt_of_le_of_lt ?_ (by assumption); exact Nat.le_of_dvd (by omega) (by assumption))
        | (apply lt_of_le_of_lt ?_ (by assumption); exact Nat.le_of_dvd (by assumption) (by assumption))
        | (apply lt_of_le_of_lt ?_ (by assumption); exact Nat.mul_le_mul_left _ (by omega))
        | (apply lt_of_le_of_lt ?_ (by assumption); exact Nat.mul_le_mul_left _ (by assumption))
        | (apply lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)); intro heq; rw [heq] at *; contradiction)
        | (apply Nat.pos_of_ne_zero; intro hm; simp only [hm, Nat.zero_div] at *; omega)
        | (exact Nat.pos_of_ne_zero (by intro hm; simp only [hm, Nat.zero_div] at *; omega))
        | (by_contra h; push_neg at h; nlinarith)
        | nlinarith
        | (simp_all)
  have h_10 : (m ≤ n) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | (obtain ⟨_t, _ht⟩ := hy_1; omega)
        | exact hy_3
        | assumption
        | (omega)
        | omega
        | (exact Nat.le_of_dvd (by omega) (by assumption))
        | (exact Nat.le_of_dvd (by assumption) (by assumption))
        | (exact Nat.gcd_le_left _ (by omega))
        | (exact Nat.gcd_le_right _ (by omega))
        | (exact Nat.gcd_pos_of_pos_left _ (by omega))
        | (exact Nat.gcd_pos_of_pos_right _ (by omega))
        | (exact Nat.pos_of_dvd_of_pos (by assumption) (by omega))
        | (exact Nat.pos_of_dvd_of_pos (by assumption) (by assumption))
        | (exact Nat.Prime.two_le (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.le_of_dvd (by omega) (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.le_of_dvd (by assumption) (by assumption))
        | (apply le_trans ?_ (by assumption); exact Nat.mul_le_mul_right _ (by omega))
        | (apply le_trans ?_ (by assumption); exact Nat.mul_le_mul_right _ (by assumption))
        | (exact le_trans (Nat.mul_le_mul_left _ (by omega)) (le_of_eq (Nat.mul_div_cancel' (by assumption))))
        | (exact le_trans (Nat.mul_le_mul_left _ (by assumption)) (by assumption))
        | (exact Nat.mul_le_mul (by assumption) (by assumption))
        | (rw [pow_two]; exact Nat.mul_le_mul (by assumption) (by assumption))
        | (exact le_trans (by assumption) (by assumption))
        | (exact le_of_lt (by assumption))
        | (exact Nat.le_of_eq (by assumption))
        | (positivity; done)
        | nlinarith
        | (simp_all)
  have h_11 : (Nat.Coprime t s) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | assumption
        | (exact (Nat.coprime_primes (by assumption) (by assumption)).mpr (by omega))
        | (exact (Nat.coprime_primes (by assumption) (by assumption)).mpr (by assumption))
        | (apply Nat.coprime_iff_gcd_eq_one.mpr; assumption)
        | (rw [Nat.coprime_iff_gcd_eq_one]; omega)
        | (rw [Nat.coprime_iff_gcd_eq_one]; assumption)
        | (exact Nat.coprime_div_gcd_div_gcd (by positivity))
        | (exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega)))
        | (exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (by omega)))
        | (exact Nat.coprime_div_gcd_div_gcd (by omega))
        | (simp_all)
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11⟩

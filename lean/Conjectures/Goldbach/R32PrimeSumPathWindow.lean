import Mathlib

theorem Conjectures.Goldbach.R32PrimeSumPathWindow :
(∀ n u v w : ℕ,
  10 ≤ n → 1 ≤ u → u ≤ n → 1 ≤ v → v ≤ n → 1 ≤ w → w ≤ n → u ≠ v →
  Nat.Prime (u + w) → Nat.Prime (w + v) →
  2 ≤ u + w ∧ 2 ≤ w + v ∧ u + v ≤ 2 * n ∧ u + w ≤ 2 * n ∧ w + v ≤ 2 * n ∧ 1 ≤ w ∧ w ≤ n ∧ u ≠ v) := by
  intro n u v w hy_1 hy_2 hy_3 hy_4 hy_5 hy_6 hy_7 hy_8 hy_9 hy_10
  have h_1 : (2 ≤ u + w) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | (have := Nat.Prime.two_le hy_9; omega)
        | (have _ho : Odd u + w := Nat.Prime.odd_of_ne_two hy_9 (by omega); obtain ⟨_t, _ht⟩ := _ho; have := Nat.Prime.two_le hy_9; omega)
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
  have h_2 : (2 ≤ w + v) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | (have := Nat.Prime.two_le hy_10; omega)
        | (have _ho : Odd w + v := Nat.Prime.odd_of_ne_two hy_10 (by omega); obtain ⟨_t, _ht⟩ := _ho; have := Nat.Prime.two_le hy_10; omega)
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
  have h_3 : (u + v ≤ 2 * n) := by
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
  have h_4 : (u + w ≤ 2 * n) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | (have := Nat.Prime.two_le hy_9; omega)
        | (have _ho : Odd u + w := Nat.Prime.odd_of_ne_two hy_9 (by omega); obtain ⟨_t, _ht⟩ := _ho; have := Nat.Prime.two_le hy_9; omega)
        | assumption
        | (have _h0 : u + w % 2 = 1 := (Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hy_9 (by omega))); omega)
        | (have _h0 : u + w % 3 ≠ 0 := (by intro hz; have hd : (3:ℕ) ∣ u + w := Nat.dvd_of_mod_eq_zero hz; have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hy_9).mp hd; omega); omega)
        | (have _h0 : u + w % 5 ≠ 0 := (by intro hz; have hd : (5:ℕ) ∣ u + w := Nat.dvd_of_mod_eq_zero hz; have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num) hy_9).mp hd; omega); omega)
        | (have _h0 : u + w % 7 ≠ 0 := (by intro hz; have hd : (7:ℕ) ∣ u + w := Nat.dvd_of_mod_eq_zero hz; have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num) hy_9).mp hd; omega); omega)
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
  have h_5 : (w + v ≤ 2 * n) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | (have := Nat.Prime.two_le hy_10; omega)
        | (have _ho : Odd w + v := Nat.Prime.odd_of_ne_two hy_10 (by omega); obtain ⟨_t, _ht⟩ := _ho; have := Nat.Prime.two_le hy_10; omega)
        | assumption
        | (have _h0 : w + v % 2 = 1 := (Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hy_10 (by omega))); omega)
        | (have _h0 : w + v % 3 ≠ 0 := (by intro hz; have hd : (3:ℕ) ∣ w + v := Nat.dvd_of_mod_eq_zero hz; have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hy_10).mp hd; omega); omega)
        | (have _h0 : w + v % 5 ≠ 0 := (by intro hz; have hd : (5:ℕ) ∣ w + v := Nat.dvd_of_mod_eq_zero hz; have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num) hy_10).mp hd; omega); omega)
        | (have _h0 : w + v % 7 ≠ 0 := (by intro hz; have hd : (7:ℕ) ∣ w + v := Nat.dvd_of_mod_eq_zero hz; have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num) hy_10).mp hd; omega); omega)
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
  have h_6 : (1 ≤ w) := by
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
  have h_7 : (w ≤ n) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | exact hy_7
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
  have h_8 : (u ≠ v) := by
    intros
    repeat' apply And.intro
    all_goals
      first
        | assumption
        | (intro _hz; omega)
        | (aesop; done)
        | omega
        | rfl
        | (positivity; done)
        | (by_contra h; push_neg at h; nlinarith)
        | (simp_all)
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8⟩

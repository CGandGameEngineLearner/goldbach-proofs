import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.RoughLagrangeDerivativeValuationAndHensel : (by
  classical
  exact
    (∀ (p k n b : ℕ) (F : Polynomial ℤ) (x : Fin k → ℤ),
      Nat.Prime p → 2 ≤ k → 1 ≤ n → (k - 1) * (b - 1) < n →
      F.natDegree ≤ k - 1 →
      (∀ r s : Fin k, r ≠ s → ¬ ((p : ℤ) ^ b ∣ (x r - x s))) →
      (∀ r : Fin k, (p : ℤ) ^ n ∣ F.eval (x r)) →
      ∀ d : ℕ, (p : ℤ) ∣ F.coeff d) ∧
    (∀ p k j : ℕ, 2 ≤ p → 2 ≤ k → 2 ≤ j →
      let n : ℕ := j / 2
      let b : ℕ := (n + k - 2) / (k - 1)
      (k - 1) * (b - 1) < n ∧ b ≤ j - n ∧
      2 * ((k - 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(b : ℤ)) ≤
        2 * ((k - 1 : ℕ) : ℝ) * (p : ℝ) ^ (-((j : ℝ) / (3 * ((k - 1 : ℕ) : ℝ))))) ∧
    (∀ (F : Polynomial ℤ) (p s : ℕ) (x y : ℤ),
      2 ≤ p → (p : ℤ) ^ s ∣ (Polynomial.derivative F).eval x →
      (p : ℤ) ^ (s + 1) ∣ (y - x) →
      (p : ℤ) ^ (2 * s + 1) ∣ (F.eval y - F.eval x)) ∧
    (∀ (p s : ℕ) (r l x y : ℤ),
      Nat.Prime p → ¬ ((p : ℤ) ∣ (r + l * x)) →
      (p : ℤ) ^ (s + 1) ∣ (y - x) → ¬ ((p : ℤ) ∣ (r + l * y)))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p k n b F x hp hk _ hn hdeg hsep hval
    have hpr := Nat.prime_iff_prime_int.mp hp
    have strip (t m : ℕ) (a z : ℤ) (ha : ¬ (p : ℤ) ^ (t + 1) ∣ a)
        (hm : (p : ℤ) ^ m ∣ a * z) : (p : ℤ) ^ (m - t) ∣ z := by
      induction t generalizing m a with
      | zero =>
        rw [Nat.sub_zero]
        rw [zero_add, pow_one] at ha
        exact hpr.pow_dvd_of_dvd_mul_left m ha hm
      | succ t ih =>
        by_cases hd : (p : ℤ) ∣ a
        · obtain ⟨a, rfl⟩ := hd
          cases m with
          | zero => simp
          | succ m =>
            rw [pow_succ', mul_assoc, mul_dvd_mul_iff_left hpr.ne_zero] at hm
            rw [pow_succ' _ (t + 1), mul_dvd_mul_iff_left hpr.ne_zero] at ha
            rw [show m + 1 - (t + 1) = m - t by omega]
            exact ih m a ha hm
        · exact (pow_dvd_pow _ (Nat.sub_le _ _)).trans (hpr.pow_dvd_of_dvd_mul_left m hd hm)
    have inductStep (d : ℕ) : ∀ (m : ℕ) (P : Polynomial ℤ) (y : Fin (d+1) → ℤ),
        d * (b - 1) < m → P.natDegree ≤ d →
        (∀ r s, r ≠ s → ¬ (p : ℤ) ^ b ∣ (y r - y s)) →
        (∀ r, (p : ℤ) ^ m ∣ P.eval (y r)) → Polynomial.C (p : ℤ) ∣ P := by
      induction d with
      | zero =>
        intro m P y hm hd _ hv
        have hz := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
        have h0 := hv 0
        rw [hz, Polynomial.eval_C] at h0
        rw [hz]
        exact Polynomial.C.map_dvd ((dvd_pow_self _ (by omega : m ≠ 0)).trans h0)
      | succ d ih =>
        intro m P y hm hd hsep' hv
        let Q := P.divByMonic (Polynomial.X - Polynomial.C (y 0))
        have eqP : Polynomial.C (P.eval (y 0)) + (Polynomial.X - Polynomial.C (y 0)) * Q = P := by
          have h := Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C (y 0))
          rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
          exact h
        have hQ : Q.natDegree ≤ d := by
          unfold Q
          rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C _), Polynomial.natDegree_X_sub_C]
          omega
        have hvalQ (r : Fin (d+1)) : (p : ℤ) ^ (m - (b - 1)) ∣ Q.eval (y r.succ) := by
          apply strip
            (a := y r.succ - y 0)
          · intro hh
            apply hsep' _ _ r.succ_ne_zero
            exact (pow_dvd_pow _ (show b ≤ b - 1 + 1 by omega)).trans hh
          · have he := congrArg (fun R : Polynomial ℤ => R.eval (y r.succ)) eqP
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_sub, Polynomial.eval_X] at he
            have he' : (y r.succ - y 0) * Q.eval (y r.succ) = P.eval (y r.succ) - P.eval (y 0) := by
              linarith
            rw [he']
            exact dvd_sub (hv _) (hv _)
        rw [Nat.succ_mul] at hm
        have hQdvd := ih (m - (b-1)) Q (fun r => y r.succ) (by omega) hQ
          (fun r s h => hsep' _ _ (fun he => h (Fin.succ_injective _ he))) hvalQ
        exact eqP ▸ dvd_add (Polynomial.C.map_dvd
          ((dvd_pow_self (p : ℤ) (by omega : m ≠ 0)).trans (hv 0))) (dvd_mul_of_dvd_right hQdvd _)
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mp
    cases k with
    | zero => omega
    | succ d => exact inductStep d n F x hn hdeg hsep hval
  · intro p k j hp hk hj n b
    let d := k - 1
    have hd : 0 < d := by unfold d; omega
    have hn : 1 ≤ n := by unfold n; omega
    have hb : b = (n + d - 1) / d := by unfold b d; congr 1; omega
    have hlo : n ≤ b * d := by
      rw [hb]
      have := Nat.lt_div_mul_add (a := n + d - 1) hd
      omega
    have hhi : b * d ≤ n + d - 1 := by rw [hb]; exact Nat.div_mul_le_self _ _
    have hb1 : 1 ≤ b := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hn hlo)
    have hbound : d * (b - 1) < n := by rw [Nat.mul_sub, mul_one, Nat.mul_comm d b]; omega
    have hbn : b ≤ n := by
      by_contra! h
      have h' := Nat.mul_le_mul_left d (show n ≤ b - 1 by omega)
      have h'' : 1 * n ≤ d * n := Nat.mul_le_mul_right n hd
      omega
    refine ⟨hbound, by unfold n at *; omega, ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ p by omega))
    apply neg_le_neg
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 3 * (d : ℝ))).mpr
    have hj' : j ≤ 3 * n := by unfold n; omega
    have hh : j ≤ b * (3 * d) := by nlinarith
    exact_mod_cast hh
  · intro F p s x y _ hd hy
    obtain ⟨c, hc⟩ := F.exists_mul_sq_add_linear_part_eq_eval_add x (y - x)
    rw [show x + (y - x) = y by ring] at hc
    rw [← hc, add_sub_cancel_right]
    apply dvd_add
    · apply dvd_mul_of_dvd_right
      have h := pow_dvd_pow_of_dvd hy 2
      rw [← pow_mul] at h
      exact (pow_dvd_pow _ (by omega)).trans h
    · rw [show 2 * s + 1 = s + (s + 1) by omega, pow_add]
      exact mul_dvd_mul hd hy
  · intro p s r l x y _ hx hy h
    have hd : (p : ℤ) ∣ (y - x) := (dvd_pow_self _ (Nat.succ_ne_zero s)).trans hy
    apply hx
    rw [show r + l * x = r + l * y - l * (y - x) by ring]
    exact dvd_sub h (dvd_mul_of_dvd_right hd _)

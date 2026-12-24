import Mathlib

private theorem quotient_product_bound {s : ℕ} (l : List ℕ)
    (h : ∀ q ∈ l, s ≤ q) : s ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h q (by simp)) (ih fun r hr => h r (by simp [hr]))

theorem Conjectures.Goldbach.RoughQuotientSupport : (∀ {N s p b : ℕ}, s.Prime → N < s^6 → s^5 ≤ N → 0 < p → p < N → 3*p < 2*N → 1 < N-p → (N-p).minFac = s → N-p = s*b → ArithmeticFunction.moebius (N-p) ≠ 0 → 1 < b ∧ b < s^5 ∧ (1 ≤ ArithmeticFunction.cardFactors b ∧ ArithmeticFunction.cardFactors b ≤ 4) ∧ (∀ q, q.Prime → q ∣ b → (1/5 : ℝ) < Real.log (q : ℝ) / Real.log (b : ℝ))) := by
  intro N s p b hs hN hlow hp hpn hfrac _ hmin hprod _
  have hs2 := hs.two_le
  have hs3 : s^3 ≤ N := (Nat.pow_le_pow_right hs.pos (by decide : 3 ≤ 5)).trans hlow
  have hlarge : 4*s ≤ N := by
    rw [pow_succ] at hs3
    exact (Nat.mul_le_mul_right s (show 4 ≤ s^2 by nlinarith)).trans hs3
  have hb : 1 < b := by
    by_contra! h
    have := Nat.mul_le_mul_left s h
    omega
  have hu : b < s^5 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le s)
    rw [← hprod, ← pow_succ']
    exact (Nat.sub_le N p).trans_lt hN
  have rough (q : ℕ) (hq : q.Prime) (hd : q ∣ b) : s ≤ q := by
    rw [← hmin]
    apply Nat.minFac_le_of_dvd hq.two_le
    rw [hprod]
    exact dvd_mul_of_dvd_right hd s
  refine ⟨hb,hu,⟨ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hb,?_⟩,?_⟩
  · rw [ArithmeticFunction.cardFactors_apply]
    have he := quotient_product_bound (s := s) b.primeFactorsList (fun q h =>
      rough q (Nat.prime_of_mem_primeFactorsList h) (Nat.dvd_of_mem_primeFactorsList h))
    rw [Nat.prod_primeFactorsList (by omega : b ≠ 0)] at he
    by_contra! h
    exact hu.not_ge ((Nat.pow_le_pow_right hs.pos h).trans he)
  · intro q hq hd
    have he : b < q^5 := hu.trans_le (Nat.pow_le_pow_left (rough q hq hd) 5)
    have hb' : (1:ℝ) < b := by exact_mod_cast hb
    have hlog := Real.log_lt_log (by linarith : (0:ℝ) < b)
      (show (b:ℝ) < (q:ℝ)^5 by exact_mod_cast he)
    rw [Real.log_pow] at hlog
    rw [lt_div_iff₀ (Real.log_pos hb')]
    norm_num at hlog
    linarith

import Mathlib

theorem Conjectures.CenterManuscripts.HqqSquareNecessary : (by
  classical
  exact let test := fun c : ℚ => ∃ s t z : ℚ, (1-c)*(s^4-c^2)*(t^4-c^2)=z^2; ∀ c : ℚ, c ≠ 0 → test c → IsSquare c.den) := by
  intro test c hc ⟨s, t, z, hz⟩
  have hfac : ∀ p : ℕ, p.Prime → Even (c.den.factorization p) := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    by_contra hnot_even
    have hodd_nat : Odd (c.den.factorization p) := Nat.not_even_iff_odd.mp hnot_even
    have hfac_pos : 0 < c.den.factorization p := by
      rcases hodd_nat with ⟨m, hm⟩; omega
    have hp_dvd_den : p ∣ c.den := by
      by_contra hndvd
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd] at hfac_pos
      omega
    have hp_ndvd_num : ¬ (p : ℤ) ∣ c.num := by
      intro hdiv
      have hnat : p ∣ c.num.natAbs := Int.natCast_dvd.mp hdiv
      have : p ∣ Nat.gcd c.num.natAbs c.den := Nat.dvd_gcd hnat hp_dvd_den
      rw [c.reduced] at this
      exact hp.not_dvd_one this
    have hval_c : padicValRat p c = -(c.den.factorization p : ℤ) := by
      conv_lhs => rw [← Rat.num_div_den c]
      rw [padicValRat.div (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hc))
            (Nat.cast_ne_zero.mpr c.pos.ne'),
          padicValRat.of_int, padicValRat.of_nat,
          padicValInt.eq_zero_of_not_dvd hp_ndvd_num,
          Nat.factorization_def c.den hp]
      simp
    set k : ℤ := padicValRat p c
    have hk_neg : k < 0 := by rw [hval_c]; omega
    have hk_odd : Odd k := by
      rw [hval_c]
      rcases hodd_nat with ⟨m, hm⟩
      exact ⟨-(m : ℤ) - 1, by omega⟩
    have not_pow4 : ∀ u : ℚ, u ^ 4 ≠ c ^ 2 := by
      intro u hu
      have hcs : c = u ^ 2 ∨ c = -(u ^ 2) := by
        have : c ^ 2 = (u ^ 2) ^ 2 := by rw [← hu]; ring
        exact sq_eq_sq_iff_eq_or_eq_neg.mp this
      have hk_even : Even k := by
        rcases hcs with h | h
        · change Even (padicValRat p c)
          rw [h, padicValRat.pow u]
          exact ⟨padicValRat p u, by push_cast; ring⟩
        · change Even (padicValRat p c)
          rw [h, padicValRat.neg, padicValRat.pow u]
          exact ⟨padicValRat p u, by push_cast; ring⟩
      rcases hk_odd with ⟨m, hm⟩
      rcases hk_even with ⟨a, ha⟩
      omega
    by_cases hzc : z = 0
    · subst hzc
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_eq_zero,
        sub_eq_zero] at hz
      rcases hz with (h | h) | h
      · change padicValRat p c < 0 at hk_neg
        rw [← h, padicValRat.one] at hk_neg
        omega
      · exact not_pow4 s h
      · exact not_pow4 t h
    · have hmul_ne : (1 - c) * (s ^ 4 - c ^ 2) * (t ^ 4 - c ^ 2) ≠ 0 := by
        rw [hz]; exact pow_ne_zero 2 hzc
      have h1c_ne : 1 - c ≠ 0 := fun h => hmul_ne (by simp [h])
      have hs_ne : s ^ 4 - c ^ 2 ≠ 0 := fun h => hmul_ne (by simp [h])
      have ht_ne : t ^ 4 - c ^ 2 ≠ 0 := fun h => hmul_ne (by simp [h])
      have hval_1c : padicValRat p (1 - c) = k := by
        have hadd : (1 : ℚ) - c = 1 + (-c) := by ring
        have hne : padicValRat p (1 : ℚ) ≠ padicValRat p (-c) := by
          rw [padicValRat.one, padicValRat.neg]; omega
        rw [hadd, padicValRat.add_eq_min (by rw [← hadd]; exact h1c_ne) one_ne_zero
              (neg_ne_zero.mpr hc) hne, padicValRat.one, padicValRat.neg]
        omega
      have hval_even : ∀ u : ℚ, u ^ 4 - c ^ 2 ≠ 0 → Even (padicValRat p (u ^ 4 - c ^ 2)) := by
        intro u hu
        by_cases hu0 : u = 0
        · subst hu0
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
          rw [padicValRat.neg, padicValRat.pow c]
          exact ⟨k, by push_cast; ring⟩
        · have hadd : u ^ 4 - c ^ 2 = u ^ 4 + -(c ^ 2) := by ring
          have hu4_val : padicValRat p (u ^ 4) = 4 * padicValRat p u := by
            rw [padicValRat.pow u]; push_cast; ring
          have hc2_val : padicValRat p (-(c ^ 2)) = 2 * k := by
            rw [padicValRat.neg, padicValRat.pow c]; push_cast; ring
          have hne : padicValRat p (u ^ 4) ≠ padicValRat p (-(c ^ 2)) := by
            rw [hu4_val, hc2_val]
            rcases hk_odd with ⟨m, hm⟩
            omega
          rw [hadd, padicValRat.add_eq_min (by rw [← hadd]; exact hu) (pow_ne_zero 4 hu0)
                (neg_ne_zero.mpr (pow_ne_zero 2 hc)) hne, hu4_val, hc2_val]
          rcases min_cases (4 * padicValRat p u) (2 * k) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin]; exact ⟨2 * padicValRat p u, by ring⟩
          · rw [hmin]; exact ⟨k, by ring⟩
      have hval_eq := congr_arg (padicValRat p) hz
      rw [padicValRat.mul (mul_ne_zero h1c_ne hs_ne) ht_ne,
          padicValRat.mul h1c_ne hs_ne,
          hval_1c,
          padicValRat.pow z] at hval_eq
      rcases hk_odd with ⟨m, hm⟩
      rcases hval_even s hs_ne with ⟨a, ha⟩
      rcases hval_even t ht_ne with ⟨b, hb⟩
      push_cast at hval_eq
      omega
  have hprod : (∏ p ∈ c.den.primeFactors, p ^ (c.den.factorization p / 2)) ^ 2 = c.den := by
    rw [← Finset.prod_pow]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self c.pos.ne']
    rw [Finsupp.prod_of_support_subset _ (subset_refl _) _ (fun _ _ => by simp)]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_mul]
    congr 1
    rcases hfac p (Nat.prime_of_mem_primeFactors hp) with ⟨m, hm⟩
    omega
  exact ⟨∏ p ∈ c.den.primeFactors, p ^ (c.den.factorization p / 2), by rw [← sq]; exact hprod.symm⟩

import Mathlib

theorem Conjectures.MolsTen.HarmonicNumberNoninteger : ∀ n : ℕ, 2 ≤ n → ∀ m : ℤ, ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ≠ (m : ℚ) := by
  intro n hn m hEq
  classical
  set t := Nat.log 2 n with ht
  have ht1 : 1 ≤ t := by
    rw [ht]
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by simpa using hn)
  have h2t_le : 2 ^ t ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  set D : ℕ := ∏ k ∈ (Finset.Icc 1 n).filter Odd, k with hD
  have hDodd : Odd D := by
    have hgen : ∀ s : Finset ℕ, (∀ k ∈ s, Odd k) → Odd (∏ k ∈ s, k) := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert a s has ih =>
        intro hodd
        rw [Finset.prod_insert has]
        exact Odd.mul (hodd a (Finset.mem_insert_self a s))
          (ih (fun k hk => hodd k (Finset.mem_insert_of_mem hk)))
    apply hgen
    intro k hk
    exact (Finset.mem_filter.mp hk).2
  have hterm_int : ∀ k ∈ (Finset.Icc 1 n).erase (2 ^ t),
      ∃ z : ℤ, ((2 ^ (t - 1) * D : ℕ) : ℚ) / (k : ℚ) = (z : ℚ) := by
    intro k hk
    have hkIcc : k ∈ Finset.Icc 1 n := Finset.mem_of_mem_erase hk
    have hk_ne : k ≠ 2 ^ t := (Finset.mem_erase.mp hk).1
    simp only [Finset.mem_Icc] at hkIcc
    obtain ⟨s, u, hu_odd, hk_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
    -- hk_eq : k = 2 ^ s * u
    have hu_pos : 0 < u := by
      rcases hu_odd with ⟨r, hr⟩
      omega
    have hs_lt : s < t := by
      by_contra hnot
      push_neg at hnot
      have h2s : 2 ^ t ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hnot
      have hk_ge : 2 ^ t ≤ k := by
        rw [hk_eq]
        calc 2 ^ t ≤ 2 ^ s := h2s
          _ = 2 ^ s * 1 := (mul_one _).symm
          _ ≤ 2 ^ s * u := Nat.mul_le_mul_left _ hu_pos
      by_cases hs_eq : s = t
      · subst hs_eq
        have hu_lt : u < 2 := by
          by_contra hnot2
          push_neg at hnot2
          have hu_ge : 3 ≤ u := by
            rcases hu_odd with ⟨r, hr⟩
            omega
          have : 3 * 2 ^ t ≤ k := by
            rw [hk_eq]
            have h := Nat.mul_le_mul_left (2 ^ t) hu_ge
            calc 3 * 2 ^ t = 2 ^ t * 3 := by ring
              _ ≤ 2 ^ t * u := h
          have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
          omega
        have hu_eq : u = 1 := by
          rcases hu_odd with ⟨r, hr⟩
          omega
        apply hk_ne
        rw [hk_eq, hu_eq]
        simp
      · have hs_gt : t < s := lt_of_le_of_ne hnot (Ne.symm hs_eq)
        have h2s2 : 2 ^ (t + 1) ≤ 2 ^ s :=
          Nat.pow_le_pow_right (by norm_num) hs_gt
        have : 2 ^ (t + 1) ≤ k := by
          calc 2 ^ (t + 1) ≤ 2 ^ s := h2s2
            _ ≤ 2 ^ s * u := by
                calc 2 ^ s = 2 ^ s * 1 := (mul_one _).symm
                  _ ≤ 2 ^ s * u := Nat.mul_le_mul_left _ hu_pos
            _ = k := hk_eq.symm
        omega
    have hu_le : u ≤ n := by
      calc u = 1 * u := (one_mul _).symm
        _ ≤ 2 ^ s * u := Nat.mul_le_mul_right _ (Nat.one_le_two_pow)
        _ = k := hk_eq.symm
        _ ≤ n := hkIcc.2
    have hu_mem : u ∈ (Finset.Icc 1 n).filter Odd := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hu_pos, hu_le⟩, hu_odd⟩
    have hu_dvd : u ∣ D := Finset.dvd_prod_of_mem (fun k => k) hu_mem
    obtain ⟨D', hD'⟩ := hu_dvd
    refine ⟨(2 ^ (t - 1 - s) * D' : ℕ), ?_⟩
    have hpow : 2 ^ (t - 1) = 2 ^ s * 2 ^ (t - 1 - s) := by
      rw [← pow_add]
      congr 1
      omega
    have hk_pos_q : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hu_pos_q : (u : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hu_pos)
    have h2s_pos_q : ((2 : ℚ) ^ s) ≠ 0 := by positivity
    field_simp
    rw [hk_eq, hD', hpow]
    push_cast
    ring
  have hterm_int' : ∀ k, ∃ z : ℤ,
      k ∈ (Finset.Icc 1 n).erase (2 ^ t) →
        ((2 ^ (t - 1) * D : ℕ) : ℚ) / (k : ℚ) = (z : ℚ) := by
    intro k
    by_cases hk : k ∈ (Finset.Icc 1 n).erase (2 ^ t)
    · obtain ⟨z, hz⟩ := hterm_int k hk
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose f hf using hterm_int'
  have hsplit : ((2 ^ (t - 1) * D : ℕ) : ℚ) * (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ))
      = ((∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k : ℤ) : ℚ) + (D : ℚ) / 2 := by
    have hmem : 2 ^ t ∈ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      constructor
      · exact Nat.one_le_two_pow
      · exact h2t_le
    rw [Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ hmem]
    have hmain : ((2 ^ (t - 1) * D : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ t : ℕ) : ℚ))
        = (D : ℚ) / 2 := by
      have hpow : (2 : ℚ) ^ t = 2 * (2 : ℚ) ^ (t - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel ht1]
        rw [pow_succ]
        ring
      field_simp
      push_cast
      rw [hpow]
      ring
    rw [hmain]
    have herase : ∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t),
        ((2 ^ (t - 1) * D : ℕ) : ℚ) * ((1 : ℚ) / (k : ℚ))
        = ((∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k : ℤ) : ℚ) := by
      rw [Int.cast_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have h := hf k hk
      rw [mul_one_div] at *
      exact h
    rw [herase]
    ring
  rw [hEq] at hsplit
  have hleft_int : ∃ z : ℤ, ((2 ^ (t - 1) * D : ℕ) : ℚ) * (m : ℚ) = (z : ℚ) :=
    ⟨((2 ^ (t - 1) * D : ℕ) : ℤ) * m, by push_cast; ring⟩
  obtain ⟨z, hz⟩ := hleft_int
  rw [hz] at hsplit
  have hDhalf : (D : ℚ) / 2
      = ((z - ∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k : ℤ) : ℚ) := by
    have h := hsplit
    rw [Int.cast_sub] at *
    linarith [h]
  have hDeven : Even D := by
    have h2 : (D : ℚ) = 2 * ((z - ∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k : ℤ) : ℚ) := by
      linarith [hDhalf]
    have hcast : ((D : ℤ) : ℚ)
        = ((2 * (z - ∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k) : ℤ) : ℚ) := by
      push_cast
      convert h2 using 1 <;> push_cast <;> ring
    have hInt : (D : ℤ)
        = 2 * (z - ∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k) := by
      exact_mod_cast hcast
    have hNat : D = 2 * (z - ∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k).toNat := by
      have hnonneg : 0 ≤ z - ∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k := by
        by_contra hneg
        push_neg at hneg
        have : (D : ℤ) < 0 := by rw [hInt]; omega
        omega
      omega
    exact ⟨(z - ∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k).toNat, by omega⟩
  exact Nat.not_even_iff_odd.mpr hDodd hDeven

import Mathlib



theorem Conjectures.ArxivProblems.EvenBandSharpValuation : (∀ r : ℕ, 3 ≤ r → 2 < 2 ^ (r - 2) + 1 ∧ 2 ^ (r - 2) + 1 < 2 ^ r ∧ Nat.Coprime (2 ^ (r - 2) + 1) (2 ^ r + 2) ∧ 8 ∣ Nat.choose (2 ^ r + 2) (2 ^ (r - 2) + 1) ∧ ¬ 16 ∣ Nat.choose (2 ^ r + 2) (2 ^ (r - 2) + 1)) := by
  intro r hr
  let t := r-2
  have ht : 1 ≤ t := by omega
  have er : r = t+2 := by omega
  let m := 2^t
  have hm : 2 ≤ m := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have em : 2 ∣ m := Nat.pow_dvd_pow 2 ht
  have ee : 2^r = 4*m := by rw [er,pow_add]; unfold m; ring
  change 2 < m+1 ∧ m+1 < 2^r ∧ _
  rw [ee]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · change Nat.Coprime (m+1) (4*m+2)
    apply Nat.coprime_of_dvd
    intro p hp ha hb
    have ep : p ∣ 2 := by
      have h := Nat.dvd_sub (dvd_mul_of_dvd_right ha 4) hb
      rwa [show 4 * (m+1) - (4*m+2) = 2 by omega] at h
    have h1 := Nat.dvd_sub ha (ep.trans em)
    rw [show m+1-m=1 by omega] at h1
    exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
  · have hk : m+1 ≤ 4*m+2 := by omega
    have hl : Nat.log 2 (4*m+2) < t+3 := by
      apply Nat.log_lt_of_lt_pow (by omega)
      rw [pow_add,show 2^t = m from rfl]
      omega
    have hv : ((4*m+2).choose (m+1)).factorization 2 = 3 := by
      rw [Nat.factorization_choose Nat.prime_two hk hl,
        show 4*m+2-(m+1) = 3*m+1 by omega]
      have low (i : ℕ) (hi : 1 ≤ i) (hit : i ≤ t) :
          (2^i ≤ (m+1) % 2^i + (3*m+1) % 2^i) ↔ i = 1 := by
        have h2 : 2 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
        have e := Nat.pow_dvd_pow 2 hit
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd e, zero_add, Nat.mod_mod,
          Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right e 3), zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < 2^i)]
        constructor
        · intro h
          by_contra hn
          have : 4 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ i by omega)
          omega
        · rintro rfl; decide
      have mid : 2^(t+1) ≤ (m+1) % 2^(t+1) + (3*m+1) % 2^(t+1) := by
        rw [pow_succ,show 2^t = m from rfl,Nat.mod_eq_of_lt (by omega : m+1 < m*2),
          Nat.mod_eq_sub_mod (by omega : 3*m+1 ≥ m*2), Nat.mod_eq_of_lt (by omega)]
        omega
      have top : 2^(t+2) ≤ (m+1) % 2^(t+2) + (3*m+1) % 2^(t+2) := by
        rw [pow_add,show 2^t = m from rfl,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
      have carry : {i ∈ Finset.Ico 1 (t+3) | 2^i ≤ (m+1) % 2^i + (3*m+1) % 2^i} =
          ({1,t+1,t+2} : Finset ℕ) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton]
        by_cases h : 1 ≤ i ∧ i ≤ t
        · rw [low i h.1 h.2]; omega
        by_cases e : i = t+1
        · subst i; exact ⟨fun _ => .inr (.inl rfl), fun _ => ⟨⟨by omega,by omega⟩,mid⟩⟩
        by_cases e : i = t+2
        · subst i; exact ⟨fun _ => .inr (.inr rfl), fun _ => ⟨⟨by omega, by omega⟩,top⟩⟩
        omega
      rw [carry, Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    have hn := (Nat.choose_pos hk).ne'
    change 2^3 ∣ (4*m+2).choose (m+1) ∧ ¬2^4 ∣ (4*m+2).choose (m+1)
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hn,
      Nat.prime_two.pow_dvd_iff_le_factorization hn,hv]
    decide

import Mathlib

theorem Conjectures.Goldbach.LinnikEscapeMissShiftComposite : (∀ N e p q : ℕ, Even N → 3 ≤ e → Nat.Prime p → Nat.Prime q →
  N = p + q + 2 ^ e →
  (∀ a b : ℕ, Nat.Prime a → Nat.Prime b → N ≠ a + b + 2) →
  (∀ a b : ℕ, Nat.Prime a → Nat.Prime b → N ≠ a + b + 4) →
  ((Odd p ∧ Odd q) ∨ (p = 2 ∧ q = 2)) ∧
  ¬ Nat.Prime (p + (2 ^ e - 2)) ∧ ¬ Nat.Prime (q + (2 ^ e - 2)) ∧
  ¬ Nat.Prime (p + (2 ^ e - 4)) ∧ ¬ Nat.Prime (q + (2 ^ e - 4)) ∧
  p < N ∧ q < N ∧ 2 ^ e < N ∧ (p = q ∨ Nat.Coprime p q) ∧
  (p = 2 ∨ Nat.Coprime p (2 ^ e)) ∧ (q = 2 ∨ Nat.Coprime q (2 ^ e)) ∧
  (p = 3 ∨ q = 3 ∨
    (Even e ∧ N % 3 = 0 ∧ p % 3 = 1 ∧ q % 3 = 1) ∨
    (Even e ∧ N % 3 = 1 ∧ p % 3 ≠ q % 3) ∨
    (Even e ∧ N % 3 = 2 ∧ p % 3 = 2 ∧ q % 3 = 2) ∨
    (Odd e ∧ N % 3 = 0 ∧ p % 3 = 2 ∧ q % 3 = 2) ∨
    (Odd e ∧ N % 3 = 1 ∧ p % 3 = 1 ∧ q % 3 = 1) ∨
    (Odd e ∧ N % 3 = 2 ∧ p % 3 ≠ q % 3)) ∧
  p + q + 2 ^ e = N ∧ Nat.dist p q < N) := by
  intro N e p q hN he hp hq hNeq hmiss2 hmiss4
  have h2e : 8 ≤ 2 ^ e := by
    calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hpow2 : 2 ^ e % 2 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
  have hN2 : N % 2 = 0 := Nat.even_iff.mp hN
  have hpar : (Odd p ∧ Odd q) ∨ (p = 2 ∧ q = 2) := by
    rcases hp.eq_two_or_odd with hp' | hp'
    · rcases hq.eq_two_or_odd with hq' | hq'
      · exact Or.inr ⟨hp', hq'⟩
      · omega
    · rcases hq.eq_two_or_odd with hq' | hq'
      · omega
      · exact Or.inl ⟨Nat.odd_iff.mpr hp', Nat.odd_iff.mpr hq'⟩
  have hs1 : ¬ Nat.Prime (p + (2 ^ e - 2)) := by
    intro hpr
    exact hmiss2 _ q hpr hq (by omega)
  have hs2 : ¬ Nat.Prime (q + (2 ^ e - 2)) := by
    intro hpr
    exact hmiss2 p _ hp hpr (by omega)
  have hs3 : ¬ Nat.Prime (p + (2 ^ e - 4)) := by
    intro hpr
    exact hmiss4 _ q hpr hq (by omega)
  have hs4 : ¬ Nat.Prime (q + (2 ^ e - 4)) := by
    intro hpr
    exact hmiss4 p _ hp hpr (by omega)
  have hcop : p = q ∨ Nat.Coprime p q := by
    by_cases h : p = q
    · exact Or.inl h
    · exact Or.inr ((Nat.coprime_primes hp hq).mpr h)
  have hcop2 : ∀ r : ℕ, Nat.Prime r → r = 2 ∨ Nat.Coprime r (2 ^ e) := by
    intro r hr
    by_cases h : r = 2
    · exact Or.inl h
    · right
      have hbase : Nat.Coprime r 2 := by
        rw [Nat.Prime.coprime_iff_not_dvd hr]
        intro hd
        have hle : r ≤ 2 := Nat.le_of_dvd (by norm_num) hd
        have := hr.two_le
        omega
      exact hbase.pow_right e
  have hmod3 : (Even e ∧ 2 ^ e % 3 = 1) ∨ (Odd e ∧ 2 ^ e % 3 = 2) := by
    rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      refine ⟨⟨k, hk⟩, ?_⟩
      have h4 : (4 : ℕ) ^ k % 3 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      have : 2 ^ e = 4 ^ k := by
        rw [hk, show k + k = 2 * k by ring, pow_mul]
        norm_num
      rw [this]
      exact h4
    · right
      refine ⟨⟨k, hk⟩, ?_⟩
      have h4 : (4 : ℕ) ^ k % 3 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      have hval : 2 ^ e = 2 * 4 ^ k := by
        rw [hk, pow_succ, pow_mul]
        norm_num
        ring
      rw [hval, Nat.mul_mod, h4]
  have hp3 : p = 3 ∨ p % 3 = 1 ∨ p % 3 = 2 := by
    by_cases h : p = 3
    · exact Or.inl h
    · right
      have hnd : ¬ 3 ∣ p := by
        intro hd
        have h' : 3 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd
        omega
      omega
  have hq3 : q = 3 ∨ q % 3 = 1 ∨ q % 3 = 2 := by
    by_cases h : q = 3
    · exact Or.inl h
    · right
      have hnd : ¬ 3 ∣ q := by
        intro hd
        have h' : 3 = q := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hd
        omega
      omega
  have hsum : N % 3 = (p % 3 + q % 3 + 2 ^ e % 3) % 3 := by
    rw [hNeq]
    omega
  have hbranch : p = 3 ∨ q = 3 ∨
      (Even e ∧ N % 3 = 0 ∧ p % 3 = 1 ∧ q % 3 = 1) ∨
      (Even e ∧ N % 3 = 1 ∧ p % 3 ≠ q % 3) ∨
      (Even e ∧ N % 3 = 2 ∧ p % 3 = 2 ∧ q % 3 = 2) ∨
      (Odd e ∧ N % 3 = 0 ∧ p % 3 = 2 ∧ q % 3 = 2) ∨
      (Odd e ∧ N % 3 = 1 ∧ p % 3 = 1 ∧ q % 3 = 1) ∨
      (Odd e ∧ N % 3 = 2 ∧ p % 3 ≠ q % 3) := by
    rcases hp3 with rfl | hp3 | hp3
    · exact Or.inl rfl
    · rcases hq3 with rfl | hq3 | hq3
      · exact Or.inr (Or.inl rfl)
      · rcases hmod3 with ⟨hePar, hm⟩ | ⟨hePar, hm⟩ <;>
          (have hN3 : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 := by omega
           rcases hN3 with h | h | h <;> first
             | (exfalso; omega)
             | exact Or.inr (Or.inr (Or.inl ⟨hePar, h, hp3, hq3⟩))
             | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hePar, h, by omega⟩)))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hePar, h, hp3, hq3⟩))))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hePar, h, hp3, hq3⟩)))))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hePar, h, hp3, hq3⟩))))))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hePar, h, by omega⟩)))))))
      · rcases hmod3 with ⟨hePar, hm⟩ | ⟨hePar, hm⟩ <;>
          (have hN3 : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 := by omega
           rcases hN3 with h | h | h <;> first
             | (exfalso; omega)
             | exact Or.inr (Or.inr (Or.inl ⟨hePar, h, hp3, hq3⟩))
             | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hePar, h, by omega⟩)))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hePar, h, hp3, hq3⟩))))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hePar, h, hp3, hq3⟩)))))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hePar, h, hp3, hq3⟩))))))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hePar, h, by omega⟩)))))))
    · rcases hq3 with rfl | hq3 | hq3
      · exact Or.inr (Or.inl rfl)
      · rcases hmod3 with ⟨hePar, hm⟩ | ⟨hePar, hm⟩ <;>
          (have hN3 : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 := by omega
           rcases hN3 with h | h | h <;> first
             | (exfalso; omega)
             | exact Or.inr (Or.inr (Or.inl ⟨hePar, h, hp3, hq3⟩))
             | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hePar, h, by omega⟩)))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hePar, h, hp3, hq3⟩))))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hePar, h, hp3, hq3⟩)))))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hePar, h, hp3, hq3⟩))))))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hePar, h, by omega⟩)))))))
      · rcases hmod3 with ⟨hePar, hm⟩ | ⟨hePar, hm⟩ <;>
          (have hN3 : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 := by omega
           rcases hN3 with h | h | h <;> first
             | (exfalso; omega)
             | exact Or.inr (Or.inr (Or.inl ⟨hePar, h, hp3, hq3⟩))
             | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hePar, h, by omega⟩)))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hePar, h, hp3, hq3⟩))))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hePar, h, hp3, hq3⟩)))))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hePar, h, hp3, hq3⟩))))))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hePar, h, by omega⟩)))))))
  refine ⟨hpar, hs1, hs2, hs3, hs4, by omega, by omega, by omega, hcop,
    hcop2 p hp, hcop2 q hq, hbranch, by omega, ?_⟩
  rcases le_total p q with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle]
    omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle]
    omega

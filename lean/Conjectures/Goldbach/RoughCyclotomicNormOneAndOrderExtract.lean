import Mathlib

theorem Conjectures.Goldbach.RoughCyclotomicNormOneAndOrderExtract : (by
  classical
  exact
    (∀ Q q : ℕ, 2 ≤ Q → 1 ≤ q →
      (Q - 1) * (∑ j ∈ Finset.range q, Q ^ j) = Q ^ q - 1 ∧
      (q ∣ (Q - 1) → q ∣ (∑ j ∈ Finset.range q, Q ^ j))) ∧
    (∀ (G : Type) [Group G] [Fintype G] (q s t Qq : ℕ) (u : G),
      Nat.Prime q → Nat.Coprime q t → 2 ≤ Qq → Qq ^ q - 1 = q ^ (s + 1) * t →
      q ^ s ∣ (Qq - 1) → u ^ (Qq ^ q - 1) = 1 → orderOf (u ^ (Qq - 1)) = q →
      orderOf (u ^ t) = q ^ (s + 1) ∧ orderOf ((u ^ t) ^ q) = q ^ s) ∧
    (∀ (F : Type) [Field F] (K : Subfield F) (m : ℕ),
      1 ≤ m → (∃ g : K, IsPrimitiveRoot g m) → ∀ x : F, x ^ m = 1 → x ∈ K) ∧
    (∀ q p : ℕ, Nat.Prime q → ¬ q ∣ p →
      let dq : ℕ := orderOf (p : ZMod q);
      dq ∣ (q - 1) ∧ Nat.Coprime dq q)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q q hQ hq
    constructor
    · have h1 : 1 ≤ Q := by omega
      have h2 : 1 ≤ Q ^ q := Nat.one_le_pow _ _ (by omega)
      zify [h1, h2]
      rw [mul_comm]
      exact geom_sum_mul (Q : ℤ) q
    · intro hdvd
      rw [← CharP.cast_eq_zero_iff (ZMod q) q]
      have hQ1 : ((Q - 1 : ℕ) : ZMod q) = 0 := (CharP.cast_eq_zero_iff (ZMod q) q _).mpr hdvd
      have hQe : (Q : ZMod q) = 1 := by
        have : (Q : ZMod q) = ((Q - 1 : ℕ) : ZMod q) + 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one, sub_add_cancel]
        rw [this, hQ1, zero_add]
      push_cast
      simp only [hQe, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact ZMod.natCast_self q
  · intro G _ _ q s t Qq u hq hcop hQq hN hdvd hu hord
    have := Fact.mk hq
    have hv : ¬ (u ^ t) ^ q ^ s = 1 := by
      intro h
      obtain ⟨m, hm⟩ := hdvd
      have hw : (u ^ (Qq - 1)) ^ t = 1 := by
        rw [← pow_mul, hm, show q ^ s * m * t = t * q ^ s * m by ring, pow_mul, pow_mul, h,
          one_pow]
      have h3 : q ∣ t := by
        have := orderOf_dvd_of_pow_eq_one hw
        rwa [hord] at this
      have := Nat.Coprime.eq_one_of_dvd hcop h3
      exact hq.one_lt.ne' this
    have hfin : (u ^ t) ^ q ^ (s + 1) = 1 := by
      rw [← pow_mul, mul_comm t, ← hN]
      exact hu
    have h1 : orderOf (u ^ t) = q ^ (s + 1) := orderOf_eq_prime_pow hv hfin
    refine ⟨h1, ?_⟩
    rw [orderOf_pow_of_dvd hq.ne_zero (by rw [h1]; exact dvd_pow_self q (by omega)), h1,
      pow_succ, Nat.mul_div_cancel _ hq.pos]
  · intro F _ K m hm hg x hx
    obtain ⟨g, hg⟩ := hg
    haveI : NeZero m := ⟨by omega⟩
    have hg' : IsPrimitiveRoot (g : F) m :=
      hg.map_of_injective (f := K.subtype) Subtype.val_injective
    obtain ⟨i, -, hi⟩ := hg'.eq_pow_of_pow_eq_one hx
    rw [← hi]
    exact K.pow_mem g.2 i
  · intro q p hq hpq
    have := Fact.mk hq
    have hne : (p : ZMod q) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (ZMod q) q]
      exact hpq
    have h1 : orderOf (p : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one hne
    show orderOf (p : ZMod q) ∣ q - 1 ∧ Nat.Coprime (orderOf (p : ZMod q)) q
    refine ⟨h1, ?_⟩
    have h2 : Nat.Coprime (q - 1) q := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
      intro h
      have h4 := hq.two_le
      have := Nat.le_of_dvd (by omega) h
      omega
    exact Nat.Coprime.coprime_dvd_left h1 h2

import Mathlib

theorem Conjectures.CenterManuscripts.UnitRationalPrime : (by
  classical
  exact ∀ (p : ℕ), p.Prime → ∀ x : ℚ, let U := fun x : ℚ => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ (((p:ℚ))^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ (((p:ℚ))^n*x⁻¹); (U x ↔ ∃ z : ℤ, x = (p:ℚ)^z ∨ x = -((p:ℚ)^z))) := by
  intro p hp x U
  have pn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  constructor
  · rintro ⟨hx, ⟨i, hi⟩, ⟨j, hj⟩⟩
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hj
    change (a : ℚ) = (p:ℚ)^i * x at ha
    change (b : ℚ) = (p:ℚ)^j * x⁻¹ at hb
    have hab : a*b = (p : ℤ)^(i+j) := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [ha, hb, mul_mul_mul_comm, mul_inv_cancel₀ hx, mul_one, pow_add]
    have hd : a.natAbs ∣ p^(i+j) := by
      refine ⟨b.natAbs, ?_⟩
      rw [← Int.natAbs_mul, hab, Int.natAbs_pow, Int.natAbs_natCast]
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
    refine ⟨(k : ℤ) - i, ?_⟩
    rw [zpow_sub₀ pn, zpow_natCast, zpow_natCast]
    have sign := Int.natAbs_eq a
    rw [hk] at sign
    rcases sign with h | h
    · left
      apply (eq_div_iff (pow_ne_zero i pn)).mpr
      rw [mul_comm, ← ha, h]
      push_cast
      rfl
    · right
      rw [← neg_div]
      apply (eq_div_iff (pow_ne_zero i pn)).mpr
      rw [mul_comm, ← ha, h]
      push_cast
      rfl
  · have clear (z : ℤ) : ∃ n : ℕ, IsIntegral ℤ ((p:ℚ)^n * (p:ℚ)^z) := by
      refine ⟨z.natAbs, ?_⟩
      rw [← zpow_natCast, ← zpow_add₀ pn]
      have ht : 0 ≤ (z.natAbs : ℤ) + z := by omega
      rw [← Int.toNat_of_nonneg ht, zpow_natCast]
      apply IsIntegrallyClosed.isIntegral_iff.mpr
      exact ⟨(p : ℤ)^((z.natAbs : ℤ) + z).toNat, by simp⟩
    rintro ⟨z, rfl | rfl⟩
    · exact ⟨zpow_ne_zero _ pn, clear z, by rw [← zpow_neg]; exact clear (-z)⟩
    · obtain ⟨i, hi⟩ := clear z
      obtain ⟨j, hj⟩ := clear (-z)
      exact ⟨neg_ne_zero.mpr (zpow_ne_zero _ pn),
        ⟨i, by rw [mul_neg]; exact hi.neg⟩,
        ⟨j, by rw [inv_neg, mul_neg, ← zpow_neg]; exact hj.neg⟩⟩

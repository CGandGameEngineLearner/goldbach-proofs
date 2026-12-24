import Mathlib

theorem Conjectures.CenterManuscripts.UnitPowerSupport : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (b : K), b ≠ 0 → IsIntegral ℤ b → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((b)^n*x⁻¹); ∀ (m : ℕ), 0 < m → ∀ x : K, (U x ↔ x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ (((b^m))^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ (((b^m))^n*x⁻¹))) := by
  intro K _ _ b _ hb U m hm x
  have clear (y : K) : (∃ n : ℕ, IsIntegral ℤ (b^n * y)) ↔
      ∃ n : ℕ, IsIntegral ℤ ((b^m)^n * y) := by
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [← pow_mul]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m from hm)
      rw [add_mul, one_mul, add_comm, pow_add, mul_assoc]
      exact (hb.pow _).mul hn
    · rintro ⟨n, hn⟩
      exact ⟨m * n, by rw [pow_mul]; exact hn⟩
  exact and_congr_right' (and_congr (clear x) (clear x⁻¹))

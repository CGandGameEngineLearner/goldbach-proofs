import Mathlib

theorem Conjectures.CenterManuscripts.UnitSupportProduct : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (b : K), b ≠ 0 → IsIntegral ℤ b → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((b)^n*x⁻¹); ∀ x y : K, U x → U y → U (x*y) ∧ U (x/y)) := by
  intro K _ _ b _ _ U x y hx hy
  have product : ∀ {s t : K}, U s → U t → U (s*t) := by
    rintro s t ⟨hs, ⟨i, hi⟩, ⟨j, hj⟩⟩ ⟨ht, ⟨k, hk⟩, ⟨l, hl⟩⟩
    refine ⟨mul_ne_zero hs ht, ⟨i + k, ?_⟩, ⟨j + l, ?_⟩⟩
    · rw [pow_add, mul_mul_mul_comm]
      exact hi.mul hk
    · rw [pow_add, mul_inv, mul_mul_mul_comm]
      exact hj.mul hl
  have inv : U y⁻¹ := ⟨inv_ne_zero hy.1, hy.2.2, by rw [inv_inv]; exact hy.2.1⟩
  exact ⟨product hx hy, by rw [div_eq_mul_inv]; exact product hx inv⟩

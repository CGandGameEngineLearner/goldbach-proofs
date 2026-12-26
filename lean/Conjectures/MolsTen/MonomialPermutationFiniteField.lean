import Mathlib

theorem Conjectures.MolsTen.MonomialPermutationFiniteField : ∀ (F : Type) [Field F] [Fintype F] (d e m : ℕ), 0 < d → 0 < e → d * e = 1 + m * (Fintype.card F - 1) → Function.Bijective (fun x : F => x ^ d) := by
  intro F _ _ d e m hd he hde
  have key : ∀ a b : ℕ, a * b = 1 + m * (Fintype.card F - 1) →
      ∀ x : F, (x ^ a) ^ b = x := by
    intro a b hab x
    by_cases hx : x = 0
    · subst hx
      have ha : a ≠ 0 := by
        rintro rfl
        simp only [zero_mul] at hab
        omega
      have hb : b ≠ 0 := by
        rintro rfl
        simp only [mul_zero] at hab
        omega
      simp [ha, hb]
    · rw [← pow_mul, hab, pow_add, pow_one, mul_comm m _, pow_mul,
        FiniteField.pow_card_sub_one_eq_one x hx, one_pow, mul_one]
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun x : F => x ^ e, ?_, ?_⟩
  · intro x
    exact key d e hde x
  · intro x
    apply key e d _ x
    rw [mul_comm]
    exact hde

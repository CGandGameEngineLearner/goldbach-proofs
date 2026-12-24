import Mathlib

theorem Conjectures.CenterManuscripts.UnitThreePoleDescent : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (b : K), b ≠ 0 → IsIntegral ℤ b → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((b)^n*x⁻¹); ∀ (F : Type) [Field F] (i : F →+* K) (S : Set F) (u : K → K), Set.InjOn u (Set.image i S) → {x : K | U x ∧ U (1-x)}.Finite → (∀ x ∈ S, U (u (i x)) ∧ U (1-u (i x))) → S.Finite) := by
  intro K _ _ b _ _ U F _ i S u hinj hfinite hall
  apply Set.Finite.of_finite_image (f := u ∘ i)
  · exact hfinite.subset (Set.image_subset_iff.mpr hall)
  intro x hx y hy he
  exact i.injective (hinj (Set.mem_image_of_mem i hx) (Set.mem_image_of_mem i hy) he)

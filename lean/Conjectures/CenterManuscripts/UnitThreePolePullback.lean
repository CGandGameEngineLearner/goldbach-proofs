import Mathlib

theorem Conjectures.CenterManuscripts.UnitThreePolePullback : (by
  classical
  exact ∀ (K : Type) [Field K] (a b c : K), a ≠ b → b ≠ c → a ≠ c → let u := fun x => (x-a)*(b-c)/((x-c)*(b-a)); ∀ S : Set K, S.Finite → {x : K | x ≠ c ∧ u x ∈ S}.Finite) := by
  intro K _ a b c hab hbc hac u S hS
  apply Set.Finite.of_finite_image (f := u)
  · exact hS.subset (Set.image_subset_iff.mpr fun _ hx => hx.2)
  intro x hx y hy he
  have hx' := sub_ne_zero.mpr hx.1
  have hy' := sub_ne_zero.mpr hy.1
  have hba := sub_ne_zero.mpr hab.symm
  dsimp [u] at he
  field_simp at he
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hac)
  rw [mul_zero]
  linear_combination he

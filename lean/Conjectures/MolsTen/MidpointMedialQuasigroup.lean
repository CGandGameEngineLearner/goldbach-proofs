import Mathlib

theorem Conjectures.MolsTen.MidpointMedialQuasigroup : ∀ (K : Type) [Field K], (2 : K) ≠ 0 → (∀ x : K, Function.Bijective (fun y => (x + y) / 2)) ∧ (∀ y : K, Function.Bijective (fun x => (x + y) / 2)) ∧ (∀ x y : K, (x + y) / 2 = (y + x) / 2) ∧ (∀ x : K, (x + x) / 2 = x) ∧ (∀ x y z w : K, (((x + y) / 2) + ((z + w) / 2)) / 2 = (((x + z) / 2) + ((y + w) / 2)) / 2) := by
  intro K _ h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun z => 2 * z - x, ?_, ?_⟩
    · intro z
      show 2 * ((x + z) / 2) - x = z
      field_simp <;> ring
    · intro z
      show (x + (2 * z - x)) / 2 = z
      field_simp <;> ring
  · intro y
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun z => 2 * z - y, ?_, ?_⟩
    · intro z
      show 2 * ((z + y) / 2) - y = z
      field_simp <;> ring
    · intro z
      show ((2 * z - y) + y) / 2 = z
      field_simp <;> ring
  · intro x y
    rw [add_comm x y]
  · intro x
    field_simp <;> ring
  · intro x y z w
    field_simp <;> ring

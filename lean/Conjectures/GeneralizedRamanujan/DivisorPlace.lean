import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic

theorem Conjectures.GeneralizedRamanujan.DivisorPlace : (by
  classical
  exact ∀ (I X : Type) [Fintype I] (v : I) (a b : I → X → ℤ), (∀ x, (∑ i, a i x)=∑ i, b i x) → (∀ i, i ≠ v → ∀ x, a i x=b i x) → a v=b v) := by
  -- EDGE-Public, Volume IV, temperedness: DivisorPlace.
  -- https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L313
  classical
  intro I X _ v a b h he
  funext x
  have hh := h x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ (fun i => b i x) (Finset.mem_univ v)] at hh
  have z : ∑ i ∈ Finset.univ.erase v, a i x = ∑ i ∈ Finset.univ.erase v, b i x :=
    Finset.sum_congr rfl fun i hi => he i (Finset.mem_erase.mp hi).1 x
  rw [z] at hh
  exact add_right_cancel hh

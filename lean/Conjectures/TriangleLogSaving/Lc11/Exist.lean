import Conjectures.TriangleLogSaving.Lc11.Defs

open Finset
namespace LCbl

theorem existFit (h : ℕ) : ∃ s, Fits (h+1) (model h) s := by
  classical
  let A := (base (h+1)).powerset
  refine ⟨A.card, fun T => if T = ∅ then 0 else 1, ⟨by simp, fun T _ => by by_cases E : T = ∅ <;> simp [E]⟩,
    ⟨A, fun U => (-1:ℝ)^U.card, by omega, ?_⟩, fun T _ hne => by simp [hne]⟩
  intro T ht
  have e : A.filter (fun U => U ⊆ T) = T.powerset := by
    ext U
    simp only [A, mem_filter, mem_powerset]
    exact ⟨And.right, fun hu => ⟨hu.trans ht, hu⟩⟩
  dsimp only
  rw [← sum_filter, e]
  have ep : (∑ m ∈ T.powerset, (-1:ℝ)^m.card) = if T = ∅ then 1 else 0 := by
    exact_mod_cast (sum_powerset_neg_one_pow_card (x := T))
  rw [ep]
  split <;> norm_num

theorem modelBound (h : ℕ) : ∀ T ∈ model h, T ⊆ base (h+1) := by
  intro T ht
  rcases mem_insert.mp ht with rfl | hu
  · exact empty_subset _
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    exact singleton_subset_iff.mpr hi

end LCbl

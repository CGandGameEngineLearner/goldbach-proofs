import Conjectures.TriangleLogSaving.Lc11.Defs

open Finset
namespace LCbl

private theorem restrictSum (A : Finset F) (a : F → ℝ) (T : F) :
    (∑ U ∈ A, if U ⊆ T then a U else 0) =
    ∑ U ∈ T.powerset, if U ∈ A then a U else 0 := by
  rw [← sum_filter, ← sum_filter]
  congr 1
  ext
  simp [and_comm]

theorem rawEq (D : ℕ) (B : Finset F) (hb : ∀ T ∈ B, T ⊆ base D) (he : ∅ ∈ B) (s : ℕ) :
    Raw D B s ↔ Fits D B s := by
  constructor
  · rintro ⟨a, hg, hf, hs⟩
    let A := (base D).powerset.filter fun U => U ≠ ∅ ∧ a U ≠ 0
    have hz : a ∅ = 0 := by simpa using hf ∅ he
    refine ⟨fun T => ∑ U ∈ T.powerset, a U, ⟨by simpa using hz,
      fun T hT => hg T (mem_powerset.mpr hT)⟩, ?_, ?_⟩
    · refine ⟨insert ∅ A, fun U => (if U = ∅ then 1 else 0) - a U, ?_, ?_⟩
      · change A.card ≤ s at hs
        exact (card_insert_le _ _).trans (by omega)
      intro T hT
      rw [restrictSum]
      have hh : (∑ U ∈ T.powerset, if U = ∅ then (1 : ℝ) else 0) = 1 := by simp
      change 1 - (∑ U ∈ T.powerset, a U) = _
      conv_lhs => rw [← hh, ← sum_sub_distrib]
      apply sum_congr rfl
      intro U hU
      by_cases hm : U ∈ insert ∅ A
      · simp only [hm, ↓reduceIte]
      have hn : U ≠ ∅ := fun h => hm (mem_insert.mpr (.inl h))
      have ha : a U = 0 := by
        by_contra h
        exact hm (mem_insert_of_mem (mem_filter.mpr
          ⟨mem_powerset.mpr (Subset.trans (mem_powerset.mp hU) hT), hn, h⟩))
      simp [hm, hn, ha]
    · intro T ht hn
      simpa [hn] using hf T ht
  · rintro ⟨f, hg, ⟨A, a, hs, ha⟩, hf⟩
    have heA : ∅ ∈ A := by
      by_contra hn
      have h := ha ∅ (empty_subset _)
      rw [restrictSum] at h
      simp [hg.1, hn] at h
    let b : F → ℝ := fun U => (if U = ∅ then 1 else 0) - (if U ∈ A then a U else 0)
    have eq (T : F) (ht : T ⊆ base D) : (∑ U ∈ T.powerset, b U) = f T := by
      simp only [b, sum_sub_distrib, ← restrictSum, ← ha T ht]
      simp
    refine ⟨b, ?_, ?_, ?_⟩
    · intro T ht
      have h := mem_powerset.mp ht
      simpa only [eq T h] using hg.2 T h
    · intro T ht
      change (∑ U ∈ T.powerset, b U) = _
      rw [eq T (hb T ht)]
      split
      · subst T
        exact hg.1
      · exact hf T ht ‹_›
    · apply le_trans (b := (A.erase ∅).card)
      · apply card_le_card
        intro U hU
        obtain ⟨_, hn, h⟩ := mem_filter.mp hU
        refine mem_erase.mpr ⟨hn, ?_⟩
        by_contra hu
        exact h (by simp [b, hn, hu])
      rw [card_erase_of_mem heA]
      omega

end LCbl

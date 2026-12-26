import Conjectures.TriangleLogSaving.Of04.Counter

namespace OO02
open OF04 OF05 OF02Frame OA07Frame Finset
open scoped Classical
noncomputable section

abbrev Family := Finset (Finset ℕ)

def V (t : Bool) : Family :=
  cutsS.filter fun C => injS (domain t) (insert C oldS)

def maximal (t : Bool) : Finset Family :=
  (V t).powerset.filter fun H => 2 ≤ H.card ∧ ¬ works t H ∧
    ∀ C ∈ V t, C ∉ H → works t (insert C H)

private lemma extend_works {t : Bool} {H K : Family} {C : Finset ℕ}
    (hc : C ∈ H) (sub : H ⊆ K) (hw : works t H) : works t K := by
  intro E _ w v pw pv hs
  have hsub : oldS ∪ H ⊆ oldS ∪ K := union_subset_union Subset.rfl sub
  by_cases he : E ∈ oldS ∪ H
  · apply hw E he w v pw pv
    intro A ha
    obtain ⟨hne,hm⟩ := mem_erase.mp ha
    exact hs A (mem_erase.mpr ⟨hne,hsub hm⟩)
  · apply hw C (mem_union.mpr (.inr hc)) w v pw pv
    intro A ha
    have hm := (mem_erase.mp ha).2
    exact hs A (mem_erase.mpr ⟨fun h => he (h ▸ hm),hsub hm⟩)

theorem maximal_eq (t : Bool) (block : ℕ → Family) (n : ℕ)
    (size : ∀ i < n, 2 ≤ (block i).card)
    (sub : ∀ i < n, block i ⊆ V t)
    (bad : ∀ i < n, ¬ works t (block i))
    (anti : ∀ i < n, ∀ j < n, i ≠ j → ¬ block i ⊆ block j)
    (cover : ∀ H ⊆ V t, 2 ≤ H.card → ¬ works t H → ∃ i < n, H ⊆ block i) :
    maximal t = (range n).image block := by
  ext H
  rw [maximal, mem_filter, mem_powerset, mem_image]
  constructor
  · rintro ⟨hv,hs,hb,hm⟩
    obtain ⟨i,hi,hsub⟩ := cover H hv hs hb
    refine ⟨i,mem_range.mpr hi,Subset.antisymm ?_ hsub⟩
    intro C hc
    by_contra h
    exact bad i hi (extend_works (mem_insert_self C H)
      (insert_subset hc hsub) (hm C (sub i hi hc) h))
  · rintro ⟨i,hi,rfl⟩
    have h := mem_range.mp hi
    refine ⟨sub i h,size i h,bad i h,?_⟩
    intro C hc hn
    by_contra fail
    have hinc : block i ⊆ insert C (block i) := subset_insert _ _
    obtain ⟨j,hj,hsub⟩ := cover _ (insert_subset hc (sub i h))
      ((size i h).trans (card_le_card hinc)) fail
    have he : i = j := by
      by_contra ne
      exact anti i h j hj ne (Subset.trans hinc hsub)
    subst j
    exact hn (hsub (mem_insert_self _ _))

end
end OO02

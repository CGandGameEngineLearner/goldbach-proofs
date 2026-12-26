import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.Independent

namespace RankDescent
open Finset RankDescentLift

variable {E : Type} [AddCommGroup E] [DecidableEq E]


/-- Changing prescribed signs preserves distinct subset sums on a set
where the sign map is injective. An entry with its sign reversed also
has its membership bit reversed. This translates all subset sums by
a common constant. -/
theorem pull_sign {S : Finset E} (p : E → Prop) [DecidablePred p]
    (hi : Set.InjOn (fun x => if p x then x else -x) (S : Set E))
    (h : Independent (S.image fun x => if p x then x else -x)) :
    Independent S := by
  let f := fun x => if p x then x else -x
  let test := fun (A : Finset E) (x : E) => if p x then x ∈ A else x ∉ A
  classical
  let flip := fun A => (S.filter (test A)).image f
  have sub (A) : flip A ⊆ S.image f := image_mono f (filter_subset _ _)
  have mem {x} (hx : x ∈ S) (A) : f x ∈ flip A ↔ test A x := by
    constructor
    · intro hx'
      obtain ⟨y,hy,hf⟩ := mem_image.mp hx'
      obtain ⟨hy',hyt⟩ := mem_filter.mp hy
      have : y = x := hi hy' hx hf
      rwa [← this]
    · exact fun ht => mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,ht⟩,rfl⟩
  have shift (A) (hA : A ⊆ S) :
      (flip A).sum id = A.sum id + ∑ x ∈ S, if p x then 0 else -x := by
    have hi' : Set.InjOn f (↑(S.filter (test A)) : Set E) :=
      hi.mono (show ↑(S.filter (test A)) ⊆ (S : Set E) from filter_subset _ _)
    have ht : (∑ x ∈ S, if x ∈ A then x else 0) = A.sum id := by
      rw [sum_ite_mem, inter_eq_right.mpr hA]
      rfl
    rw [← ht, ← sum_add_distrib]
    unfold flip
    rw [sum_image hi', sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A <;> by_cases hp : p x <;> simp [f,hx,hp]
  intro A hA B hB he
  have hf := h _ (sub A) _ (sub B) (by rw [shift A hA, shift B hB, he])
  ext x
  by_cases hx : x ∈ S
  · have ht : test A x ↔ test B x := by rw [← mem hx, ← mem hx, hf]
    by_cases hp : p x <;> simp [test,hp] at ht <;> tauto
  exact iff_of_false (mt (@hA x) hx) (mt (@hB x) hx)


/-- No independent set contains both signs of a nonzero element. -/
theorem no_pair {U : Finset E} (h : Independent U) {x : E} (hx : x ∈ U)
    (hy : -x ∈ U) (hne : x ≠ -x) : False := by
  have he := h {x,-x} (insert_subset hx (singleton_subset_iff.mpr hy)) ∅ (empty_subset _)
    (by simp [hne])
  simp at he

/-- Completing the sign classes cannot increase dissociative dimension. -/
theorem dim_pm (A : Finset E) (hp : ∀ a ∈ A, ∀ b ∈ A, a ≠ -b) :
    dim (A ∪ A.image (fun x => -x)) ≤ dim A := by
  classical
  obtain ⟨U,hU,hu,hcard⟩ := dim_witness (A ∪ A.image fun x => -x)
  let T := A.filter (fun x => x ∈ U ∨ -x ∈ U)
  let f := fun x => if x ∈ U then x else -x
  have hi : Set.InjOn f (T : Set E) := by
    intro x hx y hy h
    have hxy := hp x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    have hyx := hp y (mem_filter.mp hy).1 x (mem_filter.mp hx).1
    by_cases sx : x ∈ U <;> by_cases sy : y ∈ U <;> simp [f,sx,sy] at h
    · exact h
    · exact (hxy h).elim
    · exact (hyx h.symm).elim
    · exact h
  have he : T.image f = U := by
    ext x
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      have hh := (mem_filter.mp ha).2
      unfold f
      split
      · assumption
      · exact hh.resolve_left (by assumption)
    · intro hx
      rcases mem_union.mp (hU hx) with h|h
      · exact mem_image.mpr ⟨x,mem_filter.mpr ⟨h,Or.inl hx⟩,by simp [f,hx]⟩
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have hn : a ∉ U := fun h => no_pair hu h hx (hp a ha a ha)
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha,Or.inr hx⟩,by simp [f,hn]⟩
  have hT : Independent T := pull_sign (fun x => x ∈ U) hi (by change Independent (T.image f); rwa [he])
  rw [← hcard, ← he]
  exact card_image_le.trans (le_dim (filter_subset _ A) hT)

/-- Count positive representatives with at most the same dissociation number. -/
theorem positive_model [Module ℚ E] (A : Finset E) (hp : ∀ a ∈ A, ∀ b ∈ A, a ≠ -b) :
    ∃ P : Finset ℤ, (∀ a ∈ P, 0 < a) ∧ A.card ≤ P.card ∧ dim P ≤ dim A := by
  obtain ⟨P,hP,hc,hd⟩ := RankDescentLift.to_positive (A ∪ A.image fun x => -x)
  have hu : Disjoint A (A.image (fun x => -x)) := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    exact hp x hx y hy he.symm
  rw [card_union_of_disjoint hu, card_image_of_injective _ neg_injective] at hc
  obtain ⟨D,hD,hi,he⟩ := dim_witness P
  obtain ⟨T,hT,hk,ht⟩ := hd D hD hi
  refine ⟨P,hP,by omega,?_⟩
  rw [← he, ← hk]
  exact (le_dim hT ht).trans (dim_pm A hp)

end RankDescent

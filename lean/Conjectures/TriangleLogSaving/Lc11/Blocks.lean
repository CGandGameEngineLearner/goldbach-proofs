import Conjectures.TriangleLogSaving.Lc11.Defs

open Finset
namespace LCbl

theorem blocks (D : ℕ) (L : Finset F) (hl : ∀ T ∈ L, T ⊆ Icc 2 D ∧ T.card ≤ 2) :
    let B := L.biUnion fun U => L.image fun V => U ∩ V
    let pack := fun J : Finset F => J ⊆ B ∧ ∅ ∉ J ∧ ∀ U ∈ J, ∀ V ∈ J, U ≠ V → Disjoint U V
    ∀ h : ℕ, (∀ J, pack J → J.card ≤ h) → (∀ T ∈ B, T ⊆ base D ∧ T.card ≤ 2) ∧
      ∃ P : F, P.card ≤ h ∧ ∀ T ∈ B, T ≠ ∅ → (T ∩ P).Nonempty := by
  classical
  intro B pack h hp
  constructor
  · intro T ht
    obtain ⟨U, hu, hv⟩ := mem_biUnion.mp ht
    obtain ⟨V, _, rfl⟩ := mem_image.mp hv
    exact ⟨Subset.trans inter_subset_left (hl U hu).1,
      (card_le_card inter_subset_left).trans (hl U hu).2⟩
  have unique (x : ℕ) (nx : ({x} : F) ∉ B) (U V : F) (hu : U ∈ L) (hv : V ∈ L)
      (xu : x ∈ U) (xv : x ∈ V) : U = V := by
    have lt : 1 < (U ∩ V).card := by
      have sub : ({x} : F) ⊆ U ∩ V := singleton_subset_iff.mpr (mem_inter.mpr ⟨xu,xv⟩)
      have ne : ({x} : F) ≠ U ∩ V := fun e => nx (mem_biUnion.mpr
        ⟨U, hu, mem_image.mpr ⟨V, hv, e.symm⟩⟩)
      simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩)
    exact (eq_of_subset_of_card_le inter_subset_left ((hl U hu).2.trans lt)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right ((hl V hv).2.trans lt))
  have same (x : ℕ) (nx : ({x} : F) ∉ B) (T : F) (ht : T ∈ B) (xt : x ∈ T) : T ∈ L := by
    obtain ⟨U, hu, him⟩ := mem_biUnion.mp ht
    obtain ⟨V, hv, rfl⟩ := mem_image.mp him
    obtain ⟨xu,xv⟩ := mem_inter.mp xt
    rwa [unique x nx U V hu hv xu xv, inter_self]
  let J := B.filter fun T => T ≠ ∅ ∧ ∀ x ∈ T, ({x} : F) ∈ B → T = {x}
  have hj : pack J := by
    refine ⟨filter_subset _ _, fun e => (mem_filter.mp e).2.1 rfl, ?_⟩
    intro U hu V hv ne
    apply disjoint_left.mpr
    intro x xu xv
    obtain ⟨u, _, fu⟩ := mem_filter.mp hu
    obtain ⟨v, _, fv⟩ := mem_filter.mp hv
    apply ne
    by_cases hx : ({x} : F) ∈ B
    · exact (fu x xu hx).trans (fv x xv hx).symm
    · exact unique x hx U V (same x hx U u xu) (same x hx V v xv) xu xv
  let f := fun T : F => if e : T.Nonempty then T.min' e else 0
  refine ⟨J.image f, card_image_le.trans (hp J hj), ?_⟩
  intro T ht nt
  have sub : ∃ U ∈ J, U ⊆ T := by
    by_cases e : ∃ x ∈ T, ({x} : F) ∈ B
    · obtain ⟨x, xt, hx⟩ := e
      exact ⟨{x}, mem_filter.mpr ⟨hx, singleton_ne_empty _, by simp⟩, singleton_subset_iff.mpr xt⟩
    · exact ⟨T, mem_filter.mpr ⟨ht, nt, fun x xt hx => (e ⟨x,xt,hx⟩).elim⟩, Subset.rfl⟩
  obtain ⟨U, hu, ut⟩ := sub
  have nu := nonempty_iff_ne_empty.mpr (mem_filter.mp hu).2.1
  have fu : f U ∈ U := by simpa [f, nu] using min'_mem U nu
  exact ⟨f U, mem_inter.mpr ⟨ut fu, mem_image_of_mem f hu⟩⟩

end LCbl

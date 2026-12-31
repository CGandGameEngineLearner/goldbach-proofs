import Mathlib
import Conjectures.Erdos.P89.UniformPlaces
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.Basic
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxLaw

/- SPDX-License-Identifier: Apache-2.0
Based on Liam Price's Erdős problem 89, as adapted to 4.36.0 by Goldbach.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
These elementary observations concern equal color classes of the point set.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Local
open Motion

variable {P U V X W A B : Finset ℂ} {Ω : Finset Segment}

def crossEdges (A B : Finset ℂ) := (A ×ˢ B) ∪ (B ×ˢ A)

theorem edges_sub (ha : A ⊆ P) (hb : B ⊆ P) :
    crossEdges A B ⊆ P ×ˢ P :=
  union_subset (product_subset_product ha hb) (product_subset_product hb ha)

theorem edge_length {s : Segment} (hs : s ∈ crossEdges A B) :
    lengthOf s ∈ Cross661.lengths A B := by
  rcases mem_union.mp hs with h|h
  · exact mem_image_of_mem _ h
  exact Cross661.mem_lengths.mpr ⟨s.2,(mem_product.mp h).2,s.1,(mem_product.mp h).1,dist_comm _ _⟩

theorem edge_count {D : Finset Segment} (h : D ⊆ crossEdges A B) :
    (D.image lengthOf).card ≤ Cross661.count A B :=
  card_le_card (image_subset_iff.mpr fun _ hs => edge_length (h hs))

def SplitGraph (P : Finset ℂ) (Ω : Finset Segment) : Prop :=
  ∃ A B : Finset ℂ, P = A ∪ B ∧ Disjoint A B ∧ A.card = B.card ∧ Ω = crossEdges A B

namespace SplitGraph

lemma split_card (he : P = A ∪ B) (hd : Disjoint A B) (hu : U ⊆ P) :
    U.card = (U ∩ A).card + (U ∩ B).card := by
  have hs : U = U ∩ A ∪ U ∩ B := by
    ext x
    simp only [mem_union,mem_inter]
    constructor
    · intro hx
      have hx' := hu hx
      rw [he] at hx'
      rcases mem_union.mp hx' with h|h
      · exact .inl ⟨hx,h⟩
      exact .inr ⟨hx,h⟩
    rintro (⟨hx,_⟩|⟨hx,_⟩) <;> exact hx
  exact (congrArg Finset.card hs).trans (card_union_of_disjoint
    (hd.mono inter_subset_right inter_subset_right))

lemma restrictions (A B U V : Finset ℂ) :
    (U ∩ A) ×ˢ (V ∩ B) ⊆ crossEdges A B ∧
    (U ∩ B) ×ˢ (V ∩ A) ⊆ crossEdges A B :=
  ⟨(product_subset_product inter_subset_right inter_subset_right).trans subset_union_left,
   (product_subset_product inter_subset_right inter_subset_right).trans subset_union_right⟩

variable (g : SplitGraph P Ω)
include g

lemma flip (h : U ×ˢ V ⊆ Ω) : V ×ˢ U ⊆ Ω := by
  obtain ⟨A,B,_,_,_,rfl⟩ := g
  rintro ⟨x,y⟩ hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  have hr : (y,x) ∈ U ×ˢ V := mem_product.mpr ⟨hy,hx⟩
  rcases mem_union.mp (h hr) with h|h
  · exact mem_union_right _ (mem_product.mpr ⟨(mem_product.mp h).2,(mem_product.mp h).1⟩)
  exact mem_union_left _ (mem_product.mpr ⟨(mem_product.mp h).2,(mem_product.mp h).1⟩)

set_option maxHeartbeats 500000 in
lemma partition (hu : U ⊆ P) (hv : V ⊆ P) (he : P.card ≤ U.card + V.card)
    (hd : Disjoint U V) :
    ∃ S ⊆ U, ∃ T ⊆ V, U.card ≤ 2*S.card ∧ V.card ≤ 2*T.card ∧ S ×ˢ T ⊆ Ω := by
  obtain ⟨A,B,hp,hc,hb,rfl⟩ := g
  have hP := (congrArg Finset.card hp).trans (card_union_of_disjoint hc)
  have hU := split_card hp hc hu
  have hV := split_card hp hc hv
  have ht (D : Finset ℂ) : (U ∩ D).card + (V ∩ D).card ≤ D.card := by
    rw [← card_union_of_disjoint (hd.mono
      (show U ∩ D ⊆ U from inter_subset_left) (show V ∩ D ⊆ V from inter_subset_left))]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hA := ht A
  have hB := ht B
  rcases le_total (U ∩ A).card (U ∩ B).card with h|h
  · exact ⟨_,inter_subset_left,_,inter_subset_left,by omega,by omega,(restrictions A B U V).2⟩
  exact ⟨_,inter_subset_left,_,inter_subset_left,by omega,by omega,(restrictions A B U V).1⟩

set_option maxHeartbeats 500000 in
lemma away (hu : U ⊆ P) (hv : V ⊆ P) (hl : 7*P.card ≤ 8*V.card) :
    ∃ S ⊆ U, ∃ T ⊆ V, U.card ≤ 2*S.card ∧ 3*P.card ≤ 8*T.card ∧ S ×ˢ T ⊆ Ω := by
  obtain ⟨A,B,hp,hc,hb,rfl⟩ := g
  have hP := (congrArg Finset.card hp).trans (card_union_of_disjoint hc)
  have hU := split_card hp hc hu
  have hV := split_card hp hc hv
  have hA : (V ∩ A).card ≤ A.card := card_le_card inter_subset_right
  have hB : (V ∩ B).card ≤ B.card := card_le_card inter_subset_right
  rcases le_total (U ∩ A).card (U ∩ B).card with h|h
  · exact ⟨_,inter_subset_left,_,inter_subset_left,by omega,by omega,(restrictions A B U V).2⟩
  exact ⟨_,inter_subset_left,_,inter_subset_left,by omega,by omega,(restrictions A B U V).1⟩

set_option maxHeartbeats 500000 in
lemma partner (hu : U ⊆ P) (hv : V ⊆ P) (hl : 3*P.card ≤ 4*V.card) :
    ∃ S ⊆ U, ∃ T ⊆ V, U.card ≤ 2*S.card ∧ P.card ≤ 4*T.card ∧ S ×ˢ T ⊆ Ω := by
  obtain ⟨A,B,hp,hc,hb,rfl⟩ := g
  have hP := (congrArg Finset.card hp).trans (card_union_of_disjoint hc)
  have hU := split_card hp hc hu
  have hV := split_card hp hc hv
  have hA : (V ∩ A).card ≤ A.card := card_le_card inter_subset_right
  have hB : (V ∩ B).card ≤ B.card := card_le_card inter_subset_right
  rcases le_total (U ∩ A).card (U ∩ B).card with h|h
  · exact ⟨_,inter_subset_left,_,inter_subset_left,by omega,by omega,(restrictions A B U V).2⟩
  exact ⟨_,inter_subset_left,_,inter_subset_left,by omega,by omega,(restrictions A B U V).1⟩

set_option maxHeartbeats 700000 in
lemma ordered (hu : U ⊆ P) (hx : X ⊆ U) (hw : W ⊆ X)
    (hl : U.card ≤ 2*X.card) (hr : 2*W.card ≤ U.card) :
    ∃ S ⊆ X, ∃ T ⊆ P \ W, U.card ≤ 4*S.card ∧ P.card ≤ 4*T.card ∧ S ×ˢ T ⊆ Ω := by
  obtain ⟨A,B,hp,hc,hb,rfl⟩ := g
  have hP := (congrArg Finset.card hp).trans (card_union_of_disjoint hc)
  have hX := split_card hp hc (hx.trans hu)
  have hW := split_card hp hc ((hw.trans hx).trans hu)
  have hU := card_le_card hu
  have h (D : Finset ℂ) (hd : D ⊆ P) :
      ((P \ W) ∩ D).card + (W ∩ D).card = D.card := by
    have e : (P \ W) ∩ D = D \ (W ∩ D) := by
      ext x
      simp only [mem_inter,mem_sdiff]
      constructor
      · exact fun h => ⟨h.2,fun h' => h.1.2 h'.1⟩
      exact fun h => ⟨⟨hd h.1,fun h' => h.2 ⟨h',h.1⟩⟩,h.1⟩
    rw [e]
    exact card_sdiff_add_card_eq_card inter_subset_right
  have hA := h A (by rw [hp]; exact subset_union_left)
  have hB := h B (by rw [hp]; exact subset_union_right)
  have hwA : (W ∩ A).card ≤ (X ∩ A).card := card_le_card (inter_subset_inter hw Subset.rfl)
  have hwB : (W ∩ B).card ≤ (X ∩ B).card := card_le_card (inter_subset_inter hw Subset.rfl)
  by_cases k : U.card ≤ 4*(X ∩ A).card ∧ P.card ≤ 4*((P \ W) ∩ B).card
  · exact ⟨_,inter_subset_left,_,inter_subset_left,k.1,k.2,(restrictions A B X (P \ W)).1⟩
  exact ⟨_,inter_subset_left,_,inter_subset_left,by omega,by omega,(restrictions A B X (P \ W)).2⟩

end SplitGraph
end Erdos89.Local
end

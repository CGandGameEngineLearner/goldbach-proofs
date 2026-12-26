import Conjectures.TriangleLogSaving.Ov02.Pair
import Conjectures.TriangleLogSaving.Ov02.Collision
import Conjectures.TriangleLogSaving.Ov02.Index

/- Adapted from Ov02.Logic and Ov02.Result, Apache-2.0.
Only the classification of old pairs is needed here. -/
namespace OYPair
open OV2
open PairErasure Finset
open scoped Classical

noncomputable def oldflip := (M.powersetCard 2).filter (exactAt M)
lemma meets_comm {A B : Finset ℕ} (h : meet A B) : meet B A :=
  ⟨inter_comm A B ▸ h.1,h.2.2,h.2.1⟩

set_option maxRecDepth 12000 in
lemma flip_pair {A B : Finset ℕ} (ha : A ∈ M) (hb : B ∈ M) (ne : A ≠ B) :
    {A,B} ∈ oldflip ↔ A ∈ family ∧ B ∈ family ∧ meet A B := by
  obtain ⟨sa,ba⟩ := size_bound ha
  obtain ⟨sb,bb⟩ := size_bound hb
  obtain ⟨x,hx,xa,xb,_⟩ := exists_out (A:=A) (B:=B) (C:=∅) (by rw [card_empty]; omega)
  have sub : ({A,B} : Finset (Finset ℕ)) ⊆ M := by
    intro U hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ha
    · exact mem_singleton.mp hu ▸ hb
  rw [oldflip,mem_filter,and_iff_right (mem_powersetCard.mpr ⟨sub,card_pair ne⟩),
    old_iff ha hb ne,pair_iff sa sb ne ⟨x,hx,xa,xb⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem listing : oldflip = edges.image pack := by
  ext F
  constructor
  · intro h
    obtain ⟨sub,card⟩ := mem_powersetCard.mp (mem_filter.mp h).1
    obtain ⟨A,B,ne,rfl⟩ := card_eq_two.mp card
    have ma : A ∈ M := sub (mem_insert_self _ _)
    have mb : B ∈ M := sub (mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨ha,hb,hab⟩ := (flip_pair ma mb ne).mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    rcases lt_or_gt_of_ne (show i ≠ j from fun he => ne (congrArg row he)) with lt|lt
    · exact mem_image.mpr ⟨(i,j),edge_iff.mpr ⟨hi,hj,lt,hab⟩,rfl⟩
    · exact mem_image.mpr ⟨(j,i),edge_iff.mpr ⟨hj,hi,lt,meets_comm hab⟩,pair_comm _ _⟩
  · intro h
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hj,hij,hab⟩ := (edge_iff (i:=i) (j:=j)).mp hp
    have ha : row i ∈ family := mem_image_of_mem _ hi
    have hb : row j ∈ family := mem_image_of_mem _ hj
    have ne : row i ≠ row j := fun he => hij.ne (inj (fam_sub hi) (fam_sub hj) he)
    exact (flip_pair (family_in ha) (family_in hb) ne).mpr ⟨ha,hb,hab⟩

end OYPair

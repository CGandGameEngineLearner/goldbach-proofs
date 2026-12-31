import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorCluster
import Conjectures.Erdos.P89.DiffCover

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include one-sided endpoints in the difference graph and simultaneous covers.
-/

noncomputable section
open Finset
open scoped Classical

open Real
open scoped ComplexConjugate

namespace Erdos89.Spatial
open Motion Spin

variable {P E X Y U V : Finset ℂ} {u r s F w v C H : ℝ} {x y : ℂ} {n b : ℕ}
variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z M m : ℝ} {p : Segment}
    {z : Comparison} {A : Finset Comparison} {S : Finset Segment}

open scoped Pointwise
variable {j : Bool} {I : Finset (Finset Label)}

set_option maxHeartbeats 2000000 in
theorem Cluster.bi_scene (ht : Cluster P n Z F m) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Palette P X Y n b) (hs : Dense (P ∩ X) n b 16)
    (hv : V ⊆ P ∩ Y) (hV : Dense V n b 16) :
    ∃ i j g A, Scene P n Z F m i j g A ∧ ∀ z ∈ A, z.1.2 ∈ V := by
  let D := (P ∩ X) ×ˢ V
  let S := D.filter (free P (Z^100)⁻¹ F)
  have hd : D ⊆ P.offDiag := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    obtain ⟨hp,hx⟩ := mem_inter.mp hx
    obtain ⟨hp',hy⟩ := mem_inter.mp (hv hy)
    exact mem_offDiag.mpr ⟨hp,hp',fun he => disjoint_left.mp hf.apart (he ▸ hx) hy⟩
  have hh : (n:ℝ)^2/b ≤ S.card := by
    let B := D.filter fun p => ¬free P (Z^100)⁻¹ F p
    have he : (S.card:ℝ) + (B.card:ℝ) = D.card :=
      by exact_mod_cast card_filter_add_card_filter_not (s:=D) (free P (Z^100)⁻¹ F)
    have h₀ : (B.card:ℝ) ≤ (n:ℝ)^2/b :=
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hd))).trans (ht.unfree q hz)
    have h₁ : 16*((n:ℝ)^2/b) ≤ (D.card:ℝ) := by
      unfold D
      rw [← mul_div_assoc,card_product,Nat.cast_mul]
      exact hs.product hV q.pos
    linarith only [he,h₀,h₁,show 0 ≤ (n:ℝ)^2/b by positivity]
  have hS : S ⊆ D := filter_subset ..
  obtain ⟨i,j,g,A,ha,h⟩ := ht.bi_sample q hz hf
    (hS.trans (product_subset_product inter_subset_left (hv.trans inter_subset_left)))
    (hS.trans (cross_mono inter_subset_right (hv.trans inter_subset_right))) hh
  exact ⟨i,j,g,A,⟨ha,ht,hz,fun _ h' => (mem_filter.mp (h _ h')).2⟩,
    fun _ h' => (mem_product.mp (hS (h _ h'))).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Scene.bi_diff_graph (H : Scene P n Z F m i j g A)
    (hV : ∀ z ∈ A, z.1.2 ∈ V) :
    ∃ R ⊆ labels V (Z^100)⁻¹ ×ˢ labels V (Z^100)⁻¹,
      m^2/F^5000 ≤ (R.card:ℝ) ∧ ((R.image deltaOf).card:ℝ) ≤ m*F^3100 := by
  let v := (Z^100)⁻¹
  let R := (kept i j g v F m A).image (ends v)
  let L := labels P v
  refine ⟨R,?_,H.kept_pairs,?_⟩
  · intro a ha
    obtain ⟨d,h,rfl⟩ := mem_image.mp ha
    have hd := fork_in (kept_in h).1
    exact mem_product.mpr ⟨mem_image_of_mem (label v) (hV _ hd.1),
      mem_image_of_mem (label v) (hV _ hd.2.1)⟩
  have hx : (R.image deltaOf).card*(m/F^3002) ≤ ((L ×ˢ L).card:ℝ) := by
    apply count_popular (f:=deltaOf)
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    obtain ⟨d,h,rfl⟩ := mem_image.mp hr
    exact H.diff_pop h
  have hm := one_pos.trans_le H.cluster.min
  have hf := H.cluster.Fpos
  have hl : (L.card:ℝ) ≤ m*F^48 := H.cluster.label_cap
  apply cancel_div_power hm hf 3002
  apply hx.trans
  rw [card_product,Nat.cast_mul]
  apply le_trans (b:=m*F^48*(m*F^48)) (by gcongr)
  field_simp
  exact one_le_pow₀ (by linarith [H.cluster.wide])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.bi_lump (ht : Cluster P n Z F m) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Palette P X Y n b) (hs : Dense (P ∩ X) n b 16)
    (hv : V ⊆ P ∩ Y) (hV : Dense V n b 16) :
    ∃ J ⊆ labels V (Z^100)⁻¹, Lump F m J := by
  have hm := one_pos.trans_le ht.min
  have hh : 1 ≤ F := by linarith [ht.wide]
  have hk : 10 ≤ F^5000 := (show 10 ≤ F by linarith [ht.wide]).trans
    (le_self_pow₀ hh (by decide))
  have hl' : ((labels V (Z^100)⁻¹).card:ℝ) ≤ m*F^48 :=
    (Nat.cast_le.mpr (card_le_card (image_mono _
      (hv.trans inter_subset_left)))).trans ht.label_cap
  have hl := hl'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hh (by decide : 48 ≤ 5000)) hm.le)
  obtain ⟨i,j,g,A,ha,hh'⟩ := ht.bi_scene q hz hf hs hv hV
  obtain ⟨R,hr,he,h⟩ := ha.bi_diff_graph hh'
  obtain ⟨S,hs,ha,hd⟩ := BSG.extract hm hk hl hl hr he
    (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by decide)) hm.le))
  rw [← pow_mul] at ha hd
  exact ⟨S,hs,ha,hd⟩

structure BiCovered (P X Y : Finset ℂ) (n b : ℕ) (Z F m : ℝ) (I : Finset (Finset Label)) : Prop where
  cluster : Cluster P n Z F m
  few : Palette P X Y n b
  dense : PairDense P X Y n b 16
  cover : labels P (Z^100)⁻¹ ⊆ I.biUnion id
  lumps : ∀ X ∈ I, Lump F m X ∧ (X.card:ℝ) ≤ m*F^48
  number : (I.card:ℝ) ≤ F^20048

set_option maxHeartbeats 2000000 in
theorem Cluster.cover_side (ht : Cluster P n Z F m) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Palette P X Y n b) (hs : PairDense P X Y n b 64)
    (hI : Pieces P (Z^100)⁻¹ F m I)
    (hi : ∀ J, Pieces P (Z^100)⁻¹ F m J → J.card ≤ I.card) :
    Dense ((P.filter fun x => label (Z^100)⁻¹ x ∈ I.biUnion id) ∩ Y) n b 16 := by
  let v := (Z^100)⁻¹
  let D := I.biUnion id
  let T := (P ∩ Y).filter fun x => label v x ∉ D
  let E := P.filter fun x => label v x ∈ D
  have hT : T ⊆ P ∩ Y := filter_subset ..
  have ha : P ∩ Y ⊆ (E ∩ Y) ∪ T := by
    intro x hx
    by_cases h : label v x ∈ D
    · exact mem_union_left _ (mem_inter.mpr
        ⟨mem_filter.mpr ⟨(mem_inter.mp hx).1,h⟩,(mem_inter.mp hx).2⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  apply hs.2.remove_small (by norm_num) ha
  intro h
  obtain ⟨J,hj,hl⟩ := ht.bi_lump q hz hf (hs.1.more (by norm_num) Subset.rfl) hT h
  have hd : Disjoint J D := by
    apply disjoint_left.mpr
    intro a ha had
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hj ha)
    exact (mem_filter.mp hx).2 had
  have h₀ : J ∉ I := by
    intro hj'
    have hm := one_pos.trans_le ht.min
    have hF := ht.Fpos
    have hp : 0 < (J.card:ℝ) := lt_of_lt_of_le (by positivity) hl.1
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.cast_pos.mp hp)
    exact disjoint_left.mp hd ha (mem_biUnion.mpr ⟨J,hj',ha⟩)
  have h₁ := hi _ (hI.insert (hj.trans (image_mono _ (hT.trans inter_subset_left))) hl hd)
  rw [card_insert_of_notMem h₀] at h₁
  omega

set_option maxHeartbeats 2000000 in
theorem Cluster.bi_cover (ht : Cluster P n Z F m) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Palette P X Y n b) (hs : PairDense P X Y n b 64) :
    ∃ E ⊆ P, ∃ I, BiCovered E X Y n b Z F m I := by
  let v := (Z^100)⁻¹
  obtain ⟨I,hI,hi⟩ := maximal_pieces P v F m
  let D := I.biUnion id
  let E := P.filter fun x => label v x ∈ D
  have he : Whole v E P := by
    convert Whole.choose P v (· ∈ D) using 1
    ext
    simp [E]
  refine ⟨E,he.sub,I,ht.subset he,hf.restrict he.sub,?_,?_,?_,hI.small ht⟩
  · exact ⟨ht.cover_side q hz hf.symm hs.symm hI hi,ht.cover_side q hz hf hs hI hi⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hx).2
  · exact fun X hx => ⟨(hI.1 X hx).2,(Nat.cast_le.mpr (card_le_card
      (hI.1 X hx).1)).trans ht.label_cap⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.bi_cover (ht : Traffic P n Z F) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Palette P X Y n b) (hs : PairDense P X Y n b 256) :
    ∃ E ⊆ P, ∃ m I, BiCovered E X Y n b Z F m I := by
  obtain ⟨m,E,hE,he,hd⟩ := ht.bi_get_cluster hf q hz hs
  obtain ⟨A,ha,I,hI⟩ := he.bi_cover q hz (hf.restrict hE) hd
  exact ⟨A,ha.trans hE,m,I,hI⟩


end Erdos89.Spatial
end

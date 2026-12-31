import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorCore
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorPalette
import Conjectures.Erdos.P89.LargeOrders

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, and the Goldbach port for 4.36.0.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Choose reference lengths only among pairs with endpoints of opposite colours.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E : Finset ℂ} {C Z w H M : ℝ}

open FinitePlace Erdos89.Lattice

variable {F : StableField}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I : Finset ι} {m : ℕ} {t : ℝ}

variable {s : Segment} {D : Finset Segment} {d : ℝ} {k l : ℕ}

variable {j : Piece}

variable {C₀ F₀ : ℝ} {cap : ℕ}

variable {ρ : Type*} [DecidableEq ρ] {f : Segment → ρ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pairMiss (c : Scale.CrossData P) (C C₀ Z F₀ : ℝ) (cap : ℕ) :=
  √(c.bill * comparisonCost P C C₀ Z F₀ cap)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Frame.bi_refer (c : Scale.CrossData P) (a : Frame U axes ps I k l M Z H t d j) (tr : Traffic P U C H M Z)
    (hw : H ≤ √(P.card:ℝ)*F₀^50) (hL : Spatial.LowOn U P.card F₀ C₀) (cap : ℕ) :
    let D := c.pick (fromGroup j U cap axes ps I k M Z t)
    ∃ B ⊆ D, (B.card:ℝ) ≤ pairMiss c C C₀ Z F₀ cap ∧
      PerLength (D \ B) (allocation axes ps I) (listBound t Z) := by
  intro D
  have hd : D ⊆ j.rest.offDiag := inter_subset_left.trans (filter_subset ..)
  have hu := hd.trans (offDiag_mono a.piece.sub)
  have hD : D ⊆ c.edges := inter_subset_right
  let p := Chosen P U j M Z
  have hskip : ((failures D lengthOf p).card:ℝ) ≤ comparisonCost P C C₀ Z F₀ cap := by
    have ht : failures D lengthOf p ⊆ comparisons D lengthOf := filter_subset ..
    refine a.piece.skipped tr (ht.trans (comparisons_mono hu _)) ?_ hw hL ?_
      (fun _ hz => (mem_filter.mp hz).2)
    · intro z hz
      obtain ⟨h1,h2,_⟩ := mem_comparisons.mp (ht hz)
      exact ⟨(mem_filter.mp (mem_inter.mp h1).1).2.1,(mem_filter.mp (mem_inter.mp h2).1).2.1⟩
    · exact fun _ hz => (mem_filter.mp (mem_inter.mp (mem_comparisons.mp (ht hz)).1).1).2.2.1
  obtain ⟨r,B,hB,hc,hr⟩ := references D lengthOf p (Cross661.lengths c.A c.B)
    (fun _ hs => Spatial.mixed_lengths (X:=c.A) (Y:=c.B) (hD hs))
  have hcount : ((Cross661.lengths c.A c.B).card:ℝ) ≤ c.bill := by
    apply Nat.cast_le.mpr
    unfold Scale.CrossData.bill Cross661.count
    omega
  refine ⟨B,hB,le_sqrt_of_sq_le (hc.trans
    (mul_le_mul hcount hskip (Nat.cast_nonneg _) (Nat.cast_nonneg _))),?_⟩
  intro S hs x hx
  rcases S.eq_empty_or_nonempty with he|⟨s,he⟩
  · simpa [he] using listBound_nn a.quotas.zp.le t
  have hr' : r x ∈ D := by
    rw [← hx s he]
    exact (mem_comparisons.mp (hr s (mem_sdiff.mp (hs he)).1 (mem_sdiff.mp (hs he)).2).1).1
  have hq := (mem_filter.mp (mem_inter.mp hr').1).2.2.2
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (a.list_count hq)
  refine image_subset_iff.mpr fun z hz => ?_
  obtain ⟨hz',hn⟩ := mem_sdiff.mp (hs hz)
  obtain ⟨hh,ho⟩ := hr z hz' hn
  rw [hx z hz] at hh ho
  obtain ⟨o,ho⟩ := ho
  exact a.in_list ho (comparisons_mono hd _ hh) hq (mem_filter.mp (mem_inter.mp hz').1).2.2.2

def pairLine (c : Scale.CrossData P) (cap : ℕ) :=
  (P.card:ℝ) + (192*(P.card:ℝ)^2/cap + (2*(c.bill:ℝ)+2)*(P.card*(cap:ℝ)))

theorem bi_lineBad (c : Scale.CrossData P) (hu : U ⊆ P) (hn : 0 < cap) :
    ((lineBad U cap).card:ℝ) ≤ pairLine c cap := by
  unfold pairLine
  rcases U.eq_empty_or_nonempty with he|he
  · simp only [lineBad,he,diag_empty,offDiag_empty,filter_empty,union_empty,card_empty,Nat.cast_zero]
    positivity
  have hp := card_pos.mpr (he.mono hu)
  have h₀ := c.countP
  have h₁ := c.balance
  have ha : c.A.Nonempty := card_pos.mp (by omega)
  have hb : c.B.Nonempty := card_pos.mp (by omega)
  have hh : Spatial.Palette U c.A c.B 0 0 :=
    ⟨hu.trans (le_of_eq c.whole),ha,hb,c.disjoint,by simp⟩
  have hcost : (Spatial.colourCost c.A c.B:ℝ) ≤ c.bill := by
    apply Nat.cast_le.mpr
    unfold Spatial.colourCost Scale.CrossData.bill
    omega
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [diag_card,Nat.cast_add]
  have hc := card_le_card hu
  refine add_le_add (Nat.cast_le.mpr hc) ((hh.line_saving hn).trans ?_)
  gcongr

def pairSection (c : Scale.CrossData P) (C C₀ Z F₀ t : ℝ) (cap : ℕ) :=
  pairLine c cap + t*(6*(P.card:ℝ)^2/Z) + pairMiss c C C₀ Z F₀ (8*cap)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Frame.bi_bad_pairs (c : Scale.CrossData P) (a : Frame U axes ps I k l M Z H t d j)
    (hc : 0 < cap) (hD : D ⊆ j.sideA ×ˢ j.rest)
    (h' : ∀ s ∈ D, s ∉ fromGroup j U (8*cap) axes ps I k M Z t) :
    (D.card:ℝ) ≤ pairLine c cap + t*(6*(P.card:ℝ)^2/Z) := by
  have he : D ⊆ j.rest ×ˢ j.rest := hD.trans (product_subset_product a.piece.side (Subset.refl _))
  refine card_or (fun s => s ∈ lineBad U cap) (fun s => ¬ Quiet axes ps I k M Z t j.used s)
    ?_ ?_ ?_
  · intro s hs
    by_cases h : s ∈ lineBad U cap
    · exact .inl h
    right; intro hq
    have hr : s ∈ j.rest.offDiag := by
      rw [← product_sdiff_diag]
      refine mem_sdiff.mpr ⟨he hs,fun hx => h (mem_union_left _ ?_)⟩
      exact mem_diag.mpr ⟨a.piece.sub (mem_diag.mp hx).1,(mem_diag.mp hx).2⟩
    have hl : LineCap U (8*cap) s := Classical.byContradiction fun hn =>
      h (mem_union_right _ (mem_filter.mpr ⟨offDiag_mono a.piece.sub hr,hn⟩))
    exact h' _ hs (mem_filter.mpr ⟨hr,mem_product.mp (hD hs),hl,hq⟩)
  · exact fun _ _ h => (Nat.cast_le.mpr (card_le_card (fun _ hs => h _ hs))).trans
      (bi_lineBad c a.sub hc)
  · intro A ha hh
    have := a.quotas.zp
    exact (a.quotas.exclude (a.piece.sub.trans a.sub) a.places a.piece.done.active
      (ha.trans he) hh).trans (mul_le_mul_of_nonneg_right a.used (by positivity))


set_option maxHeartbeats 600000 in
theorem Frame.bi_patterns (c : Scale.CrossData P)
    (a : Frame U axes ps I k l M Z H t d j) (tr : Traffic P U C H M Z)
    (hw : H ≤ √(P.card:ℝ)*F₀^50) (hL : Spatial.LowOn U P.card F₀ C₀) (hc : 0 < cap) :
    ∃ G ⊆ U.offDiag, ((c.pick (j.sideA ×ˢ j.rest) \ G).card:ℝ) ≤ pairSection c C C₀ Z F₀ t cap ∧
      PerLength G (allocation axes ps I) (listBound t Z) := by
  let D := fromGroup j U (8*cap) axes ps I k M Z t
  obtain ⟨B,_,hb,hg⟩ := a.bi_refer c tr hw hL (8*cap)
  have hh : D ⊆ U.offDiag := (filter_subset ..).trans (offDiag_mono a.piece.sub)
  refine ⟨_,sdiff_subset.trans ((c.pick_sub D).trans hh),?_,hg⟩
  have hsub : (c.pick (j.sideA ×ˢ j.rest) \ (c.pick D \ B)) ⊆ ((j.sideA ×ˢ j.rest) \ D) ∪ B := by
    intro s hs
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hs
    obtain ⟨hs,he⟩ := mem_inter.mp hs
    by_cases h : s ∈ B
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hs,fun h' => hn (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h',he⟩,h⟩)⟩)
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le ..))).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (a.bi_bad_pairs c hc sdiff_subset (fun _ h => (mem_sdiff.mp h).2)) hb

theorem invert_edges (c : Scale.CrossData P) (o : Bool) (hs : s ∈ c.edges) :
    invert o s ∈ c.edges := by
  cases o
  · exact hs
  · rcases mem_union.mp hs with h|h
    · exact mem_union_right _ (mem_product.mpr ⟨(mem_product.mp h).2,(mem_product.mp h).1⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨(mem_product.mp h).2,(mem_product.mp h).1⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_join_pieces (c : Scale.CrossData P) {L : Finset Piece} {X B : ℝ}
    (h : Sections U E axes ps I m l M Z H L)
    (hf : ∀ o s, f (invert o s) = f s)
    (hh : ∀ j ∈ L, ∃ G ⊆ U.offDiag, ((c.pick (j.sideA ×ˢ j.rest) \ G).card:ℝ) ≤ B ∧
      PerLength G f X) :
    ∃ D ⊆ U.offDiag, ((c.pick (E ×ˢ E) \ D).card:ℝ) ≤ (L.card*2)*B ∧
      PerLength D f ((L.card*2)*X) := by
  choose! G hg hb hf' using hh
  let K := L ×ˢ (univ : Finset Bool)
  let D := K.biUnion fun a => (G a.1).image (invert a.2)
  have hc : (K.card:ℝ) = L.card*2 := by simp [K]
  refine ⟨D,?_,?_,?_⟩
  · intro s hs
    obtain ⟨⟨j,o⟩,hj,hh⟩ := mem_biUnion.mp hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    exact invert_off o (hg j (mem_product.mp hj).1 hz)
  · let q := fun s (a : Piece × Bool) =>
      s ∈ (c.pick (a.1.sideA ×ˢ a.1.rest) \ G a.1).image (invert a.2)
    rw [← hc]
    refine by_options q ?_ ?_
    · intro s hs
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hs
      obtain ⟨hm,hsw⟩ := mem_inter.mp hm
      obtain ⟨j,hj,he⟩ := h.cover _ (mem_product.mp hm).1 _ (mem_product.mp hm).2
      have h' : ∃ o, invert o s ∈ j.sideA ×ˢ j.rest := by
        rcases he with he|he
        · exact ⟨false,mem_product.mpr he⟩
        · exact ⟨true,mem_product.mpr he⟩
      obtain ⟨o,ho⟩ := h'
      have hm' : (j,o) ∈ K := mem_product.mpr ⟨hj,mem_univ _⟩
      exact ⟨(j,o),hm',mem_image.mpr ⟨_,mem_sdiff.mpr ⟨mem_inter.mpr ⟨ho,invert_edges c o hsw⟩,fun h' =>
        hn (mem_biUnion.mpr ⟨_,hm',mem_image.mpr ⟨_,h',invert_twice o s⟩⟩)⟩,invert_twice o s⟩⟩
    · exact fun a ha _ _ h' =>
        (Nat.cast_le.mpr ((card_le_card (fun _ h => h' _ h)).trans card_image_le)).trans
          (hb a.1 (mem_product.mp ha).1)
  · rw [← hc]
    exact PerLength.family (G:=fun a => (G a.1).image (invert a.2))
      (fun a ha => (hf' a.1 (mem_product.mp ha).1).flip _ (hf _)) (fun _ hs => mem_biUnion.mp hs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pairSection_nn (c : Scale.CrossData P) (tr : Traffic P U C H M Z) (ht : 0 ≤ t) (C₀ F₀ : ℝ) (cap : ℕ) :
    0 ≤ pairSection c C C₀ Z F₀ t cap := by
  have hz := tr.zp
  unfold pairSection pairLine pairMiss
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Sections.bi_patterns (c : Scale.CrossData P) {L : Finset Piece} (h : Sections U U axes ps I (2*k) l M Z H L)
    (hnum : L.card ≤ l+1) (hi : Integral U axes ps I)
    (a : Quotas k t d Z) (hd : Multiplicity I (fun i => prime (ps i)) d)
    (hl : (l:ℝ) ≤ t) (tr : Traffic P U C H M Z)
    (hw : H ≤ √(P.card:ℝ)*F₀^50) (hL : Spatial.LowOn U P.card F₀ C₀) (hc : 0 < cap) :
    ∃ D ⊆ U.offDiag, ((c.pick (U ×ˢ U) \ D).card:ℝ) ≤ 4*t*pairSection c C C₀ Z F₀ t cap ∧
      PerLength D (allocation axes ps I) (4*t*listBound t Z) := by
  have hh (j) (hj : j ∈ L) : Frame U axes ps I k l M Z H t d j :=
    ⟨a,hd,tr.sub,hi,h.valid j hj,hl⟩
  obtain ⟨D,hD,hb,hf⟩ := bi_join_pieces c h (invert_order axes ps I)
    (fun j hj => (hh j hj).bi_patterns c tr hw hL hc)
  have hh : (L.card:ℝ)*2 ≤ 4*t := by
    have hv : (L.card:ℝ) ≤ (l:ℝ)+1 := by exact_mod_cast hnum
    linarith [a.t1]
  exact ⟨D,hD,hb.trans (mul_le_mul_of_nonneg_right hh (pairSection_nn c tr a.tp.le _ _ _)),
    hf.weaken (mul_le_mul_of_nonneg_right hh (listBound_nn a.zp.le _))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_large_orders (c : Scale.CrossData P) {J₀ : ℝ} (hw : Windows (2*k) P.card Z w H M)
    (h : Normalized P U I ps axes J₀) (hs : w^100 ≤ J₀)
    (hp : ∀ i ∈ I, w^100 ≤ (prime (ps i):ℝ)) (hk : M ≤ (w^100)^(2^l))
    (a : Quotas k t d Z) (hd : Multiplicity I (fun i => prime (ps i)) d)
    (hl : (l:ℝ) ≤ t) (tr : Traffic P U C H M Z)
    (hh : H ≤ √(P.card:ℝ)*F₀^50) (hL : Spatial.LowOn U P.card F₀ C₀) (hc : 0 < cap) :
    ∃ D ⊆ U.offDiag, ((c.pick (U ×ˢ U) \ D).card:ℝ) ≤ 4*t*pairSection c C C₀ Z F₀ t cap ∧
      PerLength D (allocation axes ps I) (4*t*listBound t Z) := by
  obtain ⟨_,_,hnum,hsec,_⟩ := large_classes hw h hs hp hk
  exact hsec.bi_patterns c hnum h.bounded a hd hl tr hh hL hc
end Erdos89.Classes

end

import Mathlib
import Conjectures.Erdos.P89.LevelLists
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorCore

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Based on Conjectures.Erdos.P89.LevelLists.
Count differences inside one color via common neighbors. A second count
uses the first bound and the known cross vectors for all differences.
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
open NumberField IsDedekindDomain

variable {P U V W : Finset ℂ} {D E : Finset Segment} {x y z : ℂ}
    {B M u v d L₁ L₂ L₃ : ℝ} {ι : Type} [DecidableEq ι] {I O T₀ : Finset ι}
    {F : StableField} {b : Bool} {X : Axis P F b} {ps : ι → Place F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cross_vectors (co : Scale.CrossData P) (h : Covers X ps T₀) (hi : T₀ ⊆ I ∪ O) (hd : D ⊆ P.offDiag)
    (hrect : D ⊆ co.edges)
    (h₁ : ((D.image (Classes.valuations X ps I)).card:ℝ) ≤ u)
    (h₂ : Classes.PerLength D (Classes.valuations X ps O) v)
    (h₃ : ((D.image (archVector X)).card:ℝ) ≤ d) :
    ((D.image vec).card:ℝ) ≤ (Cross661.count co.A co.B : ℝ) * (v*(u*(d*unitLimit F))) := by
  have hu := (Nat.cast_nonneg _).trans h₁
  have hd' := (Nat.cast_nonneg _).trans h₃
  have hv := (Nat.cast_nonneg _).trans (h₂ ∅ (empty_subset _) 0 (by simp))
  have hL : ((D.image lengthOf).card:ℝ) ≤ (Cross661.count co.A co.B : ℝ) := by
    apply Nat.cast_le.mpr
    unfold Cross661.count
    apply card_le_card
    intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    rcases mem_union.mp (hrect hp) with ha | hb
    · exact Cross661.mem_lengths.mpr ⟨_, (mem_product.mp ha).1, _, (mem_product.mp ha).2, rfl⟩
    exact Cross661.mem_lengths.mpr ⟨_, (mem_product.mp hb).2, _, (mem_product.mp hb).1,
      dist_comm _ _⟩
  have hh := unitLimit_pos F
  apply Spatial.image_by _ hL (by positivity)
  intro B hb he
  have hB : ((B.image (Classes.valuations X ps O)).card:ℝ) ≤ v := by
    obtain rfl|⟨s,hs⟩ := eq_empty_or_nonempty B
    · simp [hv]
    exact h₂ B hb _ (fun p hp => he p hp s hs)
  apply Spatial.image_by _ hB (by positivity)
  intro C hc hco
  have hC := (Nat.cast_le.mpr (card_le_card (image_subset_image (hc.trans hb)))).trans h₁
  apply Spatial.image_by _ hC (by positivity)
  intro E he hei
  have hE := (Nat.cast_le.mpr (card_le_card (image_subset_image (he.trans (hc.trans hb))))).trans h₃
  apply Spatial.image_by _ hE hh.le
  intro W hw hw'
  apply vector_count h (hw.trans (he.trans (hc.trans (hb.trans hd)))) _ hw'
  intro s hs p hp i hi'
  rcases mem_union.mp (hi hi') with hm|hm
  · exact congrFun (hei _ (hw hs) _ (hw hp)) ⟨i,hm⟩
  exact congrFun (hco _ (he (hw hs)) _ (he (hw hp))) ⟨i,hm⟩

namespace CrossNeighbors

theorem opposite (co : Scale.CrossData P) (hy : y ∈ P) :
    ∃ T ⊆ P, (T.card : ℝ) = (P.card : ℝ)/2 ∧ ∀ z ∈ T, (y,z) ∈ co.edges := by
  rw [co.whole] at hy
  rcases mem_union.mp hy with hy | hy
  · refine ⟨co.B, co.subB, ?_, fun _ hz => mem_union_left _ (mem_product.mpr ⟨hy, hz⟩)⟩
    rw [co.countP, co.balance, Nat.cast_add]
    ring
  · refine ⟨co.A, co.subA, ?_, fun _ hz => mem_union_right _ (mem_product.mpr ⟨hy, hz⟩)⟩
    rw [co.countP, co.balance, Nat.cast_add]
    ring

theorem same_color (co : Scale.CrossData P) (hx : x ∈ P) (hxy : (x,y) ∉ co.edges)
    (hyz : (y,z) ∈ co.edges) : (x,z) ∈ co.edges := by
  rw [co.whole] at hx
  rcases mem_union.mp hx with hx | hx
  · rcases mem_union.mp hyz with h | h
    · exact mem_union_left _ (mem_product.mpr ⟨hx, (mem_product.mp h).2⟩)
    exact (hxy (mem_union_left _ (mem_product.mpr ⟨hx, (mem_product.mp h).1⟩))).elim
  · rcases mem_union.mp hyz with h | h
    · exact (hxy (mem_union_right _ (mem_product.mpr ⟨hx, (mem_product.mp h).1⟩))).elim
    exact mem_union_right _ (mem_product.mpr ⟨hx, (mem_product.mp h).2⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem overlap (co : Scale.CrossData P) (hy : y ∈ P)
    (hx' : freq (co.edges \ D) Prod.fst x ≤ (P.card : ℝ)/8)
    (hy' : freq (co.edges \ D) Prod.fst y ≤ (P.card : ℝ)/8) :
    ∃ W ⊆ P, (P.card : ℝ)/4 ≤ W.card ∧
      ∀ z ∈ W, (y,z) ∈ co.edges ∧ (y,z) ∈ D ∧ ((x,z) ∈ co.edges → (x,z) ∈ D) := by
  obtain ⟨T, hT, hTn, ht⟩ := opposite co hy
  let R := co.edges \ D
  let W := T.filter fun z => (x,z) ∉ R ∧ (y,z) ∉ R
  have hw : W ⊆ T := filter_subset ..
  have bound (p : ℂ) (hp : freq R Prod.fst p ≤ (P.card : ℝ)/8)
      (A : Finset ℂ) (_ : A ⊆ T \ W) (h : ∀ z ∈ A, (p,z) ∈ R) :
      (A.card : ℝ) ≤ (P.card : ℝ)/8 := by
    apply le_trans _ hp
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z => (p,z))
    · exact fun z hz => mem_filter.mpr ⟨h _ hz, rfl⟩
    · exact fun _ _ _ _ he => congrArg Prod.snd he
  have he : ((T \ W).card : ℝ) ≤ (P.card : ℝ)/8 + (P.card : ℝ)/8 := by
    apply Classes.card_or (fun z => (x,z) ∈ R) (fun z => (y,z) ∈ R) _ (bound x hx') (bound y hy')
    intro z hz
    obtain ⟨hz, hn⟩ := mem_sdiff.mp hz
    by_contra! h
    exact hn (mem_filter.mpr ⟨hz, h⟩)
  refine ⟨W, hw.trans hT, ?_, ?_⟩
  · have hm := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card hw)
    rw [Nat.cast_add] at hm
    linarith only [hm, he, hTn]
  intro z hz
  obtain ⟨hz, hx, hy⟩ := mem_filter.mp hz
  exact ⟨ht _ hz, of_not_not fun h => hy (mem_sdiff.mpr ⟨ht _ hz, h⟩),
    fun he => of_not_not fun h => hx (mem_sdiff.mpr ⟨he, h⟩)⟩

theorem representations {S T : Finset ℂ}
    (h : ∀ z ∈ W, z-x ∈ S ∧ z-y ∈ T) :
    (W.card : ℝ) ≤ freq (S ×ˢ T) vec (x-y) := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z => (z-x,z-y))
  · intro z hz
    exact mem_filter.mpr ⟨mem_product.mpr (h _ hz), by simp [vec]⟩
  · exact fun _ _ _ _ he => sub_left_inj.mp (congrArg Prod.fst he)

def inside (co : Scale.CrossData P) (V : Finset ℂ) :=
  ((V ×ˢ V) \ co.edges).image vec

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem inside_bound (co : Scale.CrossData P) (hv : V ⊆ P)
    (h : ∀ x ∈ V, freq (co.edges \ D) Prod.fst x ≤ (P.card : ℝ)/8) :
    ((inside co V).card : ℝ) * P.card ≤ 4 * ((D.image vec).card : ℝ)^2 := by
  let S := D.image vec
  have hf (w) (hw : w ∈ inside co V) : (P.card : ℝ)/4 ≤ freq (S ×ˢ S) vec w := by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hw
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hs
    obtain ⟨hx, hy⟩ := mem_product.mp hs
    obtain ⟨W, _, hW, hh⟩ := overlap co (hv hy) (h _ hx) (h _ hy)
    apply hW.trans
    apply representations (x := s.2) (y := s.1)
    intro z hz
    obtain ⟨h₁', h₁, h₂⟩ := hh z hz
    exact ⟨mem_image_of_mem vec h₁,
      mem_image_of_mem vec (h₂ (same_color co (hv hx) hn h₁'))⟩
  have he := labels_lower hf
  rw [card_product, Nat.cast_mul] at he
  unfold S at he
  linarith only [he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem all_bound (co : Scale.CrossData P) (hv : V ⊆ P)
    (h : ∀ x ∈ V, freq (co.edges \ D) Prod.fst x ≤ (P.card : ℝ)/8)
    (hdrop : ((P \ V).card : ℝ) ≤ (P.card : ℝ)/8) :
    ((V - V).card : ℝ) * P.card ≤
      8 * (((D.image vec).card : ℝ) + (inside co V).card) * (D.image vec).card := by
  let S := D.image vec
  let H := inside co V
  have hf (w) (hw : w ∈ V - V) : (P.card : ℝ)/8 ≤ freq ((S ∪ H) ×ˢ S) vec w := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hw
    obtain ⟨W, hW, hWn, hh⟩ := overlap co (hv hy) (h _ hx) (h _ hy)
    have hn : (P.card : ℝ)/8 ≤ (W ∩ V).card := by
      have hl := (Nat.cast_le (α := ℝ)).mpr
        (card_le_card (sdiff_subset_sdiff hW (Subset.refl V)))
      have ht := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_inter W V)
      rw [Nat.cast_add] at ht
      linarith only [hWn, ht, hl, hdrop]
    apply hn.trans
    apply representations
    intro z hz
    obtain ⟨hwz, hvz⟩ := mem_inter.mp hz
    obtain ⟨_, h₁, h₂⟩ := hh z hwz
    refine ⟨?_, mem_image_of_mem vec h₁⟩
    by_cases he : (x,z) ∈ co.edges
    · exact mem_union_left _ (mem_image_of_mem vec (h₂ he))
    have hpair : (x,z) ∈ (V ×ˢ V) \ co.edges :=
      mem_sdiff.mpr ⟨mem_product.mpr ⟨hx, hvz⟩, he⟩
    exact mem_union_right _ (mem_image_of_mem vec hpair)
  have he := labels_lower hf
  rw [card_product, Nat.cast_mul] at he
  have hu := (Nat.cast_le (α := ℝ)).mpr (card_union_le S H)
  rw [Nat.cast_add] at hu
  change _ ≤ 8 * ((S.card : ℝ) + H.card) * S.card
  linarith only [he, mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) S.card)]

theorem vector_lower (co : Scale.CrossData P) (hv : V ⊆ P) (hne : V.Nonempty)
    (h : ∀ x ∈ V, freq (co.edges \ D) Prod.fst x ≤ (P.card : ℝ)/8) :
    (P.card : ℝ)/4 ≤ (D.image vec).card := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨W, _, hw, hh⟩ := overlap co (hv hx) (h _ hx) (h _ hx)
  apply hw.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z => z-x)
  · exact fun z hz => mem_image_of_mem vec (hh z hz).2.1
  · exact fun _ _ _ _ e => sub_left_inj.mp e

end CrossNeighbors

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem cross_neighbor_subset (co : Scale.CrossData P) (D : Finset Segment) :
    ∃ V ⊆ P, ((P \ V).card : ℝ) * P.card ≤ 64 * ((co.edges \ D).card : ℝ) ∧
      ((V - V).card : ℝ) * (P.card : ℝ)^2 ≤ 64 * ((D.image vec).card : ℝ)^3 := by
  let R := co.edges \ D
  by_cases hg : (P.card : ℝ)^2 ≤ 64 * (R.card : ℝ)
  · refine ⟨∅, empty_subset _, ?_, ?_⟩
    · rw [sdiff_empty, ← sq]
      exact hg
    · simp <;> positivity
  have hp : 0 < (P.card : ℝ) := by
    by_contra! h
    apply hg
    rw [le_antisymm h (Nat.cast_nonneg _), zero_pow (by norm_num : 2 ≠ 0)]
    positivity
  let V := P.filter fun x => freq R Prod.fst x ≤ (P.card : ℝ)/8
  have hv : V ⊆ P := filter_subset ..
  have h (x) (hx : x ∈ V) : freq (co.edges \ D) Prod.fst x ≤ (P.card : ℝ)/8 :=
    (mem_filter.mp hx).2
  have hb (x) (hx : x ∈ P \ V) : (P.card : ℝ)/8 ≤ freq R Prod.fst x :=
    le_of_not_ge fun h' => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h'⟩)
  have hl : ((P \ V).card : ℝ) * P.card ≤ 8 * (R.card : ℝ) := by
    linarith only [labels_lower hb]
  have hdrop : ((P \ V).card : ℝ) ≤ (P.card : ℝ)/8 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hl, not_le.mp hg]
  have hne : V.Nonempty := by
    have ht := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card hv)
    rw [Nat.cast_add] at ht
    exact card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by linarith only [ht, hp, hdrop]))
  have h₁ := CrossNeighbors.inside_bound co hv h
  have h₂ := CrossNeighbors.all_bound co hv h hdrop
  have h₃ := CrossNeighbors.vector_lower co hv hne h
  refine ⟨V, hv, hl.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  · linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) (D.image vec).card),
      mul_le_mul_of_nonneg_right h₂ hp.le,
      mul_le_mul_of_nonneg_right h₃ (sq_nonneg ((D.image vec).card : ℝ))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem cross_doubling_step (co : Scale.CrossData P) (h : Covers X ps T₀) (hi : T₀ ⊆ I ∪ O)
    (hl : Lists X ps I D B) (hB : 1 ≤ B) (h₁ : ((co.edges \ D).card:ℝ) ≤ L₁)
    (hs : Small.MostlyFixed X ps I P.offDiag L₂ d) (hM : 1 ≤ M) (hi' : (I.card:ℝ) ≤ M)
    (ho : Classes.PerLength E (Classes.valuations X ps O) v)
    (he : E ⊆ P.offDiag) (h₃ : ((co.edges \ E).card:ℝ) ≤ L₃) :
    ∃ V ⊆ P, ((P \ V).card:ℝ)*P.card ≤ 64*(L₃+(L₁+L₂)) ∧
      ((V - V).card:ℝ)*(P.card:ℝ)^2 ≤
        64*((Cross661.count co.A co.B:ℝ) * (v*(Small.patternLimit M d B *
          (B^(Module.finrank ℚ F.K)*unitLimit F))))^3 := by
  obtain ⟨W,hw,h₂,hcount⟩ := hs.patterns hB hM hi' hl.finite
  let A := (co.edges ∩ E) ∩ (D ∩ W)
  have hA : A ⊆ E := inter_subset_left.trans inter_subset_right
  have hΩ : A ⊆ co.edges := inter_subset_left.trans inter_subset_left
  have hD : A ⊆ D ∩ W := inter_subset_right
  have h₃' : ((co.edges \ (co.edges ∩ E)).card : ℝ) ≤ L₃ := by
    rwa [sdiff_inter_self_left]
  have hm := loss_inter h₃' inter_subset_left (loss_inter h₁ hl.off h₂)
  have ha := cross_vectors co h hi (hA.trans he) hΩ
    ((Nat.cast_le.mpr (card_le_card (image_subset_image hD))).trans hcount)
    (ho.sub hA) (hl.sub (hD.trans inter_subset_left)).arch
  obtain ⟨V,hv,h₁,h₂⟩ := cross_neighbor_subset co A
  exact ⟨V,hv,h₁.trans (mul_le_mul_of_nonneg_left hm (by norm_num)),
    h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ha _) (by norm_num))⟩

end Erdos89.Levels
end

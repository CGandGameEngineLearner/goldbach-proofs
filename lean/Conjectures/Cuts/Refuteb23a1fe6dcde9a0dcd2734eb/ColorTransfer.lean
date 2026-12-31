import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorSupport

/- SPDX-License-Identifier: Apache-2.0
Adapted for the bipartite problem from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Each monochromatic pair violating the larger threshold has many witnesses
of an opposite-colour violation at the smaller threshold.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale

variable {P U V : Finset ℂ} {R F : Finset Segment}

set_option maxHeartbeats 2000000 in
theorem viaMiddle (hr : R ⊆ P ×ˢ P)
    (hh : ∀ p ∈ R, ∀ z ∈ V, (p.1,z) ∈ F ∨ (z,p.2) ∈ F) :
    R.card * V.card ≤ 2 * F.card * P.card := by
  let f : Segment × ℂ → Segment × ℂ := fun a => ((a.1.1,a.2),a.1.2)
  let g : Segment × ℂ → Segment × ℂ := fun a => ((a.2,a.1.2),a.1.1)
  have hs : R ×ˢ V ⊆ (F ×ˢ P).image f ∪ (F ×ˢ P).image g := by
    rintro ⟨⟨x,y⟩,z⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp (hr (mem_product.mp h).1)
    rcases hh _ (mem_product.mp h).1 z (mem_product.mp h).2 with ha | hb
    · exact mem_union_left _ (mem_image.mpr ⟨((x,z),y),mem_product.mpr ⟨ha,hy⟩,rfl⟩)
    exact mem_union_right _ (mem_image.mpr ⟨((z,y),x),mem_product.mpr ⟨hb,hx⟩,rfl⟩)
  have he := ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add card_image_le card_image_le)
  rw [card_product,card_product] at he
  rw [mul_assoc,two_mul]
  exact he

namespace CrossData
variable (c : CrossData P)

set_option maxHeartbeats 2000000 in
theorem viaOpposite {S : Finset ℂ} (hs : S ⊆ P) (hr : R ⊆ S ×ˢ S)
    (hu : U ⊆ S) (hv : V ⊆ S) (ha : U ×ˢ V ⊆ c.edges) (hb : V ×ˢ U ⊆ c.edges)
    (hp : 0 < P.card) (hv' : P.card ≤ 4 * V.card)
    (hh : ∀ p ∈ R, ∀ z ∈ S, (p.1,z) ∈ F ∨ (z,p.2) ∈ F) :
    (R ∩ (U ×ˢ U)).card ≤ 8 * (c.pick F).card := by
  have hh' : ∀ p ∈ R ∩ (U ×ˢ U), ∀ z ∈ V,
      (p.1,z) ∈ c.pick F ∨ (z,p.2) ∈ c.pick F := by
    intro p hp z hz
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp h₂
    rcases hh p h₁ z (hv hz) with hl | hr
    · exact Or.inl (mem_inter.mpr ⟨hl,ha (mem_product.mpr ⟨hx,hz⟩)⟩)
    exact Or.inr (mem_inter.mpr ⟨hr,hb (mem_product.mpr ⟨hz,hy⟩)⟩)
  have he := viaMiddle (inter_subset_left.trans
    (hr.trans (product_subset_product hs hs))) hh'
  apply Nat.le_of_mul_le_mul_right _ hp
  apply (Nat.mul_le_mul_left _ hv').trans
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left 4 he).trans_eq (by ring)

set_option maxHeartbeats 2000000 in
theorem transfer (hs : U ⊆ P) (hr : R ⊆ U ×ˢ U)
    (hp : 0 < P.card) (hu : 3 * P.card ≤ 4 * U.card)
    (hsub : R ⊆ F) (hh : ∀ p ∈ R, ∀ z ∈ U, (p.1,z) ∈ F ∨ (z,p.2) ∈ F) :
    R.card ≤ 17 * (c.pick F).card := by
  obtain ⟨ha,hb⟩ := c.quarters hs hu
  have h₁ := c.viaOpposite hs hr inter_subset_left inter_subset_left
    (c.ab U) (c.ba U) hp hb hh
  have h₂ := c.viaOpposite hs hr inter_subset_left inter_subset_left
    (c.ba U) (c.ab U) hp ha hh
  have h₃ := card_le_card (c.pick_mono hsub)
  have h₄ := c.split_pairs hs hr
  omega

theorem swap {p : Segment} (hp : p.swap ∈ c.edges) : p ∈ c.edges := by
  rcases mem_union.mp hp with h | h
  · exact mem_union_right _ (mem_product.mpr ⟨(mem_product.mp h).2,(mem_product.mp h).1⟩)
  exact mem_union_left _ (mem_product.mpr ⟨(mem_product.mp h).2,(mem_product.mp h).1⟩)

theorem exception_card (R F : Finset Segment) :
    (c.pick ((R ∪ F) ∪ (R ∪ F).image Prod.swap)).card ≤
      R.card + (c.pick F).card + (R.card + (c.pick F).card) := by
  let S := R ∪ c.pick F
  have hm : ∀ p ∈ R ∪ F, p ∈ c.edges → p ∈ S := by
    intro p h hp
    rcases mem_union.mp h with ha | hb
    · exact mem_union_left _ ha
    exact mem_union_right _ (mem_inter.mpr ⟨hb,hp⟩)
  have hs : c.pick ((R ∪ F) ∪ (R ∪ F).image Prod.swap) ⊆ S ∪ S.image Prod.swap := by
    intro p hp
    obtain ⟨hu,he⟩ := mem_inter.mp hp
    rcases mem_union.mp hu with ha | hb
    · exact mem_union_left _ (hm _ ha he)
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    exact mem_union_right _ (mem_image.mpr ⟨q,hm _ hq (c.swap he),rfl⟩)
  exact ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le _ _) (card_image_le.trans (card_union_le _ _)))

theorem pick_bound {f : Segment → Prop} [DecidablePred f] (U : Finset ℂ)
    (E : Finset Segment) :
    (c.pick ((U ×ˢ U).filter f)).card ≤ U.card + (c.pick E).card +
      (c.pick ((U.offDiag \ E).filter f)).card := by
  have h : c.pick ((U ×ˢ U).filter f) ⊆ (U.diag ∪ c.pick E) ∪
      c.pick ((U.offDiag \ E).filter f) := by
    intro p hp
    obtain ⟨hh,he⟩ := mem_inter.mp hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hh
    rw [← diag_union_offDiag] at ha
    by_cases hm : p ∈ E
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hm,he⟩))
    rcases mem_union.mp ha with hg | hg
    · exact mem_union_left _ (mem_union_left _ hg)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg,hm⟩,hb⟩,he⟩)
  have he := ((card_le_card h).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  rw [diag_card] at he
  exact he

end CrossData
end Erdos89.Scale

namespace Erdos89.Cells
open Scale
variable {ι κ : Type*} [DecidableEq ι] {d : Cells ι κ} {P : Finset ℂ} {H T t : ℝ}

set_option maxHeartbeats 2000000 in
theorem unequalStep (ht : 1 ≤ t) (hT : t^16 ≤ T)
    {p : Segment} (hh : d.Unequal P H T p) (z : ℂ) :
    d.Unequal P H t (p.1,z) ∨ d.Unequal P H t (z,p.2) := by
  have ht' : 0 ≤ t := by linarith
  have h₁ : t^5*t^8 ≤ T^5 := by
    rw [← pow_add]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hT 5)
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht (by decide)
  have h₂ : t^8*t^8 ≤ T^8 := by
    rw [← pow_add]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hT 8)
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht (by decide)
  by_cases ha : t^8 * d.sizeX (d.X z) < d.sizeX (d.X p.1)
  · have hle : t^5 ≤ T^5 :=
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)).trans h₁
    exact Or.inl ⟨(mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)).trans hh.1,ha⟩
  have hle := le_of_not_gt ha
  right
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < t^8 by positivity)
    change _ ≤ H^2*d.sizeX (d.X z)*t^8
    linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg P.card),hh.1,
      mul_le_mul_of_nonneg_left hle (sq_nonneg H)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ t^8 by positivity)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)).trans_lt (hh.2.trans_le hle)

set_option maxHeartbeats 2000000 in
theorem liftUnequal (c : CrossData P) (hd : d.U ⊆ P) (hp : 0 < P.card)
    (hh : 3*P.card ≤ 4*d.U.card) (ht : 1 ≤ t) (hT : t^16 ≤ T) :
    ((d.unequalPairs P H T).card:ℝ) ≤ 17 * (c.pick (d.unequalPairs P H t)).card := by
  suffices h : (d.unequalPairs P H T).card ≤ 17 * (c.pick (d.unequalPairs P H t)).card by
    exact_mod_cast h
  apply c.transfer hd (filter_subset _ _) hp hh
  · intro p h
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    have h₁ : t ≤ T := (le_self_pow₀ ht (by decide : 16 ≠ 0)).trans hT
    have h₂ := pow_le_pow_left₀ (zero_le_one.trans ht) h₁
    exact mem_filter.mpr ⟨hm,
      (mul_le_mul_of_nonneg_left (h₂ 5) (Nat.cast_nonneg _)).trans hn.1,
      (mul_le_mul_of_nonneg_right (h₂ 8) (Nat.cast_nonneg _)).trans_lt hn.2⟩
  intro p h z hz
  obtain ⟨hm,hn⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  exact (unequalStep ht hT hn z).imp
    (fun h' => mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,h'⟩)
    (fun h' => mem_filter.mpr ⟨mem_product.mpr ⟨hz,hy⟩,h'⟩)

end Erdos89.Cells
end

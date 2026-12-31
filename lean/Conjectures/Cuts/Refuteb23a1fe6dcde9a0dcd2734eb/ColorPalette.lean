import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.Basic
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorCharge

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include line occupancy, pruning and distance comparisons.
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

open Beck

open Beck

def mixed (X Y : Finset ℂ) : Finset Segment := X ×ˢ Y ∪ Y ×ˢ X

def colourCost (X Y : Finset ℂ) : ℕ := 2 * Cross661.count X Y

structure Palette (P X Y : Finset ℂ) (n b : ℕ) : Prop where
  sub : P ⊆ X ∪ Y
  left : X.Nonempty
  right : Y.Nonempty
  apart : Disjoint X Y
  few : (colourCost X Y:ℝ)*b^10 ≤ n

def PairDense (P X Y : Finset ℂ) (n b : ℕ) (d : ℝ) : Prop :=
  Dense (P ∩ X) n b d ∧ Dense (P ∩ Y) n b d

theorem Palette.restrict (h : Palette P X Y n b) (he : E ⊆ P) :
    Palette E X Y n b := ⟨he.trans h.sub,h.left,h.right,h.apart,h.few⟩

theorem Palette.symm (h : Palette P X Y n b) : Palette P Y X n b := by
  have he : colourCost Y X = colourCost X Y := by
    unfold colourCost
    rw [Cross661.comm Y X]
  exact ⟨h.sub.trans (le_of_eq (union_comm _ _)),h.right,h.left,h.apart.symm,he.symm ▸ h.few⟩

theorem PairDense.symm {d : ℝ} (h : PairDense P X Y n b d) :
    PairDense P Y X n b d := ⟨h.2,h.1⟩

theorem mixed_lengths (hp : p ∈ mixed X Y) : lengthOf p ∈ Cross661.lengths X Y := by
  rcases mem_union.mp hp with h | h
  · exact Cross661.mem_lengths.mpr ⟨_,(mem_product.mp h).1,_,(mem_product.mp h).2,rfl⟩
  exact Cross661.mem_lengths.mpr ⟨_,(mem_product.mp h).2,_,(mem_product.mp h).1,dist_comm _ _⟩

set_option maxHeartbeats 2000000 in
theorem mixed_cs (hs : S ⊆ mixed X Y) :
    (S.card:ℝ)^2 ≤ colourCost X Y * ((comparisons S lengthOf).card:ℝ) := by
  have h₀ : (Cross661.lengths X Y).card ≤ colourCost X Y := by
    unfold colourCost Cross661.count
    omega
  have hh := comparisons_cs (f:=lengthOf) (B:=Cross661.lengths X Y)
    (fun _ h => mixed_lengths (hs h))
  exact_mod_cast hh.trans (Nat.mul_le_mul_right _ h₀)

set_option maxHeartbeats 2000000 in
theorem line_sq_at (hx : x ∈ sectionOf P conj g) (y : ℂ) :
    (x-y)*(g.u*x+g.v-conj y) = ((dist x y:ℝ):ℂ)^2 := by
  have hu : g.u*x+g.v = conj x := (mem_section.mp hx).2
  rw [hu,dist_eq_norm,← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj,map_sub]

set_option maxHeartbeats 2000000 in
theorem line_same_radius (hx : x ∈ sectionOf P conj g) (hy : y ∈ sectionOf P conj g)
    {a : ℂ} (hxy : x ≠ y) (he : dist x a = dist y a) :
    g.u*(x+y-a)+g.v-conj a = 0 := by
  have ht := line_sq_at hx a
  rw [he,← line_sq_at hy a] at ht
  apply (mul_eq_zero.mp (show (x-y)*(g.u*(x+y-a)+g.v-conj a) = 0 by
    linear_combination ht)).resolve_left (sub_ne_zero.mpr hxy)

set_option maxHeartbeats 2000000 in
theorem line_fibre (g : Motion) (a : ℂ) (r : ℝ) :
    (((sectionOf P conj g ∩ X).filter fun x => dist x a = r).card) ≤ 2 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp h
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  have h₁ := line_same_radius (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy
    (hx'.trans hy'.symm)
  have h₂ := line_same_radius (mem_inter.mp hx).1 (mem_inter.mp hz).1 hxz
    (hx'.trans hz'.symm)
  have hu : g.u = 0 := (mul_eq_zero.mp (show g.u*(y-z) = 0 by
    linear_combination h₁-h₂)).resolve_right (sub_ne_zero.mpr hyz)
  have h₃ := (mem_section.mp (mem_inter.mp hy).1).2
  have h₄ := (mem_section.mp (mem_inter.mp hz).1).2
  simp only [act,hu,zero_mul,zero_add] at h₃ h₄
  exact hyz ((starRingEnd ℂ).injective (h₃.symm.trans h₄))

set_option maxHeartbeats 2000000 in
theorem section_side (P X Y : Finset ℂ) (g : Motion) (hy : Y.Nonempty) :
    (sectionOf P conj g ∩ X).card ≤ 2 * Cross661.count X Y := by
  obtain ⟨a,ha⟩ := hy
  have hd : ∀ x ∈ sectionOf P conj g ∩ X, dist x a ∈ Cross661.lengths X Y :=
    fun _ hx => Cross661.mem_lengths.mpr ⟨_,(mem_inter.mp hx).2,_,ha,rfl⟩
  unfold Cross661.count
  exact card_le_mul_card_image_of_maps_to hd 2 (fun r _ => line_fibre g a r)

set_option maxHeartbeats 2000000 in
theorem Palette.section (h : Palette P X Y n b) (g : Motion) :
    (sectionOf P conj g).card ≤ 2 * colourCost X Y + 2 := by
  let T := sectionOf P conj g
  have hs : T ⊆ T ∩ X ∪ T ∩ Y := by
    intro p hp
    rcases mem_union.mp (h.sub (mem_section.mp hp).1) with ha | hb
    · exact mem_union_left _ (mem_inter.mpr ⟨hp,ha⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hp,hb⟩)
  apply ((card_le_card hs).trans (card_union_le _ _)).trans
  apply (Nat.add_le_add (section_side P X Y g h.right) (section_side P Y X g h.left)).trans
  rw [Cross661.comm Y X,colourCost]
  omega


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Palette.line_saving (hf : Palette P X Y n b) {b' : ℕ} (hb : 0 < b') :
    ((P.offDiag.filter fun p => ¬ LineCap P (8*b') p).card:ℝ) ≤
      192*P.card^2/b' + (2*(colourCost X Y)+2:ℝ)*(P.card*(b':ℝ)) := by
  obtain he | hp := P.eq_empty_or_nonempty
  · simp [he]
  have hs := rich_pairs hp hb hf.section
  push_cast at hs
  apply le_trans _ hs
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,(lt_of_not_ge h).le.trans (card_le_card (joined_le hp))⟩

namespace Quota
variable (q : Quota n b F)
include q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_remove_le (hp : P.card ≤ n) (hf : Palette P X Y n b) :
    ((remove P b).card:ℝ) ≤ 200*n^2/(b:ℝ)^2 := by
  have hb := q.pos
  have hd : (((colourCost X Y):ℝ)+1)*b^4 ≤ 2*n := by
    have h₀ := (pow_le_pow_right₀ q.one (by decide : 4 ≤ 10))
    have he := (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg ((colourCost X Y)))).trans hf.few
    linarith [q.powN (j:=4) (by decide)]
  have hn := q.npos
  apply (Nat.cast_le.mpr (card_union_le ..)).trans
  rw [Nat.cast_add,diag_card]
  apply (add_le_add (Nat.cast_le.mpr hp) (hf.line_saving
    (b':=b^2) (pow_pos (Nat.cast_pos.mp hb) _))).trans
  rw [Nat.cast_pow]
  apply le_trans (b:=(n:ℝ)+(192*n^2/(b:ℝ)^2+(2*(colourCost X Y)+2:ℝ)*(n*(b:ℝ)^2)))
  · gcongr
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith [q.powN (j:=2) (by decide)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_trim (hp : P.card ≤ n) (hf : Palette P X Y n b) (hs : S ⊆ P ×ˢ P)
    (hS : (n:ℝ)^2/b ≤ S.card) :
    ∃ T ⊆ S, T ⊆ P.offDiag ∧ (∀ p ∈ T, LineCap P (8*b^2) p) ∧
      (n:ℝ)^2/(2*b) ≤ T.card := by
  have hb := q.pos
  have hn := q.npos
  let T := S \ remove P b
  have hh (p) (h : p ∈ T) : p ∈ P.offDiag ∧ LineCap P (8*b^2) p := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp h
    have ho : p ∈ P.offDiag := by
      rw [← product_sdiff_diag]; exact mem_sdiff.mpr ⟨hs h,fun he => h' (mem_union_left _ he)⟩
    exact ⟨ho,of_not_not (fun he => h' (mem_union_right _ (mem_filter.mpr ⟨ho,he⟩)))⟩
  refine ⟨T,sdiff_subset,fun p h => (hh p h).1,fun p h => (hh p h).2,?_⟩
  have ht : (S.card:ℝ) ≤ T.card + ((remove P b).card:ℝ) := by
    exact_mod_cast (card_le_card_sdiff_add_card (s:=S) (t:=remove P b))
  have hl : 200*n^2/(b:ℝ)^2 ≤ (n:ℝ)^2/(2*b) := by
    field_simp; linarith [q.big]
  have hx : (n:ℝ)^2/b = 2*((n:ℝ)^2/(2*b)) := by field_simp
  linarith [q.bi_remove_le hp hf]

end Quota

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Quota.bi_lots (q : Quota n b F) (hf : Palette P X Y n b) (hm : S ⊆ mixed X Y)
    (hS : (n:ℝ)^2/(2*b) ≤ S.card) :
    100*b^5*n^3 ≤ ((comparisons S lengthOf).card:ℝ) := by
  have hn := q.npos
  have hb := q.pos
  have hc := mixed_cs hm
  have hh := (pow_le_pow_left₀ (by positivity) hS 2).trans hc
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ ((n:ℝ)^2/(2*b))^2*b^10 := by
      have hq : 400 ≤ (b:ℝ)^3 := by
        linarith [le_self_pow₀ q.one (by decide : (3:ℕ) ≠ 0),q.big]
      field_simp; linarith
    _ ≤ ((colourCost X Y):ℝ)*((comparisons S lengthOf).card:ℝ)*b^10 :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = ((colourCost X Y):ℝ)*b^10*((comparisons S lengthOf).card:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hf.few (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Quota.bi_both (q : Quota n b F) (ht : Traffic P n Z F) (hz : F^400 ≤ Z)
    (hf : Palette P X Y n b) (hs : S ⊆ P ×ˢ P) (hm : S ⊆ mixed X Y) (hS : (n:ℝ)^2/b ≤ S.card) :
    ∃ A ⊆ comparisons S lengthOf, A ⊆ All P ∧
      (∀ z ∈ A, Pass P n Z F z) ∧ 50*b^5*n^3 ≤ (A.card:ℝ) := by
  obtain ⟨T,hts,hT,hB,hT'⟩ := q.bi_trim ht.card hf hs hS
  let R := comparisons T lengthOf
  let I := R.filter fun z => ¬ Valid P n Z F z
  let J := R.filter fun z => ¬ Valid P n Z F (opposite z)
  let A := R.filter (Pass P n Z F)
  have hr : R ⊆ All P := comparisons_mono hT _
  have hh (z) (h : z ∈ R) := hB z.1 (mem_comparisons.mp h).1
  have hi : (I.card:ℝ) ≤ 20*b^4*n^3 :=
    q.invalid ht hz ((filter_subset ..).trans hr) (fun _ h => hh _ (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
  have hj : (J.card:ℝ) ≤ 20*b^4*n^3 := by
    rw [← card_image_of_injective _ opposite_injective]
    apply q.invalid ht hz
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact opposite_mem (hr (mem_filter.mp hz).1)
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact hh z (mem_filter.mp hz).1
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hz).2
  have hs' : R ⊆ A ∪ I ∪ J := by
    intro z h
    simp only [A,I,J,mem_union,mem_filter,h,true_and]
    unfold Pass
    tauto
  have he : (R.card:ℝ) ≤ (A.card:ℝ)+I.card+J.card := by
    exact_mod_cast (card_le_card hs').trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _))
  refine ⟨A,(filter_subset ..).trans (comparisons_mono hts _),(filter_subset ..).trans hr,
    fun _ h => (mem_filter.mp h).2,?_⟩
  have h₀ : (b:ℝ)^4*n^3 ≤ (b:ℝ)^5*n^3 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q.one (by decide)) (by positivity)
  have h₁ : 100*b^5*n^3 ≤ (R.card:ℝ) := q.bi_lots hf (hts.trans hm) hT'
  linarith only [hi,hj,he,h₀,h₁,mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) b) 5)
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.bi_sample (ht : Cluster P n Z F m) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Palette P X Y n b) (hs : S ⊆ P ×ˢ P) (hM : S ⊆ mixed X Y) (hS : (n:ℝ)^2/b ≤ S.card) :
    ∃ i j g A, Sample P n Z F m i j g A ∧ ∀ z ∈ A, z.1 ∈ S := by
  obtain ⟨T,hT,h₁,h₂,ht'⟩ := q.bi_both ht.toTraffic hz hf hs hM hS
  obtain ⟨i,j,g,D,hD,hd,hg,hb,hm⟩ := select_motion q ht.toTraffic h₁ h₂ ht'
  have he : fiber i D g = D := filter_eq_self.mpr (fun z hz => (hd z hz).1)
  have hs' := fiber_first (hD.trans h₁) i g
  have hi := source_inj (hD.trans h₁) i g
  rw [he] at hi hs'
  have hh := ht.pair_count hg hb hs' ((card_image_iff.mpr hi).symm ▸ hm)
  rw [image_image] at hh
  obtain ⟨A,ha,hj,hA⟩ := exists_subset_injOn_image_eq_of_surjOn
    (f:=bothLabels (Z^100)⁻¹ ∘ Prod.fst) (D : Set Comparison)
    (D.image (bothLabels (Z^100)⁻¹ ∘ Prod.fst)) (fun _ h => by simpa using h)
  rw [← hA,card_image_iff.mpr hj] at hh
  exact ⟨i,j,g,A,⟨fun _ h => h₁ (hD (ha h)),fun _ h => (hd _ (ha h)).1,
    fun _ h => (hd _ (ha h)).2,hg,hh,hj⟩,
    fun _ h => (mem_comparisons.mp (hT (hD (ha h)))).1⟩


end Erdos89.Spatial
end

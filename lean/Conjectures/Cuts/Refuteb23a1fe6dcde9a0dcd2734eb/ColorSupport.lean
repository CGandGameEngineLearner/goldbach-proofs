import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorCore

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include retaining labels by their opposite-colour neighbours.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Cells
open Scale Motion
open scoped Pointwise

variable {ι κ : Type*} [DecidableEq ι] [AddCommGroup ι] (d : Cells ι κ)
variable (V : Finset ℂ) {P : Finset ℂ} {T : ℝ}

def sideRet (P : Finset ℂ) (T : ℝ) :=
  d.U.filter fun x => 0 < V.card ∧
    3 * V.card ≤ 4 * (V ∩ d.neighbors P T x).card

set_option maxHeartbeats 2000000 in
theorem sideSub (P : Finset ℂ) (T : ℝ) : d.sideRet V P T ⊆ d.U := filter_subset _ _

set_option maxHeartbeats 2000000 in
theorem sideFiber (P : Finset ℂ) (T : ℝ) (i : ι)
    (hi : i ∈ (d.sideRet V P T).image d.X) :
    (d.sideRet V P T).filter (fun x => d.X x = i) = d.src i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  ext y
  constructor
  · intro h
    exact mem_filter.mpr ⟨d.sideSub V P T (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  intro h
  obtain ⟨hy,hxy⟩ := mem_filter.mp h
  have he : d.neighbors P T y = d.neighbors P T x := by
    ext z
    rw [neighbors,neighbors,mem_filter,mem_filter]
    simp only [Frequent,Popular,total,hxy]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,he.symm ▸ (mem_filter.mp hx).2⟩, hxy⟩

set_option maxHeartbeats 2000000 in
theorem sideTotal (P : Finset ℂ) (T : ℝ) :
    ∑ i ∈ (d.sideRet V P T).image d.X, d.sizeX i = ((d.sideRet V P T).card:ℝ) := by
  apply Eq.trans _ (freq_sum (f:=d.X) (fun _ h => mem_image_of_mem _ h))
  apply sum_congr rfl
  intro i hi
  rw [freq,sideFiber _ _ _ _ _ hi]
  rfl

variable {d V}

set_option maxHeartbeats 2000000 in
theorem sideCommon {x y : ℂ} (hx : x ∈ d.sideRet V P T) (hy : y ∈ d.sideRet V P T) :
    V.card ≤ 2 * (d.neighbors P T x ∩ d.neighbors P T y).card := by
  have hx' := (mem_filter.mp hx).2.2
  have hy' := (mem_filter.mp hy).2.2
  have h := card_inter_add_card_union (V ∩ d.neighbors P T x) (V ∩ d.neighbors P T y)
  have hu := card_le_card (show V ∩ d.neighbors P T x ∪ V ∩ d.neighbors P T y ⊆ V from
    union_subset inter_subset_left inter_subset_left)
  have hi := card_le_card (show (V ∩ d.neighbors P T x) ∩ (V ∩ d.neighbors P T y) ⊆
      d.neighbors P T x ∩ d.neighbors P T y from fun _ hz =>
        mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).2,(mem_inter.mp (mem_inter.mp hz).2).2⟩)
  omega

set_option maxHeartbeats 2000000 in
theorem sideRatio {x y : ℂ} (hx : x ∈ d.sideRet V P T) (hy : y ∈ d.sideRet V P T) :
    d.sizeX (d.X x) ≤ T^16 * d.sizeX (d.X y) := by
  have hn := (mem_filter.mp hx).2.1
  have hc := sideCommon hx hy
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (d.neighbors P T x ∩ d.neighbors P T y).card by omega)
  obtain ⟨hxw,hyw⟩ := mem_inter.mp hw
  have h₁ := (mem_filter.mp hxw).2.1
  have h₂ := (mem_filter.mp hyw).2.2.1
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ T^8)).trans_eq (by ring))

variable (d V)

set_option maxHeartbeats 2000000 in
def sideRows (P : Finset ℂ) (T : ℝ) := (d.sideRet V P T).image d.X

set_option maxHeartbeats 2000000 in
def sideWidth (P : Finset ℂ) (T : ℝ) := ((d.sideRows V P T).card:ℝ)

set_option maxHeartbeats 2000000 in
def sideSums (P : Finset ℂ) (T : ℝ) :=
  ((d.U ×ˢ d.U).image d.total).filter
    fun s => (P.card:ℝ)^2 ≤ 8*T^28*d.sideWidth V P T*d.conv s

set_option maxHeartbeats 2000000 in
theorem sideWidth_nonneg (P : Finset ℂ) (T : ℝ) : 0 ≤ d.sideWidth V P T := Nat.cast_nonneg _

variable {d V}

set_option maxHeartbeats 2000000 in
theorem sideUpper (hd : d.U ⊆ P) {x : ℂ} (hx : x ∈ d.sideRet V P T) :
    d.sideWidth V P T * d.sizeX (d.X x) ≤ T^16 * P.card := by
  rw [sideWidth,← nsmul_eq_mul,← sum_const]
  apply le_trans (b := T^16 * ((d.sideRet V P T).card:ℝ))
  · rw [← sideTotal,mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact sideRatio hx hy
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card ((d.sideSub _ _ _).trans hd))) (by positivity)

set_option maxHeartbeats 2000000 in
theorem sideLower (hn : P.card ≤ 8*(d.sideRet V P T).card)
    {x : ℂ} (hx : x ∈ d.sideRet V P T) :
    (P.card:ℝ) ≤ 8*T^16*d.sideWidth V P T * d.sizeX (d.X x) := by
  have he : ((d.sideRet V P T).card:ℝ) ≤ d.sideWidth V P T * (T^16 * d.sizeX (d.X x)) := by
    rw [sideWidth,← nsmul_eq_mul,← sum_const,← sideTotal]
    apply sum_le_sum
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact sideRatio hy hx
  have h' : (P.card:ℝ) ≤ 8*((d.sideRet V P T).card:ℝ) := by exact_mod_cast hn
  linarith

set_option maxHeartbeats 2000000 in
theorem sideSums_card (hd : d.U ⊆ P) (hn : 0 < P.card) :
    ((d.sideSums V P T).card:ℝ) ≤ 8*T^28*d.sideWidth V P T := by
  have hw := d.sideWidth_nonneg V P T
  have h₁ : (∑ s ∈ d.sideSums V P T, d.conv s) ≤ (P.card:ℝ)^2 := by
    have hh : (∑ s ∈ (d.U ×ˢ d.U).image d.total, d.conv s) = (d.U.card:ℝ)^2 := by
      unfold conv
      rw [freq_sum (fun _ h => mem_image_of_mem _ h),card_product,Nat.cast_mul,sq]
    apply le_trans (b := (d.U.card:ℝ)^2)
    · rw [← hh]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => freq_nonneg ..)
    gcongr
  apply le_of_mul_le_mul_right _ (show 0 < (P.card:ℝ)^2 by positivity)
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 8*T^28*d.sideWidth V P T))
  rw [mul_sum]
  exact sum_le_sum fun _ h => (mem_filter.mp h).2

set_option maxHeartbeats 2000000 in
theorem sideSums_mem (hn : P.card ≤ 8*(d.sideRet V P T).card)
    {x y : ℂ} (hx : x ∈ d.sideRet V P T) (hy : y ∈ d.neighbors P T x) :
    d.X x + d.X y ∈ d.sideSums V P T := by
  have hp : (P.card:ℝ)*d.sizeX (d.X x) ≤ T^12*d.conv (d.X x+d.X y) :=
    (mem_filter.mp hy).2.2.2
  have hw := d.sideWidth_nonneg V P T
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_product.mpr
    ⟨d.sideSub _ _ _ hx,(mem_filter.mp hy).1⟩,rfl⟩,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (sideLower hn hx) (Nat.cast_nonneg P.card)
  have h₂ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 8*T^16*d.sideWidth V P T by positivity)
  linarith

set_option maxHeartbeats 2000000 in
theorem sideLabels (hd : d.U ⊆ P) (hu : P.card ≤ 4*V.card) (hp : 0 < P.card)
    {x y : ℂ} (hx : x ∈ d.sideRet V P T) (hy : y ∈ d.sideRet V P T) :
    d.sideWidth V P T ≤ 8*T^24 * (((d.neighbors P T x ∩ d.neighbors P T y).image d.X).card:ℝ) := by
  let V₀ := d.neighbors P T x ∩ d.neighbors P T y
  have hv : (P.card:ℝ) ≤ 8 * V₀.card := by
    have hc := sideCommon hx hy
    exact_mod_cast (show P.card ≤ 8 * V₀.card by unfold V₀; omega)
  have h₁ : (V₀.card:ℝ) * d.sideWidth V P T ≤ ((V₀.image d.X).card : ℝ) * (T^24 * P.card) := by
    rw [← freq_sum (show ∀ z ∈ V₀, d.X z ∈ V₀.image d.X from fun _ hz => mem_image_of_mem _ hz),
      sum_mul,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    have hh := (mem_filter.mp (mem_inter.mp hz).1).2.2.1
    have hs : freq V₀ d.X (d.X z) ≤ d.sizeX (d.X z) := by
      apply Nat.cast_le.mpr
      exact card_le_card (filter_subset_filter _ (inter_subset_left.trans (filter_subset _ _)))
    calc
      _ ≤ T^8 * d.sizeX (d.X x) * d.sideWidth V P T :=
        mul_le_mul_of_nonneg_right (hs.trans hh) (d.sideWidth_nonneg _ _ _)
      _ = T^8 * (d.sideWidth V P T * d.sizeX (d.X x)) := by ring
      _ ≤ T^8 * (T^16 * P.card) := mul_le_mul_of_nonneg_left (sideUpper hd hx) (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < P.card by positivity)
  change _ ≤ _ * (_ * ((V₀.image d.X).card:ℝ))
  linarith [mul_le_mul_of_nonneg_right hv (d.sideWidth_nonneg V P T)]

set_option maxHeartbeats 2000000 in
theorem sideDiff_reps (hd : d.U ⊆ P) (hu : P.card ≤ 4*V.card) (hp : 0 < P.card)
    (hn : P.card ≤ 8*(d.sideRet V P T).card)
    {a : ι} (ha : a ∈ d.sideRows V P T - d.sideRows V P T) :
    d.sideWidth V P T ≤ 8*T^24 *
      freq (d.sideSums V P T ×ˢ d.sideSums V P T) (fun z => z.1-z.2) a := by
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_sub.mp ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  apply (sideLabels hd hu hp hx hy).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun k => (d.X x + k,d.X y + k))
  · intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sideSums_mem hn hx h₁,sideSums_mem hn hy h₂⟩, add_sub_add_right_eq_sub _ _ _⟩
  intro a _ b _ e
  exact add_left_cancel (congrArg Prod.fst e)

set_option maxHeartbeats 2000000 in
theorem sideDiff (hd : d.U ⊆ P) (hu : P.card ≤ 4*V.card) (hp : 0 < P.card)
    (hn : P.card ≤ 8*(d.sideRet V P T).card) :
    ((d.sideRows V P T - d.sideRows V P T).card:ℝ) ≤ 512*T^80*d.sideWidth V P T := by
  let S := d.sideSums V P T
  let X := d.sideRows V P T
  let f := fun z : ι × ι => z.1-z.2
  have hs : (∑ a ∈ X-X, freq (S ×ˢ S) f a) ≤ (S.card:ℝ)^2 := by
    have hf : ∀ x ∈ S ×ˢ S, f x ∈ (X-X) ∪ (S ×ˢ S).image f :=
      fun _ hx => mem_union_right _ (mem_image_of_mem _ hx)
    apply (sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => freq_nonneg ..)).trans
    rw [freq_sum hf,card_product,Nat.cast_mul,sq]
  have hw : 0 < d.sideWidth V P T := by
    have hc := card_pos.mp (show 0 < (d.sideRet V P T).card by omega)
    exact Nat.cast_pos.mpr (card_pos.mpr (hc.image _))
  apply le_of_mul_le_mul_right _ hw
  rw [← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum fun a ha => sideDiff_reps hd hu hp hn ha).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (hs.trans (pow_le_pow_left₀ (by positivity)
    (sideSums_card hd hp) 2)) (by positivity : 0 ≤ 8*T^24)).trans_eq
  ring



variable {t : ℝ}

set_option maxHeartbeats 2000000 in
theorem sideAdd (hd : d.U ⊆ P) (hu : P.card ≤ 4*V.card) (hp : 0 < P.card)
    (hn : P.card ≤ 8*(d.sideRet V P t).card) :
    ((d.sideRows V P t + d.sideRows V P t).card : ℝ) ≤
      262144*t^160*d.sideWidth V P t := by
  let X := d.sideRows V P t
  have hw : 0 < d.sideWidth V P t := by
    have hc := card_pos.mp (show 0 < (d.sideRet V P t).card by omega)
    exact Nat.cast_pos.mpr (card_pos.mpr (hc.image _))
  have h := Nat.cast_le (α:=ℝ) |>.mpr (Finset.ruzsa_triangle_inequality_add_sub_sub X X X)
  push_cast at h
  apply le_of_mul_le_mul_right _ hw
  apply h.trans
  rw [← sq]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (sideDiff hd hu hp hn) 2).trans_eq
  ring

set_option maxHeartbeats 2000000 in
theorem sidePowers (ht : 4 ≤ t) (hT : t^16 ≤ T) :
    t^16 ≤ T^8 ∧ 262144*t^177 ≤ T^12 := by
  have ho : 1 ≤ t := by linarith
  have hh : 1 ≤ T := (one_le_pow₀ ho).trans hT
  constructor
  · exact hT.trans (le_self_pow₀ hh (by decide))
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hT 12)
  rw [← pow_mul,show 16*12 = 15+177 by decide,pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_trans (show (262144:ℝ) ≤ 4^15 by norm_num) (pow_le_pow_left₀ (by norm_num) ht _)

set_option maxHeartbeats 2000000 in
theorem sideFailure (hd : d.U ⊆ P) (ht : 4 ≤ t) (hT : t^16 ≤ T)
    {x y : ℂ} (hx : x ∈ d.sideRet V P t) (hy : y ∈ d.sideRet V P t)
    (hb : ¬ d.Frequent P T (x,y)) :
    d.sideWidth V P t * T^12 * d.conv (d.total (x,y)) ≤ t^16 * P.card^2 := by
  have h := (sidePowers ht hT).1
  have hm : T^12 * d.conv (d.total (x,y)) < P.card * d.sizeX (d.X x) := by
    apply lt_of_not_ge
    intro hg
    apply hb
    exact ⟨(sideRatio hx hy).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)),
      (sideRatio hy hx).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)),hg⟩
  linarith only [mul_le_mul_of_nonneg_left hm.le (d.sideWidth_nonneg V P t),
    mul_le_mul_of_nonneg_left (sideUpper hd hx) (Nat.cast_nonneg P.card)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sidePoor (hd : d.U ⊆ P) (hu : P.card ≤ 4*V.card) (hp : 0 < P.card)
    (hn : P.card ≤ 8*(d.sideRet V P t).card) (ht : 4 ≤ t) (hT : t^16 ≤ T)
    {R : Finset Segment} (hr : R ⊆ d.poor P T)
    (hs : R ⊆ d.sideRet V P t ×ˢ d.sideRet V P t) :
    (R.card:ℝ) ≤ (P.card:ℝ)^2/t := by
  let X := d.sideRows V P t
  let w := d.sideWidth V P t
  have hw : 0 < w := by
    have hc := card_pos.mp (show 0 < (d.sideRet V P t).card by omega)
    exact Nat.cast_pos.mpr (card_pos.mpr (hc.image _))
  have hx : ∀ p ∈ R, d.total p ∈ X+X := by
    intro p h
    obtain ⟨ha,hb⟩ := mem_product.mp (hs h)
    exact mem_add.mpr ⟨d.X p.1,mem_image_of_mem d.X ha,d.X p.2,mem_image_of_mem d.X hb,rfl⟩
  have hl : R ⊆ d.U ×ˢ d.U := hr.trans (filter_subset _ _)
  have hb : w*T^12*(R.card:ℝ) ≤ ((X+X).card:ℝ) * (t^16*P.card^2) := by
    rw [← freq_sum hx,mul_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ R.image d.total
    · obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hi
      have hh : freq R d.total (d.total (x,y)) ≤ d.conv (d.total (x,y)) :=
        Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hl))
      obtain ⟨ha,hb⟩ := mem_product.mp (hs hxy)
      exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ w*T^12)).trans
        (sideFailure hd ht hT ha hb (mem_filter.mp (hr hxy)).2)
    have he : R.filter (fun p => d.total p = i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hi (mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
    unfold freq
    rw [he,card_empty,Nat.cast_zero,mul_zero]
    positivity
  have hs := hb.trans (mul_le_mul_of_nonneg_right (sideAdd hd hu hp hn)
    (by positivity : 0 ≤ t^16*P.card^2))
  have hpos : 0 < t := by linarith
  rw [le_div_iff₀ hpos]
  apply le_of_mul_le_mul_left _ (show 0 < 262144*t^176*w by positivity)
  calc
    _ = w*(262144*t^177)*R.card := by ring
    _ ≤ w*T^12*R.card := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sidePowers ht hT).2 hw.le) (Nat.cast_nonneg _)
    _ ≤ _ := hs.trans_eq (by unfold w;ring)

set_option maxHeartbeats 2000000 in
theorem sideLoss (c : CrossData P) {U : Finset ℂ} (hu : U ⊆ d.U) (hv : V ⊆ d.U)
    (hh : U ×ˢ V ⊆ c.edges) (hn : 0 < V.card) (t : ℝ) :
    (U \ d.sideRet V P t).card * V.card ≤ 4 * (c.pick (d.poor P t)).card := by
  let F := (U ×ˢ V).filter fun p => ¬d.Frequent P t p
  have hf : F ⊆ c.pick (d.poor P t) := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨product_subset_product hu hv h₁,h₂⟩,hh h₁⟩
  have hm : ∀ p ∈ F, p.1 ∈ U := fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1
  apply le_trans _ (Nat.mul_le_mul_left 4 (card_le_card hf))
  rw [card_eq_sum_card_fiberwise hm,mul_sum,← smul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show U \ d.sideRet V P t ⊆ U from sdiff_subset) (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro x hx
  obtain ⟨hx,hnx⟩ := mem_sdiff.mp hx
  have he : F.filter (fun p => p.1 = x) =
      ({x} : Finset ℂ) ×ˢ (V.filter fun y => ¬d.Frequent P t (x,y)) := by
    ext ⟨a,b⟩
    simp only [F,mem_filter,mem_product,mem_singleton]
    grind
  have he' : V ∩ d.neighbors P t x = V.filter fun y => d.Frequent P t (x,y) := by
    ext y
    simp only [neighbors,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hv h.1,h.2⟩⟩
  have hk : ¬3 * V.card ≤ 4 * (V ∩ d.neighbors P t x).card :=
    fun h => hnx (mem_filter.mpr ⟨hu hx,hn,h⟩)
  rw [he,card_product,card_singleton,one_mul]
  rw [he'] at hk
  have h := card_filter_add_card_filter_not (s:=V) (fun y => d.Frequent P t (x,y))
  omega

set_option maxHeartbeats 2000000 in
theorem sameSide (c : CrossData P) {U : Finset ℂ} (hd : d.U ⊆ P)
    (hu : U ⊆ d.U) (hv : V ⊆ d.U) (hh : U ×ˢ V ⊆ c.edges)
    (hp : 0 < P.card) (hu' : P.card ≤ 4*U.card) (hv' : P.card ≤ 4*V.card)
    (ht : 4 ≤ t) (hT : t^16 ≤ T) :
    ((d.poor P T ∩ U ×ˢ U).card:ℝ) ≤
      (P.card:ℝ)^2/t + 32 * (c.pick (d.poor P t)).card := by
  let X := d.sideRet V P t
  let B := U \ X
  let R := d.poor P T ∩ U ×ˢ U
  have hl : B.card * P.card ≤ 16 * (c.pick (d.poor P t)).card := by
    have ha : B.card * V.card ≤ 4 * (c.pick (d.poor P t)).card :=
      sideLoss c hu hv hh (by omega) t
    have hb := Nat.mul_le_mul_left B.card hv'
    rw [mul_left_comm] at hb
    omega
  have hn : 0 < t := by linarith
  have hc := card_le_card (hu.trans hd)
  by_cases hh' : P.card ≤ 8 * X.card
  · have hr : R ⊆ (R ∩ X ×ˢ X) ∪ ((B ×ˢ U) ∪ (U ×ˢ B)) := by
      intro p h
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_inter.mp h).2
      by_cases ha : p.1 ∈ X
      · by_cases hb : p.2 ∈ X
        · exact mem_union_left _ (mem_inter.mpr ⟨h,mem_product.mpr ⟨ha,hb⟩⟩)
        exact mem_union_right _ (mem_union_right _
          (mem_product.mpr ⟨hx,mem_sdiff.mpr ⟨hy,hb⟩⟩))
      exact mem_union_right _ (mem_union_left _
        (mem_product.mpr ⟨mem_sdiff.mpr ⟨hx,ha⟩,hy⟩))
    have hb : ((B ×ˢ U) ∪ (U ×ˢ B)).card ≤ 32 * (c.pick (d.poor P t)).card := by
      apply (card_union_le _ _).trans
      rw [card_product,card_product,mul_comm U.card]
      have h := Nat.mul_le_mul_left B.card hc
      omega
    have ha := (card_le_card hr).trans (card_union_le _ _)
    have ha' := Nat.cast_le (α:=ℝ) |>.mpr ha
    rw [Nat.cast_add] at ha'
    apply ha'.trans
    exact add_le_add (sidePoor hd hv' hp hh' ht hT
      (inter_subset_left.trans inter_subset_left) inter_subset_right) (by exact_mod_cast hb)
  have huB : U.card ≤ B.card + X.card := card_le_card_sdiff_add_card
  have he : U.card ≤ 2 * B.card := by omega
  have hr : R.card ≤ 32 * (c.pick (d.poor P t)).card := by
    apply (card_le_card (show R ⊆ U ×ˢ U from inter_subset_right)).trans
    rw [card_product]
    apply (Nat.mul_le_mul he hc).trans
    rw [mul_assoc]
    omega
  exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast hr)

set_option maxHeartbeats 2000000 in
theorem frequentUp (ht : 1 ≤ t) (hT : t ≤ T)
    {p : Segment} (hh : d.Frequent P t p) : d.Frequent P T p := by
  have ht' : 0 ≤ t := by linarith
  have h := pow_le_pow_left₀ ht' hT 8
  exact ⟨hh.1.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)),
    hh.2.1.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)),
    hh.2.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht' hT 12)
      (freq_nonneg ..))⟩

end Erdos89.Cells

namespace Erdos89.Scale.CrossData
variable {P U : Finset ℂ} (c : CrossData P)

set_option maxHeartbeats 2000000 in
theorem split_pairs {R : Finset Segment} (hu : U ⊆ P) (hr : R ⊆ U ×ˢ U) :
    R.card ≤ (c.pick R).card + (R ∩ (U ∩ c.A) ×ˢ (U ∩ c.A)).card +
      (R ∩ (U ∩ c.B) ×ˢ (U ∩ c.B)).card := by
  let A := U ∩ c.A
  let B := U ∩ c.B
  have hh : R ⊆ c.pick R ∪ (R ∩ A ×ˢ A) ∪ (R ∩ B ×ˢ B) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp (hr hp)
    have h : U ⊆ c.A ∪ c.B := hu.trans (le_of_eq c.whole)
    rcases mem_union.mp (h hx) with ha | ha <;> rcases mem_union.mp (h hy) with hb | hb
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hp,mem_product.mpr
        ⟨mem_inter.mpr ⟨hx,ha⟩,mem_inter.mpr ⟨hy,hb⟩⟩⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr
        ⟨hp,mem_union_left _ (mem_product.mpr ⟨ha,hb⟩)⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr
        ⟨hp,mem_union_right _ (mem_product.mpr ⟨ha,hb⟩)⟩))
    exact mem_union_right _ (mem_inter.mpr ⟨hp,mem_product.mpr
      ⟨mem_inter.mpr ⟨hx,ha⟩,mem_inter.mpr ⟨hy,hb⟩⟩⟩)
  exact ((card_le_card hh).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)

theorem quarters (hu : U ⊆ P) (hh : 3*P.card ≤ 4*U.card) :
    P.card ≤ 4*(U ∩ c.A).card ∧ P.card ≤ 4*(U ∩ c.B).card := by
  have h₁ := c.card_split hu
  have h₂ := c.countP
  have h₃ := c.balance
  have h₄ : (U ∩ c.A).card ≤ c.A.card := card_le_card inter_subset_right
  have h₅ : (U ∩ c.B).card ≤ c.B.card := card_le_card inter_subset_right
  omega

theorem ab (U : Finset ℂ) : (U ∩ c.A) ×ˢ (U ∩ c.B) ⊆ c.edges :=
  (product_subset_product inter_subset_right inter_subset_right).trans subset_union_left

theorem ba (U : Finset ℂ) : (U ∩ c.B) ×ˢ (U ∩ c.A) ⊆ c.edges :=
  (product_subset_product inter_subset_right inter_subset_right).trans subset_union_right

end Erdos89.Scale.CrossData

namespace Erdos89.Cells
open Scale Motion
variable {ι κ : Type*} [DecidableEq ι] [AddCommGroup ι] {d : Cells ι κ}
variable {P : Finset ℂ} {T t : ℝ}

set_option maxHeartbeats 2000000 in
theorem liftPoor (c : CrossData P) (hd : d.U ⊆ P)
    (hp : 0 < P.card) (hh : 3*P.card ≤ 4*d.U.card) (ht : 4 ≤ t) (hT : t^16 ≤ T) :
    ((d.poor P T).card:ℝ) ≤
      2 * ((P.card:ℝ)^2/t) + 65 * (c.pick (d.poor P t)).card := by
  obtain ⟨ha,hb⟩ := c.quarters hd hh
  have h₁ := sameSide c hd inter_subset_left inter_subset_left (c.ab _) hp ha hb ht hT
  have h₂ := sameSide c hd inter_subset_left inter_subset_left (c.ba _) hp hb ha ht hT
  have h₃ : d.poor P T ⊆ d.poor P t := by
    intro p h
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    have h₀ : 1 ≤ t := by linarith
    exact mem_filter.mpr ⟨hm,fun h' => hn
      (frequentUp h₀ ((le_self_pow₀ h₀ (by decide : 16 ≠ 0)).trans hT) h')⟩
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (c.pick_mono h₃))
  have h₅ := Nat.cast_le (α:=ℝ) |>.mpr
    (c.split_pairs (R:=d.poor P T) hd (filter_subset _ _))
  push_cast at h₅
  linarith


end Erdos89.Cells
end

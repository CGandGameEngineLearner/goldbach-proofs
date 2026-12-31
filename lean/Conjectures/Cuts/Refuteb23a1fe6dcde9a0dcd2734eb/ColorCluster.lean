import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorPalette

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include clusters containing many points of each colour.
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

variable {d e : ℝ}

theorem Dense.more (h : Dense U n b d) (he : e ≤ d) (hu : U ⊆ V) :
    Dense V n b e := by
  unfold Dense at *
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (h.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (card_le_card hu)) 2) (Nat.cast_nonneg b)))

theorem Dense.weaken (h : Dense U n b d) (he : 4*e ≤ d)
    (hu : (U.card:ℝ) ≤ 2*V.card) : Dense V n b e := by
  unfold Dense at *
  linarith only [h,mul_le_mul_of_nonneg_right he (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (Nat.cast_nonneg b)]

theorem Dense.remove_small (h : Dense P n b d) (he : 4*e ≤ d)
    (hu : P ⊆ U ∪ V) (hv : ¬ Dense V n b e) : Dense U n b e := by
  have ha : (P.card:ℝ) ≤ U.card + (V.card:ℝ) :=
    by exact_mod_cast (card_le_card hu).trans (card_union_le ..)
  apply h.weaken he
  by_contra! hh
  exact hv (h.weaken he (by linarith))

theorem Dense.inhabited (h : Dense U n b d) (hd : 0 < d) (hn : 0 < (n:ℝ)) :
    U.Nonempty := by
  by_contra! he
  rw [Dense,he,card_empty,Nat.cast_zero] at h
  linarith [mul_pos hd (sq_pos_of_pos hn)]

theorem Dense.product (hu : Dense U n b d) (hv : Dense V n b d) (hb : 0 < (b:ℝ)) :
    d*(n:ℝ)^2/b ≤ (U.card:ℝ)*V.card := by
  unfold Dense at hu hv
  rw [div_le_iff₀ hb,mul_comm _ (b:ℝ)]
  rcases le_total (U.card:ℝ) V.card with h | h
  · apply hu.trans
    rw [sq]
    gcongr
  apply hv.trans
  rw [sq]
  gcongr

theorem Dense.edges (hu : Dense U n b d) (hv : Dense V n b d)
    (hb : 0 < (b:ℝ)) (hd : 1 ≤ d) : (n:ℝ)^2/b ≤ (U ×ˢ V).card := by
  rw [card_product,Nat.cast_mul]
  exact (div_le_div_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) hd)
    hb.le).trans (hu.product hv hb)

def nearPair (P : Finset ℂ) (v F : ℝ) (x y : ℂ) : Prop :=
  ratioOK (F^24) (people P v (label v x)) (people P v (label v y))

def crossMisses (P X Y : Finset ℂ) (v F : ℝ) :=
  ((P ∩ X) ×ˢ (P ∩ Y)).filter fun x => ¬ nearPair P v F x.1 x.2

theorem cross_mono (hu : U ⊆ X) (hv : V ⊆ Y) : U ×ˢ V ⊆ mixed X Y :=
  (product_subset_product hu hv).trans subset_union_left

set_option maxHeartbeats 2000000 in
theorem Traffic.bi_uneven (ht : Traffic P n Z F) (hf : Palette P X Y n b)
    (q : Quota n b F) (hz : F^400 ≤ Z) :
    ((crossMisses P X Y (Z^100)⁻¹ F).card:ℝ) < (n:ℝ)^2/b := by
  by_contra! he
  have hs₀ : crossMisses P X Y (Z^100)⁻¹ F ⊆ (P ∩ X) ×ˢ (P ∩ Y) := filter_subset ..
  obtain ⟨A,ha,ha',hs,hm⟩ := q.bi_both ht hz hf
    (hs₀.trans (product_subset_product inter_subset_left inter_subset_left))
    (hs₀.trans (cross_mono inter_subset_right inter_subset_right)) he
  let v := (Z^100)⁻¹
  let skewed (t : Bool) (z : Comparison) :=
    ¬ ratioOK (F^12) (people P v (label v (Spin.End t z))) (people P v (label v z.2.1))
  have hd (z) (h : z ∈ A) : ∃ t, skewed t z := by
    by_contra! h'
    have h₀ := (mem_filter.mp (mem_comparisons.mp (ha h)).1).2
    apply h₀
    rw [nearPair,show F^24 = (F^12)^2 by ring]
    exact ratioOK.common (by positivity) (of_not_not (h' false)) (of_not_not (h' true))
  have hc := both_ways skewed hd (fun t B hB hu =>
    ht.marked_angles q (hB.trans ha') (fun _ h => hs _ (hB h)) t hu)
  have hn := q.npos
  have h₃ : 1000 ≤ (b:ℝ)^5 := q.big.trans (le_self_pow₀ q.one (by decide))
  linarith only [hm,hc,mul_le_mul_of_nonneg_right h₃ (pow_nonneg hn.le 3),pow_pos hn 3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cross_weight {α : Type*} (D E : Finset α) (p : α → α → Prop) (w : ℝ)
    (hD : D.Nonempty) (h : (((D ×ˢ E).filter fun x => ¬p x.1 x.2).card:ℝ) ≤ D.card*w) :
    ∃ x ∈ D, ((E.filter fun y => ¬p x y).card:ℝ) ≤ w := by
  by_contra! he
  have hh := sum_lt_sum_of_nonempty hD he
  rw [sum_const,nsmul_eq_mul] at hh
  simp only [card_filter,Nat.cast_sum,sum_product] at h hh
  exact h.not_gt hh

set_option maxHeartbeats 2000000 in
theorem Traffic.shared_cell (ht : Traffic P n Z F) (hf : Palette P X Y n b)
    (q : Quota n b F) (hz : F^400 ≤ Z) (hs : PairDense P X Y n b 256) :
    ∃ x ∈ P, PairDense (P.filter fun y => similar P (Z^100)⁻¹ F x y) X Y n b 64 := by
  let v := (Z^100)⁻¹
  let U := P ∩ X
  let V := P ∩ Y
  let D := crossMisses P X Y v F
  have hD : 256*(D.card:ℝ) < (U.card:ℝ)*V.card := by
    apply lt_of_lt_of_le _ (hs.1.product hs.2 q.pos)
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left (ht.bi_uneven hf q hz) (by norm_num)
  have hu : U.Nonempty := hs.1.inhabited (by norm_num) q.npos
  have hd : (D.card:ℝ) ≤ (U.card:ℝ)*((V.card:ℝ)/2) := by
    linarith only [hD,Nat.cast_nonneg (α:=ℝ) D.card]
  obtain ⟨x,hx,hx'⟩ := cross_weight U V (nearPair P v F) (V.card/2) hu hd
  let W := V.filter fun y => nearPair P v F x y
  let B := P.filter fun y => similar P v F x y
  have hw : (V.card:ℝ) ≤ 2*W.card := by
    have he : (W.card:ℝ) + ((V.filter fun y => ¬ nearPair P v F x y).card:ℝ) = V.card :=
      by exact_mod_cast card_filter_add_card_filter_not (s:=V) (nearPair P v F x)
    linarith
  have hB : W ⊆ B ∩ Y := by
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨hp,hy⟩ := mem_inter.mp hy
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨hp,?_⟩,hy⟩
    have hF : F^24 ≤ F^48 := pow_le_pow_right₀ q.oneF (by decide)
    exact ⟨he.1.trans (mul_le_mul_of_nonneg_right hF (people_nn ..)),
      he.2.trans (mul_le_mul_of_nonneg_right hF (people_nn ..))⟩
  have hd' : (U \ B) ×ˢ W ⊆ D := by
    intro z hz
    obtain ⟨hy,hz⟩ := mem_product.mp hz
    obtain ⟨hy,hb⟩ := mem_sdiff.mp hy
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hy,hz⟩,fun h => hb ?_⟩
    refine mem_filter.mpr ⟨(mem_inter.mp hy).1,?_⟩
    rw [similar,show F^48 = (F^24)^2 by ring]
    exact ratioOK.common (by positivity) he h
  have hU : (U.card:ℝ) ≤ 2*(B ∩ X).card := by
    have ha : U ⊆ U \ B ∪ (B ∩ X) := by
      intro y hy
      by_cases h : y ∈ B
      · exact mem_union_right _ (mem_inter.mpr ⟨h,(mem_inter.mp hy).2⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hy,h⟩)
    have ha' : (U.card:ℝ) ≤ ((U \ B).card:ℝ) + (B ∩ X).card :=
      by exact_mod_cast (card_le_card ha).trans (card_union_le ..)
    by_contra! h
    have ha'' : (U.card:ℝ) ≤ 2*(U \ B).card := by linarith only [h,ha']
    have hL : (U.card:ℝ)*V.card ≤ 4*D.card := by
      apply (mul_le_mul ha'' hw (Nat.cast_nonneg _) (by positivity)).trans
      have hh : ((U \ B).card:ℝ)*W.card ≤ D.card := by
        have hh' := card_le_card hd'
        rw [card_product] at hh'
        exact_mod_cast hh'
      linarith only [hh]
    linarith only [hD,hL,Nat.cast_nonneg (α:=ℝ) D.card]
  refine ⟨x,(mem_inter.mp hx).1,hs.1.weaken (by norm_num) hU,?_⟩
  exact hs.2.weaken (by norm_num) (hw.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hB)) (by norm_num)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.bi_get_cluster (ht : Traffic P n Z F) (hf : Palette P X Y n b)
    (q : Quota n b F) (hz : F^400 ≤ Z) (hs : PairDense P X Y n b 256) :
    ∃ (m : ℝ) (E : Finset ℂ), E ⊆ P ∧ Cluster E n Z F m ∧ PairDense E X Y n b 64 := by
  let v := (Z^100)⁻¹
  have hn := q.npos
  have hb := q.pos
  have hF := q.posF
  have hZ := ht.pos
  obtain ⟨x,hx,hd⟩ := ht.shared_cell hf q hz hs
  let a := label v x
  let k := people P v a
  let p (c : Label) := ratioOK (F^48) k (people P v c)
  let B := P.filter fun x => p (label v x)
  have hw : Whole v B P := Whole.choose P v p
  have ha : a ∈ labels P v := mem_image_of_mem _ hx
  have hk : 0 < k := people_pos ha
  refine ⟨n/k,B,hw.sub,⟨ht.whole hw,?_,?_,?_⟩,?_⟩
  · exact (one_le_div hk).mpr (Nat.cast_le.mpr ((card_filter_le ..).trans ht.card))
  · rw [div_le_iff₀ hk,mul_comm]
    exact (div_le_iff₀ (show 0 < Z^177 by positivity)).mp (ht.heavy a ha)
  · intro c hc
    rw [hw.exact hc]
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
    have h' : ratioOK (F^48) k (people P v (label v y)) := (mem_filter.mp hy).2
    constructor
    · apply le_trans (b:= k/F^48) (le_of_eq (by field_simp))
      rw [div_le_iff₀ (by positivity),mul_comm]; exact h'.1
    exact h'.2.trans_eq (by field_simp)
  · exact hd

end Erdos89.Spatial
end

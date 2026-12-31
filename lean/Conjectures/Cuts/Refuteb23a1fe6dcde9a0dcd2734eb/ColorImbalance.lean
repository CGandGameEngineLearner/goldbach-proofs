import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.MatchLow
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorAngles
import Conjectures.Erdos.P89.LastScale

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include combining heavy links and the mixed low multiplicity estimate.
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

variable {D : ℝ}

theorem ScaleOK.gap177 (sc : ScaleOK n Z F) (hz : F^400 ≤ Z) :
    F^12 * Z^(175.1:ℝ) ≤ Z^177 := by
  have hf : 1 ≤ F := by linarith [sc.wide]
  have hz' : Z^(175.1:ℝ) ≤ Z^176 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le sc.one (by norm_num)
  calc
    _ ≤ Z * Z^176 := mul_le_mul ((pow_le_pow_right₀ hf (by decide)).trans hz) hz'
      (Real.rpow_nonneg sc.pos.le _) sc.pos.le
    _ = _ := (pow_succ' Z 176).symm

set_option maxRecDepth 8192 in
theorem ScaleOK.lopsided_of_light (sc : ScaleOK n Z F) (hz : F^400 ≤ Z)
    {l : Link} (ha : n/Z^(175.1:ℝ) ≤ people P (Z^100)⁻¹ l.1)
    (hb : people P (Z^100)⁻¹ l.2 < n/Z^177) :
    lopsided P n (Z^100)⁻¹ F (Z^(175.1:ℝ)) l := by
  have hp := sc.pos
  have hh : F^12*((n:ℝ)/Z^177) ≤ n/Z^(175.1:ℝ) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (sc.gap177 hz) (Nat.cast_nonneg n)]
  exact ⟨ha,fun h => (mul_lt_mul_of_pos_left hb (pow_pos sc.Fpos 12)).not_ge
    (hh.trans (ha.trans h.1))⟩

set_option maxRecDepth 8192 in
theorem cell_cap (hz : 0 < Z) (hv : V ⊆ P) (h : ∀ y ∈ V, people P v (label v y) < n/Z^177) :
    ∀ l, people V v l ≤ n/Z^177 := by
  intro l
  rcases (piece V v l).eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [people,he,card_empty,Nat.cast_zero]
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  obtain ⟨hxV,rfl⟩ := mem_filter.mp hx
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hv))).trans (h x hxV).le

set_option maxHeartbeats 2000000 in
theorem Quota.low_estimate (q : Quota n b F) (hD : D ≤ b) :
    D*((((8*b^2:ℕ):ℝ))+1)*(1+log F)*n^3 ≤ 18*(b:ℝ)^4*n^3 := by
  have hb := q.one
  have h₀ : 0 ≤ log F := Real.log_nonneg q.oneF
  have h₁ : (8:ℝ)*b^2+1 ≤ 9*b^2 := by nlinarith
  have h₂ : 1+log F ≤ 2*b := by linarith [q.slow]
  push_cast
  calc
    _ ≤ (b:ℝ)*(9*b^2)*(2*b)*n^3 := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
theorem Quota.too_many (q : Quota n b F)
    (h : 100*b^5*n^3 ≤ 18*(b:ℝ)^4*n^3 + 2*(64*n^3+64*b*n^3)) : False := by
  have hb := q.pos
  have hn := q.npos
  have h₀ := mul_le_mul_of_nonneg_right (one_le_pow₀ q.one : (1:ℝ) ≤ b^4)
    (pow_nonneg hn.le 3)
  have h₁ := mul_le_mul_of_nonneg_right (le_self_pow₀ q.one (by decide : (4:ℕ) ≠ 0))
    (pow_nonneg hn.le 3)
  have h₂ := mul_le_mul_of_nonneg_right q.big (show 0 ≤ (b:ℝ)^4*n^3 by positivity)
  linarith only [h,h₀,h₁,h₂,show 0 < (b:ℝ)^4*n^3 by positivity]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ScaleOK.no_skew_box (sc : ScaleOK n Z F) (q : Quota n b F)
    (hz : F^400 ≤ Z) (hm : (Z^(175.1:ℝ))^2 ≤ n) (hcost : MixedCost D) (hD : D ≤ b)
    (hp : P.card ≤ n) (hd : ∀ y ∈ P, ‖y‖ ≤ 1)
    (hs : Spread P (n*F) (Z^100)⁻¹ 1.75)
    (hu : U ⊆ P) (hv : V ⊆ P)
    (hr : ∀ x ∈ U, n/Z^(175.1:ℝ) ≤ people P (Z^100)⁻¹ (label (Z^100)⁻¹ x))
    (hl : ∀ y ∈ V, people P (Z^100)⁻¹ (label (Z^100)⁻¹ y) < n/Z^177)
    (ha : A ⊆ All P) (hb : ∀ z ∈ A, z.1 ∈ U ×ˢ V ∧ z.2 ∈ V ×ˢ U)
    (hc : ∀ z ∈ A, LineCap P (8*b^2) z.1)
    (he : 100*b^5*n^3 ≤ (A.card:ℝ)) : False := by
  let K := Z^(175.1:ℝ)
  let small (z : Comparison) := ∀ i, mass i P (move i z) ≤ K*F^50
  have hk : LowScale K F n := by
    refine ⟨sc.wide,hz.trans ?_,hm,sc.logs⟩
    exact (Real.rpow_one Z).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le sc.one (by norm_num))
  have h₀ : ((A.filter small).card:ℝ) ≤ 18*(b:ℝ)^4*n^3 := by
    apply le_trans _ (q.low_estimate hD)
    apply hcost hk hz hp hd hs hu hv (cell_cap sc.pos hv hl) ((filter_subset ..).trans ha)
    · exact fun _ h => hb _ (mem_filter.mp h).1
    · exact fun _ h => hc _ (mem_filter.mp h).1
    exact fun _ h => (mem_filter.mp h).2
  have h₁ : ((A.filter fun z => ¬ small z).card:ℝ) ≤
      2*(64*n^3+64*b*n^3:ℝ) := by
    apply sc.high_cost q hp hk.kpos ((filter_subset ..).trans ha)
    · intro z h
      by_contra! h'
      exact (mem_filter.mp h).2 h'
    intro z h
    have hh := hb z (mem_filter.mp h).1
    exact sc.lopsided_of_light hz (hr _ (mem_product.mp hh.1).1)
      (hl _ (mem_product.mp hh.2).1)
  apply q.too_many
  rw [← card_filter_add_card_filter_not (s:=A) small,Nat.cast_add] at he
  exact he.trans (add_le_add h₀ h₁)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ScaleOK.no_skew_sides (sc : ScaleOK n Z F) (q : Quota n b F)
    (hz : F^400 ≤ Z) (hm : (Z^(175.1:ℝ))^2 ≤ n) (hcost : MixedCost D) (hD : D ≤ b)
    (hp : P.card ≤ n) (hd : ∀ y ∈ P, ‖y‖ ≤ 1)
    (hs : Spread P (n*F) (Z^100)⁻¹ 1.75) (hf : Palette P X Y n b)
    (hu : U ⊆ P ∩ X) (hv : V ⊆ P ∩ Y) (hU : Dense U n b 256) (hV : Dense V n b 256)
    (hr : ∀ x ∈ U, n/Z^(175.1:ℝ) ≤ people P (Z^100)⁻¹ (label (Z^100)⁻¹ x))
    (hl : ∀ y ∈ V, people P (Z^100)⁻¹ (label (Z^100)⁻¹ y) < n/Z^177) : False := by
  have h₁ := hu.trans (inter_subset_left : P ∩ X ⊆ P)
  have h₂ := hv.trans (inter_subset_left : P ∩ Y ⊆ P)
  obtain ⟨S,hS,hp',hc,he⟩ := q.bi_trim hp hf (product_subset_product h₁ h₂)
    (hU.edges hV q.pos (by norm_num))
  have hm' : S ⊆ mixed X Y :=
    hS.trans (cross_mono (hu.trans inter_subset_right) (hv.trans inter_subset_right))
  let A := (comparisons S lengthOf).image opposite
  apply sc.no_skew_box q hz hm hcost hD hp hd hs h₁ h₂ hr hl (A:=A)
  · intro z hz'
    obtain ⟨z₀,hz₀,rfl⟩ := mem_image.mp hz'
    exact opposite_mem (comparisons_mono hp' _ hz₀)
  · intro z hz'
    obtain ⟨z₀,hz₀,rfl⟩ := mem_image.mp hz'
    obtain ⟨ha,hb,_⟩ := mem_comparisons.mp hz₀
    obtain ⟨hr₀,hb₀⟩ := mem_product.mp (hS hb)
    exact ⟨hS ha,mem_product.mpr ⟨hb₀,hr₀⟩⟩
  · intro z hz'
    obtain ⟨z₀,hz₀,rfl⟩ := mem_image.mp hz'
    exact hc _ (mem_comparisons.mp hz₀).1
  unfold A
  rw [card_image_of_injective _ opposite_injective]
  exact q.bi_lots hf hm' he

open Scale Digits
variable {T q : ℝ}

def heavyCells (P : Finset ℂ) (n : ℕ) (Z : ℝ) : Finset ℂ :=
  P.filter fun x => n/Z^(175.1:ℝ) ≤ people P (Z^100)⁻¹ (label (Z^100)⁻¹ x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ScaleOK.sparse_side (sc : ScaleOK n Z (spreadF q)) (hn : Large n q C)
    (hq : Quota n b (spreadF q)) (hlog : level q 3000 ≤ b)
    (ht : level q 7000 ≤ T) (he : exp T = Z^100)
    (hm : (Z^(175.1:ℝ))^2 ≤ n) (hcost : MixedCost D) (hD : D ≤ b)
    (hp : P.card ≤ n) (hd : ∀ y ∈ P, ‖y‖ ≤ 1)
    (hs : Spread P (n*spreadF q) (Z^100)⁻¹ 1.75) (hf : Palette P X Y n b)
    (hxy : PairDense P X Y n b 1024) : ¬ Dense (heavyCells P n Z ∩ X) n b 256 := by
  intro hU
  let v := (Z^100)⁻¹
  let B := P.filter fun x => (n:ℝ)/Z^177 ≤ people P v (label v x)
  have hB : Whole v B P := Whole.choose P v (fun t => n/Z^177 ≤ people P v t)
  have hT : Traffic B n Z (spreadF q) := by
    refine ⟨sc,fun _ h => hd _ (hB.sub h),(card_le_card hB.sub).trans hp,hs.mono hB.sub,?_⟩
    intro t ht'
    rw [hB.exact ht']
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht'
    exact (mem_filter.mp hx).2
  have hr : heavyCells P n Z ⊆ B := by
    intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    have hz := sc.pos
    apply le_trans _ hh
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le sc.one (by norm_num)
  have hX : Dense (B ∩ X) n b 256 :=
    hU.more le_rfl (inter_subset_inter hr Subset.rfl)
  have hY : ¬ Dense (B ∩ Y) n b 256 :=
    fun hy => hT.bi_impossible hn hq hlog ht he (hf.restrict hB.sub) ⟨hX,hy⟩
  let V := (P ∩ Y) \ B
  have ha : P ∩ Y ⊆ V ∪ B ∩ Y := by
    intro x hx
    by_cases h : x ∈ B
    · exact mem_union_right _ (mem_inter.mpr ⟨h,(mem_inter.mp hx).2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have hV : Dense V n b 256 := hxy.2.remove_small (by norm_num) ha hY
  obtain ⟨hu,hZ⟩ := sc.arc_bounds hn ht he
  have hz := (pow_le_pow_right₀ hq.oneF (show 400 ≤ 50000 by decide)).trans (hu.trans hZ)
  apply sc.no_skew_sides hq hz hm hcost hD hp hd hs hf
    (inter_subset_inter (hr.trans hB.sub) Subset.rfl) sdiff_subset hU hV
  · exact fun x hx => (mem_filter.mp (mem_inter.mp hx).1).2
  intro y hy
  obtain ⟨hy,h⟩ := mem_sdiff.mp hy
  exact lt_of_not_ge fun h' => h (mem_filter.mpr ⟨(mem_inter.mp hy).1,h'⟩)


end Erdos89.Spatial
end

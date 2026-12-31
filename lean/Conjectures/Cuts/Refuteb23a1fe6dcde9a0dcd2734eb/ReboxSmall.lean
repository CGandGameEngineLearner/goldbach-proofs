import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxRoads

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: maintain a large set of available opposite partners. The last result adapts LevelLists.
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {Ω : Finset Segment}
variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

namespace Budget
variable (q : Budget I n u v R B N) (c : BiCampaign P Ω I ps C H R Y J N K Q Z B M k m n)
    (d : GoodList I ps axes u n)
include q c d

variable (j : Grades P I ps C H T Y M n l)
include j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_paid (hu : U ⊆ P) (hs : S ⊆ U) (hw : W ⊆ U) (hw' : 3*P.card ≤ 4*W.card)
    (hp : Priced axes ps I n C H M T U S W) : (S.card:ℝ) ≤ P.card/v := by
  have hv := q.vp
  have hy := c.stage.yp
  have ht := j.toContest.zp
  rw [le_div_iff₀ hv,mul_comm]
  by_contra! h
  obtain ⟨L,hL,he⟩ := hp
  obtain ⟨S',hS,W',hW,hS',hW',hed⟩ := c.stage.graph.partner (hs.trans hu) (hw.trans hu) hw'
  have hs' : (P.card:ℝ) ≤ 8*v*S'.card := by
    have hm : (S.card:ℝ) ≤ 2*S'.card := by exact_mod_cast hS'
    linarith only [h,mul_le_mul_of_nonneg_left hm hv.le,
      mul_nonneg hv.le (Nat.cast_nonneg S'.card)]
  have hw'' : (P.card:ℝ) ≤ 8*v*W'.card :=
    (show (P.card:ℝ) ≤ 4*W'.card by exact_mod_cast hW').trans
      (mul_le_mul_of_nonneg_right (by linarith [q.save]) (Nat.cast_nonneg _))
  obtain ⟨A,ha,h₁,h₂,hgt⟩ := q.bi_many c d ((hS.trans hs).trans hu) ((hW.trans hw).trans hu)
    hed hs' hw'' (fun x hx => hL x (hS hx))
  have hf : (A.card:ℝ) ≤ price P C T n S := by
    apply he _ ha
    intro z hz
    obtain ⟨hx,hy⟩ := mem_filter.mp (h₁ z hz)
    obtain ⟨hx',_⟩ := mem_filter.mp (h₂ z hz)
    exact ⟨hS (mem_product.mp hx).1,hy,hs (hS (mem_product.mp hx').1),hW (mem_product.mp hx').2⟩
  apply hgt.not_ge
  apply hf.trans
  have hh : 0 ≤ Erdos89.L P.card :=
    (log_scale (by exact_mod_cast (show 1 ≤ P.card from j.nonempty))).trans' (by norm_num)
  have hc := c.stage.pos
  have ho : 0 ≤ overhead n := by linarith [overhead_one n]
  have hm : Classes.pay P C S.card ≤ Local.scale P C := by
    rw [← Classes.pay_id]
    unfold Classes.pay
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (hs.trans hu))) (by positivity)
  unfold price
  rw [le_div_iff₀ hy]
  calc
    _ = Classes.pay P C S.card * (2*overhead n*Y/T) := by ring
    _ ≤ _ := (mul_le_of_le_one_right (by unfold Classes.pay; positivity)
      ((div_le_one ht).mpr j.saving)).trans hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_maintain (hu : FewOut axes ps I l U) (hu' : ((P \ U).card:ℝ) ≤ P.card/v)
    (hw : W ⊆ U) (hw' : 3*P.card ≤ 4*W.card)
    (hp : Priced axes ps I n C H M T U (U \ W) W)
    (h : Highest axes ps I n W S O T) :
    3*P.card ≤ 4*(W \ S).card := by
  have hs := h.size d j.toContest.z1
  have h₁ := q.bi_paid c d j hu.1 sdiff_subset hw hw' hp
  have h₂ := loss_trans hu' h₁
  have h₃ := q.vp
  have h₄ := q.save
  have h₅ : (S.card:ℝ) ≤ P.card/v :=
    hs.trans (div_le_div_of_nonneg_left (by positivity) h₃ (by linarith [q.ample]))
  have hh : ((P \ W).card:ℝ) + W.card = P.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (hw.trans hu.1)
  have hh' : ((W \ S).card:ℝ) + S.card = W.card := by
    exact_mod_cast card_sdiff_add_card_eq_card h.sub
  have hc : (P.card:ℝ) - (W \ S).card ≤ 3*(P.card/v) := by linarith
  rw [← mul_div_assoc,le_div_iff₀ h₃] at hc
  have he : (3:ℝ)*P.card ≤ 4*(W \ S).card := by
    apply le_of_mul_le_mul_right _ h₃
    linarith only [hc,mul_le_mul_of_nonneg_right h₄
      (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card),Nat.cast_nonneg (α:=ℝ) P.card]
  exact_mod_cast he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_finish (hu : FewOut axes ps I l U) (hu' : ((P \ U).card:ℝ) ≤ P.card/v)
    (hw : W ⊆ U) (hw' : 3*P.card ≤ 4*W.card)
    (hp : Priced axes ps I n C H M T U (U \ W) W) :
    ∃ V ⊆ U, ((U \ V).card:ℝ) ≤ P.card/v ∧ Capped axes ps I n V (P.card*T^64) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases he : Capped axes ps I n W (P.card*T^64)
    · exact ⟨W,hw,q.bi_paid c d j hu.1 sdiff_subset hw hw' hp,he⟩
    obtain ⟨S,O,h⟩ := choose_highest he
    have hss : W \ S ⊂ W := by
      refine ⟨sdiff_subset,fun h' => ?_⟩
      obtain ⟨x,hx⟩ := h.nonempty
      exact (mem_sdiff.mp (h' (h.sub hx))).2 hx
    apply ih _ hss (sdiff_subset.trans hw) (q.bi_maintain c d j hu hu' hw hw' hp h)
    rw [sdiff_sdiff_eq_sdiff_union (h.sub.trans hw)]
    exact (hp.join (j.priced hu hw h) (disjoint_left.mpr
      (fun x hx hx' => (mem_sdiff.mp hx).2 (h.sub hx')))).sub sdiff_subset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_simultaneous (hu : FewOut axes ps I l U) (hu' : ((P \ U).card:ℝ) ≤ P.card/v) :
    ∃ V ⊆ U, ((P \ V).card:ℝ) ≤ 2*(P.card/v) ∧ Capped axes ps I n V (P.card*T^64) := by
  have hv := q.vp
  have hU : 3*P.card ≤ 4*U.card := by
    have hh : ((P \ U).card:ℝ) + U.card = P.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hu.1
    have he : (P.card:ℝ)/v ≤ P.card/4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [q.save])
    have h₁ : (3:ℝ)*P.card ≤ 4*U.card := by linarith
    exact_mod_cast h₁
  have hp : Priced axes ps I n C H M T U (U \ U) U := by rw [sdiff_self]; exact priced_empty
  obtain ⟨V,hV,h₁,h₂⟩ := q.bi_finish c d j hu hu' (Subset.refl U) hU hp
  exact ⟨V,hV,(loss_trans hu' h₁).trans_eq (two_mul _).symm,h₂⟩

end Budget
end Erdos89.Small

end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {Ω : Finset Segment}
variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

structure BiSchedule (P : Finset ℂ) (Ω : Finset Segment) (I : Finset ι) (ps : ι → Place F.K)
    (C H R Y J N K Q Z B M u v T : ℝ) (k m n a : ℕ) : Prop where
  campaign : BiCampaign P Ω I ps C H R Y J N K Q Z B M k m n
  budget : Budget I n u v R B N
  cuts : Cutoffs I ps M Y H n a
  grades : Grades P I ps C H T Y M n (8*a)
  size : 32*u < P.card
  area : 3*(4*(1024*u^2))^(a+1) ≤ R

namespace BiSchedule
variable (s₀ : BiSchedule P Ω I ps C H R Y J N K Q Z B M u v T k m n a)
include s₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sub (ho : O ⊆ I) : BiSchedule P Ω O ps C H R Y J N K Q Z B M u v T k m n a where
  campaign := s₀.campaign.sub ho
  budget := {s₀.budget with places :=
    (Nat.cast_le.mpr (card_le_card ho)).trans s₀.budget.places}
  cuts := {s₀.cuts with prices := fun _ hd => s₀.cuts.prices _ (hd.trans ho)}
  grades := {s₀.grades with
    omitted := fun _ hd => s₀.grades.omitted _ (hd.trans ho)
    large := fun _ hd => s₀.grades.large _ (hd.trans ho)}
  size := s₀.size
  area := s₀.area

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma slack : 4096*overhead n ≤ u :=
  le_trans (by nlinarith [s₀.budget.save,overhead_one n]) s₀.budget.slack

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma big (ho : O ⊆ I) (hn : O.card = a) : M^9204 < Classes.prodP ps O := by
  have hm := s₀.campaign.mp
  have hy : 1 ≤ ((Y^64)^17)^8 := one_le_pow₀ (one_le_pow₀ (one_le_pow₀ s₀.cuts.y1))
  have hsplit : M^9204 = (M^78)^118 := by
    rw [← pow_mul,show (78:ℕ)*118 = 9204 by decide]
  have hc := s₀.cuts.prices _ ho hn
  rw [hsplit] at hc ⊢
  exact (show (M^78)^118 < 2*(M^78)^118 by linarith [show 0 < (M^78)^118 by positivity]).trans_le
    ((le_mul_of_one_le_right (by positivity) hy).trans hc)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma from_axes (h : ∀ i ∈ I, GoodAt (axes i) (ps i) u) :
    ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ 2*(P.card/v) ∧ Controlled axes ps I V n (8*a) T := by
  have d : GoodList I ps axes u n := ⟨h,by linarith [s₀.slack,overhead_one n]⟩
  obtain ⟨U,hU,hc,ho⟩ := s₀.budget.bi_bounded_outliers s₀.campaign d s₀.cuts
  have he : FewOut axes ps I (8*a) U := ⟨hU,ho⟩
  obtain ⟨V,hV,hv,ht⟩ := s₀.budget.bi_simultaneous s₀.campaign d s₀.grades he hc
  exact ⟨V,hV.trans hU,hv,s₀.grades.control s₀.cuts.y1 (he.sub hV) ht⟩

set_option maxRecDepth 135000 in
set_option maxHeartbeats 450000 in
theorem control (h : Realization P F) :
    ∃ (axes : ι → Pair P F) (O : Finset ι), O ⊆ I ∧ ((I \ O).card:ℝ) ≤ u^3 ∧
      ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ 2*(P.card/v) ∧ Controlled axes ps O V n (8*a) T := by
  have hn : a ≤ n := by have := s₀.cuts.length; omega
  have hs : 4096*(a:ℝ) ≤ u :=
    (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hn).trans (overhead_card n))
      (by norm_num)).trans s₀.slack
  obtain ⟨axes,O,ho,hc,hf⟩ := s₀.campaign.typical h
    (by linarith [s₀.slack,overhead_one n]) s₀.size s₀.cuts.pos hn hs s₀.area
    (fun D hd hl => s₀.big hd hl)
  exact ⟨axes,O,ho,hc,(s₀.sub ho).from_axes hf⟩

end BiSchedule
end Erdos89.Small

end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {Ω : Finset Segment}
variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {r d t : ℝ} {Λ : ι → WithZero (Multiplicative ℤ)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem BiSchedule.orders (c : BiSchedule P Ω I ps C H R Y J N K Q Z B M u v T k m n a)
    (h : Realization P F) (p : PairUpper P E w r)
    (hv : v ≤ r) (hr : ∀ O ⊆ I, O.card = n → Classes.prodP ps O ≤ r)
    (ht : 1 ≤ t) (hp : ∀ i ∈ I, (prime (ps i):ℝ) ≤ t)
    (hd : 0 < d) (hb : 2^n*(2*T^66)*(1+log t)^n * v ≤ d^n)
    (X : Axis P F b) :
    MostlyFixed X ps I E (7*w*(P.card:ℝ)^2/v) (u^3 + ((8*a:ℕ):ℝ) + (8*a:ℕ) + (d+n)) := by
  obtain ⟨axes,O,ho,h₁,U,hU,h₂,hs⟩ := c.control h
  let S := E ∩ (U ×ˢ U)
  let D := S.filter fun s => ((Classes.hitsAt axes ps O s).card:ℝ) ≤ d+n
  have he : S ⊆ E := inter_subset_left
  have hu : S ⊆ U ×ˢ U := inter_subset_right
  have hd' : D ⊆ S := filter_subset ..
  have h₃ : ((E \ S).card:ℝ) ≤ 6*w*(P.card:ℝ)^2/v := by
    rw [show E \ S = E \ (U ×ˢ U) from sdiff_inter_self_left ..]
    exact p.loss h₂ c.budget.vp hv
  have h₄ : ((S \ D).card:ℝ) ≤ w*(P.card:ℝ)^2/v := by
    apply hs.loss c.grades.toContest.z1 (c.campaign.sub ho).ip p
      (fun _ hO => hr _ (hO.trans ho)) (sdiff_subset.trans he) (sdiff_subset.trans hu)
      c.budget.vp ht (fun _ hi => hp _ (ho hi)) hd hb
    intro s hs
    obtain ⟨hs',hn⟩ := mem_sdiff.mp hs
    exact le_of_not_ge fun h' => hn (mem_filter.mpr ⟨hs',h'⟩)
  obtain ⟨Λ,hΛ⟩ := baseline axes ps X
  refine ⟨D,hd'.trans he,(loss_trans h₃ h₄).trans_eq (by ring),Λ,?_⟩
  intro s hs'
  exact hs.few.fixed ho h₁ hΛ (p.off (he (hd' hs'))) (hu (hd' hs')) (mem_filter.mp hs').2
end Erdos89.Small

end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace

variable {Ω : Finset Segment}
variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}

open NumberField IsDedekindDomain
variable {ps : ι → Place F.K}

variable {G : Finset (Place F.K)} {t w r l : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_from_schedule {Y J N K Q : ℝ} {k m n a : ℕ}
    (c : Small.BiSchedule P Ω I ps C H R Y J N K Q Z B M u v T k m n a)
    (h : Realization P F) (p : Small.PairUpper P E w r)
    (hv : v ≤ r) (hr : t ^ n ≤ r) (ht : 1 ≤ t)
    (hp : ∀ i ∈ I, (prime (ps i) : ℝ) ≤ t) (hd : 0 < d)
    (hb : 2 ^ n * (2 * T ^ 66) * (1 + log t) ^ n * v ≤ d ^ n)
    (X : Axis P F b) :
    Small.MostlyFixed X ps I E (7 * w * P.card ^ 2 / v)
      (u ^ 3 + (8*a : ℕ) + (8*a : ℕ) + (d + n)) :=
  c.orders h p hv (fun _ ho he => (prod_upper ps ht hp ho he.le).trans hr) ht hp hd hb X
end Erdos89.Levels

end

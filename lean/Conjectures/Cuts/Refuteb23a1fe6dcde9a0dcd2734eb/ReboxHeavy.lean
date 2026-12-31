import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxGraph

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: rectangle tests, selection and partners stay on cross edges.
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {Ω : Finset Segment}
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

structure BiStage (P : Finset ℂ) (Ω : Finset Segment) (C H R Y J N K Q Z : ℝ) : Prop extends Regular P C H where
  base : 1024 ≤ Y
  broad : 256 ≤ Q
  small : 1 ≤ R
  density : R ≤ Y
  rows : Y^110 ≤ J
  tests : J*K ≤ N
  units : J^2*1024*Y ≤ Z
  sides : 4*R*J ≤ Z
  room : K^2 ≤ H
  cap : K ≤ P.card
  cut : Y^100 ≤ H
  graph : SplitGraph P Ω
  law : CrossLaw P Ω H N (2*R*Q^2) (scale P C/Y)

namespace BiStage
variable (a : BiStage P Ω C H R Y J N K Q Z)
include a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem yp : 0 < Y := by linarith [a.base]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rp : 0 < R := by linarith [a.small]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem qp : 0 < Q := by linarith [a.broad]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem nn : 0 ≤ scale P C := scale_nn P a.pos
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem np : 0 < (P.card:ℝ) := Nat.cast_pos.mpr a.nonempty
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem yp₁ : 1 ≤ Y := by linarith [a.base]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem toJ {n : ℕ} (hn : n ≤ 110) : Y^n ≤ J :=
  (pow_le_pow_right₀ a.yp₁ hn).trans a.rows

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem large : 1 ≤ J := by simpa using a.toJ (n := 0) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem jp : 0 < J := one_pos.trans_le a.large
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem zp : 0 < Z := by have := a.yp; have := a.jp; exact lt_of_lt_of_le (by positivity) a.units

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem spend (hi : (I.card:ℝ) ≤ J) :
    (I.card:ℝ)^2 * threshold P C Z ≤ scale P C/Y := by
  have hz := a.zp
  have hp := a.yp
  have h : (I.card:ℝ)^2 * 1024 * Y ≤ Z := by apply le_trans _ a.units; gcongr
  rw [threshold,← div_eq_mul_inv,div_mul_eq_mul_div,← mul_div_assoc,
    div_le_div_iff₀ hz hp]
  linarith only [mul_le_mul_of_nonneg_right h a.nn]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sum_ok (hi : (I.card:ℝ) ≤ J)
    (hs : (P.card:ℝ)^2 ≤ R * ∑ i ∈ I, ((F i).card : ℝ)) :
    (P.card:ℝ)^2 * Q^2 ≤ 2*R*Q^2 * (∑ i ∈ I, ((F i).card : ℝ)) -
      (2*R*Q^2) * I.card * (2*(P.card:ℝ)^2 / Z) := by
  have hr := a.rp
  have hi' : 4*R*I.card ≤ Z := (mul_le_mul_of_nonneg_left hi (by positivity)).trans a.sides
  have hq := a.qp
  have hz := a.zp
  have hl : (2*R*Q^2)*I.card*(2*(P.card:ℝ)^2 / Z) ≤ (P.card:ℝ)^2 * Q^2 := by
    rw [← mul_div_assoc,div_le_iff₀ hz]
    linarith only [mul_le_mul_of_nonneg_right hi' (show 0 ≤ (P.card:ℝ)^2 * Q^2 by positivity)]
  linarith only [hl,mul_le_mul_of_nonneg_right hs (sq_nonneg Q)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem select (h : Room K Z B) (hi : (I.card:ℝ) ≤ J)
    (ho : (I : Set α).PairwiseDisjoint fun i => X i ×ˢ X' i)
    (hu : ∀ i ∈ I, X i ⊆ P) (hv : ∀ i ∈ I, X' i ⊆ P)
    (hed : ∀ i ∈ I, X i ×ˢ X' i ⊆ Ω)
    (hs : (P.card:ℝ)^2 ≤ R * ∑ i ∈ I, (((X i).card : ℝ) * (X' i).card)) :
    ∃ i ∈ I, Bed P (X i) (X' i) I (fun i => X i ×ˢ X' i) C H K Q Z := by
  have hr := a.rp
  have hq := a.qp
  have hn := a.nn
  have hz := a.zp
  have hk := h.kpos
  have hp := a.np
  obtain ⟨i,hi,hb,he⟩ := a.law.select ho hed
    (by unfold threshold; positivity) hk.le (by positivity) (by positivity) (a.spend hi)
    ((mul_le_mul_of_nonneg_right hi hk.le).trans a.tests)
    (by positivity) (a.sum_ok hi (by simpa only [card_product,Nat.cast_mul] using hs))
  rw [card_product,Nat.cast_mul,div_le_iff₀ hz] at hb
  refine ⟨i,hi,a.toRegular,hu i hi,hv i hi,h.base,a.broad,?_,?_,a.room,a.cap,he⟩
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hb,mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (hv i hi))) (show 0 ≤ Z*(X i).card by positivity)]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hb,mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (hu i hi))) (show 0 ≤ Z*(X' i).card by positivity)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem compare (ht : Tiled D N) (hd : D ⊆ Ω) (hs : (P.card:ℝ)^2 ≤ R*D.card) :
    Many P H (scale P C/Y) D D := by
  apply a.law D hd ht
  apply hs.trans
  have hr := a.rp
  have hq : 1 ≤ Q^2 := one_le_pow₀ (by linarith [a.broad])
  exact mul_le_mul_of_nonneg_right
    (by linarith only [hr,mul_le_mul_of_nonneg_left hq hr.le]) (Nat.cast_nonneg _)

end BiStage

end Erdos89.Local

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {Ω : Finset Segment}
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_small_family {R Y J N : ℝ} {L T : α → Finset ℂ}
    (a : BiStage P Ω C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hi : (I.card:ℝ) ≤ J)
    (ho : (I : Set α).PairwiseDisjoint fun i => L i ×ˢ T i)
    (hu : ∀ i ∈ I, L i ⊆ P) (hv : ∀ i ∈ I, T i ⊆ P)
    (hed : ∀ i ∈ I, L i ×ˢ T i ⊆ Ω)
    (hf : ∀ i ∈ I, FixedFirst P (L i) (T i) F I (fun j => L j ×ˢ T j) M) :
    R * ∑ i ∈ I, (((L i).card : ℝ) * (T i).card) < (P.card:ℝ)^2 := by
  by_contra! h
  obtain ⟨i,hi,b⟩ := a.select r.toRoom hi ho hu hv hed h
  exact (hf _ hi).impossible b r

end Erdos89.FinitePlace

end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {Ω : Finset Segment}
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

namespace Separate
variable (a : BiStage P Ω C H R Y J N K Q Z) (h : Separate P I X X')
include h

include a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_collect (hed : ∀ i ∈ I, X i ×ˢ X' i ⊆ Ω) (hi : (I.card:ℝ) ≤ N)
    (hs : (P.card:ℝ)^2 ≤ R * ∑ i ∈ I, (((X i).card:ℝ) * (X' i).card)) :
    ∃ A : Finset Comparison, Both P H A ∧
    (∀ z ∈ A, ∃ i ∈ I, z.1 ∈ X i ×ˢ X' i ∧ z.2 ∈ X i ×ˢ X' i) ∧
    scale P C / Y < A.card := by
  let F := fun i => X i ×ˢ X' i
  have ho : (I:Set α).PairwiseDisjoint F := fun _ hx _ hy he =>
    disjoint_product.mpr (Or.inl (h.disj hx hy he))
  have ht : Tiled (I.biUnion F) N :=
    (Tiled.biUnion ho (fun _ _ => Tiled.rect _ _)).mono (by simpa using hi)
  obtain ⟨A,ha,h₁,h₂,he⟩ := a.compare ht (biUnion_subset.mpr hed)
    (by rw [card_biUnion ho,Nat.cast_sum];simpa only [F,card_product,Nat.cast_mul] using hs)
  refine ⟨A,ha,?_,he⟩
  intro z hz
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (h₁ _ hz)
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp (h₂ _ hz)
  have he := h.key _ hi _ hj _ (ha.direct.all hz) hx hy
  subst j
  exact ⟨i,hi,hx,hy⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_light (hed : ∀ i ∈ I, X i ×ˢ X' i ⊆ Ω) (hi : (I.card:ℝ) ≤ N)
    (hl : ∀ i ∈ I, ((X i).card:ℝ)*Y^8 ≤ P.card) :
    R * ∑ i ∈ I, (((X i).card:ℝ) * (X' i).card) < (P.card:ℝ)^2 := by
  by_contra! hs
  obtain ⟨A,ha,hb,he⟩ := h.bi_collect a hed hi hs
  let D := I.biUnion fun i => X i ×ˢ X i
  apply he.not_ge
  have hy := a.yp
  refine single_part a.toRegular ha.direct (D := D) (biUnion_subset.mpr
    fun _ hx => product_subset_product (h.sub _ hx) (h.sub _ hx)) ?_ a.base
    ((pow_le_pow_right₀ a.yp₁ (by decide)).trans a.cut) ?_
  · intro z hz
    obtain ⟨i,hi,h₁,h₂⟩ := hb _ hz
    exact mem_biUnion.mpr ⟨i,hi,mem_product.mpr ⟨(mem_product.mp h₁).1,(mem_product.mp h₂).1⟩⟩
  · apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity))
    rw [Nat.cast_sum,sum_mul,sq]
    apply le_trans _ (mul_le_mul_of_nonneg_right h.sum (Nat.cast_nonneg P.card))
    rw [sum_mul]
    apply sum_le_sum
    intro i h'
    rw [card_product,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl _ h') (Nat.cast_nonneg _)

end Separate

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {Ω : Finset Segment}
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem BiStage.budget (a : BiStage P Ω C H R Y J N K Q Z) (h : Room K Z B) : J ≤ N := by
  have hk : 1 ≤ K := by linarith [h.ble,h.top]
  exact (le_mul_of_one_le_right a.jp.le hk).trans a.tests

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_rare_sum [AddCommGroup ι] (a : BiStage P Ω C H R Y J N K Q Z)
    (h : Separate P I X X') (hed : ∀ i ∈ I, X i ×ˢ X' i ⊆ Ω) (hi : (I.card:ℝ) ≤ N) (hi' : (I.card:ℝ) ≤ Y^8)
    (f : α → ℂ → ι)
    (hl : ∀ i ∈ I, ∀ x ∈ X i, ¬weighty P (f i) (Y^80) x)
    (hf : ∀ i ∈ I, ∃ m : Motion → ι, ∀ z ∈ all P, z.1 ∈ X i ×ˢ X' i →
      z.2 ∈ X i ×ˢ X' i → f i z.2.1 - f i z.1.1 = m (ofPair z)) :
    R * ∑ i ∈ I, (((X i).card:ℝ) * (X' i).card) < (P.card:ℝ)^2 := by
  by_contra! hs
  obtain ⟨A,ha,hb,he⟩ := h.bi_collect a hed hi hs
  have hp := a.yp
  have hn := a.nn
  have hz : 1024 ≤ Y^10 := a.base.trans (le_self_pow₀ a.yp₁ (by decide))
  apply he.not_ge
  have hh : (I.card:ℝ)*(scale P C/Y^10) ≤ scale P C/Y := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
    have : (I.card:ℝ) * Y ≤ Y^10 :=
      (mul_le_mul_of_nonneg_right hi' hp.le).trans
        (by rw [← pow_succ]; exact pow_le_pow_right₀ a.yp₁ (by decide))
    linarith only [mul_le_mul_of_nonneg_right this hn]
  apply le_trans _ hh
  apply cover_cost (fun i z => z.1 ∈ X i ×ˢ X' i ∧ z.2 ∈ X i ×ˢ X' i) hb
  intro i hm D hd hc
  obtain ⟨u,hu⟩ := hf _ hm
  apply rare_cost a.toRegular (ha.direct.mono hd) hz
    (by rw [← pow_mul]; exact (pow_le_pow_right₀ a.yp₁ (by decide)).trans a.cut) (f i)
  · rw [← pow_mul]
    exact fun _ hx => hl _ hm _ (mem_product.mp (hc _ hx).1).1
  · intro z hz w hw hh'
    rw [hu _ (ha.direct.all (hd hz)) (hc _ hz).1 (hc _ hz).2,
      hu _ (ha.direct.all (hd hw)) (hc _ hw).1 (hc _ hw).2,hh']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Separate.bi_reduce [AddCommGroup ι] (a : BiStage P Ω C H R Y J N K Q Z)
    (h : Separate P I X X') (hed : ∀ i ∈ I, X i ×ˢ X' i ⊆ Ω) (hi : (I.card:ℝ) ≤ N) (f : α → ℂ → ι)
    (hf : ∀ i ∈ I, ∃ m : Motion → ι, ∀ z ∈ all P, z.1 ∈ X i ×ˢ X' i →
      z.2 ∈ X i ×ˢ X' i → f i z.2.1 - f i z.1.1 = m (ofPair z)) :
    ∃ I' ⊆ I, (I'.card:ℝ) ≤ Y^8 ∧
      R * ∑ i ∈ I, (((X i).card:ℝ) * (X' i).card) ≤
      R * (∑ i ∈ I', (((X i).filter (weighty P (f i) (Y^80))).card:ℝ) * (X' i).card)
        + 2*(P.card:ℝ)^2 := by
  let I' := I.filter fun i => (P.card:ℝ) ≤ (X i).card * Y^8
  have hs : I' ⊆ I := filter_subset _ _
  have hp := a.yp
  have hn := a.np
  have h' : Separate P I' X X' := h.trim hs (fun _ _ => Subset.rfl)
  have hc : (I'.card:ℝ) ≤ Y^8 := by
    apply le_of_mul_le_mul_right _ hn
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum (fun i (hi : i ∈ I') => (mem_filter.mp hi).2))
    rw [← sum_mul,mul_comm (Y^8)]
    exact mul_le_mul_of_nonneg_right h'.sum (by positivity)
  have h₁ := (h.trim (show I \ I' ⊆ I from sdiff_subset) (fun _ _ => Subset.rfl)).bi_light a
    (fun _ hi => hed _ (mem_sdiff.mp hi).1)
    ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hi) (by
      intro i hx
      obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
      exact le_of_not_ge (fun hc => hv (mem_filter.mpr ⟨hu,hc⟩)))
  let D := fun i => (X i).filter fun x => ¬ weighty P (f i) (Y^80) x
  have hd : ∀ i, D i ⊆ X i := fun _ => filter_subset _ _
  have h₂ := bi_rare_sum a (h.trim hs (fun _ _ => hd _))
    (fun _ hi => (product_subset_product (hd _) Subset.rfl).trans (hed _ (hs hi)))
    ((Nat.cast_le.mpr (card_le_card hs)).trans hi) hc f (fun _ _ _ hx => (mem_filter.mp hx).2)
    (fun i hi => by
      obtain ⟨u,hu⟩ := hf _ (hs hi)
      exact ⟨u,fun z hz hu' hv' => hu _ hz (product_subset_product (hd _) Subset.rfl hu')
        (product_subset_product (hd _) Subset.rfl hv')⟩)
  refine ⟨I',hs,hc,?_⟩
  have he : (∑ i ∈ I', (((X i).filter (weighty P (f i) (Y^80))).card:ℝ)*(X' i).card) +
      (∑ i ∈ I', ((D i).card:ℝ)*(X' i).card) =
      ∑ i ∈ I', ((X i).card:ℝ)*(X' i).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun _ _ => ?_
    rw [← add_mul,← Nat.cast_add,card_filter_add_card_filter_not]
  have ht := sum_sdiff (f := fun i => ((X i).card:ℝ)*(X' i).card) hs
  linarith only [h₁,h₂,congrArg (R * ·) ht,congrArg (R * ·) he]

end Erdos89.Local

end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {Ω : Finset Segment}
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

variable {ι : Type*} [DecidableEq ι] {f : α → ℂ → ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_shell_split (a : BiStage P Ω C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (s : Separate P I U' V') (hed : ∀ i ∈ I, U' i ×ˢ V' i ⊆ Ω) (hi : (I.card:ℝ) ≤ Y^8)
    (hb : ∀ i ∈ I, (((U' i).image (f i)).card : ℝ) ≤ Y^80)
    (hf : ∀ i ∈ I, ∃ (p : Place F.K) (b : Bool), M^50 ≤ (prime p:ℝ) ∧
      ∀ j ∈ (U' i).image (f i), ∃ X : Axis P F b,
      X.Normal p (V' i) ((U' i).filter (fun x => f i x = j)) ∧
      ∀ x ∈ V' i, ∀ y ∈ V' i, X.residue p x = X.residue p y) :
    R * ∑ i ∈ I, (((U' i).card:ℝ)*(V' i).card) < (P.card:ℝ)^2 := by
  let T := fun i => (U' i).image (f i)
  let L := I.sigma (α := fun _ => ι) T
  let W := fun j : (Σ _ : α, ι) => (U' j.1).filter (fun x => f j.1 x = j.2)
  let D := fun j : (Σ _ : α, ι) => V' j.1
  have hc : (L.card : ℝ) ≤ J := by
    rw [show L.card = ∑ i ∈ I, (T i).card from card_sigma _ _,Nat.cast_sum]
    apply le_trans (sum_le_card_nsmul _ _ _ hb)
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ Y^80)).trans
      (by rw [← pow_add]; exact a.toJ (by decide))
  have hw : ∀ j, W j ⊆ U' j.1 := fun _ => filter_subset _ _
  have ho : (L:Set (Σ _ : α, ι)).PairwiseDisjoint W := by
    rintro ⟨i,x⟩ hi ⟨j,y⟩ hj hne
    by_cases h : i = j
    · subst j
      apply disjoint_left.mpr
      intro u hx hy
      have hxy : x = y := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
      exact hne (by rw [hxy])
    · exact (s.disj (mem_sigma.mp hi).1 (mem_sigma.mp hj).1 h).mono (hw _) (hw _)
  have h₁ : ∀ j ∈ L, W j ⊆ P :=
    fun j hj => (hw j).trans (s.sub _ (mem_sigma.mp hj).1)
  have h₂ : ∀ j ∈ L, D j ⊆ P := fun j hj => s.sub' _ (mem_sigma.mp hj).1
  have he : (∑ j ∈ L, ((D j).card:ℝ)*(W j).card) =
      ∑ i ∈ I, ((U' i).card:ℝ)*(V' i).card := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro i _
    dsimp only [D,W,T]
    rw [← mul_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,
      filter_true_of_mem (fun _ hx => mem_image_of_mem _ hx),mul_comm]
  rw [← he]
  apply bi_small_family (F := F) a r hc (fun _ hx _ hy he =>
    disjoint_product.mpr (Or.inr (ho hx hy he))) h₂ h₁
    (fun _ hi => a.graph.flip ((product_subset_product (hw _) Subset.rfl).trans
      (hed _ (mem_sigma.mp hi).1)))
  intro i hi
  obtain ⟨p,b,hp,hh⟩ := hf _ (mem_sigma.mp hi).1
  obtain ⟨X,hx,hc⟩ := hh _ (mem_sigma.mp hi).2
  refine ⟨p,b,X,hp,hx,hc,?_⟩
  intro j hj
  by_cases he : i.1 = j.1
  · obtain ⟨A,ha,_⟩ := hh _ (he.symm ▸ (mem_sigma.mp hj).2 :
      j.2 ∈ (U' i.1).image (f i.1))
    refine ⟨A,fun _ _ _ ht => ha.cut _ ?_⟩
    change _ ∈ (V' j.1) ×ˢ (U' j.1).filter (fun x => f j.1 x = j.2) at ht
    rw [← he] at ht
    exact ht
  · refine ⟨X,fun z hz hu hv => (he ?_).elim⟩
    apply s.key _ (mem_sigma.mp hi).1 _ (mem_sigma.mp hj).1 _ (backwards_mem hz)
    · exact mem_product.mpr ⟨hw _ (mem_product.mp hu).2,(mem_product.mp hu).1⟩
    · exact mem_product.mpr ⟨hw _ (mem_product.mp hv).2,(mem_product.mp hv).1⟩

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {Ω : Finset Segment}
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Exterior.bi_area (a : BiStage P Ω C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (h : Exterior P F I U' V' M) (hed : ∀ i ∈ I, U' i ×ˢ V' i ⊆ Ω) (hi : (I.card:ℝ) ≤ N) :
    R * ∑ i ∈ I, (((U' i).card:ℝ)*(V' i).card) < 3 * (P.card:ℝ)^2 := by
  have hr : ∀ i ∈ I, ∃ f : ℂ → ℤ,
      (∃ m : Motion → ℤ, ∀ z ∈ all P, z.1 ∈ U' i ×ˢ V' i → z.2 ∈ U' i ×ˢ V' i →
        f z.2.1 - f z.1.1 = m (ofPair z)) ∧
      ∃ (p : Place F.K) (b : Bool), M^50 ≤ (prime p:ℝ) ∧
        ∀ W ⊆ U' i, W.Nonempty → (∀ x ∈ W, ∀ y ∈ W, f x = f y) →
        ∃ X : Axis P F b, X.Normal p (V' i) W ∧
          ∀ x ∈ V' i, ∀ y ∈ V' i, X.residue p x = X.residue p y := by
    intro i hi
    obtain ⟨p,b,X,hp,hu,hv⟩ := h.out i hi
    refine ⟨X.shell p,⟨fun g => (val p (X.coeff X g)).log,?_⟩,p,b,hp,?_⟩
    · intro z hz h₁ h₂
      exact X.outer_mark hz (hu _ (mem_product.mp h₁).1) (hv _ (mem_product.mp h₁).2)
        (hu _ (mem_product.mp h₂).1) (hv _ (mem_product.mp h₂).2)
    · intro W hw hn he
      obtain ⟨x,hx⟩ := hn
      exact X.constant_outer ⟨x,hx⟩ (fun _ hy => hu _ (hw hy)) hv (fun y hy => he y hy x hx)
  choose! f hf hs using hr
  obtain ⟨L,hl,hc,he⟩ := h.sep.bi_reduce a hed hi f hf
  let D := fun i => (U' i).filter (weighty P (f i) (Y^80))
  have hd (i) : D i ⊆ U' i := filter_subset _ _
  have H₁ := h.sep.trim hl (fun i _ => hd i)
  have h₂ : ∀ i ∈ L, (((D i).image (f i)).card:ℝ) ≤ Y^80 := by
    intro i hx
    apply le_trans _ (occupied_card a.nonempty (f i) (pow_nonneg a.yp.le 80))
    apply Nat.cast_le.mpr
    refine card_le_card (image_subset_iff.mpr (fun x hx' => ?_))
    exact (mem_filter.mp hx').2.mem (h.sep.sub i (hl hx) (hd _ hx'))
  have hh : R * ∑ i ∈ L, ((D i).card:ℝ)*(V' i).card < (P.card:ℝ)^2 := by
    apply bi_shell_split a r H₁ (fun i h =>
      (product_subset_product (hd i) Subset.rfl).trans (hed _ (hl h))) hc h₂
    intro i hi
    obtain ⟨p,b,hp,hx⟩ := hs _ (hl hi)
    refine ⟨p,b,hp,?_⟩
    intro j hj
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hj
    exact hx _ ((filter_subset _ _).trans (hd _)) ⟨x,mem_filter.mpr ⟨hx',rfl⟩⟩
      (fun _ hy _ hz => (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
  apply he.trans_lt
  change R * ∑ i ∈ L, ((D i).card:ℝ)*(V' i).card + 2*(P.card:ℝ)^2 < _
  linarith only [hh]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_isolated_area (a : BiStage P Ω C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (X : Axis P F b) (hp : M^50 ≤ (prime p:ℝ)) (hu : U ⊆ P) (hv : V ⊆ P)
    (hed : U ×ˢ V ⊆ Ω) (hu' : ∀ x ∈ U, 1 < val p (X.atPt x)) (hv' : X.inside p V) :
    R * (U.card:ℝ) * V.card < 3*(P.card:ℝ)^2 := by
  have h : Exterior P F {()} (fun _ => U) (fun _ => V) M :=
    ⟨⟨fun _ _ => hu,fun _ _ => hv,
      fun _ _ _ _ h => (h (Subsingleton.elim _ _)).elim,fun _ _ _ _ _ _ _ _ =>
        Subsingleton.elim _ _⟩,
      fun _ _ => ⟨p,b,X,hp,hu',hv'⟩⟩
  have hh := h.bi_area a r (fun _ _ => hed) (by simpa using a.large.trans (a.budget r.toRoom))
  simpa [mul_assoc] using hh

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {Ω : Finset Segment}
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

namespace Pair

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_balance (a : BiStage P Ω C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hR : 16384 ≤ R) (hn : 16 < (P.card:ℝ))
    (h : Realization P F) (hp : M^50 ≤ (prime p:ℝ)) :
    ∃ X : Pair P F, Balanced X p := by
  have hr : 1 < (P.card:ℝ)/16 := by linarith
  have hc : (P.card:ℝ)/16 ≤ P.card := by linarith
  choose X hm hs using fun b =>
    (Axis.original h b).ball p (Subset.refl P) hr hc
  refine ⟨X,?_,?_⟩
  · let D := fun b => P \ (X b).interior p P
    have ht (b : Bool) : 32 * (D b).card ≤ P.card := by
      let V := (X b).interior p P
      have hd : D b ⊆ P := sdiff_subset
      have hv' : V ⊆ P := filter_subset _ P
      obtain ⟨S,hs,T,ht,hs',ht',hed⟩ := a.graph.partition hd hv'
        (card_sdiff_add_card_eq_card hv').ge (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
      have hy' := bi_isolated_area a r (X b) hp (hs.trans hd) (ht.trans hv') hed
        (fun _ hx => Axis.outside (hs hx)) (fun _ hx => (X b).inside_interior p P _ (ht hx))
      have hy : R * (D b).card * V.card < 12*(P.card:ℝ)^2 := by
        have hs'' : ((D b).card:ℝ) ≤ 2*S.card := by exact_mod_cast hs'
        have ht'' : (V.card:ℝ) ≤ 2*T.card := by exact_mod_cast ht'
        have hr := a.rp
        linarith only [hy',mul_le_mul_of_nonneg_left
          (mul_le_mul hs'' ht'' (by positivity) (by positivity)) hr.le]
      unfold V at hy
      have hv : (32:ℝ) * (D b).card ≤ P.card := by
        have hu := a.rp
        apply le_of_mul_le_mul_right _ a.np
        have h' := mul_le_mul_of_nonneg_left (hm b)
          (show 0 ≤ R*(D b).card by positivity)
        have h'' := mul_le_mul_of_nonneg_right hR
          (show 0 ≤ (D b).card*(P.card:ℝ) by positivity)
        linarith only [hy,h',h'',sq_nonneg (P.card:ℝ)]
      exact_mod_cast hv
    have he : bad X p P ⊆ D false ∪ D true := by
      intro x hx
      obtain ⟨h₁,b,h₂⟩ := bad_iff.mp hx
      have h₃ : x ∈ D b := mem_sdiff.mpr ⟨h₁,fun h => h₂.not_ge (mem_filter.mp h).2⟩
      cases b
      · exact mem_union_left _ h₃
      · exact mem_union_right _ h₃
    have := (card_le_card he).trans (card_union_le ..)
    have := ht true
    have := ht false
    omega
  · intro b i
    have hh := hs b i
    unfold Erdos89.freq at hh
    have : (16:ℝ)*(((X b).interior p P).filter (fun x => (X b).residue p x = i)).card ≤
        P.card := by linarith only [hh]
    exact_mod_cast this

variable {X : Pair P F}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Balanced.bi_out_partner (g : SplitGraph P Ω) (h : Balanced X p) (hu : U ⊆ bad X p P)
    (hv : V ⊆ common X p P) (hl : 7*P.card ≤ 8*V.card) :
    ∃ S ⊆ U, ∃ T ⊆ V, U.card ≤ 8*S.card ∧ P.card ≤ 16*T.card ∧ S ×ˢ T ⊆ Ω ∧
      (∀ s ∈ S ×ˢ T, 1 < product X p s) ∧
      ∃ b, (∀ x ∈ S, 1 < val p ((X b).atPt x)) ∧ (X b).inside p T := by
  have hh : ∃ b, ∃ D ⊆ U, U.card ≤ 2*D.card ∧ ∀ x ∈ D, 1 < val p ((X b).atPt x) := by
    obtain ⟨D,hd,hl,hf⟩ := large_one (D := U) fun x => 1 < val p ((X false).atPt x)
    rcases hf with hf|hf
    · exact ⟨false,D,hd,hl,hf⟩
    refine ⟨true,D,hd,hl,?_⟩
    intro x hx
    obtain ⟨b,hb⟩ := (bad_iff.mp (hu (hd hx))).2
    cases b
    · exact (hf x hx hb).elim
    · exact hb
  obtain ⟨b,D,hd,hd',hd''⟩ := hh
  obtain ⟨D',hD,V',hV,hD',hV',hed⟩ := g.away
    ((hd.trans hu).trans sdiff_subset) (hv.trans (filter_subset ..)) hl
  obtain ⟨S,hS,T,hT,ha,hc,he⟩ := h.partner (hV.trans hv) (by omega) (!b) D'
  have hs := hS.trans hD
  have ht := hT.trans hV
  refine ⟨S,hs.trans hd,T,ht,by omega,by omega,(product_subset_product hS hT).trans hed,?_,
    b,fun _ hx => hd'' _ (hs hx),within (ht.trans hv) b⟩
  intro s hst
  obtain ⟨hx,hy⟩ := mem_product.mp hst
  rw [both X p b,(X b).outer (hd'' _ (hs hx)) (within hv b _ (ht hy))]
  exact one_lt_mul_of_lt_of_le (hd'' _ (hs hx)) (he _ hx _ hy)

end Pair

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {Ω : Finset Segment}
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

variable {ps : α → Place F.K} {axes : α → Pair P F} {D' : α → Finset ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_area_charge (a : BiStage P Ω C H R Y J N K Q Z)
    {D U V : α → Finset ℂ} (hc : ∀ i ∈ I, (D i).card ≤ 8*(U i).card)
    (hd : ∀ i ∈ I, P.card ≤ 16*(V i).card)
    (he : R * ∑ i ∈ I, (((U i).card:ℝ)*(V i).card) < 3*(P.card:ℝ)^2) :
    R * ((I.biUnion D).card:ℝ) < 384 * P.card := by
  have hr := a.rp
  have hn := a.np
  apply lt_of_mul_lt_mul_right _ hn.le
  rw [mul_assoc]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr card_biUnion_le) hn.le) hr.le)
  rw [Nat.cast_sum,sum_mul]
  have hh : ∑ i ∈ I, ((D i).card:ℝ)*P.card ≤
      128 * ∑ i ∈ I, (((U i).card:ℝ)*(V i).card) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h₁ : ((D i).card:ℝ) ≤ 8*(U i).card := by exact_mod_cast hc _ hi
    have h₂ : (P.card:ℝ) ≤ 16*(V i).card := by exact_mod_cast hd _ hi
    exact (mul_le_mul h₁ h₂ hn.le (by positivity)).trans_eq (by ring)
  linarith only [mul_le_mul_of_nonneg_left hh hr.le,he]

namespace Pair

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_integral_loss (a : BiStage P Ω C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hi : (I.card:ℝ) ≤ N) (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ))
    (hh : ∀ i ∈ I, Balanced (axes i) (ps i))
    (hc : 7*P.card ≤ 8*(P \ removed P I ps axes).card) :
    R * ((removed P I ps axes).card:ℝ) < 384 * P.card := by
  let G := fun i => bad (axes i) (ps i) P
  let V := P \ removed P I ps axes
  have ht (i) (hi : i ∈ I) : V ⊆ common (axes i) (ps i) P :=
    inside_avoid sdiff_subset (disjoint_left.mpr (fun _ hx hy =>
      (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hi,hy⟩)))
  obtain ⟨D,ho,hs,he,hd⟩ := disjoint_parts I G
  choose! U h₁ T h₂ h₃ h₄ hed ha hb using fun i hi =>
    (hh i hi).bi_out_partner a.graph (hs i hi) (ht i hi) hc
  have hu (i) (hi : i ∈ I) : U i ⊆ P := ((h₁ i hi).trans (hs i hi)).trans sdiff_subset
  have hv (i) (hi : i ∈ I) : T i ⊆ P := (h₂ i hi).trans sdiff_subset
  have hl (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hx : Disjoint (D j) (G i))
      {s : Segment} (hs : s ∈ U j ×ˢ T j) : product (axes i) (ps i) s ≤ 1 :=
    product_le (product_subset_product
      (inside_avoid (hu j hj) (hx.mono_left (h₁ j hj))) ((h₂ j hj).trans (ht i hi)) hs)
  have hf : Exterior P F I U T M := by
    refine ⟨⟨hu,hv,ho.mono_on (fun i hi => h₁ i hi),?_⟩,?_⟩
    · intro i hi j hj z hz hx hy
      by_contra hne
      rcases hd i hi j hj hne with ht|ht
      · have he' := hl j hj i hi ht hx
        rw [product_eq _ _ hz] at he'
        exact (ha _ hj _ hy).not_ge he'
      · have he' := hl i hi j hj ht hy
        rw [← product_eq _ _ hz] at he'
        exact (ha _ hi _ hx).not_ge he'
    · intro i hi
      obtain ⟨b,hb⟩ := hb _ hi
      exact ⟨ps i,b,axes i b,hp i hi,hb⟩
  have hy := bi_area_charge a h₃ h₄ (hf.bi_area a r hed hi)
  rw [he] at hy
  exact hy

end Pair

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {Ω : Finset Segment}
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

variable {ps : α → Place F.K} {axes : α → Pair P F} {D' : α → Finset ℂ}

namespace Pair

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_integral_all (a : BiStage P Ω C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hR : 16384 ≤ R) (hi : (I.card:ℝ) ≤ N) (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ))
    (hh : ∀ i ∈ I, Balanced (axes i) (ps i)) :
    R * ((removed P I ps axes).card:ℝ) < 384 * P.card := by
  induction I using Finset.induction_on with
  | empty => simpa [removed] using a.np
  | @insert i I h ih =>
    have hc := ih ((Nat.cast_le.mpr (card_le_card (subset_insert i I))).trans hi)
      (fun _ hj => hp _ (mem_insert_of_mem hj)) (fun _ hj => hh _ (mem_insert_of_mem hj))
    have hl : 16*(removed P I ps axes).card ≤ P.card := by
      have : (16:ℝ)*(removed P I ps axes).card ≤ P.card := by
        linarith only [hc,a.np,mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg
          (removed P I ps axes).card)]
      exact_mod_cast this
    apply bi_integral_loss a r hi hp hh
    have ht := (hh i (mem_insert_self ..)).near
    have he : (removed P (insert i I) ps axes).card ≤
        (bad (axes i) (ps i) P).card + (removed P I ps axes).card := by
      unfold removed;rw [biUnion_insert];exact card_union_le ..
    have := card_le_card_sdiff_add_card (s := P) (t := removed P (insert i I) ps axes)
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_integral (a : BiStage P Ω C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hR : 16384 ≤ R) (hi : (I.card:ℝ) ≤ N) (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ))
    (hh : ∀ i ∈ I, Balanced (axes i) (ps i)) :
    ∃ S ⊆ P, R*((P \ S).card:ℝ) < 384 * P.card ∧ P.card ≤ 2*S.card ∧
      ∀ i ∈ I, S ⊆ common (axes i) (ps i) P := by
  have hc := bi_integral_all a r hR hi hp hh
  refine ⟨P \ removed P I ps axes,sdiff_subset,?_,?_,?_⟩
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card (show P \ (P \ removed P I ps axes) ⊆ removed P I ps axes by
        intro x hx
        exact of_not_not (fun h => (mem_sdiff.mp hx).2
          (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩))))) a.rp.le) hc
  · have hn : 2*(removed P I ps axes).card ≤ P.card := by
      have : (2:ℝ)*(removed P I ps axes).card ≤ P.card := by
        linarith only [hc,a.np,mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg
          (removed P I ps axes).card)]
      exact_mod_cast this
    have := card_le_card_sdiff_add_card (s := P) (t := removed P I ps axes)
    omega
  · intro i hm
    exact inside_avoid sdiff_subset (disjoint_left.mpr (fun _ hx hy =>
      (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hm,hy⟩)))

end Pair

end Erdos89.FinitePlace

end

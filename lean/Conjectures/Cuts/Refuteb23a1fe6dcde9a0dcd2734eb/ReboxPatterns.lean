import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxHeavy

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: joint intersections and residue classes preserve mixed rectangles.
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

variable {β : Type} [DecidableEq β] [Fintype β] {places : β → Place F.K}
    {colors : β → Bool} {X₀ : FinitePlace.Axes P F colors}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma bi_freeze_side (a : BiStage P Ω C H R Y J N K Q Z) (r : Room K Z B)
    (X₀ : FinitePlace.Axes P F colors) (places : β → Place F.K) (hu : U ⊆ P) (hv : V ⊆ P) (hed : U ×ˢ V ⊆ Ω)
    (hh : 3*(P.card:ℝ)^2 ≤ R*U.card*V.card) :
    ∃ U' ⊆ U, ((U'.image (shells U V X₀ places)).card:ℝ) ≤ Y^8 ∧
      2*U.card ≤ 3*U'.card := by
  let f := shells U V X₀ places
  let h := weighty P f (Y^8)
  let D := U.filter fun x => ¬ h x
  have hd : D ⊆ P := (filter_subset ..).trans hu
  have hc : R*D.card*V.card < (P.card:ℝ)^2 := by
    by_contra! hb
    rw [mul_assoc,← Nat.cast_mul,← card_product] at hb
    obtain ⟨A,hA,h1,h2,hc⟩ := a.compare
      ((Tiled.rect _ _).mono (a.large.trans (a.budget r))) ((product_subset_product (show D ⊆ U from filter_subset ..) Subset.rfl).trans hed) hb
    have h₁ : ∀ z ∈ A, z.1 ∈ U ×ˢ V :=
      fun _ hz => product_subset_product (filter_subset ..) (Subset.refl _) (h1 _ hz)
    have h₂ : ∀ z ∈ A, z.2 ∈ U ×ˢ V :=
      fun _ hz => product_subset_product (filter_subset ..) (Subset.refl _) (h2 _ hz)
    refine hc.not_ge (rare_cost a.toRegular hA.direct a.base
      ((pow_le_pow_right₀ a.yp₁ (by decide)).trans a.cut) f
      (fun _ hz => (mem_filter.mp (mem_product.mp (h1 _ hz)).1).2) ?_)
    intro z hz w hw he
    unfold f
    rw [shell_mark X₀ places (hA.direct.all hz) (h₁ z hz) (h₂ z hz),
      shell_mark X₀ places (hA.direct.all hw) (h₁ w hw) (h₂ w hw),he]
  refine ⟨U.filter h,filter_subset ..,?_,?_⟩
  · apply le_trans _ (occupied_card a.nonempty f (pow_nonneg a.yp.le 8))
    exact Nat.cast_le.mpr (card_le_card (image_subset_iff.mpr fun _ hx =>
      weighty.mem (mem_filter.mp hx).2 (hu (mem_filter.mp hx).1)))
  · have h₁ : 3*D.card < U.card := by
      by_contra! h'
      have hp := a.rp
      have he : (U.card:ℝ) ≤ 3*D.card := by exact_mod_cast h'
      have he' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hp.le)
        (Nat.cast_nonneg V.card)
      linarith
    have h₂ : (U.filter h).card + D.card = U.card := card_filter_add_card_filter_not h
    omega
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

variable {β : Type} [DecidableEq β] [Fintype β] {places : β → Place F.K}
    {colors : β → Bool} {X₀ : FinitePlace.Axes P F colors}

open Classes (bin_sub bin_sum)

variable {α : Type} [DecidableEq α]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_fiber_rectangle (a : BiStage P Ω C H R Y J N K Q Z) (r : Room K Z B)
    (hu : U ⊆ P) (hv : V ⊆ P) (hed : U ×ˢ V ⊆ Ω) (f g : ℂ → α)
    (hf : ((U.image f).card:ℝ) ≤ Y^8) (hg : ((V.image g).card:ℝ) ≤ Y^8)
    (hh : (P.card:ℝ)^2 ≤ R*U.card*V.card) :
    ∃ t ∈ U.image f ×ˢ V.image g,
      Bed P (Classes.bin U f t.1) (Classes.bin V g t.2) (U.image f ×ˢ V.image g)
        (fun j => Classes.bin U f j.1 ×ˢ Classes.bin V g j.2) C H K Q Z := by
  refine a.select r ?_ ?_ (fun _ _ => (bin_sub ..).trans hu) (fun _ _ => (bin_sub ..).trans hv)
    (fun _ _ => (product_subset_product (bin_sub ..) (bin_sub ..)).trans hed) ?_
  · rw [card_product,Nat.cast_mul]
    exact (mul_le_mul hf hg (Nat.cast_nonneg _) (by positivity)).trans
      ((pow_add Y 8 8).symm.le.trans (a.toJ (by decide)))
  · intro i _ j _ hn
    refine disjoint_left.mpr fun z hi hj => hn ?_
    obtain ⟨h₁,h₂⟩ := mem_product.mp hi
    obtain ⟨h₃,h₄⟩ := mem_product.mp hj
    exact Prod.ext ((Classes.mem_bin.mp h₁).2.symm.trans (Classes.mem_bin.mp h₃).2)
      ((Classes.mem_bin.mp h₂).2.symm.trans (Classes.mem_bin.mp h₄).2)
  · rw [sum_product]
    simp only [← mul_sum,bin_sum,← sum_mul,mul_assoc]
    rwa [← mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_many_patterns (a : BiStage P Ω C H R Y J N K Q Z)
    (ip : Function.Injective (prime ∘ places))
    (r : JointRoom (FinitePlace.system places ip) K Q Z B M k m)
    (hc : ∀ i, (Ideal.absNorm (places i).asIdeal:ℝ) ≤ B)
    (hu : U ⊆ P) (hv : V ⊆ P) (hed : U ×ˢ V ⊆ Ω) (f g : ℂ → α)
    (hf : ((U.image f).card:ℝ) ≤ Y^8) (hg : ((V.image g).card:ℝ) ≤ Y^8)
    (hh : (P.card:ℝ)^2 ≤ R*U.card*V.card)
    (h : ∀ i ∈ U.image f, ∀ j ∈ V.image g,
      Usable (P:=P) (Classes.bin U f i) (Classes.bin V g j) places colors T) :
    ∏ i, (prime (places i):ℝ) ≤ M^9204*T := by
  obtain ⟨t,ht,bed⟩ := bi_fiber_rectangle a r.toRoom hu hv hed f g hf hg hh
  obtain ⟨X,hX,hc'⟩ := h _ (mem_product.mp ht).1 _ (mem_product.mp ht).2
  refine (FinitePlace.Axes.test ip bed r hX hc ?_).trans
    (mul_le_mul_of_nonneg_left hc' (by positivity))
  intro i hi
  obtain ⟨X',hX',_⟩ := h _ (mem_product.mp hi).1 _ (mem_product.mp hi).2
  exact ⟨X',fun j => (hX' j).cut⟩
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

variable {β : Type} [DecidableEq β] [Fintype β] {places : β → Place F.K}
    {colors : β → Bool} {X₀ : FinitePlace.Axes P F colors}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Divided.bi_bound (h : Divided U V X₀ places)
    (a : BiStage P Ω C H R Y J N K Q Z)
    (ip : Function.Injective (prime ∘ places))
    (r : JointRoom (FinitePlace.system places ip) K Q Z B M k m)
    (hc : ∀ i, (Ideal.absNorm (places i).asIdeal:ℝ) ≤ B)
    (hu : U ⊆ P) (hv : V ⊆ P) (hed : U ×ˢ V ⊆ Ω)
    (hh : 3*(P.card:ℝ)^2 ≤ R*U.card*V.card) :
    ∏ i, (prime (places i):ℝ) ≤ M^9204 := by
  obtain ⟨U',hu',h₁,hc₁⟩ := bi_freeze_side a r.toRoom X₀ places hu hv hed hh
  obtain ⟨V',hv',h₂,hc₂⟩ := bi_freeze_side a r.toRoom X₀ places hv hu (a.graph.flip hed) (by linarith)
  have ht : (P.card:ℝ)^2 ≤ R*U'.card*V'.card := by
    have hU : 2*(U.card:ℝ) ≤ 3*U'.card := by exact_mod_cast hc₁
    have hV : 2*(V.card:ℝ) ≤ 3*V'.card := by exact_mod_cast hc₂
    have hp := mul_le_mul_of_nonneg_left (mul_le_mul hU hV (by positivity) (by positivity)) a.rp.le
    nlinarith [sq_nonneg (P.card:ℝ)]
  rw [← mul_one (M^9204)]
  refine bi_many_patterns (colors:=colors) a ip r hc (hu'.trans hu) (hv'.trans hv)
    ((product_subset_product hu' hv').trans hed) _ _ h₁ h₂ ht ?_
  intro x hx y hy
  exact h.fixed ((Classes.bin_sub ..).trans hu') ((Classes.bin_sub ..).trans hv')
    (bin_nonempty hx) (bin_nonempty hy) (q:=x) (r:=y)
    (fun _ h => (Classes.mem_bin.mp h).2) (fun _ h => (Classes.mem_bin.mp h).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_one_pattern (a : BiStage P Ω C H R Y J N K Q Z)
    (ip : Function.Injective (prime ∘ places))
    (r : JointRoom (FinitePlace.system places ip) K Q Z B M k m)
    (hc : ∀ i, (Ideal.absNorm (places i).asIdeal:ℝ) ≤ B)
    (hu : U ⊆ P) (hv : V ⊆ P) (hed : U ×ˢ V ⊆ Ω) (hh : (P.card:ℝ)^2 ≤ R*U.card*V.card)
    (hx : ∀ j, (X₀ j).Normal (places j.1) U V) :
    ∏ i, (prime (places i):ℝ) ≤ M^9204*((U.image (FinitePlace.Axes.pattern places X₀)).card:ℝ) := by
  have hb (S : Finset ℂ) : ((S.image (fun _ => ())).card:ℝ) ≤ Y^8 := by
    refine le_trans ?_ (one_le_pow₀ a.yp₁)
    rw [Nat.cast_le_one,card_le_one]
    exact fun _ _ _ _ => Subsingleton.elim ..
  refine bi_many_patterns (colors:=colors) a ip r hc hu hv hed _ _ (hb U) (hb V) hh ?_
  intro i _ j _
  exact ⟨X₀,fun j => normal_sub (hx j) (Classes.bin_sub ..) (Classes.bin_sub ..),
    Nat.cast_le.mpr (card_le_card (image_subset_image (Classes.bin_sub ..)))⟩

structure BiCampaign (P : Finset ℂ) (Ω : Finset Segment) (I : Finset ι) (ps : ι → Place F.K)
    (C H R Y J N K Q Z B M : ℝ) (k m n : ℕ) : Prop where
  stage : BiStage P Ω C H R Y J N K Q Z
  ip : Set.InjOn (prime ∘ ps) ↑I
  norm : ∀ i ∈ I, (Ideal.absNorm (ps i).asIdeal:ℝ) ≤ B
  joint : ∀ O ⊆ I, O.card ≤ n → ∀ ip : Function.Injective (prime ∘ atList ps O),
    JointRoom (FinitePlace.system (atList ps O) ip) K Q Z B M k m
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

namespace BiCampaign
variable (c : BiCampaign P Ω I ps C H R Y J N K Q Z B M k m n)
include c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma injective (ho : O ⊆ I) : Function.Injective (prime ∘ atList ps O) :=
  fun i j he => Subtype.ext (c.ip (ho i.property) (ho j.property) he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma one (ho : O ⊆ I) (hn : O.card ≤ n) (hu : U ⊆ P) (hv : V ⊆ P) (hed : U ×ˢ V ⊆ Ω)
    (hh : 3*(P.card:ℝ)^2 ≤ R*U.card*V.card)
    (h : ∀ i ∈ O, Split (F:=F) P U V (ps i)) :
    Classes.prodP ps O ≤ M^9204 := by
  obtain ⟨_,X₀,hX⟩ := split_together h
  rw [Classes.prodP_all]
  exact hX.bi_bound c.stage (c.injective ho) (c.joint _ ho hn _)
    (fun i => c.norm i (ho i.property)) hu hv hed hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def contains (X Y : ι → Finset ℂ) (z : Segment) (i : ι) := z ∈ X i ×ˢ Y i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma no_family (ho : O ⊆ I) (hu : 0 < u)
    (ha : 1 ≤ a) (hn : a ≤ n) (hR : 3*(4*u)^(a+1) ≤ R)
    (hbig : ∀ D ⊆ I, D.card = a → M^9204 < Classes.prodP ps D)
    (h : ∀ i ∈ O, ∃ U ⊆ P, ∃ V ⊆ P, (P.card:ℝ)^2 ≤ u*U.card*V.card ∧ U ×ˢ V ⊆ Ω ∧
      Split (F:=F) P U V (ps i)) : (O.card:ℝ) < 4*u*a := by
  by_contra! hlarge
  generalize hmem : M^9204 = cutoff at hbig
  have h₁ := c.stage.np
  have h₂ : 0 < (a:ℝ) := by exact_mod_cast ha
  have hn' : 0 < (O.card:ℝ) := lt_of_lt_of_le (by positivity) hlarge
  choose! X hx Y hy hh hed hs using h
  let q := contains X Y
  have hq i (hi : i ∈ O) :
      ((P ×ˢ P).card:ℝ) ≤ u * (((P ×ˢ P).filter fun z => q z i).card:ℝ) := by
    have he : X i ×ˢ Y i ⊆ (P ×ˢ P).filter fun z => q z i :=
      fun _ h => mem_filter.mpr ⟨product_subset_product (hx i hi) (hy i hi) h,h⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card he)) hu.le)
    simpa only [card_product,Nat.cast_mul,sq,mul_assoc] using hh i hi
  obtain ⟨D,hd,hm,hc⟩ := joint_intersection (f:=prime ∘ ps) (L:=P ×ˢ P) (I:=O) (q:=q) (k:=a) hu hn'
    (by rw [card_product,Nat.cast_mul]; exact mul_pos h₁ h₁) (c.ip.mono ho) hlarge hq
  let S := P.filter fun x => ∀ i ∈ D, x ∈ X i
  let T := P.filter fun y => ∀ i ∈ D, y ∈ Y i
  have hD (i) (hi : i ∈ D) : Split (F:=F) P S T (ps i) :=
    (hs i (hd hi)).sub (fun _ h => (mem_filter.mp h).2 i hi)
      (fun _ h => (mem_filter.mp h).2 i hi)
  apply (hbig D (hd.trans ho) hm).not_ge
  rw [← hmem]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < D.card by omega)
  have he : S ×ˢ T ⊆ Ω := (product_subset_product
    (show S ⊆ X i from fun _ h => (mem_filter.mp h).2 i hi)
    (show T ⊆ Y i from fun _ h => (mem_filter.mp h).2 i hi)).trans (hed i (hd hi))
  apply c.one (hd.trans ho) (hm.le.trans hn) (filter_subset ..) (filter_subset ..) he _ hD
  unfold q contains at hc
  rw [common_rectangle,card_product,card_product,Nat.cast_mul,Nat.cast_mul] at hc
  rw [sq]
  exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 3)).trans
    (by rw [← mul_assoc,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg _))
          (Nat.cast_nonneg _))

end BiCampaign
end Erdos89.Small

end

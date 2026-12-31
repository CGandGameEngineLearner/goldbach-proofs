import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxPatterns

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: opposite partners for exceptional axes and large fibers.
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_bad_rectangle (g : SplitGraph P Ω) (h : Realization P F) (hu : 1 ≤ u) (hp : 32*u < P.card)
    (hc : Chosen X p u) (hb : ¬ Typical X p u) :
    ∃ U ⊆ P, ∃ V ⊆ P, (P.card:ℝ)^2 ≤ (1024*u^2)*U.card*V.card ∧ U ×ˢ V ⊆ Ω ∧
      Split (F:=F) P U V p := by
  let Q := X.interior p P
  have h₁ : P.card/u ≤ Q.card := hc.lower
  have h₂ : P.card/u ≤ (P \ Q).card := le_of_not_gt fun h' => hb ⟨hc,h'⟩
  have hu' : 0 < u := by linarith
  have hQ : Q ⊆ P := interior_sub X p P
  have hV' : P \ Q ⊆ P := sdiff_subset
  obtain ⟨S,hS,T,hT,hS',hT',hed⟩ := g.partition hQ hV'
    (by have := card_sdiff_add_card_eq_card hQ; omega)
    (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
  have ht : 16 < S.card := by
    have : 32 < Q.card := by
      exact_mod_cast (lt_of_lt_of_le ((lt_div_iff₀ hu').mpr hp) h₁)
    omega
  obtain ⟨U,hU,V,hV,hu₀,hv₀,Y,hsep⟩ := other_coordinate (Axis.original h (!b))
    p (hS.trans hQ) ht T
  refine ⟨U,(hU.trans hS).trans hQ,V,(hV.trans hT).trans hV',?_,
    (product_subset_product hU hV).trans hed,b,X,Y,
    inside_sub (X.inside_interior p P) (hU.trans hS),fun _ hx => Axis.outside (hT (hV hx)),hsep⟩
  have h₃ : (P.card:ℝ)/u ≤ 32*U.card :=
    h₁.trans (by exact_mod_cast (show Q.card ≤ 32*U.card by omega))
  have h₄ : (P.card:ℝ)/u ≤ 32*V.card :=
    h₂.trans (by exact_mod_cast (show (P \ Q).card ≤ 32*V.card by omega))
  exact (sq (P.card:ℝ)).le.trans
    ((mul_le_mul ((div_le_iff₀ hu').mp h₃) ((div_le_iff₀ hu').mp h₄)
      (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem BiCampaign.typical (c : BiCampaign P Ω I ps C H R Y J N K Q Z B M k m n)
    (h : Realization P F) (hu : 1 ≤ u) (hp : 32*u < P.card)
    (ha : 1 ≤ a) (hn : a ≤ n) (h₀ : 4096*(a:ℝ) ≤ u)
    (hR : 3*(4*(1024*u^2))^(a+1) ≤ R)
    (hbig : ∀ D ⊆ I, D.card = a → M^9204 < Classes.prodP ps D) :
    ∃ (axes : ι → Pair P F) (O : Finset ι), O ⊆ I ∧ ((I \ O).card:ℝ) ≤ u^3 ∧
      ∀ i ∈ O, GoodAt (axes i) (ps i) u := by
  obtain ⟨axes,ha'⟩ := choose_all h ps hu (by linarith)
  let O := I.filter fun i => GoodAt (axes i) (ps i) u
  refine ⟨axes,O,filter_subset ..,?_,fun _ hi => (mem_filter.mp hi).2⟩
  have hh : (I \ O).card < 4*(1024*u^2)*a := by
    refine c.no_family (u:=1024*u^2) (a:=a) sdiff_subset (by positivity) ha hn hR ?_ ?_
    · assumption
    intro i hi
    obtain ⟨hi,hb⟩ := mem_sdiff.mp hi
    obtain ⟨b,hb⟩ := not_forall.mp (fun h' => hb (mem_filter.mpr ⟨hi,h'⟩))
    exact bi_bad_rectangle c.stage.graph h hu hp (ha' i b) hb
  exact hh.le.trans (by nlinarith [mul_le_mul_of_nonneg_right h₀ (sq_nonneg u)])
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

variable (d : GoodList I ps axes u n)
include d

namespace GoodList

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_separated (g : SplitGraph P Ω) (ho : O ⊆ I) (hn : O.card ≤ n)
    (hR : u^4 ≤ R) (hU : U ⊆ inside axes ps O) (hc : (P.card:ℝ)/u ≤ U.card) :
    ∃ S ⊆ U, ∃ V ⊆ inside axes ps O, (P.card:ℝ)^2 ≤ R*S.card*V.card ∧ S ×ˢ V ⊆ Ω ∧
      ∀ i ∈ O, ∀ b, (axes i b).Normal (ps i) S V := by
  let D := O ×ˢ (univ : Finset Bool)
  let f (j : ι × Bool) := (axes j.1 j.2).residue (ps j.1)
  have hu := d.up
  have hI : 3*P.card ≤ 4*(inside axes ps O).card := by
    have h₁ := d.inside_loss ho hn
    rw [← mul_div_assoc,le_div_iff₀ hu] at h₁
    have h₂ : (((P \ inside axes ps O).card:ℝ) + (inside axes ps O).card) = P.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (s:=inside axes ps O) inside_sub_P
    have h₃ := mul_le_mul_of_nonneg_right d.size (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card)
    have h₄ : (3:ℝ)*P.card ≤ 4*(inside axes ps O).card := by
      apply le_of_mul_le_mul_right _ hu
      linarith only [h₁,h₃,congrArg (· * u) h₂, mul_nonneg hu.le (Nat.cast_nonneg P.card)]
    exact_mod_cast h₄
  obtain ⟨U',hU',W,hW,hU'',hW',hed⟩ := g.partner (hU.trans inside_sub_P) inside_sub_P hI
  have hv : (P.card:ℝ) ≤ 4*W.card := by exact_mod_cast hW'
  have hd : (4:ℝ)^D.card ≤ u/4 := by
    have h : (4:ℝ)^D.card = overhead O.card := by
      simp [D,overhead,mul_comm]
    rw [h]
    linarith [overhead_mono hn,d.size]
  have hh : ∀ j ∈ D, ∀ t, (4:ℝ)^D.card * freq W (f j) t ≤ W.card := by
    rintro ⟨i,b⟩ hj t
    have hi := (mem_product.mp hj).1
    have h₁ : freq W (f (i,b)) t ≤ P.card/u :=
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hW.trans (inside_interior hi b))))).trans
        ((d.good i (ho hi) b).diffuse t).le
    exact (mul_le_mul hd h₁ (by unfold freq; positivity) (by positivity)).trans
      (by rw [show u/4 * (P.card/u) = (P.card:ℝ)/4 by field_simp]; linarith)
  obtain ⟨S,hS,V,hV,hs,hv',he⟩ := separate_all D f hh U'
  refine ⟨S,hS.trans hU',V,hV.trans hW,?_,(product_subset_product hS hV).trans hed,
    fun i hi b => normal_of_distinct
    (inside_sub (inside_axis hi b) ((hS.trans hU').trans hU))
    (inside_sub (inside_axis hi b) (hV.trans hW))
    (he (i,b) (mem_product.mpr ⟨hi, mem_univ _⟩))⟩
  have hS' : (P.card:ℝ)/u ≤ u*S.card := by
    have h₁ : (U.card:ℝ) ≤ 2*U'.card := by exact_mod_cast hU''
    linarith only [hc,h₁,hs,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg S.card),
      mul_nonneg hu.le (Nat.cast_nonneg S.card)]
  have hs₂ : (P.card:ℝ) ≤ u^2*S.card := ((div_le_iff₀ hu).mp hS').trans_eq (by ring)
  have hv₂ : (P.card:ℝ) ≤ u^2*V.card := hv.trans
    ((mul_le_mul_of_nonneg_left hv' (by norm_num)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [d.big]) (by positivity)))
  calc
    _ ≤ u^2*S.card*(u^2*V.card) := by rw [sq (P.card:ℝ)]; gcongr
    _ = u^4*S.card*V.card := by ring
    _ ≤ _ := by gcongr

end GoodList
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
set_option maxHeartbeats 450000 in
lemma sub (ho : O ⊆ I) : BiCampaign P Ω O ps C H R Y J N K Q Z B M k m n :=
  ⟨c.stage,c.ip.mono (coe_subset.mpr ho),fun _ hi => c.norm _ (ho hi),
    fun D hd => c.joint D (hd.trans ho)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma reserves : Reserves K Z B M k m := by
  have ho : (∅ : Finset ι) ⊆ I := empty_subset _
  exact (c.joint _ ho (by simp) (c.injective ho)).toReserves

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mp₁ : 1 ≤ M :=
  (one_le_pow₀ (show 1 ≤ Z by linarith [c.reserves.base])).trans c.reserves.extra

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mp : 0 < M := by linarith [c.mp₁]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pattern_lower (ho : O ⊆ I) (hn : O.card ≤ n)
    (hu : U ⊆ P) (hv : V ⊆ P) (hed : U ×ˢ V ⊆ Ω) (hs : (P.card:ℝ)^2 ≤ R*U.card*V.card)
    (h : ∀ i ∈ O, ∀ b, (axes i b).Normal (ps i) U V) (t : O → Bool) :
    Classes.prodP ps O ≤ M^9204*((U.image (code axes ps O t)).card:ℝ) := by
  let X₀ : FinitePlace.Axes P F t := fun j => axes j.1.val _
  have h' : ∀ j : O × Bool, (X₀ j).Normal (atList ps O j.1) U V :=
    fun j => h _ j.1.property _
  have hh := bi_one_pattern c.stage (c.injective ho) (c.joint _ ho hn _)
    (fun i => c.norm _ (ho i.property)) hu hv hed hs h'
  unfold Classes.prodP
  rw [← prod_attach, ← univ_eq_attach]
  exact hh

variable (d : GoodList I ps axes u n)
include d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma heavy (ho : O ⊆ I) (hn : O.card ≤ n) (hR : u^4 ≤ R)
    (t : O → Bool) (hu : U ⊆ inside axes ps O)
    (hb : ∀ x ∈ U, ¬ ThinAt axes ps O t M x) :
    (U.card:ℝ) ≤ P.card/u := by
  by_contra! hh
  obtain ⟨S,hS,V,hV,hs,hed,hf⟩ := d.bi_separated c.stage.graph ho hn hR hu hh.le
  have he := c.pattern_lower ho hn (hS.trans (hu.trans inside_sub_P)) (hV.trans inside_sub_P)
    hed hs hf t
  have hm := c.mp
  have hp := Classes.prime_product_pos ps O
  let A := inside axes ps O
  let f := code axes ps O t
  have hsplit : M^9204 = (M^78)^118 := by
    rw [← pow_mul,show (78:ℕ)*118 = 9204 by decide]
  rw [hsplit] at he
  simp only [ThinAt,hsplit] at hb
  have hm' : 0 < 2*(M^78)^118 := by positivity
  have hsub : S.image f ⊆ occupied A f (Classes.prodP ps O / (2*(M^78)^118)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_image_of_mem _ (hu (hS hx)),?_⟩
    rw [← mul_div_assoc, le_div_iff₀ hm']
    have ha : (A.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card inside_sub_P)
    exact (mul_le_mul_of_nonneg_right ha hm'.le).trans (le_of_not_ge (hb x (hS hx)))
  have ha : 0 < A.card := by
    have h' : 0 < (A.card:ℝ) := by linarith [c.stage.np,d.inside_size ho hn]
    exact_mod_cast h'
  have ht := (Nat.cast_le.mpr (card_le_card hsub)).trans (occupied_card ha f (by positivity))
  have hf' := he.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ hm'] at hf'
  nlinarith only [hf', mul_pos hp (show 0 < (M^78)^118 by positivity)]

end BiCampaign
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
variable (d : GoodList I ps axes u n)
include c d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma safe_loss (ho : O ⊆ I) (hn : O.card ≤ n) (hR : u^4 ≤ R) :
    ((P \ safe axes ps O M).card:ℝ) ≤ 3*overhead n*(P.card/u) := by
  have hu := d.up
  have hb : ((inside axes ps O \ safe axes ps O M).card:ℝ) ≤ overhead n*(P.card/u) := by
    apply (Classes.by_options (I:=O.powerset)
      (fun x D => ∃ t, ¬ ThinAt axes ps D t M x) (X:=2^n*(P.card/u)) ?_ ?_).trans
    · rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc (2:ℝ)^O.card * 2^n
        _ ≤ (2:ℝ)^n * 2^n := by gcongr; norm_num
        _ = (2:ℝ)^(2*n) := by rw [two_mul,pow_add]
        _ ≤ (4:ℝ)^(2*n) := by gcongr; norm_num
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      by_contra! h
      exact hx' (mem_filter.mpr ⟨hx, fun D hd => h D (mem_powerset.mpr hd)⟩)
    intro D hd A hA h
    have hd := mem_powerset.mp hd
    have hl := (card_le_card hd).trans hn
    apply (Classes.by_options (I:=(univ : Finset (D → Bool))) (X:=(P.card:ℝ)/u)
      (fun x t => ¬ ThinAt axes ps D t M x) (D:=A) ?_ ?_).trans
    · simp only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
        Nat.cast_pow,Nat.cast_ofNat]
      gcongr
      norm_num
    · intro x hx
      obtain ⟨t,ht⟩ := h x hx
      exact ⟨t,mem_univ _,ht⟩
    · exact fun t _ S hS => c.heavy d (hd.trans ho) hl hR t
        (hS.trans (hA.trans (sdiff_subset.trans (inside_anti hd))))
  exact (loss_trans (d.inside_loss ho hn) hb).trans_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma partner_loss (ho : O ⊆ I) (hn : O.card ≤ n) (hR : u^4 ≤ R) (x : ℂ) :
    ((P \ partner axes ps O M x).card:ℝ) ≤ 5*overhead n*(P.card/u) := by
  have hb : ((safe axes ps O M \ partner axes ps O M x).card:ℝ) ≤
      2*overhead n*(P.card/u) := by
    apply d.total ho hn (fun i b y => (axes i b).residue (ps i) y = (axes i b).residue (ps i) x)
    · intro y hy
      obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
      by_contra! h
      exact hy' (mem_filter.mpr ⟨hy,fun i hi b => (h i hi b).symm⟩)
    intro i hi b A hA h
    have he : A ⊆ ((axes i b).interior (ps i) P).filter fun y =>
        (axes i b).residue (ps i) y = (axes i b).residue (ps i) x :=
      fun _ hy => mem_filter.mpr ⟨inside_interior hi b (safe_inside (mem_sdiff.mp (hA hy)).1),h _ hy⟩
    exact (Nat.cast_le.mpr (card_le_card he)).trans ((d.good i (ho hi) b).diffuse _).le
  exact (loss_trans (c.safe_loss d ho hn hR) hb).trans_eq (by ring)

end BiCampaign
end Erdos89.Small

end

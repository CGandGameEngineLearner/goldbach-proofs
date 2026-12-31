import Mathlib
import Conjectures.Erdos.P89.DoubleStep

/- SPDX-License-Identifier: Apache-2.0
Based on Liam Price's Erdős problem 89, as adapted to 4.36.0 by Goldbach.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
The selection and window arguments adapt LabelAction and DoubleStep.
The edge restriction and the estimate on a single color of removed points are new.
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Local
open Motion
variable {P A B U V : Finset ℂ} {Ω D E : Finset Segment}
    {H K W M R J Q d : ℝ}
    {ι : Type*} [DecidableEq ι] {I : Finset ι} {F : ι → Finset Segment}

def CrossLaw (P : Finset ℂ) (Ω : Finset Segment) (H K W d : ℝ) : Prop :=
  ∀ D ⊆ Ω, Tiled D K → (P.card:ℝ)^2 ≤ W * D.card → Many P H d D D

def RichRows (P : Finset ℂ) (H R d : ℝ) : Prop :=
  ∀ U ⊆ P, (P.card:ℝ) ≤ U.card * R → Many P H d (U ×ˢ P) (U ×ˢ P)

set_option maxHeartbeats 450000 in
theorem Tiled.cut (h : Tiled D K) (A B : Finset ℂ) :
    Tiled (D ∩ (A ×ˢ B)) K := by
  induction h with
  | rect X Y =>
    have he : (X ×ˢ Y) ∩ (A ×ˢ B) = (X ∩ A) ×ˢ (Y ∩ B) := by
      ext p
      simp only [mem_inter,mem_product]
      tauto
    rw [he]
    exact .rect _ _
  | empty => rw [empty_inter]; exact .empty
  | mono _ h ih => exact ih.mono h
  | join _ _ h ih jh =>
    have he (X Y Z : Finset Segment) : (X ∪ Y) ∩ Z = (X ∩ Z) ∪ (Y ∩ Z) := by
      ext p
      simp only [mem_inter,mem_union]
      tauto
    rw [he]
    exact ih.join jh (h.mono inter_subset_left inter_subset_left)

set_option maxHeartbeats 450000 in
theorem CrossLaw.rows (h : CrossLaw P Ω H K W d)
    (ha : A ⊆ P) (hb : B ⊆ P) (hu : P ⊆ A ∪ B) (he : A.card = B.card)
    (h₁ : A ×ˢ B ⊆ Ω) (h₂ : B ×ˢ A ⊆ Ω)
    (hk : 1 ≤ K) (hw : 4*R ≤ W) (hr : 0 ≤ R) :
    RichRows P H R d := by
  intro U hU hsize
  have hP := (card_le_card hu).trans (card_union_le _ _)
  have hu' : U ⊆ (U ∩ A) ∪ (U ∩ B) := by
    intro x hx
    rcases mem_union.mp (hu (hU hx)) with h'|h'
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hx,h'⟩))
    exact mem_union.mpr (.inr (mem_inter.mpr ⟨hx,h'⟩))
  have hU' := (card_le_card hu').trans (card_union_le _ _)
  have lift (X Y : Finset ℂ) (hx : X ⊆ U) (hy : Y ⊆ P) (ho : X ×ˢ Y ⊆ Ω)
      (hX : U.card ≤ 2*X.card) (hY : P.card ≤ 2*Y.card) :
      Many P H d (U ×ˢ P) (U ×ˢ P) := by
    have hX' : (U.card:ℝ) ≤ 2*X.card := by exact_mod_cast hX
    have hY' : (P.card:ℝ) ≤ 2*Y.card := by exact_mod_cast hY
    have harea : (P.card:ℝ)^2 ≤ W * (X ×ˢ Y).card := by
      rw [card_product,Nat.cast_mul,sq]
      calc
        _ ≤ (2*X.card*R)*(2*Y.card) := mul_le_mul
          (hsize.trans (mul_le_mul_of_nonneg_right hX' hr)) hY' (by positivity) (by positivity)
        _ = 4*R*((X.card:ℝ)*Y.card) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hw (by positivity)
    obtain ⟨S,hs,hs₁,hs₂,hs'⟩ := h _ ho ((Tiled.rect X Y).mono hk) harea
    exact ⟨S,hs,fun z hz => product_subset_product hx hy (hs₁ z hz),
      fun z hz => product_subset_product hx hy (hs₂ z hz),hs'⟩
  rcases le_total (U ∩ A).card (U ∩ B).card with h'|h'
  · exact lift _ _ inter_subset_left ha ((product_subset_product inter_subset_right
      (Subset.refl A)).trans h₂) (by omega) (by omega)
  exact lift _ _ inter_subset_left hb ((product_subset_product inter_subset_right
    (Subset.refl B)).trans h₁) (by omega) (by omega)

variable {B₀ : ℝ}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem CrossLaw.select (l : CrossLaw P Ω H K W M)
    (ho : (I:Set ι).PairwiseDisjoint F)
    (hu : ∀ i ∈ I, F i ⊆ Ω)
    (hd : 0 ≤ d) (hk : 0 ≤ J) (hw : 0 ≤ W) (hq : 0 < Q)
    (h₁ : (I.card:ℝ)^2 * d ≤ M) (h₂ : (I.card:ℝ)*J ≤ K)
    (hm : 0 ≤ B₀)
    (h₃ : (P.card:ℝ)^2 * Q ≤ W * (∑ i ∈ I, ((F i).card:ℝ)) - W*I.card*B₀) :
    ∃ i ∈ I, B₀ ≤ (F i).card ∧ Tests P H J Q d (F i) I F := by
  by_contra! h
  have h₀ : ∀ i ∈ I, ∃ E ⊆ F i, Tiled E J ∧ (↑(F i).card:ℝ) ≤ Q * E.card+B₀ ∧
      ∀ j ∈ I, ¬Many P H d E (F j) := by
    intro i hi
    by_cases hb : B₀ ≤ (F i).card
    · have hh := h i hi hb
      unfold Tests at hh
      push Not at hh
      obtain ⟨E,hE,ht,he,hj⟩ := hh
      exact ⟨E,hE,ht,he.trans (le_add_of_nonneg_right hm),hj⟩
    · refine ⟨∅,empty_subset _,Tiled.empty.mono hk,by simpa using (le_of_not_ge hb),?_⟩
      rintro j _ ⟨A,-,he,-,hA⟩
      have := eq_empty_of_forall_notMem (s:=A) fun z hz => notMem_empty _ (he z hz)
      rw [this,card_empty,Nat.cast_zero] at hA
      exact hd.not_gt hA
  choose! E he ht ha hj using h₀
  have ho' : (I:Set ι).PairwiseDisjoint E := ho.mono_on fun _ hi => he _ hi
  have hs : I.biUnion E ⊆ Ω :=
    biUnion_subset.mpr fun _ hi => (he _ hi).trans (hu _ hi)
  have hx := l _ hs ((Tiled.biUnion ho' ht).mono h₂)
  have ha' := sum_le_sum ha
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at ha'
  have hf : (P.card:ℝ)^2 ≤ W*(I.biUnion E).card := by
    rw [card_biUnion ho',Nat.cast_sum]
    exact le_of_mul_le_mul_right (by linarith only [h₃,mul_le_mul_of_nonneg_left ha' hw]) hq
  have hl : Many P H M (I.biUnion E) (I.biUnion F) := by
    obtain ⟨A,a,hu,hv,hA⟩ := hx hf
    exact ⟨A,a,hu,fun _ hz => biUnion_mono he (hv _ hz),hA⟩
  obtain ⟨i,hi,j,hj',hij⟩ := hl.localize h₁
  exact hj i hi j hj' hij

end Erdos89.Local

namespace Erdos89.Classes
open Symmetry Spin Motion FinitePlace Erdos89.Lattice

variable {P U A : Finset ℂ} {C Z w H R M Y : ℝ}
    {F : StableField} {ι : Type} [DecidableEq ι] {ps : ι → Place F.K}
    {axes : ι → Pair P F} {I : Finset ι} {m : ℕ} {t : ℝ}

set_option maxHeartbeats 450000 in
theorem row_upper {T : Finset Comparison} (h : Local.Good P H T)
    (hs : ∀ z ∈ T, z.1 ∈ A ×ˢ P) (ht : ∀ z ∈ T, z.2 ∈ A ×ˢ P) :
    (T.card:ℝ) ≤ ∑ g ∈ T.image ofPair, num false A A g * Motion.mass P g := by
  have h' (z) (hz : z ∈ T) := mem_product.mp (hs z hz)
  have h'' (z) (hz : z ∈ T) := mem_product.mp (ht z hz)
  simpa only [pop_sq,num_false] using motion_fibers h.all
    (fun z hz => mem_image_of_mem ofPair hz) (fun _ => A ×ˢ A) (fun _ => P ×ˢ P)
    (fun z hz => mem_product.mpr ⟨(h' z hz).1,(h'' z hz).1⟩)
    (fun z hz => mem_product.mpr ⟨(h' z hz).2,(h'' z hz).2⟩)

set_option maxHeartbeats 700000 in
theorem Reduced.few_cross (h : Reduced P U U A Z w H) (a : Local.Regular P C H)
    (hc : 1 ≤ C) (hu : U ⊆ P)
    (hz : 1024 ≤ Z) (hw : Z^1024 ≤ w) (hn : w^80 ≤ P.card)
    (hs : w^40 ≤ H) (_hR : 0 ≤ R) (hy : 0 < Y) (hz' : 192*Y^2 ≤ Z)
    (hl : Local.RichRows P H R (Local.scale P C/Y)) :
    ((U \ A).card:ℝ)*R < P.card := by
  by_contra! hh
  obtain ⟨T,ht,h1,h2,ht'⟩ := hl _ (sdiff_subset.trans hu) hh
  have hm := ht.direct.mid_image
  have h₁ := h.cost a hc hu hz hw hn hs hm
  have h₂ := a.sparse.second a.pos (fun _ hg => (hm _ hg).1)
    (fun _ hg => (a.size.trans (middle_num a.size (hm _ hg)).1).trans (hm _ hg).2.1)
  have h₃ : (T.card:ℝ)^2 ≤ 12 * Local.scale P C / Z * (16 * Local.scale P C) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (row_upper ht.direct h1 h2) 2).trans
    apply Board.weight_cs h₁
    exact h₂.trans_eq (by unfold Local.scale; ring)
  have hp : 0 < Z := by linarith
  have hn' := Local.scale_nn P a.pos
  apply ht'.not_ge
  apply le_of_sq_le_sq _ (div_nonneg hn' hy.le)
  refine h₃.trans ?_
  rw [div_mul_eq_mul_div,div_pow,div_le_div_iff₀ hp (sq_pos_of_pos hy)]
  linarith only [mul_le_mul_of_nonneg_left hz' (sq_nonneg (Local.scale P C))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem box_classes_cross {J₀ : ℝ} {k : ℕ} (a : Windows m P.card Z t H M)
    (h : Normalized P U I ps axes J₀) (hs : t^100 ≤ J₀)
    (hp : ∀ i ∈ I, t^100 ≤ (prime (ps i):ℝ)) (hk : M ≤ (t^100)^(2^k))
    (hc : 1 ≤ C) (hR : 0 ≤ R) (reg : Local.Regular P C H)
    (hy : 0 < Y) (hz : 192*Y^2 ≤ Z)
    (hl : Local.RichRows P H R (Local.scale P C/Y)) :
    ∃ B ⊆ U, ((U \ B).card:ℝ)*R < P.card ∧ Complete B axes ps I m k M Z := by
  obtain ⟨_,B,_,_,hb,hcomp,hred⟩ := large_classes a h hs hp hk
  let v := M^((1:ℝ)/100)
  have hm := a.1.mp
  have he : v^100 = M := by
    unfold v
    rw [← rpow_mul_natCast hm.le]
    norm_num
  have hv : 0 < v := by unfold v; positivity
  have ht : t ≤ v := (pow_le_pow_iff_left₀ a.1.wp.le hv.le (by decide : 100 ≠ 0)).mp
    (a.1.large.trans_eq he.symm)
  have hv' := a.2 v ht he.le
  exact ⟨B,hb,(hred v hv.le he.ge).few_cross reg hc h.sub (by linarith [hv'.base])
    hv'.far hv'.room ((pow_le_pow_right₀ hv'.w1 (by decide)).trans hv'.start) hR hy hz hl,hcomp⟩

end Erdos89.Classes
end

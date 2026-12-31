import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.Basic
import Conjectures.Erdos.P89.Scale

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Projection and Scale modules
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include restricting the distance comparison graph to pairs of opposite
colours and using two rounds of the circle-centre argument.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
namespace Scale
open Motion Real

variable {P : Finset ℂ} {q C : ℝ}

structure CrossData (P : Finset ℂ) where
  A : Finset ℂ
  B : Finset ℂ
  whole : P = A ∪ B
  disjoint : Disjoint A B
  balance : A.card = B.card
  small : ((256 * Cross661.count A B : ℕ) : ℝ) * √(L P.card) ≤ P.card

def Bip (P : Finset ℂ) : Prop := Nonempty (CrossData P)

def Bip.data (hp : Bip P) : CrossData P := Classical.choice hp

structure BiRegime (P : Finset ℂ) (q C : ℝ) : Prop extends Large P.card q C where
  ratio_le : Bip P
  incidences : SparseCount C

namespace CrossData
variable (c : CrossData P) {S T U : Finset ℂ} {R V : Finset Segment}

def bill : ℕ := 256 * Cross661.count c.A c.B

def edges : Finset Segment := c.A ×ˢ c.B ∪ c.B ×ˢ c.A

def pick (R : Finset Segment) : Finset Segment := R ∩ c.edges

theorem subA : c.A ⊆ P := (show c.A ⊆ c.A ∪ c.B from subset_union_left).trans
  (le_of_eq c.whole.symm)

theorem subB : c.B ⊆ P := (show c.B ⊆ c.A ∪ c.B from subset_union_right).trans
  (le_of_eq c.whole.symm)

theorem countP : P.card = c.A.card + c.B.card := by
  exact (congrArg Finset.card c.whole).trans (card_union_of_disjoint c.disjoint)

theorem card_split (hs : S ⊆ P) :
    S.card = (S ∩ c.A).card + (S ∩ c.B).card := by
  have h : S = S ∩ c.A ∪ S ∩ c.B := by
    ext x
    simp only [mem_union,mem_inter]
    constructor
    · intro hx
      have hx' : x ∈ c.A ∪ c.B := (show P ⊆ c.A ∪ c.B from le_of_eq c.whole) (hs hx)
      exact (mem_union.mp hx').imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
    · rintro (⟨hx,_⟩ | ⟨hx,_⟩) <;> exact hx
  exact (congrArg Finset.card h).trans (card_union_of_disjoint
    (Disjoint.mono inter_subset_right inter_subset_right c.disjoint))

theorem edges_subset : c.edges ⊆ P.offDiag := by
  intro p hp
  rcases mem_union.mp hp with h | h
  · obtain ⟨ha,hb⟩ := mem_product.mp h
    exact mem_offDiag.mpr ⟨c.subA ha,c.subB hb,fun e =>
      Finset.disjoint_left.mp c.disjoint (e ▸ ha) hb⟩
  · obtain ⟨hb,ha⟩ := mem_product.mp h
    exact mem_offDiag.mpr ⟨c.subB hb,c.subA ha,fun e =>
      Finset.disjoint_left.mp c.disjoint ha (e ▸ hb)⟩

theorem pick_mono (h : R ⊆ V) : c.pick R ⊆ c.pick V :=
  fun _ hp => mem_inter.mpr ⟨h (mem_inter.mp hp).1,(mem_inter.mp hp).2⟩

theorem pick_sub (R : Finset Segment) : c.pick R ⊆ R := inter_subset_left

theorem pick_prod (S T : Finset ℂ) :
    (c.pick (S ×ˢ T)).card = (S ∩ c.A).card * (T ∩ c.B).card +
      (S ∩ c.B).card * (T ∩ c.A).card := by
  have h : c.pick (S ×ˢ T) = (S ∩ c.A) ×ˢ (T ∩ c.B) ∪ (S ∩ c.B) ×ˢ (T ∩ c.A) := by
    ext p
    simp only [pick,edges,mem_union,mem_inter,mem_product]
    tauto
  rw [h,card_union_of_disjoint,card_product,card_product]
  exact Finset.disjoint_left.mpr fun p h₁ h₂ => Finset.disjoint_left.mp c.disjoint
    (mem_inter.mp (mem_product.mp h₁).1).2 (mem_inter.mp (mem_product.mp h₂).1).2

theorem dense_prod (hs : S ⊆ P) (ht : T ⊆ P) (hl : 3 * P.card ≤ 4 * S.card) :
    P.card * T.card ≤ 4 * (c.pick (S ×ˢ T)).card := by
  have h₁ := c.card_split hs
  have h₂ := c.countP
  have h₃ := c.balance
  have h₄ : (S ∩ c.A).card ≤ c.A.card := card_le_card inter_subset_right
  have h₅ : (S ∩ c.B).card ≤ c.B.card := card_le_card inter_subset_right
  have ha : P.card ≤ 4 * (S ∩ c.A).card := by omega
  have hb : P.card ≤ 4 * (S ∩ c.B).card := by omega
  rw [c.pick_prod,c.card_split ht,mul_add,add_comm (P.card * _),mul_add,← mul_assoc,← mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)

theorem gap_prod (hs : S ⊆ P) (ht : T ⊆ P) (hl : P.card ≤ 2 * S.card)
    (hd : Disjoint S T) : T.card ^ 2 ≤ 2 * (c.pick (T ×ˢ S)).card := by
  have aux (U : Finset ℂ) : (S ∩ U).card + (T ∩ U).card ≤ U.card := by
    rw [← card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_left hd)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have h₁ := c.card_split hs
  have h₂ := c.countP
  have h₃ := c.balance
  have h₄ := aux c.A
  have h₅ := aux c.B
  have ha : (T ∩ c.A).card ≤ (S ∩ c.B).card := by omega
  have hb : (T ∩ c.B).card ≤ (S ∩ c.A).card := by omega
  rw [c.pick_prod,c.card_split ht]
  have hx := Nat.cast_le (α:=ℝ) |>.mpr (Nat.mul_le_mul_left (T ∩ c.A).card ha)
  have hy := Nat.cast_le (α:=ℝ) |>.mpr (Nat.mul_le_mul_left (T ∩ c.B).card hb)
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast at hx hy ⊢
  nlinarith [sq_nonneg (((T ∩ c.A).card : ℝ) - (T ∩ c.B).card)]

theorem cs_on (h : R ⊆ c.edges) :
    (R.card:ℝ)^2 ≤ (c.bill:ℝ) * (comparisons R lengthOf).card := by
  have hm : ∀ p ∈ R, lengthOf p ∈ Cross661.lengths c.A c.B := by
    intro p hp
    rcases mem_union.mp (h hp) with ha | hb
    · exact Cross661.mem_lengths.mpr ⟨_,(mem_product.mp ha).1,_,(mem_product.mp ha).2,rfl⟩
    exact Cross661.mem_lengths.mpr ⟨_,(mem_product.mp hb).2,_,(mem_product.mp hb).1,dist_comm _ _⟩
  have hb : (Cross661.lengths c.A c.B).card ≤ c.bill := by
    unfold bill Cross661.count
    omega
  exact_mod_cast (comparisons_cs hm).trans (Nat.mul_le_mul_right _ hb)

theorem cs16 (R : Finset Segment) :
    (16 * (c.pick R).card : ℝ)^2 ≤ (c.bill:ℝ) * (comparisons R lengthOf).card := by
  have hm : ∀ p ∈ c.pick R, lengthOf p ∈ Cross661.lengths c.A c.B := by
    intro p hp
    rcases mem_union.mp (mem_inter.mp hp).2 with ha | hb
    · exact Cross661.mem_lengths.mpr ⟨_,(mem_product.mp ha).1,_,(mem_product.mp ha).2,rfl⟩
    exact Cross661.mem_lengths.mpr ⟨_,(mem_product.mp hb).2,_,(mem_product.mp hb).1,dist_comm _ _⟩
  have hc := (comparisons_cs hm).trans (Nat.mul_le_mul_left _
    (card_le_card (comparisons_mono (c.pick_sub R) lengthOf)))
  unfold bill Cross661.count
  rw [mul_pow]
  have h := Nat.mul_le_mul_left 256 hc
  rw [← mul_assoc] at h
  norm_num only [show (16:ℝ)^2 = 256 by norm_num]
  exact_mod_cast h

theorem cs (R : Finset Segment) :
    ((c.pick R).card:ℝ)^2 ≤ (c.bill:ℝ) * (comparisons R lengthOf).card := by
  apply (c.cs_on (R:=c.pick R) inter_subset_right).trans
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (comparisons_mono (c.pick_sub R) lengthOf))) (Nat.cast_nonneg _)

end CrossData

theorem Large.bi_distances (h : Large P.card q C) (hp : Bip P) :
    Cap hp.data.bill (Real.log P.card - 50*q) := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [exp_sub,← h.card]
  have ht := hp.data.small
  rw [h.log,← Real.exp_half,show 100*q/2 = 50*q by ring] at ht
  exact (le_div_iff₀ (exp_pos _)).mpr ht

end Scale

open Filter in
def BiDegree : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → Scale.Bip P →
    FieldModel P (100 * W n ^ 2)

namespace Beck
open Scale
variable {P : Finset ℂ} {E : Subfield ℂ} {f : ℂ →ₗ[E] ℂ}

set_option maxHeartbeats 2000000 in
theorem cross_force (hf : Faithful P f) (he : Stable E) (g : Motion)
    {U V : Finset ℂ} (hv : V ⊆ P)
    (hh : 2 * Cross661.count U V < (sectionOf P f g ∩ U).card) :
    V ⊆ sectionOf P f g := by
  intro z hz
  by_contra h
  have hd : ∀ x ∈ sectionOf P f g ∩ U, dist z x ∈ Cross661.lengths U V := by
    intro x hx
    exact Cross661.mem_lengths.mpr ⟨x,(mem_inter.mp hx).2,z,hz,dist_comm _ _⟩
  apply hh.not_ge
  unfold Cross661.count
  apply card_le_mul_card_image_of_maps_to hd
  intro d _
  by_contra! hm
  obtain ⟨x,hx,y,hy,w,hw,hxy,hxw,hyw⟩ := two_lt_card.mp hm
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  have hx₀ := (mem_inter.mp hx).1
  have hy₀ := (mem_inter.mp hy).1
  have hz' := center_ratio he hxy hxw hyw (hf.line hx₀ hy₀ (mem_inter.mp hw).1)
    (hx'.trans hy'.symm) (hx'.trans hw'.symm)
  exact h (mem_section.mpr ⟨hv hz,on_graph (mem_section.mp hx₀).2 (mem_section.mp hy₀).2 hxy hz'⟩)

set_option maxHeartbeats 2000000 in
theorem bi_section_cap (c : CrossData P) (hP : 2 ≤ P.card) (hf : Faithful P f)
    (he : Stable E) (hp : ¬Over P E) (g : Motion) :
    (sectionOf P f g).card ≤ 2*c.bill := by
  by_contra! hh
  have hs : sectionOf P f g ⊆ P := fun _ h => (mem_section.mp h).1
  have hn := c.card_split hs
  have hab := c.balance
  have h₁ : (sectionOf P f g ∩ c.A).card ≤ c.A.card := card_le_card inter_subset_right
  have h₂ : (sectionOf P f g ∩ c.B).card ≤ c.B.card := card_le_card inter_subset_right
  have hd := Cross661.comm c.A c.B
  unfold CrossData.bill at hh
  have hall : P ⊆ sectionOf P f g := by
    have hA : c.A ⊆ sectionOf P f g := by
      apply cross_force hf he g (U:=c.B) c.subA
      by_cases ha : 2 * Cross661.count c.A c.B < (sectionOf P f g ∩ c.A).card
      · have hb := cross_force hf he g c.subB ha
        rw [inter_eq_right.mpr hb]
        omega
      omega
    have hB : c.B ⊆ sectionOf P f g := by
      apply cross_force hf he g (U:=c.A) c.subB
      rw [inter_eq_right.mpr hA]
      omega
    exact (show P ⊆ c.A ∪ c.B from le_of_eq c.whole).trans (union_subset hA hB)
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (show 1 < P.card by omega)
  apply hp
  refine ⟨(b-a)⁻¹,-((b-a)⁻¹*a),inv_ne_zero (sub_ne_zero.mpr hne.symm),?_⟩
  intro z hz
  rw [← sub_eq_add_neg,← mul_sub,inv_mul_eq_div]
  exact hf.line (hall ha) (hall hb) (hall hz)

end Beck
end Erdos89
end

import Mathlib
import Conjectures.Erdos.P89.WideField
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorField
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.CrossHeightChart

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Based on Conjectures.Erdos.P89.LocalCountable, ScaleTuple and WideField.
The chosen colors are retained under restrictions and changes of coordinates.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress.CrossHeight
open Motion Erdos89.Scale

variable {P V A B Q R : Finset ℂ} {n : ℕ} {f : ℂ → ℂ} {x u v : ℂ}

structure Colored (P A B : Finset ℂ) : Prop where
  whole : P = A ∪ B
  disjoint : Disjoint A B
  balance : A.card = B.card

def score (P A B : Finset ℂ) : ℝ :=
  ((256 * Cross661.count A B : ℕ) : ℝ) * √(L P.card) / P.card

theorem score_nonneg (P A B : Finset ℂ) : 0 ≤ score P A B := by
  unfold score
  positivity

namespace Colored

theorem subA (c : Colored P A B) : A ⊆ P := by rw [c.whole]; exact subset_union_left

theorem subB (c : Colored P A B) : B ⊆ P := by rw [c.whole]; exact subset_union_right

theorem card (c : Colored P A B) : P.card = A.card + B.card := by
  rw [c.whole, card_union_of_disjoint c.disjoint]

theorem edges (c : Colored P A B) : A ×ˢ B ⊆ P.offDiag := by
  intro s hs
  obtain ⟨ha, hb⟩ := mem_product.mp hs
  exact mem_offDiag.mpr ⟨c.subA ha, c.subB hb,
    fun e => Finset.disjoint_left.mp c.disjoint ha (e.symm ▸ hb)⟩

def data (c : Colored P A B) (hn : 0 < P.card) (h : score P A B ≤ 1) :
    Scale.CrossData P :=
  ⟨A, B, c.whole, c.disjoint, c.balance, by
    simpa only [one_mul] using (div_le_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr hn)).mp h⟩

theorem bip (c : Colored P A B) (hn : 0 < P.card) (h : score P A B ≤ 1) : Scale.Bip P :=
  ⟨c.data hn h⟩

theorem image (c : Colored P A B) (hi : Set.InjOn f (P : Set ℂ)) :
    Colored (P.image f) (A.image f) (B.image f) := by
  refine ⟨by rw [c.whole, image_union], Finset.disjoint_left.mpr ?_, ?_⟩
  · intro z hz hz'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨q, hq, e⟩ := mem_image.mp hz'
    have hqp := hi (c.subB hq) (c.subA hp) e
    exact Finset.disjoint_left.mp c.disjoint hp (hqp ▸ hq)
  · have ha : Set.InjOn f (A : Set ℂ) := fun _ h _ h' => hi (c.subA h) (c.subA h')
    have hb : Set.InjOn f (B : Set ℂ) := fun _ h _ h' => hi (c.subB h) (c.subB h')
    rw [card_image_of_injOn ha, card_image_of_injOn hb, c.balance]

theorem preserves (c : Colored P A B) (hf : Model.Preserves P f) :
    Cross661.count (A.image f) (B.image f) ≤ Cross661.count A B := by
  let g (s : Segment) := dist (f s.1) (f s.2)
  have h : Cross661.lengths (A.image f) (B.image f) ⊆ (A ×ˢ B).image g := by
    intro d hd
    obtain ⟨p, hp, q, hq, rfl⟩ := Cross661.mem_lengths.mp hd
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩
  apply (card_le_card h).trans
  change ((A ×ˢ B).image g).card ≤ ((A ×ˢ B).image lengthOf).card
  exact Classes.image_refine fun s hs t ht e =>
    hf (s, t) (mem_comparisons.mpr ⟨c.edges hs, c.edges ht, e⟩)

theorem image_score (c : Colored P A B) (hi : Set.InjOn f (P : Set ℂ))
    (hf : Model.Preserves P f) :
    score (P.image f) (A.image f) (B.image f) ≤ score P A B := by
  unfold score
  rw [card_image_of_injOn hi]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_left 256 (c.preserves hf)))
      (sqrt_nonneg _)) (Nat.cast_nonneg _)

theorem score_half (c : Colored P A B) (hQ : Q ⊆ A) (hR : R ⊆ B)
    (hn : 0 < P.card) (hsize : P.card ≤ 2 * (Q ∪ R).card) :
    score (Q ∪ R) Q R ≤ 2 * score P A B := by
  have hsub : Q ∪ R ⊆ P := union_subset (hQ.trans c.subA) (hR.trans c.subB)
  have hqr : 0 < (Q ∪ R).card := by omega
  have hL := sqrt_le_sqrt (L_mono hqr (card_le_card hsub))
  have hcount : ((256 * Cross661.count Q R : ℕ) : ℝ) ≤ (256 * Cross661.count A B : ℕ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_left 256 (Cross661.mono hQ hR))
  have hprice := mul_le_mul hcount hL (sqrt_nonneg _) (Nat.cast_nonneg _)
  have h1 : (P.card : ℝ) ≤ 2 * (Q ∪ R).card := by exact_mod_cast hsize
  apply le_of_mul_le_mul_right _ (show 0 < ((Q ∪ R).card : ℝ) by positivity)
  calc
    _ ≤ score P A B * P.card := by
      rw [score, score, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
      exact hprice
    _ ≤ _ := by
      rw [mul_right_comm 2]
      nlinarith only [mul_le_mul_of_nonneg_left h1 (score_nonneg P A B)]

theorem restrict (c : Colored P A B) (hQ : Q ⊆ A) (hR : R ⊆ B) (he : Q.card = R.card) :
    Colored (Q ∪ R) Q R :=
  ⟨rfl, Disjoint.mono hQ hR c.disjoint, he⟩

theorem affine (c : Colored P A B) (hu : u ≠ 0) (v : ℂ) :
    Colored (copy P u v) (copy A u v) (copy B u v) :=
  c.image (affine_inj hu v).injOn

theorem affine_score (c : Colored P A B) (hu : u ≠ 0) (v : ℂ) :
    score (copy P u v) (copy A u v) (copy B u v) ≤ score P A B :=
  c.image_score (affine_inj hu v).injOn (affine_preserves _ _)

end Colored

/- Lowering one side to match the other can preserve a specified point. -/
theorem trim_at (h : Q ⊆ A) (hx : x ∈ A) (hn : 0 < n) (hsize : n ≤ Q.card) :
    ∃ V ⊆ A, x ∈ V ∧ V.card = n ∧ V ⊆ insert x Q := by
  have he : n - 1 ≤ (Q.erase x).card :=
    (Nat.sub_le_sub_right hsize 1).trans pred_card_le_card_erase
  obtain ⟨S, hS, hSn⟩ := exists_subset_card_eq he
  have hxS : x ∉ S := fun h => notMem_erase x Q (hS h)
  have hs : S ⊆ Q := hS.trans (erase_subset _ _)
  refine ⟨insert x S, insert_subset hx (hs.trans h), mem_insert_self .., ?_, ?_⟩
  · rw [card_insert_of_notMem hxS, hSn]
    omega
  · exact insert_subset_insert x hs

theorem balance_after_deletion (c : Colored P A B)
    (h : ((P \ V).card : ℝ) ≤ 1 / 4 * P.card) :
    ∃ Q ⊆ A, ∃ R ⊆ B, Colored (Q ∪ R) Q R ∧ Q ∪ R ⊆ V ∧ P.card ≤ 2 * (Q ∪ R).card := by
  have hl : 4 * (P \ V).card ≤ P.card := by
    exact_mod_cast (show 4 * ((P \ V).card : ℝ) ≤ P.card by linarith only [h])
  have hA := card_le_card (sdiff_subset_sdiff c.subA (Subset.refl V))
  have hB := card_le_card (sdiff_subset_sdiff c.subB (Subset.refl V))
  let k := min (A ∩ V).card (B ∩ V).card
  obtain ⟨Q, hQ, hQn⟩ := exists_subset_card_eq (show k ≤ (A ∩ V).card from min_le_left ..)
  obtain ⟨R, hR, hRn⟩ := exists_subset_card_eq (show k ≤ (B ∩ V).card from min_le_right ..)
  have hQa := hQ.trans (show A ∩ V ⊆ A from inter_subset_left)
  have hRb := hR.trans (show B ∩ V ⊆ B from inter_subset_left)
  have hqr := c.restrict hQa hRb (hQn.trans hRn.symm)
  refine ⟨Q, hQa, R, hRb, hqr, union_subset (hQ.trans inter_subset_right)
    (hR.trans inter_subset_right), ?_⟩
  rw [hqr.card, hQn, hRn]
  have h₁ := card_sdiff_add_card_inter A V
  have h₂ := card_sdiff_add_card_inter B V
  have h₃ := c.card
  have h₄ := c.balance
  unfold k
  omega

def Ready (n : ℕ) : Prop :=
  ∀ P : Finset ℂ, P.card = n → Scale.Bip P →
    ∃ F : StableField, (F.degree : ℝ) ≤ 100 * W n ^ 2 ∧ Minimal P F ∧ Over P F.K

theorem ready (hdegree : Erdos89.BiDegree) : ∀ᶠ n in atTop, Ready n := by
  obtain ⟨C, hc, hC⟩ := Motion.sparse_count
  filter_upwards [hdegree, Scale.eventually_large C (by linarith)] with n hd hs
  rintro P rfl hp
  have hr : Scale.BiRegime P (W P.card / 100) C := ⟨hs, hp, hC⟩
  exact minimal_field hr.over (hd P rfl hp)

theorem controlled (c : Colored P A B) (hn : 0 < P.card) (hs : score P A B ≤ 1)
    (hr : Ready P.card) : Model.Controlled P := by
  intro f hi he
  have hcard := card_image_of_injOn hi
  have h := (c.image hi).bip (by rwa [hcard]) ((c.image_score hi he).trans hs)
  obtain ⟨F, _, _, hF⟩ := hr _ hcard h
  exact ⟨F, hF⟩

end Erdos89.Progress.CrossHeight
end

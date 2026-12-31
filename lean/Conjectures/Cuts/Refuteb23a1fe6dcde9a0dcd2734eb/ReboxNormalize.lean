import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxSetup

/- SPDX-License-Identifier: Apache-2.0
Based on Liam Price's Erdős problem 89, as adapted to 4.36.0 by Goldbach.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
This adapts PrimeAbundance's normalization and BandInduction's pullback.
The two sets are transported by the same affine map. The argument excluding
a real field uses only mixed distances.
-/

noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Progress Growth Descent Initial Erdos89.FinitePlace Erdos89.Lattice
variable {A B P Q V : Finset ℂ} {u v : ℂ} {F : StableField} {T d : ℝ}

theorem cross_copy (A B : Finset ℂ) (hu : u ≠ 0) (v : ℂ) :
    Cross661.count (Progress.copy A u v) (Progress.copy B u v) = Cross661.count A B := by
  refine Cross661.image_scale (f:=fun z : ℂ => u*z+v) ?_ (norm_ne_zero_iff.mpr hu) A B
  intro x y
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub,← mul_sub,norm_mul]

theorem split_copy (hd : Disjoint A B) (he : A.card = B.card) (hu : u ≠ 0) (v : ℂ) :
    Progress.copy (A ∪ B) u v = Progress.copy A u v ∪ Progress.copy B u v ∧
    Disjoint (Progress.copy A u v) (Progress.copy B u v) ∧
    (Progress.copy A u v).card = (Progress.copy B u v).card := by
  refine ⟨image_union ..,Cross661.disjoint_image (f:=fun z : ℂ => u*z+v) ?_ hd,?_⟩
  · exact fun _ _ h => mul_left_cancel₀ hu (add_right_cancel h)
  rw [copy_card A hu,copy_card B hu,he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 700000 in
theorem cross_nonreal (hp : P = A ∪ B) (hd : Disjoint A B) (he : A.card = B.card)
    (hn : 2 ≤ P.card) (hl : 25 ≤ L P.card)
    (hf : ∀ x ∈ P, x ∈ F.K)
    (hc : (Cross661.count A B:ℝ) * √(L P.card) ≤ P.card) :
    Nonreal F := by
  intro hreal
  have hh := (congrArg Finset.card hp).trans (card_union_of_disjoint hd)
  have ha : A.Nonempty := card_pos.mp (by omega)
  have hb : B.Nonempty := card_pos.mp (by omega)
  let g : Motion := ⟨1,0⟩
  have hs : P ⊆ Beck.sectionOf P conj g := by
    intro x hx
    refine Beck.mem_section.mpr ⟨hx,?_⟩
    simpa only [g,Motion.act,one_mul,add_zero] using (conj_fixed hreal (hf x hx)).symm
  have h₁ : (P.card:ℝ) ≤ 4*Cross661.count A B := by
    exact_mod_cast (card_le_card hs).trans (Spatial.section_size_cross hp ha hb g)
  have h₂ : 5 ≤ √(L P.card) := le_sqrt_of_sq_le (by norm_num; exact hl)
  have h₃ : (2:ℝ) ≤ P.card := by exact_mod_cast hn
  linarith only [h₁,h₃,hc,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (Cross661.count A B))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_normalize_admissible :
    ∀ᶠ t : ℝ in atTop, ∀ A B : Finset ℂ, Disjoint A B → A.card = B.card →
      Admissible (A ∪ B) exponent t →
      (Cross661.count A B:ℝ)*√(L (A ∪ B).card) ≤ (A ∪ B).card →
      ∃ (u v : ℂ) (F : StableField), u ≠ 0 ∧
        Nonempty (Start (Progress.copy (A ∪ B) u v) F t) := by
  have h₁ : ∀ᶠ t : ℝ in atTop, t^3 ≤ exp (2*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [balancing_rate,h₁,eventually_ge_atTop 100] with t hc h₁ ht A B hsep heq ha hp
  have hs := admissible_space ha
  obtain ⟨hn,_,F,hd,⟨b⟩⟩ := ha
  have hz : 0 < (A ∪ B).card := by omega
  have h₂ : 100000000000000*t + 1 ≤ 2*((A ∪ B).card:ℝ) - 1 :=
    ((add_one_le_exp _).trans hs).trans (log_le_sub_one_of_pos (by positivity))
  have h₄ : 4 ≤ (A ∪ B).card := by exact_mod_cast (show (4:ℝ) ≤ (A ∪ B).card by linarith)
  obtain ⟨u,v,hu,⟨rm⟩⟩ := normalize b hz (by linarith [add_one_le_exp (2*t)])
    (hd.trans h₁) (exp_le_exp.mpr (by linarith)) (hc _ hd b.discr)
  have he := copy_card (A ∪ B) hu v
  obtain ⟨hP,hdis,hbal⟩ := split_copy hsep heq hu v
  have hq : Nonreal F := by
    refine cross_nonreal hP hdis hbal (by rwa [he]) ?_ (fun _ h => rm.field h) ?_
    · rw [he]
      linarith [add_one_le_exp (100000000000000*t)]
    rw [cross_copy A B hu v,he]
    exact hp
  exact ⟨u,v,F,hu,⟨rm,by rwa [he],by rwa [he],hd,hq,ht⟩⟩

theorem pull_side (hu : u ≠ 0) (hs : Q ⊆ Progress.copy P u v) :
    ∃ V ⊆ P, V.card = Q.card ∧ Progress.copy V u v = Q := by
  have hh : Set.SurjOn (fun x => u*x+v) (P:Set ℂ) (Q:Set ℂ) := by
    rw [Set.SurjOn,← coe_image]
    exact hs
  obtain ⟨V,hv,_,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hh
  change Progress.copy V u v = Q at he
  exact ⟨V,hv,(copy_card V hu v).symm.trans (congrArg Finset.card he),he⟩

theorem pull_both {R : Finset ℂ} (hu : u ≠ 0)
    (hq : Q ⊆ Progress.copy A u v) (hr : R ⊆ Progress.copy B u v)
    (hb : InBox (Q ∪ R) T d) :
    ∃ V ⊆ A, ∃ W ⊆ B, V.card = Q.card ∧ W.card = R.card ∧ InBox (V ∪ W) T d := by
  obtain ⟨V,hv,hv',he⟩ := pull_side hu hq
  obtain ⟨W,hw,hw',he'⟩ := pull_side hu hr
  refine ⟨V,hv,W,hw,hv',hw',pull_box (v:=v) hu ?_⟩
  rw [show Progress.copy (V ∪ W) u v = Progress.copy V u v ∪ Progress.copy W u v from
    image_union ..,he,he']
  exact hb

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox
end

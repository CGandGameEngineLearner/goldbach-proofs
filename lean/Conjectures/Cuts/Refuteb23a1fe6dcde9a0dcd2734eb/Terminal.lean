import Mathlib
import Conjectures.Erdos.P89.PrimeAbundance
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.Basic

/- SPDX-License-Identifier: Apache-2.0
Based on Liam Price, Erdos problem 89, and the Goldbach port
Conjectures.Erdos.P89.TerminalCleanup and PrimeAbundance.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for problem 661. We count segments in an arbitrary rectangle
and use its own set of lengths throughout. No hypothesis on the number of
lengths determined by the whole point set is needed.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors

namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace

namespace Wide
open Growth Initial

namespace Terminal
open Counting

variable {P A B : Finset ℂ} {D : Finset Segment}
    {F : StableField} {C H X Y Z b t u : ℝ}
    {S₀ : Finset (Place F.K)} {rm : Room P F H}

set_option maxHeartbeats 2000000 in
theorem cross_shade_count (sc : Scale P H X Y Z) (hr : Nonreal F)
    (hd : ∀ s ∈ D, Good rm X Y Z s) (h : D ⊆ A ×ˢ B) :
    ((D.image (shade P F)).card : ℝ) ≤ (Cross661.count A B : ℝ) * shadeCost := by
  refine image_by _ (f := lengthOf) ?_ shade_pos.le ?_
  · exact Nat.cast_le.mpr (card_le_card (image_mono lengthOf h))
  intro U hu he
  obtain rfl|⟨s,hs⟩ := U.eq_empty_or_nonempty
  · simpa using shade_pos.le
  have hi : (U.image (shade P F)).card ≤ (U.image (tall P F)).card :=
    Classes.image_refine fun _ hx _ hy ht => Prod.ext (he _ hx _ hy) ht
  refine (Nat.cast_le.mpr hi).trans ?_
  apply count_words (primeList rm s) 2000000 4000000 (list_size sc.ample (hd _ (hu hs)))
  · exact fun _ h' => tall_small sc (hd _ (hu h'))
  exact fun _ h' _ hn => tall_support sc hr (hd _ (hu h')) (hd _ (hu hs)) (he _ h' _ hs) hn

theorem hits_within (G D E : Finset Segment) :
    Passing.hits G E ≤ ((G \ D).card : ℝ) + ((D ∩ E).card : ℝ) := by
  have h : (G ∩ E) ⊆ (G \ D) ∪ (D ∩ E) := by
    intro s hs
    obtain ⟨hg,he⟩ := mem_inter.mp hs
    by_cases hd : s ∈ D
    · exact mem_union_right _ (mem_inter.mpr ⟨hd,he⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hg,hd⟩)
  unfold Passing.hits
  exact_mod_cast (card_le_card h).trans (card_union_le ..)

theorem loss_bounds {t : ℝ} (ht : 100 ≤ t) :
    exp (-exp (100*t)/3) ≤ exp (-t)/64 ∧ exp (-exp (10*t)/5) ≤ exp (-t)/64 := by
  have hs : 64 ≤ exp t := by linarith only [ht,add_one_le_exp t]
  constructor
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
    apply (mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [ht,add_one_le_exp (100*t)]
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
    apply (mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [add_one_le_exp (10*t)]

set_option maxHeartbeats 2000000 in
theorem cross_chosen (rm : Room P F H) (sc : Scale P H X Y Z)
    (hr : Range S₀ (L P.card) Y) (ha : A ⊆ P) (hb : B ⊆ P)
    (hu : 0 ≤ u) (hs : u * (P.card : ℝ)^2 ≤ (A.card : ℝ) * B.card)
    (hy : exp (-Y/3) ≤ u/64) (hx : exp (-X/5) ≤ u/64) :
    passingRate S₀ * u * (P.card:ℝ)^2 / 4 ≤
      ((chosen rm S₀ X Y Z ∩ (A ×ˢ B)).card : ℝ) := by
  have hw : 0 < passingRate S₀ := exp_pos _
  have h₀ := (Room.bounds (rm:=rm) sc.ample sc.high hr).2 A ha B hb
  have h₁ := hits_within (pass F S₀ P) (chosen rm S₀ X Y Z) (A ×ˢ B)
  have h₂ := (cleanup rm sc hr).trans
    (mul_le_mul_of_nonneg_left hx (by positivity))
  have h₃ : (A.card : ℝ) + B.card ≤ 2 * P.card := by
    linarith only [show (A.card : ℝ) ≤ P.card from Nat.cast_le.mpr (card_le_card ha),
      show (B.card : ℝ) ≤ P.card from Nat.cast_le.mpr (card_le_card hb)]
  have h₄ : exp (-Y/3) * P.card * ((A.card : ℝ) + B.card) ≤
      u/64 * P.card * (2 * P.card) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hy (by positivity)) h₃ (by positivity) (by positivity)
  linarith only [h₀,h₁,h₂,mul_le_mul_of_nonneg_left hs hw.le,
    mul_le_mul_of_nonneg_left h₄ hw.le,
    show 0 ≤ passingRate S₀ * u * (P.card:ℝ)^2 by positivity]

set_option maxHeartbeats 2000000 in
theorem cross_estimate (rm : Room P F H) (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀)
    (hC : SparseCount C) (hc : 0 ≤ C) (hn : 2 ≤ P.card)
    (hb : 0 ≤ b) (hl : exp (18-b/2)*ratioCost F H X Z ≤ 1)
    (ha : A ⊆ P) (hB : B ⊆ P) (hu : 0 ≤ u)
    (hs : u * (P.card : ℝ)^2 ≤ (A.card : ℝ) * B.card)
    (hy : exp (-Y/3) ≤ u/64) (hx : exp (-X/5) ≤ u/64) :
    passingRate S₀ * P.card * u^2 ≤
      16 * shadeCost * (1+passCost C b Y) * (Cross661.count A B:ℝ) := by
  have hw : 0 < passingRate S₀ := exp_pos _
  have hp : 0 < (P.card:ℝ) := by exact_mod_cast (by omega : 0 < P.card)
  have hg := half_range (swap_range F (L P.card) Y) ht
  let E := chosen rm S₀ X Y Z ∩ (A ×ˢ B)
  have hE : E ⊆ chosen rm S₀ X Y Z := inter_subset_left
  have he : E ⊆ A ×ˢ B := inter_subset_right
  have h₁ : passingRate S₀ * u * (P.card:ℝ)^2 / 4 ≤ (E.card:ℝ) :=
    cross_chosen rm sc hg ha hB hu hs hy hx
  have h₂ : (E.card:ℝ)^2 ≤ (E.image (shade P F)).card * ((matched rm S₀ X Y Z).card:ℝ) := by
    have h := comparisons_cs (S := E) (f := shade P F) (B := E.image (shade P F))
      (fun _ h => mem_image_of_mem _ h)
    exact_mod_cast h.trans (Nat.mul_le_mul_left _ (card_le_card
      (comparisons_mono hE (shade P F))))
  have h₃ := cross_shade_count sc hr (fun _ h => (chosen_iff.mp (hE h)).1) he
  have h₄ : ((matched rm S₀ X Y Z).card:ℝ) ≤
      passingRate S₀ * (1 + passCost C b Y) * (P.card:ℝ)^3 := by
    refine (pass_count rm sc.ample sc.high hg hC hc hn hb match_all
      (fun c h => (mem_filter.mp (mem_comparisons.mp h).1).1)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left ((mul_le_mul_of_nonneg_left (ratio_list sc hr ht) (exp_pos _).le).trans hl) _)
      hw.le) (by positivity)
  have hh := ((pow_le_pow_left₀ (by positivity) h₁ 2).trans h₂).trans
    (mul_le_mul h₃ h₄ (by positivity) (mul_nonneg (by positivity) shade_pos.le))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < passingRate S₀ * (P.card:ℝ)^3)
  linarith only [hh]

theorem cross_absorb {p d k : ℝ} (ht : 100 ≤ t) (hd : 0 ≤ d)
    (hk : 4 * k ≤ exp (160*t)) (h : p * exp (-t)^2 ≤ 16 * k * d) :
    p ≤ exp (163*t) * d := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < exp (-t)^2)
  have he : 4 ≤ exp t := by linarith [add_one_le_exp t]
  have he' : exp (163*t) * d * exp (-t)^2 = exp (160*t) * exp t * d := by
    rw [mul_right_comm, sq, ← exp_add, ← exp_add, ← exp_add]
    ring_nf
  rw [he']
  exact h.trans ((show 16 * k * d ≤ exp (160*t) * 4 * d by
    linarith only [mul_le_mul_of_nonneg_right hk hd]).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (exp_pos _).le) hd))

set_option maxHeartbeats 2000000 in
theorem cross_terminal_count :
    ∀ᶠ t : ℝ in atTop, ∀ {P A B : Finset ℂ} {F : StableField},
      Room P F (exp (3*t)) → 2 ≤ P.card → exp (1000000000000*t) ≤ L P.card →
      (F.degree:ℝ) ≤ t^3 → Nonreal F → A ⊆ P → B ⊆ P →
      exp (-t)*(P.card:ℝ)^2 ≤ (A.card:ℝ)*B.card →
      ∀ {T : Finset (Place F.K)}, Half F (Main P F t) T →
        passingRate T * P.card ≤ exp (163*t)*(Cross661.count A B:ℝ) := by
  obtain ⟨C,hc,hC⟩ := sparse_count
  filter_upwards [scale_event,ratio_cost_event,pass_cost_event C,eventually_ge_atTop 100]
    with t hsc hr hg ht P A B F r hn hs hd hf ha hb hw T hT
  have hl := loss_bounds ht
  have he := cross_estimate r (hsc _ hs) hf hT hC (by linarith) hn
    (exp_pos _).le (hr _ hd) ha hb (exp_pos _).le hw hl.1 hl.2
  exact cross_absorb (k := shadeCost * (1 + passCost C (exp (115*t)) (exp (100*t))))
    ht (Nat.cast_nonneg _) (by linarith only [hg]) (by linarith only [he])

end Terminal
end Wide
end Signal
end Erdos89.Rotation
end

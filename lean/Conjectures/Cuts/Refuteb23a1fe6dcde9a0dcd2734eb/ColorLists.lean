import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorLevels
import Conjectures.Erdos.P89.FirstDoubling

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include small-place exceptional sets charged only for mixed segments.
-/

noncomputable section
open Finset
open scoped Classical

open Real Filter

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

theorem bip_bill (hn : 1 ≤ P.card) (c : Scale.CrossData P) :
    (c.bill:ℝ) ≤ P.card / exp (0.5*W P.card) := by
  rw [le_div_iff₀ (exp_pos _),← sqrtL hn]
  exact c.small

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bill_sqrt (hn : 1 ≤ P.card) (hP : Scale.CrossData P)
    {p : ℝ} (hc : p ≤ exp (a*W P.card) * P.card ^ 3)
    (hw : 0 ≤ W P.card) (h : a-0.5 ≤ -2*b) :
    √((hP.bill:ℝ) * p) ≤ exp (-b*W P.card)*P.card^2 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ P.card / exp (0.5*W P.card) * (exp (a*W P.card) * P.card ^ 3) :=
      (mul_le_mul_of_nonneg_left hc (by positivity)).trans
        (mul_le_mul_of_nonneg_right (bip_bill hn hP) (by positivity))
    _ = exp ((a-0.5)*W P.card)*(P.card:ℝ)^4 := by rw [sub_mul,exp_sub]; ring
    _ ≤ exp ((-2*b)*W P.card)*(P.card:ℝ)^4 := by gcongr
    _ = _ := by rw [mul_pow, pow_scale, show ((2:ℕ):ℝ)* -b = -2*b by push_cast; ring]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_loss_estimate (C : ℝ) (hb : 1 ≤ b) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ∀ hp : Scale.Bip P,
      Levels.bi_loss hp.data C (exp (10*b*W n)^4) (exp (b*W n)) (exp (2*b*W n)) (exp (10*b*W n))
        ≤ exp (-0.1*W n)*n^2 := by
  have hr : ∀ᶠ x in atTop, exp (b*x) / exp (2*b*x) + 2*exp (-0.2*x) ≤ exp (-0.1*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [tendsto_W.eventually hr,price_estimate C hb,
    tendsto_W.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1]
    with n hr hc hx hn P hP hp
  subst n
  have he := bill_sqrt (b := 0.2) hn hp.data (hc P rfl) hx (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right hr (sq_nonneg (P.card:ℝ)))
  unfold Levels.bi_loss
  rw [add_mul,mul_assoc 2 (exp (-0.2*W P.card))]
  exact add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_small_lists (hA : 1 ≤ A) (hC : SparseCount C) (hc : 0 ≤ C) :
    ∀ᶠ n in atTop, ∀ {P : Finset ℂ}, P.card = n → ∀ hp : Scale.Bip P,
      ∀ {F : StableField}, (Module.finrank ℚ F.K:ℝ) ≤ 100*(W n)^3 →
      ∀ I : Finset (Place F.K), (∀ i ∈ I, (prime i:ℝ) ≤ exp (A*W n)) →
      (I.card:ℝ) ≤ exp ((A+1)*W n) ∧
      ∀ {i : Bool} (X : Axis P F i), ∃ D, Lists X id I D (exp (83*(A+1)*W n)) ∧
        ((hp.data.edges \ D).card:ℝ) ≤ exp (-0.1*W n)*n^2 := by
  have hb : 1 ≤ A+1 := by linarith
  have hi : ∀ᶠ x in atTop, (exp (A*x)+1)*(100*x^3)+100*x^3 ≤ exp ((A+1)*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hl : ∀ᶠ x in atTop, exp (2*(A+1)*x)*exp (10*(A+1)*x)^8*9 ≤ exp (83*(A+1)*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [tendsto_W.eventually hi,tendsto_W.eventually hl,
    tendsto_W.eventually (grows (by linarith : 0 < 10*(A+1)) 1024),
    bi_loss_estimate C hb,eventually_ge_atTop 1] with n hi hl hz he hn P hP hp F hf I hu
  subst n
  have h₁ := Small.small_size (multiplicity I) (by positivity) hu (exp_pos _).le
  have h₂ : (I.card:ℝ) + Module.finrank ℚ F.K ≤ exp ((A+1)*W P.card) :=
    le_trans (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hf (by positivity))) hf) hi
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans h₂,?_⟩
  intro i X
  have hr : Regular P C (exp (10*(A+1)*W P.card)^4) :=
    ⟨hC,hc,hn,le_trans (by norm_num : (2:ℝ) ≤ 1024^4)
      (pow_le_pow_left₀ (by norm_num) hz _)⟩
  obtain ⟨D,hD,h⟩ := bi_simultaneous hp.data hr X id h₂ (exp_pos (2*(A+1)*W P.card)) hz le_rfl
  exact ⟨D,⟨hD.off,fun i hi => (hD.finite i hi).trans hl,
    hD.arch.trans (pow_le_pow_left₀ (by positivity) hl _)⟩,h.trans (he P rfl hp)⟩

end Erdos89.Growth
end

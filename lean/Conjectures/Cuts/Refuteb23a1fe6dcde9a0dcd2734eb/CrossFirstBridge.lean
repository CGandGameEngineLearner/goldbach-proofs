import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.CrossScene

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Based on Conjectures.Erdos.P89.BandInduction.
Pull the two subsets through the same affine map so that they share a box.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89
open Growth

namespace Progress.CrossHeight

def Doubling : Prop :=
  ∀ b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ P A B : Finset ℂ, P.card = n →
    Colored P A B → score P A B ≤ 1/4 →
    ∃ V : Finset ℂ, ((P \ V).card : ℝ) ≤ 1/4 * P.card ∧
      ((V - V).card : ℝ) ≤ n * big b (W n)

end Progress.CrossHeight

namespace Rotation.Signal.Initial.CrossScene
open Progress Progress.CrossHeight

variable {P A B Q R U V : Finset ℂ} {u v : ℂ} {b T d t : ℝ}

theorem lift_piece (h : U ⊆ Progress.copy A u v) :
    ∃ Q ⊆ A, Progress.copy Q u v = U := by
  have hh : Set.SurjOn (fun x => u*x+v) (A : Set ℂ) (U : Set ℂ) := by
    rw [Set.SurjOn, ← coe_image]
    exact h
  obtain ⟨Q, hQ, _, he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hh
  exact ⟨Q, hQ, he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem lift_box (hu : u ≠ 0) (hU : U ⊆ Progress.copy A u v)
    (hV : V ⊆ Progress.copy B u v) (hbox : InBox (U ∪ V) T d) :
    ∃ Q ⊆ A, ∃ R ⊆ B, Q.card = U.card ∧ R.card = V.card ∧ InBox (Q ∪ R) T d := by
  obtain ⟨Q, hQ, h₁⟩ := lift_piece hU
  obtain ⟨R, hR, h₂⟩ := lift_piece hV
  refine ⟨Q, hQ, R, hR, (copy_card Q hu v).symm.trans (congrArg Finset.card h₁),
    (copy_card R hu v).symm.trans (congrArg Finset.card h₂), Initial.pull_box (v := v) hu ?_⟩
  have h : Progress.copy (Q ∪ R) u v = U ∪ V := by
    unfold Progress.copy at h₁ h₂ ⊢
    rw [image_union, h₁, h₂]
  rwa [h]

def Stage (b t : ℝ) : Prop :=
  ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X),
    ∃ Q ⊆ sh.few.A, ∃ R ⊆ sh.few.B,
      t * (sh.few.A.card : ℝ) ≤ Q.card ∧ t * (sh.few.B.card : ℝ) ≤ R.card ∧
      InBox (Q ∪ R) (exp (20*X)) (100 * W P.card ^ 2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem toward_first (hdegree : BiDegree) (hdoubling : Doubling) (hb : 1000 < b)
    (ht : 0 < t) (hstage : Stage b t) :
    ∀ᶠ n in atTop, ∀ P A B : Finset ℂ, P.card = n → Colored P A B → score P A B ≤ 1/4 →
      ∃ Q ⊆ A, ∃ R ⊆ B, t/4 * (A.card : ℝ) ≤ Q.card ∧ t/4 * (B.card : ℝ) ≤ R.card ∧
        InBox (Q ∪ R) (exp ((20/b) * W n)) (100 * W n ^ 2) := by
  have hp : 0 < b := by linarith
  have hv : 0 < speed b := by unfold speed; positivity
  have hlim := tendsto_W.const_mul_atTop (by positivity : 0 < 1/b)
  unfold Stage at hstage
  obtain ⟨m, h⟩ := eventually_atTop.1 ((hlim.eventually hstage).and
    ((eventually_ge_atTop 1).and (tendsto_W.eventually (eventually_ge_atTop 0))))
  have hd := hdoubling (min (speed b / 1000) 0.0001) (by positivity)
  filter_upwards [of_doubling hdegree hb, hd, eventually_ge_atTop (4*m)]
    with n hc hd' hn P A B he c hs
  obtain ⟨V, hl, hD⟩ := hd' P A B he c hs
  obtain ⟨Q, hQ, R, hR, c', hQR, u, v, F, hu, sh, hA, hB⟩ := hc P A B he c hs V hl hD
  have hk := copy_card (Q ∪ R) hu v
  obtain ⟨hstage', h₁, h₂⟩ := h (Progress.copy (Q ∪ R) u v).card (by omega)
  obtain ⟨U, hU, V', hV', hu', hv', hbox⟩ := hstage' _ _ sh
  rw [hA] at hU hu'
  rw [hB] at hV' hv'
  rw [copy_card Q hu] at hu'
  rw [copy_card R hu] at hv'
  obtain ⟨Q', hQ', R', hR', hQn, hRn, hbox'⟩ := lift_box hu hU hV' hbox
  have hc₀ : (Progress.copy (Q ∪ R) u v).card ≤ n := by
    rw [hk, ← he]
    exact card_le_card (union_subset (hQ.trans c.subA) (hR.trans c.subB))
  have hw : W (Progress.copy (Q ∪ R) u v).card ≤ W n :=
    log_le_log (L_pos h₁) (L_mono h₁ hc₀)
  have hP := c.card
  have heq := c.balance
  have hP' := c'.card
  have heq' := c'.balance
  refine ⟨Q', hQ'.trans hQ, R', hR'.trans hR, ?_, ?_,
    hbox'.mono (exp_le_exp.mpr ?_) ?_⟩
  · rw [hQn]
    have hq : (A.card : ℝ) ≤ 4 * Q.card := by
      exact_mod_cast (show A.card ≤ 4 * Q.card by omega)
    linarith only [mul_le_mul_of_nonneg_left hq ht.le, hu']
  · rw [hRn]
    have hr : (B.card : ℝ) ≤ 4 * R.card := by
      exact_mod_cast (show B.card ≤ 4 * R.card by omega)
    linarith only [mul_le_mul_of_nonneg_left hr ht.le, hv']
  · rw [← mul_assoc, ← mul_div_assoc, mul_one]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ hw _) (by norm_num)

end Rotation.Signal.Initial.CrossScene
end Erdos89
end

import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.CrossFirstBridge
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.CrossBandInduction

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Based on Conjectures.Erdos.P89.BandInduction.
Both discriminant ranges provide subsets of the same two groups in one box.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89
open Growth Progress.CrossHeight

namespace Rotation.Signal.Initial.CrossScene

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem stage {b : ℝ} (hb : 1000 < b) : Stage b (1/40) := by
  unfold Stage
  filter_upwards [BiInitial.initial_box hb] with X h P F sh
  obtain ⟨Q, hQ, R, hR, hl, hr, G, _, hd, hbox⟩ := h P F sh
  exact ⟨Q, hQ, R, hR, hl, hr, G, (Nat.cast_le.mpr hd).trans sh.degree, hbox⟩

end Rotation.Signal.Initial.CrossScene

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem cross_first_box_fixed (hdegree : BiDegree) (hdoubling : Doubling)
    {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.01) :
    ∀ᶠ n in atTop, ∀ P A B : Finset ℂ, P.card = n → Colored P A B → score P A B ≤ 1/4 →
      ∃ Q ⊆ A, ∃ R ⊆ B, (1/160 : ℝ) * A.card ≤ Q.card ∧ (1/160 : ℝ) * B.card ≤ R.card ∧
        InBox (Q ∪ R) (exp (δ * W n)) (100 * W n ^ 2) := by
  have hb : 1000 < 20/δ := (lt_div_iff₀ hd).mpr (by linarith)
  have hh := Rotation.Signal.Initial.CrossScene.toward_first hdegree hdoubling hb
    (by norm_num : (0 : ℝ) < 1/40) (Rotation.Signal.Initial.CrossScene.stage hb)
  rwa [show (20 : ℝ) / (20/δ) = δ by field_simp,
    show (1/40 : ℝ) / 4 = 1/160 by norm_num] at hh

theorem cross_first_box_finite (hdegree : BiDegree) (hdoubling : Doubling)
    {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.01) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ n in atTop, ∀ P A B : Finset ℂ, P.card = n →
      Colored P A B → score P A B ≤ 1/4 →
      ∃ Q ⊆ A, ∃ R ⊆ B, t * A.card ≤ (Q.card : ℝ) ∧ t * B.card ≤ (R.card : ℝ) ∧
        InBox (Q ∪ R) (exp (δ * W n)) (100 * W n ^ 2) :=
  ⟨1/160, by norm_num, cross_first_box_fixed hdegree hdoubling hd hu⟩

end Erdos89
end

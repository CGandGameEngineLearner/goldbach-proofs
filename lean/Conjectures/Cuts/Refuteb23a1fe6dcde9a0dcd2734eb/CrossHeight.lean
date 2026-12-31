import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.CrossHeightRecovery

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Based on Conjectures.Erdos.P89.ScaleTuple and WideField.
Rebalance the colors after discarding exceptional vertices and after recovery.
The field generation argument uses the bipartite degree and field estimates.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress.CrossHeight
open Motion Erdos89.Additive Growth

variable {P V A B : Finset ℂ} {a b ρ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem compress (hdegree : Erdos89.BiDegree) (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∀ P A B : Finset ℂ, P.card = n → Colored P A B → score P A B ≤ 1/4 →
      ∀ V : Finset ℂ, ((P \ V).card : ℝ) ≤ 1/4 * P.card →
      ((V - V).card : ℝ) ≤ n * big (min (ρ/1000) 0.0001) (W n) →
      ∃ Q ⊆ A, ∃ R ⊆ B, Colored (Q ∪ R) Q R ∧ n ≤ 4 * (Q ∪ R).card ∧
        ∃ (u v : ℂ) (F : StableField), u ≠ 0 ∧
          score (copy (Q ∪ R) u v) (copy Q u v) (copy R u v) ≤ 4 * score P A B ∧
          Nonempty (Prepared (copy (Q ∪ R) u v) F (exp (ρ * W (copy (Q ∪ R) u v).card))) := by
  let b := min (ρ/1000) 0.0001
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b ≤ ρ/1000 := min_le_left ..
  have hb₂ : b ≤ 0.0001 := min_le_right ..
  filter_upwards [height_pass hdegree hb (by linarith) (show 200*b < ρ/2 by linarith),
    fresh_model hb (half_pos hρ) (show 20*b < ρ by linarith) (by linarith),
    eventually_gt_atTop 0] with n hn hf h₀ P A B he c hp V hl hd
  subst n
  obtain ⟨A₁, hA₁, B₁, hB₁, c₁, hsub, hhalf⟩ := balance_after_deletion c hl
  have hsize := card_le_card (union_subset (hA₁.trans c.subA) (hB₁.trans c.subB))
  have hscore := c.score_half hA₁ hB₁ h₀ hhalf
  have hsmall := ((Nat.cast_le (α := ℝ)).mpr
    (card_le_card (Finset.sub_subset_sub hsub hsub))).trans hd
  obtain ⟨Q, hQ, R, hR, c', hQR, hs, hlow⟩ :=
    hn _ _ _ hsize hhalf c₁ (by linarith only [hscore, hp]) hsmall
  have hQRV := (union_subset_union hQ hR).trans hsub
  have hdiff := ((Nat.cast_le (α := ℝ)).mpr
    (card_le_card (Finset.sub_subset_sub hQRV hQRV))).trans hd
  obtain ⟨u, v, F, hu, hF⟩ := hf _ hQR hdiff hlow
  refine ⟨Q, hQ.trans hA₁, R, hR.trans hB₁, c', hQR, u, v, F, hu,
    (c'.affine_score hu v).trans ?_, ?_⟩
  · linarith only [hs, hscore]
  · rwa [copy_card _ hu v]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem wide_field (ha : 0 < a) (hb : ρ+a < 0.08) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → Scale.Bip P →
      ∀ {F : StableField} (l : Prepared P F (exp (ρ*W n))) (z : ℂ), z ≠ 0 →
        ∀ E : Subfield ℂ, (∀ i, big a (W n) ≤ l.chart.M i → l.chart.β i / z ∈ E) →
        F.K ≤ E := by
  obtain ⟨C,hc,hC⟩ := Motion.sparse_count
  filter_upwards [Scale.eventually_large C (by linarith),tendsto_W.eventually (side_estimate ha hb)]
    with n hn he
  rintro P rfl hp F l z hz E h
  have hr : Scale.BiRegime P (W P.card / 100) C := ⟨hn,hp,hC⟩
  have ht := (l.toLayout.labels (exp_pos _).le (exp_pos (a*W P.card)).le).trans_lt he
  rw [show big 0.08 (W P.card) = Scale.middle (W P.card/100) by
    unfold big Scale.middle; congr 2; ring] at ht
  exact l.chart.generate l.minimal hr.over (exp_pos _).le ht hz h

end Erdos89.Progress.CrossHeight
end

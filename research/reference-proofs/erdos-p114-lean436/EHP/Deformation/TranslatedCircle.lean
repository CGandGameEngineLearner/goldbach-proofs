module

public import EHP.Deformation.CircleNormalization
public import EHP.CircleThroughZeroGrowth

@[expose] public section

noncomputable section

open Polynomial Complex Set Metric MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

namespace EHP

/-- Unit direction after translating a moving target circle by one of
its points. This is a geometric normalization, not a critical-point choice. -/
def mobiusTranslatedDirection (β v : ℂ) : ℂ :=
  I * (β - ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * conj (mobius β v))

theorem mobiusTranslatedDirection_conj (β v : ℂ) :
    I * conj (mobiusTranslatedDirection β v) =
      conj β - ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * mobius β v := by
  simp only [mobiusTranslatedDirection, map_mul, map_sub, conj_I, conj_ofReal, conj_conj]
  linear_combination -(conj β - ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * mobius β v) * I_sq

theorem mobiusTranslatedDirection_norm (β v : ℂ) (hβ : ‖β‖ < 1) (hv : ‖v‖ = 1) :
    ‖mobiusTranslatedDirection β v‖ = 1 := by
  have H := (moving_circle_norm_equation β (mobius β v) hβ).mp
    (show mobius β v ∈ mobius β '' sphere (0 : ℂ) 1 from
      ⟨v, by simpa only [mem_sphere, dist_zero_right] using hv, rfl⟩)
  change ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * mobius β v - conj β‖ = 1 at H
  have he : ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * mobius β v - conj β =
      -(I * conj (mobiusTranslatedDirection β v)) := by
    rw [mobiusTranslatedDirection_conj]
    ring
  rw [he, norm_neg, norm_mul, norm_I, norm_conj, one_mul] at H
  exact H

theorem mem_translated_mobius_circle (β v w : ℂ) (hβ : ‖β‖ < 1) (hv : ‖v‖ = 1) :
    w ∈ circleThroughZero (mobiusTranslatedDirection β v) (1 - ‖β‖ ^ 2) ↔
      w + mobius β v ∈ mobius β '' sphere (0 : ℂ) 1 := by
  have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  rw [circleThroughZero_norm_equivalence _ w (mobiusTranslatedDirection_norm β v hβ hv)
    _ ht.ne', moving_circle_norm_equation β _ hβ, mobiusTranslatedDirection_conj]
  change ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * w - (conj β -
    ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * mobius β v)‖ = 1 ↔
      ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * (w + mobius β v) - conj β‖ = 1
  have he : ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * w -
      (conj β - ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * mobius β v) =
      ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * (w + mobius β v) - conj β := by ring
  rw [he]

theorem inverse_translated_mobius_circle (p : ℂ[X]) (β v : ℂ)
    (hβ : ‖β‖ < 1) (hv : ‖v‖ = 1) :
    (p - C (mobius β v)).eval ⁻¹'
      circleThroughZero (mobiusTranslatedDirection β v) (1 - ‖β‖ ^ 2) =
        p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1) := by
  ext z
  simp only [mem_preimage, mem_translated_mobius_circle β v _ hβ hv,
    eval_sub, eval_C, sub_add_cancel]

end EHP

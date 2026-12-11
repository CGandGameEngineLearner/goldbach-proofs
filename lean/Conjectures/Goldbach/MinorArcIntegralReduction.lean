import Mathlib

/-!
# Minor-arc integral reduction

Reusable Mathlib-only facts for a residual of the form
`full-circle integral minus wide-arc integral`:

* `far_gap_eq_minor`: the difference is exactly the integral over the complement of the
  wide arcs;
* `norm_far_gap_le_minor_integral`: its norm is at most the minor-arc integral of the norm.

These are supporting tools for major/minor-arc decompositions; they do not by themselves
prove any arithmetic estimate.
-/

open MeasureTheory
open scoped Classical

namespace Conjectures.Goldbach.MinorArcIntegralReduction_aux

/-- The full-minus-wide residual is exactly the integral over the wide-arc complement. -/
lemma far_gap_eq_minor
    (f : ℝ → ℂ) (wide : Set ℝ)
    (hwide : MeasurableSet wide)
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1)) :
    (∫ t in Set.Icc (0 : ℝ) 1, f t) - (∫ t in (Set.Icc (0 : ℝ) 1 ∩ wide), f t)
      = ∫ t in (Set.Icc (0 : ℝ) 1 \ wide), f t := by
  have hset : Set.Icc (0 : ℝ) 1 \ (Set.Icc (0 : ℝ) 1 ∩ wide) = Set.Icc (0 : ℝ) 1 \ wide := by
    ext x
    simp
  rw [← hset]
  exact (setIntegral_sdiff (f := f) (s := Set.Icc (0 : ℝ) 1)
    (t := Set.Icc (0 : ℝ) 1 ∩ wide)
    (measurableSet_Icc.inter hwide) hf Set.inter_subset_left).symm

/-- The residual is bounded by the minor-arc integral of the norm. -/
lemma norm_far_gap_le_minor_integral
    (f : ℝ → ℂ) (wide : Set ℝ)
    (hwide : MeasurableSet wide)
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1)) :
    ‖(∫ t in Set.Icc (0 : ℝ) 1, f t) - (∫ t in (Set.Icc (0 : ℝ) 1 ∩ wide), f t)‖
      ≤ ∫ t in (Set.Icc (0 : ℝ) 1 \ wide), ‖f t‖ := by
  rw [far_gap_eq_minor f wide hwide hf]
  exact norm_integral_le_integral_norm f

end Conjectures.Goldbach.MinorArcIntegralReduction_aux

open Conjectures.Goldbach.MinorArcIntegralReduction_aux

/-- Packaged full-minus-wide / minor-arc integral identities. -/
theorem Conjectures.Goldbach.MinorArcIntegralReduction :
    (∀ (f : ℝ → ℂ) (wide : Set ℝ), MeasurableSet wide →
      IntegrableOn f (Set.Icc (0 : ℝ) 1) →
      (∫ t in Set.Icc (0 : ℝ) 1, f t) - (∫ t in (Set.Icc (0 : ℝ) 1 ∩ wide), f t)
        = ∫ t in (Set.Icc (0 : ℝ) 1 \ wide), f t) ∧
    (∀ (f : ℝ → ℂ) (wide : Set ℝ), MeasurableSet wide →
      IntegrableOn f (Set.Icc (0 : ℝ) 1) →
      ‖(∫ t in Set.Icc (0 : ℝ) 1, f t) - (∫ t in (Set.Icc (0 : ℝ) 1 ∩ wide), f t)‖
        ≤ ∫ t in (Set.Icc (0 : ℝ) 1 \ wide), ‖f t‖) := by
  exact ⟨fun f wide hwide hf => far_gap_eq_minor f wide hwide hf,
    fun f wide hwide hf => norm_far_gap_le_minor_integral f wide hwide hf⟩

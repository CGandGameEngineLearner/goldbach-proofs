module

public import EHP.RootArgumentIntegral
public import EHP.ZeroCountMeasurability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

def directionalRootDefect {m : ℕ} (ξ : Fin m → ℂ) (u z : ℂ) : ℝ :=
  (∑ j, |(u / (z - ξ j)).im|) - |(∑ j, u / (z - ξ j)).im|

theorem directionalRootDefect_nonneg {m : ℕ} (ξ : Fin m → ℂ) (u z : ℂ) :
    0 ≤ directionalRootDefect ξ u z := by
  unfold directionalRootDefect
  rw [sub_nonneg, Complex.im_sum]
  exact Finset.abs_sum_le_sum_abs _ _

theorem measurable_directionalRootDefect {m : ℕ} (ξ : Fin m → ℂ) :
    Measurable (fun v : ℂ × ℂ => directionalRootDefect ξ v.1 v.2) := by
  unfold directionalRootDefect
  fun_prop

/-- The linewise defect is obtained by subtracting two finite integrals,
so no infinite-minus-infinite expression enters the argument. -/
theorem lintegral_directionalRootDefect {m : ℕ} (ξ : Fin m → ℂ) (u : ℂ)
    (h : ℝ) (hu : u ≠ 0) (hh : ∀ j, h ≠ (ξ j / u).im) :
    (∫⁻ x : ℝ, ENNReal.ofReal
      (directionalRootDefect ξ u (u * ((x : ℂ) + (h : ℂ) * Complex.I)))) =
      (m : ℝ≥0∞) * ENNReal.ofReal Real.pi -
        ∫⁻ x : ℝ, ENNReal.ofReal
          |(∑ j, u / (u * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ j)).im| := by
  let A : ℝ → ℝ := fun x =>
    ∑ j, |(u / (u * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ j)).im|
  let B : ℝ → ℝ := fun x =>
    |(∑ j, u / (u * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ j)).im|
  have hB : Measurable (fun x => ENNReal.ofReal (B x)) := by dsimp [B]; fun_prop
  have hBA (x : ℝ) : B x ≤ A x := by
    rw [← sub_nonneg]
    exact directionalRootDefect_nonneg ξ u _
  have hA : (∫⁻ x : ℝ, ENNReal.ofReal (A x)) =
      (m : ℝ≥0∞) * ENNReal.ofReal Real.pi := by
    have he (x : ℝ) : ENNReal.ofReal (A x) =
        ∑ j, ENNReal.ofReal |(u / (u * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ j)).im| :=
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)
    simp_rw [he]
    rw [lintegral_finsetSum _ (fun _ _ => by fun_prop)]
    simp only [lintegral_root_argument u _ h hu (hh _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfin : (∫⁻ x : ℝ, ENNReal.ofReal (B x)) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hBA x)))
    rw [hA]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) ENNReal.ofReal_lt_top
  change (∫⁻ x : ℝ, ENNReal.ofReal (A x - B x)) = _
  have hs (x : ℝ) : ENNReal.ofReal (A x - B x) =
      ENNReal.ofReal (A x) - ENNReal.ofReal (B x) :=
    ENNReal.ofReal_sub _ (abs_nonneg _)
  simp_rw [hs]
  rw [lintegral_sub hB hfin (Eventually.of_forall (fun x =>
    ENNReal.ofReal_le_ofReal (hBA x))), hA]

end EHP

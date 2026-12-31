
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.FourierWhittaker
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Integration in quotient coordinates. The measure normalization is structural
and independent of the automorphic forms and the complex parameter. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global
open MeasureTheory Function

variable {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace C]
  {ν : Measure X} {ξ : Measure C} {ρ : Measure Y}

/-- A measured parametrization of the larger fundamental domain. -/
structure Chart (ν : Measure X) (ξ : Measure C) (ρ : Measure Y) where
  coords : X × C ≃ᵐ Y
  change : MeasurePreserving coords (ν.prod ξ) ρ

variable [SFinite ν] [SFinite ξ]

theorem Chart.integrate (D : Chart ν ξ ρ) (H : Y → ℂ) (h : Integrable H ρ)
    (k : X → C → ℂ) (e : ∀ x c, H (D.coords (x, c)) = k x c) :
    (∫ y, H y ∂ρ) = ∫ x, ∫ c, k x c ∂ξ ∂ν := by
  rw [← D.change.integral_comp' H, integral_prod (fun p => H (D.coords p)) (D.change.integrable_comp_of_integrable h)]
  simp only [e]

theorem Chart.sum [Countable C] [MeasurableSingletonClass C]
    (D : Chart ν (Measure.count : Measure C) ρ) (H : Y → ℂ) (h : Integrable H ρ)
    (k : X → C → ℂ) (e : ∀ x c, H (D.coords (x, c)) = k x c) :
    (∫ y, H y ∂ρ) = ∫ x, ∑' c, k x c ∂ν := by
  rw [D.integrate H h k e]
  apply integral_congr_ae
  filter_upwards [(D.change.integrable_comp_of_integrable h).prod_right_ae] with x hx
  have hi : Integrable (k x) Measure.count := by
    simpa only [comp_apply, e] using hx
  rw [integral_countable hi]
  simp [Measure.real_def]

theorem Chart.summable [Countable C] [MeasurableSingletonClass C]
    (D : Chart ν (Measure.count : Measure C) ρ) (H : Y → ℂ) (h : Integrable H ρ)
    (k : X → C → ℂ) (e : ∀ x c, H (D.coords (x, c)) = k x c) :
    ∀ᵐ x ∂ν, Summable (k x) := by
  filter_upwards [(D.change.integrable_comp_of_integrable h).prod_right_ae] with x hx
  apply Summable.of_norm
  apply integrable_count_iff.mp
  simpa only [comp_apply, e] using hx

end LanglandsAutomorphic.GL2Global

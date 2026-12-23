import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Calculus.ContDiff.Defs

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/BSD/RADCOM/C10/Var/Div.lean
   Original module: OAI.NumberTheory.BSD.RADCOM.C10.Var.Div -/
section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Set Topology Filter MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace DivBound

 
structure Test (Ω : Set E) (φ : E → ℝ) : Prop where
  smooth : ContDiff ℝ 1 φ
  nonneg : ∀ x, 0 ≤ φ x
  compact : HasCompactSupport φ
  loc : tsupport φ ⊆ interior Ω

 
def pairing (φ : E → ℝ) (F : E → E) (c : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ φ x (F x) + φ x * c x

end DivBound

 
structure DivBound (Ω : Set E) (F : E → E) (c : E → ℝ) : Prop where
  continuousOn : ContinuousOn F Ω
  cost : ContinuousOn c Ω
  weak {φ : E → ℝ} (hφ : DivBound.Test Ω φ)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    0 ≤ ∫ x, DivBound.pairing φ F c x ∂μ

end OAI.NumberTheory.BSD.RADCOM

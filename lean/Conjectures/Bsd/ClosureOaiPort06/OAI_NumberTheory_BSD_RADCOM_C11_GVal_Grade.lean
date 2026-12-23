import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_MatrixMeasurable
import Conjectures.Bsd.ClosureOaiPort05.OAI_NumberTheory_BSD_RADCOM_C11_GVal_Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/BSD/RADCOM/C11/GVal/Grade.lean
   Original module: OAI.NumberTheory.BSD.RADCOM.C11.GVal.Grade -/
section

open MeasureTheory
open scoped Matrix.Norms.Frobenius
namespace OAI.NumberTheory.BSD.RADCOM.C11

structure GradeLabel (β : ℝ) (S : Finset TBin) (μ : Measure GVal) : Prop where
  prob : IsProbabilityMeasure μ
  g_symm : ∀ᵐ x ∂μ, x.g.IsSymm
  t_symm : ∀ᵐ x ∂μ, x.t.IsSymm
  t_mem : ∀ᵐ x ∂μ, x.t ∈ S
  g_memLp : MemLp GVal.g 2 μ
  mean_g : ∫ x, x.g ∂μ = 0
  mean_t : ∫ x, realM x.t ∂μ = 0
  det : ∫ x, (realM x.t).det ∂μ = 0
  mixed u v : ∫ x, quadM x.g u * quadM (realM x.t) v ∂μ = β⁻¹ * (u ⬝ᵥ v)^2

end OAI.NumberTheory.BSD.RADCOM.C11

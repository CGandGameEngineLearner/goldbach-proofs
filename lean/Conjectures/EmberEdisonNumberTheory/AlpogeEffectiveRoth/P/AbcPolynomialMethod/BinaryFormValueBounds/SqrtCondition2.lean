import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.CoefficientNorm

section

noncomputable section
namespace Arithmetic.Roth

def polynomialInProof_56 (c : Fin 4 → ℤ) : Polynomial ℂ :=
  Polynomial.C (c 0 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (c 1 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (c 2 : ℂ) * Polynomial.X + Polynomial.C (c 3 : ℂ)

def HscalarPolynomialCondition (β xNeZeroIsHomogeneousXNotMem : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → hscalarImpl c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y →
    15 * (polynomialInProof_56 c).mahlerMeasure * max 1 xNeZeroIsHomogeneousXNotMem ≤ y →
      ((polynomialInProof_56 c).mahlerMeasure * y) ^ (-sqrtInProof_8 β) / 150 < |α - x / y|

def SqrtCondition_4 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ xNeZeroIsHomogeneousXNotMem : ℝ, HscalarPolynomialCondition β xNeZeroIsHomogeneousXNotMem

def SqrtCondition_3 (xNeZeroIsHomogeneousXNotMem : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → HscalarPolynomialCondition (1 / ((n : ℝ) + 1)) (xNeZeroIsHomogeneousXNotMem n)

end Arithmetic.Roth

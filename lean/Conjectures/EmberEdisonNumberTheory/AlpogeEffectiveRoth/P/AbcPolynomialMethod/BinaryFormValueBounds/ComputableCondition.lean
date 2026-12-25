import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.CoefficientNorm

section

noncomputable section
namespace Arithmetic.Roth
open MvPolynomial

def rangeInProof_8 (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ((2 * n - 1).choose (n + i) : ℝ) * s ^ (n + i) * (1 - s) ^ (n - 1 - i)

def RangeCondition (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * rangeInProof_8 n (1 / κ) ≤ 1

def maxInProof_14 (x y : ℤ) : ℝ := max |(x : ℝ)| |(y : ℝ)|

def IsHomogeneousSquarefreeCondition (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  F.IsHomogeneous d ∧ Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)

def DerivationLamCondition_2 (d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → optionEquivLeftEqAeval_2 F x y ≠ 0 → C * (1 + Real.log (IsOpenIsConnectedCondition F)) ≤ Real.log (maxInProof_14 x y) →
    ((d : ℝ) - κ - β) * Real.log (maxInProof_14 x y) < Real.log |(optionEquivLeftEqAeval_2 F x y : ℝ)|

def RangeConditionMvPolynomialCondition : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, RangeCondition n d κ → β ≤ d - κ → ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → DerivationLamCondition_2 d κ β C F

def RangeConditionMvPolynomialCondition_2 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, RangeCondition n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → DerivationLamCondition_2 d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def ComputableCondition_27 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ RangeConditionMvPolynomialCondition_2 fun n d t => C (n, d, t)

def IsRothExponentAdmissible (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)

def BinaryFormBounds (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, IsRothExponentAdmissible n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → DerivationLamCondition_2 d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def RothBoundAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C * (1 + Real.log (coefficientNorm f)) ≤ Real.log y →
      (y : ℝ) ^ (-2 - ε) < |α - x / y|

def ArithmeticRothCondition_16 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, RothBoundAt d ε C

def RothThresholds (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → RothBoundAt d (1 / ((t : ℝ) + 1)) (C d t)

def ComputableCondition_21 : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ RothThresholds fun d t => C (d, t)

theorem rangeConditionLeSub : RangeCondition 2 3 (11 / 4) ∧ 1 / ((4 : ℕ) + 1 : ℝ) ≤ (3 : ℕ) - (11 / 4 : ℝ) := by
  refine ⟨⟨by norm_num, ?_⟩, by norm_num⟩
  simp [rangeInProof_8, Finset.sum_range_succ, Nat.choose]
  norm_num

theorem arithmeticRoth_96 : IsRothExponentAdmissible 15 3 (11 / 4) := by
  refine ⟨by norm_num, ?_⟩
  norm_num

theorem mvPolynomialIdentity_251 :
    (X 0 ^ 3 - C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (5 : ℤ) 4 ∧ optionEquivLeftEqAeval_2 (X 0 ^ 3 - C 2 * X 1 ^ 3) 5 4 = -3 := by
  have h2 : (C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 := by
    simpa using (isHomogeneous_C (Fin 2) (2 : ℤ)).mul (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 3)
  refine ⟨(isHomogeneous_X_pow _ _).sub h2, ?_, ?_⟩
  · exact ⟨1, -1, by norm_num⟩
  · norm_num [optionEquivLeftEqAeval_2]

end Arithmetic.Roth

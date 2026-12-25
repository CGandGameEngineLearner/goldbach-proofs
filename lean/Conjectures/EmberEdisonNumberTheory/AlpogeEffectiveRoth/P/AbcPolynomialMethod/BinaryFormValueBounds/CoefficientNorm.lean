import Mathlib

section

noncomputable section
namespace Arithmetic.Roth
open MvPolynomial

def wt (a b : ℕ) : Fin 2 → ℕ := ![a, b]

def optionEquivLeftEqAeval_2 (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ℤ := eval ![x, y] Φ

def IsOpenIsConnectedCondition (Φ : MvPolynomial (Fin 2) ℤ) : ℝ := ∑ m ∈ Φ.support, |(Φ.coeff m : ℝ)|

def ratFuncSubmodule_2 (a b : ℕ) (x y : ℤ) : ℝ := max (|(x : ℝ)| ^ ((1 : ℝ) / a)) (|(y : ℝ)| ^ ((1 : ℝ) / b))

def rowIdentity_2 (a b δ : ℕ) : ℝ := Real.sqrt (δ * (a + b))

structure DataImpl (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop where
  pos : 0 < a
  le : a ≤ b
  isRelPrimeBind : Nat.Coprime a b
  factorialBound : a + b < δ
  iso : IsWeightedHomogeneous (wt a b) Φ δ
  squarefreePull : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Φ)
  adjoinMembership_2 : (a = 1 ∧ b = 1) ∨ (¬ (X 0 : MvPolynomial (Fin 2) ℤ) ∣ Φ ∧ ¬ (X 1 : MvPolynomial (Fin 2) ℤ) ∣ Φ)

def NumberFieldFinrankCondition_5 (a b δ : ℕ) (β C0 C1 : ℝ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, optionEquivLeftEqAeval_2 Φ x y ≠ 0 → C0 + C1 * Real.log (IsOpenIsConnectedCondition Φ) ≤ Real.log (ratFuncSubmodule_2 a b x y) →
    ratFuncSubmodule_2 a b x y ^ ((δ : ℝ) - rowIdentity_2 a b δ - β) < |(optionEquivLeftEqAeval_2 Φ x y : ℝ)|

def RowIdentityMvPolynomialCondition : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - rowIdentity_2 a b δ →
    ∃ C0 C1 : ℝ, ∀ Φ : MvPolynomial (Fin 2) ℤ, DataImpl a b δ Φ → NumberFieldFinrankCondition_5 a b δ β C0 C1 Φ

def RowIdentityMvPolynomialCondition_3 : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - rowIdentity_2 a b δ →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, DataImpl a b δ Φ → ∃ C0 : ℝ, NumberFieldFinrankCondition_5 a b δ β C0 0 Φ

def ComputableRowIdentityCondition : Prop :=
  ∃ C0 C1 : ℕ × ℕ × ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - rowIdentity_2 a b δ →
      ∀ Φ : MvPolynomial (Fin 2) ℤ, DataImpl a b δ Φ →
        NumberFieldFinrankCondition_5 a b δ (1 / ((n : ℝ) + 1)) (C0 (a, b, δ, n)) (C1 (a, b, δ, n)) Φ

def RowIdentityMvPolynomialCondition_2 (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - rowIdentity_2 a b δ → ∀ Φ : MvPolynomial (Fin 2) ℤ, DataImpl a b δ Φ →
    NumberFieldFinrankCondition_5 a b δ (1 / ((n : ℝ) + 1)) (C0 a b δ n) (C1 a b δ n) Φ

def MvPolynomialIsHomogeneousCondition_43 (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, F.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ x y : ℤ, optionEquivLeftEqAeval_2 F x y ≠ 0 → C0 + C1 * Real.log (IsOpenIsConnectedCondition F) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) →
      max |(x : ℝ)| |(y : ℝ)| ^ ((d : ℝ) - Real.sqrt (2 * d) - β) < |(optionEquivLeftEqAeval_2 F x y : ℝ)|

def SqrtCondition_5 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, MvPolynomialIsHomogeneousCondition_43 d β C0 C1

def coefficientNorm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

def PolynomialNatDegreeCondition_7 (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C0 + C1 * Real.log (coefficientNorm f) ≤ Real.log y →
      (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < |α - x / y|

def SqrtCondition_8 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, PolynomialNatDegreeCondition_7 d β C0 C1

def ComputableSqrtCondition : Prop :=
  ∃ C0 C1 : ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
      MvPolynomialIsHomogeneousCondition_43 d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n)) ∧
      PolynomialNatDegreeCondition_7 d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n))

def SqrtCondition_2 (C0 C1 : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
    MvPolynomialIsHomogeneousCondition_43 d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n) ∧ PolynomialNatDegreeCondition_7 d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n)

def SqrtCondition_6 (β xNeZeroIsHomogeneousXNotMem : ℝ) : Prop :=
  ∀ x y : ℤ,
    (x ^ 3 ≠ y ^ 2 → xNeZeroIsHomogeneousXNotMem ≤ ratFuncSubmodule_2 2 3 x y → ratFuncSubmodule_2 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|) ∧
    (4 * x ^ 3 ≠ y ^ 2 → xNeZeroIsHomogeneousXNotMem ≤ ratFuncSubmodule_2 2 3 x y →
      ratFuncSubmodule_2 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((4 * x ^ 3 - y ^ 2 : ℤ) : ℝ)|)

def SqrtSqrtConditionCondition_2 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ xNeZeroIsHomogeneousXNotMem : ℝ, SqrtCondition_6 β xNeZeroIsHomogeneousXNotMem

def SqrtSqrtConditionCondition (xNeZeroIsHomogeneousXNotMem : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → SqrtCondition_6 (1 / ((n : ℝ) + 1)) (xNeZeroIsHomogeneousXNotMem n)

def hscalarImpl (c : Fin 4 → ℤ) (x y : ℤ) : ℤ := c 0 * x ^ 3 + c 1 * x ^ 2 * y + c 2 * x * y ^ 2 + c 3 * y ^ 3

def arithmeticRoth_60 (c : Fin 4 → ℤ) : ℤ :=
  c 1 ^ 2 * c 2 ^ 2 - 4 * c 0 * c 2 ^ 3 - 4 * c 1 ^ 3 * c 3 - 27 * c 0 ^ 2 * c 3 ^ 2 + 18 * c 0 * c 1 * c 2 * c 3

def H3Impl (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (c 1 ^ 2 - 3 * c 0 * c 2) * x ^ 2 + (c 1 * c 2 - 9 * c 0 * c 3) * x * y + (c 2 ^ 2 - 3 * c 1 * c 3) * y ^ 2

def MvPolynomialIdealCondition (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (27 * c 0 ^ 2 * c 3 - 9 * c 0 * c 1 * c 2 + 2 * c 1 ^ 3) * x ^ 3
  + (27 * c 0 * c 1 * c 3 - 18 * c 0 * c 2 ^ 2 + 3 * c 1 ^ 2 * c 2) * x ^ 2 * y
  + (-27 * c 0 * c 2 * c 3 + 18 * c 1 ^ 2 * c 3 - 3 * c 1 * c 2 ^ 2) * x * y ^ 2
  + (-27 * c 0 * c 3 ^ 2 + 9 * c 1 * c 2 * c 3 - 2 * c 2 ^ 3) * y ^ 3

theorem powEqHscalar (c : Fin 4 → ℤ) (x y : ℤ) :
    4 * H3Impl c x y ^ 3 - MvPolynomialIdealCondition c x y ^ 2 = 27 * arithmeticRoth_60 c * hscalarImpl c x y ^ 2 := by
  unfold H3Impl MvPolynomialIdealCondition arithmeticRoth_60 hscalarImpl; ring

def sqrtInProof_8 (β : ℝ) : ℝ := Real.sqrt (15 / 2) + β / 2

def HscalarSqrtCondition (β xNeZeroIsHomogeneousXNotMem : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (x y : ℤ), arithmeticRoth_60 c ≠ 0 → hscalarImpl c x y ≠ 0 → xNeZeroIsHomogeneousXNotMem ≤ ratFuncSubmodule_2 2 3 (H3Impl c x y) (MvPolynomialIdealCondition c x y) →
    ratFuncSubmodule_2 2 3 (H3Impl c x y) (MvPolynomialIdealCondition c x y) ^ (6 - 2 * sqrtInProof_8 β) < 27 * |(arithmeticRoth_60 c : ℝ)| * (hscalarImpl c x y : ℝ) ^ 2

def SqrtCondition_10 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ xNeZeroIsHomogeneousXNotMem : ℝ, HscalarSqrtCondition β xNeZeroIsHomogeneousXNotMem

def addBound_7 (c : Fin 4 → ℤ) : ℝ := max (max |(c 0 : ℝ)| |(c 1 : ℝ)|) (max |(c 2 : ℝ)| |(c 3 : ℝ)|)

def HscalarAddBoundCondition (β xNeZeroIsHomogeneousXNotMem : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → hscalarImpl c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y → 30 * addBound_7 c * max 1 xNeZeroIsHomogeneousXNotMem ≤ y →
      (2 * addBound_7 c * y) ^ (-sqrtInProof_8 β) / 150 < |α - x / y|

def SqrtCondition_9 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ xNeZeroIsHomogeneousXNotMem : ℝ, HscalarAddBoundCondition β xNeZeroIsHomogeneousXNotMem

def ComputableCondition_7 (xNeZeroIsHomogeneousXNotMem : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 →
    HscalarSqrtCondition (1 / ((n : ℝ) + 1)) (xNeZeroIsHomogeneousXNotMem n) ∧ HscalarAddBoundCondition (1 / ((n : ℝ) + 1)) (xNeZeroIsHomogeneousXNotMem n)

def SqrtConditionCondition_3 : Prop := RowIdentityMvPolynomialCondition ∧ RowIdentityMvPolynomialCondition_3 ∧ SqrtCondition_5 ∧ SqrtCondition_8 ∧ SqrtSqrtConditionCondition_2 ∧ SqrtCondition_10 ∧ SqrtCondition_9
def ArithmeticRothCondition_51 : Prop := ComputableRowIdentityCondition ∧ ComputableSqrtCondition

end Arithmetic.Roth

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.CoefficientNorm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.SqrtCondition2

section

namespace Arithmetic.Roth

def arithmeticRoth_24 (δ n : ℕ) : ℕ := (3 * δ + 4) * (n + 1)
def arithmeticRoth_58 (δ n : ℕ) : ℕ := (δ + arithmeticRoth_24 δ n + 2) ^ 8
def arithmeticRoth_54 (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (arithmeticRoth_58 δ n) + 1
def arithmeticRoth_61 (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (arithmeticRoth_58 δ n) + 1
def arithmeticRoth_57 (C0 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C0 1 1 d n + 4 * d * (n + 1) + 4
def arithmeticRoth_56 (C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C1 1 1 d n + 4 * (d + 1) * (n + 1)
def arithmeticRoth_90 (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (C0 2 3 6 n + 2 * C1 2 3 6 n)

end Arithmetic.Roth

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def mvPolynomialInProof_116 (Φ : MvPolynomial (Fin 2) ℤ) : Unit → MvPolynomial (Fin 3) ℤ :=
  fun _ => X 2 - rename (Fin.castSucc : Fin 2 → Fin 3) Φ

def mvPolynomialInProof_95 (i : Fin 2) (σ : ℤ) : ℕ → Unit → MvPolynomial (Fin 3) ℤ := fun _ _ => C σ * X (Fin.castSucc i)

def matrixInProof_65 (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : Fin 3 → ℤ := ![x, y, optionEquivLeftEqAeval_2 Φ x y]

def NullSubfieldCondition_3 (p : ℕ) [Fact p.Prime] (k K : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (i : Fin 2) (σ x y : ℤ)
    (τ : Fin 3 → ℝ) (γ : ℝ) : Prop :=
  ∃ F ∈ null p (ResidueGeometry.PrimeFieldClosure p) 2 k (fun j => aeval (aevalIdentity p (fun _ : Fin 3 => 2) (ResidueGeometry.PrimeFieldClosure p)) (mvPolynomialInProof_116 Φ j)) τ
      (fun _ => γ) (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_95 i σ j f)) ^ K) 1,
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin 3 => 2) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (matrixInProof_65 Φ x y)) F ≠ 0

def MvPolynomialDataCondition_8 (a b δ k K : ℕ) (e μ : ℝ) : Prop :=
  ∀ Φ : MvPolynomial (Fin 2) ℤ, DataImpl a b δ Φ → ∃ D : ℤ, D ≠ 0 ∧ intLogHeight D ≤ k * (1 + Real.log (IsOpenIsConnectedCondition Φ)) ∧
    ∀ (i : Fin 2) (σ x y : ℤ), (σ = 1 ∨ σ = -1) → x ≠ 0 → y ≠ 0 → optionEquivLeftEqAeval_2 Φ x y ≠ 0 →
    ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * optionEquivLeftEqAeval_2 Φ x y * D →
    ∀ (s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ a * s → 0 ≤ τ 1 → τ 1 ≤ b * s → 0 ≤ τ 2 →
      τ 2 ≤ δ * s → NullSubfieldCondition_3 p k K Φ i σ x y τ (s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ)

def MaxRowIdentityCondition (a b δ n k K : ℕ) (e μ : ℝ) : Prop :=
  3 ≤ k ∧ δ ≤ k ∧ K ≤ k ∧ 0 < μ ∧ (δ : ℝ) * μ ≤ a * K + e ∧
    e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (rowIdentity_2 a b δ + 1 / ((n : ℝ) + 1))

def RowIdentityCondition : Prop :=
  ∀ a b δ n : ℕ, 0 < a → a ≤ b → a + b < δ → 1 / ((n : ℝ) + 1) ≤ δ - rowIdentity_2 a b δ →
    ∃ (K : ℕ) (e μ : ℝ), MaxRowIdentityCondition a b δ n (arithmeticRoth_58 δ n) K e μ ∧ MvPolynomialDataCondition_8 a b δ (arithmeticRoth_58 δ n) K e μ

def MvPolynomialDataCondition_3 : Prop :=
  ∀ (a b δ n k K J₀ Q : ℕ) (e μ : ℝ), 0 < a → a ≤ b → a + b < δ → MaxRowIdentityCondition a b δ n k K e μ →
    MvPolynomialDataCondition_8 a b δ k K e μ → IntegerPrimeVanishingCriterion (Fin 3) Unit Unit 2 1 k J₀ Q →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, DataImpl a b δ Φ → NumberFieldFinrankCondition_5 a b δ (1 / ((n : ℝ) + 1)) (J₀ + 1) (Q + 1) Φ

def SqrtCondition_13 : Prop := RowIdentityMvPolynomialCondition → SqrtCondition_5
def SqrtCondition_7 : Prop := SqrtCondition_5 → SqrtCondition_8
def SqrtCondition_14 : Prop := RowIdentityMvPolynomialCondition → SqrtSqrtConditionCondition_2
def SqrtCondition_11 : Prop :=
  ∀ β xNeZeroIsHomogeneousXNotMem : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → HscalarSqrtCondition β xNeZeroIsHomogeneousXNotMem → HscalarAddBoundCondition β xNeZeroIsHomogeneousXNotMem ∧ HscalarPolynomialCondition β xNeZeroIsHomogeneousXNotMem
def SqrtConditionArithmeticRothCondition : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, RowIdentityMvPolynomialCondition_2 C0 C1 → SqrtCondition_2 (arithmeticRoth_57 C0) (arithmeticRoth_56 C1)
def ArithmeticRothCondition_50 : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, RowIdentityMvPolynomialCondition_2 C0 C1 → SqrtSqrtConditionCondition (arithmeticRoth_90 C0 C1)

end Arithmetic.Roth

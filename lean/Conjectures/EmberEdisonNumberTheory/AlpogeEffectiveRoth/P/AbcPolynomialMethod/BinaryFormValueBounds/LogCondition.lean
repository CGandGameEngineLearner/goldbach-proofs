import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.ArithmeticRothCondition

section

namespace Arithmetic.Roth

def arithmeticRoth_13 (n d t : ℕ) : ℕ := 32 * n * d ^ 2 * (t + 1)

def factorialInProof_5 (S N : ℕ) : ℕ := (N + 1) ^ 2 ^ S

def arithmeticRoth_12 (n d t : ℕ) : ℕ := (d - 1) * (n + 2) * (arithmeticRoth_13 n d t + 1)

def factorialInProof_9 (n d t : ℕ) : ℕ := factorialInProof_5 (2 * (n - 1)) (arithmeticRoth_13 n d t) + arithmeticRoth_12 n d t + 4 * n

def factorialInProof_27 (n d t : ℕ) : ℕ := 6 * factorialInProof_9 n d t + arithmeticRoth_13 n d t + 8 * (d + 2)

def arithmeticRoth_10 (J₀ Q k : ℕ) : ℕ := (J₀ + Q + 1) * (k + 1) ^ 2

def arithmeticRoth_20 (C d : ℕ) : ℕ := (C + 1) * (d + 2) ^ 2

def factorialInProof_103 (B : ℕ → ℕ) (n d t : ℕ) : ℕ := arithmeticRoth_20 (arithmeticRoth_10 (B (factorialInProof_27 n d t)) (B (factorialInProof_27 n d t)) (factorialInProof_27 n d t)) d

def logInProof_29 (d t : ℕ) : ℕ := 12 * (Nat.log 2 d + 1) * (t + 1) ^ 2 + 2

def arithmeticRoth_9 (t : ℕ) : ℕ := 12 * t + 11

def logInProof_40 (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ := (d + 4) * (C (logInProof_29 d t) d (arithmeticRoth_9 t) + 8 * (d + 2) * (t + 1))

end Arithmetic.Roth

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def mvPolynomialInProof_170 : ℕ → Fin 2 → MvPolynomial (Fin 3) ℤ
  | 0 => ![X 1, 1]
  | _ + 1 => ![X 0, X 1]

def arithmeticRoth_34 (K g : ℕ) : ℕ → Fin 2 → ℕ
  | 0 => ![K, 0]
  | _ + 1 => ![g, g]

def arithmeticRoth_18 (γ₀ γ₁ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | _ + 1 => γ₁

def NullSubfieldCondition_4 (p : ℕ) [Fact p.Prime] (n k K h : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (τ : Fin 3 → ℝ)
    (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (ResidueGeometry.PrimeFieldClosure p) n k (fun j => aeval (aevalIdentity p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p)) (mvPolynomialInProof_116 F j)) τ
      (arithmeticRoth_18 γ₀ γ₁)
      (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_170 j f)) ^ arithmeticRoth_34 K (3 * h) j f) 2,
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin 3 => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (matrixInProof_65 F x y)) P ≠ 0

def MvPolynomialLogCondition (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → optionEquivLeftEqAeval_2 F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ intLogHeight D ≤ k * (1 + Real.log (IsOpenIsConnectedCondition F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → optionEquivLeftEqAeval_2 F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * D →
  ∀ (lam s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 →
    τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    NullSubfieldCondition_4 p n k K h F x y τ (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))

def ArithmeticRothCondition_8 (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  1 ≤ t₀ ∧ 1 ≤ h ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧ 0 ≤ κ ∧
    κ * ((t₀ : ℝ) - 1) ≤ K + e + 1 ∧ (e : ℝ) + 1 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1)

def AdmFactorialCondition (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, ArithmeticRothCondition_8 n d (factorialInProof_27 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      MvPolynomialLogCondition n d (factorialInProof_27 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

def RangeConditionCondition : Prop := AdmFactorialCondition RangeCondition

def AdmMvPolynomialCondition (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → DerivationLamCondition_2 d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def IsCoprimeLogCondition_3 (d : ℕ) (κ C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → optionEquivLeftEqAeval_2 F x y ≠ 0 →
    C * (1 + Real.log (IsOpenIsConnectedCondition F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ) * Real.log (min x y : ℝ) < Real.log |(optionEquivLeftEqAeval_2 F x y : ℝ)|

def MvPolynomialCondition_10 : Prop :=
  ∀ (n d k K h e t₀ J₀ Q : ℕ) (κ : ℝ), 3 ≤ d → ArithmeticRothCondition_8 n d k K h e t₀ κ → MvPolynomialLogCondition n d k K h e t₀ κ →
    IntegerPrimeVanishingCriterion (Fin 3) Unit (Fin 2) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → optionEquivLeftEqAeval_2 F 1 0 ≠ 0 → IsCoprimeLogCondition_3 d κ (arithmeticRoth_10 J₀ Q k) F

def MvPolynomialCondition_9 : Prop :=
  ∀ (d C : ℕ) (κ : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → optionEquivLeftEqAeval_2 F 1 0 ≠ 0 → IsCoprimeLogCondition_3 d κ C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → DerivationLamCondition_2 d κ 0 (arithmeticRoth_20 C d) F

def LogCondition_13 : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, BinaryFormBounds C → RothThresholds (logInProof_40 C)

end Arithmetic.Roth

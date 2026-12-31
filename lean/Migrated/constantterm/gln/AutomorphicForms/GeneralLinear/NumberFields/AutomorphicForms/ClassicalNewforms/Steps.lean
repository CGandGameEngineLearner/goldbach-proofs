-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Statement
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Steps

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
def WeakFunctionalEquation (β : Nat.Primes → Multiset ℂ) (μ : Multiset ℂ) (Q : ℝ) (ε : ℂ) : Prop := (∃ D, ∀ p, (β p).card ≤ D ∧ ∀ z ∈ β p, z ≠ 0 ∧ ‖z‖ < √((p : ℕ) : ℝ)) ∧ (∀ m ∈ μ, 0 ≤ m.re) ∧ 0 < Q ∧ ‖ε‖ = 1 ∧
  ∃ (T : Multiset ℝ) (Λ : ℂ → ℂ), Differentiable ℂ Λ ∧ (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧ ∀ s : ℂ, 2 < s.re → HasProd (fun p => (SatakeSystemBackground.eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s)))⁻¹)
    (Λ s * SelbergMembership.ig μ s / ((Q : ℂ) ^ (s / 2) * (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod))
def St_uniq : Prop := ∀ β μ Q ε β' μ' Q' ε', WeakFunctionalEquation β μ Q ε → WeakFunctionalEquation β' μ' Q' ε' → β =ᶠ[cofinite] β' → β = β' ∧ μ = μ' ∧ Q = Q' ∧ ε = ε'

def DeltaAdelic (b : ℕ → ℂ) : Prop :=
  FiniteCoverTheory.Statement.HasAdelicForm (1 : DirichletCharacter ℂ 1)
    (fun p => (√(p : ℝ) : ℂ) ^ 11 * b p) 11 (((11 : ℕ) : ℂ) / 2)

def DeltaEquation (b : ℕ → ℂ) : Prop :=
  WeakFunctionalEquation (fun p => roots (1 : DirichletCharacter ℂ 1) b p)
    ((ArchimedeanType.hol 11).shifts 0 1) ((1 : ℕ) : ℝ) 1

end GeneralLinearForms.ClassicalNewforms

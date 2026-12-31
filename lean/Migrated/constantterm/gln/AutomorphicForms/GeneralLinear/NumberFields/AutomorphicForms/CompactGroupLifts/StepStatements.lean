-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.Assembly.EulerProducts.EntireCancellation
import AutomorphicForms.GeneralLinear.Assembly.EulerProducts.FiniteProducts
import AutomorphicForms.GeneralLinear.Assembly.Lifts.Exactness
import AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.SatakeMultisets.Evaluation
import AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.CuspForm.CriticalLineReflection
import GaussianModel.MaassForms.RamanujanSelbergSatoTate.CharacterRelation.Progression
import GaussianModel.RankTwo.Automorphic.Covers.Defs
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open Maass.Further.Relation (HasOrder point)
def IsLogDerivTerms (b : Nat.Primes → ℕ+ → ℂ) : Prop := ∃ (A B : Nat.Primes → Multiset ℂ) (L : ℂ → ℂ) (T : ℝ), (∀ p, ∀ z ∈ A p + B p, z ≠ 0 ∧ ‖z‖ ≤ 1) ∧
  (∀ p (j : ℕ+), b p j = ps j (A p) - ps j (B p)) ∧ Meromorphic L ∧ (∀ s : ℂ, s.re ≠ 1 / 2 → T < |s.im| → HasOrder L s 0) ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes => eulerFactorPolynomial (B p) (((p : ℕ) : ℂ) ^ (-s)) / eulerFactorPolynomial (A p) (((p : ℕ) : ℂ) ^ (-s))) (L s)
structure Slices (H : Type) [Group H] [TopologicalSpace H] where
  T : ℕ+ → Set H
  E : ℕ+ → C(H, ℂ) →ₗ[ℂ] ℂ
  pow : ∀ (j m : ℕ+), ∀ u ∈ T j, u ^ (m : ℕ) ∈ T (j * m)
  zero : ∀ j (φ : C(H, ℂ)), (∀ u ∈ T j, φ u = 0) → E j φ = 0
  faith : ∀ j (φ : C(H, ℂ)), E j (φ * star φ) = 0 → ∀ u ∈ T j, φ u = 0

end GeneralLinearForms.Local

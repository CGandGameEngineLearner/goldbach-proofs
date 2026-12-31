-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.Steps
import GaussianModel.Signature
import GaussianModel.RankTwo.Automorphic.Covers.Curve.VerticalShifts
import GaussianModel.RankTwo.Automorphic.Covers.Curve.MaximumPrinciple

open Filter Topology Complex MeasureTheory
open GaussianFoundations (Flow)
open GaussianFoundations.Zeros QuaternionForms
open scoped ComplexConjugate ENNReal

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open Automorphic (IsChar)
open Automorphic.Curve (zeros poisson)

instance factPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
abbrev LocalWeilGroupProdSphere (p : Nat.Primes) : Type := WeilGroup p × GaussianFoundations.Lie.S3
def term {p : Nat.Primes} (φ : LocalWeilGroupProdSphere p → ℂ) (k : ℕ+) : ℂ := (∫ g in {g | WeilGroup.deg g.1 = (k : ℕ)}, φ g ∂WeilGroup.measure p) / Real.log (p : ℕ)
def cnd {p : Nat.Primes} (φ : LocalWeilGroupProdSphere p → ℂ) : ℝ≥0∞ := ∫⁻ g in {g | WeilGroup.deg g.1 = 0}, .ofReal ((φ 1).re - (φ g).re) ∂WeilGroup.measure p
def LocalRamificationGroup (p : Nat.Primes) (s : ℝ) : Subgroup (LocalWeilGroupProdSphere p) := (WeilGroup.ramificationGroup p s).prod ⊥
def Rat (b : ℕ+ → ℂ) : Prop := ∃ A B : Multiset ℂ, (∀ z ∈ A + B, z ≠ 0 ∧ ‖z‖ ≤ 1) ∧ ∀ k : ℕ+, b k = ps k A - ps k B

structure ExplicitFormulaTermRules (p : Nat.Primes) : Prop where
  mass (k : ℕ+) : WeilGroup.measure p {g | WeilGroup.deg g.1 = (k : ℕ)} = .ofReal (Real.log (p : ℕ))
  one : term (1 : LocalWeilGroupProdSphere p → ℂ) = 1
  le {n} {f : LocalWeilGroupProdSphere p → ℂ} : IsChar n f → ∀ k, ‖term f k‖ ≤ n
  add {m n} {f g : LocalWeilGroupProdSphere p → ℂ} : IsChar m f → IsChar n g → term (f + g) = term f + term g
  cj (f : LocalWeilGroupProdSphere p → ℂ) : term (star f) = star (term f)
  smul {f : LocalWeilGroupProdSphere p → ℂ} (g) {k : ℕ+} {c} : (∀ x, WeilGroup.deg x.1 = (k : ℕ) → f x = c) → term (f * g) k = c * term g k
  rat {n} {f : LocalWeilGroupProdSphere p → ℂ} : IsChar n f → Rat (term f)
  unit {e : LocalWeilGroupProdSphere p → ℂ} : IsChar 1 e → ‖term e 1‖ = 1 → ∀ x, WeilGroup.deg x.1 = 0 → e x = 1
  deep {n s} {e g : LocalWeilGroupProdSphere p → ℂ} : IsChar 1 e → IsChar n g → Kills g (LocalRamificationGroup p s) → ¬Kills e (LocalRamificationGroup p s) → term (e * g) = 0
def St_term : Prop := ∀ p, ExplicitFormulaTermRules p
structure ConductorRules (p : Nat.Primes) : Prop where
  add {m n} {f g : LocalWeilGroupProdSphere p → ℂ} : IsChar m f → IsChar n g → cnd (f + g) = cnd f + cnd g
  smul {f : LocalWeilGroupProdSphere p → ℂ} (g) {m : ℕ} : (∀ x, WeilGroup.deg x.1 = 0 → f x = m) → cnd (f * g) = m * cnd g
  deep {n s} {e g : LocalWeilGroupProdSphere p → ℂ} : IsChar 1 e → IsChar n g → Kills g (LocalRamificationGroup p s) → ¬Kills e (LocalRamificationGroup p s) → cnd (e * g) = n * cnd e
  slope {n} {g : LocalWeilGroupProdSphere p → ℂ} {s : ℝ} : IsChar n g → cnd g < .ofReal ((s - 1) * Real.log (p : ℕ)) → Kills g (LocalRamificationGroup p s)
  bound (s) : ∃ B : ℝ, ∀ e : LocalWeilGroupProdSphere p → ℂ, IsChar 1 e → Kills e (LocalRamificationGroup p s) → (cnd e).toReal ≤ B
def ConductorRulesAllPrimes : Prop := ∀ p, ConductorRules p
end GeneralLinearForms.Converse

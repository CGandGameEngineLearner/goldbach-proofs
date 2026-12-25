import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.HNeIsHomogeneous
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.FactorizationRadicalPos

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.modularFormCard
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

abbrev LtImpl (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace LtImpl
variable {r : ℕ}
abbrev coeffGt : LtImpl r := .inl 0
abbrev equivPerm_2 : LtImpl r := .inl 1
abbrev aevalEqCoeff : LtImpl r := .inl 2
abbrev b0Impl : LtImpl r := .inl 3
abbrev a : LtImpl r := .inl 4
abbrev b : LtImpl r := .inl 5
abbrev c : LtImpl r := .inl 6
abbrev m : LtImpl r := .inl 7
abbrev s : LtImpl r := .inl 8
abbrev t : LtImpl r := .inl 9
abbrev maxLeRange : LtImpl r := .inl 10
abbrev q (i : Fin 3) : LtImpl r := .inr (.inl i)
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : LtImpl r := .inr (.inr (v, j))
end LtImpl

def finrankEqSubmodule (r : ℕ) (v : Fin 3) : MvPolynomial (LtImpl r) ℤ := ∏ j, X (LtImpl.u v j) ^ ex r j
def mvPolynomialInProof_4 (r : ℕ) : MvPolynomial (LtImpl r) ℤ := ∏ v, ∏ j, X (LtImpl.u v j) ^ (ex r j - 1)
def rel (r : ℕ) : Fin 7 → MvPolynomial (LtImpl r) ℤ :=
  ![X LtImpl.aevalEqCoeff - finrankEqSubmodule r 0 * (finrankEqSubmodule r 2 * X (LtImpl.q 1) + X LtImpl.equivPerm_2 ^ r * finrankEqSubmodule r 1 * X (LtImpl.q 2)),
    X LtImpl.b0Impl - finrankEqSubmodule r 1 * (finrankEqSubmodule r 2 * X (LtImpl.q 0) - X LtImpl.coeffGt ^ r * finrankEqSubmodule r 0 * X (LtImpl.q 2)),
    X LtImpl.a - X LtImpl.coeffGt ^ r * X LtImpl.aevalEqCoeff,
    X LtImpl.b - X LtImpl.equivPerm_2 ^ r * X LtImpl.b0Impl,
    X LtImpl.c - (X LtImpl.a + X LtImpl.b),
    X LtImpl.m - (X LtImpl.s * X LtImpl.b + X LtImpl.t * X LtImpl.a),
    X LtImpl.maxLeRange - mvPolynomialInProof_4 r]
def mvPolynomialIffValuation (r : ℕ) : ℕ → LtImpl r
  | 0 => LtImpl.maxLeRange
  | _ + 1 => LtImpl.c

def submoduleInProof_26 (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
def subgroupEquiv (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
def germFilter (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => submoduleInProof_26 m * (l - (2 * s + 1))
  | j + 1 => subgroupEquiv d κ (j + 1)
def gam (d r s l m κ : ℕ) (τ : LtImpl r → ℝ) : ℕ → ℝ
  | 0 => d * submoduleInProof_26 m * ((τ LtImpl.aevalEqCoeff + τ LtImpl.b0Impl) * (l + s) + (τ LtImpl.coeffGt + τ LtImpl.equivPerm_2) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ LtImpl.a) (max (τ LtImpl.b) (τ LtImpl.c)) +
      ((d - 1) * τ LtImpl.c + τ LtImpl.m) * ∑ i ∈ Finset.range (j + 1), (subgroupEquiv d κ (i + 1) : ℝ)
def powEqMul (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (submoduleInProof_26 m * (l + s + 1) + subgroupEquiv d κ (d + 1))

def IsDomainIsUnitCondition (s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      grpOver p _ K h ∈ submoduleInProof_123 p K m r l (8 * (m + 1) ^ 2 : ℕ) s δ

def submoduleInProof_180 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : LtImpl r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (idealMvPowerSeries K fun _ : LtImpl r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => aevalIdentity p (fun _ : LtImpl r × Fin d => m + 1) K (y, x.2)) (rel r x.1)) (fun x => τ x.1) γ
    fun j _ => (∏ i, grpOver p _ K (X (mvPolynomialIffValuation r j, i))) ^ g j

def CardPrimeCondition : Prop :=
  ∀ s l m κ d r k : ℕ, IsDomainIsUnitCondition s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → powEqMul d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : LtImpl r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (∏ i, X (LtImpl.c, i) ^ e i * X (LtImpl.m, i) ^ e' i) ∈
        submoduleInProof_180 p (ResidueGeometry.PrimeFieldClosure p) d r m k τ (gam d r s l m κ τ) (germFilter d s l m κ) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]
def varLocalHeight (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
def logDiscr (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

structure RelAevalAllRelData (d r : ℕ) (δ h o : ℝ) (z : LtImpl r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z LtImpl.c ≠ 0 ∧ z LtImpl.m ≠ 0
  all : ∀ x, varLocalHeight (z x) ≤ 10 * d * h
  factorialBound : ∀ x ∈ ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.a, LtImpl.b, LtImpl.c} : Set (LtImpl r)), varLocalHeight (z x) ≤ h + o
  unit : varLocalHeight (z LtImpl.coeffGt) ≤ h / r + o ∧ varLocalHeight (z LtImpl.equivPerm_2) ≤ h / r + o
  small : varLocalHeight (z LtImpl.m) ≤ o
  notBallCountable : d * (h - o) ≤ intLogHeight (Algebra.norm ℤ (z LtImpl.c))
  lo : d * (varLocalHeight (z LtImpl.aevalEqCoeff) + varLocalHeight (z LtImpl.b0Impl) + h * (δ - 6 / r) - o) ≤ intLogHeight (Algebra.norm ℤ (z LtImpl.maxLeRange))
  hi : intLogHeight (Algebra.norm ℤ (z LtImpl.maxLeRange)) ≤ 10 * d * h
end Field

def NumberFieldLmulCharpolyCondition (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → AbcStatement.logarithmicRadical x ≤ (1 - δ) * AbcStatement.ht x →
      cF d r * logDiscr F ≤ AbcStatement.ht x →
      ∃ (h : ℝ) (z : LtImpl r → 𝓞 F), AbcStatement.ht x ≤ h ∧ RelAevalAllRelData d r (δ / 2 ^ (d + 2)) h (cF d r * logDiscr F) z

def lamIdentityMatrix (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
def lamIdentity (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
def matrixInProof_63 (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := lamIdentityMatrix d t * cF d (lamIdentityMatrix d t) + J₀ + Q + 1

def MaxCandidateOrderCondition : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), NumberFieldLmulCharpolyCondition cF → CardPrimeCondition → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d → IsDomainIsUnitCondition s (lamIdentity s d t) m κ →
    NumberFieldFinrankCondition_11 d (LtImpl (lamIdentityMatrix d t)) (Fin 7) (m + 1) (d + 1) (powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) m κ) J₀ Q →
    AbcStatement.RelativeInequalityAt d (1 / (t + 1)) (matrixInProof_63 cF d t J₀ Q)

end Arithmetic.modularFormCard

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.FactorizationRadicalPos
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.PrimeSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubalgebraMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.HNeIsHomogeneous

section

noncomputable section

namespace ExplicitBounds.DepRelTheory

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

abbrev arithmeticInProof_62 (r m : ℕ) : Arithmetic.modularFormCard.LtImpl r → ℕ := fun _ => m + 1

abbrev arithmeticInProof_87 (d r m : ℕ) : Arithmetic.modularFormCard.LtImpl r × Fin d → ℕ := fun _ => m + 1

section CharZeroDerivationCondition

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def placeCarrier : Pt p (Fin 7) (idealMvPowerSeries K (arithmeticInProof_62 r m)) :=
  fun j => aeval (aevalIdentity p (arithmeticInProof_62 r m) K) (Arithmetic.modularFormCard.rel r j)

def arithmeticInProof_158 : Pt p (Fin 7 × Fin d) (idealMvPowerSeries K (arithmeticInProof_87 d r m)) :=
  fun x => aeval (fun y => aevalIdentity p (arithmeticInProof_87 d r m) K (y, x.2)) (Arithmetic.modularFormCard.rel r x.1)

def submoduleArithmetic_3 (k : ℕ) : Submodule K (idealMvPowerSeries K (arithmeticInProof_62 r m)) :=
  Arithmetic.submoduleInProof_15 p K (m + 1) k (placeCarrier p K r m)

def submoduleArithmetic_4 (k : ℕ) : Submodule K (idealMvPowerSeries K (arithmeticInProof_87 d r m)) :=
  Arithmetic.submoduleInProof_15 p K (m + 1) k (arithmeticInProof_158 p K d r m)

def boxInProof_3 (i : Fin d) : idealMvPowerSeries K (arithmeticInProof_62 r m) →ₐ[K] idealMvPowerSeries K (arithmeticInProof_87 d r m) :=
  ev (p := p) K (arithmeticInProof_62 r m) (fun y => aevalIdentity p (arithmeticInProof_87 d r m) K (y, i))

def arithmeticInProof_112 : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_62 r m)) :=
  ![aevalIdentity p (arithmeticInProof_62 r m) K Arithmetic.modularFormCard.LtImpl.coeffGt ^ r * aevalIdentity p (arithmeticInProof_62 r m) K
      Arithmetic.modularFormCard.LtImpl.aevalEqCoeff,
    aevalIdentity p (arithmeticInProof_62 r m) K Arithmetic.modularFormCard.LtImpl.equivPerm_2 ^ r * aevalIdentity p (arithmeticInProof_62 r m) K
            Arithmetic.modularFormCard.LtImpl.b0Impl]

def arithmeticInProof_86 (y : Arithmetic.modularFormCard.LtImpl r) : idealMvPowerSeries K (arithmeticInProof_62 r m) := grpOver p (arithmeticInProof_62 r m) K (X y)

end CharZeroDerivationCondition

section SubgroupCoreConditionCondition

variable (K : Type) [Field K] (d r : ℕ)

def mvPolynomialArithmetic (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Arithmetic.modularFormCard.LtImpl r × Fin d)
    K :=
  aeval ![X (Arithmetic.modularFormCard.LtImpl.a, i), X (Arithmetic.modularFormCard.LtImpl.c, i) - X (Arithmetic.modularFormCard.LtImpl.a, i)] h

def arithmeticSubgroupEquiv (κ : ℕ) (i : Fin d) : ℕ := Arithmetic.modularFormCard.subgroupEquiv d κ ((i : ℕ) + 1)

def mvPolynomialInProof_82 (κ δ : ℕ) (i : Fin d) : MvPolynomial (Arithmetic.modularFormCard.LtImpl r × Fin d) K :=
  X (Arithmetic.modularFormCard.LtImpl.c, i) ^ δ * X (Arithmetic.modularFormCard.LtImpl.m, i) ^ arithmeticSubgroupEquiv d κ i *
    (∏ i' ∈ Finset.univ.erase i, X (Arithmetic.modularFormCard.LtImpl.c, i')) ^ arithmeticSubgroupEquiv d κ i

def mvPolynomialInProof_43 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (Arithmetic.modularFormCard.LtImpl r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), mvPolynomialArithmetic K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), mvPolynomialInProof_82 K d r κ δ i

def mvPolynomialPlaceCarrier (j : Fin 7) (i : Fin d) : MvPolynomial (Arithmetic.modularFormCard.LtImpl r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (Arithmetic.modularFormCard.rel r j))

end SubgroupCoreConditionCondition

def arithmeticSubmodule (r s l m : ℕ) : ℕ := Arithmetic.modularFormCard.submoduleInProof_26 m * ((r - 1) * l - s * r)

def arithmeticSubmodule_2 (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s))

def univErase_7 (d κ δ : ℕ) (i : Fin d) : ℕ :=
  δ + ∑ i' ∈ Finset.univ.erase i, arithmeticSubgroupEquiv d κ i'

def explicitBounds_68 (d κ : ℕ) (i : Fin d) : ℕ := arithmeticSubgroupEquiv d κ i

section ValuationFilterCondition

def mvPolynomialArithmetic_2 (r : ℕ) : MvPolynomial (Arithmetic.modularFormCard.LtImpl r) ℤ :=
  Arithmetic.modularFormCard.finrankEqSubmodule r 0 * (Arithmetic.modularFormCard.finrankEqSubmodule r 2 * X (Arithmetic.modularFormCard.LtImpl.q 1) + X Arithmetic.modularFormCard.LtImpl.equivPerm_2 ^ r * Arithmetic.modularFormCard.finrankEqSubmodule r
      1 * X (Arithmetic.modularFormCard.LtImpl.q 2))

def mvPolynomialArithmetic_3 (r : ℕ) : MvPolynomial (Arithmetic.modularFormCard.LtImpl r) ℤ :=
  Arithmetic.modularFormCard.finrankEqSubmodule r 1 * (Arithmetic.modularFormCard.finrankEqSubmodule r 2 * X (Arithmetic.modularFormCard.LtImpl.q 0) - X Arithmetic.modularFormCard.LtImpl.coeffGt ^ r * Arithmetic.modularFormCard.finrankEqSubmodule
      r 0 * X (Arithmetic.modularFormCard.LtImpl.q 2))

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def isoLin : idealMvPowerSeries K (arithmeticInProof_62 r m) →ₐ[K] idealMvPowerSeries K (arithmeticInProof_62 r m) :=
  ev (p := p) K (arithmeticInProof_62 r m) fun y =>
    if y = Arithmetic.modularFormCard.LtImpl.aevalEqCoeff then
      aevalIdentity p (arithmeticInProof_62 r m) K Arithmetic.modularFormCard.LtImpl.aevalEqCoeff + aeval (aevalIdentity p (arithmeticInProof_62 r m) K)
              (mvPolynomialArithmetic_2 r)
    else if y = Arithmetic.modularFormCard.LtImpl.b0Impl then
      aevalIdentity p (arithmeticInProof_62 r m) K Arithmetic.modularFormCard.LtImpl.b0Impl + aeval (aevalIdentity p (arithmeticInProof_62 r m) K)
              (mvPolynomialArithmetic_3 r)
    else aevalIdentity p (arithmeticInProof_62 r m) K y

def arithmeticInProof_141 : idealMvPowerSeries K (arithmeticInProof_62 r m) →ₐ[K] idealMvPowerSeries K (arithmeticInProof_62 r m) :=
  ev (p := p) K (arithmeticInProof_62 r m) fun y =>
    if y = Arithmetic.modularFormCard.LtImpl.aevalEqCoeff then
      aevalIdentity p (arithmeticInProof_62 r m) K Arithmetic.modularFormCard.LtImpl.aevalEqCoeff - aeval (aevalIdentity p (arithmeticInProof_62 r m) K)
              (mvPolynomialArithmetic_2 r)
    else if y = Arithmetic.modularFormCard.LtImpl.b0Impl then
      aevalIdentity p (arithmeticInProof_62 r m) K Arithmetic.modularFormCard.LtImpl.b0Impl - aeval (aevalIdentity p (arithmeticInProof_62 r m) K)
              (mvPolynomialArithmetic_3 r)
    else aevalIdentity p (arithmeticInProof_62 r m) K y

end ValuationFilterCondition

def elimInrArithmetic {r m : ℕ} (y : Arithmetic.modularFormCard.LtImpl r) : elimInr (arithmeticInProof_62 r m) := ⟨(y, 0), Nat.succ_pos
    m⟩

def ArithmeticSubmoduleCondition (p r s l m : ℕ) (a : ProjectiveVarietiesCondition (arithmeticInProof_62 r m)) : Prop :=
  1 ≤ asIdealEqP p (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory.ex r j →
      (ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory.ex r j - 1) * (Arithmetic.modularFormCard.submoduleInProof_26 m * (l - (2 * s + 1))) * p ^ m ≤
        a (elimInrArithmetic (Arithmetic.modularFormCard.LtImpl.u v j))

def arithmeticSubmodule_3 (r s l m : ℕ) (τ : Arithmetic.modularFormCard.LtImpl r → ℝ) : ℝ :=
  τ Arithmetic.modularFormCard.LtImpl.aevalEqCoeff * ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s) : ℕ) : ℝ) + τ Arithmetic.modularFormCard.LtImpl.b0Impl *
      ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s) : ℕ) : ℝ) +
    τ Arithmetic.modularFormCard.LtImpl.coeffGt * ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l + 2 * s * r) : ℕ) : ℝ) + τ Arithmetic.modularFormCard.LtImpl.equivPerm_2 *
        ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l + 2 * s * r) : ℕ) : ℝ)

def submoduleSpanInProof_7 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : Arithmetic.modularFormCard.LtImpl r → ℝ) :
    Set (idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_62 r m)) :=
  {Q | Q ∈ (Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)
        {arithmeticInProof_86 p _ r m Arithmetic.modularFormCard.LtImpl.maxLeRange ^ (Arithmetic.modularFormCard.submoduleInProof_26 m * (l - (2 * s + 1)))} ⊔
        submoduleArithmetic_3 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m k) *
      submoduleDep p (arithmeticInProof_62 r m) _ 1 (arithmeticSubmodule_2 r s l m) ∧
    Q ∈ submoduleDep p (arithmeticInProof_62 r m) _ 1 (arithmeticSubmodule_2 r s l m) ∧
    Q ∈ submoduleDep p (arithmeticInProof_62 r m) _ τ (arithmeticSubmodule_3 r s l m τ)}

end ExplicitBounds.DepRelTheory

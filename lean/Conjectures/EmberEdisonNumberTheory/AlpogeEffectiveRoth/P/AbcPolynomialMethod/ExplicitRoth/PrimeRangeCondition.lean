import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.ExplicitBoundsRothTheoremCondition

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def arithmeticRoth_32 : Fin 2 → ℝ := fun l => if l = 0 then 1 else 0

def arithmeticRoth_36 (p n : ℕ) (e : ℝ) : Set (ProjectiveVarietiesCondition (arithmeticRoth_2 n)) := {a | asIdealEqP p 1 a = e}

def arithmeticRoth_74 (p n : ℕ) (e ν : ℝ) : Set (ProjectiveVarietiesCondition (arithmeticRoth_2 n)) := {a | asIdealEqP p 1 a = e ∧ asIdealEqP p arithmeticRoth_32 a < ν}

def PrimeWittVectorCondition_22 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (ResidueGeometry.PrimeFieldClosure p)),
      (α.coeff 0 ≠ 0 ∨ β.coeff 0 ≠ 0) →
    ∃ σ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →ₐ[ResidueGeometry.PrimeFieldClosure p] idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n),
        Function.Injective σ ∧
      (∀ (γ : ℝ) (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)), Q ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 γ →
        σ Q ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 γ) ∧
      ∀ (t : ℝ) (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)),
        Q ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 0) t →
        σ Q ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n α β) t

def PrimeRangeCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d e ν : ℕ), 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * rangeInProof_8 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
    d * (arithmeticRoth_74 p n e ν).ncard < (arithmeticRoth_36 p n e).ncard

end ExplicitBounds.RothTheorem

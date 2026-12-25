import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.PrimeSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubalgebraMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.HNeIsHomogeneous
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.FactorizationRadicalPos
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.CoprimeRadicalCondition

section

noncomputable section

namespace ExplicitBounds.DiscrNeZeroZsmulEqMulTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField

def explicitBounds_13 (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

def explicitBounds_50 (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

def explicitBounds_45 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def explicitBounds_14 (k : ℕ) : ℕ :=
  32 * (k + 1) ^ 2 * (explicitBounds_45 k k + explicitBounds_50 k + explicitBounds_13 k)

def arithmeticInProof_66 (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)

theorem powBoundInProof_260 (k : ℕ) : k ^ 2 ≤ explicitBounds_14 k := by
  have : 0 < explicitBounds_13 k := by unfold explicitBounds_13; positivity
  calc k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
    _ ≤ explicitBounds_14 k := by unfold explicitBounds_14; nlinarith

structure NumberFieldPolynomialFinrankEqNull (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  finrank_eq : Module.finrank ℚ F = d
  monic : f.Monic
  natDegree_eq : f.natDegree = d
  aeval_eq_zero : Polynomial.aeval θ f = 0
  linearIndependent : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  logDistinct : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne_zero : Δ ≠ 0
  hArithmeticBound : Arithmetic.intLogHeight Δ ≤ explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F
  hArithmeticBound_2 : ∀ i, Arithmetic.intLogHeight (f.coeff i) ≤ explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F
  lBound_3 : Real.log (max 1 (house (θ : F))) ≤ explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F
  mulEqSupport : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  arithmeticLeLog_2 :
    ∀ x a, Arithmetic.intLogHeight (co x a) ≤ Real.log (max 1 (house (x : F))) + explicitBounds_13 d *
        Arithmetic.modularFormCard.logDiscr F

def aevalIdentity_19 {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

def mvPolynomialInProof_414 {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type}
    (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) :
    MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf

def ArithmeticNullCondition (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (ρ' : κ → MvPolynomial ι ℤ) (τ' : ι → ℝ) (γ' : ℕ → ℝ)
    (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ Arithmetic.null (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k
      (fun i => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ' i)) τ' γ'
      (fun j _ => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z') G = 0

def ArithmeticNullCondition_2 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ Arithmetic.null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k
      (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
        (fun l => aevalIdentity p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (l, q.2)) (ρ q.1))
      (fun q => τ q.1) γ (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end ExplicitBounds.DiscrNeZeroZsmulEqMulTheory

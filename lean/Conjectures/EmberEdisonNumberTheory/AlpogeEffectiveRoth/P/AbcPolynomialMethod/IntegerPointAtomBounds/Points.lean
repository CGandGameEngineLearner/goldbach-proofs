import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomialPrimeCondition

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.GcdNatCastNatCastModEqZeroIffDvdTheory
open ArithmeticProofFramework Arithmetic Arithmetic.E MvPolynomial

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}

open Classical in
def pointsInProof_4 (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (pl : ℕ → φ → ι) : DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k) → DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l =>
    DepZMODTheory.aevalMatrixDependent (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l

open Classical in
def pointsInProof_5 (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) :
    DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k) → DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0

end

end ExplicitBounds.GcdNatCastNatCastModEqZeroIffDvdTheory

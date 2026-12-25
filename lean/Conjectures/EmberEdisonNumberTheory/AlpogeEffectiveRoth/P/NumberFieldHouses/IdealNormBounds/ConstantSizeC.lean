import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

def arithmeticConstantTuple_4 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, M => 2 * M + arithmeticConstantTuple_4 l (8 * (2 * M + 1) ^ 2)

def arithmeticConstantTuple_2 (d n M : ℕ) : ℕ := arithmeticConstantTuple_4 (n * d) M

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

def EvalPairwiseCondition (s k Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ l, intLogHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) ∧
  (∀ i, CharZeroCondition k Q J (ρ i) ∧ eval z (ρ i) = 0) ∧
  (∀ j < s, (∀ f, CharZeroCondition k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        intLogHeight (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (intLogHeight (eval z (u j f)) / J))

def NullSubfieldCondition (n s k p : ℕ) [Fact p.Prime] (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ F ∈ null p (ResidueGeometry.PrimeFieldClosure p) n k (fun i => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i)) τ γ
        (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) F = 0
end

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)

def submoduleSubfield_31 : IhCases ι V → Submodule (ResidueGeometry.PrimeFieldClosure p) (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N)
  | .t z T θ => (submoduleDep_4 dep _ (wittVector_2 p _ (y z)) (valuationLtOne_2 T) (θ * N)).comap (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype
  | .c ω γ => (submoduleDep_6 p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype

def submoduleSubmodule_3 : submoduleInProof_6 (IhCases ι V) → Submodule (ResidueGeometry.PrimeFieldClosure p) (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N)
  | .atom a => submoduleSubfield_31 p dep N y a
  | .sup x x' => submoduleSubmodule_3 x ⊓ submoduleSubmodule_3 x'
  | .inf x x' => submoduleSubmodule_3 x ⊔ submoduleSubmodule_3 x'
end

end Arithmetic.ConstantTuple

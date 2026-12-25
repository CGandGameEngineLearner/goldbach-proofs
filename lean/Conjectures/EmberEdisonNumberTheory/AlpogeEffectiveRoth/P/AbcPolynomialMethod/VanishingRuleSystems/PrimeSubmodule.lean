module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.TightAtom
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.DepRestrictSupport

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules

def evalNeZero_5 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {n : ℕ} (z : Pt (ZMod (p ^ n))) : WittCoordinatePolynomials.Pt p (Fin 7) K :=
  WittCoordinatePolynomials.wittVector_2 p K fun l => ((z l).val : ℤ)

def submoduleSubfield_11 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (N : ℝ) :
    IhCases (Pt (ZMod (p ^ n))) → Submodule K (WittCoordinatePolynomials.DualSubmoduleDepCarrier p (WittCoordinatePolynomials.depInProof_17 n) K N)
  | .t z T θ => WittCoordinatePolynomials.natDegreeEqPolynomial p (WittCoordinatePolynomials.depInProof_17 n) K N (WittCoordinatePolynomials.submoduleDep_4 (WittCoordinatePolynomials.depInProof_17 n) K (evalNeZero_5 p K z) (WittCoordinatePolynomials.valuationLtOne_2 T) (θ * N))
  | .c ω γ => WittCoordinatePolynomials.natDegreeEqPolynomial p (WittCoordinatePolynomials.depInProof_17 n) K N (WittCoordinatePolynomials.submoduleDep_6 p (WittCoordinatePolynomials.depInProof_17 n) K (fun l => (ω l : ℝ)) (γ * N))

def finrankInProof {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ :=
  (Module.finrank K ↥(A ⊔ B) : ℝ) - Module.finrank K B

def primeSubmodule_2 : primeSubmodule := fun p _ n N x y =>
  finrankInProof (x.eval (submoduleSubfield_11 p (ResidueGeometry.PrimeFieldClosure p) n N)) (y.eval (submoduleSubfield_11 p (ResidueGeometry.PrimeFieldClosure p) n N)) /
    Module.finrank (ResidueGeometry.PrimeFieldClosure p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier p (WittCoordinatePolynomials.depInProof_17 n) (ResidueGeometry.PrimeFieldClosure p) N)

end ArithmeticProofFramework.PrimePowerModules

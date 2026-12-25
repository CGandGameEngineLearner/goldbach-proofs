import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.ExplicitBoundsRothTheoremCondition

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def PrimeMvPolynomialCondition_17 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (n d j : ℕ)
      (G : MvPolynomial ι ℤ),
    G.IsWeightedHomogeneous w d → j < n →
    (aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) G).coeff j ∈
      submoduleDep_2 p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) (fun l => (w l : ℝ))
              ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)

end ExplicitBounds.RothTheorem

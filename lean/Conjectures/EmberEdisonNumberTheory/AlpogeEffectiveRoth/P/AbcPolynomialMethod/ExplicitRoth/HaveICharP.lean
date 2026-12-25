import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.ExplicitBoundsRothTheoremCondition

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem subfieldIdentity_51 (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (hn : 1 ≤ n) (z : ι → ℤ)
    (l : ι) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z)
      ((aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) l).coeff 0) = (z l : ResidueGeometry.PrimeFieldClosure p) := by
  have hu : (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) l).coeff 0 =
      X (⟨(l, 0), hn⟩ : elimInr (fun _ : ι => n)) := by
    simp only [aevalIdentity, WittVector.coeff_mk, dif_pos (show 0 < n from hn)]
    rfl
  rw [hu]
  exact (aeval_X _ _).trans
      (map_intCast (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p)) (z l))

theorem haveICharP_9 : PrimeMvPolynomialCondition_55 := by
  intro p _ n H F x y hn hxy
  haveI : CharP (ResidueGeometry.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p)).injective p
  rw [map_pow, map_mul, grpOver, aeval_X, aeval_X, map_mul, map_pow, map_pow,
    subfieldIdentity_51 p n hn, subfieldIdentity_51 p n hn, ← mul_pow]
  refine pow_ne_zero _ (pow_ne_zero _ ?_)
  have hx : (matrixInProof_65 F x y 0 : ResidueGeometry.PrimeFieldClosure p) * (matrixInProof_65 F x y 1 : ResidueGeometry.PrimeFieldClosure p) =
      ((x * y : ℤ) : ResidueGeometry.PrimeFieldClosure p) := by
    simp [matrixInProof_65]
  rw [hx]
  intro h0
  exact hxy ((CharP.intCast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p (x * y)).1 h0)

end ExplicitBounds.RothTheorem

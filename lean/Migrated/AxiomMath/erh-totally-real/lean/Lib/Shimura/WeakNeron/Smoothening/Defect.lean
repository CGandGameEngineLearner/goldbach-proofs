import Lib.Base

/-! # Differential defect and unramified valuation rings -/

namespace New.WeakNeron

/-- The uniformiser to exponent `c` annihilates torsion in the cotangent module at `a`. -/
def Defect {R B R' : Type} [CommRing R] [CommRing B] [Algebra R B] [CommRing R'] [Algebra R R'] (a : B →ₐ[R] R') (π : R) (c : ℕ) : Prop :=
  letI := a.toRingHom.toAlgebra
  ∀ w ∈ Submodule.torsion R' (TensorProduct B R' (KaehlerDifferential R B)), algebraMap R R' π ^ c • w = 0

/-- The target is a DVR in which the image of the given uniformiser is again a uniformiser. -/
def Unr {R : Type} [CommRing R] (π : R) (R' : Type) [CommRing R'] [Algebra R R'] : Prop :=
  ∃ _ : IsDomain R', IsDiscreteValuationRing R' ∧ Irreducible (algebraMap R R' π)

end New.WeakNeron

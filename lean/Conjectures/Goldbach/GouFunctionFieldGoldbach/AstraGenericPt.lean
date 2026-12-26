import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Stalk

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGenericPt
section
section
open CategoryTheory MvPolynomial AlgebraicGeometry
namespace AstraClean
noncomputable section


variable (k I : Type) [Field k]
set_option maxHeartbeats 850000 in
abbrev Param := MvPolynomial I k
set_option maxHeartbeats 850000 in
abbrev F := (Spec (.of (Param k I))).functionField
set_option maxHeartbeats 850000 in
abbrev Ω := AlgebraicClosure (F k I)
local instance : Algebra (Param k I) (F k I) :=
  (StructureSheaf.toStalk (Param k I) (genericPoint (Spec (.of (Param k I))))).hom.toAlgebra
local instance : IsFractionRing (Param k I) (F k I) :=
  functionField_isFractionRing_of_affine (CommRingCat.of (Param k I))
set_option maxHeartbeats 850000 in
abbrev τ : Param k I →+* F k I := algebraMap (Param k I) (F k I)
set_option maxHeartbeats 850000 in
abbrev γ : Param k I →+* Ω k I := (algebraMap (F k I) (Ω k I)).comp (τ k I)
set_option maxHeartbeats 850000 in
abbrev ξ (i : I) : Ω k I := γ k I (X i)
set_option maxHeartbeats 850000 in
abbrev alg : Algebra k (Ω k I) := ((γ k I).comp C).toAlgebra
set_option maxHeartbeats 850000 in
lemma τ_spec : Spec.map (CommRingCat.ofHom (τ k I)) =
    (Spec (.of (Param k I))).fromSpecStalk (genericPoint _) := by
  rw [Spec.fromSpecStalk_eq']
  rfl
set_option maxHeartbeats 850000 in
lemma independent : letI := alg k I; AlgebraicIndependent k (ξ k I) := by
  letI := alg k I
  let φ : Param k I →ₐ[k] Ω k I := { __ := γ k I, commutes' x := rfl }
  exact (MvPolynomial.algebraicIndependent_X I k).map' (f:=φ)
    ((algebraMap (F k I) (Ω k I)).injective.comp (IsFractionRing.injective (Param k I) (F k I)))

end
end AstraClean

end
end

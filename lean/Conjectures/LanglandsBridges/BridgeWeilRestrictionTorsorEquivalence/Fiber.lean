import Mathlib
open scoped TensorProduct
namespace WRT

variable {B C : Type} [CommRing B] [CommRing C] [Algebra B C]
  [Algebra.Smooth B C] [Module.FaithfullyFlat B C]

theorem section_field (F : Type) [Field F] [Algebra B F] [IsAlgClosed F] :
    Nonempty (C →ₐ[B] F) := by
  let T := F ⊗[B] C
  have : Nontrivial T := Module.FaithfullyFlat.rTensor_nontrivial B C F
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  letI : Field (T ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite F (T ⧸ m) := finite_of_finite_type_of_isJacobsonRing F _
  let l : T ⧸ m →ₐ[F] F := IsAlgClosed.lift
  let f := (l.comp (Ideal.Quotient.mkₐ F m)).restrictScalars B
  exact ⟨f.comp Algebra.TensorProduct.includeRight⟩

theorem section_artin (K A : Type) [Field K] [IsAlgClosed K] [CommRing A]
    [Algebra K A] [Module.Finite K A] [Algebra B A] :
    Nonempty (C →ₐ[B] A) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have h (m : MaximalSpectrum A) : Nonempty (C →ₐ[B] A ⧸ m.asIdeal) := by
    letI : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    let e : K ≃+* (A ⧸ m.asIdeal) := RingEquiv.ofBijective _
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    have : IsAlgClosed (A ⧸ m.asIdeal) := IsAlgClosed.of_ringEquiv K _ e
    exact section_field _
  let f : C →ₐ[B] (∀ m : MaximalSpectrum A, A ⧸ m.asIdeal) :=
    Pi.algHom B _ (fun m => (h m).some)
  let e := (IsArtinianRing.quotNilradicalEquivPi A).symm.restrictScalars B
  exact ⟨Algebra.FormallySmooth.lift (nilradical A) (IsArtinianRing.isNilpotent_nilradical A)
    (e.toAlgHom.comp f)⟩

theorem section_geom (R : Type) [CommRing R] [Algebra R B] [Module.Finite R B]
    (K : Type) [Field K] [IsAlgClosed K] [Algebra R K] :
    Nonempty (C →ₐ[B] B ⊗[R] K) := by
  letI : Algebra B (K ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
  let e : K ⊗[R] B →ₐ[B] B ⊗[R] K :=
    { (Algebra.TensorProduct.comm R K B).toRingEquiv.toRingHom with
      commutes' := fun _ => rfl }
  exact ⟨e.comp (section_artin K (K ⊗[R] B)).some⟩
end WRT

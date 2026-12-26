import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperJac
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Spectrum.Prime.RingHom

private noncomputable abbrev gouGuard_AstraPencilSpace_finSuccEquiv := @finSuccEquiv

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPencilSpace
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AstraElim
namespace AstraPencilSpace
noncomputable section

variable {k T : Type} [Field k] [CommRing T] {n : ℕ}
set_option maxHeartbeats 850000 in
theorem affineOpen (U : (sp (Polynomial k)).Opens) : IsAffine (U : Scheme) := by
  let V : Set (PrimeSpectrum (Polynomial k)) := U.1
  have hv : IsOpen V := U.2
  obtain ⟨I,h⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Vᶜ).mp hv.isClosed_compl
  let a := Submodule.IsPrincipal.generator I
  have ha : Ideal.span ({a} : Set (Polynomial k)) = I := Ideal.span_singleton_generator _
  have he : U = PrimeSpectrum.basicOpen a := by
    apply TopologicalSpace.Opens.ext
    change V = (PrimeSpectrum.basicOpen a : Set _)
    rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, ← PrimeSpectrum.zeroLocus_span, ha,←h,compl_compl]
  rw [he]
  exact IsAffineOpen.Spec_basicOpen (R:=.of (Polynomial k)) a
set_option maxHeartbeats 850000 in
theorem complement (r : MvPolynomial (Fin n) T) :
    (Set.range (sm (AstraPencil.mk r)).base)ᶜ =
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum (MvPolynomial (Fin n) T))) := by
  change (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (AstraPencil.I r))))ᶜ = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker, AstraPencil.I, PrimeSpectrum.zeroLocus_span,PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
set_option maxHeartbeats 850000 in
def flatten (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Fin (n+1)) k ≃+* MvPolynomial (Fin n) (Polynomial k) :=
  ((renameEquiv k (gouGuard_AstraPencilSpace_finSuccEquiv n)).trans (optionEquivRight k (Fin n))).toRingEquiv
set_option maxHeartbeats 850000 in
def flat (k : Type) [Field k] (n : ℕ) := sm (flatten k n).toRingHom
set_option maxHeartbeats 850000 in
instance (k : Type) [Field k] (n : ℕ) : IsIso (flat k n) := by
  let e := flatten k n
  refine ⟨sm e.symm.toRingHom,?_,?_⟩
  · have he : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun x => e.apply_symm_apply x
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,he]; exact Spec.map_id _
  · have he : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
      RingHom.ext fun x => e.symm_apply_apply x
    change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,he]; exact Spec.map_id _
set_option maxHeartbeats 850000 in
theorem flatOver (k : Type) [Field k] (n : ℕ) :
    flat k n ≫ sm (C : k →+* MvPolynomial (Fin (n+1)) k) =
      sm (C : Polynomial k →+* MvPolynomial (Fin n) (Polynomial k)) ≫ sm Polynomial.C := by
  have h : (flatten k n).toRingHom.comp C = C.comp Polynomial.C := by
    apply RingHom.ext; intro z
    change optionEquivRight k (Fin n) (renameEquiv k (gouGuard_AstraPencilSpace_finSuccEquiv n) (C z)) = C (Polynomial.C z)
    simp
  unfold flat sm
  rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,h]



end
end AstraPencilSpace

end
end

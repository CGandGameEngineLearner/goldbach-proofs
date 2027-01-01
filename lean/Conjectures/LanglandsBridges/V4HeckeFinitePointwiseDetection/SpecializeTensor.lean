import Mathlib

open scoped TensorProduct

namespace HFD

set_option maxHeartbeats 400000 in
theorem specializeTensor (adjoinPoint : ∀ {R : Type} [CommRing R] [Nontrivial R] [Algebra ℂ R]
    (ι : Type) [Countable ι] (x : ι → R),
    Nonempty (Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] ℂ)) {C : Subring ℂ} {K : Type} [Field K] (σ : C →+* K)
    (hσ : Function.Injective σ) (ι : Type) [Countable ι] (x : ι → K) :
    ∃ (T : Subring K) (π : T →+* ℂ), (∀ i, x i ∈ T) ∧
      ∀ a : C, ∃ h : σ a ∈ T, π ⟨σ a,h⟩ = a.val := by
  classical
  let F := FractionRing C
  letI : Algebra F K := (IsFractionRing.lift hσ : F →+* K).toAlgebra
  let hc : Function.Injective C.subtype := Subtype.val_injective
  letI : Algebra F ℂ := (IsFractionRing.lift hc : F →+* ℂ).toAlgebra
  let R := ℂ ⊗[F] K
  letI : Nontrivial R := Module.FaithfullyFlat.rTensor_nontrivial F K ℂ
  let p : K →+* R := (Algebra.TensorProduct.includeRight : K →ₐ[F] R).toRingHom
  have eq (a : C) : p (σ a) = algebraMap ℂ R a.val := by
    have hk : algebraMap F K (algebraMap C F a) = σ a := IsFractionRing.lift_algebraMap hσ a
    have hℂ : algebraMap F ℂ (algebraMap C F a) = a.val := IsFractionRing.lift_algebraMap hc a
    rw [← hk,← hℂ]
    change (1 : ℂ) ⊗ₜ[F] (algebraMap F K (algebraMap C F a)) =
      algebraMap ℂ R (algebraMap F ℂ (algebraMap C F a))
    rw [← Algebra.TensorProduct.algebraMap_apply',Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.algebraMap_apply]
    rfl
  let A := Algebra.adjoin ℂ (Set.range (p ∘ x))
  obtain ⟨q⟩ := adjoinPoint ι (p ∘ x)
  let T := A.toSubring.comap p
  let u : T →+* A := (p.comp T.subtype).codRestrict A (fun z => z.property)
  refine ⟨T,q.toRingHom.comp u,fun i => Algebra.subset_adjoin (Set.mem_range_self i),?_⟩
  intro a
  have h : σ a ∈ T := by
    change p (σ a) ∈ A
    rw [eq]
    exact A.algebraMap_mem _
  refine ⟨h,?_⟩
  have hu : u ⟨σ a,h⟩ = algebraMap ℂ A a.val := Subtype.ext (eq a)
  change q (u ⟨σ a,h⟩) = a.val
  rw [hu,q.commutes]
  rfl

end HFD

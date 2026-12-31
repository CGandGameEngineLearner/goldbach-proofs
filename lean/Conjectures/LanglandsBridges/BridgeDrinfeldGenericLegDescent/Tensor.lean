import Mathlib

open scoped TensorProduct
namespace GD

/- Adapted for this package from Bin Wu's AlgClosedFiniteTypeTensorDomain
in Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FieldTheory.
Copyright (c) 2026 Bin Wu. Released under the Apache 2.0 license.
Changes to the namespace, dependencies and universe setup. -/
set_option maxHeartbeats 400000 in
theorem finiteTensorDomain
    (k : Type) [Field k] [IsAlgClosed k]
    (R : Type) [CommRing R] [IsDomain R] [Algebra k R]
    (S : Type) [CommRing S] [IsDomain S] [Algebra k S] [Algebra.FiniteType k S] :
    IsDomain (R ⊗[k] S) := by
  classical
  have : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := k)
  let b := Module.Free.chooseBasis k R
  let Φ (C : Type _) [CommRing C] [Algebra k C]
      (i : Module.Free.ChooseBasisIndex k R) : R ⊗[k] C →ₗ[k] C :=
    (((Algebra.TensorProduct.basis C b).coord i).restrictScalars k).comp
      (TensorProduct.comm k R C).toLinearMap
  have hΦ (C : Type _) [CommRing C] [Algebra k C]
      (x : R ⊗[k] C) (hx : ∀ i, Φ C i x = 0) : x = 0 := by
    have := ((Algebra.TensorProduct.basis C b).forall_coord_eq_zero_iff
      (x := TensorProduct.comm k R C x)).mp hx
    simpa using this
  have hnat (C : Type _) [CommRing C] [Algebra k C]
      (π : S →ₐ[k] C) (i) (x : R ⊗[k] S) :
      π (Φ S i x) = Φ C i (Algebra.TensorProduct.map (AlgHom.id k R) π x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp [hx, hy]
    | tmul a c => simp [Φ, Algebra.TensorProduct.basis_repr_tmul]
  have hzero (x y : R ⊗[k] S) (hxy : x * y = 0) : x = 0 ∨ y = 0 := by
    have hpt (m : Ideal S) [m.IsMaximal] :
        (∀ i, Φ S i x ∈ m) ∨ ∀ i, Φ S i y ∈ m := by
      let κ := S ⧸ m
      let : Field κ := Ideal.Quotient.field m
      have : Algebra.FiniteType k κ :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m)
          Ideal.Quotient.mk_surjective
      have : Module.Finite k κ := finite_of_finite_type_of_isJacobsonRing k κ
      let e : κ ≃ₐ[k] k :=
        (AlgEquiv.ofBijective (Algebra.ofId k κ)
          (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k))).symm
      let f : R ⊗[k] κ ≃ₐ[k] R :=
        (Algebra.TensorProduct.congr (.refl) e).trans
          (Algebra.TensorProduct.rid k k R)
      have : IsDomain (R ⊗[k] κ) := Function.Injective.isDomain f f.injective
      let π := Ideal.Quotient.mkₐ k m
      let ψ := Algebra.TensorProduct.map (AlgHom.id k R) π
      have hmem (z : R ⊗[k] S) (hz : ψ z = 0) (i) : Φ S i z ∈ m := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change π _ = 0
        rw [hnat κ π i z, hz, map_zero]
      have hxy' : ψ x * ψ y = 0 := by rw [← map_mul, hxy, map_zero]
      exact (eq_zero_or_eq_zero_of_mul_eq_zero hxy').imp (hmem x) (hmem y)
    by_contra! H
    obtain ⟨i, hi⟩ : ∃ i, Φ S i x ≠ 0 := by
      by_contra! h
      exact H.1 (hΦ S x h)
    obtain ⟨j, hj⟩ : ∃ j, Φ S j y ≠ 0 := by
      by_contra! h
      exact H.2 (hΦ S y h)
    have hjac : Φ S i x * Φ S j y ∈ (⊥ : Ideal S).jacobson := by
      rw [Ideal.jacobson, Submodule.mem_sInf]
      rintro m ⟨-, hm⟩
      rcases hpt m with h | h
      · exact Ideal.mul_mem_right _ m (h i)
      · exact Ideal.mul_mem_left m _ (h j)
    rw [IsJacobsonRing.out' _ Ideal.isRadical_bot, Ideal.mem_bot] at hjac
    exact mul_ne_zero hi hj hjac
  have : NoZeroDivisors (R ⊗[k] S) := ⟨fun {x y} ↦ hzero x y⟩
  have : Nontrivial (R ⊗[k] S) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k R S
      (algebraMap k R).injective (algebraMap k S).injective
  exact (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨inferInstance, inferInstance⟩

theorem tensorDomain (C A B : Type) [Field C] [IsAlgClosed C] [Field A] [Field B]
    [Algebra C A] [Algebra C B] : IsDomain (A ⊗[C] B) := by
  classical
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩,
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain C A B
      (algebraMap C A).injective (algebraMap C B).injective⟩
  intro x y h
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset x
  obtain ⟨t, ht⟩ := TensorProduct.exists_finset y
  let w := (s ∪ t).image Prod.snd
  let R := Algebra.adjoin C (w : Set B)
  haveI : Algebra.FiniteType C R := Algebra.FiniteType.adjoin_of_finite w.finite_toSet
  haveI : IsDomain (A ⊗[C] R) := finiteTensorDomain C A R
  let φ := Algebra.TensorProduct.map (AlgHom.id C A) R.val
  have hi : Function.Injective φ :=
    Module.Flat.lTensor_preserves_injective_linearMap R.val.toLinearMap Subtype.val_injective
  have hr (v : Finset (A × B)) (hv : v ⊆ s ∪ t) :
      (∑ p ∈ v, p.1 ⊗ₜ[C] p.2) ∈ φ.range := by
    refine Subalgebra.sum_mem _ fun p hp => ?_
    have hp' : p.2 ∈ R := Algebra.subset_adjoin (Finset.mem_image_of_mem Prod.snd (hv hp))
    exact ⟨p.1 ⊗ₜ[C] (⟨p.2,hp'⟩ : R), by simp [φ]⟩
  obtain ⟨a,ha⟩ := hr s Finset.subset_union_left
  obtain ⟨b,hb⟩ := hr t Finset.subset_union_right
  rw [hs,ht,← ha,← hb,← map_mul,← map_zero φ] at h
  rw [hs,ht,← ha,← hb]
  exact (eq_zero_or_eq_zero_of_mul_eq_zero (hi h)).imp
    (fun e => by rw [e,map_zero]) (fun e => by rw [e,map_zero])
end GD

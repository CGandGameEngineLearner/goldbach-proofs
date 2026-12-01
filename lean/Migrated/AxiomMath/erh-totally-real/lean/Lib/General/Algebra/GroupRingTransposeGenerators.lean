import Lib.General.Algebra.FittingIdealLatticeDual
import Lib.General.Algebra.DualBaseChange
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-!
# Generators and relations of a module identified with the integral transpose of a presentation

Let `G` be a finite abelian group, `kd : K → K'` a homomorphism of `ℤ[G]`-modules that are finite
free over `ℤ`, and `A` an abelian group with an action of `G`, identified with the transpose

`Ξ : A ≃ Hom_ℤ(K, ℤ) ⧸ range (· ∘ kd)`

compatibly with the contragredient action (`Ξ (x • a) = [ψ ∘ x⁻¹]` when `Ξ a = [ψ]`). Let `O` be
a commutative ring and suppose that `O[G] ⊗ K`, `O[G] ⊗ K'` are free over `O[G]` with bases `e`,
`f` indexed by `n`. Then `O ⊗ A` has generators `φ` indexed by `n` over `O[G]` among which the
rows of `M^#` are relations, `M` the matrix of `1 ⊗ kd` in the bases `e`, `f` and `#` the
inversion of the group ring (`exists_generators_of_transpose`).

In the application `A` is the Selmer module of Burns–Kurihara–Sano, `kd` the differential between
the comparison kernels of the Ritter–Weiss square and `Ξ` Lemma A.4 of Dasgupta–Kakde
(*Ann. of Math.* 197 (2023)); the statement is the presentation of `Sel ⊗ ℤ_p` by the transpose
of the presentation of `∇` (for `ERH.DasguptaKakdeOddInput`).

* `tensorAct`, `groupRingAct`: the action of `G` and of `O[G]` on `O ⊗ A`;
* `transposeTheta`: `O ⊗ A ≃ Hom_O(O[G] ⊗ K, O) ⧸ range (· ∘ (1 ⊗ kd))`;
* `transposeTheta_tmul`, `transposeTheta_smul`: its value on a pure tensor, its equivariance;
* `exists_generators_of_transpose`.
-/

namespace New.Selmer

open TensorProduct Module
open scoped MonoidAlgebra AlgebraMonoidAlgebra

variable {G : Type} [CommGroup G] (O : Type) [CommRing O] (A : Type) [AddCommGroup A]
  [DistribMulAction G A]

/-- The action of `G` on `O ⊗ A`. -/
noncomputable def tensorAct : G →* Module.End O (O ⊗[ℤ] A) where
  toFun x := (DistribSMul.toAddMonoidHom A x).toIntLinearMap.baseChange O
  map_one' := by
    refine TensorProduct.AlgebraTensorModule.ext fun r a ↦ ?_
    simp
  map_mul' x y := by
    refine TensorProduct.AlgebraTensorModule.ext fun r a ↦ ?_
    simp [mul_smul]

variable {O A}

lemma tensorAct_tmul (x : G) (r : O) (a : A) : tensorAct O A x (r ⊗ₜ a) = r ⊗ₜ (x • a) := rfl

variable (O A)

/-- The action of the group ring `O[G]` on `O ⊗ A`. -/
noncomputable def groupRingAct : O[G] →ₐ[O] Module.End O (O ⊗[ℤ] A) :=
  MonoidAlgebra.lift O (Module.End O (O ⊗[ℤ] A)) G (tensorAct O A)

variable {O A}

lemma groupRingAct_single (x : G) (y : O ⊗[ℤ] A) :
    groupRingAct O A (MonoidAlgebra.single x 1) y = tensorAct O A x y := by
  simp [groupRingAct, MonoidAlgebra.lift_single]

section Transpose

variable {K K' : Type} [AddCommGroup K] [AddCommGroup K'] [Module ℤ[G] K] [Module ℤ[G] K']

variable (O) in
/-- The comparison `O[G] ⊗[ℤ[G]] K ≃ O ⊗[ℤ] K`. -/
noncomputable abbrev cancelGroupRing (K : Type) [AddCommGroup K] [Module ℤ[G] K] :
    O[G] ⊗[ℤ[G]] K ≃ₗ[O] O ⊗[ℤ] K :=
  Algebra.IsPushout.cancelBaseChange ℤ O ℤ[G] O[G] K

/-- An `O`-linear map on `O[G] ⊗[ℤ[G]] K` is determined by its values on the `1 ⊗ k`. -/
lemma linearMap_ext_one_tmul {N : Type*} [AddCommGroup N] [Module O N]
    {F₁ F₂ : O[G] ⊗[ℤ[G]] K →ₗ[O] N}
    (h : ∀ k : K, F₁ ((1 : O[G]) ⊗ₜ k) = F₂ ((1 : O[G]) ⊗ₜ k)) : F₁ = F₂ := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨t, rfl⟩ := (cancelGroupRing O K).symm.surjective x
  induction t using TensorProduct.inductionOn with
  | tmul s k =>
    have hs : (cancelGroupRing O K).symm (s ⊗ₜ k) = s • ((1 : O[G]) ⊗ₜ[ℤ[G]] k) := by
      rw [Algebra.IsPushout.cancelBaseChange_symm_tmul, TensorProduct.smul_tmul',
        Algebra.algebraMap_eq_smul_one]
    rw [hs, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Moving a group element across the tensor product. -/
lemma single_smul_one_tmul (x : G) (k : K) :
    (MonoidAlgebra.single x (1 : O) : O[G]) • ((1 : O[G]) ⊗ₜ[ℤ[G]] k) =
      (1 : O[G]) ⊗ₜ[ℤ[G]] ((MonoidAlgebra.single x (1 : ℤ) : ℤ[G]) • k) := by
  have h_alg : algebraMap ℤ[G] O[G] (MonoidAlgebra.single x 1) = MonoidAlgebra.single x 1 := by
    change MonoidAlgebra.mapRingHom G (algebraMap ℤ O) (MonoidAlgebra.single x 1) = _
    simp
  symm
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, h_alg, smul_eq_mul]

/-- The comparison is natural in the module. -/
lemma cancelGroupRing_baseChange (kd : K →ₗ[ℤ[G]] K') (x : O[G] ⊗[ℤ[G]] K) :
    cancelGroupRing O K' (kd.baseChange O[G] x) =
      (kd.restrictScalars ℤ).baseChange O (cancelGroupRing O K x) := by
  obtain ⟨t, rfl⟩ := (cancelGroupRing O K).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  induction t using TensorProduct.inductionOn with
  | tmul s k =>
    have h1 : (cancelGroupRing O K).symm (s ⊗ₜ k) = algebraMap O O[G] s ⊗ₜ[ℤ[G]] k :=
      Algebra.IsPushout.cancelBaseChange_symm_tmul ..
    have h2 : kd.baseChange O[G] (algebraMap O O[G] s ⊗ₜ[ℤ[G]] k) =
        algebraMap O O[G] s ⊗ₜ[ℤ[G]] kd k := rfl
    have h3 : (cancelGroupRing O K').symm (s ⊗ₜ kd k) = algebraMap O O[G] s ⊗ₜ[ℤ[G]] kd k :=
      Algebra.IsPushout.cancelBaseChange_symm_tmul ..
    have h4 : (kd.restrictScalars ℤ).baseChange O (s ⊗ₜ[ℤ] k) = s ⊗ₜ[ℤ] kd k := rfl
    rw [h1, h2, ← h3, LinearEquiv.apply_symm_apply, h4]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]

variable [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ K'] [Module.Finite ℤ K']

variable (O) in
/-- Precomposition with the comparison, on functionals. -/
noncomputable def precompCancel (K : Type) [AddCommGroup K] [Module ℤ[G] K] :
    (O ⊗[ℤ] K →ₗ[O] O) ≃ₗ[O] (O[G] ⊗[ℤ[G]] K →ₗ[O] O) where
  toFun ψ := ψ ∘ₗ (cancelGroupRing O K).toLinearMap
  invFun ψ := ψ ∘ₗ (cancelGroupRing O K).symm.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ψ := by
    refine LinearMap.ext fun x ↦ ?_
    change ψ (cancelGroupRing O K ((cancelGroupRing O K).symm x)) = ψ x
    rw [LinearEquiv.apply_symm_apply]
  right_inv ψ := by
    refine LinearMap.ext fun x ↦ ?_
    change ψ ((cancelGroupRing O K).symm (cancelGroupRing O K x)) = ψ x
    rw [LinearEquiv.symm_apply_apply]

omit [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ K'] [Module.Finite ℤ K'] in
lemma map_range_precompCancel (kd : K →ₗ[ℤ[G]] K') :
    (LinearMap.range (LinearMap.lcomp O O ((kd.restrictScalars ℤ).baseChange O))).map
        (precompCancel O K).toLinearMap =
      LinearMap.range (LinearMap.lcomp O O ((kd.baseChange O[G]).restrictScalars O)) := by
  ext Ψ
  constructor
  · rintro ⟨_, ⟨χ, rfl⟩, rfl⟩
    refine ⟨χ ∘ₗ (cancelGroupRing O K').toLinearMap, LinearMap.ext fun x ↦ ?_⟩
    change χ (cancelGroupRing O K' (kd.baseChange O[G] x)) =
      χ ((kd.restrictScalars ℤ).baseChange O (cancelGroupRing O K x))
    rw [cancelGroupRing_baseChange]
  · rintro ⟨χ, rfl⟩
    refine ⟨_, ⟨χ ∘ₗ (cancelGroupRing O K').symm.toLinearMap, rfl⟩, LinearMap.ext fun x ↦ ?_⟩
    change χ ((cancelGroupRing O K').symm
      ((kd.restrictScalars ℤ).baseChange O (cancelGroupRing O K x))) = χ (kd.baseChange O[G] x)
    rw [← cancelGroupRing_baseChange, LinearEquiv.symm_apply_apply]

variable (O) in
/-- **The transpose over the group ring**: from an identification `Ξ` of `A` with the integral
transpose of `kd : K → K'`, the identification of `O ⊗ A` with
`Hom_O(O[G] ⊗ K, O) ⧸ range (· ∘ (1 ⊗ kd))`. -/
noncomputable def transposeTheta (kd : K →ₗ[ℤ[G]] K')
    (Ξ : A ≃ₗ[ℤ] (K →ₗ[ℤ] ℤ) ⧸ LinearMap.range (LinearMap.lcomp ℤ ℤ (kd.restrictScalars ℤ))) :
    O ⊗[ℤ] A ≃ₗ[O] (O[G] ⊗[ℤ[G]] K →ₗ[O] O) ⧸
      LinearMap.range (LinearMap.lcomp O O ((kd.baseChange O[G]).restrictScalars O)) :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl O O) Ξ).trans
    ((dualCokerBaseChange (O := O) (kd.restrictScalars ℤ)).trans
      (Submodule.Quotient.equiv _ _ (precompCancel O K) (map_range_precompCancel kd)))

omit [DistribMulAction G A] in
/-- The value of `transposeTheta` on a pure tensor. -/
lemma transposeTheta_tmul (kd : K →ₗ[ℤ[G]] K')
    (Ξ : A ≃ₗ[ℤ] (K →ₗ[ℤ] ℤ) ⧸ LinearMap.range (LinearMap.lcomp ℤ ℤ (kd.restrictScalars ℤ)))
    (r : O) {a : A} {ψ : K →ₗ[ℤ] ℤ} (h : Ξ a = Submodule.Quotient.mk ψ) :
    transposeTheta O kd Ξ (r ⊗ₜ a) = Submodule.Quotient.mk
      ((dualBaseChangeMap O K (r ⊗ₜ ψ)) ∘ₗ (cancelGroupRing O K).toLinearMap) := by
  change Submodule.Quotient.equiv _ _ (precompCancel O K) (map_range_precompCancel kd)
    (dualCokerBaseChange (O := O) (kd.restrictScalars ℤ) (r ⊗ₜ Ξ a)) = _
  rw [h, dualCokerBaseChange_tmul_mk]
  rfl

/-- **`transposeTheta` is equivariant**: if `Ξ` carries the action of `x` on `A` to
`ψ ↦ ψ ∘ x⁻¹`, then `transposeTheta` carries the action of `x` on `O ⊗ A` to `Ψ ↦ Ψ ∘ x⁻¹`. -/
lemma transposeTheta_tensorAct (kd : K →ₗ[ℤ[G]] K')
    (Ξ : A ≃ₗ[ℤ] (K →ₗ[ℤ] ℤ) ⧸ LinearMap.range (LinearMap.lcomp ℤ ℤ (kd.restrictScalars ℤ)))
    (hΞ : ∀ (x : G) (a : A) (ψ : K →ₗ[ℤ] ℤ), Ξ a = Submodule.Quotient.mk ψ →
      Ξ (x • a) = Submodule.Quotient.mk
        (ψ ∘ₗ (LinearMap.lsmul ℤ[G] K (MonoidAlgebra.single x⁻¹ 1)).restrictScalars ℤ))
    (x : G) (y : O ⊗[ℤ] A) (Ψ : O[G] ⊗[ℤ[G]] K →ₗ[O] O)
    (hy : transposeTheta O kd Ξ y = Submodule.Quotient.mk Ψ) :
    transposeTheta O kd Ξ (tensorAct O A x y) = Submodule.Quotient.mk
      (Ψ ∘ₗ Algebra.lsmul O O (O[G] ⊗[ℤ[G]] K) (MonoidAlgebra.single x⁻¹ (1 : O))) := by
  let S := LinearMap.range (LinearMap.lcomp O O ((kd.baseChange O[G]).restrictScalars O))
  let pc : (O[G] ⊗[ℤ[G]] K →ₗ[O] O) →ₗ[O] (O[G] ⊗[ℤ[G]] K →ₗ[O] O) :=
    LinearMap.lcomp O O (Algebra.lsmul O O (O[G] ⊗[ℤ[G]] K) (MonoidAlgebra.single x⁻¹ (1 : O)))
  have hpc : S ≤ S.comap pc := by
    rintro _ ⟨χ, rfl⟩
    refine ⟨χ ∘ₗ Algebra.lsmul O O (O[G] ⊗[ℤ[G]] K') (MonoidAlgebra.single x⁻¹ (1 : O)),
      LinearMap.ext fun q ↦ ?_⟩
    change χ ((MonoidAlgebra.single x⁻¹ (1 : O) : O[G]) • kd.baseChange O[G] q) =
      χ (kd.baseChange O[G] ((MonoidAlgebra.single x⁻¹ (1 : O) : O[G]) • q))
    rw [(kd.baseChange O[G]).map_smul]
  let T := S.mapQ S pc hpc
  have hcomm : (transposeTheta O kd Ξ).toLinearMap ∘ₗ tensorAct O A x =
      T ∘ₗ (transposeTheta O kd Ξ).toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun r a ↦ ?_
    obtain ⟨ψ, hψ⟩ := Submodule.Quotient.mk_surjective _ (Ξ a)
    change transposeTheta O kd Ξ (tensorAct O A x (r ⊗ₜ a)) =
      T (transposeTheta O kd Ξ (r ⊗ₜ a))
    rw [tensorAct_tmul, transposeTheta_tmul kd Ξ r (hΞ x a ψ hψ.symm),
      transposeTheta_tmul kd Ξ r hψ.symm]
    change _ = Submodule.Quotient.mk (pc _)
    congr 1
    refine linearMap_ext_one_tmul fun k ↦ ?_
    change dualBaseChangeMap O K (r ⊗ₜ (ψ ∘ₗ _)) (cancelGroupRing O K (1 ⊗ₜ k)) =
      dualBaseChangeMap O K (r ⊗ₜ ψ) (cancelGroupRing O K
        ((MonoidAlgebra.single x⁻¹ (1 : O) : O[G]) • ((1 : O[G]) ⊗ₜ[ℤ[G]] k)))
    rw [single_smul_one_tmul, Algebra.IsPushout.cancelBaseChange_tmul,
      Algebra.IsPushout.cancelBaseChange_tmul, dualBaseChangeMap_tmul, dualBaseChangeMap_tmul]
    rfl
  have h := LinearMap.congr_fun hcomm y
  change transposeTheta O kd Ξ (tensorAct O A x y) = T (transposeTheta O kd Ξ y) at h
  rw [h, hy]
  rfl

/-- **Generators and relations from the integral transpose.** Let `Ξ` identify `A` with the
transpose `Hom_ℤ(K, ℤ) ⧸ range (· ∘ kd)` compatibly with the contragredient action of `G`, and
let `e`, `f` be bases over `O[G]` of `O[G] ⊗ K`, `O[G] ⊗ K'`. Then `O ⊗ A` has generators `φ`
over `O[G]`, indexed like the bases, among which the rows of `M^#` are relations, `M` the matrix
of `1 ⊗ kd`. -/
theorem exists_generators_of_transpose [Fintype G] [DecidableEq G] (kd : K →ₗ[ℤ[G]] K')
    {n : Type} [Fintype n] [DecidableEq n]
    (e : Basis n O[G] (O[G] ⊗[ℤ[G]] K)) (f : Basis n O[G] (O[G] ⊗[ℤ[G]] K'))
    (Ξ : A ≃ₗ[ℤ] (K →ₗ[ℤ] ℤ) ⧸ LinearMap.range (LinearMap.lcomp ℤ ℤ (kd.restrictScalars ℤ)))
    (hΞ : ∀ (x : G) (a : A) (ψ : K →ₗ[ℤ] ℤ), Ξ a = Submodule.Quotient.mk ψ →
      Ξ (x • a) = Submodule.Quotient.mk
        (ψ ∘ₗ (LinearMap.lsmul ℤ[G] K (MonoidAlgebra.single x⁻¹ 1)).restrictScalars ℤ)) :
    ∃ φ : n → O ⊗[ℤ] A,
      (∀ y : O ⊗[ℤ] A, ∃ r : n → O[G], y = ∑ i, groupRingAct O A (r i) (φ i)) ∧
      ∀ i, ∑ j, groupRingAct O A
        (groupRingInv O G (LinearMap.toMatrix e f (kd.baseChange O[G]) i j)) (φ j) = 0 := by
  let _ : Module O[G] (O ⊗[ℤ] A) := Module.compHom _ (groupRingAct O A).toRingHom
  have hsmul : ∀ (r : O[G]) (y : O ⊗[ℤ] A), r • y = groupRingAct O A r y := fun _ _ ↦ rfl
  have : IsScalarTower O O[G] (O ⊗[ℤ] A) := ⟨fun a r y ↦ by
    rw [hsmul, hsmul, map_smul]
    rfl⟩
  obtain ⟨φ, hspan, hrel⟩ := exists_generators_groupRingInv_of_dual_quotient e f
    (kd.baseChange O[G]) (transposeTheta O kd Ξ) fun x y Ψ hy ↦ by
      rw [hsmul, groupRingAct_single]
      exact transposeTheta_tensorAct kd Ξ hΞ x y Ψ hy
  refine ⟨φ, fun y ↦ ?_, fun i ↦ ?_⟩
  · have hy : y ∈ Submodule.span O[G] (Set.range φ) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun O[G]).1 hy
    exact ⟨c, rfl⟩
  · have hrow : (LinearMap.toMatrix e f (kd.baseChange O[G])).map (groupRingInv O G) i ∈
        relations O[G] φ := by
      rw [hrel]
      exact Submodule.subset_span ⟨i, rfl⟩
    exact mem_relations.1 hrow

end Transpose

end New.Selmer

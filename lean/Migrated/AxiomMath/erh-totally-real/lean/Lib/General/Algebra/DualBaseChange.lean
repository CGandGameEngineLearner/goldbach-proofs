import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The linear dual of a finite free abelian group commutes with extension of scalars

For a finitely generated free abelian group `V` and a commutative ring `O`,
`O ⊗ Hom_ℤ(V, ℤ) ≅ Hom_O(O ⊗ V, O)`, naturally in `V`. Used to pass from the transpose
`coker(Hom_ℤ(B^θ, ℤ) → Hom_ℤ(V^θ, ℤ)) ≅ Sel_Σ^{Σ′}(H)` of the Ritter–Weiss presentation
(`New.BrumerStark.selEquivTranspose`) to the transpose over `ℤ_ℓ[G]` whose Fitting ideal is
computed in `FittingIdealTranspose.lean`. For `ERH.DasguptaKakdeOddInput`.

* `New.dualBaseChangeMap O V`: `r ⊗ φ ↦ (s ⊗ v ↦ r * s * φ v)`;
* `New.dualBaseChangeMap_bijective`: it is bijective for `V` finite free;
* `New.dualBaseChangeMap_comp`: naturality, `τ_V (r ⊗ (φ ∘ D)) = τ_B (r ⊗ φ) ∘ (1 ⊗ D)`;
* `New.baseChangeQuotientEquiv`: right exactness of `O ⊗ -`, `O`-linearly;
* `New.dualCokerBaseChange`: for `D : V → B` between finite free abelian groups,
  `O ⊗ coker(Hom_ℤ(B, ℤ) → Hom_ℤ(V, ℤ)) ≅ coker(Hom_O(O ⊗ B, O) → Hom_O(O ⊗ V, O))`, with its
  value on `r ⊗ [φ]` (`dualCokerBaseChange_tmul_mk`).
-/

open TensorProduct

namespace New

variable (O : Type*) [CommRing O] (V : Type*) [AddCommGroup V]

/-- The map `Hom_ℤ(V, ℤ) → Hom_O(O ⊗ V, O)`, `φ ↦ (s ⊗ v ↦ s * φ v)`. -/
noncomputable def dualExtend : (V →ₗ[ℤ] ℤ) →ₗ[ℤ] (O ⊗[ℤ] V →ₗ[O] O) :=
  ((LinearMap.liftBaseChangeEquiv (R := ℤ) (M := V) (N := O) O).toLinearMap.restrictScalars ℤ).comp
    (LinearMap.compRight ℤ (Algebra.linearMap ℤ O))

/-- **The comparison map** `O ⊗ Hom_ℤ(V, ℤ) → Hom_O(O ⊗ V, O)`,
`r ⊗ φ ↦ (s ⊗ v ↦ r * s * φ v)`. -/
noncomputable def dualBaseChangeMap : O ⊗[ℤ] (V →ₗ[ℤ] ℤ) →ₗ[O] (O ⊗[ℤ] V →ₗ[O] O) :=
  (dualExtend O V).liftBaseChange O

variable {O V}

lemma dualBaseChangeMap_tmul (r s : O) (φ : V →ₗ[ℤ] ℤ) (v : V) :
    dualBaseChangeMap O V (r ⊗ₜ φ) (s ⊗ₜ v) = r * (s * (φ v : O)) := by
  change (r • dualExtend O V φ) (s ⊗ₜ v) = _
  rw [LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- **`O ⊗ Hom_ℤ(V, ℤ) ≅ Hom_O(O ⊗ V, O)` for a finite free abelian group `V`.** -/
theorem dualBaseChangeMap_bijective [Module.Free ℤ V] [Module.Finite ℤ V] :
    Function.Bijective (dualBaseChangeMap O V) := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ V
  let b : Module.Basis ι ℤ V := Module.Free.chooseBasis ℤ V
  let β : Module.Basis ι O (O ⊗[ℤ] (V →ₗ[ℤ] ℤ)) := b.dualBasis.baseChange O
  let β' : Module.Basis ι O (O ⊗[ℤ] V →ₗ[O] O) := (b.baseChange O).dualBasis
  have hβ : ∀ i, dualBaseChangeMap O V (β i) = β' i := by
    intro i
    refine (b.baseChange O).ext fun j ↦ ?_
    rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply, dualBaseChangeMap_tmul,
      Module.Basis.dualBasis_apply_self]
    have h2 : (b.baseChange O).dualBasis i ((1 : O) ⊗ₜ[ℤ] b j) = if j = i then 1 else 0 := by
      have := (b.baseChange O).dualBasis_apply_self i j
      rwa [Module.Basis.baseChange_apply] at this
    change _ = (b.baseChange O).dualBasis i ((1 : O) ⊗ₜ[ℤ] b j)
    rw [h2]
    by_cases hji : j = i <;> simp [hji]
  have heq : dualBaseChangeMap O V = (β.equiv β' (Equiv.refl ι)).toLinearMap := by
    refine β.ext fun i ↦ ?_
    rw [hβ, LinearEquiv.coe_coe, Module.Basis.equiv_apply]
    rfl
  rw [heq]
  exact (β.equiv β' (Equiv.refl ι)).bijective

/-- **Naturality** of the comparison map in `V`. -/
theorem dualBaseChangeMap_comp {B : Type*} [AddCommGroup B] (D : V →ₗ[ℤ] B) (r : O)
    (φ : B →ₗ[ℤ] ℤ) :
    dualBaseChangeMap O V (r ⊗ₜ (φ.comp D)) =
      (dualBaseChangeMap O B (r ⊗ₜ φ)).comp (D.baseChange O) := by
  refine TensorProduct.AlgebraTensorModule.ext fun s v ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.baseChange_tmul, dualBaseChangeMap_tmul,
    dualBaseChangeMap_tmul]
  rfl

/-! ### Cokernels -/

variable (O) in
/-- Extension of scalars is right exact, `O`-linearly: `(O ⊗ M) ⧸ range (1 ⊗ f) ≅ O ⊗ (M ⧸ range f)`. -/
noncomputable def baseChangeQuotientEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : N →ₗ[ℤ] M) :
    ((O ⊗[ℤ] M) ⧸ LinearMap.range (f.baseChange O)) ≃ₗ[O] O ⊗[ℤ] (M ⧸ LinearMap.range f) := by
  have hex : Function.Exact f (LinearMap.range f).mkQ := LinearMap.exact_map_mkQ_range f
  have hsurj : Function.Surjective (LinearMap.range f).mkQ := Submodule.mkQ_surjective _
  have hker : LinearMap.ker ((LinearMap.range f).mkQ.baseChange O) =
      LinearMap.range (f.baseChange O) := by
    ext x
    exact (lTensor_exact O hex hsurj) x
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective ((LinearMap.range f).mkQ.baseChange O)
      (LinearMap.lTensor_surjective O hsurj))

lemma baseChangeQuotientEquiv_mk_tmul {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : N →ₗ[ℤ] M) (r : O) (m : M) :
    baseChangeQuotientEquiv O f (Submodule.Quotient.mk (r ⊗ₜ m)) =
      r ⊗ₜ Submodule.Quotient.mk m := rfl

variable (O V) in
/-- `O ⊗ Hom_ℤ(V, ℤ) ≃ Hom_O(O ⊗ V, O)` for a finite free abelian group `V`. -/
noncomputable def dualBaseChangeEquiv [Module.Free ℤ V] [Module.Finite ℤ V] :
    O ⊗[ℤ] (V →ₗ[ℤ] ℤ) ≃ₗ[O] (O ⊗[ℤ] V →ₗ[O] O) :=
  LinearEquiv.ofBijective (dualBaseChangeMap O V) dualBaseChangeMap_bijective

lemma map_range_dualBaseChangeEquiv {B : Type*} [AddCommGroup B] [Module.Free ℤ V]
    [Module.Finite ℤ V] [Module.Free ℤ B] [Module.Finite ℤ B] (D : V →ₗ[ℤ] B) :
    (LinearMap.range ((LinearMap.lcomp ℤ ℤ D).baseChange O)).map
        (dualBaseChangeEquiv O V).toLinearMap =
      LinearMap.range (LinearMap.lcomp O O (D.baseChange O)) := by
  have hnat : (dualBaseChangeMap O V).comp ((LinearMap.lcomp ℤ ℤ D).baseChange O) =
      (LinearMap.lcomp O O (D.baseChange O)).comp (dualBaseChangeMap O B) := by
    refine TensorProduct.AlgebraTensorModule.ext fun r φ ↦ ?_
    exact dualBaseChangeMap_comp D r φ
  rw [← LinearMap.range_comp]
  change LinearMap.range ((dualBaseChangeMap O V).comp
    ((LinearMap.lcomp ℤ ℤ D).baseChange O)) = _
  rw [hnat, LinearMap.range_comp,
    LinearMap.range_eq_top.2 (dualBaseChangeMap_bijective (O := O) (V := B)).2,
    Submodule.map_top]

/-- **The transpose commutes with extension of scalars**: for a homomorphism `D : V → B` of finite
free abelian groups,
`O ⊗ (Hom_ℤ(V, ℤ) ⧸ range (· ∘ D)) ≅ Hom_O(O ⊗ V, O) ⧸ range (· ∘ (1 ⊗ D))`. -/
noncomputable def dualCokerBaseChange {B : Type*} [AddCommGroup B] [Module.Free ℤ V]
    [Module.Finite ℤ V] [Module.Free ℤ B] [Module.Finite ℤ B] (D : V →ₗ[ℤ] B) :
    O ⊗[ℤ] ((V →ₗ[ℤ] ℤ) ⧸ LinearMap.range (LinearMap.lcomp ℤ ℤ D)) ≃ₗ[O]
      ((O ⊗[ℤ] V →ₗ[O] O) ⧸ LinearMap.range (LinearMap.lcomp O O (D.baseChange O))) :=
  (baseChangeQuotientEquiv O (LinearMap.lcomp ℤ ℤ D)).symm.trans
    (Submodule.Quotient.equiv _ _ (dualBaseChangeEquiv O V) (map_range_dualBaseChangeEquiv D))

/-- The value on a pure tensor of a class: `r ⊗ [φ] ↦ [s ⊗ v ↦ r * s * φ v]`. -/
lemma dualCokerBaseChange_tmul_mk {B : Type*} [AddCommGroup B] [Module.Free ℤ V]
    [Module.Finite ℤ V] [Module.Free ℤ B] [Module.Finite ℤ B] (D : V →ₗ[ℤ] B) (r : O)
    (φ : V →ₗ[ℤ] ℤ) :
    dualCokerBaseChange (O := O) D (r ⊗ₜ Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (dualBaseChangeMap O V (r ⊗ₜ φ)) := by
  rw [dualCokerBaseChange, LinearEquiv.trans_apply, ← baseChangeQuotientEquiv_mk_tmul,
    LinearEquiv.symm_apply_apply]
  rfl

end New

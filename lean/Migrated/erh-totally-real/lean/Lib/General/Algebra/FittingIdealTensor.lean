import Lib.General.Algebra.FittingIdealBaseChange
import Lib.General.Algebra.FittingIdealOfModule
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Base change of the Fitting ideal of a module

For an `R`-algebra `R'` and a finitely generated `R`-module `M`,

  `fitt R' (R' ⊗[R] M) = (fitt R M).map (algebraMap R R')`

(`New.Selmer.fitt_baseChange`): the relations of the generators `1 ⊗ φ i` of `R' ⊗ M` are spanned
by the images of the relations of the `φ i` (right exactness of the tensor product,
`New.Selmer.relations_baseChange`), and the Fitting ideal of such a span is the extension of the
Fitting ideal (`New.Selmer.fittingIdeal_span_map`).
-/

namespace New.Selmer

open TensorProduct Submodule

variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {M : Type*} [AddCommGroup M]
  [Module R M] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The additive map `R' ⊗ R^ι → R'^ι`, `r' ⊗ v ↦ (i ↦ v i • r')`. -/
noncomputable def tensorPiMap (R R' ι : Type) [CommRing R] [CommRing R'] [Algebra R R'] :
    R' ⊗[R] (ι → R) →ₗ[R] (ι → R') :=
  TensorProduct.lift
    (LinearMap.mk₂ R (fun (r' : R') (v : ι → R) ↦ fun i ↦ algebraMap R R' (v i) * r')
      (fun r₁ r₂ v ↦ by ext i; simp [mul_add])
      (fun c r' v ↦ by ext i; simp [Algebra.smul_def]; ring)
      (fun r' v w ↦ by ext i; simp [add_mul])
      (fun c r' v ↦ by ext i; simp [Algebra.smul_def, mul_assoc]))

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma tensorPiMap_tmul (r' : R') (v : ι → R) :
    tensorPiMap R R' ι (r' ⊗ₜ[R] v) = fun i ↦ algebraMap R R' (v i) * r' := by
  simp [tensorPiMap]

/-- **The relations of a base change.** If `φ` generates `M`, the `R'`-relations of the family
`1 ⊗ φ i` of `R' ⊗[R] M` are spanned by the images of the `R`-relations of `φ`. -/
theorem relations_baseChange (φ : ι → M) (hφ : span R (Set.range φ) = ⊤) :
    relations R' (fun i ↦ (1 : R') ⊗ₜ[R] φ i) =
      span R' ((fun v : ι → R ↦ fun i ↦ algebraMap R R' (v i)) '' (relations R φ : Set (ι → R))) := by
  refine le_antisymm (fun w hw ↦ ?_) (span_le.2 ?_)
  · -- the element `∑ w i ⊗ e_i` of `R' ⊗ R^ι` maps to `0` in `R' ⊗ M`
    let π : (ι → R) →ₗ[R] M := Fintype.linearCombination R φ
    let W : R' ⊗[R] (ι → R) := ∑ i, w i ⊗ₜ[R] (Pi.single i (1 : R) : ι → R)
    have hW : tensorPiMap R R' ι W = w := by
      simp only [W, map_sum, tensorPiMap_tmul]
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij.symm]
      · intro h
        exact absurd (Finset.mem_univ j) h
    have hπW : LinearMap.lTensor R' π W = 0 := by
      have h := mem_relations.1 hw
      simp only [W, map_sum, LinearMap.lTensor_tmul, π, Fintype.linearCombination_apply_single,
        one_smul]
      rw [← h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have h_exact : Function.Exact (LinearMap.lTensor R' (relations R φ).subtype)
        (LinearMap.lTensor R' π) :=
      lTensor_exact R' (LinearMap.exact_subtype_ker_map π) ?_
    · have key : ∀ z : R' ⊗[R] (relations R φ),
          tensorPiMap R R' ι (LinearMap.lTensor R' (relations R φ).subtype z) ∈
            span R' ((fun v : ι → R ↦ fun i ↦ algebraMap R R' (v i)) ''
              (relations R φ : Set (ι → R))) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul r' n =>
          rw [LinearMap.lTensor_tmul, tensorPiMap_tmul]
          have h_eq : (fun i ↦ algebraMap R R' ((relations R φ).subtype n i) * r') =
              r' • fun i ↦ algebraMap R R' ((n : ι → R) i) := by
            ext i
            simp [mul_comm]
          rw [h_eq]
          exact smul_mem _ _ (subset_span ⟨n, n.2, rfl⟩)
        | add x y hx hy =>
          rw [map_add, map_add]
          exact add_mem hx hy
      obtain ⟨z, hz⟩ := (h_exact W).1 hπW
      rw [← hW, ← hz]
      exact key z
    · rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hφ]
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_relations]
    have h := mem_relations.1 hv
    have h1 : ∑ i, algebraMap R R' (v i) • ((1 : R') ⊗ₜ[R] φ i) = (1 : R') ⊗ₜ[R] ∑ i, v i • φ i := by
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.tmul_smul, algebraMap_smul]
    rw [h1, h, TensorProduct.tmul_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- If `φ` generates `M`, the family `1 ⊗ φ i` generates `R' ⊗[R] M` over `R'`. -/
lemma span_one_tmul_eq_top (φ : ι → M) (hφ : span R (Set.range φ) = ⊤) :
    span R' (Set.range fun i ↦ (1 : R') ⊗ₜ[R] φ i) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul r' m =>
    have hm : m ∈ span R (Set.range φ) := hφ ▸ mem_top
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨i, rfl⟩ := hm
      have h_eq : r' ⊗ₜ[R] φ i = r' • ((1 : R') ⊗ₜ[R] φ i) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h_eq]
      exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
    | zero =>
      rw [TensorProduct.tmul_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [TensorProduct.tmul_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      have h_eq : r' ⊗ₜ[R] (c • x) = algebraMap R R' c • (r' ⊗ₜ[R] x) := by
        rw [TensorProduct.tmul_smul, algebraMap_smul]
      rw [h_eq]
      exact smul_mem _ _ hx
  | add x y hx hy => exact add_mem hx hy

/-- **Base change of the Fitting ideal.** For an `R`-algebra `R'` and a finitely generated
`R`-module `M`, the Fitting ideal of `R' ⊗[R] M` over `R'` is the extension of the Fitting ideal
of `M`. -/
theorem fitt_baseChange [Module.Finite R M] [Module.Finite R' (R' ⊗[R] M)] :
    fitt R' (R' ⊗[R] M) = (fitt R M).map (algebraMap R R') := by
  obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin (R := R) (M := M)
  rw [fitt_eq _ (span_one_tmul_eq_top (R' := R') φ hφ), relations_baseChange φ hφ,
    fittingIdeal_span_map, fitt_eq φ hφ]

/-- **Quotient rings, module level.** The Fitting ideal of `M / I M = (R ⧸ I) ⊗[R] M` over
`R ⧸ I` is the image of the Fitting ideal of `M`. -/
theorem fitt_quotient_tensor (I : Ideal R) [Module.Finite R M]
    [Module.Finite (R ⧸ I) ((R ⧸ I) ⊗[R] M)] :
    fitt (R ⧸ I) ((R ⧸ I) ⊗[R] M) = (fitt R M).map (Ideal.Quotient.mk I) :=
  fitt_baseChange (R := R) (R' := R ⧸ I) (M := M)

/-- **A Fitting identity over a quotient ring, stated in the ambient ring.** The Fitting ideal of
`(R ⧸ I) ⊗[R] M` over `R ⧸ I` is generated by the class of `θ` if and only if
`fitt R M ⊔ I = (θ) ⊔ I`. (Not `fitt R (M / I M) = (θ) ⊔ I`: the Fitting ideal of `M / I M` over
`R` itself is smaller in general.) -/
theorem fitt_quotient_tensor_eq_span_iff (I : Ideal R) [Module.Finite R M]
    [Module.Finite (R ⧸ I) ((R ⧸ I) ⊗[R] M)] (θ : R) :
    fitt (R ⧸ I) ((R ⧸ I) ⊗[R] M) = Ideal.span {Ideal.Quotient.mk I θ} ↔
      fitt R M ⊔ I = Ideal.span {θ} ⊔ I := by
  have h_span : Ideal.span {Ideal.Quotient.mk I θ} =
      (Ideal.span {θ}).map (Ideal.Quotient.mk I) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [fitt_quotient_tensor, h_span,
    Ideal.map_eq_iff_sup_ker_eq_of_surjective _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]

end New.Selmer

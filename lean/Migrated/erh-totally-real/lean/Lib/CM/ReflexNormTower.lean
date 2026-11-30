import Lib.CM.ReflexPolarization

/-! # Computing the reflex norm from the splitting field

Composing the reflex norm with the relative norm from the normal closure
gives the product of relative norms along the marked embeddings. This joins
the inverse type construction to the prime factorization in the
Shimura–Taniyama formula (Milne, *Complex Multiplication*, 1.23 and 1.26). -/

noncomputable section
open NumberField Finset
open scoped Classical
namespace New.CMType

private theorem normAlong_fiber {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [IsGalois ℚ M] (i j : K →ₐ[ℚ] M) (x : M) :
    j (fieldNormAlong i.toRingHom x) =
      ∏ g ∈ univ.filter (fun g : Gal(M/ℚ) ↦ g.toAlgHom.comp i = j), g x := by
  let _ := i.toRingHom.toAlgebra
  let _ : IsGalois K M := IsGalois.tower_top_of_isGalois ℚ K M
  let a : Gal(M/ℚ) := AlgEquiv.ofBijective (j.liftNormal M) (AlgHom.normal_bijective ℚ M M _)
  have ha (y : K) : a (i y) = j y := j.liftNormal_commutes M y
  rw [← ha]
  change a (algebraMap K M (Algebra.norm K x)) = _
  rw [Algebra.norm_eq_prod_automorphisms, map_prod]
  refine prod_bij (fun h : Gal(M/K) ↦ fun _ ↦ a * h.restrictScalars ℚ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro h _
    refine mem_filter.mpr ⟨mem_univ _, AlgHom.ext fun y ↦ ?_⟩
    change a (h (algebraMap K M y)) = j y
    rw [h.commutes]
    exact ha y
  · intro h _ k _ he
    exact AlgEquiv.ext fun y ↦ DFunLike.congr_fun (mul_left_cancel he) y
  · intro g hg
    have eq := (mem_filter.mp hg).2
    let h : Gal(M/K) := AlgEquiv.ofRingEquiv (f := (a⁻¹ * g).toRingEquiv) fun y ↦
      a.symm_apply_eq.mpr ((DFunLike.congr_fun eq y).trans (ha y).symm)
    exact ⟨h, mem_univ _, AlgEquiv.ext fun y ↦ a.apply_symm_apply (g y)⟩

private theorem comp_eq_iff_symm_comp {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    (g : Gal(M/ℚ)) (i j : K →ₐ[ℚ] M) : g.toAlgHom.comp i = j ↔ g.symm.toAlgHom.comp j = i := by
  refine ⟨fun he ↦ AlgHom.ext fun x ↦ g.symm_apply_eq.mpr (DFunLike.congr_fun he x).symm,
    fun he ↦ AlgHom.ext fun x ↦ g.toEquiv.eq_symm_apply.mp (DFunLike.congr_fun he x).symm⟩

variable (E : Type) [Field E] [CMType E] (baseEmb : E →ₐ[ℚ] galoisClosureC E)
local notation "L" => galoisClosureC E
local notation "R" => reflexField E
local notation "G" => Gal(L/ℚ)

/-- The product of marked norms on the splitting field factors through the
ordinary norm to the reflex field, with no power or choice of root. -/
theorem reflexNorm_norm (x : L) :
    reflexNorm E baseEmb (Algebra.norm R x) = splittingNorm E x := by
  let res (g : G) := g.toAlgHom.comp (reflexField E).val
  let mark (v : InfinitePlace E) := toGaloisClosureC E (Φ v)
  let T := univ.image mark
  have hm : Function.Injective mark := by
    intro v w h
    have he : Φ v = Φ w := RingHom.ext fun x ↦ congrArg Subtype.val (DFunLike.congr_fun h x)
    simpa only [mk_Φ] using congrArg InfinitePlace.mk he
  have hr (g : G) : res g ∈ inverseMarks E baseEmb ↔ g.symm.toAlgHom.comp baseEmb ∈ T := by
    rw [show res g ∈ inverseMarks E baseEmb ↔ _ from inverse_lift_mem_iff E baseEmb g.symm]
    simp [T, mark, marks, Set.mem_range]
  apply baseEmb.injective
  change baseEmb (reflexNorm E baseEmb _) = baseEmb (splittingNorm E x)
  rw [apply_reflexNorm, reflexProduct, splittingNorm, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply, map_prod]
  calc
    _ = ∏ j ∈ inverseMarks E baseEmb, ∏ g ∈ univ.filter (fun g : G ↦ res g = j), g x :=
      prod_congr rfl fun j _ ↦ normAlong_fiber (reflexField E).val j x
    _ = ∏ g ∈ univ.filter (fun g : G ↦ res g ∈ inverseMarks E baseEmb), g x :=
      prod_fiberwise_eq_prod_filter _ _ _ _
    _ = ∏ g ∈ univ.filter (fun g : G ↦ g.symm.toAlgHom.comp baseEmb ∈ T), g x := by
      simp_rw [hr]
    _ = ∏ j ∈ T, ∏ g ∈ univ.filter (fun g : G ↦ g.symm.toAlgHom.comp baseEmb = j), g x :=
      (prod_fiberwise_eq_prod_filter _ _ _ _).symm
    _ = _ := by
      rw [show T = univ.image mark from rfl, prod_image hm.injOn]
      apply prod_congr rfl
      intro v _
      rw [normAlong_fiber (mark v) baseEmb x]
      exact prod_congr (filter_congr fun g _ ↦ (comp_eq_iff_symm_comp g (mark v) baseEmb).symm) (fun _ _ ↦ rfl)

/-- The same composition on finite adeles. -/
theorem reflexFiniteNorm_adeleNorm (x : 𝔸f L) :
    reflexFiniteNorm E baseEmb (adeleNorm R L x) = splittingFiniteNorm E x := by
  revert x
  refine denseRange_algebraMap_finAdele.eq (fun x : L ↦ ?_) ?_ ?_
  · rw [adeleNorm_algebraMap, reflexFiniteNorm_diagonal, splittingFiniteNorm_diagonal, reflexNorm_norm]
  · exact (continuous_reflexFiniteNorm E baseEmb).comp (continuous_adeleNorm R L)
  · change Continuous fun x ↦ splittingFiniteNorm E x
    simp only [splittingFiniteNorm, MonoidHom.finsetProd_apply]
    exact continuous_finsetProd _ fun v _ ↦ by
      let _ := (normalMark E v).toAlgebra
      exact continuous_adeleNorm E L

end New.CMType

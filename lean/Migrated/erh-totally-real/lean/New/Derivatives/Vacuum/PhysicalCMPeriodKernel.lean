import Lib.Shimura.AbelianScheme.CMPeriodIsogeny
import Lib.Shimura.AbelianScheme.CMRationalDivisionPoints
import New.Derivatives.Vacuum.NumberFieldCMPeriods
import New.Derivatives.Vacuum.AlgebraicCMPeriodMap

/-! # A rational kernel for the comparison with the specified half-ideal torus -/

noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory New New.Space NumberField
namespace ERH.VacuumDescent.CubicalFibreModel

/-- Complex points of the fibre as geometric points of the number-field group. -/
def geometricPointEquiv {K O : Type} [Field K] [Ring O] (σ : K →+* ℂ)
    (B : Over (Spec (.of K))) [IsAbelianScheme B] [ModuleObj O B] :
    ComplexPoint ((Over.pullback (specMap σ)).obj B) ≃ₗ[O] (Over.mk (specMap σ) ⟶ B) := by
  let p := Variety.isGroupBaseChange_counit (O := O) (A := B) (specMap σ)
  let e : Over.mk (specMap σ) ≅ (Over.map (specMap σ)).obj (𝟙_ (Over (Spec (.of ℂ)))) :=
    Over.isoMk (Iso.refl _) (by simp)
  let j : ((Over.map (specMap σ)).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ B) ≃ₗ[O] (Over.mk (specMap σ) ⟶ B) :=
    { toFun := fun t ↦ e.hom ≫ t, invFun := fun t ↦ e.inv ≫ t,
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp,
      map_add' := fun _ _ ↦ comp_add .., map_smul' := fun _ _ ↦ ModuleObj.comp_smul .. }
  exact p.pointEquiv.trans j

/-- The specialized variety admits a surjective homomorphism on complex points
to the named half-ideal group. Its lift is diagonal on the original ordered CM
coordinates. Its entire kernel is the image of one finite subgroup of rational
points over a single number field. -/
theorem exists_numberField_halfIdeal_kernel {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (B : Over (Spec (.of K)))
      (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B) (N : LineBundle B.left (P.cmVarietyIndex s)),
      N.IsProjEmbedding B.hom ∧ N.picClass.ParallelogramLaw ∧ SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) B.hom ∧
      ∃ (v : Uniformisation ((Over.pullback (specMap K.val.toRingHom)).obj B) (InfinitePlace (P.E s) × Unit → ℂ))
        (c : InfinitePlace (P.E s) × Unit → ℂ)
        (f : (Over.mk (specMap K.val.toRingHom) ⟶ B) →ₗ[𝓞 (P.E s)] ComplexPoint (P.cmVariety s)),
        Function.Surjective f ∧ (∀ i, c i ≠ 0) ∧
        (∀ z, f (geometricPointEquiv (O := 𝓞 (P.E s)) K.val.toRingHom B (v.expMap z)) =
          (P.cmVarietyUniformisation s).expMap (fun i ↦ c i * z i)) ∧
        ∃ (T : IntermediateField ℚ ℂ) (incl : K ≤ T) (_ : NumberField T)
          (D : AddSubgroup (Over.mk (specMap (IntermediateField.inclusion incl).toRingHom) ⟶ B)),
          Finite D ∧ (∀ x, f x = 0 ↔ ∃ y ∈ D, specMap T.val.toRingHom ≫ y.left = x.left) ∧
          ∃ q : (Over.pullback (specMap K.val.toRingHom)).obj B ⟶ P.cmVariety s,
              IsLinear (R := 𝓞 (P.E s)) q ∧ IsIsogeny q ∧ Etale q.left ∧
              (∀ x, x ≫ q = f (geometricPointEquiv (O := 𝓞 (P.E s)) K.val.toRingHom B x)) ∧
              ∃ (r : P.cmVariety s ⟶ (Over.pullback (specMap K.val.toRingHom)).obj B) (m : ℕ),
                IsLinear (R := 𝓞 (P.E s)) r ∧ 0 < m ∧ q ≫ r = m • 𝟙 _ ∧ r ≫ q = m • 𝟙 _ := by
  obtain ⟨K, _, B, _, _, N, emb, par, dim, _, v, hv, _⟩ := exists_numberField_ideal_fibre P s
  let J := InfinitePlace (P.E s) × Unit
  let φ (i : J) := Φ i.1
  have deg : Module.finrank ℚ (P.E s) = 2 * Fintype.card J := by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank, IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
    simp [J, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  obtain ⟨f,g,c,d,m,pos,prod,compare,back,composite,compRev,onto,_⟩ :=
    CMReduction.exists_complexPoint_isogenies φ deg v (P.cmVarietyUniformisation s) hv (P.cmVarietyUniformisation_smul s)
  let e := geometricPointEquiv (O := 𝓞 (P.E s)) K.val.toRingHom B
  let F := f.comp e.symm.toLinearMap
  obtain ⟨T, incl, fin, res, _, hres, sub⟩ := Variety.exists_field_for_division_subgroups B dim m pos
  let H := F.toAddMonoidHom.ker
  obtain ⟨D, finite, image⟩ := sub H (by
    intro x hx
    apply e.symm.injective
    change f (e.symm x) = 0 at hx
    calc
      e.symm (m • x) = m • e.symm x := e.symm.toAddEquiv.toAddMonoidHom.map_nsmul m x
      _ = g (f (e.symm x)) := (composite _).symm
      _ = e.symm 0 := by rw [hx, map_zero, map_zero])
  let _ : NumberField T := ⟨⟩
  refine ⟨K,inferInstance,B,inferInstance,inferInstance,N,emb,par,dim,v,c,F,onto.comp e.symm.surjective,
    fun i ↦ left_ne_zero_of_mul ((prod i).trans_ne (Nat.cast_ne_zero.mpr pos.ne')), ?_, T,incl,
    inferInstance,D,finite,?_,?_⟩
  · intro z
    change f (e.symm (e (v.expMap z))) = _
    rw [e.symm_apply_apply, compare]
  · intro x
    change x ∈ H ↔ _
    rw [← image]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ (hres y).symm.trans (congrArg CommaMorphism.left h),
        fun h ↦ Over.OverMorphism.ext ((hres y).trans h)⟩
  · have hj := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B) (specMap K.val.toRingHom)
    obtain ⟨q, r, linear, lr, isog, et, _, _, qr, rq, reads, _⟩ :=
      algebraic_isogenies_of_diagonal_lifts v (P.cmVarietyUniformisation s) (emb.of_isPullback hj.isPullback)
        (ModelDescent.parallelogram_base_change hj par)
        (P.isProjEmbedding_cmVarietyBundle s) (P.parallelogramLaw_cmVarietyBundle s)
        f g c d m pos prod compare back composite compRev
    exact ⟨q,linear,isog,et,(fun x ↦ (reads x).trans (congrArg f (e.symm_apply_apply x).symm)), r,m,lr,pos,qr,rq⟩

end ERH.VacuumDescent.CubicalFibreModel

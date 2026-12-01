import Lib.Shimura.AbelianScheme.ProjectiveCMModelSpread
import Lib.Shimura.AbelianScheme.GenericOverlap
import New.Derivatives.Vacuum.PhysicalCMNumberFieldModel

/-! # A projective embedding of the descended physical group after finite extension -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits New New.Variety New.ModelDescent NumberField
namespace ERH.CMReduction

/-- A geometric projective embedding of this particular descent gives an
embedding of its base change to a finite subfield of any algebraic closure.
Only the coordinates of the embedding are specialized. -/
theorem exists_projective_finite_baseChange {K C O ι : Type} [Field K] [Field C] [Algebra K C]
    [CommRing O] [Finite ι] (A : Over (Spec (.of K))) [IsAbelianScheme A] [ModuleObj O A]
    (X : Over (Spec (.of C))) [IsAbelianScheme X] [ModuleObj O X]
    {p : (Over.map (specMap (algebraMap K C))).obj X ⟶ A}
    (hp : IsGroupBaseChange (R := O) _ p) (L : LineBundle X.left ι) (emb : L.IsProjEmbedding X.hom)
    (M : Type) [Field M] [Algebra K M] [IsAlgClosed M] :
    ∃ F : IntermediateField K M, FiniteDimensional K F ∧
      let Y := (Over.pullback (specMap (algebraMap K F))).obj A
      ∃ N : LineBundle Y.left ι, N.IsProjEmbedding Y.hom := by
  classical
  obtain ⟨S,_,B,_,_,_,q,N,_,hq,hN,_⟩ := exists_relative_projective_order_spread A X hp L emb
  obtain ⟨m,hm⟩ := Ideal.exists_maximal S
  let _ : Field (S ⧸ m) := Ideal.Quotient.field m
  have : Module.IsTorsionFree K (S ⧸ m) := Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap K (S ⧸ m)).injective
  have : FiniteDimensional K (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (S ⧸ m)
  have : Algebra.IsAlgebraic K (S ⧸ m) := Algebra.IsAlgebraic.of_finite K (S ⧸ m)
  let j : S ⧸ m →ₐ[K] M := IsAlgClosed.lift
  let F := j.fieldRange
  let σ := j.equivFieldRange.toAlgHom.comp (Ideal.Quotient.mkₐ K m)
  let t := specMap σ.toRingHom
  let f := specMap (algebraMap K F)
  let Y := (Over.pullback f).obj A
  let W := (Over.pullback t).obj B
  let hW := isGroupBaseChange_counit (O := O) (A := B) t
  obtain ⟨u,hu,_⟩ := compose_linear_base_changes (spMap_comp_eq σ.comp_algebraMap) hW hq
  obtain ⟨e,_,_⟩ := exists_linearIso_over_model (isGroupBaseChange_counit (O := O) (A := A) f) hu
  have he : IsPullback e.hom.left Y.hom W.hom (𝟙 (Spec (.of F))) :=
    .of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
  exact ⟨F,Module.Finite.equiv j.equivFieldRange.toLinearEquiv,_,(hN.of_isPullback hW.isPullback).of_isPullback he⟩

/-- The named number-field model of the marked half-ideal becomes projective
over a single finite extension and retains its original complex marking. -/
theorem exists_projective_cmVariety_numberField {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Over (Spec (.of K)))
      (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 (P.E s)) X)
      (p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ p ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) X.hom ∧
      ∃ (ι : Type) (_ : Finite ι) (L : LineBundle X.left ι), L.IsProjEmbedding X.hom := by
  obtain ⟨K,_,A,_,_,p,hp,_⟩ := VacuumDescent.CubicalFibreModel.exists_cmVariety_numberField_fibre P s
  obtain ⟨F,fin,N,emb⟩ := exists_projective_finite_baseChange A (P.cmVariety s) hp
    (P.cmVarietyBundle s) (P.isProjEmbedding_cmVarietyBundle s) ℂ
  let M := F.restrictScalars ℚ
  let _ : NumberField M := NumberField.of_module_finite K F
  let f := specMap (algebraMap K F)
  let X := (Over.pullback f).obj A
  obtain ⟨u,hu,_⟩ := factor_linear_base_change (specMap F.val.toRingHom) f
    (spMap_comp_eq F.val.comp_algebraMap) hp
  have : IsSchemeTheoreticallyDominant (specMap M.val.toRingHom) :=
    isSchemeTheoreticallyDominant_specMap _ M.val.injective
  let abX : IsAbelianScheme X := inferInstanceAs (IsAbelianScheme ((Over.pullback f).obj A))
  let actX : ModuleObj (𝓞 (P.E s)) X := inferInstanceAs (ModuleObj (𝓞 (P.E s)) ((Over.pullback f).obj A))
  refine ⟨M,inferInstance,X,abX,actX,u,hu,?_,_,inferInstance,N,emb⟩
  exact relativeDimension_of_complex_fibre X hu.isPullback (P.smoothOfRelativeDimension_cmVariety s)

end ERH.CMReduction

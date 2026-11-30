import Lib.Shimura.AbelianScheme.GlobalGoodModel
import New.Derivatives.Vacuum.PhysicalCMVarietyTensor

/-!
# Integral models of all stage varieties from ONE number-field model with good reduction

The global gluing theorem `New.ModelDescent.exists_global_model_of_completed_models` turns a
model `X` over a number field of an abelian variety with complex multiplication, with a complete
good model at every finite place, into an abelian scheme over a ring of integers. This file

* states that gluing for an arbitrary complex abelian variety `Y` with a ring action of which `X`
  is a model (`ERH.VacuumDescent.CubicalFibreModel.exists_integral_model_of_completed_models`):
  an abelian scheme `A` over the integers of a number field `T ⊆ ℂ` with a linear isomorphism of
  `Y` with the complex fibre of `A`;
* applies it to the single variety `P.cmBase` and then the tensor construction
  (`New.Parameters.exists_stageModel_of_baseModel`):
  `New.Parameters.exists_integralStageModels_of_completedBaseModel`. From ONE model `X₀` of
  `P.cmBase` over a number field, with the action of the integers of `P.E 0` and complete good
  models at all finite places, there are ONE number field `T ⊆ ℂ` and, for EVERY stage `s`, an
  abelian scheme `B` over the integers of `T` with the action of the integers of `P.E s` and a
  linear isomorphism of `P.cmVariety s` with its complex fibre.

So the descent to a number field and the potential good reduction are needed for one abelian
variety only, not for one at each stage.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry NumberField New New.Space New.Variety

namespace ERH.VacuumDescent.CubicalFibreModel

/-- **A global integral model from complete good models, for any complex variety.** Let `Y` be a
complex group scheme with an action of the integers of a number field `E`, and `X` a model of `Y`
over a number field `K ⊆ ℂ` (a base change of group objects, linear over the integers of `E`)
with a complete good model at every finite place of `K`. Then there are a number field `T ⊆ ℂ`
containing `K`, an abelian scheme `A` over the integers of `T` with an action of the integers of
`E`, and an isomorphism of `Y` with the complex fibre of `A`, linear over the integers of `E`. -/
theorem exists_integral_model_of_completed_models {K : IntermediateField ℚ ℂ} [NumberField K]
    {E : Type} [Field E] [NumberField E] {Y : Over (Spec (CommRingCat.of ℂ))} [AddObj Y]
    [ModuleObj (𝓞 E) Y] (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X]
    [ModuleObj (𝓞 E) X] {p : (Over.map (specMap K.val.toRingHom)).obj Y ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    (good : ∀ v, ModelDescent.HasCompleteGoodModelAt X v) :
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (_ : K ≤ T)
      (A : Over (Spec (CommRingCat.of (𝓞 T)))) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A)
      (e : Y ≅ (Over.pullback (complexBase T.val.toRingHom)).obj A),
      IsLinear (R := 𝓞 E) e.hom := by
  obtain ⟨L, _, _, _, _, G, _, _, eG, hlin⟩ :=
    ModelDescent.exists_global_model_of_completed_models X good
  let σ : L →ₐ[K] ℂ := IsAlgClosed.lift
  let jEmb := σ.restrictScalars ℚ
  let T : IntermediateField ℚ ℂ := jEmb.fieldRange
  let iEquiv : L ≃ₐ[ℚ] T := jEmb.equivFieldRange
  have : FiniteDimensional ℚ T := Module.Finite.equiv iEquiv.toLinearEquiv
  let _ : NumberField T := ⟨⟩
  have hKT : K ≤ T := fun a ha ↦ ⟨algebraMap K L ⟨a, ha⟩, σ.commutes _⟩
  let g : Spec (CommRingCat.of (𝓞 T)) ⟶ Spec (CommRingCat.of (𝓞 L)) :=
    specMap (RingOfIntegers.mapRingHom iEquiv.toRingHom)
  let A : Over (Spec (CommRingCat.of (𝓞 T))) := (Over.pullback g).obj G
  let bKL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) := specMap (algebraMap K L)
  let bOL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (𝓞 L)) :=
    specMap (algebraMap (𝓞 L) L)
  obtain ⟨q, hq, -⟩ := ModelDescent.factor_linear_base_change (specMap σ.toRingHom) bKL
    (ModelDescent.spMap_comp_eq σ.comp_algebraMap) hp
  have hi : IsLinear (R := 𝓞 E) eG.symm.hom :=
    { toIsAddMonHom := inferInstanceAs (IsAdditive eG.inv)
      smul_id_comp := fun a ↦ by
        change (a • 𝟙 _) ≫ eG.inv = a • eG.inv
        rw [← cancel_mono eG.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          IsLinear.smul_comp, Iso.inv_hom_id] }
  let cG := Variety.isGroupBaseChange_counit (A := G) (O := 𝓞 E) bOL
  let qG := ModelDescent.transport_linear_base_change hq eG.symm
  obtain ⟨mG, hG, -⟩ := ModelDescent.compose_linear_base_changes rfl qG cG
  have hw : complexBase T.val.toRingHom ≫ g = specMap σ.toRingHom ≫ bOL :=
    (ModelDescent.spMap_comp_eq (f := RingOfIntegers.mapRingHom iEquiv.toRingHom)
      (h := σ.toRingHom.comp (algebraMap (𝓞 L) L)) rfl).trans
      (ModelDescent.spMap_comp_eq rfl).symm
  obtain ⟨mA, hA, -⟩ :=
    ModelDescent.factor_linear_base_change (complexBase T.val.toRingHom) g hw hG
  let cA := Variety.isGroupBaseChange_counit (O := 𝓞 E) (A := A) (complexBase T.val.toRingHom)
  obtain ⟨e, he_lin, -⟩ := ModelDescent.exists_linearIso_over_model hA cA
  exact ⟨T, inferInstance, hKT, A, inferInstance, inferInstance, e, he_lin⟩

end ERH.VacuumDescent.CubicalFibreModel

namespace New.Parameters

open ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k)

/-- **Integral models of all stage varieties from one number-field model with good reduction.**
Let `X₀` be an abelian scheme over a number field `K ⊆ ℂ` with an action of the integers of
`P.E 0`, of which `P.cmBase` is the complex fibre (linearly), with a complete good model at every
finite place of `K`. Then there are a number field `T ⊆ ℂ` containing `K` and an abelian scheme
`A₀` over the integers of `T`, with the action of the integers of `P.E 0` and a linear isomorphism
`e₀` of `P.cmBase` with its complex fibre, such that for every stage `s` the kernel `B` of the
idempotent `matEnd (P.stageMatrix s 1)` of `A₀^(P.stageRank s + 1)` is an abelian scheme over the
integers of `T` with an action of the integers of `P.E s`, with its inclusion `ι` and retraction
`π`, and `P.cmVariety s` is isomorphic to its complex fibre, linearly over the integers of
`P.E s`. -/
theorem exists_integralStageModels_of_completedBaseModel {K : IntermediateField ℚ ℂ}
    [NumberField K] (X₀ : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X₀]
    [ModuleObj (𝓞 (P.E 0)) X₀] {p₀ : (Over.map (specMap K.val.toRingHom)).obj P.cmBase ⟶ X₀}
    (hp₀ : IsGroupBaseChange (R := 𝓞 (P.E 0)) _ p₀)
    (good : ∀ v, ModelDescent.HasCompleteGoodModelAt X₀ v) :
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (_ : K ≤ T)
      (A₀ : Over (Spec (CommRingCat.of (𝓞 T)))) (_ : IsAbelianScheme A₀)
      (_ : ModuleObj (𝓞 (P.E 0)) A₀)
      (e₀ : P.cmBase ≅ (Over.pullback (complexBase T.val.toRingHom)).obj A₀),
      IsLinear (R := 𝓞 (P.E 0)) e₀.hom ∧
      ∀ s : ℕ, ∃ (B : Over (Spec (CommRingCat.of (𝓞 T)))) (_ : IsAbelianScheme B)
        (_ : ModuleObj (𝓞 (P.E s)) B) (ι : B ⟶ powObj A₀ (P.stageRank s))
        (π : powObj A₀ (P.stageRank s) ⟶ B)
        (e : P.cmVariety s ≅ (Over.pullback (complexBase T.val.toRingHom)).obj B),
        IsClosedImmersion ι.left ∧ IsAdditive ι ∧ IsAdditive π ∧
        π ≫ ι = matEnd (P.stageMatrix s 1) ∧ ι ≫ π = 𝟙 B ∧ IsLinear (R := 𝓞 (P.E s)) e.hom := by
  obtain ⟨T, hT, hKT, A₀, hA₀, hO, e₀, he₀⟩ := exists_integral_model_of_completed_models X₀ hp₀ good
  refine ⟨T, hT, hKT, A₀, hA₀, hO, e₀, he₀, fun s ↦ ?_⟩
  obtain ⟨B, hB, hR, ι, π, e, hι, hι_add, hπ_add, hπι, hιπ, -, he, -⟩ :=
    P.exists_stageModel_of_baseModel s (complexBase T.val.toRingHom) A₀ e₀
  exact ⟨B, hB, hR, ι, π, e, hι, hι_add, hπ_add, hπι, hιπ, he⟩

end New.Parameters

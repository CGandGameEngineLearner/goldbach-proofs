import Lib.ClassField.Local.ArtinMap
import Lib.Shimura.AbelianScheme.CompletedModelComparison
import New.Derivatives.Vacuum.GlobalCMModelToTheta

/-! # One Galois field for good reduction of the marked CM group at all places -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField New New.Variety New.ModelDescent

namespace ERH.CMReduction

/-- One global good model on a finite Galois extension whose actual completed
valuation rings carry compatible models at all places of the original field. -/
def HasGaloisGoodCompletions {K E : Type} [Field K] [NumberField K] [Field E]
    (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 E) X] : Prop :=
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
      (A : Over (Spec (.of (𝓞 L)))) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A)
      (π : (Over.map (specMap (algebraMap K L))).obj
        ((Over.pullback (specMap (algebraMap (𝓞 L) L))).obj A) ⟶ X),
      IsGroupBaseChange (R := 𝓞 E) _ π ∧
      (∀ v : FinPlace K, ∃ w : FinPlace L, w.below K = v) ∧
      ∀ w : FinPlace L,
        letI := (locMap (algebraMap K L) (w := w) rfl).toAlgebra
        Module.Finite (LocField (w.below K)) (LocField w) ∧
          HasCompatibleCompletionAt (O := 𝓞 E) (algebraMap K L) A π w

/-- A single finite Galois extension of the specified field of descent suffices
at every place. At each prime of that extension, the model is the pullback of
one abelian scheme to the integers of the finite extension of completions. -/
theorem physicalCM_galoisCompletions {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p) :
    HasGaloisGoodCompletions (E := P.E s) X := by
  obtain ⟨L, _, _, _, _, A, _, _, e, hlin⟩ :=
    exists_global_model_of_completed_models X (VacuumDescent.CubicalFibreModel.physicalCM_completedModel P s hp)
  have comp := change_source_by_iso
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := X) (specMap (algebraMap K L))) e
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, A, inferInstance,
    inferInstance, _, comp, FinPlace.comap_surjective (algebraMap K L), fun w ↦
      ⟨(IsPlaceOver.finite_and_localNorm_eq_norm K w).1, hasCompatibleCompletionAt _ A comp w⟩⟩

/-- A number-field descent of the actual stage with compatible full-order models
over every completion of one finite Galois extension of its field of definition. -/
theorem exists_cmVariety_galoisGoodCompletions {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Over (Spec (.of K)))
      (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 (P.E s)) X)
      (π : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ π ∧ HasGaloisGoodCompletions (E := P.E s) X := by
  obtain ⟨K, _, X, _, _, π, cart, _⟩ := VacuumDescent.CubicalFibreModel.exists_cmVariety_numberField_fibre P s
  exact ⟨K, inferInstance, X, inferInstance, inferInstance, π, cart, physicalCM_galoisCompletions P s cart⟩

end ERH.CMReduction

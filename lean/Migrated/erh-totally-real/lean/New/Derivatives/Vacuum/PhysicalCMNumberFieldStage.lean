import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.PhysicalCMCompletedModel
import New.Derivatives.Vacuum.PhysicalCMNumberFieldModel

/-! # Completed models and marked principal CM stages of the physical variety -/

noncomputable section
open AlgebraicGeometry CategoryTheory New New.Space NumberField IsDedekindDomain
namespace ERH.VacuumDescent.CubicalFibreModel

/-- Over the same descended fibre as the group projection, all finite places
have completed good models. Gluing these models gives cofinal marked stages over
every prescribed coefficient field. -/
theorem exists_cmVariety_numberField_completedStages {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) (s : ℕ) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Over (Spec (.of K)))
      (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 (P.E s)) X)
      (p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ p ∧
      (∀ v, ModelDescent.HasCompleteGoodModelAt X v) ∧
      ∀ (coeff : IntermediateField ℚ ℂ) [NumberField coeff],
        ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
          ∀ (M : IntermediateField ℚ ℂ) [NumberField M], F ≤ M →
            Nonempty (MarkedPrincipalCMStage P s M) := by
  obtain ⟨K, _, X, _, _, p, hp, _⟩ := exists_cmVariety_numberField_fibre P s
  have good := CMReduction.physicalCM_completedModel P s hp
  exact ⟨K, inferInstance, X, inferInstance, inferInstance, p, hp, good,
    fun coeff _ ↦ exists_markedPrincipalCMStage_of_completed_models_unconditional P s X hp good coeff⟩

/-- The finite-exception interface for the global marked-stage constructor.
The completed-model theorem lets us take its exceptional set to be empty. -/
theorem exists_markedPrincipalCMStage_of_exceptional_places {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) (s : ℕ) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Over (Spec (.of K)))
      (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 (P.E s)) X)
      (p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ p ∧
      ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
        (∀ v ∉ S, ModelDescent.HasCompleteGoodModelAt X v) ∧
        ((∀ v ∈ S, ModelDescent.HasCompleteGoodModelAt X v) →
         (∀ {I : Type} [Fintype I] (L : LineBundle (P.cmVariety s).left I),
          HasPolarizedProjectivePower (E := P.E s) L
            (atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap) 2 →
          (L.pull (-𝟙 (P.cmVariety s)).left).IsIsomorphic L →
          ∃ (J : Type) (N : LineBundle X.left J) (x : ComplexPoint (P.cmVariety s)),
            Pic.CubeLaw (A := P.cmVariety s) (N.pull p.left).picClass ∧
            L.picClass = ((N.pull p.left).pull (translation x).left).picClass) →
         ∀ (coeff : IntermediateField ℚ ℂ) [NumberField coeff],
           ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
             ∀ (M : IntermediateField ℚ ℂ) [NumberField M], F ≤ M →
               Nonempty (MarkedPrincipalCMStage P s M)) := by
  obtain ⟨K, _, X, _, _, p, hp, good, stages⟩ := exists_cmVariety_numberField_completedStages P s
  exact ⟨K, inferInstance, X, inferInstance, inferInstance, p, hp, ∅,
    fun v _ ↦ good v, fun _ _ ↦ stages⟩

end ERH.VacuumDescent.CubicalFibreModel

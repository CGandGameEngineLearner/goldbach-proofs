import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.ZModCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Box
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.Box
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory
noncomputable section
namespace ExplicitBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

def SubmoduleCondition_67 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → submoduleInProof_63)
  (z : σ → ℝ) (π : ℝ), LocMeasureCondition_4 Z z π → ∀ e : τ ↪ σ, LocMeasureCondition_4 (Z ∘ e) (z ∘ e) π

def SubmoduleCondition_65 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → submoduleInProof_63)
  (z : σ → ℝ) (π : ℝ), LocMeasureCondition_4 Z z π → ∀ α, PosCardLeCardVectorData (Z α) (z α) π

def SubmoduleSubgroupEquivCondition_13 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → submoduleInProof_63)
  (z : σ → ℝ) (π : ℝ), LocMeasureCondition_4 Z z π → ∀ g : subgroupEquiv, LocMeasureCondition_4 (submoduleInProof_91 g Z) z π

def SubmoduleLocCondition_9 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → submoduleInProof_63)
  (z : σ → ℝ) (π π' : ℝ), LocMeasureCondition_4 Z z π → (∀ α, Loc (Z' α)) → ExplicitBoundsCondition Z Z' π' →
  LocMeasureCondition_4 Z' z (π + π')

def SubmoduleCondition_66 : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → submoduleInProof_63) (π : ℝ),
  ExplicitBoundsCondition Z Z' π → ∀ f : τ → (σ → ℤ) → ℤ,
  ExplicitBoundsCondition (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def SubmoduleExpCondition_11 : Prop := ∀ (X : submoduleInProof_63) (x π : ℝ), PosCardLeCardVectorData X x π →
  eventProbability (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def SubmoduleCondition_70 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → submoduleInProof_63) (π : ℝ),
  ExplicitBoundsCondition Z Z' π → ExplicitBoundsCondition Z' Z π

def ZSubmoduleCondition_2 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → submoduleInProof_63) (π π' : ℝ),
  ExplicitBoundsCondition Z Z' π → ExplicitBoundsCondition Z' Z'' π' → ExplicitBoundsCondition Z Z'' (π + π')

def NeZeroSubmoduleCondition_2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → submoduleInProof_63) (E : σ → MixedSampleSpace → ZMod q) (p p' : ℝ), ZModCondition_2 q Z E p → p ≤ p' → ZModCondition_2 q Z E p'

def SubmoduleSubgroupEquivCondition_14 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → submoduleInProof_63) (π : ℝ)
  (g : subgroupEquiv), (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → ExplicitBoundsCondition Z Z' π →
  ExplicitBoundsCondition (submoduleInProof_91 g Z) (submoduleInProof_91 g Z') π

def SubgroupEquivSubmoduleCondition_3 : Prop := ∀ {σ : Type} (g g' : subgroupEquiv) (Z : σ → submoduleInProof_63),
  submoduleInProof_91 (g * g') Z = submoduleInProof_91 g (submoduleInProof_91 g' Z)

def SubmoduleCondition_74 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → submoduleInProof_63) (z : σ → ℝ)
  (π π' : ℝ), LocMeasureCondition_4 Z z π → π ≤ π' → LocMeasureCondition_4 Z z π'

private theorem instIsProbabilityMeasureInProof {σ : Type} [Finite σ] {Z : σ → submoduleInProof_63}
    (l : ∀ α, Loc (Z α)) : IsProbabilityMeasure (measureInProof_12 Z) :=
  have := Fintype.ofFinite σ
  (Measure.isProbabilityMeasure_map_iff (measurableGt_2 l).aemeasurable).2 inferInstance

private def submoduleInProof_313 (g : subgroupEquiv) : MixedSampleSpace ≃ᵐ MixedSampleSpace where
  toEquiv := g.1.symm
  measurable_toFun := measurableSubmodule g⁻¹
  measurable_invFun := measurableSubmodule g

theorem submoduleCondition_16 : SubmoduleCondition_67 := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have := instIsProbabilityMeasureInProof h.1
  have h1 : measureInProof_12 (Z ∘ e) = (measureInProof_12 Z).map fun x b => x (e b) := by
    rw [measureInProof_12, measureInProof_12, Measure.map_map Measurable.of_discrete (measurableGt_2 h.1)]
    rfl
  rw [h1, show (Measure.pi fun b => measureInProof_4 ((z ∘ e) b)) = _ from
    (measureIdentity_11 (fun α => measureInProof_4 (z α)) e).symm]
  exact (ciSupLeMapMeasureRealApplyLe _ _ _).trans h.2

theorem submoduleCondition_25 : SubmoduleCondition_65 := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have := instIsProbabilityMeasureInProof h.1
  have h1 : productUniformMeasure.map (Z α) = (measureInProof_12 Z).map fun x => x α := by
    rw [measureInProof_12, Measure.map_map Measurable.of_discrete (measurableGt_2 h.1)]
    rfl
  rw [h1, ← (measurePreserving_eval (fun α => measureInProof_4 (z α)) α).map_eq]
  exact (ciSupLeMapMeasureRealApplyLe _ _ _).trans h.2

theorem locMeasure : SubmoduleSubgroupEquivCondition_13 := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).locInProof g, ?_⟩
  have e : measureInProof_12 (submoduleInProof_91 g Z) = measureInProof_12 Z := by
    have h' := Measure.map_map (μ := productUniformMeasure) (measurableGt_2 h.1) (measurableSubmodule g⁻¹)
    rw [measureEqInfinitePiEq] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem measureRealBound : SubmoduleLocCondition_9 := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := instIsProbabilityMeasureInProof h.1
  have := instIsProbabilityMeasureInProof l'
  have h1 : fderivEqAdd (measureInProof_12 Z') (measureInProof_12 Z) ≤ π' := by
    refine (realBound_3 (ResidueGeometry.Loc.productSubmodules l') (ResidueGeometry.Loc.productSubmodules h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono fun ω hω => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  linarith [h.2, addBound_17 (measureInProof_12 Z') (measureInProof_12 Z) (Measure.pi fun α => measureInProof_4 (z α))]

theorem submoduleCondition_11 : SubmoduleCondition_66 := by
  intro σ τ _ Z Z' π h f
  refine le_trans (measureReal_mono fun ω ⟨β, hβ⟩ => ?_) h
  by_contra hc
  exact hβ (congrArg (f β) (funext fun α => not_not.1 fun hα => hc ⟨α, hα⟩))

theorem keyRealBound : SubmoduleExpCondition_11 := by
  intro X x π ⟨hl, ht⟩
  have key := realBound (productUniformMeasure.map X) (measureInProof_4 x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (measurableInProof hl) MeasurableSet.of_discrete,
    measureReal_def (measureInProof_4 _), ArithmeticAbelianHeightsCondition_6.measureEqZero_2, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem submoduleCondition_13 : SubmoduleCondition_70 := by
  intro σ _ Z Z' π h
  refine le_trans (measureReal_mono fun ω ⟨α, hα⟩ => ?_) h
  exact ⟨α, Ne.symm hα⟩

theorem zSubmoduleCondition : ZSubmoduleCondition_2 := by
  intro σ _ Z Z' Z'' π π' h h'
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (measureReal_mono fun ω (hω : ∃ α, Z α ω ≠ Z'' α ω) => ?_)
    (measureReal_union_le (μ := productUniformMeasure) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω})
  obtain ⟨α, hα⟩ := hω
  by_cases h1 : Z α ω = Z' α ω
  · exact Or.inr ⟨α, h1 ▸ hα⟩
  · exact Or.inl ⟨α, h1⟩

theorem explicitBounds_70 : NeZeroSubmoduleCondition_2 := fun _ _ _ _ _ _ h hp => ⟨h.1, h.2.trans hp⟩

theorem submoduleLeOfEqOfLe : SubmoduleSubgroupEquivCondition_14 := by
  intro σ _ Z Z' π g _ _ h
  have hP : productUniformMeasure.map (submoduleInProof_313 g) = productUniformMeasure := measureEqInfinitePiEq g⁻¹
  refine le_of_eq_of_le ?_ h
  change productUniformMeasure.real (submoduleInProof_313 g ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) = _
  rw [measureReal_def, ← (submoduleInProof_313 g).map_apply, hP]
  rfl

theorem explicitBounds_63 : SubgroupEquivSubmoduleCondition_3 := fun _ _ _ => rfl

theorem submoduleCondition_30 : SubmoduleCondition_74 :=
  fun _ _ _ _ h le => ⟨h.1, h.2.trans le⟩

end ExplicitBounds

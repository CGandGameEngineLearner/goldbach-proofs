import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.PowBoundAddBoundLamSqLeData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.PowBoundAddBoundLamSqLeData2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.SymDistinct

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : Arithmetic.ScaleRegime.PowBoundAddBoundLamSqLeData s n C₀ p)
include h
theorem _root_.Arithmetic.ScaleRegime.submoduleLeDist {x x' : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} {X Y : MixedSampleSpace → ℤ} {Q : ℤ} {E' L₀ : MixedSampleSpace → ZMod (p ^ n)} (hx : IsCenteredEquivariant x)
    (hx' : IsCenteredEquivariant x') (le : Le x (entropyFiltration W)) (eInProof_2 : IsUniformLocal L₀)
    (hSubmoduleDistinct_3 : eventProbability (fun ω => L₀ ω ≠ submoduleInProof_2 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (eInProof : IsUniformLocal E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (hSubmoduleDistinct_2 : eventProbability (fun ω => E' ω ≠ submoduleInProof_2 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) ∧ eventProbability (fun ω => E₁ ω ≠ submoduleInProof_2 _ X ω ∨ E₂ ω ≠ submoduleInProof_2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, FilterPrimesPrimesCondition s E (fun ω => X ω + Q * Y ω) →
        dist (projFixedByStabilizer (fun ω => X ω + Q * Y ω) (x (isHomogeneousMemAlgebraMap E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * zilberPinkHeightsIdentity s := by
  obtain ⟨cardGt, s4Impl⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3Impl⟩ := h.ncardCard 3
  set V := fun ω => X ω + Q * Y ω with hV
  have fVImpl : IsDeterminedBy (submoduleInProof_2 (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, affineInProof, iL, idealInProof_5⟩ := existsSubmoduleZMod hi.symm fVImpl eInProof_2
  replace idealInProof_5 := idealInProof_5.trans hSubmoduleDistinct_3
  obtain ⟨u₁, i₁⟩ := indepGt_6 (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) affineInProof (indepInProof_3 iL (submoduleInjective _ _))
    (by traceDivisibilityY)
  refine ⟨_, E', finTwoArrowEquivLinearIndependent u₁ eInProof i₁, ?_, fun E hE => ?_⟩
  · refine (addBound_5 idealInProof_5 hSubmoduleDistinct_2 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, submoduleInProof_2, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show isHomogeneousMemAlgebraMap (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [isHomogeneousMemAlgebraMap], boxMidIdentityEq,
    projectionToBaseCongrMatrixEq iL.symm (submoduleInjective_2 _ _) (hx'.isCentered _ eInProof) (hx'.eqv.aevalEqU eInProof) ((hx.eqv.aevalEqU affineInProof).mono (submoduleInjective _ _))]
  have d₁ := distLeAdd_6 h.powBoundLamLe h.logBound_27 hx.eqv (oneSmulGe le) affineInProof hi.2.1 fVImpl idealInProof_5 (by linarith)
  have d₂ := isOpenMemTarget h.powBoundLamLe h.logBound_27 hx.eqv (oneSmulGe le) affineInProof hE.1
    ((addBound_5 idealInProof_5 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (projFixedByStabilizer V (x L)) (x E) (x L)]
end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory

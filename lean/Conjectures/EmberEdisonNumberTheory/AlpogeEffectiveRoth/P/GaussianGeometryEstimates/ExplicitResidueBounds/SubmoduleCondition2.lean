import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.CardRootAck
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.ExistsIdealMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.FilterLeFin
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleExpCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubgroupEquivCondition

noncomputable section

namespace ExplicitBounds.TranslationMassTheory

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ExplicitBounds.SubalgebraDifferentiableOnCondition

variable {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ]

structure SubmoduleTranslationSubgroupEquiv (Z : σ → submoduleInProof_63) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ)
    (π' : ℝ) where
  translation : Fin k → subgroupEquiv
  hTranslationEqOne : ∀ v, N v = 0 → translation v = 1
  curToF : ∀ v, ExplicitBoundsCondition (submoduleInProof_91 (translation v) Z) (submoduleInProof_131 Z α γ 1 (N v)) π'
  dataExtIff : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k
  hEqInProof_27 : ∀ v, dataExtIff.existsIsUnitFactorial v = PrimesMassTheory.existsIdealMvPolynomial (N v)
  hTranslationIdentity : ∀ v, dataExtIff.z v = translation v • y
  arrIdentityIdentity : ∀ v, dataExtIff.R v = ρ
  diteEqLeftConstEq : dataExtIff.H = H
  injective : Function.Injective N
  abs_le : ∀ v, |N v| ≤ H

namespace SubmoduleTranslationSubgroupEquiv

variable {Z : σ → submoduleInProof_63} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : SubmoduleTranslationSubgroupEquiv Z α γ y ρ k N H π')

def subringInProof_68 (s : ℤ × ℤ) : A.M.F := F.dataExtIff.ringHomBound (atTopElim s)

def NatAbsMinCondition (_F : SubmoduleTranslationSubgroupEquiv Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2

def rootAckLog (_F : SubmoduleTranslationSubgroupEquiv Z α γ y ρ k N H π') {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) :
    ℝ :=
  k * d.D y + S.rootAck * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))

end SubmoduleTranslationSubgroupEquiv

omit [Fintype σ] in
private lemma submoduleEqZ_8 (Z : σ → submoduleInProof_63) (α γ : σ) : submoduleInProof_131 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [submoduleInProof_131]
  · simp [submoduleInProof_131, Function.update_of_ne h]

def SubmoduleInjectiveCondition_2 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_63) (z : σ → ℝ) (α γ : σ)
      (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    LocMeasureCondition_4 Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.IsFiniteStepGenerated y →
        BinaryForms.IsIntegerStepWithin y ρ →
    Nonempty (SubmoduleTranslationSubgroupEquiv Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

theorem keySubgroupEquiv_2 : SubmoduleInjectiveCondition_2 := by
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle _ hfin hint
  classical
  have key : ∀ v, ∃ g : subgroupEquiv, (N v = 0 → g = 1) ∧
      ExplicitBoundsCondition (submoduleInProof_91 g Z) (submoduleInProof_131 Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ - z
          α)) := by
    intro v
    obtain ⟨g, hg⟩ := hZAddBound Z _ z π _ hC
        (keyMemComplSingletonIff Z z π hC α γ hαγ (N v))
    have aevalInProof_81 : |(N v : ℝ)| ≤ H := by exact_mod_cast hle v
    have hoff : ExplicitBoundsCondition (submoduleInProof_91 g Z) (submoduleInProof_131 Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ
        - z α)) :=
      le_trans hg (by nlinarith [mul_le_mul_of_nonneg_right aevalInProof_81 (Real.exp_pos (z γ - z α)).le])
    by_cases h : N v = 0
    · refine ⟨1, fun _ => rfl, ?_⟩
      rw [h, submoduleEqZ_8]
      change eventProbability (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
      simpa [eventProbability] using le_trans MeasureTheory.measureReal_nonneg hoff
    · exact ⟨g, fun h' => absurd h' h, hoff⟩
  choose g hg1 hg using key
  let E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k :=
    { g := fun v => intMatrixCast ℚ (PrimesMassTheory.existsIdealMvPolynomial (N v))
      det := fun v => by simp [intMatrixCast, Matrix.det_fin_two]
      pairwise_point_ne := fun v w hvw e => hvw (hinj (by simpa [intMatrixCast] using e.symm))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => TransIsBigOCeilLtAddOneTheory.mapTopMapBot (A := A.toGaussianGeometry) hint (g v)
      existsIsUnitFactorial := fun v => PrimesMassTheory.existsIdealMvPolynomial (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.valuationStrictBound (g v)
      H := H
      bound := fun v => by
        unfold maxEntryNatAbs
        refine Finset.sup_le fun p _ => ?_
        have h1 := abs_le.1 (hle v)
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [PrimesMassTheory.existsIdealMvPolynomial] <;> omega }
  exact ⟨⟨g, hg1, hg, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hinj, hle⟩⟩

def SubmoduleCondition_77 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_63} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SubmoduleTranslationSubgroupEquiv Z α γ y ρ k N H π') (s : ℤ × ℤ), F.NatAbsMinCondition s →
        F.dataExtIff.subalgebraMvPolynomial (atTopElim s)

theorem submoduleCondition_14 : SubmoduleCondition_77 := by
  rintro A σ _ _ Z α γ y ρ k H N π' F s ⟨-, h2, hN⟩
  refine ⟨fun e => h2 (by simpa [atTopElim] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.dataExtIff.g v = intMatrixCast ℚ (PrimesMassTheory.existsIdealMvPolynomial (N v)) := by
    rw [F.dataExtIff.cast v, F.hEqInProof_27 v]
  change F.dataExtIff.natDegreeNeEval v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [PrimesMassTheory.mulIdentity_160 F.dataExtIff.toData hg s.1 s.2]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

end ExplicitBounds.TranslationMassTheory

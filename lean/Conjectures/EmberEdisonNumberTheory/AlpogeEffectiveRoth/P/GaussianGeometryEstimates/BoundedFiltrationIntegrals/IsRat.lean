module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.RationalPointApproximation.FamilyResidueBounds.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry}

abbrev NumberFieldAlgebraMapCondition (d : ArakelovDegree A) (C : ℝ) : Prop := d.NumberFieldAlgebraMapCondition C

structure IsRat (d : ArakelovDegree A) (y : A.M.F) (R B : ℝ) : Prop where
  fin : A.IsFiniteStepGenerated y
  mean : y.firstMoment = 0
  range : StepCondition y R
  ht : d.D y ≤ B

theorem isDense_3 (A : ArithmeticGaussianGeometry) : A.toGaussianGeometry.IsDense :=
  ⟨fun ι _ => Set.eq_univ_of_forall (A.dense ι), 2, by norm_num, by norm_num⟩
instance : A.toGaussianGeometry.IsDense := isDense_3 A

theorem subEqOne (A : ArithmeticGaussianGeometry) : totalRank (A.M.Sub Unit) = 1 := A.mass
theorem resIdentity_7 (P) (g : mixedRenamingGroup) (y : A.M.F) : A.reduceFiltration P (g • y) = g • A.reduceFiltration P y := ArithmeticGaussianGeometry.resIdentity_5 P g y
theorem resIdentity_2 (P) (y : A.M.F) : (A.reduceFiltration P y).firstMoment = y.firstMoment ∧ radius (A.reduceFiltration P y) = radius y :=
  ⟨ArithmeticGaussianGeometry.resIdentity_2 P y, ArithmeticGaussianGeometry.resIdentity_3 P y⟩
theorem distBound_3 (P) (y z : A.M.F) : dist (A.reduceFiltration P y) (A.reduceFiltration P z) ≤ dist y z := by
  simpa using (ArithmeticGaussianGeometry.distBound_3 P).dist_le_mul y z
theorem stepConditionRes (P) {y : A.M.F} {δ R : ℝ} :
    (StepCondition y R → StepCondition (A.reduceFiltration P y) R) ∧ (StepStepConditionCondition y δ R → StepStepConditionCondition (A.reduceFiltration P y) δ R) :=
  stepCondition_6 _ (A.rank_red P) (A.redEqTop_2 P)
theorem resIdentity_4 (P) {Γ : Type} {Z : MixedSampleSpace → Γ} (h : Loc Z) : A.reduceFiltration P (entropyFiltration A.toGaussianGeometry Z) = entropyFiltration (A.res P) Z :=
  A.resIdentity_8 P (setoidKer h)
theorem resIdentity_14 (P) (I : Finset MixedAlphabetIndex) : A.reduceFiltration P (negCoordinateFiltration A.toGaussianGeometry I) = negCoordinateFiltration (A.res P) I :=
  A.resIdentity_8 P (submoduleCondition I)
theorem existsImpSubsetRfl {y : A.M.F} (h : A.IsFiniteStepGenerated y) : ∃ I, RenamingDisjointCondition I y :=
  h.existsElimInrSubring.imp fun I hI => moveIdentity_3 fun t => FiniteMassSubmoduleSystem.sMembership_3 (hI I subset_rfl t)
theorem matrixCondition_2 {y : A.M.F} (h : y.firstMoment = 0) : IsPolarToInvariants y := matrixCondition_4 A.prod h

variable {d : ArakelovDegree A} {C : ℝ}
private theorem natAbsIdentity_5 (y : A.M.F) (c : ℝ) : d.D (y.shift c) = d.D y := by simpa using d.natAbsEqMul_2 1 c y
namespace IsRat
variable {y : A.M.F} {R B : ℝ}
theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩
set_option linter.unusedVariables false
theorem aevalIff (hA : NumberFieldAlgebraMapCondition d C) : IsRat d 0 0 0 :=
  ⟨.aevalIff, L2Filtration.valueEqZero_6, ⟨L2Filtration.constEqTop_2 (by simp), fun _ => L2Filtration.constEqBot_3⟩, d.depEqOne.le⟩
theorem g (hA : NumberFieldAlgebraMapCondition d C) (h : IsRat d y R B) (g : mixedRenamingGroup) : IsRat d (g • y) R B :=
  ⟨h.fin.valuationStrictBound g, (actIndEq g y).2.trans h.mean, (stepCondition_3 (δ := 0) g).1 h.range, (d.actNatAbsEq g h.fin).trans_le h.ht⟩
theorem smul (hA : NumberFieldAlgebraMapCondition d C) (h : IsRat d y R B) (c : ℝ≥0) : IsRat d (c • y) (c * R) (c * B) :=
  ⟨h.fin.smul c, by rw [L2Filtration.mulIdentity_2, h.mean, mul_zero], h.range.smul c, by
    rw [← natAbsIdentity_5 _ 0, d.natAbsEqMul_2]
    exact mul_le_mul_of_nonneg_left h.ht c.2⟩
theorem isMaximalIffAlgebraMap (hA : NumberFieldAlgebraMapCondition d C) (h : A.IsFiniteStepGenerated y) (hR : StepCondition y R) : IsRat d y.shiftByNegFirstMoment (R + |y.firstMoment|) (d.D y) :=
  ⟨h.natAbsInProof _, L2Filtration.valueEqZero_13 (subEqOne A) y, abs_neg y.firstMoment ▸ hR.natAbsInProof _, (natAbsIdentity_5 y _).le⟩
theorem inlConditionLeDist (hA : NumberFieldAlgebraMapCondition d C) (h : IsRat d y R B) (a : ℝ≥0) :
    IsRat d (y.truncate a).shiftByNegFirstMoment (a + |(y.truncate a).firstMoment|) B :=
  (isMaximalIffAlgebraMap hA (h.fin.inlConditionLeDist a) (stepCondition_2 a y)).mono le_rfl ((d.negLeNegIntegralMonoLe h.fin a).trans h.ht)
theorem inlBound (hA : NumberFieldAlgebraMapCondition d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, A.IsFiniteStepGenerated w ∧ StepStepConditionCondition w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.firstMoment| ≤ 2 * δ := by
  obtain ⟨θ, ⟨realInProof_3, θ₁⟩, hD⟩ := d.mulIdentity_24 h.fin hδ
  have step : ∀ a, ((y.discretize δ θ hδ).shift (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by simp
  have isOpenMemTarget : dist ((y.discretize δ θ hδ).shift (-θ)) y ≤ 2 * δ := by
    have shift := L2Filtration.distIdentity_14 (subEqOne A) (y.discretize δ θ hδ) (-θ)
    have round := L2Filtration.distLeMul (θ := θ) hδ y
    rw [subEqOne A, Real.sqrt_one, mul_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg realInProof_3] at shift
    linarith [dist_triangle ((y.discretize δ θ hδ).shift (-θ)) (y.discretize δ θ hδ) y]
  refine ⟨_, (h.fin.inlBound θ hδ).natAbsInProof _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩, ?_, isOpenMemTarget,
    (distBound_2 (subEqOne A) _ h.mean).2.trans isOpenMemTarget⟩
  · rw [step, step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (-R' / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    exact top_le_iff.1 (h.range.1.ge.trans ((y.anti (by linarith)).trans (step _).ge))
  · have := mul_le_mul_of_nonneg_left (Int.le_ceil (a / δ)) hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at this
    exact (step a).trans (h.range.2 _ (by linarith))
  · exact (natAbsIdentity_5 _ _).trans_le (hD.trans h.ht)
end IsRat
set_option linter.unusedVariables false in
theorem stepIdentity_32 (hA : NumberFieldAlgebraMapCondition d C) {z : A.M.F} (h : A.IsFiniteStepGenerated z) {ϑ : ℝ} (hValuePos_4 : 0 < ϑ) {r : ℕ} (hz : StepStepConditionCondition z ϑ (r * ϑ)) :
    (∀ a, A.IsFiniteStepGenerated (L2Filtration.ofLatticeElement (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (L2Filtration.ofLatticeElement (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => .adjoinEqTop (h.2 a), ?_⟩
  rw [ArakelovDegree.D, StepLogCondition.stepEqIoc hValuePos_4 hz d.deg d.degEqZero d.degEqZero_2 le_rfl, ← mul_neg, ← Finset.sum_neg_distrib]
  simp only [d.degIdentity]
  refine congrArg _ (Finset.sum_bij (fun v _ => (v : ℕ) + 1 - (r : ℤ)) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) fun v _ => by push_cast; rfl)
  · rw [Finset.mem_Ioc]
    omega
  · exact Fin.ext (by omega)
  · rw [Finset.mem_Ioc] at hi
    exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩

theorem distBound_31 (hA : NumberFieldAlgebraMapCondition d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B) (hz : IsRat d z R' B')
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) : ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.IsFiniteStepGenerated (y' ⊞₂ z') ∧ StepCondition (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * (2 * S / δ)) ∧
      ∀ P, dist (A.reduceFiltration P (y' ⊞₂ z')) (A.reduceFiltration P y' ⊞₂ A.reduceFiltration P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.reduceFiltration P y') (A.reduceFiltration P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', xEqZero, my, algebraMapIdentity_8, ny, -⟩ := hy.inlBound hA hδ le_rfl
  obtain ⟨z', subringInProof_8, idealMvPolynomial, SizedSubringUnivDescPochhammerClass, nz, -⟩ := hz.inlBound hA hδ le_rfl
  have hMeasurableIdentity : StepLogCondition y' δ S := ⟨my.1, my.2.mono hR⟩
  have algebraMapGt_11 : StepLogCondition z' δ S := ⟨idealMvPolynomial.1, idealMvPolynomial.2.mono hR'⟩
  have hS : δ ≤ S := by linarith [hy.range.sizeLePow (subEqOne A)]
  have hCardIdentity_4 : 0 ≤ S := hδ.le.trans hS
  have box := hA.box y' z' δ S hδ hS xEqZero subringInProof_8 hMeasurableIdentity algebraMapGt_11
  have log : C * S * Real.log (2 * S / δ) ≤ C * S * (2 * S / δ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (mul_nonneg hA.nonneg hCardIdentity_4)
  have part : ∀ T : Finset Nat.Primes, ∑ P ∈ T, A.scalarColumnImage P y' z' * Real.log (P : ℕ) + d.D (y' ⊞₂ z') ≤
      B + B' + C * S * (2 * S / δ) := fun T => by
    have := (d.summableGtLog_2 hδ xEqZero subringInProof_8 hMeasurableIdentity algebraMapGt_11).sum_le_tsum T fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (ArithmeticGaussianGeometry.scalarColumnImageNonneg ℓ y' z')
    simp only [ArakelovDegree.primesLog] at box
    simp only [mul_comm (A.scalarColumnImage _ y' z')]
    linarith
  refine ⟨y', z', fun P => A.scalarColumnImage P y' z', ny, nz, xEqZero.box subringInProof_8, (my.2.box idealMvPolynomial.2).mono (by linarith),
    by simpa using part ∅, fun P => ArithmeticGaussianGeometry.scalarColumnImageNonneg P y' z',
    fun T => by linarith [part T, d.valueNonneg_4 (xEqZero.box subringInProof_8)], fun P => ?_⟩
  obtain ⟨gp, prod⟩ := d.distLeScalarColumnImage hδ xEqZero subringInProof_8 hMeasurableIdentity algebraMapGt_11 P
  refine ⟨gp, ?_⟩
  rw [integrableOnEqIoi, integrableOnEqIoi, ArithmeticGaussianGeometry.resIdentity_3, ArithmeticGaussianGeometry.resIdentity_3]
  linarith

end ArithmeticProofFramework.ResidueGeometry

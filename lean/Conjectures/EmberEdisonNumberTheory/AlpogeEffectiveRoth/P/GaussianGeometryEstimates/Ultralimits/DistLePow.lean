module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.OnePointZMod
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.OnePointComm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.DistBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.L2FiltrationFlat

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (hM : M.mass = 1)
set_option linter.unusedSectionVars false

private theorem pairwiseNeEquivFin {a b : OnePoint K} (h : a ≠ b) :
    BinaryForms.toZeroMatrix a 0 0 * BinaryForms.toZeroMatrix b 0 1 ≠ BinaryForms.toZeroMatrix a 0 1 * BinaryForms.toZeroMatrix b 0 0 := by
  cases a <;> cases b <;> simp_all [BinaryForms.toZeroMatrix, eq_comm]
private def dataInProof {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z v) (ρ v)) : BinaryForms.Data M k where
  g v := BinaryForms.toZeroMatrix (N v)
  det v := by rw [BinaryForms.matrixEqOne_2]; exact one_ne_zero
  pairwise_point_ne _ _ h := pairwiseNeEquivFin (hN.ne h)
  z := z
  R := ρ
  int := hz
private theorem injectiveInProof_23 (D : BinaryForms.Data M k) {N : Fin k → OnePoint K}
    (hg : ∀ v, ∃ c : K, D.g v 0 = c • BinaryForms.toZeroMatrix (N v) 0) : Function.Injective N := fun v w e => by
  by_contra hvw
  obtain ⟨c, hc⟩ := hg v
  obtain ⟨c', hc'⟩ := hg w
  refine D.pairwise_point_ne hvw ?_
  simp only [hc, hc', e, Pi.smul_apply, smul_eq_mul]
  ring

set_option linter.unusedVariables false in
theorem supportMonomialDataEq (D : BinaryForms.Data M k) (N : Fin k → OnePoint K) (hg : ∀ v, ∃ c : K, D.g v 0 = c • BinaryForms.toZeroMatrix (N v) 0)
    {s : K × K} (hs : s ≠ 0) : supportMonomialData_3 hM N D.z s = (D.h hM).fiber s := by
  have ex : ∃ D' : BinaryForms.Data M k, (∀ v, D'.g v = BinaryForms.toZeroMatrix (N v)) ∧ D'.z = D.z :=
    ⟨dataInProof (injectiveInProof_23 D hg) D.int, fun _ => rfl, rfl⟩
  have statement_eq_proof_type := BinaryForms.natAbsIdentity_4 ex.choose D (.refl _) 0 (fun v => (ex.choose_spec.1 v).symm ▸ hg v)
    (fun v => by simp [ex.choose_spec.2, L2Filtration.natAbsEqX]) (by simp) s 1 one_ne_zero
  rw [supportMonomialData_3, dite_eq_left ex]
  simpa [L2Filtration.natAbsEqX] using statement_eq_proof_type.symm
theorem equivFinIdentity {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z v) (ρ v)) : ∃ D : BinaryForms.Data M k, (∀ v, D.g v = BinaryForms.toZeroMatrix (N v)) ∧ D.z = z ∧ D.R = ρ :=
  ⟨dataInProof hN hz, fun _ => rfl, rfl, rfl⟩
private theorem dataIdentity_3 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) : supportMonomialData_3 hM N z s = (dataInProof hN hz).saturatedFiltration.fiber s :=
  supportMonomialDataEq hM (dataInProof hN hz) N (fun _ => ⟨1, (one_smul _ _).symm⟩) hs
private theorem valueEqZero_123 (D : BinaryForms.Data M k) (hz : ∀ v, D.z v = 0) {s : K × K} (hs : s ≠ 0) : D.saturatedFiltration.fiber s = 0 := by
  let D₀ : BinaryForms.Data M 0 := ⟨Fin.elim0, (·.elim0), (·.elim0), Fin.elim0, Fin.elim0, (·.elim0)⟩
  have drop := BinaryForms.natAbsIdentity_4 D₀ D Function.Embedding.ofIsEmpty 0 (·.elim0) (·.elim0) (fun v _ => hz v) s 1 one_ne_zero
  simpa [BinaryForms.valueEqZero_127 D₀ s hs, L2Filtration.natAbsEqX] using drop
theorem distBound_75 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z z' : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, BinaryForms.IsIntegerStepWithin (z v) ρ) (hz' : ∀ v, ∃ ρ, BinaryForms.IsIntegerStepWithin (z' v) ρ) {s : K × K} (hs : s ≠ 0) :
    dist (supportMonomialData_3 hM N z s) (supportMonomialData_3 hM N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ RadialMetricAction.radius (supportMonomialData_3 hM N z s) ≤ ∑ v, RadialMetricAction.radius (z v) := by
  choose ρ hz using hz
  choose ρ' hz' using hz'
  rw [dataIdentity_3 hM hN hz hs, dataIdentity_3 hM hN hz' hs]
  refine ⟨BinaryForms.distBound_11 (dataInProof hN hz) (dataInProof hN hz') rfl s hs, ?_⟩
  have := BinaryForms.distBound_11 (dataInProof hN hz) (dataInProof hN fun _ => BinaryForms.IsIntegerStepWithin.aevalIff) rfl s hs
  rwa [valueEqZero_123 (dataInProof hN fun _ => BinaryForms.IsIntegerStepWithin.aevalIff) (fun _ => rfl) hs] at this
theorem dataIdentityHsEq {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, BinaryForms.IsIntegerStepWithin (z v) ρ) {s s' : K × K} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    RadialMetricAction.radius (supportMonomialData_3 hM N z s) = RadialMetricAction.radius (supportMonomialData_3 hM N z s') := by
  choose ρ hz using hz
  rw [dataIdentity_3 hM hN hz hs, dataIdentity_3 hM hN hz hs', ← sq_eq_sq₀ (valueNonneg _) (valueNonneg _),
    L2Filtration.powEqIntegral, L2Filtration.powEqIntegral, BinaryForms.SaturatedFiltration.stepHpEq _ hs hs']
theorem injectiveOnePoint : Function.Injective (onePoint_2 K) := fun v w h => by
  fin_cases v <;> fin_cases w <;> simp_all [onePoint_2]
theorem supportMonomialMatrix (ρ : ℕ) (x : M.F) : BinaryForms.IsIntegerStepWithin (matrixInProof_12 ρ x) ρ := by
  refine .lowLeRfl (fun a => ?_) (L2Filtration.lowIteEqLeft _ ρ)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -ρ ↔ a ≤ -ρ := by exact_mod_cast Int.ceil_le (z := -ρ)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ ρ ↔ a ≤ ρ := by exact_mod_cast Int.ceil_le (z := ρ)
  simp only [matrixInProof_12, L2Filtration.stepIdentity, NNReal.coe_natCast, low, high, L2Filtration.inlBoundEqStep, sub_zero, div_one, Int.ceil_intCast]

open Classical in
private theorem univIdentity_27 (N : Fin 3 → OnePoint K) : Finset.univ.image N = {N 0, N 1, N 2} := by
  ext v
  simp [Fin.exists_fin_succ, eq_comm]
open Classical in
private theorem coeffEqRange {N : Fin k → OnePoint K} (hN : Function.Injective N) (f : OnePoint K → ℝ) :
    ∑ v ∈ Finset.univ.image N, f v = ∑ v, f (N v) := Finset.sum_image hN.injOn

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
theorem evalIdentityEqSupportMonomial {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, BinaryForms.IsIntegerStepWithin (z v) ρ) (s : OnePoint K) : evalIdentity_7 p N z s = supportMonomialData_3 hM N z (BinaryForms.homogeneousCoords s) := by
  choose ρ hz using hz
  rw [dataIdentity_3 hM hN hz (BinaryForms.valueNeZero_4 s)]
  refine ResidueGeometry.singleLeSumZeroLeEq p _ _ s _ N (by simp) (fun v => ?_) fun v => (hN.extend_apply z 0 v).symm
  change BinaryForms.toZeroMatrix (N v) 0 0 * (BinaryForms.homogeneousCoords (N v)).1 + BinaryForms.toZeroMatrix (N v) 0 1 * (BinaryForms.homogeneousCoords (N v)).2 = 0
  cases N v <;> simp [BinaryForms.toZeroMatrix, BinaryForms.homogeneousCoords]
theorem distBound_22 {N : Fin k → OnePoint K} (hN : Function.Injective N) (z z' : Fin k → M.F) (s : OnePoint K) :
    dist (evalIdentity_7 p N z s) (evalIdentity_7 p N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ RadialMetricAction.radius (evalIdentity_7 p N z s) ≤ ∑ v, RadialMetricAction.radius (z v) :=
  ⟨(ResidueGeometry.distBound_8 p _ _ _ s).trans_eq (by simp only [coeffEqRange hN, hN.extend_apply]),
    (ResidueGeometry.sumBound_5 p _ _ s).trans_eq (by simp only [coeffEqRange hN, hN.extend_apply])⟩
set_option linter.unusedVariables false in
theorem evalIdentityIdentity_10 {N : Fin k → OnePoint K} (hN : Function.Injective N) (z : Fin k → M.F) (s s' : OnePoint K) :
    RadialMetricAction.radius (evalIdentity_7 p N z s) = RadialMetricAction.radius (evalIdentity_7 p N z s') := ResidueGeometry.sqEqSqValueNonnegEq p _ _ s s'
theorem evalIdentityOnePoint (x y z : M.F) : let h := evalIdentity_7 p (onePoint_2 K) ![x, y, z] (0 : K)
    RadialMetricAction.radius h ^ 2 ≤ RadialMetricAction.conePairing x h + RadialMetricAction.conePairing (y ⊞₂ z) h := by
  have inj := injectiveOnePoint (K := K)
  have main := powLeMatrix_8 p hM (onePoint_2 K 0) (onePoint_2 K 1) (onePoint_2 K 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (Function.extend (onePoint_2 K) ![x, y, z] 0)
  simp only [inj.extend_apply] at main
  rw [evalIdentity_7, univIdentity_27]
  exact main
omit hM in
theorem evalIdentityIdentity_7 (W : GaussianGeometry K) (g : subgroupEquiv) {N : Fin k → OnePoint K} (hN : Function.Injective N)
    (z : Fin k → W.M.F) (s : OnePoint K) : g • evalIdentity_7 p N z s = evalIdentity_7 p N (fun v => g • z v) s := by
  classical
  refine (ResidueGeometry.appRangeCondition p _ _ s (W.act.hom g) (W.rank_act g Unit)).symm.trans (ResidueGeometry.rangeConditionOnePointEq p _ _ _ s fun v hvImpl => ?_)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hvImpl
  rw [hN.extend_apply, hN.extend_apply]
  rfl

omit hM [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (W : GaussianGeometry K) {Γ Δ : Type}
theorem labEqPow (l : ℝ≥0) {Z : MixedSampleSpace → Γ} (h : Loc Z) : RadialMetricAction.radius (lab W l Z) ^ 2 = l ^ 2 * ResidueGeometry.H Z := by
  rw [← ResidueGeometry.radius_sq_entropyFiltration_eq_entropy (W := W) h, ← mul_pow, ← valuationIdentity_3]
  rfl
theorem matrixEqMul_26 (l l' : ℝ≥0) {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : ResidueGeometry.IsDeterminedBy Z' Z) :
    RadialMetricAction.conePairing (lab W l Z) (lab W l' Z') = l * l' * ResidueGeometry.H Z' := by
  rw [← ResidueGeometry.conePairing_eq_entropy_of_isDeterminedBy (W := W) h h', ← matrixIdentity_9]
  rfl
theorem distBound_73 (l : ℝ≥0) {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') : dist (lab W l Z) (lab W l Z') ≤
    l * (√(ResidueGeometry.H (ResidueGeometry.pairVariables Z Z') - ResidueGeometry.H Z') + √(ResidueGeometry.H (ResidueGeometry.pairVariables Z Z') - ResidueGeometry.H Z)) :=
  (RadialMetricAction.distIdentity l _ _).trans_le (mul_le_mul_of_nonneg_left (ResidueGeometry.dist_entropyFiltration_le_sqrt_condEntropy_add h h') l.coe_nonneg)
theorem labEqZIdentity (g : subgroupEquiv) (l : ℝ≥0) {Z : MixedSampleSpace → Γ} (h : Loc Z) : g • lab W l Z = lab W l (moveVar g Z) :=
  (W.subgroupEquivNatAbsEq g l _).trans (congrArg (l • ·) (ResidueGeometry.locIdentity g h))
private theorem labEqGaussianReal (l : ℝ≥0) {Z : MixedSampleSpace → Γ} (h : Loc Z) :
    (lab W l Z).rankMeasure = (ProbabilityTheory.gaussianReal 0 1).map fun z => l * √(ResidueGeometry.H Z) * z := by
  have law : (W.F (PartitionPath.F (Setoid.ker Z))).rankMeasure = _ := ResidueGeometry.rankMeasure_entropyFiltration_eq_gaussian h
  rw [lab, L2Filtration.mulIdentity_105, law, ProbabilityTheory.gaussianReal_map_const_mul,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_zero]
  congr 1
  ext
  simp [mul_pow, Real.sq_sqrt (ResidueGeometry.valueNonneg_20 Z), ResidueGeometry.valueNonneg_20 Z]
theorem distLePow_11 (l : ℝ≥0) {Z : MixedSampleSpace → Γ} (h : Loc Z) {ρ : ℕ} (hρ : 0 < ρ) :
    dist (lab W l Z) (matrixInProof_12 ρ (lab W l Z)) ≤ 2 + 2 * (l ^ 2 * ResidueGeometry.H Z) / ρ := by
  have tail := GaussianRealMgfTheory.distBound_41 (labEqGaussianReal W l h) (ρ := ρ) (Nat.cast_pos.2 hρ)
  have round := L2Filtration.distLeMul (θ := 0) one_pos (lab W l Z)
  have clip := (L2Filtration.lipschitzWithGtLam (ρ : ℝ≥0)).dist_le_mul (lab W l Z) ((lab W l Z).discretize 1 0 one_pos)
  rw [mul_pow, Real.sq_sqrt (ResidueGeometry.valueNonneg_20 Z), NNReal.coe_natCast] at tail
  rw [show ArithmeticProofFramework.totalRank (W.M.Sub Unit) = 1 from W.mass, Real.sqrt_one] at round
  rw [NNReal.coe_one, one_mul] at clip
  exact (dist_triangle _ ((lab W l Z).truncate ρ) _).trans ((add_le_add tail (clip.trans round)).trans (by linarith))

end ArithmeticProofFramework.Ultralimits

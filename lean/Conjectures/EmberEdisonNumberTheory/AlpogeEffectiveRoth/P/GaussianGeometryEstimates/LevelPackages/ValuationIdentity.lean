import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.DepLeLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.UnivDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelHZ
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.SumCongrMatrixBound

open scoped NNReal BigOperators
noncomputable section

set_option maxRecDepth 100000
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem distBound_95 (q : Nat.Primes) (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.pl q).integralIdentityIdentity _ _).1.trans ?_
  rw [L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.distIdentity, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2Filtration.distBound_2 (A.pl q).totalRank_eq_one y y') (Nat.cast_nonneg m)

private theorem distBound_99 (q : Nat.Primes) (g : subgroupEquiv) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ≤
      m * dist (g • y) y := by
  rw [← (A.placeEq q g _ y ((A.pl q).isUnitIffEval y)).1, A.toGaussianGeometry.subgroupEquivNatAbsEq]
  exact distBound_95 q m (g • y) y

private theorem logLePow_20 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have differentiableOnEqExp : Real.log (2 * R) ≤ 2 * R :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := by gcongr
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

omit [Fintype ι] [DecidableEq ι] in
private theorem addLePow_196 (h : K.AddBoundPowBoundLevelLamLevelData) : 1 + 1 ≤ K.Q ^ 59 := by
  have := h.powBoundInProof_56 (i := 0) (j := 59) (by norm_num)
  rw [pow_zero] at this
  omega

namespace ValuationCondition_4
variable {R : DepSubmoduleDisjointSpanDepData K dep τ} {q : Nat.Primes} {m : ℕ}

theorem locCastNonneg (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (hg : ValuationCondition_4 R q m) :
    R.UnivDepCondition q m := by
  have hloc : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hfam := (K.levelInProof_3 h (Z' := R.Z) 1 R.hElimGt (fun α => (depBound_10 h α).2)
    (cardBound_13 h hs).1).2.1
  have hc := addLePow_196 h
  have hy := (LevelLevelData.LevelCondition.distLevel h hfam R.depInProof_9 R.toPDet.2 (by norm_num) (by norm_num)
    hc).1
  have hd : dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (R.iffLinearIndependentSubmodule q m) ≤
      m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.levelLam + (K.logFinrank_3 60 + K.logFinrank_3 60 + 1)) := by
    refine (distBound_95 q m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [dist_comm]
    linarith [(abs_le.1 hy).2, levelLeLevelLam_4 h hs]
  have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
    rw [h.powIdentity_64 K.π (a := 15) (i := 5) (j := 20) rfl]
    have := h.powBoundInProof_37 (i := 0) (j := 5) (by norm_num)
    rw [pow_zero] at this
    exact div_le_div_of_nonneg_left h.arithmeticOrder.1.le (by norm_num) (by linarith)
  have e1 : (K.Q : ℝ) ^ 15 * (m * K.logFinrank_3 59) = m * K.logFinrank_3 44 := by
    rw [mul_left_comm, h.logFinrankIdentity (a := 15) (i := 44) rfl]
  have hQ2Impl := h.powBoundInProof_37 (i := 0) (j := 2) (by norm_num)
  have hLogIdentity_13 := h.logFinrankBound_2 (i := 0) (j := 44) (by norm_num)
  have relIndexInProof_2 := h.logFinrankBound_2 (i := 0) (j := 60) (by norm_num)
  rw [K.logFinrankEqLevelLam_2] at hLogIdentity_13 relIndexInProof_2
  have hunit : K.logFinrank_3 44 +
      2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.levelLam + (K.logFinrank_3 60 + K.logFinrank_3 60 + 1)) ≤
      2 * (K.Q : ℝ) ^ 2 * K.levelLam := by
    nlinarith [h.oneLeLevelLam]
  refine ((univDep_3 h hs hloc (div_nonneg h.arithmeticOrder.1.le (h.powStrictBound_3 20).le)
    (mul_nonneg hm (h.logFinrankPos 59).le) hg.step).isTranscendenceBasisInProof (R.iffLinearIndependentSubmodule q m)).mono hp ?_
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hunit hm]

theorem distLeLogFinrank (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ)
    (hg : ValuationCondition_4 R q m) (g : subgroupEquiv) (hoff : ExplicitBoundsCondition (submoduleInProof_91 g (R.Z ∘ Sum.inl)) (R.Z ∘
        Sum.inl) K.π) :
    dist (g • R.iffLinearIndependentSubmodule q m) (R.iffLinearIndependentSubmodule q m) ≤ m * (3 * K.logFinrank_3 60) := by
  have elimInProof_171 : LocMeasureCondition_4 (R.Z ∘ Sum.inl) (depInProof_35 K dep ∘ Sum.inl) 0 :=
    submoduleConditionLocMeasure.1 R.Z (depInProof_35 K dep) 0 R.hElimGt ⟨Sum.inl, Sum.inl_injective⟩
  have hfam := (K.levelInProof_3 h (Z' := R.Z ∘ Sum.inl) 1 elimInProof_171 (fun α => (depBound_10 h _).2)
    (cardBound_13 h hs).2.1).2.1
  have hc := addLePow_196 h
  have algebraMapInProof_147 := (R.inlDep.smul h g fun α => R.hElimGt.1 (Sum.inl α)).valEMembership h (i := 99) hoff
  have hy := (LevelLevelData.LevelCondition.distLevel h hfam algebraMapInProof_147 R.inlDep (by norm_num) (by norm_num) hc)
  have : dist (g • R.y₀) R.y₀ ≤ 3 * K.logFinrank_3 60 := by
    linarith [(abs_le.1 hy.1).2, hy.2.2.2.2, h.oneLeLogFinrank (i := 60) le_rfl]
  exact (distBound_99 q g m R.y₀).trans (mul_le_mul_of_nonneg_left this m.cast_nonneg)

theorem levelLevelCondition (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (hg : ValuationCondition_4 R q m) :
    LogDistCondition_2 K q (R.iffLinearIndependentSubmodule q m) := by
  have hfam := (K.levelInProof_3 h (Z' := R.Z) 1 R.hElimGt (fun α => (depBound_10 h α).2)
    (cardBound_13 h hs).1).2.1
  have hc := addLePow_196 h
  have hy := (LevelLevelData.LevelCondition.distLevel h hfam R.depInProof_9 R.depInProof_9 (by norm_num) (by norm_num)
    hc).2.2.1
  have hN : 0 ≤ radius R.y₀.shiftByNegFirstMoment := by
    rw [← GeometryPlace.distIdentity_5 (A.pl q)]
    exact dist_nonneg
  have hlu : m * Real.log (q : ℕ) ≤ K.levelInProof_2 := by linarith [hg.hi, h.powLeLog.1]
  have hLamIdentity_6 : K.logFinrank_3 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.levelLam / 2 * K.J := by
    have h1 := h.logFinrankBound_2 (i := 0) (j := 73) (by norm_num)
    have h2 := h.powBoundInProof_37 (i := 0) (j := 8) (by norm_num)
    rw [K.logFinrankEqLevelLam_2, pow_zero] at *
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.levelLamPos]) h.valuePos_3.le
  unfold LogDistCondition_2 DepSubmoduleDisjointSpanDepData.iffLinearIndependentSubmodule
  rw [GeometryPlace.distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3, NNReal.coe_natCast]
  calc Real.log (q : ℕ) * (m * radius R.y₀.shiftByNegFirstMoment) = (m * Real.log (q : ℕ)) * radius R.y₀.shiftByNegFirstMoment := by ring
    _ ≤ K.levelInProof_2 * (SubalgebraDifferentiableOnCondition.extIffInProof K.level (depInProof_32 K dep τ) 0 + K.logFinrank_3                                60) :=
        by
        gcongr
        · exact h.valuePos_36.le
        · linarith [(abs_le.1 hy).2]
    _ = K.levelInProof_2 * SubalgebraDifferentiableOnCondition.extIffInProof K.level (depInProof_32 K dep τ) 0 + K.logFinrank_3                                 73 *
        K.J := by
        rw [mul_add, K.logFinrankIdentity_2]
    _ ≤ (K.Q : ℝ) ^ 8 * K.levelLam * K.J := by
        linarith [levelLeLevelLam_2 h hs]

theorem valuationIdentity_5 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (hg : ValuationCondition_4 R q m) :
    DependsOnRenamingTheory.NumberFieldOrderReductionCondition K.level R.I (fun y => -PrimesStepTheory.logInProof_34 d q (R.iffLinearIndependentSubmodule q m) y)
      ((K.Q : ℝ) ^ 8 * K.levelLam * K.J) (K.logFinrank_3 60 * K.J) (K.J / (K.Q : ℝ) ^ 60) := by
  have hvol : (A.pl q).integralIdentity (R.iffLinearIndependentSubmodule q m) = 0 := ((A.pl q).integralIdentityIdentity _ 0).2.1
  refine ⟨fun y z hy hz => ?_, fun g y hg' hy => ?_, fun y hy => ?_⟩
  · have := (PrimesStepTheory.sumCongrMatrixBound.succBoxMem A d q (R.iffLinearIndependentSubmodule q m) hvol).2 K.level.rootAck y z
      K.level.dimCondition K.level.finrankFinrankPos_2.box
      K.level.hOneLeDimCondition hy.1 hz.1 hy.2.1 hz.2.1
    have := logLePow_20 K.level.finrankFinrankPos_2.nonneg K.level.hOneLeDimCondition
    linarith [h.powLeAdd]
  · obtain ⟨I', hdisj, hAevalIdentity_4⟩ := hg'
    have edgeInProof_6 : ExplicitBoundsCondition (submoduleInProof_91 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [show submoduleInProof_91 g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl from
        funext fun x => ResidueGeometry.Renaming.zIdentity_2 hAevalIdentity_4 hdisj.symm (R.dependsOnInl x)]
      exact (show ExplicitBoundsCondition (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 by simp [ExplicitBoundsCondition, ResidueGeometry.eventProbability]).trans
        h.arithmeticOrder.1.le
    have hd := hg.distLeLogFinrank h hs g edgeInProof_6
    have e1 := (PrimesStepTheory.sumCongrMatrixBound.evalIdentity_25 A d q g (g⁻¹ • R.iffLinearIndependentSubmodule q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (PrimesStepTheory.sumCongrMatrixBound.lipschitz A d q (g⁻¹ • R.iffLinearIndependentSubmodule q m) (R.iffLinearIndependentSubmodule q m)
      ((A.integralIdentityIdentity_3 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.iffLinearIndependentSubmodule q m) (R.iffLinearIndependentSubmodule q m) =
        dist (g • R.iffLinearIndependentSubmodule q m) (R.iffLinearIndependentSubmodule q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have hn : 0 ≤ radius y.shiftByNegFirstMoment := dist_nonneg
    have hMBound : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have := h.powBoundInProof_37 (i := 0) (j := 13) (by norm_num)
      have := h.powIdentity_81
      nlinarith [hg.hi, h.powLeLog.1, h.valuePos_36]
    have hstepImpl : Real.log ((q : ℕ) : ℝ) * (radius y.shiftByNegFirstMoment * dist (g⁻¹ • R.iffLinearIndependentSubmodule q m) (R.iffLinearIndependentSubmodule q m))
        ≤ K.logFinrank_3 60 * K.J * radius y.shiftByNegFirstMoment := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (radius y.shiftByNegFirstMoment * dist (g • R.iffLinearIndependentSubmodule q m) (R.iffLinearIndependentSubmodule q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (radius y.shiftByNegFirstMoment * (m * (3 * K.logFinrank_3 60))) := by gcongr
        _ = K.logFinrank_3 60 * radius y.shiftByNegFirstMoment * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.logFinrank_3 60 * radius y.shiftByNegFirstMoment * K.J := by
          gcongr
          exact mul_nonneg (h.logFinrankPos 60).le hn
        _ = K.logFinrank_3 60 * K.J * radius y.shiftByNegFirstMoment := by ring
    change -PrimesStepTheory.logInProof_34 d q (R.iffLinearIndependentSubmodule q m) y - K.logFinrank_3 60 * K.J * radius y.shiftByNegFirstMoment ≤
      -PrimesStepTheory.logInProof_34 d q (R.iffLinearIndependentSubmodule q m) (A.toGaussianGeometry.actFiltration g y)
    rw [e1]
    linarith [(abs_le.1 e2).2]
  · calc -PrimesStepTheory.logInProof_34 d q (R.iffLinearIndependentSubmodule q m) y
        ≤ Real.log ((q : ℕ) : ℝ) * dist (R.iffLinearIndependentSubmodule q m) L2Point.o * radius y.shiftByNegFirstMoment :=
          (PrimesStepTheory.sumCongrMatrixBound.lipschitz A d q _ _ hvol hvol).2.2.2.1 y hy.1
      _ ≤ (K.Q : ℝ) ^ 8 * K.levelLam * K.J * radius y.shiftByNegFirstMoment :=
          mul_le_mul_of_nonneg_right (hg.levelLevelCondition h hs) dist_nonneg

end ValuationCondition_4

end ExplicitBounds.PrimeLevels

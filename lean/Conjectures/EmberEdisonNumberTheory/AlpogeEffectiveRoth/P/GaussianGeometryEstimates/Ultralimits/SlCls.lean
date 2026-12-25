module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.Continuous

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

structure MetricSpaceMatrixSlData {X Y : Type*} [MetricSpaceZeroMulActionCombClass X] [MetricSpace Y] [RadialMetricAction Y] (ι : X → Y) : Prop where
  matrixInProof : ∀ x z, RadialMetricAction.conePairing (ι x) (ι z) = matrixInProof x z

namespace MetricSpaceMatrixSlData
variable {X Y : Type*} [MetricSpaceZeroMulActionCombClass X] [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] {ι : X → Y} (h : MetricSpaceMatrixSlData ι)
include h

omit [IsCompleteCAT0 Y] in
theorem powEqFinrank (x : X) : RadialMetricAction.radius (ι x) ^ 2 = MetricSpaceZeroMulActionCombClass.matrixInProof x x := by rw [← matrixEqPow, h.matrixInProof]

omit [IsCompleteCAT0 Y] in
theorem idealEqLog (x : X) : RadialMetricAction.radius (ι x) = idealEqLog x := by
  rw [← sq_eq_sq₀ (valueNonneg _) dist_nonneg, h.powEqFinrank, MetricSpaceZeroMulActionCombClass.powEqFinrank]

omit [IsCompleteCAT0 Y] in
theorem distIdentity_32 (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, integrableOnEqIoi, h.powEqFinrank, h.powEqFinrank, h.matrixInProof, MetricSpaceZeroMulActionCombClass.distEqSubmodule]

omit [IsCompleteCAT0 Y] in
theorem aevalIff : ι 0 = 0 := iffDistEqZeroDistIdentity.1 (by rw [h.idealEqLog, Ultralimits.idealEqLog, dist_self])

theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, integrableOnEqIoi, valuationIdentity_3, mul_pow, matrixIdentity_2, h.powEqFinrank,
    h.powEqFinrank, h.matrixInProof, MetricSpaceZeroMulActionCombClass.matrixIdentity_90, MetricSpaceZeroMulActionCombClass.matrixIdentity_9]
  ring

theorem box (x z : X) : ι (x ⊞ z) = ι x ⊞₂ ι z := by
  have e : RadialMetricAction.radius (ι x ⊞₂ ι z) ^ 2 = MetricSpaceZeroMulActionCombClass.matrixInProof (x ⊞ z) (x ⊞ z) := by
    rw [powEqMatrix, h.powEqFinrank, h.powEqFinrank, h.matrixInProof, MetricSpaceZeroMulActionCombClass.hMatrixIdentity]
  refine wIdentity ((sq_le_sq₀ (valueNonneg _) (valueNonneg _)).1 (by rw [e, h.powEqFinrank])) ?_
  rw [e, h.matrixInProof, h.matrixInProof, MetricSpaceZeroMulActionCombClass.hMatrixIdentity, MetricSpaceZeroMulActionCombClass.matrixIdentity (x ⊞ z), MetricSpaceZeroMulActionCombClass.matrixIdentity (x ⊞ z)]
  linarith [MetricSpaceZeroMulActionCombClass.hMatrixBound_8 x x z, MetricSpaceZeroMulActionCombClass.hMatrixBound_8 z x z, MetricSpaceZeroMulActionCombClass.matrixIdentity x z]
end MetricSpaceMatrixSlData

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {u : ℕ → ℕ} (P : S.d.UltrafilterLamPlaceClsData R.U u S.lam)

theorem distIdentity_111 {x z : S.filterInProof_6} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.InlCondition y x) (h' : S.InlCondition y' z)
    (sl : S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y) (sl' : S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c' y') : dist (P.cls y) (P.cls y') = dist x z := by
  have lim := P.tendstoGtDist_4 (max c c') y y' 1 (T2SpaceCeilNatCastTheory.lamInProof_33 sl (le_max_left _ _))
    (T2SpaceCeilNatCastTheory.lamInProof_33 sl' (le_max_right _ _))
  simp only [one_smul] at lim
  exact tendsto_nhds_unique lim (h.tendstoGtDist h')

theorem mvPolynomialEqAeval_6 : ∃ ι : S.X → L2Filtration P.𝔏, MetricSpaceMatrixSlData ι ∧ (∀ x, (ι x).shiftByNegFirstMoment = ι x) ∧
    ∀ (x : S.X) c y, S.InlCondition y x.1 → S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y → ι x = P.cls y := by
  have rep : ∀ x : (⋃ a, S.isBoundedAtImInftyGtModularForm a), ∃ y c, S.InlCondition y x.1.1 ∧ S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y := fun x => by
    obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := lamIdentity_18 x.2 x.2
    exact ⟨y, c, hy, sl⟩
  choose r c hr sl using rep
  have evalBoundInProof : LipschitzWith 1 fun x => P.cls (r x) := .mk_one fun x z =>
    (distIdentity_111 P (hr x) (hr z) (sl x) (sl z)).le
  have cont := (S.denseInProof_11.lipschitzWith_extend evalBoundInProof).continuous
  have val : ∀ (x : S.X) c y, S.InlCondition y x.1 → S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y →
      S.denseInProof_11.extend (fun x => P.cls (r x)) x = P.cls y := fun x c y h sl' => by
    have mem := xMembership_15 h sl'
    rw [S.denseInProof_11.extend_eq evalBoundInProof.continuous ⟨x, mem⟩, ← dist_eq_zero, distIdentity_111 P (hr _) h (sl _) sl', dist_self]
  refine ⟨_, ⟨fun x z => ?_⟩, fun x => ?_, val⟩
  · refine continuousExtOnEq_2 (f := fun p => RadialMetricAction.conePairing (S.denseInProof_11.extend _ p.1) (S.denseInProof_11.extend _ p.2))
      (g := fun p => matrixInProof p.1 p.2) (continuousGtMatrix.comp (cont.prodMap cont)) MetricSpaceZeroMulActionCombClass.continuousGtMatrix
      (fun x z c y y' h h' sl sl' => ?_) x z
    simp only [val x c y h sl, val z c y' h' sl']
    exact tendsto_nhds_unique (P.tendstoGtMatrix_4 c y y' sl sl') (h.tendstoGtLim h')
  · have mean : Continuous (L2Filtration.firstMoment : L2Filtration P.𝔏 → ℝ) :=
      (LipschitzWith.of_dist_le' (K := 1) fun a b => by
        rw [one_mul, Real.dist_eq, ← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, L2Filtration.distIdentity_12 P.v.totalRank_eq_one a b]
        exact le_add_of_nonneg_left (sq_nonneg _)).continuous
    have zero : (S.denseInProof_11.extend (fun x => P.cls (r x)) x).firstMoment = 0 := by
      refine continuousExtOnEq (mean.comp cont) (g := fun _ => 0) continuous_const (fun x c y h sl => ?_) x
      rw [Function.comp, val x c y h sl]
      exact tendsto_nhds_unique (P.tendstoGtLam_10 c y sl) h.1.mean.tendsto_div_nhds_zero
    rw [L2Filtration.shiftByNegFirstMoment, zero, neg_zero, L2Filtration.natAbsEqX]
end IndepCondition

end ArithmeticProofFramework.Ultralimits

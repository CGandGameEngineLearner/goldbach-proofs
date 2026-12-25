module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.LocalResolutionDataNeZero
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.DepSubalgebraEndDegreeDepData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.GrpOverStep

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

theorem ClosedSubmoduleSystem.continuousGtGrpOver (T : ClosedSubmoduleSystem) {𝔏 : Type} [CompleteRankLattice 𝔏] (hm : totalRank 𝔏 = 1) (grpOver : 𝔏 →o T.toSubmoduleSystem.Sub Unit)
    (pure : ∀ S, T.IsPure (grpOver S)) (hGrpOverIdentity_4 : ∀ S, T.localRank (grpOver S) = val S) :
    ∃ hMap_5 : L2Filtration 𝔏 → T.toLatticeSystem.X, Continuous hMap_5 ∧ ∀ y : L2Filtration 𝔏, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.scale (-β) (grpOver (y.step β))) (hMap_5 y).pt.1 :=
  ClosedSubmoduleSystem.ClosedMatrixIdentityGrpOverCmpData.continuousGtGrpOver ⟨hm, grpOver, pure, hGrpOverIdentity_4⟩

structure GeometryPlace (𝔏 : Type) [CompleteRankLattice 𝔏] where
  T : ClosedSubmoduleSystem
  totalRank_eq_one : totalRank 𝔏 = 1
  realize : 𝔏 →o T.toSubmoduleSystem.Sub Unit
  pure : ∀ S, T.IsPure (realize S)
  rank_realize : ∀ S, T.localRank (realize S) = val S
  B : Set T.toLatticeSystem.X
  closedConvex : IsClosedConvexNonempty B
  realizeFiltration : L2Filtration 𝔏 → T.toLatticeSystem.X
  realizeFiltration_mem : ∀ y, realizeFiltration y ∈ B
  continuous_realizeFiltration : Continuous realizeFiltration
  isLUB_realizeFiltration : ∀ y : L2Filtration 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.scale (-β) (realize (y.step β))) (realizeFiltration y).pt.1

namespace GeometryPlace
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)
def integralIdentity (n : v.T.toLatticeSystem.X) : ℝ := v.T.toLatticeSystem.logIndex n.pt.1
def isUnitIffEval (y : L2Filtration 𝔏) : v.T.toLatticeSystem.X := v.realizeFiltration y.shiftByNegFirstMoment
def b (y : L2Filtration 𝔏) (n : v.T.toLatticeSystem.X) : ℝ := limUnderAtTop (fun ξ : ℝ≥0 => v.isUnitIffEval (ξ • y)) n
def placeInProof_4 (T : ClosedSubmoduleSystem) (hm : totalRank 𝔏 = 1) (grpOver : 𝔏 →o T.toSubmoduleSystem.Sub Unit)
    (pure : ∀ S, T.IsPure (grpOver S)) (hGrpOverIdentity_4 : ∀ S, T.localRank (grpOver S) = val S) : GeometryPlace 𝔏 where
  T := T
  totalRank_eq_one := hm
  realize := grpOver
  pure := pure
  rank_realize := hGrpOverIdentity_4
  B := Set.univ
  closedConvex := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨L2Point.o, trivial⟩⟩
  realizeFiltration := (T.continuousGtGrpOver hm grpOver pure hGrpOverIdentity_4).choose
  realizeFiltration_mem _ := trivial
  continuous_realizeFiltration := (T.continuousGtGrpOver hm grpOver pure hGrpOverIdentity_4).choose_spec.1
  isLUB_realizeFiltration := (T.continuousGtGrpOver hm grpOver pure hGrpOverIdentity_4).choose_spec.2

open ClosedSubmoduleSystem.ClosedMatrixIdentityGrpOverCmpData
private def pre : v.T.ClosedMatrixIdentityGrpOverCmpData 𝔏 := ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩
private theorem preStep {y : L2Filtration 𝔏} (hy : (Set.range y.step).Finite) : v.pre.RangeStepCondition_3 y.step (v.realizeFiltration y).pt.1 :=
  v.isLUB_realizeFiltration y hy
private theorem extOnDenseRangeEq {Y : Type} [MetricSpace Y] {f g : L2Filtration 𝔏 → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : L2Filtration 𝔏, (Set.range y.step).Finite → f y = g y) (y : L2Filtration 𝔏) : f y = g y :=
  congrFun (hf.ext_on L2Filtration.denseRangeInProof hg h) y

theorem subIdentity_2 : v.realize ⊤ = v.T.o := v.pre.subIdentity_2
theorem subEqBot : v.realize ⊥ = ⊥ := v.pre.subEqBot
theorem lipschitzWithInProof_5 : LipschitzWith 1 v.realizeFiltration := by
  refine LipschitzWith.mk_one fun y y' => ?_
  have closed : IsClosed {p : L2Filtration 𝔏 × L2Filtration 𝔏 | dist (v.realizeFiltration p.1) (v.realizeFiltration p.2) ≤ dist p.1 p.2} :=
    isClosed_le ((v.continuous_realizeFiltration.comp continuous_fst).dist (v.continuous_realizeFiltration.comp continuous_snd)) continuous_dist
  refine closure_minimal (fun p hp => ?_) closed (L2Filtration.denseRangeInProof.prod L2Filtration.denseRangeInProof (y, y'))
  exact (v.preStep hp.1).filterLeDist (v.preStep hp.2) (L2Filtration.stepInProof_2 hp.1) (L2Filtration.stepInProof_2 hp.2)
theorem integralIdentityIdentity_8 (y : L2Filtration 𝔏) : v.integralIdentity (v.realizeFiltration y) = y.firstMoment :=
  extOnDenseRangeEq (L2Point.continuousIntegralIdentity.comp v.continuous_realizeFiltration) L2Filtration.continuousInProof_7 (fun _ hz =>
    ((v.preStep hz).integralIdentity (L2Filtration.stepInProof_2 hz)).trans (L2Filtration.stepInProof_2 hz).addEqRange.symm) y
theorem natAbsIdentity_10 (y : L2Filtration 𝔏) (c : ℝ) : (v.realizeFiltration (y.shift c)).pt.1 = v.T.scale (-c) (v.realizeFiltration y).pt.1 := by
  have iso : Isometry (L2Point.shift c : v.T.toLatticeSystem.X → _) := Isometry.of_dist_eq (L2Point.distIdentity_67 c)
  have e : v.realizeFiltration (y.shift c) = (v.realizeFiltration y).shift c := by
    refine extOnDenseRangeEq (v.continuous_realizeFiltration.comp (L2Filtration.isometryGtNatAbs c).continuous) (iso.continuous.comp v.continuous_realizeFiltration)
      (fun z hz => fEqG_11 ?_) y
    exact ((v.preStep (L2Filtration.rangeNatAbs hz c)).unique ((v.preStep hz).finrankEqSubmodule (L2Filtration.stepInProof_2 hz) c)).trans
      (shiftIdentity_7 c _).symm
  rw [e, L2Point.shiftIdentity_2, shiftIdentity_7]
theorem negNegPreStepEq (y : L2Filtration 𝔏) : (v.isUnitIffEval y).pt.1 = v.T.scale y.firstMoment (v.realizeFiltration y).pt.1 := by
  rw [isUnitIffEval, L2Filtration.shiftByNegFirstMoment, natAbsIdentity_10, neg_neg]
private theorem preStepRangeStepEq : v.realizeFiltration 0 = L2Point.o :=
  fEqG_11 (((v.preStep L2Filtration.rangeStep_2).unique stepInProof_7).trans shiftNegNegEq.symm)
theorem integralIdentityEq : v.isUnitIffEval 0 = L2Point.o := by rw [isUnitIffEval, L2Filtration.valueEqZero_42, preStepRangeStepEq]
theorem integralIdentityMem (y : L2Filtration 𝔏) : v.isUnitIffEval y ∈ v.B := v.realizeFiltration_mem _
theorem integralIdentityEqZero : v.integralIdentity L2Point.o = 0 := v.T.toLatticeSystem.integralIdentityEqZero Unit

private theorem distIdentity_113 (y : L2Filtration 𝔏) : dist (v.realizeFiltration y) L2Point.o = radius y :=
  extOnDenseRangeEq (v.continuous_realizeFiltration.dist continuous_const) (continuous_id.dist continuous_const)
    (fun _ hz => (v.preStep hz).distIdentity_84 (L2Filtration.stepInProof_2 hz)) y
private theorem leAntisymmLipschitzWithGe (y : L2Filtration 𝔏) : DistLimUnderCondition (fun ξ : ℝ≥0 => v.realizeFiltration (ξ • y)) (radius y) := fun s t => by
  refine le_antisymm ((v.lipschitzWithInProof_5.dist_le_mul _ _).trans_eq ?_) ?_
  · rw [NNReal.coe_one, one_mul, mulCommMatrixGe y s t]
  · have := abs_dist_sub_le (v.realizeFiltration (s • y)) (v.realizeFiltration (t • y)) L2Point.o
    rwa [distIdentity_113, distIdentity_113, valuationIdentity_3, valuationIdentity_3, ← sub_mul, abs_mul, abs_of_nonneg (valueNonneg y),
      mul_comm] at this
private theorem placeEq (ξ : ℝ≥0) (y : L2Filtration 𝔏) : v.isUnitIffEval (ξ • y) = v.realizeFiltration (ξ • y.shiftByNegFirstMoment) := by rw [isUnitIffEval, L2Filtration.eqOrNeFieldSimpEq]
private theorem placeEqGe (y : L2Filtration 𝔏) : DistLimUnderCondition (fun ξ : ℝ≥0 => v.isUnitIffEval (ξ • y)) (radius y.shiftByNegFirstMoment) := by
  simp only [placeEq]
  exact v.leAntisymmLipschitzWithGe y.shiftByNegFirstMoment
private theorem placeGe (y : L2Filtration 𝔏) : v.isUnitIffEval ((0 : ℝ≥0) • y) = L2Point.o := by rw [RadialMetricAction.valueEqZero_3, integralIdentityEq]

theorem grpOverIdentity_2 (y : L2Filtration 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.integralIdentity n = 0) :
    v.b y n = ∫ β, v.T.limUnderAtTop_2 (v.realize (y.step β)) n.pt.1 := by
  have hy' : (Set.range y.shiftByNegFirstMoment.step).Finite := L2Filtration.rangeNatAbs hy _
  rw [b, integralIdentity_14 (P := v.pre) hy' (fun ξ => ?_) (v.placeEqGe y) (v.placeGe y),
    ← integral_sub_right_eq_self (fun β => v.T.limUnderAtTop_2 (v.realize (y.step β)) n.pt.1) (-y.firstMoment)]
  · refine integral_congr_ae (.of_forall fun β => ?_)
    rw [grpOverStep, show v.T.toLatticeSystem.logIndex n.pt.1 = 0 from h0, ite_self, sub_zero]
    rfl
  · rw [placeEq]
    exact v.preStep (L2Filtration.rangeStep_3 hy' ξ)
theorem integralIdentityIdentity (y y' : L2Filtration 𝔏) : dist (v.isUnitIffEval y) (v.isUnitIffEval y') ≤ dist y.shiftByNegFirstMoment y'.shiftByNegFirstMoment ∧ v.integralIdentity (v.isUnitIffEval y) = 0 ∧
    DistLimUnderCondition (fun ξ : ℝ≥0 => v.isUnitIffEval (ξ • y)) (radius y.shiftByNegFirstMoment) ∧ v.isUnitIffEval ((0 : ℝ≥0) • y) = L2Point.o ∧
    ∀ n n', v.integralIdentity n = 0 → v.integralIdentity n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.shiftByNegFirstMoment y'.shiftByNegFirstMoment * dist n n' := by
  refine ⟨by simpa [isUnitIffEval] using v.lipschitzWithInProof_5.dist_le_mul y.shiftByNegFirstMoment y'.shiftByNegFirstMoment, by rw [isUnitIffEval, integralIdentityIdentity_8, L2Filtration.valueEqZero_13 v.totalRank_eq_one],
    v.placeEqGe y, v.placeGe y, fun n n' _ _ => ?_⟩
  refine (v.placeEqGe y).subLeDist_24 (v.placeEqGe y') (fun t => ?_) n n'
  refine (v.lipschitzWithInProof_5.dist_le_mul _ _).trans_eq ?_
  rw [L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.distIdentity, NNReal.coe_one, one_mul, mul_comm]
theorem valueEqZero_16 (y : L2Filtration 𝔏) : v.b y L2Point.o = 0 := by
  rw [← v.placeGe y]
  exact lamEqZero fun ξ : ℝ≥0 => v.isUnitIffEval (ξ • y)
theorem natAbsEqMul (ξ : ℝ≥0) (c : ℝ) (y : L2Filtration 𝔏) (n) : v.b ((ξ • y).shift c) n = ξ * v.b y n := by
  have e : (fun t : ℝ≥0 => v.isUnitIffEval (t • (ξ • y).shift c)) = fun t : ℝ≥0 => v.isUnitIffEval ((t * ξ) • y) := funext fun t => by
    rw [v.placeEq t, v.placeEq (t * ξ), L2Filtration.natAbsIdentity_6 v.totalRank_eq_one, L2Filtration.eqOrNeFieldSimpEq ξ, mul_smul t ξ]
  rw [b, e]
  exact (v.placeEqGe y).mulIdentity_315 ξ n
theorem distSubZero (y : L2Filtration 𝔏) : IsGeodesicallyConcave (v.b y) := fun n n' t ht => by
  simp only [b]
  exact distProj (v.placeEqGe y) n n' t ht
theorem distBound_13 (y : L2Filtration 𝔏) (n) : |v.b y n| ≤ radius y.shiftByNegFirstMoment * dist n L2Point.o := by
  have := (v.placeEqGe y).subLeDist_11 n L2Point.o
  rwa [show limUnderAtTop (fun ξ : ℝ≥0 => v.isUnitIffEval (ξ • y)) L2Point.o = 0 from v.valueEqZero_16 y, sub_zero] at this
theorem distIdentity_5 (y : L2Filtration 𝔏) : dist (v.isUnitIffEval y) L2Point.o = radius y.shiftByNegFirstMoment := v.distIdentity_113 y.shiftByNegFirstMoment
theorem integralIdentityIdentity_5 : IsClosedConvexNonempty {n ∈ v.B | v.integralIdentity n = 0} :=
  v.closedConvex.aevalIdentity_24 (L2Point.integralIdentityIdentity_5 ⟨L2Point.o, v.integralIdentityEqZero⟩) ⟨v.isUnitIffEval 0, v.integralIdentityMem 0, v.integralIdentityEq ▸ v.integralIdentityEqZero⟩
theorem matrixEqDist (y z : L2Filtration 𝔏) : conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment ≤ v.b y (v.isUnitIffEval z) ∧ ∀ n, v.integralIdentity n = 0 →
    dist n (v.isUnitIffEval y) ^ 2 ≤ dist n L2Point.o ^ 2 + radius y.shiftByNegFirstMoment ^ 2 - 2 * v.b y n := by
  constructor
  · rw [← tendstoLimUnderEqGe]
    refine le_of_tendsto_of_tendsto' ((mulCommMatrixGe y.shiftByNegFirstMoment).tendstoDist z.shiftByNegFirstMoment) ((v.placeEqGe y).tendstoDist (v.isUnitIffEval z))
      fun t => ?_
    have short : dist (v.isUnitIffEval z) (v.isUnitIffEval (t • y)) ≤ dist z.shiftByNegFirstMoment (t • y.shiftByNegFirstMoment) := L2Filtration.eqOrNeFieldSimpEq t y ▸ (v.integralIdentityIdentity z (t • y)).1
    rw [distInProof_2, distInProof_2, (mulCommMatrixGe y.shiftByNegFirstMoment).distIdentity_46, (v.placeEqGe y).distIdentity_46]
    gcongr
  · intro n _
    have := (v.placeEqGe y).distBound_127 n
    rwa [one_smul, placeGe] at this
theorem continuousPlaceEq (g : v.T.toLatticeSystem.X → v.T.toLatticeSystem.X) (hg : Isometry g) (γ : L2Filtration 𝔏 → L2Filtration 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.shiftByNegFirstMoment = (γ y).shiftByNegFirstMoment)
    (h : ∀ y, (Set.range y.step).Finite → v.realizeFiltration (γ y) = g (v.realizeFiltration y)) (y : L2Filtration 𝔏) (n) :
    v.isUnitIffEval (γ y) = g (v.isUnitIffEval y) ∧ v.b (γ y) (g n) = v.b y n := by
  have prodEqVolume : ∀ z, v.isUnitIffEval (γ z) = g (v.isUnitIffEval z) := fun z => by
    rw [isUnitIffEval, ← hc]
    exact extOnDenseRangeEq (v.continuous_realizeFiltration.comp hγ) (hg.continuous.comp v.continuous_realizeFiltration) h z.shiftByNegFirstMoment
  refine ⟨prodEqVolume y, ?_⟩
  simp only [b, ← hs, prodEqVolume]
  exact distEqGt hg _ n
end GeometryPlace

end ArithmeticProofFramework

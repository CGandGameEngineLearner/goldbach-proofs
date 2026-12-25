module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.LubDir
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {A B n : T.Sub Unit}

theorem relDistinct_21 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin A hA).1, (T.fin B hB).2⟩) (T.relBound_2 A _ B)

theorem aEqB_25 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (hvImpl : T.toLatticeSystem.logIndex B ≤ T.toLatticeSystem.logIndex A) : A = B := by
  have le : (⟨A, hA⟩ : T.L Unit) ≤ ⟨B, hB⟩ := h
  exact congrArg Subtype.val (le.eq_or_lt.resolve_right fun lt => (T.strictMonoGtIntegralIdentity Unit lt).not_ge hvImpl)

theorem aLeB_3 (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) : A ≤ B := by
  refine T.strict ((ENNReal.toReal_eq_zero_iff _).1 ?_ |>.resolve_right hfin)
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε) ENNReal.toReal_nonneg

theorem relIdentity_78 (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) : (T.rel (T.scale (-ε) n) n).toReal = ε := by
  have hC := T.L_le_C _ hn
  have le : n ≤ T.scale (-ε) n := (sIdentity hC).ge.trans (subAddCancelSubNonnegLe (by linarith) hC)
  have := comapDistinctEqIntegralIdentity (hSTendstoMem (-ε) hn) hn
  rw [comapDistinct, T.rel_eq_zero_of_le le, integralIdentityIdentity_6 _ hn] at this
  simpa using this

theorem aLeN (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.scale (-ε) n) : A ≤ n := by
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.scale (-ε) n) n := fun ε hε =>
    (T.relBound_2 A _ n).trans (by rw [T.rel_eq_zero_of_le (h ε hε), zero_add])
  have fin := fun ε => relDistinct_21 (hSTendstoMem (-ε) hn) hn
  exact aLeB_3 (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε =>
    (ENNReal.toReal_mono (fin ε) (key ε hε)).trans (relIdentity_78 hn hε.le).le

theorem BoundedDegreeImpl.finrankEqSubmodule {φ : ℝ} (h : T.BoundedDegreeImpl n φ) (hn : n ∈ T.C Unit) (t : ℝ) : T.BoundedDegreeImpl (T.scale t n) (φ + |t|) := by
  have ho := fun s => T.scale_mem_C s _ (lubMem (T := T))
  constructor
  · refine (subAddCancelSubNonnegLe (show t + φ ≤ _ by linarith [le_abs_self t]) lubMem).trans ?_
    rw [singleEqMul _ _ lubMem]
    exact (monotoneInProof t (ho _) hn).2 h.1
  · refine le_trans ?_ (subAddCancelSubNonnegLe (show _ ≤ t + -φ by linarith [neg_abs_le t]) lubMem)
    rw [singleEqMul _ _ lubMem]
    exact (monotoneInProof t hn (ho _)).2 h.2
end ClosedSubmoduleSystem

namespace GeometryPlace
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) {y : L2Filtration 𝔏} {R φ δ : ℝ}

theorem grpOverBound_3 (hy : y.LowStepFtopData R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.scale (-β) (v.realize (y.step β)) ≤ n) : (v.realizeFiltration y).pt.1 ≤ n := by
  refine ClosedSubmoduleSystem.aLeB_3 (ClosedSubmoduleSystem.relDistinct_21 (v.realizeFiltration y).pt.2 hn) fun δ hδ => ?_
  have le : (v.realizeFiltration (y.discretize δ 0 hδ)).pt.1 ≤ n := by
    refine (v.isLUB_realizeFiltration _ (hy.rangeInlBound_2 hδ)).2 ?_
    rintro _ ⟨β, rfl⟩
    exact ((ClosedSubmoduleSystem.monotoneInProof _ (v.pure _).1 (v.pure _).1).2 (v.realize.mono (L2Filtration.stepBoundInProof_7 y hδ β))).trans (h β)
  have h₁ : v.T.rel (v.realizeFiltration y).pt.1 n ≤ v.T.rel (v.realizeFiltration y).pt.1 (v.realizeFiltration (y.discretize δ 0 hδ)).pt.1 :=
    (v.T.relBound_2 _ _ n).trans (by rw [v.T.rel_eq_zero_of_le le, add_zero])
  have h₂ := v.lipschitzWithInProof_5.dist_le_mul y (y.discretize δ 0 hδ)
  have h₃ := L2Filtration.distLeMul (θ := 0) hδ y
  rw [v.totalRank_eq_one, Real.sqrt_one, mul_one] at h₃
  rw [NNReal.coe_one, one_mul] at h₂
  exact (ENNReal.toReal_mono (ClosedSubmoduleSystem.relDistinct_21 (v.realizeFiltration y).pt.2 (v.realizeFiltration _).pt.2) h₁).trans
    ((ClosedSubmoduleSystem.relLeDist_2 _ _).trans (h₂.trans h₃))

theorem distSubSelf (y y' : L2Filtration 𝔏) {n} (h0 : v.integralIdentity n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n L2Point.o := by
  have h := (v.integralIdentityIdentity y y').2.2.2.2 n L2Point.o h0 v.integralIdentityEqZero
  rw [v.valueEqZero_16, v.valueEqZero_16, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (L2Filtration.distBound_103 v.totalRank_eq_one y y') dist_nonneg)

theorem distH0 (y : L2Filtration 𝔏) {n n'} (h0 : v.integralIdentity n = 0) (h0Impl : v.integralIdentity n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * radius y * dist n n' := by
  have zero : ∀ n, v.b 0 n = 0 := fun n => by simpa using v.natAbsEqMul 0 0 0 n
  have h := (v.integralIdentityIdentity y 0).2.2.2.2 n n' h0 h0Impl
  rw [zero, zero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (L2Filtration.distBound_103 v.totalRank_eq_one y 0) dist_nonneg)

theorem grpOverEqZero_3 (n : v.T.toLatticeSystem.X) : v.T.limUnderAtTop_2 (v.realize ⊥) n.pt.1 = 0 := by
  rw [v.subEqBot, ClosedSubmoduleSystem.subEqZero_2 n.pt.2]

theorem grpOverEqZero_4 {n : v.T.toLatticeSystem.X} (h0 : v.integralIdentity n = 0) : v.T.limUnderAtTop_2 (v.realize ⊤) n.pt.1 = 0 := by
  have := ClosedSubmoduleSystem.cardIdentity_6 (ι := Unit) n.pt.2
  rw [ClosedSubmoduleSystem.nIdentity] at this
  rw [v.subIdentity_2, this]
  exact mul_eq_zero_of_right _ h0

theorem grpOverClosed {n : v.T.toLatticeSystem.X} (hb : v.T.BoundedDegreeImpl n.pt.1 φ) {S S' : 𝔏} (h : S ≤ S') :
    |v.T.limUnderAtTop_2 (v.realize S') n.pt.1 - v.T.limUnderAtTop_2 (v.realize S) n.pt.1| ≤ φ * (val S' - val S) := by
  rw [← v.rank_realize, ← v.rank_realize]
  exact ClosedSubmoduleSystem.subLeMul_2 (v.pure S) (v.pure S') (v.realize.mono h) n.pt.2 hb

theorem iocGrpOver (hy : y.LowStepFtopData R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toLatticeSystem.X} (h0 : v.integralIdentity n = 0)
    (hb : v.T.BoundedDegreeImpl n.pt.1 φ) {C : ℤ → 𝔏} (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i)
    (high : ∀ i : ℤ, C i ≤ y.step (i * δ)) {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limUnderAtTop_2 (v.realize (C i)) n.pt.1| ≤
      δ * (2 * dist n L2Point.o + φ) := by
  have h₁ := v.distSubSelf y (y.discretize δ 0 hδ) h0
  have h₂ := L2Filtration.distLeMul (θ := 0) hδ y
  rw [v.totalRank_eq_one, Real.sqrt_one, mul_one] at h₂
  rw [v.grpOverIdentity_2 _ (hy.rangeInlBound_2 hδ) n h0, hy.inlBoundEqIoc hδ (fun S => v.T.limUnderAtTop_2 (v.realize S) n.pt.1)
    (v.grpOverEqZero_3 n) (v.grpOverEqZero_4 h0) hK] at h₁
  have h₃ : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limUnderAtTop_2 (v.realize (y.step (i * δ))) n.pt.1 -
      ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limUnderAtTop_2 (v.realize (C i)) n.pt.1| ≤ φ := by
    have rangeEqSub := iocEqAdd (fun i => val (y.step (i * δ))) (-K) (2 * K)
    rw [show -(K : ℤ) + (2 * K : ℕ) = K by push_cast; ring] at rangeEqSub
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, φ * (val (y.step (i * δ)) - val (y.step ((i + 1 : ℤ) * δ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
            (v.grpOverClosed hb (high i)).trans <|
              mul_le_mul_of_nonneg_left (sub_le_sub_left (RealValuedLattice.strictMonotoneLe (low i)) _) hφ
      _ ≤ φ := by
          rw [← Finset.mul_sum, rangeEqSub]
          refine mul_le_of_le_one_right hφ ?_
          linarith [CompleteRankLattice.leTopOrdNonnegLe (y.step ((-K + 1 : ℤ) * δ)), CompleteRankLattice.padicValRatNonneg (y.step ((K + 1 : ℤ) * δ)),
            v.totalRank_eq_one]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hδ.le
  rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, mul_sub] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := n) (y := L2Point.o))
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₄).trans ?_)
  linarith
end GeometryPlace

end ArithmeticProofFramework

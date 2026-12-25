module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.CmpPure
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.HstTendstoCoeAtTop
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.DistEqShift

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 L2Filtration
namespace ClosedSubmoduleSystem
namespace ClosedMatrixIdentityGrpOverCmpData
variable {T : ClosedSubmoduleSystem}

theorem integralIdentityIdentity_34 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) :
    T.toLatticeSystem.logIndex (A ⊔ B) + T.toLatticeSystem.logIndex (A ⊓ B) = T.toLatticeSystem.logIndex A + T.toLatticeSystem.logIndex B :=
  LatticeSystem.addIdentity_78 (N := T.toLatticeSystem) ⟨A, hA⟩ ⟨B, hB⟩

theorem integralIdentityLeDist (F G : T.toLatticeSystem.X) : |T.toLatticeSystem.logIndex F.pt.1 - T.toLatticeSystem.logIndex G.pt.1| ≤ dist F G := by
  have h := (RealValuedLattice.subBound F.pt G.pt).trans (L2Point.rankBound F G)
  rwa [rankEqOne_2, Real.sqrt_one, one_mul] at h

theorem distCardUnit {S : T.Sub Unit} (hS : T.IsPure S) (F G : T.toLatticeSystem.X) :
    |T.limUnderAtTop_2 S F.pt.1 - T.limUnderAtTop_2 S G.pt.1| ≤ dist F G := by
  have h₁ := subLeCard_3 hS F.pt.2 G.pt.2
  have h₂ := subLeCard_3 hS G.pt.2 F.pt.2
  have h₃ := relLeDist_2 F G
  have h₄ := relLeDist_2 G F
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [dist_comm] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem integralIdentityIdentity_10 {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.limUnderAtTop_2 T.o n = T.toLatticeSystem.logIndex n := by
  simpa [nIdentity] using cardIdentity_6 (ι := Unit) hn

theorem boundedDegree_80 {φ : ℝ} (hφ : 0 ≤ φ) : T.BoundedDegreeImpl T.o φ :=
  ⟨T.scale_le φ hφ _ lubMem, (sIdentity lubMem).ge.trans (subAddCancelSubNonnegLe (neg_nonpos.2 hφ) lubMem)⟩

theorem pureSubNonnegEq {S : T.Sub Unit} (hS : T.IsPure S) {φ M : ℝ} (h : φ ≤ M) :
    T.scale (-M) S ⊓ T.scale (-φ) T.o = T.scale (-φ) S := by
  have pure := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [nIdentity] at pure
  rw [show -φ = -M + (M - φ) by ring, singleEqMul _ _ lubMem, singleEqMul _ _ hS.1,
    ← infMemHSEq _ hS.1 (T.scale_mem_C _ _ lubMem), pure]

private theorem integralIdentityIdentity_28 {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.IsPure S) (hG : G ∈ T.L Unit) (hn : n ∈ T.L Unit)
    (hb : T.BoundedDegreeImpl n φ) (hM : φ ≤ M) (low : T.scale (-φ) S ≤ G) (high : G ≤ T.scale (-M) S ⊔ T.scale φ T.o) :
    T.toLatticeSystem.logIndex (n ⊓ G) = T.limUnderAtTop_2 S n + (T.toLatticeSystem.logIndex (G ⊓ T.scale φ T.o) - T.toLatticeSystem.logIndex (T.scale φ T.o) +
      T.toLatticeSystem.logIndex (T.scale (-φ) S ⊔ T.scale φ T.o) - φ * T.localRank S) := by
  have hE : T.scale φ T.o ∈ T.L Unit := hSTendstoMem φ nIdentityMem
  have hW : T.scale (-φ) S ⊔ T.scale φ T.o ∈ T.L Unit := by
    simpa only [nIdentity] using T.sup_scale_mem_L φ _ (T.scale_mem_C (-φ) S hS.1)
  have meet : n ⊓ G ⊔ T.scale φ T.o = n ⊓ (T.scale (-φ) S ⊔ T.scale φ T.o) := by
    rw [inf_sup_assoc_of_le _ hb.1]
    refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left n (sup_le_sup_right low _))
    calc n ⊓ (G ⊔ T.scale φ T.o) ≤ T.scale (-φ) T.o ⊓ (T.scale (-M) S ⊔ T.scale φ T.o) :=
          inf_le_inf hb.2 (sup_le high le_sup_right)
      _ = T.scale (-φ) S ⊔ T.scale φ T.o := by
          rw [← inf_sup_assoc_of_le _ (hb.1.trans hb.2), inf_comm, pureSubNonnegEq hS hM]
  have h₁ := integralIdentityIdentity_34 ((T.L Unit).inf_mem hn hG) hE
  have h₂ := integralIdentityIdentity_34 hn hW
  have h₃ := (comapDistinctEqIntegralIdentity_2 hS hn φ).2
  rw [← comapDistinctIdentity hS hn hb.2, nIdentity] at h₃
  rw [meet, inf_right_comm, inf_eq_right.2 hb.1, inf_comm _ G] at h₁
  rw [← sup_assoc, sup_right_comm, sup_eq_left.2 hb.1] at h₂
  linarith

variable {𝔏 : Type} [CompleteRankLattice 𝔏] {P : T.ClosedMatrixIdentityGrpOverCmpData 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem RangeStepCondition_3.integralIdentityEqGrpOver (h : P.RangeStepCondition_3 s G) (hs : AntiAntitoneLowAntiData s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.BoundedDegreeImpl n φ) (e : s (-φ) = s φ) :
    T.toLatticeSystem.logIndex (n ⊓ G) - T.toLatticeSystem.logIndex (T.o ⊓ G) = T.limUnderAtTop_2 (P.grpOver (s φ)) n := by
  obtain ⟨R, hR, -, top⟩ := hs.filterLePow
  have high : G ≤ T.scale (-(R + φ)) (P.grpOver (s φ)) ⊔ T.scale φ T.o := h.xLeY fun β => by
    rcases le_total β (-φ) with h₁ | h₁
    · exact (((monotoneInProof _ (P.mvPolynomialNeIsHomogeneous _) lubMem).2 (P.subIdentityMonoLe _)).trans
        (subAddCancelSubNonnegLe (by linarith) lubMem)).trans le_sup_right
    rcases le_total β R with h₂ | h₂
    · exact (((monotoneInProof _ (P.mvPolynomialNeIsHomogeneous _) (P.mvPolynomialNeIsHomogeneous _)).2 (P.grpOver.monotone (e ▸ hs.anti h₁))).trans
        (subAddCancelSubNonnegLe (by linarith) (P.mvPolynomialNeIsHomogeneous _))).trans le_sup_left
    · rw [top β h₂, P.subEqBot, subEqBot_4]
      exact bot_le
  have hM : φ ≤ R + φ := le_add_of_nonneg_left hR
  rw [integralIdentityIdentity_28 (P.pure _) (h.appMembership hs) hn hb hM (h.le φ) high,
    integralIdentityIdentity_28 (P.pure _) (h.appMembership hs) nIdentityMem (boundedDegree_80 hφ) hM (h.le φ) high, valueEqZero_163 (P.pure _)]
  ring

variable (P) in
def grpOverStep (y : L2Filtration 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.limUnderAtTop_2 (P.grpOver (y.step β)) n - if β < 0 then T.toLatticeSystem.logIndex n else 0

theorem valueEqZero_557 {y : L2Filtration 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.grpOverStep y n β = 0 := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [grpOverStep, h₂, P.subIdentity_2, integralIdentityIdentity_10 hn, ite_eq_left h₁, sub_self]
  · rw [grpOverStep, h₂, P.subEqBot, subEqZero_2 hn, ite_eq_right h₁.not_gt, sub_self]

private def stepInProof_9 (F : T.toLatticeSystem.X) (n : T.Sub Unit) (ξ : ℝ≥0) (a : ℝ) : ℝ :=
  T.toLatticeSystem.logIndex (n ⊓ T.scale (ξ * a) F.pt.1) - T.toLatticeSystem.logIndex (T.o ⊓ T.scale (ξ * a) F.pt.1) -
    if a < 0 then T.toLatticeSystem.logIndex n else 0

private theorem distEqStep (F H : T.toLatticeSystem.X) {ξ : ℝ≥0} (hξ : 0 < ξ) :
    (dist L2Point.o F ^ 2 - dist H F ^ 2) / (2 * ξ) = ∫ a, stepInProof_9 F H.pt.1 ξ a := by
  have hAevalIffEval : (0 : ℝ) < ξ := hξ
  have comp := Measure.integral_comp_mul_left (fun β => val (H.pt ⊓ ShiftLattice.shift β F.pt) -
    val ((L2Point.o : T.toLatticeSystem.X).pt ⊓ ShiftLattice.shift β F.pt) -
      if 0 < β then val H.pt - val (L2Point.o : T.toLatticeSystem.X).pt else 0) (-ξ)
  rw [← L2Point.distEqShift, inv_neg, abs_neg, abs_of_pos (inv_pos.2 hAevalIffEval), smul_eq_mul] at comp
  rw [dist_comm _ F, dist_comm _ F, ← div_div, div_eq_inv_mul, ← comp]
  refine integral_congr_ae (.of_forall fun a => ?_)
  have sign : 0 < -(ξ : ℝ) * a ↔ a < 0 := by
    rw [neg_mul, neg_pos]
    exact ⟨fun h => neg_of_mul_neg_right h hAevalIffEval.le, mul_neg_of_pos_of_neg hAevalIffEval⟩
  have base : val (L2Point.o : T.toLatticeSystem.X).pt = 0 := ShiftLattice.val_base
  have shift : T.scale (ξ * a) F.pt.1 = (ShiftLattice.shift (-ξ * a) F.pt).1 := by rw [shiftIdentity_7, neg_mul, neg_neg]
  simp only [stepInProof_9, sign, base, sub_zero, shift, ← shiftNegNegEq]
  rfl

private theorem measurableGtCons (F : T.toLatticeSystem.X) (hn : n ∈ T.L Unit) (ξ : ℝ≥0) :
    Measurable (stepInProof_9 F n ξ) := by
  have anti : ∀ m ∈ T.L Unit, Antitone fun a : ℝ => T.toLatticeSystem.logIndex (m ⊓ T.scale (ξ * a) F.pt.1) := fun m hm a b h =>
    integralIdentityBound_3 ((T.L Unit).inf_mem hm (hSTendstoMem _ F.pt.2)) ((T.L Unit).inf_mem hm (hSTendstoMem _ F.pt.2))
      (inf_le_inf_left m (subAddCancelSubNonnegLe (mul_le_mul_of_nonneg_left h ξ.coe_nonneg) (T.L_le_C _ F.pt.2)))
  exact ((anti n hn).measurable.sub (anti _ nIdentityMem).measurable).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem stepSubmonoidEnd (F H : T.toLatticeSystem.X) (ξ : ℝ≥0) (a : ℝ) :
    |stepInProof_9 F H.pt.1 ξ a| ≤ 2 * dist H L2Point.o := by
  have h₁ := (RealValuedLattice.subBound _ _).trans ((RealValuedLattice.relIdentityAddLeAddLe H.pt (L2Point.o : T.toLatticeSystem.X).pt
    ⟨_, hSTendstoMem (ξ * a) F.pt.2⟩).trans (L2Point.rankBound H L2Point.o))
  have h₂ := integralIdentityLeDist H L2Point.o
  rw [rankEqOne_2, Real.sqrt_one, one_mul] at h₁
  rw [show T.toLatticeSystem.logIndex (L2Point.o : T.toLatticeSystem.X).pt.1 = 0 from T.toLatticeSystem.integralIdentityEqZero Unit, sub_zero] at h₂
  have h₃ : |if a < 0 then T.toLatticeSystem.logIndex H.pt.1 else 0| ≤ dist H L2Point.o := by
    split_ifs
    exacts [h₂, by simp]
  rw [stepInProof_9, ← shiftNegNegEq, two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₃)

variable {y : L2Filtration 𝔏} {F : T.toLatticeSystem.X} {ξ : ℝ≥0} {φ : ℝ}

private theorem coneEqSum (hy : (range y.step).Finite) (h : P.RangeStepCondition_3 (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    (hn : n ∈ T.L Unit) (hφ : 0 ≤ φ) (hb : T.BoundedDegreeImpl n φ) {a : ℝ} (e₁ : y.step (a - φ / ξ) = y.step a)
    (e₂ : y.step (a + φ / ξ) = y.step a) : stepInProof_9 F n ξ a = P.grpOverStep y n a := by
  have hAevalIffEval : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ.ne'
  have hs := stepInProof_2 (rangeStep_3 hy ξ)
  have step : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [stepBoundInProof hξ.ne']
    congr 1
    field_simp
    ring
  have := (h.finrankEqSubmodule hs (-(ξ * a))).integralIdentityEqGrpOver (hs.intermediateFieldGt _) hn hφ hb (by rw [step, step, e₂, neg_div, ← sub_eq_add_neg, e₁])
  rw [neg_neg, step, e₂] at this
  rw [stepInProof_9, this, grpOverStep]

variable {γ : ℝ≥0 → T.toLatticeSystem.X} {c : ℝ}

private theorem integralIdentity_23 (hy : (range y.step).Finite) (h : ∀ ξ, P.RangeStepCondition_3 (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = L2Point.o) (H : T.toLatticeSystem.X) (hφ : 0 ≤ φ) (hb : T.BoundedDegreeImpl H.pt.1 φ) :
    limUnderAtTop γ H = ∫ β, P.grpOverStep y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (stepInProof_2 hy).filterLePow
  have small : Tendsto (fun ξ : ℝ≥0 => φ / ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine bIdentity_6 (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ => stepInProof_9 (γ ξ) H.pt.1 ξ) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H L2Point.o)
    (.of_forall fun ξ => (measurableGtCons _ H.pt.2 ξ).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    rw [distInProof_2, h₀, distEqStep _ _ hξ]
  · filter_upwards [eventually_ge_atTop 1] with ξ hξ
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha]
      exact stepSubmonoidEnd _ _ _ _
    have h₁ : φ / ξ ≤ φ := div_le_self hφ hξ
    have h₂ : 0 ≤ φ / ξ := by positivity
    rw [indicator_of_notMem ha, norm_le_zero_iff]
    rcases not_and_or.1 ha with ha | ha <;> rw [not_le] at ha
    · rw [coneEqSum hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [low, low] <;> linarith)
        (by rw [low, low] <;> linarith), valueEqZero_557 H.pt.2 (.inl ⟨by linarith, low a (by linarith)⟩)]
    · rw [coneEqSum hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [high, high] <;> linarith)
        (by rw [high, high] <;> linarith), valueEqZero_557 H.pt.2 (.inr ⟨by linarith, high a (by linarith)⟩)]
  · filter_upwards [stepIdentity_51 hy] with a ha
    have l₁ : Tendsto (fun ξ : ℝ≥0 => a - φ / ξ) atTop (𝓝 a) := by simpa using small.const_sub a
    have l₂ : Tendsto (fun ξ : ℝ≥0 => a + φ / ξ) atTop (𝓝 a) := by simpa using small.const_add a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with ξ e₁ e₂ hξ
    exact (coneEqSum hy (h ξ) hξ H.pt.2 hφ hb e₁ e₂).symm

theorem integrableInProof_10 (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.grpOverStep y n) := by
  have int := integrableGtStep_3 hy (fun S => T.limUnderAtTop_2 (P.grpOver S) n - val S * T.toLatticeSystem.logIndex n)
    (by rw [P.subEqBot, subEqZero_2 hn, CompleteRankLattice.val_bot, zero_mul, sub_self])
    (by rw [P.subIdentity_2, integralIdentityIdentity_10 hn, ← totalRank, P.matrixIdentity_7, one_mul, sub_self])
  refine (int.add ((stepInProof_2 hy).integrableSubMembership.mul_const (T.toLatticeSystem.logIndex n))).congr (.of_forall fun β => ?_)
  simp only [Pi.add_apply, subMembership, grpOverStep, P.matrixIdentity_7]
  split_ifs <;> ring

private theorem continuousGtIntegral (hy : (range y.step).Finite) :
    Continuous fun H : T.toLatticeSystem.X => ∫ β, P.grpOverStep y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (stepInProof_2 hy).filterLePow
  refine (LipschitzWith.of_dist_le' (K := 2 * R * 2) fun H H' => ?_).continuous
  rw [dist_eq_norm, ← integral_sub (integrableInProof_10 hy H.pt.2) (integrableInProof_10 hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · have h₁ := abs_le.1 (distCardUnit (P.pure (y.step β)) H H')
      have h₂ := abs_le.1 (integralIdentityLeDist H H')
      rw [indicator_of_mem hβ, grpOverStep, grpOverStep, Real.norm_eq_abs, abs_le]
      split_ifs <;> constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, dist_nonneg (x := H) (y := H')]
    · have off : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥ := by
        rcases not_and_or.1 hβ with h | h <;> rw [not_le] at h
        exacts [.inl ⟨by linarith, low β h.le⟩, .inr ⟨by linarith, high β h.le⟩]
      rw [indicator_of_notMem hβ, valueEqZero_557 H.pt.2 off, valueEqZero_557 H'.pt.2 off, sub_self, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring

theorem integralIdentity_14 (hy : (range y.step).Finite) (h : ∀ ξ, P.RangeStepCondition_3 (ξ • y).step (γ ξ).pt.1)
    (mvPolynomialEqLam : DistLimUnderCondition γ c) (h₀ : γ 0 = L2Point.o) (H : T.toLatticeSystem.X) : limUnderAtTop γ H = ∫ β, P.grpOverStep y H.pt.1 β := by
  obtain ⟨tr, e, lim, -⟩ := tendstoIdentity_3 H
  refine tendsto_nhds_unique ((mvPolynomialEqLam.continuousGt_3.tendsto H).comp lim)
    ((((continuousGtIntegral hy).tendsto H).comp lim).congr fun φ => ?_)
  have hb := boundedDegree_80 (T := T) (Nat.cast_nonneg φ)
  refine (integralIdentity_23 hy h h₀ (tr φ) (Nat.cast_nonneg φ) ?_).symm
  rw [e]
  exact ⟨le_sup_right, sup_le inf_le_right (hb.1.trans hb.2)⟩

end ClosedMatrixIdentityGrpOverCmpData
end ClosedSubmoduleSystem
end ArithmeticProofFramework

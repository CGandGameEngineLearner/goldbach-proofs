module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.Points
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.OneLeLim

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData} {d : ArakelovDegree A} (R : (linearIndependentEqInl d σ).Real)
  {𝔏 : Type} [CompleteRankLattice 𝔏] (𝔘 : CompleteRankLattice.UltrafilterSubmoduleSystemProduct σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)

theorem rangeLeAdd (A : ArithmeticGaussianGeometry) (_J : ℕ) : totalRank (A.M.Sub Unit) ≤ 1 := A.mass.le
def idealInclusion (lam : ℕ → ℕ) (y : ℕ → A.M.F) : L2Filtration 𝔏 :=
  (𝔘.filterEqLim 1 (rangeLeAdd A)).choose fun J => (lam J : ℝ≥0)⁻¹ • y J

structure SignIdentityWittVectorCondition (σ : UltrafilterFilterAtTopExpNonnegData) (lam : ℕ → ℕ) : Prop where
  tendstoGtHyperfilter : Tendsto lam σ.𝒰 atTop
  le : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (lam J : ℝ) ^ 3 ≤ c * σ.u J

variable {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
theorem SignIdentityWittVectorCondition.lamNeZero (hl : SignIdentityWittVectorCondition σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 := hl.tendstoGtHyperfilter.eventually_ne_atTop 0

private theorem matrixIdentity_209 (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hz : A.SubmoduleSubmoduleConditionCondition_2 lam c z) :
    conePairing (idealInclusion 𝔘 lam y) (idealInclusion 𝔘 lam z) = ultralimit σ.𝒰 (fun J => conePairing ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.filterEqLim 1 (rangeLeAdd A)).choose (fun J => (lam J : ℝ≥0)⁻¹ • y J ⊞₂ (lam J : ℝ≥0)⁻¹ • z J) =
        idealInclusion 𝔘 lam y ⊞₂ idealInclusion 𝔘 lam z ∧
      ∀ a, (idealInclusion 𝔘 lam y).step a = ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.filterEqLim 1 (rangeLeAdd A)).choose_spec _ _ fun ε hε => ⟨c, .of_forall fun J => by
    rw [L2Filtration.LowStepFtopData.lamIdentity_2 (hy.existsComputableEffectiveCase J), L2Filtration.LowStepFtopData.lamIdentity_2 (hz.existsComputableEffectiveCase J), dist_self, dist_self]
    exact ⟨hε.le, hε.le⟩⟩

theorem idealInclusionEqIio (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (β : ℝ) :
    (idealInclusion 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(matrixIdentity_209 𝔘 hy hy).2.2]
  exact iInf_congr fun b => iInf_congr fun _ =>
    𝔘.clsIdentity (hl.lamNeZero.mono fun J hJImpl => L2Filtration.stepIdentity_33 hJImpl _ _)
theorem idealInclusionLeCls (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) {b β : ℝ} (h : b < β) :
    (idealInclusion 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) :=
  (idealInclusionEqIio 𝔘 hl hy β).le.trans (iInf₂_le b h)
theorem clsLeIdealInclusion (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (idealInclusion 𝔘 lam y).step β := by
  rw [idealInclusionEqIio 𝔘 hl hy]
  exact le_iInf₂ fun _ hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (lam J).cast_nonneg)
theorem idealInclusionLam (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) : (idealInclusion 𝔘 lam y).LowStepFtopData c where
  low a ha := by
    refine top_le_iff.1 (𝔘.idealInclusionEqTop.ge.trans (le_trans (𝔘.clsIdentity ?_).le (clsLeIdealInclusion 𝔘 hl hy a)))
    filter_upwards [hl.lamNeZero] with J hJImpl
    rw [← L2Filtration.stepIdentity_33 hJImpl, (hy.existsComputableEffectiveCase J).low a ha, Pi.top_apply]
  high a ha := by
    obtain ⟨b, h₁, h₂⟩ := exists_between ha
    refine le_bot_iff.1 ((idealInclusionLeCls 𝔘 hl hy h₂).trans ((𝔘.clsIdentity ?_).trans 𝔘.clsEqBot).le)
    filter_upwards [hl.lamNeZero] with J hJImpl
    rw [← L2Filtration.stepIdentity_33 hJImpl, (hy.existsComputableEffectiveCase J).high b h₁, Pi.bot_apply]
theorem tendstoGtMatrix_4 (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hz : A.SubmoduleSubmoduleConditionCondition_2 lam c z) :
    Tendsto (fun J => conePairing (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰 (𝓝 (conePairing (idealInclusion 𝔘 lam y) (idealInclusion 𝔘 lam z))) := by
  have bound : ∀ J, |conePairing ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)| ≤ c * c := fun J =>
    (matrixLeMul _ _).trans (mul_le_mul ((hy.existsComputableEffectiveCase J).filterLeB c.cast_nonneg (rangeLeAdd A J))
      ((hz.existsComputableEffectiveCase J).filterLeB c.cast_nonneg (rangeLeAdd A J)) (valueNonneg _) c.cast_nonneg)
  rw [(matrixIdentity_209 𝔘 hy hz).1]
  refine (tendstoTendstoGt σ.𝒰 (.of_forall bound)).congr' (hl.lamNeZero.mono fun J _ => ?_)
  simp only [matrixIdentity_9, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem idealInclusionEqConst (hl : SignIdentityWittVectorCondition σ lam) : (idealInclusion 𝔘 lam fun J => (L2Filtration.const (lam J) : A.M.F)) = L2Filtration.const 1 := by
  have hy := SubmoduleSubmoduleConditionCondition_2.const A lam
  ext β
  rcases le_or_gt β 1 with h | h
  · rw [L2Filtration.constEqTop_2 h]
    refine top_le_iff.1 (𝔘.idealInclusionEqTop.ge.trans (le_trans (congrArg _ (funext fun J => ?_)).ge (clsLeIdealInclusion 𝔘 hl hy β)))
    exact L2Filtration.constEqTop_2 (mul_le_of_le_one_left (lam J).cast_nonneg h)
  · rw [L2Filtration.constEqBot_3 h, (idealInclusionLam 𝔘 hl hy).high β (by simpa using h)]
theorem tendstoGtLam_10 (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) :
    Tendsto (fun J => (y J).firstMoment / lam J) σ.𝒰 (𝓝 (idealInclusion 𝔘 lam y).firstMoment) := by
  have lim := tendstoGtMatrix_4 𝔘 hl ((SubmoduleSubmoduleConditionCondition_2.const A lam).lamInProof_2 (Nat.le_add_left 1 c)) (hy.lamInProof_2 (Nat.le_add_right c 1))
  rw [idealInclusionEqConst 𝔘 hl, L2Filtration.matrixEqMul, one_mul] at lim
  refine lim.congr' (hl.lamNeZero.mono fun J hJImpl => ?_)
  simp only [L2Filtration.matrixEqMul]
  field_simp
theorem idealInclusionIdentity_7 (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hz : A.SubmoduleSubmoduleConditionCondition_2 lam c z) :
    idealInclusion 𝔘 lam (fun J => y J ⊞₂ z J) = idealInclusion 𝔘 lam y ⊞₂ idealInclusion 𝔘 lam z := by
  have _ := hl
  rw [← (matrixIdentity_209 𝔘 hy hz).2.1, idealInclusion]
  simp only [boxIdentity]
theorem tendstoGtDist_4 (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hz : A.SubmoduleSubmoduleConditionCondition_2 lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰 (𝓝 (dist (ξ • idealInclusion 𝔘 lam y) (idealInclusion 𝔘 lam z))) := by
  have expand : ∀ {L : Type} [CompleteRankLattice L] (a b : L2Filtration L), dist (ξ • a) b ^ 2 = ξ ^ 2 * conePairing a a + conePairing b b - 2 * ξ * conePairing a b :=
    fun a b => by rw [integrableOnEqIoi, valuationIdentity_3, matrixIdentity_4, matrixEqPow, matrixEqPow]; ring
  have lim := ((((tendstoGtMatrix_4 𝔘 hl hy hy).const_mul ((ξ : ℝ) ^ 2)).add (tendstoGtMatrix_4 𝔘 hl hz hz)).sub
    ((tendstoGtMatrix_4 𝔘 hl hy hz).const_mul (2 * (ξ : ℝ)))).sqrt
  rw [← expand, Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun J => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (lam J).cast_nonneg), div_pow, expand]
  congr 1
  ring
theorem idealInclusionIdentity_18 (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (g : ℕ → renamingGroup MixedAlphabetIndex) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (idealInclusion 𝔘 lam fun J => A.toGaussianGeometry.actFiltration (g J) (y J)).step β = γ₀ ((idealInclusion 𝔘 lam y).step β) := by
  obtain ⟨γ, hγ, evalBoundInProof⟩ := 𝔘.injectiveEqIsPushout 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by simp only [FiniteMassSubmoduleSystem.subCardEq, A.rank_act, one_mul, le_refl]⟩)
  obtain rfl : γ₀ = γ := funext fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    rw [h, hγ]
  have anti : Antitone fun b : Set.Iio β => 𝔘.cls fun J => (y J).step (b * lam J) := fun _ _ hb =>
    OrderHomClass.mono 𝔘.cls fun J => (y J).anti (mul_le_mul_of_nonneg_right hb (lam J).cast_nonneg)
  rw [idealInclusionEqIio 𝔘 hl hy, idealInclusionEqIio 𝔘 hl (hy.valuationStrictBound g), iInf_subtype', iInf_subtype',
    CompleteRankLattice.directedSemilatticeSupEq γ.mono evalBoundInProof anti.directed_ge]
  exact iInf_congr fun b => (hγ _).symm

theorem lamInProof_36 {r : ℕ → ℕ} (hy : ∀ J, A.IsFiniteStepGenerated (y J) ∧ BinaryForms.IsIntegerStepWithin (y J) (r J) ∧ r J ≤ c * lam J) :
    A.SubmoduleSubmoduleConditionCondition_2 lam c y := fun J => ⟨(hy J).1, (hy J).2.1.lamInProof_2 (hy J).2.2⟩
theorem tendstoGtLog_13 (hl : SignIdentityWittVectorCondition σ lam) (hz : A.SubmoduleSubmoduleConditionCondition_2 lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).firstMoment * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 (ξ • idealInclusion 𝔘 lam z).firstMoment) := by
  rw [L2Filtration.mulIdentity_2]
  refine (hx.mul (tendstoGtLam_10 𝔘 hl hz)).congr' (hl.lamNeZero.mono fun J hJImpl => ?_)
  field_simp

theorem existsWittVectorTruncate (hl : SignIdentityWittVectorCondition σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.IsFiniteStepGenerated (z J) ∧ BinaryForms.IsIntegerStepWithin (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : SubMatrixWordWordData A σ, l.WordCondition ∧ R.U l = ((surjectiveIffValuation R 𝔘).realizeFiltration (ξ • idealInclusion 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.IsStepGenerated U →
        d.supportGtLog (l.S J) (l.t J) U = d.supportGtLog (subInProof_37 (z J) (r J)) (matrixInProof_110 (x J) (r J)) U := by
  have T : LamFilterConditionFinOneLeData σ lam c z r x ξ :=
    ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1, fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hs : A.SubmoduleSubmoduleConditionCondition_2 lam c z := lamInProof_36 fun J => ⟨T.fin J, T.int J, T.range J⟩
  refine ⟨T.subInProof_69, T.mulNegMulBound, ?_, fun _ _ _ => rfl⟩
  have mem := (T.mulNegMulBound.U R).1
  have subInProof_140 := fun S => ((surjectiveIffValuation R 𝔘).pure S).1
  have low : ∀ b b', b' < b →
      R.C.scale (-(ξ * b')) ((surjectiveIffValuation R 𝔘).realize ((idealInclusion 𝔘 lam z).step b)) ≤ R.U T.subInProof_69 := fun b b' hb => by
    have word := fun J => (T.fin J).2 (b' * lam J)
    refine ((ClosedSubmoduleSystem.monotoneInProof _ (subInProof_140 _) (subInProof_140 _)).2 ((surjectiveIffValuation R 𝔘).realize.mono (idealInclusionLeCls 𝔘 hl hs hb))).trans ?_
    rw [grpOverIdentity_16 R 𝔘 _ word]
    exact (R.hEqInProof_6 _ _).ge.trans (R.mono (T.mulBoundInProof_81 b' word fun _ => le_rfl))
  have le : ((surjectiveIffValuation R 𝔘).realizeFiltration (ξ • idealInclusion 𝔘 lam z)).pt.1 ≤ R.U T.subInProof_69 := by
    refine (surjectiveIffValuation R 𝔘).grpOverBound_3 ((idealInclusionLam 𝔘 hl hs).smul ξ) mem fun β => ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [RadialMetricAction.valueEqZero_3, L2Filtration.stepEqBot]
      split_ifs with hβ
      · have := low (-c) (-c - 1) (sub_one_lt _)
        rw [(idealInclusionLam 𝔘 hl hs).low _ le_rfl] at this
        exact (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by simpa using hβ) (subInProof_140 _)).trans this
      · rw [GeometryPlace.subEqBot, ClosedSubmoduleSystem.subEqBot_4]
        exact bot_le
    · have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine ClosedSubmoduleSystem.aLeN mem fun ε hε => ?_
      have := low (β / ξ) ((β - ε) / ξ) (by gcongr; linarith)
      rw [mul_div_cancel₀ _ pos.ne'] at this
      rw [L2Filtration.stepBoundInProof hξ, show -β = -ε + -(β - ε) by ring, ClosedSubmoduleSystem.singleEqMul _ _ (subInProof_140 _)]
      exact (ClosedSubmoduleSystem.monotoneInProof _ (R.C.scale_mem_C _ _ (subInProof_140 _)) (R.mem _)).2 this
  refine (ClosedSubmoduleSystem.aEqB_25 ((surjectiveIffValuation R 𝔘).realizeFiltration _).pt.2 mem le ?_).symm
  exact (T.integralIdentityLeEvalDistinct R (tendstoGtLog_13 𝔘 hl hs hx)).trans ((surjectiveIffValuation R 𝔘).integralIdentityIdentity_8 _).ge
theorem tendstoGt_30 {l : SubMatrixWordWordData A σ} (h : l.WordCondition) (U : ℕ → A.M.Sub Unit) (hU : ∀ J, A.IsStepGenerated (U J)) :
    Tendsto (fun J => d.supportGtLog (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰 (𝓝 (R.C.limUnderAtTop_2 (R.U (intermediateFieldGt U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, integralIdentity⟩ := h.U R
  obtain ⟨pure, rk⟩ := tendstoGt_14 R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ := ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (ClosedSubmoduleSystem.comapDistinctEqIntegralIdentity_2 pure mem φ).2
  rw [← ClosedSubmoduleSystem.comapDistinctIdentity pure mem (ClosedSubmoduleSystem.BoundedDegreeImpl.mono hφ₀ h₁).2, ClosedSubmoduleSystem.nIdentity, mul_comm] at value
  have lim := (integralIdentity.sub (tendstoGtMatrix_13 R h hU φ)).add (rk.mul (σ.tendstoGtLog_10 φ))
  have err := (((UltrafilterFilterAtTopExpNonnegData.FilterCondition_3.algebraMapInProof_6 l.rank 2).add σ.filterConditionGtOne).tendstoGtMul).const_mul 3
  rw [mul_zero] at err
  rw [value]
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.subEqTop_9, σ.atTopInProof] with J hJImpl top hu
  have norm : StepLogCondition_2 (l.t J) (expInProof_19 (σ.u J) φ) := fun k i => (hJImpl k i).trans <| by
    rw [expInProof_19, ite_eq_left h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have hWordIdentity := d.matrixLeCard_2 (l.word J) top (hU J) (valuePos_42 (σ.u J) φ) norm
  rw [Fintype.card_fin] at hWordIdentity
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div, abs_of_pos hu,
    abs_sub_comm]
  gcongr

section Sum
variable {v : GeometryPlace 𝔏} {n : v.T.toLatticeSystem.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.IsStepGenerated (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.limUnderAtTop_2 (v.realize (𝔘.cls U)) n.pt.1)))
include lim

theorem stepBoundInProof_54 (hy : ∀ J, A.IsFiniteStepGenerated (y J)) (hb : v.T.BoundedDegreeImpl n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  have matrixInr : ∀ J, ∃ a b, a ≤ b ∧ (|χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε → ∀ a b, a ≤ b →
        |χ J ((y J).step a) - χ J ((y J).step b)| ≤ φ * (val ((y J).step a) - val ((y J).step b)) + ε) := fun J => by
    by_contra! h
    obtain ⟨-, a, b, hab, supportLeLog⟩ := h 0 0 le_rfl
    exact supportLeLog.not_ge (h a b hab).1
  choose a b hab matrixInr using matrixInr
  have left := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have right := (((𝔘.tendstoGtAtTop_8 fun J => (y J).step (a J)).sub
    (𝔘.tendstoGtAtTop_8 fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.grpOverClosed hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  exact (left.eventually_lt right lt).mono fun J hJImpl => matrixInr J hJImpl.le

theorem tendstoGtLam_8 (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hφ : 0 ≤ φ) (hb : v.T.BoundedDegreeImpl n.pt.1 φ)
    (h0 : v.integralIdentity n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰 (𝓝 (v.b (idealInclusion 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, small⟩ := ((eventually_ge_atTop (c + 1)).and ((tendsto_const_div_atTop_nhds_zero_nat
    ((c + 1) * (2 * dist n L2Point.o + 2 * φ))).eventually_lt_const (show 0 < ε / 3 by positivity))).exists
  have hK' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hK
  have hLtOfLtOfLeIdentity_26 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK'
  obtain ⟨δ, hδ, hFieldSimp⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ = c + 1 := ⟨(c + 1) / K, by positivity, by field_simp⟩
  have δ₁ : δ ≤ 1 := le_of_mul_le_mul_left (by rw [hFieldSimp, mul_one]; exact hK') hLtOfLtOfLeIdentity_26
  rw [← hFieldSimp, mul_assoc, mul_div_cancel_left₀ _ hLtOfLtOfLeIdentity_26.ne'] at small
  have isOpenMemTarget := v.iocGrpOver (idealInclusionLam 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => idealInclusionLeCls 𝔘 hl hy (by push_cast; linarith)) (fun i => clsLeIdealInclusion 𝔘 hl hy _) (K := K) (by linarith)
  have sumsImpl := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  have hη : 0 < ε / 3 / (2 * (c + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 sumsImpl (ε / 3) (by positivity), hl.lamNeZero,
    stepBoundInProof_54 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne evalBoundInProof
  have h₂ := (hy.existsComputableEffectiveCase J).stepIoc ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J) evalBoundInProof (K := K)
    (by linarith)
  have e : δ * (2 * K * (ε / 3 / (2 * (c + 1)))) = ε / 3 := by rw [← hFieldSimp]; field_simp
  have m : totalRank (A.M.Sub Unit) = 1 := A.mass
  simp only [L2Filtration.stepIdentity_33 ne _ (_ * δ), m, mul_add δ, e] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ isOpenMemTarget
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, isOpenMemTarget.1, isOpenMemTarget.2]
end Sum

theorem tendstoGtIoc_3 (hl : SignIdentityWittVectorCondition σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FiniteMassSubmoduleSystem.rank ((y J).step i) * a J) / (lam J * σ.u J)) σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.lamNeZero] with J hJImpl
  have pos : (0 : ℝ) < lam J := by positivity
  have bound : ∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FiniteMassSubmoduleSystem.rank ((y J).step i) ≤ 2 * c * lam J := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (CompleteRankLattice.leTopOrdNonnegLe _).trans (rangeLeAdd A J)).trans ?_
    have := hr J
    rw [nsmul_eq_mul, mul_one, Int.card_Ioc, mul_assoc]
    exact_mod_cast (by omega : ((r J : ℤ) - -(r J : ℤ)).toNat ≤ 2 * (c * lam J))
  rw [← Finset.sum_mul, mul_div_mul_comm, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => FiniteMassSubmoduleSystem.valueNonneg_5 _) pos.le)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 bound) (abs_nonneg _)

theorem tendstoGtIoc_2 (hl : SignIdentityWittVectorCondition σ lam) {l : SubMatrixWordWordData A σ} (h : l.WordCondition) {r : ℕ → ℕ}
    (hy : ∀ J, A.IsFiniteStepGenerated (y J) ∧ BinaryForms.IsIntegerStepWithin (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.scale (R.C.toLatticeSystem.logIndex (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toLatticeSystem.logIndex (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.supportGtLog (l.S J) (l.t J) ((y J).step i) -
      FiniteMassSubmoduleSystem.rank ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰 (𝓝 ((surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, integralIdentity⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.supportGtLog (l.S J) (l.t J) U - FiniteMassSubmoduleSystem.rank U * d.rationalMapDegreeDefect (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.botEqZero_2 (l.word J), FiniteMassSubmoduleSystem.rank_bot]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by simp [χ, d.topIdentity_25, show FiniteMassSubmoduleSystem.rank (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.IsStepGenerated (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.limUnderAtTop_2 ((surjectiveIffValuation R 𝔘).realize (𝔘.cls U)) n.pt.1)) := fun U hU => by
    obtain ⟨pure, rk⟩ := tendstoGt_14 R U hU
    rw [grpOverIdentity_16 R 𝔘 U hU, hn, ← neg_neg (R.C.toLatticeSystem.logIndex _), ClosedSubmoduleSystem.addIdentity_30 pure mem, neg_mul, mul_comm]
    exact ((tendstoGt_30 R h U hU).sub (rk.mul integralIdentity)).congr fun J => by simp only [χ]; ring
  have hb : R.C.BoundedDegreeImpl n.pt.1 (|φ| + |R.C.toLatticeSystem.logIndex (R.U l)|) :=
    hn ▸ (ClosedSubmoduleSystem.BoundedDegreeImpl.mono hφ (le_abs_self φ)).finrankEqSubmodule (R.mem l) _
  have h0 : (surjectiveIffValuation R 𝔘).integralIdentity n = 0 := by
    change R.C.toLatticeSystem.logIndex n.pt.1 = 0
    rw [hn, ClosedSubmoduleSystem.integralIdentityIdentity_6 _ mem]
    simp
  have main := tendstoGtLam_8 𝔘 (v := surjectiveIffValuation R 𝔘) lim hl (lamInProof_36 hy) (by positivity) hb h0 bot top
  have diff : Tendsto (fun J => (d.rationalMapDegreeDefect (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using integralIdentity.sub ha
  have sum := main.add (tendstoGtIoc_3 (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' (hl.lamNeZero.mono fun J hJImpl => ?_)
  simp only [L2Filtration.stepIdentity_33 hJImpl]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)), (hy J).2.1.stepEqIoc _ (bot J) (top J),
    abs_of_nonneg (by positivity), smul_eq_mul, ← Finset.sum_div, ← div_eq_inv_mul, div_div, mul_comm (σ.u J),
    ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => by ring)

theorem tendstoGtIoc (hl : SignIdentityWittVectorCondition σ lam) {l : SubMatrixWordWordData A σ} (h : l.WordCondition) {r : ℕ → ℕ}
    (hy : ∀ J, A.IsFiniteStepGenerated (y J) ∧ BinaryForms.IsIntegerStepWithin (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.scale (R.C.toLatticeSystem.logIndex (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.supportGtLog (l.S J) (l.t J) ((y J).step i) -
      FiniteMassSubmoduleSystem.rank ((y J).step i) * (R.C.toLatticeSystem.logIndex (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam y) n)) :=
  tendstoGtIoc_2 R 𝔘 hl h hy n hn <| tendsto_const_nhds.congr' <|
    σ.atTopInProof.mono fun _ hu => (mul_div_cancel_right₀ _ hu.ne').symm

end SubMatrixWordWordData
end ArithmeticProofFramework

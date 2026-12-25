module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.ENNRealOfReal
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.Bound

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction L2Filtration RealValuedLattice

variable {K : Type}

theorem UnivFilterCondition.mulBoundInProof_73 {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ} (hν : UnivFilterCondition ν π) {f : K → ℝ}
    (hf : ∀ s, 0 ≤ f s) {B : ℝ} (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hπ : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hν (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hcard, Finset.sum_comp f ν, mul_right_comm]
  refine le_trans (Finset.sum_le_sum fun s _ => ?_)
    ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left (hB (Finset.univ.image ν)) hπ))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by convert hν s) (hf s)

namespace SubBoundedLatticeHomData
variable [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {hM : M.mass = 1} (L : SubBoundedLatticeHomData M hM)

theorem botMapBot : BotTopRankBoundIntegralEqIntegral L.dg where
  bot := by rw [← map_bot L.coeffEqSupport, L.valueEqZero_43]
  top := by rw [← TopHomClass.map_top L.coeffEqSupport, L.valueEqZero_43]
  sub x y := by simpa using L.drop x y ∅
  rankBound_2 := L.cBound_2

theorem botIdentity_27 (s : K) : L.ev s ⊥ = ⊥ := CompleteRankLattice.aEqBot_2 (by rw [L.aevalEqEval_2, CompleteRankLattice.val_bot])

def logInProof (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem logNonneg_7 (s : K) (x y : L.S) : 0 ≤ L.logInProof s x y := by
  rw [logInProof, ← L.aevalEqEval_2 s, sub_nonneg]
  exact RealValuedLattice.strictMonotoneLe ((L.ev s).mono.map_inf_le x y)

variable {L} in
theorem eNNRealAddNeTopNe {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) : L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.botMapBot.sub x y))

variable {L} in
theorem logLeToReal {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, L.logInProof s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := eNNRealAddNeTopNe hx hy
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.drop x y T)
  simp only [← logInProof.eq_1] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => L.logNonneg_7 s x y, ENNReal.toReal_add hx hy,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add h₁ h₂,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ => L.logNonneg_7 s x y)] at h
  linarith

section BoundCondition
variable {L} {ξ : L2Filtration L.S} {R : ℝ}

theorem stepDistinct_2 (h : L.stepSub_2 ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top (L.botMapBot.measurableGtStep ξ) h).mono fun _ h => h.ne

theorem integrableGtStep_12 (h : L.stepSub_2 ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top (L.botMapBot.measurableGtStep ξ).aemeasurable h

private theorem supportSubsetIoc (hξ : StepCondition ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hξ.stepEqTop_2 h, L.botMapBot.top, ENNReal.toReal_zero]
  · simp only [hξ.2 a h, L.botMapBot.bot, ENNReal.toReal_zero]

theorem stepEqStepSub (hξ : StepCondition ξ R) (h : L.stepSub_2 ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.stepSub_2 ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (supportSubsetIoc hξ),
    integral_toReal (L.botMapBot.measurableGtStep ξ).aemeasurable ((stepDistinct_2 h).mono fun _ h => h.lt_top), stepSub_2]

theorem stepSubDistinct (hξ : StepCondition ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) : L.stepSub_2 ξ ≠ ∞ := by
  have h := (integrableOn_iff_integrable_of_support_subset (supportSubsetIoc hξ)).1 int.1
  have e := ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  simp only [ENNReal.ofReal_toReal (fin _)] at e
  rw [stepSub_2, ← e]
  exact ENNReal.ofReal_ne_top

theorem stepSubBound (A : ℝ≥0) (ξ : L2Filtration L.S) : L.stepSub_2 (ξ.truncate A) ≤ L.stepSub_2 ξ := by
  refine lintegral_mono fun a => ?_
  rw [stepIdentity]
  split_ifs
  exacts [L.botMapBot.top.le.trans zero_le, le_rfl, L.botMapBot.bot.le.trans zero_le]

end BoundCondition

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def lab (x : L.S) : ℝ := 𝔼 i, conePairing (z i) (ofLatticeElement (L.ev (ν i) x))

def eReal_6 (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.lab ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem lab_11 (hR : 0 ≤ R) (hz : ∀ i, StepCondition (z i) R) : BotAbsLeIioInsertData R (L.lab ν z) where
  bot := by simp only [lab, L.botIdentity_27, ((hz _).botValBotGt hR).bot, Finset.expect_const_zero]
  abs_le {V W} h := by
    rw [lab, lab, ← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)
    simpa only [L.aevalEqEval_2] using ((hz i).botValBotGt hR).abs_le ((L.ev (ν i)).mono h)

private theorem matrixBound_205 {y : M.F} (hR : 0 ≤ R) (hy : StepCondition y R) (s : K) (x x' : L.S) :
    conePairing y (ofLatticeElement (L.ev s x)) + conePairing y (ofLatticeElement (L.ev s x')) ≤
      conePairing y (ofLatticeElement (L.ev s (x ⊔ x'))) + conePairing y (ofLatticeElement (L.ev s (x ⊓ x'))) + 2 * R * L.logInProof s x x' := by
  have h₁ := matrixBound_20 y (L.ev s x) (L.ev s x')
  simp only [matrixIdentity _ y] at h₁
  have h₂ := (abs_le.1 ((hy.botValBotGt hR).abs_le ((L.ev s).mono.le_map_sup x x'))).1
  have h₃ := (abs_le.1 ((hy.botValBotGt hR).abs_le ((L.ev s).mono.map_inf_le x x'))).2
  have e : val (L.ev s (x ⊔ x')) - val (L.ev s x ⊔ L.ev s x') = L.logInProof s x x' := by
    have m₁ := RealValuedLattice.val_sup_add_val_inf x x'
    have m₂ := RealValuedLattice.val_sup_add_val_inf (L.ev s x) (L.ev s x')
    rw [L.aevalEqEval_2, L.aevalEqEval_2] at m₂
    rw [logInProof, L.aevalEqEval_2]
    linarith
  rw [e] at h₂
  rw [L.aevalEqEval_2, ← logInProof] at h₃
  linarith

variable {ν ϑ}

omit [Nonempty ι] in
theorem eRealEqLab {x : L.S} (h : L.dg x ≠ ∞) :
    L.eReal_6 ν ϑ z x = (L.lab ν z x - ϑ * (L.dg x).toReal : ℝ) := ite_eq_right h

omit [Nonempty ι] in
theorem eRealEqLab_2 : L.eReal_6 ν ϑ z ⊤ = L.lab ν z ⊤ := by
  rw [L.eRealEqLab (by simp [L.botMapBot.top]), L.botMapBot.top, ENNReal.toReal_zero, mul_zero, sub_zero]

omit [Nonempty ι] in
private theorem eRealLeLab_2 (hValuePos_4 : 0 ≤ ϑ) (N : ℕ) (x : L.S) :
    L.eReal_6 ν ϑ z x ≤ (L.lab ν z x - ϑ * (eNNRealOfReal L.dg N x).toReal : ℝ) := by
  rcases eq_or_ne (L.dg x) ∞ with h | h
  · rw [eReal_6, ite_eq_left h]; exact bot_le
  · rw [L.eRealEqLab h, EReal.coe_le_coe_iff]
    gcongr
    exact iInfLeOfLeLe _ N x

omit [Nonempty ι] in
theorem eRealLeLab (hValuePos_4 : 0 ≤ ϑ) (x : L.S) : L.eReal_6 ν ϑ z x ≤ L.lab ν z x :=
  (L.eRealLeLab_2 hValuePos_4 0 x).trans (EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg hValuePos_4 ENNReal.toReal_nonneg)))

private theorem eRealBound (hν : UnivFilterCondition ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, StepCondition (z i) R)
    (x y : L.S) : L.eReal_6 ν ϑ z x + L.eReal_6 ν ϑ z y ≤ L.eReal_6 ν ϑ z (x ⊔ y) + L.eReal_6 ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · rw [eReal_6, ite_eq_left hx, EReal.bot_add]; exact bot_le
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · rw [add_comm, eReal_6, ite_eq_left hy, EReal.bot_add]; exact bot_le
  obtain ⟨h₁, h₂⟩ := eNNRealAddNeTopNe hx hy
  rw [L.eRealEqLab hx, L.eRealEqLab hy, L.eRealEqLab h₁, L.eRealEqLab h₂, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have hLabBound : L.lab ν z x + L.lab ν z y ≤
      L.lab ν z (x ⊔ y) + L.lab ν z (x ⊓ y) + 2 * R * 𝔼 i, L.logInProof (ν i) x y := by
    simp only [lab, Finset.mul_expect, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun i _ => L.matrixBound_205 hR (hz i) (ν i) x y
  have mean := hν.mulBoundInProof_73 (fun s => L.logNonneg_7 s x y) (logLeToReal hx hy)
  have h₃ := mul_le_mul_of_nonneg_left mean (by positivity : 0 ≤ 2 * R)
  have h₄ := mul_le_mul_of_nonneg_right hπ (by simpa only [Finset.sum_empty] using logLeToReal hx hy ∅)
  linarith

private theorem upperSemicontinuousMetricSpace (hValuePos_4 : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, StepCondition (z i) R) :
    @UpperSemicontinuous L.S _ (RealValuedLattice.metricSpaceInProof (L := L.S)).toUniformSpace.toTopologicalSpace _ (L.eReal_6 ν ϑ z) := by
  let := RealValuedLattice.metricSpaceInProof (L := L.S)
  intro x
  refine upperSemicontinuousAt_iff.2 fun c hc => ?_
  obtain ⟨r, hr, hrc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨N, hN⟩ : ∃ N, L.lab ν z x - ϑ * (eNNRealOfReal L.dg N x).toReal < r := by
    by_contra! hN
    have valuationLePow : L.dg x ≤ ENNReal.ofReal ((L.lab ν z x - r) / ϑ) := by
      rw [← L.botMapBot.leAntisymmISupLeEq]
      refine iSup_le fun N => ?_
      rw [← ENNReal.ofReal_toReal (L.botMapBot.neTopOfLeNeTopBotNe N x)]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hValuePos_4).2 (by linarith [hN N]))
    have pos : 0 ≤ (L.lab ν z x - r) / ϑ := div_nonneg (by
      linarith [hN 0, mul_nonneg hValuePos_4.le (ENNReal.toReal_nonneg (a := eNNRealOfReal L.dg 0 x))]) hValuePos_4.le
    rw [L.eRealEqLab (ne_top_of_le_ne_top ENNReal.ofReal_ne_top valuationLePow), EReal.coe_lt_coe_iff] at hr
    have := (le_div_iff₀ hValuePos_4).1 (ENNReal.toReal_le_of_le_ofReal pos valuationLePow)
    linarith
  have c₁ : Continuous (L.lab ν z) :=
    (LipschitzWith.of_dist_le' (K := R) fun x y => (L.lab_11 ν hR hz).subLeMul x y).continuous
  have c₂ : Continuous fun x => (eNNRealOfReal L.dg N x).toReal :=
    (LipschitzWith.of_le_add_mul' N fun x y => sub_le_iff_le_add'.1 ((L.botMapBot.toRealGt N).evalBoundInProof x y)).continuous
  filter_upwards [(c₁.sub (c₂.const_mul ϑ)).continuousAt.eventually_lt_const hN] with y hy
  exact ((L.eRealLeLab_2 hValuePos_4.le N y).trans_lt (EReal.coe_lt_coe_iff.2 hy)).trans hrc

private theorem eRealLeSum {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal} {g : κ → ℝ}
    (h : ∀ i, d i ≤ g i) : ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

theorem labDistinct (hν : UnivFilterCondition ν π) (hValuePos_4 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, StepCondition (z i) R) :
    ∃ h : L2Filtration L.S, StepCondition h R ∧
      (∀ x, L.dg x ≠ ∞ → L.lab ν z x - ϑ * (L.dg x).toReal ≤ conePairing (ofLatticeElement x) h) ∧ ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.lab ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = conePairing (ofLatticeElement (h.step a)) h := by
  have botValBotGt := L.lab_11 ν hR hz
  obtain ⟨h, hle, heq⟩ := degBoundInProof_10 (L.eReal_6 ν ϑ z)
    (by rw [L.eRealEqLab (by simp [L.botMapBot.bot])]; simp [botValBotGt.bot, L.botMapBot.bot])
    (by rw [L.eRealEqLab_2]; exact EReal.coe_ne_bot _)
    (fun x => ((L.eRealLeLab hValuePos_4.le x).trans_lt (EReal.coe_lt_top _)).ne)
    (L.eRealBound hν hR hπ hz) (L.upperSemicontinuousMetricSpace hValuePos_4 hR hz) (3 * R) fun n S w c x hS hx => by
      refine le_trans ?_ (EReal.coe_le_coe_iff.2 (botValBotGt.bound hR L.hOneIdentity_3 hS w c x hx))
      rw [L.eRealEqLab_2, EReal.coe_sub, EReal.coe_mul]
      refine EReal.sub_le_sub ?_ le_rfl
      exact eRealLeSum _ w fun i => L.eRealLeLab hValuePos_4.le (S i)
  have fin : ∀ a, L.dg (h.step a) ≠ ∞ := fun a hd => by
    have := heq a
    rw [eReal_6, ite_eq_left hd] at this
    exact EReal.bot_ne_coe _ this
  refine ⟨h, botValBotGt.eqTopIffLeIInf_2 ?_ fun a => ?_, fun x hx => ?_, fun a => ⟨fin a, ?_⟩⟩
  · simpa only [L.eRealEqLab_2, EReal.coe_le_coe_iff] using hle ⊤
  · simpa only [heq, EReal.coe_le_coe_iff] using L.eRealLeLab (ν := ν) (z := z) hValuePos_4.le (h.step a)
  · simpa only [L.eRealEqLab hx, EReal.coe_le_coe_iff] using hle x
  · simpa only [L.eRealEqLab (fin a), EReal.coe_eq_coe_iff] using heq a

end SubBoundedLatticeHomData

end ArithmeticProofFramework.ResidueGeometry

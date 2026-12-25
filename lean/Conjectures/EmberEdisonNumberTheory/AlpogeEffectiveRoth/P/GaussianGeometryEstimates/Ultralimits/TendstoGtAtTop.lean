module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.InfFin
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.OfDiscreteIndepFun

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

theorem valuationSubringInProof.SubringLamCondition.tendstoGtLog {R : UltrafilterFilterAtTopUniformOnData} {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := h.2.1.filterGtLog.1

theorem valuationSubringInProof.SubringLamCondition.logPos_7 {R : UltrafilterFilterAtTopUniformOnData} {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun _ hi => Real.log_pos (by exact_mod_cast hi)

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)

theorem tendstoGtLam_18 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendstoGtLam_2).mono_left R.hU

theorem lamBound_22 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.tendstoGtLam_18.eventually_ge_atTop 1).and (R.tendstoFilter.eventually_ge_atTop 1)

theorem tendstoGtLam_14 {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine (h.tendstoGtLog.mul hf).congr' ?_
  filter_upwards [h.logPos_7, S.lamBound_22] with i hu ⟨h₁, h₂⟩
  field_simp

theorem tendstoGtLam_17 {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div h.tendstoGtLog hd.ne').congr' ?_
  filter_upwards [h.logPos_7, S.lamBound_22] with i hu ⟨h₁, h₂⟩
  simp only [Pi.div_apply]
  field_simp

variable {S}
theorem InlCondition.tendstoGtLam_23 {x : S.X} {y} (h : S.InlCondition y x.1) :
    Tendsto (fun i => RadialMetricAction.radius (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (idealEqLog x)) := (InlCondition.tendstoGtLam h).1

theorem InlCondition.tendstoGtDist_5 {x z : S.X} {y y'} (h : S.InlCondition y x.1) (h' : S.InlCondition y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := InlCondition.tendstoGtDist h h'

theorem inlConditionEqSupportMonomial_2 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBoundedAtImInftyGtModularForm a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.InlCondition y x.1 ∧ S.ht y = S.D x ∧ ∀ i, BinaryForms.IsIntegerStepWithin (y i) (c * S.lam i) := by
  obtain ⟨y, hy, ht, int⟩ := S.inlConditionEqSupportMonomial (a := c) (x := x) (lamInProof_5.mono hx hc)
  refine ⟨y, hy, ht, fun i => ?_⟩
  have := int i
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] at this

theorem mulMembership_8 (a : ℝ≥0) (x : S.X) : S.inlConditionLeDist a x ∈ S.isBoundedAtImInftyGtModularForm (2 * a) := S.filterMemLam a x.1 x.2

namespace MetricSpaceBotGtMulActionRepData.ModelCondition
variable {v : S.MetricSpaceBotGtMulActionRepData} (h : v.ModelCondition)
include h

theorem valueEqZero_242 (p : v.B) : v.limUnderAtTop 0 p = 0 := by
  simpa [MetricSpaceZeroMulActionCombClass.zero_smul'] using h.natAbsEqMul 0 0 p

theorem subLeDist_32 (x y : S.X) (p q : v.B) :
    v.limUnderAtTop x p - v.limUnderAtTop y q ≤ dist x y * dist p (v.ν 0) + idealEqLog y * dist p q := by
  have h₁ := h.subLeDist_3 x y p (v.ν 0)
  have h₂ := h.subLeDist_3 y 0 p q
  rw [h.valueEqZero_54, h.valueEqZero_54] at h₁
  rw [h.valueEqZero_242, h.valueEqZero_242] at h₂
  rw [idealEqLog]
  linarith

theorem tendstoGtLam_9 {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.limUnderAtTop (x a) (p a)) l (𝓝 (v.limUnderAtTop x₀ p₀)) := by
  have derivationRatFunc_2 := tendsto_iff_dist_tendsto_zero.1 hx
  have dp := tendsto_iff_dist_tendsto_zero.1 hp
  have up := (derivationRatFunc_2.mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add (dp.const_mul (idealEqLog x₀))
  have low := (derivationRatFunc_2.mul_const (dist p₀ (v.ν 0))).add ((hx.dist (tendsto_const_nhds (x := 0))).mul dp)
  simp only [zero_mul, mul_zero, add_zero] at up low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using low.const_sub (v.limUnderAtTop x₀ p₀))
    (by simpa using up.const_add (v.limUnderAtTop x₀ p₀)) (fun a => ?_) fun a => ?_
  · have := h.subLeDist_32 x₀ (x a) p₀ (p a)
    rw [dist_comm x₀, dist_comm p₀ (p a), idealEqLog] at this
    linarith
  · linarith [h.subLeDist_32 (x a) x₀ (p a) p₀]

theorem continuousInProof_24 : Continuous v.ν :=
  (LipschitzWith.mk_one h.hDistBound).continuous

theorem tendstoGtAtTop_24 (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.limUnderAtTop (S.inlConditionLeDist a y) (v.ν (ξ • S.inlConditionLeDist a z))) atTop (𝓝 (v.limUnderAtTop y (v.ν (ξ • z)))) :=
  h.tendstoGtLam_9 (S.tendstoGtAtTop_11 y) ((h.continuousInProof_24.tendsto _).comp
    ((MetricSpaceZeroMulActionCombClass.continuousGe_3.tendsto (ξ, z)).comp (tendsto_const_nhds.prodMk_nhds (S.tendstoGtAtTop_11 z))))
end MetricSpaceBotGtMulActionRepData.ModelCondition
end IndepCondition

end ArithmeticProofFramework.Ultralimits

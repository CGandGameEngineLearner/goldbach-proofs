module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.Dense
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

namespace T2SpaceCeilNatCastTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {y : M.F} {ρ ρ' : ℕ}

theorem topLeIffAnti (h : BinaryForms.IsIntegerStepWithin y ρ) (hρ : ρ ≤ ρ') : BinaryForms.IsIntegerStepWithin y ρ' := by
  have hLamBound_4 : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  refine ⟨h.1, top_le_iff.1 (h.2.1 ▸ y.anti (neg_le_neg hLamBound_4)), le_bot_iff.1 (h.2.2 ▸ y.anti ?_)⟩
  linarith

theorem mapTopMapBot {A : GaussianGeometry K} {y : A.M.F} (h : BinaryForms.IsIntegerStepWithin y ρ) (g : subgroupEquiv) : BinaryForms.IsIntegerStepWithin (A.actFiltration g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [A.stepEqAct, A.stepEqAct, ← h.1 a]
  · rw [A.stepEqAct, h.2.1]; exact map_top _
  · rw [A.stepEqAct, h.2.2]; exact map_bot _

theorem lamInProof_33 {A : ArithmeticGaussianGeometry} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hc : c ≤ c') :
    A.SubmoduleSubmoduleConditionCondition_2 lam c' y := fun i => ⟨(h i).1, topLeIffAnti (h i).2 (Nat.mul_le_mul_right _ hc)⟩

theorem lamGt_11 {A : ArithmeticGaussianGeometry} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (g : ProjectiveVarietiesImpl) :
    A.SubmoduleSubmoduleConditionCondition_2 lam c fun i => A.toGaussianGeometry.actFiltration (g i) (y i) := fun i => ⟨(h i).1.valuationStrictBound _, mapTopMapBot (h i).2 _⟩
end T2SpaceCeilNatCastTheory

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)

theorem tendstoGtLam_3 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoGtLam_2.mono_left R.hU)

theorem lamBound_3 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.tendstoGtLam_3.eventually_ge_atTop 1

theorem lamLePow_3 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.lamLeExp, UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_ge_atTop 1] with i hi hJImpl
  constructor
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  · simpa using Real.rpow_le_rpow_of_exponent_le hJImpl (show (1 / 10 : ℝ) ≤ 1 by norm_num)

variable {S}
theorem InlCondition.lamIdentity_17 {x : S.filterInProof_6} {y : ℕ → S.A.M.F} (h : S.InlCondition y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), BinaryForms.IsIntegerStepWithin (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.InlCondition y' x ∧ (∀ i, BinaryForms.IsIntegerStepWithin (y' i) (ρ i)) ∧ S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have factorialBound : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine IsBigO.of_bound c ?_
    filter_upwards [S.lamLePow_3, S.lamBound_3] with i hi h1
    have h₁ : (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
    have h₂ : (S.lam i : ℝ) ≤ ‖R.J i ^ (1 / 10 : ℝ)‖ := le_trans (by nlinarith) (hi.1.trans (le_abs_self _))
    rw [Real.norm_natCast]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  obtain ⟨y', adm, lab, e⟩ := supportMonomialIdentity y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) factorialBound h.1.mean h.1.height
  refine ⟨y', h.rootFilter adm (tendsto_const_nhds.congr' ?_), lab,
    fun i => ⟨adm.fin i, T2SpaceCeilNatCastTheory.topLeIffAnti (lab i) (hρ i)⟩, e⟩
  filter_upwards [e] with i hi
  rw [hi, dist_self, zero_div]

theorem lamIdentity_37 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBoundedAtImInftyGtModularForm a) :
    ∃ y, S.InlCondition y x.1 ∧ S.ht y = S.D x ∧ S.A.SubmoduleSubmoduleConditionCondition_2 S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, h, hD, lab⟩ := S.inlConditionEqSupportMonomial hx
  refine ⟨y, h, hD, fun i => ⟨h.1.fin i, T2SpaceCeilNatCastTheory.topLeIffAnti (lab i) (Nat.ceil_le.2 ?_)⟩⟩
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)

theorem lamIdentity_18 {x z : S.X} (hx : x ∈ ⋃ a, S.isBoundedAtImInftyGtModularForm a) (hz : z ∈ ⋃ a, S.isBoundedAtImInftyGtModularForm a) :
    ∃ c y y', 1 ≤ c ∧ S.InlCondition y x.1 ∧ S.InlCondition y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y ∧ S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y' := by
  obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, h, hD, sl⟩ := lamIdentity_37 hx
  obtain ⟨y', h', hD', sl'⟩ := lamIdentity_37 hz
  exact ⟨⌈(a : ℝ)⌉₊ + ⌈(a' : ℝ)⌉₊ + 1, y, y', by omega, h, h', hD, hD', T2SpaceCeilNatCastTheory.lamInProof_33 sl (by omega),
    T2SpaceCeilNatCastTheory.lamInProof_33 sl' (by omega)⟩

theorem xMembership_15 {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.InlCondition y x.1) (sl : S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y) :
    x ∈ ⋃ a, S.isBoundedAtImInftyGtModularForm a := by
  refine Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => ?_⟩
  have := (sl i).2
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast]

theorem continuousExtOnEq {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.InlCondition y x.1 → S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  refine congrFun (Continuous.ext_on S.denseInProof_11 hf hg fun x hx => ?_) x
  obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := lamIdentity_18 hx hx
  exact h x c y hy sl

theorem continuousExtOnEq_2 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.InlCondition y x.1 → S.InlCondition y' z.1 → S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y →
      S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  refine congrFun (Continuous.ext_on (S.denseInProof_11.prod S.denseInProof_11) hf hg fun p hp => ?_) (x, z)
  obtain ⟨c, y, y', -, hy, hy', -, -, sl, sl'⟩ := lamIdentity_18 hp.1 hp.2
  exact h p.1 p.2 c y y' hy hy' sl sl'

theorem isometryGt (g : ProjectiveVarietiesImpl) : Isometry fun x : S.X => g • x := Isometry.of_dist_eq fun x z => by
  have e : ∀ x z : S.X, MetricSpaceZeroMulActionCombClass.matrixInProof (g • x) (g • z) = MetricSpaceZeroMulActionCombClass.matrixInProof x z := fun x z => S.matrixIdentity_389 g x.1 z.1
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricSpaceZeroMulActionCombClass.distEqSubmodule, MetricSpaceZeroMulActionCombClass.distEqSubmodule, e, e, e]

theorem MetricSpaceBotGtMulActionRepData.ModelCondition.continuousInProof_27 {v : S.MetricSpaceBotGtMulActionRepData} (h : v.ModelCondition) : Continuous v.ν :=
  (LipschitzWith.of_dist_le' (K := 1) fun x y => by simpa using h.hDistBound x y).continuous
end IndepCondition

end ArithmeticProofFramework.Ultralimits

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.RepFactorization
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.XIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction OfBoundTransIsLittleOTheory
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
private theorem inlConditionIdentity_4 (x : S.X) : {r | ∃ y, S.InlCondition y x.1 ∧ r = S.ht y}.Nonempty :=
  ⟨_, _, S.inlConditionRep x, rfl⟩
private theorem inlConditionIdentity_5 (x : S.X) : ∀ r ∈ {r | ∃ y, S.InlCondition y x.1 ∧ r = S.ht y}, 0 ≤ r := by
  rintro _ ⟨y, h, rfl⟩
  exact (IntegralIdentityLogCondition.tendstoBound_3 h.1).2

theorem csInfLeInlConditionLe {x : S.X} {y} (h : S.InlCondition y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, S.inlConditionIdentity_5 x⟩ ⟨y, h, rfl⟩
theorem inlConditionIdentity (x : S.X) : ∃ y, S.InlCondition y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, rep, le⟩ := cBound_9 (S.inlConditionRep x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y, rep, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (S.inlConditionIdentity_4 x) (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y, rep, (dist_self _).trans_lt hε, lt⟩
  exact ⟨y, rep, le.antisymm (S.csInfLeInlConditionLe rep)⟩
theorem inlConditionEqSupportMonomial {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBoundedAtImInftyGtModularForm a) :
    ∃ y, S.InlCondition y x.1 ∧ S.ht y = S.D x ∧ ∀ i, BinaryForms.IsIntegerStepWithin (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, rep, least⟩ := S.inlConditionIdentity x
  obtain ⟨y', coeffEqAeval, le, lab⟩ := existsLabRange rep (n := fun i => ⌈(a : ℝ) * S.lam i⌉₊)
    (TransIsBigOCeilLtAddOneTheory.addEqFilter (fun i => by positivity) ((TransIsBigOCeilLtAddOneTheory.lamEqFilter S).const_mul_left a) 0)
    fun ε hε => ⟨a, x.1, hx, (dist_self _).trans_lt hε, .of_forall fun _ => le_rfl⟩
  exact ⟨y', coeffEqAeval, (le.trans_eq least).antisymm (S.csInfLeInlConditionLe coeffEqAeval), lab⟩
theorem valueNonneg_4 (x : S.X) : 0 ≤ S.D x := le_csInf (S.inlConditionIdentity_4 x) (S.inlConditionIdentity_5 x)
private theorem mulBoundInProof_193 (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, rep, least⟩ := S.inlConditionIdentity x
  obtain ⟨y', coeffEqAeval, le, -⟩ := rep.smul t
  exact (S.csInfLeInlConditionLe (x := t • x) coeffEqAeval).trans (least ▸ le)
theorem natAbsEqMul_2 (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine (S.mulBoundInProof_193 t x).antisymm ?_
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [NNReal.coe_zero, zero_mul] using S.valueNonneg_4 _
  · have back := S.mulBoundInProof_193 t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    exact (le_inv_mul_iff₀ (NNReal.coe_pos.2 ht.bot_lt)).1 back
private theorem repLeastLe_2 (g : ProjectiveVarietiesImpl) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.inlConditionIdentity x
  exact (S.csInfLeInlConditionLe (x := g • x) (rep.valuationStrictBound g).1).trans_eq ((rep.valuationStrictBound g).2.trans least)
theorem antisymmInvSmulSmulEq (g : ProjectiveVarietiesImpl) (x : S.X) : S.D (g • x) = S.D x :=
  (S.repLeastLe_2 g x).antisymm (by simpa only [inv_smul_smul] using S.repLeastLe_2 g⁻¹ (g • x))
theorem addBound_47 (x z : S.X) : S.D (x ⊞ z) ≤ S.D x + S.D z := by
  obtain ⟨y, rep, least⟩ := S.inlConditionIdentity x
  obtain ⟨y', coeffEqAeval, hLeast_10⟩ := S.inlConditionIdentity z
  exact (S.csInfLeInlConditionLe (x := x ⊞ z) (rep.box coeffEqAeval).1).trans (least ▸ hLeast_10 ▸ (rep.box coeffEqAeval).2)
theorem lowerSemicontinuousInProof : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, rep, le⟩ := cBound_9 (S.inlConditionRep x) (c := c) fun ε hε => by
    obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y, rep, least⟩ := S.inlConditionIdentity z
    exact ⟨z.1, z.2, y, rep, close, (least.trans_le hz).trans_lt (lt_add_of_pos_right c hε)⟩
  exact (S.csInfLeInlConditionLe rep).trans le
theorem repLeastLe (a : ℝ≥0) (x : S.X) : S.D (S.inlConditionLeDist a x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.inlConditionIdentity x
  obtain ⟨y', coeffEqAeval, le, -⟩ := rep.inlConditionLeDist a
  exact (S.csInfLeInlConditionLe (x := S.inlConditionLeDist a x) coeffEqAeval).trans (le.trans_eq least)
theorem shortLipschitzWithLe (a : ℝ≥0) (x : S.X) : idealEqLog (S.inlConditionLeDist a x) ≤ idealEqLog x := by
  have short := (lipschitzWithInProof_6 S a).dist_le_mul x.1 0
  rwa [xIdentity_56 repEqZero_2 (.of_forall fun _ => TransIsBigOCeilLtAddOneTheory.existsFilter_2 _), NNReal.coe_one, one_mul] at short
theorem tendstoGtAtTop_11 (x : S.X) : Tendsto (fun a => S.inlConditionLeDist a x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  filter_upwards [eventually_ge_atTop (a + 1)] with a' ha'
  have short := (lipschitzWithInProof_6 S a').dist_le_mul x.1 x'
  rw [xIdentity_65 ha ha', NNReal.coe_one, one_mul] at short
  change dist (S.filterInProof_12 a' x.1) x.1 < ε
  linarith [dist_triangle_right (S.filterInProof_12 a' x.1) x.1 x']
theorem denseInProof_11 : Dense (⋃ a, S.isBoundedAtImInftyGtModularForm a) := fun x =>
  mem_closure_of_tendsto (S.tendstoGtAtTop_11 x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.filterMemLam a x.1 x.2⟩)
end IndepCondition

end ArithmeticProofFramework.Ultralimits

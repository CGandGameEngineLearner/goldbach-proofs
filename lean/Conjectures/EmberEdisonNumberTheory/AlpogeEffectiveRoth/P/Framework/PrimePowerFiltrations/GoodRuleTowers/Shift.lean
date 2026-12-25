module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.IsAdmissibleWindow

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}

section PlaceSumIdentityCondition
variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
private theorem invFunInProof_2 (v : OnePoint (ZMod p)) : Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (onePointEmbedding p v) = v :=
  Function.leftInverse_invFun (onePointEmbedding p).injective v
theorem memMapInvFunEq (h : ∀ v ∈ C, z v = z' v) : fibZMod p C z s = fibZMod p C z' s :=
  rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvImpl
    rw [invFunInProof_2, h w hw]
theorem distBound_33 : dist (fibZMod p C z s) (fibZMod p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  refine (distBound_8 p _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, invFunInProof_2]
theorem sumBound_10 (u : M.F) : ∑ v ∈ C, conePairing (z v) u ≤ conePairing (fibZMod p C z s) u := by
  refine (matrixBound_6 p _ _ _ u).trans_eq' ?_
  simp only [Finset.sum_map, invFunInProof_2]
private theorem invFunInProof {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, RadialMetricAction.IdealIndRenameBindData n n' (z v)) :
    ∀ v ∈ C.map (onePointEmbedding p), L2Filtration.PairingsCancelOnSteps n n' (z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) := fun v hvImpl => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvImpl
  rw [invFunInProof_2]
  exact (L2Filtration.IsOpposite.sEqStep hn _).2 (hk w hw)
theorem invFunCard {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, RadialMetricAction.IdealIndRenameBindData n n' (z v)) :
    RadialMetricAction.IdealIndRenameBindData n n' (fibZMod p C z s) :=
  (L2Filtration.IsOpposite.sEqStep hn _).1 (onePointLab p _ _ _ hn (invFunInProof C hn hk))
theorem cardIdentity_36 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, RadialMetricAction.IdealIndRenameBindData n n' (z v)) (c : ℝ≥0) :
    fibZMod p C (fun v => z v ⊞₂ c • n) s = fibZMod p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  refine (sumIdentity_6 p _ _ _ hn (invFunInProof C hn hk) fun _ => c).trans ?_
  rw [Finset.sum_const, Finset.card_map, nsmul_eq_mul]
  rfl
end PlaceSumIdentityCondition

structure KeepKeepData (n₀ n₀' n₁ n₁' : M.F) : Prop where
  hValueEqZero_7 : n₀ ⊞₂ n₀' = 0
  hValueEqZero_2 : n₁ ⊞₂ n₁' = 0
  keep : RadialMetricAction.IdealIndRenameBindData n₀ n₀' n₁
def KeepCondition (n₀ n₀' n₁ n₁' x : M.F) : Prop := RadialMetricAction.IdealIndRenameBindData n₀ n₀' x ∧ RadialMetricAction.IdealIndRenameBindData n₁ n₁' x

namespace KeepKeepData
variable {n₀ n₀' n₁ n₁' x y : M.F} (T : KeepKeepData n₀ n₀' n₁ n₁')
include T
theorem boxOnePoint (hx : KeepCondition n₀ n₀' n₁ n₁' x) (hy : KeepCondition n₀ n₀' n₁ n₁' y) : KeepCondition n₀ n₀' n₁ n₁' (x ⊞₂ y) :=
  ⟨.box T.hValueEqZero_7 hx.1 hy.1, .box T.hValueEqZero_2 hx.2 hy.2⟩
theorem boxKeep {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, KeepCondition n₀ n₀' n₁ n₁' (z v)) (s) : KeepCondition n₀ n₀' n₁ n₁' (fibZMod p C z s) :=
  ⟨invFunCard C s T.hValueEqZero_7 fun v hvImpl => (hz v hvImpl).1, invFunCard C s T.hValueEqZero_2 fun v hvImpl => (hz v hvImpl).2⟩
private theorem boxKeep_2 (hx : RadialMetricAction.IdealIndRenameBindData n₀ n₀' x) (c : ℝ≥0) : RadialMetricAction.IdealIndRenameBindData n₀ n₀' (x ⊞₂ c • n₁) :=
  .box T.hValueEqZero_7 hx (T.keep.smul c)
theorem shift (hx : RadialMetricAction.IdealIndRenameBindData n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [boxIdentity, boxMidIdentityEq (c • n₀), IdealIndRenameBindData.elimInProof (valueEqZero_12 T.hValueEqZero_7 c) (hx.stepCondition c) ((T.keep.smul c).stepCondition c)]
theorem elimInProof (hx : KeepCondition n₀ n₀' n₁ n₁' x) (hy : KeepCondition n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (T.boxOnePoint hx hy).1, T.shift hy.1, IdealIndRenameBindData.elimInProof (valueEqZero_12 T.hValueEqZero_2 c) (hx.2.stepCondition c) (hy.2.stepCondition c),
    IdealIndRenameBindData.elimInProof (valueEqZero_12 T.hValueEqZero_7 c) (hx.1.stepCondition c) ((T.boxKeep_2 hy.1 c).stepCondition c)]
theorem distBound (hx : KeepCondition n₀ n₀' n₁ n₁' x) (hy : KeepCondition n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1,
    IdealIndRenameBindData.distBound (valueEqZero_12 T.hValueEqZero_7 c) ((T.boxKeep_2 hx.1 c).stepCondition c) ((T.boxKeep_2 hy.1 c).stepCondition c),
    IdealIndRenameBindData.distBound (valueEqZero_12 T.hValueEqZero_2 c) (hx.2.stepCondition c) (hy.2.stepCondition c)]
theorem shiftElimEq (hx : KeepCondition n₀ n₀' n₁ n₁' x) (hy : KeepCondition n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (T.boxOnePoint hx hy).1, IdealIndRenameBindData.elimInProof (valueEqZero_12 T.hValueEqZero_2 c) (hx.2.stepCondition c) (hy.2.stepCondition c),
    boxMidIdentityEq x (y ⊞₂ c • n₁),
    IdealIndRenameBindData.elimInProof (valueEqZero_12 T.hValueEqZero_7 c) ((T.boxKeep_2 hy.1 c).stepCondition c) (hx.1.stepCondition c), boxMidIdentityEq (c • n₀) x,
    boxMidIdentityEq (c • n₁) y, boxMidIdentityEq]
theorem topSetoidMembershipEq (hx : RadialMetricAction.IdealIndRenameBindData n₀ n₀' x) : conePairing x (n₀ ⊞₂ n₁) = conePairing x n₀ + conePairing x n₁ := by
  rw [boxMidIdentityEq, IdealIndRenameBindData.matrixBound T.hValueEqZero_7 T.keep hx, add_comm]
theorem cardIdentity_31 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, KeepCondition n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    fibZMod p C (fun v => z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = fibZMod p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [memMapInvFunEq C s fun v hvImpl => T.shift (hz v hvImpl).1 c, cardIdentity_36 C s T.hValueEqZero_7 fun v hvImpl => T.boxKeep_2 (hz v hvImpl).1 c,
    cardIdentity_36 C s T.hValueEqZero_2 fun v hvImpl => (hz v hvImpl).2, T.shift (T.boxKeep hz s).1]
end KeepKeepData

theorem valueEqZero_115 {n n' : M.F} (hn : n ⊞₂ n' = 0) {C : Finset (OnePoint (ZMod p))}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, conePairing (z v) n = 0 ∧ conePairing (z v) n' = 0) (s) : conePairing (fibZMod p C z s) n = 0 := by
  have a := sumBound_10 (z := z) C s n
  have b := sumBound_10 (z := z) C s n'
  rw [Finset.sum_eq_zero fun v hvImpl => (h v hvImpl).1] at a
  rw [Finset.sum_eq_zero fun v hvImpl => (h v hvImpl).2] at b
  linarith [matrixNonpos_2 hn (fibZMod p C z s)]

theorem constMeasure : IsBoundedWeight p 0 := IsBoundedWeight.const 0
theorem integrableGtGaussianReal {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨measurableGtENNReal, c, hc⟩ := h.mul h'
  refine Integrable.of_bound (C := c) (measurable_coe_nnreal_real.comp measurableGtENNReal).aestronglyMeasurable ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae m from hm] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hc ⟨μ, hμ, rfl⟩

section WeightedProjectiveModel
variable (B : WeightedProjectiveModel p M) {d d' : FpSpace p} {a b a' b' : ℝ → ℝ≥0}
theorem valueEqZero_25 (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.smulEq constMeasure 0 hd
theorem distIdentity_42 (ha : IsBoundedWeight p a) (ha' : IsBoundedWeight p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i := fun {a b} (ha : IsBoundedWeight p a) (hb : IsBoundedWeight p b) => integrableGtGaussianReal B.icoEqZero ha hb
  rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, B.matrixEqIntegral ha ha hd, B.matrixEqIntegral ha' ha' hd, B.matrixEqIntegral ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul]
  exact (integral_sub ((i ha ha).add (i ha' ha')) ((i ha ha').const_mul 2)).symm.trans
    (integral_congr_ae (.of_forall fun μ => by simp only [Pi.add_apply]; ring))
private theorem constMeasureSmulEq (hd : d ≠ 0) : SmulBoxSpanDisjointUnionRightData {x | ∃ a, IsBoundedWeight p a ∧ B.F a d = x} where
  zero := ⟨0, constMeasure, valueEqZero_25 B hd⟩
  smul := by rintro c _ ⟨a, ha, rfl⟩; exact ⟨_, ha.smul c, B.smulEq ha c hd⟩
  box := by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨_, ha.add hb, B.addIdentity_13 ha hb hd⟩
theorem distIdentity_33 (hd : LinearIndependent (ZMod p) ![d, d']) (ha : IsBoundedWeight p a) (hb : IsBoundedWeight p b)
    (ha' : IsBoundedWeight p a') (hb' : IsBoundedWeight p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 :=
  (distIdentity_39 (constMeasureSmulEq B (hd.ne_zero 0)) (constMeasureSmulEq B (hd.ne_zero 1))
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact B.matrixEqZero_7 ha hb hd)
    ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩).1
end WeightedProjectiveModel

end ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory

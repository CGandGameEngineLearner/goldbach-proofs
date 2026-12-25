module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.FrangeAct

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (a b c : M.F)

theorem subfieldEqA : onePointZMod_8 a b c (0 : PrimeFieldClosure p) = a := ite_eq_left rfl
theorem subfieldEqB : onePointZMod_8 a b c (1 : PrimeFieldClosure p) = b := by simp [onePointZMod_8]
theorem onePointEqC : onePointZMod_8 a b c ∞ = c := by simp [onePointZMod_8]
theorem subfieldIff_4 {P : OnePoint (PrimeFieldClosure p) → Prop} : (∀ v ∈ onePointZMod_3 p, P v) ↔ P (0 : PrimeFieldClosure p) ∧ P (1 : PrimeFieldClosure p) ∧ P ∞ := by
  simp only [onePointZMod_3, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]

abbrev elimBoundMembership (s : OnePoint (PrimeFieldClosure p)) : M.F := frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 a b c) s

theorem subfieldIdentity_7 (s : PrimeFieldClosure p) : elimBoundMembership b a c (1 - s : PrimeFieldClosure p) = elimBoundMembership a b c s := by
  classical
  let γ : GL (Fin 2) (PrimeFieldClosure p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have fin : ∀ t : PrimeFieldClosure p, γ • (t : OnePoint (PrimeFieldClosure p)) = (1 - t : PrimeFieldClosure p) := fun t => by
    simp [γ, OnePoint.smul_some_eq_ite, neg_add_eq_sub]
  have e₀ : γ • ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = (1 : PrimeFieldClosure p) := by rw [fin, sub_zero]
  have e₁ : γ • ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = (0 : PrimeFieldClosure p) := by rw [fin, sub_self]
  have e : γ • (∞ : OnePoint (PrimeFieldClosure p)) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (onePointZMod_3 p).image (γ • ·) = onePointZMod_3 p := by
    simp only [onePointZMod_3, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  rw [elimBoundMembership, elimBoundMembership, ← imageIdentity p _ (onePointZMod_8 a b c) s γ, nodes, fin]
  refine rangeConditionOnePointEq p _ _ _ _ (subfieldIff_4.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e₁.symm, subfieldEqA, subfieldEqB]
  · rw [inv_smul_eq_iff.2 e₀.symm, subfieldEqA, subfieldEqB]
  · rw [inv_smul_eq_iff.2 e.symm, onePointEqC, onePointEqC]

section DerivationParCondition
variable {a b c} {N : MatrixZModCondition M} (ha : N.DifferentiableOnIccCondition a) (hb : N.DifferentiableOnIccCondition b) (hc : N.DifferentiableOnIccCondition c) (s : OnePoint (PrimeFieldClosure p))
include ha hb hc
private theorem subfieldIffTopMem : ∀ v ∈ onePointZMod_3 p, N.DifferentiableOnIccCondition (onePointZMod_8 a b c v) :=
  subfieldIff_4.2 ⟨by rwa [subfieldEqA], by rwa [subfieldEqB], by rwa [onePointEqC]⟩
theorem topKeep : N.DifferentiableOnIccCondition (elimBoundMembership a b c s) := onePointLab p _ _ s N.topInProof (subfieldIffTopMem ha hb hc)
theorem keepSumIdentityEq : elimBoundMembership a b (c ⊞₂ N.up) s = elimBoundMembership a b c s ⊞₂ N.up := by
  classical
  have keep := sumIdentity_6 p _ _ s N.topInProof (subfieldIffTopMem ha hb hc) fun v => if v = ∞ then 1 else 0
  rw [Finset.sum_ite_eq', ite_eq_left (by simp [onePointZMod_3]), one_smul] at keep
  refine (rangeConditionOnePointEq p _ _ _ _ (subfieldIff_4.2 ⟨?_, ?_, ?_⟩)).trans keep
  · rw [subfieldEqA, subfieldEqA, ite_eq_right (OnePoint.coe_ne_infty _), RadialMetricAction.valueEqZero_3, boxEqTop]
  · rw [subfieldEqB, subfieldEqB, ite_eq_right (OnePoint.coe_ne_infty _), RadialMetricAction.valueEqZero_3, boxEqTop]
  · rw [onePointEqC, onePointEqC, ite_eq_left rfl, one_smul]
end DerivationParCondition

theorem actSubfieldIffEq {m : ℕ} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m M κ) (g : stableGLModPow p m) (s : OnePoint (PrimeFieldClosure p)) :
    X.a g • elimBoundMembership a b c s = elimBoundMembership (X.a g • a) (X.a g • b) (X.a g • c) s := by
  refine (appRangeCondition p _ _ s (X.act.hom g) (X.act.logLeNatAbs g Unit)).symm.trans
    (rangeConditionOnePointEq p _ _ _ _ (subfieldIff_4.2 ⟨?_, ?_, ?_⟩))
  · rw [subfieldEqA, subfieldEqA]; rfl
  · rw [subfieldEqB, subfieldEqB]; rfl
  · rw [onePointEqC, onePointEqC]; rfl

end ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory

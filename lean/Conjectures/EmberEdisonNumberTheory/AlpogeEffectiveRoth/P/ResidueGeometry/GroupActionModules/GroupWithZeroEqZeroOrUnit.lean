module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.SubfieldSubmoduleCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.TorEraseNe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

namespace SubfieldActSubgroupZModModulesData
open Classical in
def gam (a : ℕ) (u : VectorModPow p m) (D : ℕ) (t : PrimeFieldClosure p) : subgroupInProof_17 (Ω.Sub Unit) :=
  if h : t = 0 then 1 else subgroupSub ((X.nlImpl a).tor p D (Units.mk0 t h))⁻¹ * X.a (submoduleInProof_42 a u) *
    subgroupSub ((X.nlImpl a).tor p D (Units.mk0 t h))
theorem gamEqOne (a : ℕ) (u : VectorModPow p m) (D : ℕ) : X.gam a u D 0 = 1 := dite_eq_left rfl
private theorem gamEqTor_2 (a : ℕ) (u : VectorModPow p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.gam a u D t = subgroupSub ((X.nlImpl a).tor p D t)⁻¹ * X.a (submoduleInProof_42 a u) * subgroupSub ((X.nlImpl a).tor p D t) := by
  rw [gam, dite_eq_right t.ne_zero, Units.mk0_val]
theorem gamEqOne_2 (a D : ℕ) (t : PrimeFieldClosure p) : X.gam a 0 D t = 1 := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · exact X.gamEqOne a 0 D
  · rw [gamEqTor_2, submoduleEqZ, map_one, mul_one, map_inv, inv_mul_cancel]
theorem gamIdentity_7 (a : ℕ) (u u' : VectorModPow p m) (D : ℕ) (t : PrimeFieldClosure p) :
    X.gam a (u + u') D t = X.gam a u D t * X.gam a u' D t := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · simp only [gamEqOne, mul_one]
  · simp only [gamEqTor_2, submoduleIdentity_21, map_mul, map_inv subgroupSub]
    group
theorem torEqGam (a : ℕ) (u : VectorModPow p m) (D : ℕ) (r : (PrimeFieldClosure p)ˣ) (t : PrimeFieldClosure p) :
    subgroupSub ((X.nlImpl a).tor p D r)⁻¹ * X.gam a u D t * subgroupSub ((X.nlImpl a).tor p D r) = X.gam a u D (r * t) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [mul_zero, gamEqOne, mul_one, map_inv, inv_mul_cancel]
  · rw [← Units.val_mul, mul_comm r t]
    simp only [gamEqTor_2, map_mul, map_inv subgroupSub]
    group
private theorem gamEqTor (a : ℕ) (u : VectorModPow p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) {N : subringInProof_5 p m} (h : ModulesCondition N)
    (hN : ConstantHAbcStatementCondition (Finsupp.single a 1) N) :
    X.gam a u D t • X.ζ N = subgroupSub ((X.nlImpl a).tor p D t)⁻¹ • X.ζ (valuationStrictBound (submoduleInProof_42 a u) N) := by
  rw [gamEqTor_2, mul_smul, mul_smul, DisjointEraseApplyTheory.torEqY (n := X.nlImpl a) (X.powBoundInProof_24 h hN), X.zModSubfieldEq _ h]
theorem gamIdentity_10 (a : ℕ) (u : VectorModPow p m) (D : ℕ) (t : PrimeFieldClosure p) {N : subringInProof_5 p m} (h : ModulesCondition N) (hN : N ≤ hyp 1 a) :
    X.gam a u D t • X.ζ N = X.ζ N := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [gamEqOne, one_smul]
  · rw [X.gamEqTor a u D t h (DisjointEraseApplyTheory.finsuppSingle_15 hN), DisjointEraseApplyTheory.submoduleEqN u hN]
    exact DisjointEraseApplyTheory.torEqY_2 (X.powBoundInProof_24 h (DisjointEraseApplyTheory.finsuppSingle_15 hN)) D t

variable {i a b : ℕ} (hi : i ≤ m) (h : a ≠ b)
include h in
private theorem gamIdentity_35 (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : X.gam a (basisVec b) D t • X.ζ (primrecGtUnpair_2 i a b 0) = X.argInProof_4 i a b 1 D t ∧
    (X.gam a (basisVec b) D t)⁻¹ • X.ζ (primrecGtUnpair_2 i a b 0) = X.argInProof_4 i a b (-1) D t := by
  have key : ∀ q, X.gam a (q • basisVec b) D t • X.ζ (primrecGtUnpair_2 i a b 0) = X.argInProof_4 i a b q D t := fun q => by
    rw [X.gamEqTor _ _ _ _ (.inl (DisjointEraseApplyTheory.aevalIdentitySup _ _ _ _)) (DisjointEraseApplyTheory.zMod_93 _), DisjointEraseApplyTheory.submoduleEqAdd h, zero_add, argInProof_4]
  refine ⟨by simpa only [one_smul] using key 1, ?_⟩
  rw [← key, neg_smul, one_smul, inv_eq_of_mul_eq_one_right]
  rw [← gamIdentity_7, add_neg_cancel, gamEqOne_2]
private theorem mulEqTor_2 (s : ZMod (p ^ (m + 1))) (D : ℕ) (r t : (PrimeFieldClosure p)ˣ) :
    X.argInProof_4 i a b s D (t * r) = subgroupSub ((X.nlImpl a).tor p D r)⁻¹ • X.argInProof_4 i a b s D t := by
  simp only [argInProof_4, map_mul, mul_inv_rev, mul_smul]
include hi h
set_option linter.unusedSectionVars false in
theorem subringConditionFinsupp_2 {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) : X.SubringCondition_6 (Finsupp.single a 1) (primrecGtUnpair_2 i a b s) := DisjointEraseApplyTheory.subringConditionFinsupp_2 X h hs
theorem subringBGtSubmodule : X.SubfieldSubmoduleCondition i a b := DisjointEraseApplyTheory.subringBGtSubmodule X hi h
private theorem gamGt_5 (s t r : ι → (PrimeFieldClosure p)ˣ) (hr : ∀ x, (s x : PrimeFieldClosure p) + t x = r x) :
    AtTopCondition p (fun D x => ((X.gam a (basisVec b) D (t x))⁻¹ * X.gam a (basisVec b) D (r x) * (X.gam a (basisVec b) D (s x))⁻¹) •
      X.ζ (primrecGtUnpair_2 i a b 0)) fun _ _ => X.ζ (primrecGtUnpair_2 i a b 0) := by
  have one : ∀ x, ((s x / r x : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) + (t x / r x : (PrimeFieldClosure p)ˣ) = 1 := fun x => by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div, hr, div_self (r x).ne_zero]
  have base := (((X.subringBGtSubmodule hi h).comp fun _ x => ⟨(s x / r x, t x / r x), one x⟩).smul
    fun D x => subgroupSub ((X.nlImpl a).tor p D (r x))⁻¹).smul fun D x => (X.gam a (basisVec b) D (t x))⁻¹
  refine (AtTopCondition.of_eqImpl fun D x => ?_).trans (base.trans (.of_eqImpl fun D x => ?_))
  · have e := X.mulEqTor_2 (i := i) (a := a) (b := b) (-1) D (r x) (s x / r x)
    rw [div_mul_cancel] at e
    rw [mul_smul, mul_smul, (X.gamIdentity_35 h D (s x)).2, e, X.gamEqTor_2 a _ D (r x), mul_smul, mul_smul, map_inv subgroupSub,
      smul_inv_smul]
  · rw [← mulEqTor_2, div_mul_cancel, ← (X.gamIdentity_35 h D (t x)).1, inv_smul_smul]
theorem gamGt_2 (s t : ι → PrimeFieldClosure p) (hst : ∀ x, s x + t x ≠ 0) :
    AtTopCondition p (fun D x => ((X.gam a (basisVec b) D (t x))⁻¹ * X.gam a (basisVec b) D (s x + t x) * (X.gam a (basisVec b) D (s x))⁻¹) •
      X.ζ (primrecGtUnpair_2 i a b 0)) fun _ _ => X.ζ (primrecGtUnpair_2 i a b 0) := by
  refine AtTopCondition.finiteRangeBddAbove (fun x => s x = 0 ∨ t x = 0) fun J => ?_
  by_cases hJImpl : J
  · refine .of_eqImpl fun D x => ?_
    rcases x.2.mpr hJImpl with e | e <;> simp [e, gamEqOne]
  · have ne : ∀ x : {x // (s x = 0 ∨ t x = 0) = J}, s x ≠ 0 ∧ t x ≠ 0 := fun x => not_or.1 fun e => hJImpl (x.2.mp e)
    exact X.gamGt_5 hi h (fun x => .mk0 _ (ne x).1) (fun x => .mk0 _ (ne x).2) (fun x => .mk0 _ (hst x))
      fun _ => rfl
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules

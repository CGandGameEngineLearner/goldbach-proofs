module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.SubfieldActSubgroupZModModulesDataOver
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.CeilAnti
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FibreBounds.RelIndexIdentity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

namespace SubfieldActSubgroupZModModulesData
def argInProof_4 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : Ω.F :=
  subgroupSub ((X.nlImpl a).tor p D t)⁻¹ • X.ζ (primrecGtUnpair_2 i a b s)
def SubfieldSubmoduleCondition (i a b : ℕ) : Prop :=
  AtTopCondition p (ι := {q : (PrimeFieldClosure p)ˣ × (PrimeFieldClosure p)ˣ // (q.1 : PrimeFieldClosure p) + q.2 = 1})
    (fun D q => X.a (submoduleInProof_42 a (basisVec b)) • X.argInProof_4 i a b (-1) D q.1.1) fun D q => X.argInProof_4 i a b 1 D q.1.2

theorem subringConditionFinsupp_3 {a b : ℕ} (h : a ≠ b) {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) :
    X.SubringCondition_6 (Finsupp.single a 1) (primrecGtUnpair_2 0 a b s) := by
  obtain ⟨u, rfl⟩ := hs
  have one : X.SubringCondition_6 (Finsupp.single a 1) (primrecGtUnpair_2 0 a b 1) := ⟨1, .of_forall fun D _ => ValNegFgSpanSingletonTheory.polynomialInProof_29 X h D⟩
  have existsMatrixFull := one.map (finsuppLapply_5 u b _) (.inl (ValNegFgSpanSingletonTheory.aevalIdentitySup 0 1))
  rwa [ValNegFgSpanSingletonTheory.finsuppLapplyEqMul h, one_mul] at existsMatrixFull
theorem ofForallSubmoduleTor {a b : ℕ} (h : a ≠ b) : X.SubfieldSubmoduleCondition 0 a b :=
  ⟨6, .of_forall fun D q => ValNegFgSpanSingletonTheory.submoduleTor X h D q.2⟩
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules

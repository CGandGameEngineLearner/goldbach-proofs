import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

theorem spanIdentityNotMemErase : PrimeNeZeroCondition_6 := by
  intro p _ _ W _ σ Γ _ _ Z x s i hZImpl hx hi
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership hZImpl hx
  rw [← spanIdentity_4 spanInProof_19 (s.notMem_erase i) fun j _ => hmem j, Finset.insert_erase hi]

end Arithmetic.E.DenseGeometryEstimates

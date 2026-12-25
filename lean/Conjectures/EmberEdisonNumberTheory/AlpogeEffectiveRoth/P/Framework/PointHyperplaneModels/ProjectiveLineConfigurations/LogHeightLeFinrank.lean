module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointInfty
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AevalNeIdeal

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem ComputableIrreducibleCondition.onePointInfty_5 (P : ComputableIrreducibleCondition p M) (j : OnePoint (ZMod p)) : IsIntegerStepWithin (P.H j) ((p + 1) * P.c.R) :=
  FinRotateCeilSubNatCastTheory.onePointInfty_5 P j
theorem ComputableIrreducibleCondition.boxSmul_2 (P : ComputableIrreducibleCondition p M) : IsIntegerStepWithin P.AddSubmonoidIsFormCondition ((p ^ 2 + 3 * p + 1) * P.c.R) :=
  ((FinRotateCeilSubNatCastTheory.onePointInfty P).box (P.c.isIntegralIff.smul p)).mono (le_of_eq (by ring))
theorem ComputableIrreducibleCondition.addLeRange_5 (P : ComputableIrreducibleCondition p M) (n : ℕ) : FiniteMassSubmoduleSystem.rank (P.E (n + 1)) ≤ FiniteMassSubmoduleSystem.rank (P.E n) +
    ∑ i ∈ Finset.range (n + 2), FiniteMassSubmoduleSystem.rank (P.AddSubmonoidIsFormCondition.step ((p ^ 2 + p + 1) * P.c.R - i)) :=
  (FinRotateCeilSubNatCastTheory.rangeBound_12 P (n + 1)).trans (add_le_add (FinRotateCeilSubNatCastTheory.addBound_161 P) le_rfl)
theorem ComputableIrreducibleCondition.logHeightLeFinrank_3 (P : ComputableIrreducibleCondition p M) : ∀ᶠ n : ℕ in atTop, FiniteMassSubmoduleSystem.rank (P.E n) ≤
    ((n + 2).choose 2 : ℕ) * M.mass - (n + 1) * onePoint_11 P.AddSubmonoidIsFormCondition ((p ^ 2 + p + 1) * P.c.R) +
      onePoint_10 P.AddSubmonoidIsFormCondition ((p ^ 2 + p + 1) * P.c.R) := by
  have sum : ∀ n, FiniteMassSubmoduleSystem.rank (P.E n) ≤ ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1),
      FiniteMassSubmoduleSystem.rank (P.AddSubmonoidIsFormCondition.step ((p ^ 2 + p + 1) * P.c.R - i)) := fun n => by
    induction n with
    | zero => simpa [FinRotateCeilSubNatCastTheory.botIdentity_21, FiniteMassSubmoduleSystem.rank_bot] using FinRotateCeilSubNatCastTheory.rangeBound_12 P 0
    | succ n ih => exact ((P.addLeRange_5 n).trans (add_le_add ih le_rfl)).trans_eq (Finset.sum_range_succ _ _).symm
  filter_upwards [eventually_ge_atTop (2 * ((p ^ 2 + 3 * p + 1) * P.c.R))] with n hn
  exact (sum n).trans (BinaryForms.FinRotateCeilSubNatCastTheory.rangeLeAdd_4 P.boxSmul_2 (s := 2 * p * P.c.R) (by push_cast; ring) hn)
end ArithmeticProofFramework.ResidueGeometry

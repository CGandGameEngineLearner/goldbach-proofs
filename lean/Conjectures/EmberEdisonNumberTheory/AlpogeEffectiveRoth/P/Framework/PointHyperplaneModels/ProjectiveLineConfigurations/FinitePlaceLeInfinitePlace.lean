module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointInfty
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.Point

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem ComputableIrreducibleCondition.finitePlaceLeInfinitePlace (P : ComputableIrreducibleCondition p M) : ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.mass - (n + 1) * (onePoint_11 P.c.z P.c.R + ∑ j, ∑ a, onePoint_11 (P.z j a) P.c.R) -
      p * (onePoint_10 P.c.z P.c.R + ∑ j, ∑ a, onePoint_10 (P.z j a) P.c.R) +
      (∑ j, onePoint_10 (P.onePointOnePoint j) ((p + 1) * P.c.R) + ∑ a, ∑ b, onePoint_10 (P.onePointInfty_2 a b) ((p + 1) * P.c.R)) ≤
    FiniteMassSubmoduleSystem.rank (P.E n) := by
  let z : SubVecMulTheory.IsAlgClosedCharZeroCondition p → M.F := fun l => l.elim P.c.z fun x => P.z x.1 x.2
  have hz : ∀ l, IsIntegerStepWithin (z l) P.c.R := fun l => by
    cases l with
    | none => exact P.c.int
    | some x => exact P.int x.1 x.2
  have star : ∀ j, (onePoint_6 p fun t => z (SubVecMulTheory.onePointZMod_17 (.inl j) t)) = onePoint_12 P.c.z P.z j := fun j =>
    congrArg (onePoint_6 p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  have off : ∀ a b, (onePoint_6 p fun t => z (SubVecMulTheory.onePointZMod_17 (.inr (a, b)) t)) = onePoint_13 P.z a b := fun a b =>
    congrArg (onePoint_6 p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  filter_upwards [SubVecMulTheory.finitePlaceLeInfinitePlace hz] with n hn
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, iInf_option, iInf_prod, star, off] at hn
  exact hn
end ArithmeticProofFramework.ResidueGeometry

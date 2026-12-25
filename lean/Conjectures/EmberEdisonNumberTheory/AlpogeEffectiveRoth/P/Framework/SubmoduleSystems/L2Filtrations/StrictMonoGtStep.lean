module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.MixedMoment
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.NormLePow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.TendstoGtAtTop

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
theorem valueEqZero_312 (x : L2Filtration L) : l2Dist x x = 0 := IntegrableSqMeasureTheory.valueEqZero_312 x
theorem addCommMetricSpaceEq (x y : L2Filtration L) : l2Dist x y = l2Dist y x := by simp only [l2Dist, add_comm]
theorem addBound_142 (x y z : L2Filtration L) : l2Dist x z ≤ l2Dist x y + l2Dist y z := IntegrableSqMeasureTheory.addBound_142 x y z
theorem xEqY_36 {x y : L2Filtration L} (h : l2Dist x y = 0) : x = y := IntegrableSqMeasureTheory.xEqY_36 h
instance : MetricSpace (L2Filtration L) where
  dist := l2Dist
  dist_self := valueEqZero_312
  dist_comm := addCommMetricSpaceEq
  dist_triangle := addBound_142
  eq_of_dist_eq_zero := xEqY_36
theorem distEqIoi (x y : L2Filtration L) : dist x y = √(2 * ∫ r in Set.Ioi (0:ℝ), (integratedRelativeRank x y r + integratedRelativeRank y x r)) := rfl
theorem dist_sq_eq_integral_sq_sub (x y : L2Filtration L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointRankMeasure x y := powEqMeasure x y
theorem integrableLeDist (x y : L2Filtration L) : Integrable (fun a => RealValuedLattice.rankDistance (x.step a) (y.step a)) ∧
    ∫ a, RealValuedLattice.rankDistance (x.step a) (y.step a) ≤ √(totalRank L) * dist x y :=
  ⟨IntegrableSqMeasureTheory.integrableGtStep_9 x y, IntegrableSqMeasureTheory.integrableLeDist x y⟩
theorem rangeStrictBound_2 (x : L2Filtration L) {ε : ℝ} (hε : 0 < ε) : ∃ y : L2Filtration L, (Set.range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε := IntegrableSqMeasureTheory.rangeStrictBound_2 x hε
theorem dense_finiteRange : Dense {x : L2Filtration L | (Set.range x.step).Finite} := fun x =>
  Metric.mem_closure_iff.2 fun _ hε => (rangeStrictBound_2 x hε).imp fun _ h => ⟨h.1, h.2.2⟩
theorem completeSpace : CompleteSpace (L2Filtration L) :=
  Metric.complete_of_convergent_controlled_sequences ((1 / 2) ^ ·) (fun _ => by positivity) fun u hu =>
    (IntegrableSqMeasureTheory.tendstoGtAtTop_41 u hu).imp fun _ => tendsto_iff_dist_tendsto_zero.2
theorem strictMonoGtStep {x : ℕ → L2Filtration L} {y : L2Filtration L} (h : Tendsto x atTop (𝓝 y)) : ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n => RealValuedLattice.rankDistance ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  IntegrableSqMeasureTheory.strictMonoGtStep (tendsto_iff_dist_tendsto_zero.1 h)
end L2Filtration

end ArithmeticProofFramework

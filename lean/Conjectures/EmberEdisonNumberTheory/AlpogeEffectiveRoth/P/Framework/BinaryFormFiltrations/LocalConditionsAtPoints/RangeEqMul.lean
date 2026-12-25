module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointInfty

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace SubVecMulTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem rangeIdentity_132 (a : ℕ → ℝ) (q : ℕ) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), a j = ∑ j ∈ Finset.range q, (q - j : ℝ) * a j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem rangeEqMul_2 (s : ℕ) : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem stepEqTop_5 {x : M.F} {R : ℕ} (h : IsIntegerStepWithin x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (h.2.1 ▸ x.anti ha)

theorem rangeIdentity_61 {x : M.F} {c : ℕ} (h : IsIntegerStepWithin x c) :
    ∑ j ∈ Finset.range (2 * c), (M.mass - rank (x.step (c - j))) = onePoint_11 x c := by
  rw [Finset.sum_sub_distrib, ← h.addEqRange, onePoint_11]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem rangeIdentity_129 {x : M.F} {c : ℕ} (h : IsIntegerStepWithin x c) :
    ∑ j ∈ Finset.range (2 * c), (j : ℝ) * (M.mass - rank (x.step (c - j))) = onePoint_10 x c := by
  have e : ∑ j ∈ Finset.range (2 * c), (2 * (c - j : ℝ) - 1) * rank (x.step (c - j)) =
      (2 * c - 1) * (x.firstMoment + c * M.mass) - 2 * ∑ j ∈ Finset.range (2 * c), (j : ℝ) * rank (x.step (c - j)) := by
    rw [h.addEqRange, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [onePoint_10, h.powEqFinrank, e, rangeEqMul_2]
  push_cast
  ring

theorem rangeEqMul {x : M.F} {c : ℕ} (h : IsIntegerStepWithin x c) {q : ℕ} (hq : 2 * c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.mass - rank (x.step (c - j))) =
      q * onePoint_11 x c - onePoint_10 x c := by
  rw [rangeIdentity_132, ← rangeIdentity_61 h, ← rangeIdentity_129 h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  refine (Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm).trans
    (Finset.sum_subset (Finset.range_mono hq) fun j _ hj => ?_)
  have : (2 * c : ℝ) ≤ j := by exact_mod_cast not_lt.1 (mt Finset.mem_range.2 hj)
  rw [stepEqTop_5 h (by linarith), FiniteMassSubmoduleSystem.mass, sub_self, mul_zero]

end SubVecMulTheory
end ArithmeticProofFramework.ResidueGeometry

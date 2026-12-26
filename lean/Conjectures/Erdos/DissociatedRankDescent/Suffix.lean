import Mathlib

open Finset

namespace RankDescent

variable {ι : Type} [LinearOrder ι]

/-- Total weight from index i to the end of the ordered set. -/
noncomputable def suffix (S : Finset ι) (w : ι → ℕ) (i : ι) : ℝ :=
  ∑ j ∈ S.filter (fun j => i ≤ j), (w j : ℝ)

/-- Peeling off the last weight decreases the amount still to be charged
from z to the positive part of their difference. -/
theorem suffix_charge (S : Finset ι) (w : ι → ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hS : z ≤ ∑ i ∈ S, (w i : ℝ)) :
    z ^ 2 ≤ ∑ i ∈ S, (2 * (w i : ℝ) * max (z - suffix S w i) 0 + (w i : ℝ) ^ 2) := by
  induction S using Finset.induction_on_max generalizing z with
  | empty =>
    rw [sum_empty] at hS
    simp [le_antisymm hS hz]
  | insert a S ha ih =>
    have hnot : a ∉ S := fun h => (ha a h).false
    rw [sum_insert hnot] at hS ⊢
    have hinsert (i : ι) (hi : i ≤ a) :
        suffix (insert a S) w i = (w a : ℝ) + suffix S w i := by
      unfold suffix
      rw [filter_insert, ite_eq_left hi, sum_insert]
      exact fun h => hnot (mem_filter.mp h).1
    have hlast : suffix S w a = 0 := by
      unfold suffix
      rw [filter_eq_empty_iff.mpr (fun x hx => (ha x hx).not_ge), sum_empty]
    rw [hinsert a le_rfl, hlast, add_zero]
    by_cases h : z ≤ (w a : ℝ)
    · refine (pow_le_pow_left₀ hz h 2).trans ?_
      apply le_add_of_le_of_nonneg
      · exact le_add_of_nonneg_left (by positivity)
      · exact sum_nonneg fun i _ => by positivity
    · have hdiff : 0 ≤ z - (w a : ℝ) := by linarith
      have hrest := ih _ hdiff (by linarith)
      have hs :
          (∑ i ∈ S, (2 * (w i : ℝ) * max (z - suffix (insert a S) w i) 0 + (w i : ℝ) ^ 2)) =
          ∑ i ∈ S, (2 * (w i : ℝ) * max (z - w a - suffix S w i) 0 + (w i : ℝ) ^ 2) := by
        refine sum_congr rfl fun i hi => ?_
        rw [hinsert i (ha i hi).le, sub_add_eq_sub_sub]
      rw [hs, max_eq_left hdiff]
      nlinarith only [hrest]

/-- Order by decreasing weight, using a well-order to break ties. -/
theorem weight_order {α : Type} (w : α → ℕ) :
    ∃ o : LinearOrder α, letI := o; Antitone w := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  let f : α → ℕᵒᵈ ×ₗ α := fun i => toLex (OrderDual.toDual (w i), i)
  have hf : Function.Injective f := by
    intro i j h
    exact congrArg Prod.snd (toLex.injective h)
  refine ⟨LinearOrder.lift' f hf, ?_⟩
  intro i j hij
  change f i ≤ f j at hij
  rcases Prod.Lex.le_iff.mp hij with h | ⟨h, _⟩
  · exact le_of_lt (OrderDual.toDual_lt_toDual.mp h)
  · exact (OrderDual.toDual_inj.mp h).symm.le

end RankDescent

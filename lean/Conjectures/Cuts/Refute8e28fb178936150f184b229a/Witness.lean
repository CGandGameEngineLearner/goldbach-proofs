import Conjectures.Cuts.Refute8e28fb178936150f184b229a.Data
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace KAO
open Finset

def goodW (w : ℕ → ℝ) : Prop :=
  (∀ i ∈ D, 0 ≤ w i) ∧ 3 ≤ (D.filter fun x => 0 < w x).card

namespace Witness

def leftSignal (i : ℕ) : ℕ := ([95, 105, 95, 105, 100, 86, 114, 105, 0, 33321, 100, 87, 105, 100, 104, 100, 116, 100, 93, 605, 102, 100, 105, 100, 116, 100, 115, 618, 572, 100, 100, 5000, 100, 614, 599, 110, 90, 90, 66, 108, 101, 87, 588, 93, 100, 100, 84, 87, 105, 102, 102, 95, 588, 636, 113, 130, 114, 100, 625, 100, 105, 89, 100, 95, 646, 113, 609, 80, 570, 95, 77, 100, 84, 95, 131, 89, 99, 620, 100, 598, 630, 95, 95, 92, 105, 95, 100, 79, 620, 134, 100, 567, 100, 113, 92, 100, 100, 110, 100, 577, 107, 625, 108, 100, 100, 583, 105, 117, 103, 105, 100, 100, 95, 100, 579, 630, 95, 594, 96, 105, 95, 113, 114, 100, 625, 115, 100, 588, 583, 98, 105, 100, 621, 100, 99, 98, 588, 100, 116, 100, 4999, 86, 91, 111, 97, 97, 652, 100, 106, 100, 95, 9977, 100, 624, 100, 100, 92, 570, 100, 610, 604, 99, 100, 95, 109, 105, 83, 73, 84, 139, 107] : List ℕ).getD i 0
def rightSignal (i : ℕ) : ℕ := ([105, 95, 105, 95, 100, 114, 86, 95, 0, 33279, 100, 113, 95, 100, 96, 100, 84, 100, 107, 579, 98, 100, 95, 100, 84, 100, 85, 632, 604, 100, 100, 5000, 100, 562, 577, 90, 110, 110, 134, 92, 99, 113, 588, 107, 100, 100, 116, 113, 95, 98, 98, 105, 588, 614, 87, 70, 86, 100, 625, 100, 95, 111, 100, 105, 604, 87, 641, 120, 606, 105, 123, 100, 116, 105, 69, 111, 101, 630, 100, 578, 620, 105, 105, 108, 95, 105, 100, 121, 630, 66, 100, 609, 100, 87, 108, 100, 100, 90, 100, 599, 93, 625, 92, 100, 100, 593, 95, 83, 97, 95, 100, 100, 105, 100, 597, 620, 105, 582, 104, 95, 105, 87, 86, 100, 625, 85, 100, 588, 593, 102, 95, 100, 629, 100, 101, 102, 588, 100, 84, 100, 5001, 114, 109, 89, 103, 103, 598, 100, 94, 100, 105, 10023, 100, 626, 100, 100, 108, 606, 100, 640, 646, 101, 100, 105, 91, 95, 117, 127, 116, 61, 93] : List ℕ).getD i 0

noncomputable def weights (a : ℕ → ℕ) : ℕ → ℝ := fun i => a i

lemma good (a : ℕ → ℕ) (h : 3 ≤ (D.filter fun i => 0 < a i).card) : goodW (weights a) := by
  refine ⟨fun _ _ => Nat.cast_nonneg _, ?_⟩
  simpa only [weights, Nat.cast_pos] using h

lemma score (a : ℕ → ℕ) {U : Finset ℕ} (hu : U ⊆ D) :
    sc (weights a) U = ((∑ i ∈ D, a i) : ℕ) - (2:ℝ) * ((∑ i ∈ U, a i) : ℕ) := by
  have eq : D.filter (fun i => i ∈ U) = U := by
    ext x
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => hu h
  calc
    _ = ∑ i ∈ D, ((a i : ℝ) - 2 * (if i ∈ U then (a i : ℝ) else 0)) := by
      unfold sc weights
      apply sum_congr rfl
      intro i _
      split <;> ring
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← sum_filter, eq, Nat.cast_sum, Nat.cast_sum]

-- The totals agree. For each row the two subtotals agree or add
-- to the common total, so their signed readouts agree up to sign.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma witnessData :
    3 ≤ (D.filter fun i => 0 < leftSignal i).card ∧
    3 ≤ (D.filter fun i => 0 < rightSignal i).card ∧
    (∑ i ∈ D, leftSignal i) = 86600 ∧ (∑ i ∈ D, rightSignal i) = 86600 ∧
    ∀ j ∈ I, r j ⊆ D ∧
      ((∑ i ∈ r j, leftSignal i) = (∑ i ∈ r j, rightSignal i) ∨
       (∑ i ∈ r j, leftSignal i) + (∑ i ∈ r j, rightSignal i) = 86600) := by
  decide +kernel

lemma equalSquares : ∀ U ∈ I.image r,
    sc (weights leftSignal) U ^ 2 = sc (weights rightSignal) U ^ 2 := by
  intro U hu
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
  obtain ⟨_, _, hl, hr, hrows⟩ := witnessData
  obtain ⟨sub, h⟩ := hrows j hj
  rw [score _ sub, score _ sub, hl, hr]
  rcases h with h | h
  · rw [h]
  · apply sq_eq_sq_iff_eq_or_eq_neg.mpr
    right
    rw [← h, Nat.cast_add]
    ring

end Witness

open Witness in
lemma failure : ¬ (∀ w v : ℕ → ℝ, goodW w → goodW v →
    (∀ U ∈ I.image r, sc w U ^ 2 = sc v U ^ 2) → ∀ i ∈ D, w i = v i) := by
  intro h
  have e := h _ _ (good _ witnessData.1) (good _ witnessData.2.1) equalSquares 0 (by decide)
  have ne : leftSignal 0 ≠ rightSignal 0 := by decide
  exact ne (Nat.cast_injective (R := ℝ) e)

end KAO

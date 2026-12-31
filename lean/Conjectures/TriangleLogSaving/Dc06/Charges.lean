import Conjectures.TriangleLogSaving.Dc06.Track
import Conjectures.TriangleLogSaving.Dc06.Split

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Spill

open scoped Topology

open Lanes Wdg
variable {m b r C J K Z N D : ℕ} {X V d δ u : ℝ}
variable {M : ℕ → ℕ → ℕ} {L R : ℕ → ℕ × ℕ} {x y : ℕ → ℕ}

variable {s t : ℕ × ℕ} {c : ℕ}
def charge (m K Z N : ℕ) (s t : ℕ × ℕ) (l i : ℕ) (V d δ : ℝ) (U : ℕ → Set ℕ) :=
  (if i = 0 ∨ i = 2*K then 1 else K/m^2) *
    ((arch m K Z N s t l i V d δ).filter fun e => e.1 ∈ U i ∧ e.2 ∉ U (i+1)).card

private theorem inside {l i p : ℕ} (hl : 2 ≤ i) (hr : i < 2*K)
    (hp : p ∈ level m K Z s t l i V d δ) :
    p ∈ layer K Z V δ l i := by
  simpa only [level,width,mark,layer,wide,
    ite_eq_right (show ¬(i = 0 ∨ i = 2*K+1) by omega),
    ite_eq_right (show i ≠ 0 by omega), ite_eq_right (show i ≠ 2*K+1 by omega),
    ite_eq_right (show ¬(i = 1 ∨ i = 2*K) by omega),
    ite_eq_right (show i ≠ 1 by omega), ite_eq_right (show i ≠ 2*K by omega),
    ite_eq_right (show ¬(i ≤ 1 ∨ 2*K ≤ i) by omega)] using hp

private theorem mergeCharges (g : Env m K Z N D X V d δ u) (hc : c < m^2)
    (U : ℕ → Set ℕ) (i : ℕ) (hi : i ≤ 2*K) :
    (∑ j ∈ range (K/m^2), charge m K Z N s t (lane m K c j) i V d δ U) ≤
    K/m^2 * ((road m K Z N s t c i V d δ).filter fun e => e.1 ∈ U i ∧ e.2 ∉ U (i+1)).card := by
  by_cases he : i = 0 ∨ i = 2*K
  · simp only [charge, ite_eq_left he, one_mul]
    exact (sum_le_card_nsmul _ _ _ (fun j hj => card_le_card
      (filter_subset_filter _ (subset_biUnion_of_mem _ hj)))).trans_eq (by simp [road])
  simp only [charge, ite_eq_right he, ← mul_sum, road, filter_biUnion]
  refine Nat.mul_le_mul_left _ (le_of_eq (card_biUnion ?_).symm)
  intro a ha b hb hab
  apply disjoint_left.mpr
  intro e h1 h2
  have hA := mem_product.mp (mem_filter.mp (mem_filter.mp h1).1).1
  have hB := mem_product.mp (mem_filter.mp (mem_filter.mp h2).1).1
  have la := safeLane g hc (mem_range.mp ha)
  have lb := safeLane g hc (mem_range.mp hb)
  have eq : lane m K c a = lane m K c b := by
    have := g.k
    by_cases h : i = 1
    · have x := inside (m := m) (s := s) (t := t) (K := K) (i := i+1) (by omega)
        (by omega) hA.2
      have y := inside (m := m) (s := s) (t := t) (K := K) (i := i+1) (by omega)
        (by omega) hB.2
      exact (inner g.toSite la (by omega) (by omega) lb (by omega) (by omega) x y).2
    · have x := inside (m := m) (s := s) (t := t) (K := K) (i := i) (by omega)
        (by omega) hA.1
      have y := inside (m := m) (s := s) (t := t) (K := K) (i := i) (by omega)
        (by omega) hB.1
      exact (inner g.toSite la (by omega) (by omega) lb (by omega) (by omega) x y).2
  exact hab (Nat.add_left_cancel eq)

theorem combineCharges (g : Env m K Z N D X V d δ u) (hc : c < m^2)
    (U : ℕ → Set ℕ)
    (h : ∀ j < K/m^2, load m N X V d δ u ≤ ∑ i ∈ range (2*K+1),
      charge m K Z N s t (lane m K c j) i V d δ U) :
    load m N X V d δ u ≤ ∑ i ∈ range (2*K+1),
      ((road m K Z N s t c i V d δ).filter fun e => e.1 ∈ U i ∧ e.2 ∉ U (i+1)).card := by
  have hp : 0 < K/m^2 := Nat.div_pos (by nlinarith [g.scale]) (by have := g.mp; positivity)
  have hh := sum_le_sum (s := range (K/m^2)) (fun j hj => h j (mem_range.mp hj))
  rw [sum_const, card_range, smul_eq_mul, sum_comm] at hh
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  exact hh.trans (sum_le_sum fun i hi => mergeCharges g hc U i (Nat.le_of_lt_succ (mem_range.mp hi)))

end Spill

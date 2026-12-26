import Conjectures.TriangleLogSaving.Or02.Test
import Conjectures.TriangleLogSaving.Or02.Lower

namespace OR02
open Finset
open scoped Classical

/- Each occurrence of an admissible supplement can contribute to at most
   one trial of a packing. Keep multiplicities throughout the sum. -/
private lemma capacity {R : Finset Trial} (hR : pack R) (l : List ℕ)
    (hl : ∀ i ∈ l, i < 11) :
    (∑ t ∈ R, (l.filter fun i => decide (hit (cand i) t)).length) ≤ l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have step (t : Trial) : ((j :: l).filter fun i => decide (hit (cand i) t)).length =
        (l.filter fun i => decide (hit (cand i) t)).length +
          (if hit (cand j) t then 1 else 0) := by
      by_cases h : hit (cand j) t <;> simp [h]
    rw [sum_congr rfl (fun t _ => step t),sum_add_distrib,← sum_filter,
      sum_const,smul_eq_mul,mul_one,List.length_cons]
    exact Nat.add_le_add (ih fun i hi => hl i (List.mem_cons_of_mem _ hi))
      (hR.2 (cand j) (admissible (hl j (List.mem_cons_self ..))))

set_option maxRecDepth 4096 in
theorem upper (covers : ∀ (t : Trial), t ∈ tests →
    2 * (2 - count B t) ≤ (supplements.filter fun i => decide (hit (cand i) t)).length) :
    ∀ R, pack R → demand R ≤ 9 := by
  intro R hR
  have h : 2 * demand R ≤ 19 := by
    rw [demand,mul_sum]
    exact (sum_le_sum (fun t ht => covers t (mem_filter.mp (hR.1 ht)).1)).trans
      (capacity hR supplements (by decide +kernel))
  omega

end OR02

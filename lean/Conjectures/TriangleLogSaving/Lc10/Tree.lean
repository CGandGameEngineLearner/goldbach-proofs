import Mathlib
import Conjectures.TriangleLogSaving.Lc10.Leaf

namespace LCTen

open Finset


/-- Every record has a 20-bit payload and an 18-bit position.
The low half contains the first `n / 2` records. -/
private def lowHalf (n z : ℕ) : ℕ := z % (1 <<< (38 * (n/2)))
private def highHalf (n z : ℕ) : ℕ := z >>> (38 * (n/2))

def marks : ℕ → ℕ → ℕ → ℕ
  | 0, n, z => if n = 0 then 0 else 1 <<< (z >>> 20)
  | h+1, n, z => if n = 0 then 0 else
    marks h (n/2) (lowHalf n z) ||| marks h (n-n/2) (highHalf n z)

def cost : ℕ → ℕ → ℕ → ℕ
  | 0, n, z => if n = 0 then 0 else leafCost (z % 1048576)
  | h+1, n, z => if n = 0 then 0 else
    cost h (n/2) (lowHalf n z) + cost h (n-n/2) (highHalf n z)

def total (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, n, z => if n = 0 then 1 else leafProd (r+1155*(z >>> 20)) (z % 1048576)
  | h+1, n, z => if n = 0 then 1 else
    total r h (n/2) (lowHalf n z) * total r h (n-n/2) (highHalf n z)

def valid (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, n, z => if n = 0 then true else leafOK (r+1155*(z >>> 20)) (z % 1048576)
  | h+1, n, z => if n = 0 then true else
    valid r h (n/2) (lowHalf n z) && valid r h (n-n/2) (highHalf n z)

/-- Split on the left mask. A repeated position is charged only once. -/
private theorem split_bound {a b u v : ℕ} {f : ℕ → ℕ}
    (ha : ∀ S : Finset ℕ, (∀ i ∈ S, a.testBit i = true) → ∑ i ∈ S, f i ≤ u)
    (hb : ∀ S : Finset ℕ, (∀ i ∈ S, b.testBit i = true) → ∑ i ∈ S, f i ≤ v)
    (S : Finset ℕ) (hm : ∀ t ∈ S, (a ||| b).testBit t = true) :
    ∑ i ∈ S, f i ≤ u + v := by
  let P := fun i => a.testBit i = true
  have hl := ha (S.filter P) (fun _ h => (mem_filter.mp h).2)
  have hr := hb (S.filter fun i => ¬ P i) (by
    intro i hi
    obtain ⟨hS, hn⟩ := mem_filter.mp hi
    have h := hm i hS
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    exact h.resolve_left hn)
  have ht := Nat.add_le_add hl hr
  rw [sum_filter_add_sum_filter_not] at ht
  exact ht

private theorem empty_positions (S : Finset ℕ)
    (hm : ∀ t ∈ S, (0 : ℕ).testBit t = true) : S = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  have := hm i hi
  simp only [Nat.zero_testBit, Bool.false_eq_true] at this

theorem tree_bound {r h n z M : ℕ} (hok : valid r h n z = true)
    (hd : total r h n z ∣ M) (hc : Nat.Coprime M (cover 18 0))
    (S : Finset ℕ) (hm : ∀ t ∈ S, (marks h n z).testBit t = true) :
    ∑ t ∈ S, bill (r+1155*t) ≤ cost h n z := by
  induction h generalizing n z S with
  | zero =>
    by_cases hn : n = 0
    · simp only [marks, if_pos hn] at hm
      rw [empty_positions S hm, sum_empty]
      exact Nat.zero_le _
    simp only [marks, if_neg hn, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hm
    simp only [valid, total, cost, if_neg hn] at hok hd ⊢
    have hs : S ⊆ {z >>> 20} := fun i hi => mem_singleton.mpr (hm i hi).symm
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans ?_
    rw [sum_singleton]
    exact leaf_bound hok hd hc
  | succ h ih =>
    by_cases hn : n = 0
    · simp only [marks, if_pos hn] at hm
      rw [empty_positions S hm, sum_empty]
      exact Nat.zero_le _
    simp only [valid, if_neg hn, Bool.and_eq_true] at hok
    simp only [total, if_neg hn] at hd
    simp only [marks, if_neg hn] at hm
    rw [cost, if_neg hn]
    exact split_bound (ih hok.1 ((dvd_mul_right _ _).trans hd))
      (ih hok.2 ((dvd_mul_left _ _).trans hd)) S hm

end LCTen

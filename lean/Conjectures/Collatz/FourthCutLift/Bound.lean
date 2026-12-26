import Conjectures.Collatz.FourthCutLift.Base
import Conjectures.Collatz.GapRank

open Finset
open scoped Classical

namespace FourthLift

/- The summation by parts and binomial summation lemmas are adapted from
   Conjectures.Collatz.GapBoxes. Only the upper estimate is needed here. -/
private def diff (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | j+1 => f (j+1) - f j

private lemma pieces {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    ∑ j ∈ range (m+1), diff f j = f m := by
  induction m with
  | zero => simp [diff]
  | succ m ih =>
    rw [sum_range_succ,ih,diff,Nat.add_sub_of_le (hf (Nat.le_succ _))]

/-- Discrete integration by parts with nonnegative increments. -/
private lemma expand {f : ℕ → ℕ} (hf : Monotone f) (P : ℕ → Prop)
    [DecidablePred P] (n : ℕ) :
    ∑ b ∈ (Icc 1 n).filter P, f (n-b) =
    ∑ j ∈ range n, ((Icc 1 (n-j)).filter P).card * diff f j := by
  have hx (b : ℕ) (hb : b ∈ (Icc 1 n).filter P) :
      f (n-b) = ∑ j ∈ range n, if b ≤ n-j then diff f j else 0 := by
    obtain ⟨hb1,hbn⟩ := mem_Icc.mp (mem_filter.mp hb).1
    rw [← sum_filter,show (range n).filter (fun j => b ≤ n-j) = range (n-b+1) by
      ext j; simp; omega,pieces hf]
  rw [sum_congr rfl hx, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_filter, show ((Icc 1 n).filter P).filter (fun b => b ≤ n-j) =
      (Icc 1 (n-j)).filter P by
        ext b
        simp only [mem_filter,mem_Icc]
        grind, sum_const,smul_eq_mul]

private lemma full {f : ℕ → ℕ} (hf : Monotone f) (n : ℕ) :
    ∑ i ∈ range n, f i = ∑ i ∈ range n, (n-i)*diff f i := by
  have e := expand hf (fun _ => True) n
  simp only [filter_true,Nat.card_Icc,Nat.add_sub_cancel] at e
  rw [← e]
  refine sum_bij' (fun i _ => n-i) (fun i _ => n-i) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_range,mem_Icc]; intros; first | omega | congr 1; omega

private lemma prefix_bound {k : ℕ} (hk : 0 < k) (z m : ℕ) :
    3 * ((Icc 1 m).filter (ok k z)).card ≤ m+3 := by
  let A := (Icc 1 m).filter (ok k z)
  change 3 * A.card ≤ m+3
  by_cases hA : A.Nonempty
  · let b := A.max' hA
    have hb : b ∈ A := max'_mem A hA
    obtain ⟨hb',ha⟩ := mem_filter.mp hb
    have le := (mem_Icc.mp hb').2
    have hz : z % 3 ≠ 0 := by
      intro h
      have he := ha.2.1
      rw [Nat.mul_mod, h, mul_zero] at he
      contradiction
    have eq : (Icc 1 b).filter (ok k z) = A := by
      refine Subset.antisymm (filter_subset_filter _ (Icc_subset_Icc le_rfl le)) ?_
      intro j hj
      exact mem_filter.mpr ⟨mem_Icc.mpr
        ⟨(mem_Icc.mp (mem_filter.mp hj).1).1, le_max' _ _ hj⟩, (mem_filter.mp hj).2⟩
    have rank := (Conjectures.Collatz.GapRank k z A.card hz (card_pos.mpr hA)).2
      b ha (congrArg card eq)
    exact (rank.2 hk).1.trans (Nat.add_le_add_right le _)
  · rw [not_nonempty_iff_eq_empty.mp hA]
    simp

private lemma convolve {k : ℕ} (hk : 0 < k) (z n : ℕ)
    {f : ℕ → ℕ} (hf : Monotone f) :
    3 * (∑ b ∈ (Icc 1 n).filter (ok k z), f (n-b)) ≤ ∑ t ∈ range (n+3), f t := by
  rw [full hf, expand hf, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (Nat.le_add_right n 3)))
  refine sum_le_sum fun j hj => ?_
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  have := mem_range.mp hj
  exact (prefix_bound hk z (n-j)).trans (by omega)

private lemma high_sum (h a n : ℕ) :
    ∑ i ∈ range n, (i+a).choose h ≤ (n+a).choose (h+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, show n+1+a = n+a+1 by omega, Nat.choose_succ_succ, add_comm]
    exact Nat.add_le_add_left ih _

/-- Iterate the last-gap decomposition, including the boundary contribution
from the one-visit estimate at each stage. -/
theorem suffix_bound (i u n k z : ℕ) (hk : 0 < k)
    (hbase : ∀ a b : ℕ, q (i+1) * size (S i u) 1 a b ≤ a + q (i+1)) :
    3^(k-1) * q (i+1) * size (S i u) k n z ≤
      Nat.choose (n+3*k) k + q (i+1) * Nat.choose (n+3*k) (k-1) := by
  induction k, hk using Nat.le_induction generalizing n z with
  | base =>
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one, Nat.choose_one_right,
      Nat.choose_zero_right]
    exact (hbase n z).trans (by omega)
  | succ k hk ih =>
    let f (t : ℕ) := (t+3*k).choose k + q (i+1) * (t+3*k).choose (k-1)
    have hf : Monotone f := by
      intro x y hxy
      have h := Nat.add_le_add_right hxy (3*k)
      exact Nat.add_le_add (Nat.choose_le_choose _ h)
        (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ h))
    calc
      _ = 3 * (∑ b ∈ (Icc 1 n).filter (ok k z),
          3^(k-1) * q (i+1) * size (S i u) k (n-b) (D z b)) := by
        rw [tails, ← sum_filter, ← mul_sum,
          show k+1-1 = k-1+1 by omega, pow_succ']
        simp only [mul_assoc]
      _ ≤ 3 * (∑ b ∈ (Icc 1 n).filter (ok k z), f (n-b)) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun b _ => ih (n-b) (D z b))
      _ ≤ ∑ t ∈ range (n+3), f t := convolve hk z n hf
      _ ≤ _ := by
        unfold f
        rw [sum_add_distrib, ← mul_sum]
        have h := Nat.add_le_add (high_sum k (3*k) (n+3))
          (Nat.mul_le_mul_left (q (i+1)) (high_sum (k-1) (3*k) (n+3)))
        rw [show n+3+3*k = n+3*(k+1) by omega,show k-1+1 = k+1-1 by omega] at h
        exact h

end FourthLift

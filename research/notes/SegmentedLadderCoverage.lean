/-
Copyright (c) 2026 Goldbach proof teams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Segmented ladder coverage

A certified initial interval together with a finite list of contiguous certified blocks
covers every even integer up to the last endpoint, and each covered even integer is both a
sum of two primes and the centre of a strictly positive log-weighted convolution.

The list `ends` stores successive right endpoints: the base interval is `[4, B]` and for
consecutive entries `lo, hi` of `B :: ends` the block `(lo, hi]` is certified. This is the
combinatorial core of a segmented Goldbach verifier, which records its verified segments as
a ladder of endpoints.
-/
import Mathlib

namespace GoldbachResearch

/-- The prime-pair predicate of the segmented ladder. -/
private def pairPred (n : ℕ) : Prop := ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

/-- The log weight of the segmented ladder: `log k` at primes and `0` elsewhere. -/
private noncomputable def logWeight (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

private lemma logWeight_nonneg (k : ℕ) : 0 ≤ logWeight k := by
  unfold logWeight
  split_ifs with hk
  · have h2 : (1 : ℝ) < (k : ℝ) := by
      have := Nat.Prime.two_le hk
      exact_mod_cast (by omega : (1 : ℕ) < k)
    exact le_of_lt (Real.log_pos h2)
  · exact le_refl 0

private lemma logWeight_pos_of_prime {p : ℕ} (hp : Nat.Prime p) : 0 < logWeight p := by
  have heq : logWeight p = Real.log (p : ℝ) := by
    simp only [logWeight, hp, ite_true]
  rw [heq]
  have h2 : (1 : ℝ) < (p : ℝ) := by
    have := Nat.Prime.two_le hp
    exact_mod_cast (by omega : (1 : ℕ) < p)
  exact Real.log_pos h2

/-- A prime pair makes the log-weighted convolution strictly positive: every other summand
is nonnegative and the summand at the smaller prime is a product of two positive logarithms. -/
private lemma sum_pos_of_pair (n : ℕ) (hn : pairPred n) :
    0 < Finset.sum (Finset.range (n + 1)) (fun p => logWeight p * logWeight (n - p)) := by
  obtain ⟨p, q, hp, hq, hpq⟩ := hn
  have hp2 : 2 ≤ p := Nat.Prime.two_le hp
  have hle : p ≤ n := by omega
  have hmem : p ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hterm : 0 < logWeight p * logWeight (n - p) := by
    have hsub : n - p = q := by omega
    rw [hsub]
    exact mul_pos (logWeight_pos_of_prime hp) (logWeight_pos_of_prime hq)
  exact Finset.sum_pos'
    (fun i _ => mul_nonneg (logWeight_nonneg i) (logWeight_nonneg (n - i)))
    ⟨p, hmem, hterm⟩

/-- Walking the certified ladder: the base interval covers `[4, B]` and each neighbouring pair
of endpoints covers the block between them. -/
private lemma ladder_pairPred :
    ∀ (ends : List ℕ) (B : ℕ),
      (∀ n, 4 ≤ n → n ≤ B → Even n → pairPred n) →
      ((B :: ends).IsChain
        (fun lo hi => lo ≤ hi ∧ ∀ n, lo < n → n ≤ hi → Even n → pairPred n)) →
      ∀ n, 4 ≤ n → n ≤ ends.getLastD B → Even n → pairPred n
  | [], B, hbase, _, n, h4, hn, hev => hbase n h4 (by simpa using hn) hev
  | a :: l, B, hbase, hchain, n, h4, hn, hev => by
      rw [List.isChain_cons_cons] at hchain
      obtain ⟨hBa, hchain'⟩ := hchain
      obtain ⟨-, hstep⟩ := hBa
      rw [List.getLastD_cons] at hn
      by_cases hna : n ≤ a
      · by_cases hnB : n ≤ B
        · exact hbase n h4 hnB hev
        · exact hstep n (by omega) hna hev
      · exact ladder_pairPred l a
          (fun m h4' hma hev' =>
            if hmB : m ≤ B then hbase m h4' hmB hev'
            else hstep m (by omega) hma hev') hchain' n h4 hn hev

/-- **Segmented ladder coverage.**  A certified initial interval and a finite list of
contiguous certified blocks give a prime pair, and a strictly positive log-weighted
convolution, for every even integer from `4` through the final endpoint. -/
theorem segmented_ladder_coverage :
    (let G (n : ℕ) := ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
     let w (k : ℕ) := if Nat.Prime k then Real.log (k : ℝ) else 0
     ∀ (B : ℕ) (ends : List ℕ),
       (∀ n, 4 ≤ n → n ≤ B → Even n → G n) →
       ((B :: ends).IsChain (fun lo hi => lo ≤ hi ∧ ∀ n, lo < n → n ≤ hi → Even n → G n)) →
       ∀ n, 4 ≤ n → n ≤ ends.getLastD B → Even n → G n ∧
         0 < Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p))) := by
  dsimp only
  intro B ends hbase hchain n h4 hn hev
  have hpair : pairPred n := ladder_pairPred ends B hbase hchain n h4 hn hev
  exact ⟨hpair, sum_pos_of_pair n hpair⟩

end GoldbachResearch

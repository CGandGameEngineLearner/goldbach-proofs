/-
Copyright (c) 2026 Goldbach proof teams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Segmented prime bitsets

If a bit vector `bits` encodes primality on the segment `[lo, lo + j]` and `ps`
is a list of primes, then the bit `j` of the folded shift-or word
`ps.foldl (fun acc p => acc ||| (bits <<< p)) 0` is set exactly when some
`p ∈ ps` together with `q = lo + j - p` gives a representation `lo + j = p + q`
with both summands prime and `q` inside the segment.

This is the combinatorial core of a segmented-sieve Goldbach verifier: shifting
the primality bitmap by each candidate small prime and OR-ing the results marks
exactly the positions that are a sum of two primes.
-/
import Mathlib

namespace GoldbachResearch

open Nat

/-- Folding a bitwise-or of shifted words: bit `j` of the accumulator is set iff
bit `j` of the initial accumulator is set or bit `j` of one of the words is set. -/
private lemma foldl_or_testBit (g : ℕ → ℕ) :
    ∀ (l : List ℕ) (acc j : ℕ),
      (l.foldl (fun acc p => acc ||| g p) acc).testBit j = true ↔
        acc.testBit j = true ∨ ∃ p ∈ l, (g p).testBit j = true
  | [], acc, j => by simp
  | a :: l, acc, j => by
    simp only [List.foldl_cons]
    rw [foldl_or_testBit g l (acc ||| g a) j]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ((h | h) | ⟨p, hp, hpp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, by simp, h⟩
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpp⟩
    · rintro (h | ⟨p, hp, hpp⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact Or.inl (Or.inr hpp)
        · exact Or.inr ⟨p, hp', hpp⟩

/-- **Segmented prime bitset.**  Given a bitmap `bits` that is correct for all
positions `r ≤ j` (i.e. bit `r` is set iff `lo + r` is prime) and a list `ps` of
primes, the folded shift-or word has bit `j` set exactly when `lo + j` is a sum
of two primes `p ∈ ps` and `q` with `lo ≤ q`. -/
theorem segmented_prime_bitset :
    ∀ (bits : ℕ) (ps : List ℕ) (lo j : ℕ),
      (∀ p ∈ ps, Nat.Prime p) →
      (∀ r ≤ j, bits.testBit r = true ↔ Nat.Prime (lo + r)) →
      ((ps.foldl (fun (acc p : ℕ) => acc ||| (bits <<< p)) 0).testBit j = true ↔
        ∃ p ∈ ps, ∃ q : ℕ, lo ≤ q ∧ Nat.Prime p ∧ Nat.Prime q ∧ p + q = lo + j) := by
  intro bits ps lo j hprime hbits
  rw [foldl_or_testBit (fun p => bits <<< p) ps 0 j]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨p, hp, hshift⟩
    rw [Nat.testBit_shiftLeft] at hshift
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hshift
    obtain ⟨hjp, hbit⟩ := hshift
    have hle : j - p ≤ j := Nat.sub_le j p
    have hq : Nat.Prime (lo + (j - p)) := (hbits (j - p) hle).1 hbit
    refine ⟨p, hp, lo + (j - p), by omega, hprime p hp, hq, by omega⟩
  · rintro ⟨p, hp, q, hloq, hpp, hpq, hsum⟩
    refine ⟨p, hp, ?_⟩
    rw [Nat.testBit_shiftLeft]
    have hjp : p ≤ j := by omega
    have hqeq : lo + (j - p) = q := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hjp, (hbits (j - p) (Nat.sub_le j p)).2 (by rw [hqeq]; exact hpq)⟩

end GoldbachResearch

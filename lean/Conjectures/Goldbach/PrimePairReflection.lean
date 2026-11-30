import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace Conjectures.Goldbach.PrimePairReflection_aux

/-- Possible first summands in an ordered representation with both entries satisfying `P`. -/
def summands (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun p => P p ∧ P (n - p)

variable {P : ℕ → Prop} [DecidablePred P] {n p : ℕ}

lemma mem_summands : p ∈ summands P n ↔ p ≤ n ∧ P p ∧ P (n - p) := by
  simp [summands, Nat.lt_succ_iff]

private lemma reflect_mem (hp : p ∈ summands P n) :
    n - p ∈ summands P n ∧ n - (n - p) = p := by
  obtain ⟨hle, hp, hq⟩ := mem_summands.mp hp
  have hinv := Nat.sub_sub_self hle
  exact ⟨mem_summands.mpr ⟨Nat.sub_le _ _, hq, by rwa [hinv]⟩, hinv⟩

private lemma diagonal (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (summands P n).filter (fun p => p = n - p) =
      if Even n ∧ P (n / 2) then {n / 2} else ∅ := by
  ext p
  simp only [Finset.mem_filter, mem_summands]
  split_ifs with h
  · rw [Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hle, _, _⟩, heq⟩
      omega
    · rintro rfl
      obtain ⟨k, hk⟩ := h.1
      have hhalf : n - n / 2 = n / 2 := by omega
      exact ⟨⟨Nat.div_le_self _ _, h.2, by simpa only [hhalf] using h.2⟩, hhalf.symm⟩
  · simp only [Finset.notMem_empty, iff_false]
    rintro ⟨⟨hle, hp, _⟩, heq⟩
    have hhalf : n / 2 = p := by omega
    exact h ⟨⟨p, by omega⟩, by rwa [hhalf]⟩

/-- Sum over the smaller summand, retaining both orientations for an arbitrary weight. -/
theorem sum_by_smaller_summand {M : Type*} [AddCommMonoid M]
    (P : ℕ → Prop) [DecidablePred P] (n : ℕ) (w : ℕ → ℕ → M) :
    (∑ p ∈ summands P n, w p (n - p)) =
      (∑ p ∈ (summands P n).filter (fun p => p < n - p), (w p (n - p) + w (n - p) p)) +
        if Even n ∧ P (n / 2) then w (n / 2) (n / 2) else 0 := by
  let s := summands P n
  let lo := s.filter fun p => p < n - p
  let hi := s.filter fun p => n - p < p
  let eq := s.filter fun p => p = n - p
  have split : (∑ p ∈ s, w p (n - p)) =
      (∑ p ∈ lo, w p (n - p)) + (∑ p ∈ hi, w p (n - p)) + ∑ p ∈ eq, w p (n - p) := by
    simp only [lo, hi, eq, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases lt_trichotomy p (n - p) with h | h | h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp only [if_neg (not_lt.mpr h.ge), if_neg (not_lt.mpr h.le), if_pos h, zero_add]
    · simp [h, h.ne', not_lt_of_ge h.le]
  have swap : (∑ p ∈ hi, w p (n - p)) = ∑ p ∈ lo, w (n - p) p := by
    refine Finset.sum_bij' (fun p _ => n - p) (fun p _ => n - p) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hs', hinv⟩ := reflect_mem hs
      exact Finset.mem_filter.mpr ⟨hs', by simpa only [hinv] using hlt⟩
    · intro p hp
      obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hs', hinv⟩ := reflect_mem hs
      exact Finset.mem_filter.mpr ⟨hs', by simpa only [hinv] using hlt⟩
    · intro p hp
      exact (reflect_mem (Finset.mem_filter.mp hp).1).2
    · intro p hp
      exact (reflect_mem (Finset.mem_filter.mp hp).1).2
    · intro p hp
      rw [(reflect_mem (Finset.mem_filter.mp hp).1).2]
  have fixed : (∑ p ∈ eq, w p (n - p)) =
      if Even n ∧ P (n / 2) then w (n / 2) (n / 2) else 0 := by
    dsimp only [eq, s]
    rw [diagonal]
    split_ifs with h
    · obtain ⟨k, hk⟩ := h.1
      simp [show n - n / 2 = n / 2 by omega]
    · simp
  change (∑ p ∈ s, w p (n - p)) = _
  rw [split, swap, fixed, ← Finset.sum_add_distrib]

end Conjectures.Goldbach.PrimePairReflection_aux

open Conjectures.Goldbach.PrimePairReflection_aux in
/-- Each pair of distinct primes occurs twice. The middle prime, when present, occurs once. -/
theorem Conjectures.Goldbach.PrimePairReflection (n : ℕ) :
    (summands Nat.Prime n).card =
      2 * ((summands Nat.Prime n).filter (fun p => p < n - p)).card +
        if Even n ∧ Nat.Prime (n / 2) then 1 else 0 := by
  simpa [Nat.mul_comm, Nat.mul_two] using
    (sum_by_smaller_summand Nat.Prime n (fun _ _ => (1 : ℕ)))

namespace Conjectures.Goldbach.PrimePairReflection_aux

/-- The ordered count is odd precisely when the middle summand is a prime fixed point. -/
theorem odd_card_iff (n : ℕ) :
    Odd (summands Nat.Prime n).card ↔ Even n ∧ Nat.Prime (n / 2) := by
  rw [Conjectures.Goldbach.PrimePairReflection, Nat.odd_iff]
  split_ifs with h
  · exact iff_of_true (by omega) h
  · exact iff_of_false (by omega) h

end Conjectures.Goldbach.PrimePairReflection_aux

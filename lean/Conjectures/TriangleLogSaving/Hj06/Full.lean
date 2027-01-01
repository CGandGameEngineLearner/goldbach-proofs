import Conjectures.TriangleLogSaving.Hj06.Bits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Range

namespace H6
open Finset

def killed (V : Finset ℕ) (a : ℕ → Bool) := Even (∑ i ∈ V, (a i).toNat)

def row (x j : ℕ) (t : ℕ) := x.testBit (128*j+t)

theorem killed_congr {V : Finset ℕ} {a b : ℕ → Bool} (ha : killed V a)
    (hab : ∀ t ∈ V, a t = b t) : killed V b := by
  have h : (∑ i ∈ V, (a i).toNat) = ∑ i ∈ V, (b i).toNat :=
    sum_congr rfl fun i hi => congrArg Bool.toNat (hab i hi)
  unfold killed at *
  rwa [← h]

private theorem xor_sum (a b : ℕ → Bool) (V : Finset ℕ) :
    (∑ i ∈ V, (a i ^^ b i).toNat) % 2 =
      ((∑ i ∈ V, (a i).toNat) + ∑ i ∈ V, (b i).toNat) % 2 := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    cases a i <;> cases b i <;> simp only [Bool.false_bne, Bool.true_bne, Bool.not_false,
      Bool.not_true, Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem killed_add {V : Finset ℕ} {a b : ℕ → Bool} (ha : killed V a)
    (hb : killed V b) : killed V (fun i => a i ^^ b i) := by
  simp only [killed, Nat.even_iff] at *
  rw [xor_sum]
  omega

private theorem killed_erase {V : Finset ℕ} {a : ℕ → Bool} {i : ℕ}
    (ha : killed V a) (hi : a i = false) : killed (V.erase i) a := by
  by_cases h : i ∈ V
  · have eq := sum_erase_add V (fun j => (a j).toNat) h
    simp only [hi, Bool.toNat_false, Nat.add_zero] at eq
    unfold killed at *
    rwa [eq]
  · rwa [erase_eq_of_notMem h]

theorem rank_full (k x : ℕ) (hk : k ≤ 127) (hr : rank k x = true)
    (V : Finset ℕ) (hv : V ⊆ range k) (ha : ∀ j < 127, killed V (row x j)) :
    V = ∅ := by
  induction k generalizing x V with
  | zero =>
    simpa only [range_zero, subset_empty] using hv
  | succ i ih =>
    have hc : hits i x ≠ 0 := by
      intro h
      rw [rank, h] at hr
      contradiction
    have hfalse : Nat.beq (hits i x) 0 = false := by
      rw [Bool.eq_false_iff, Ne, Nat.beq_eq]
      exact hc
    rw [rank, hfalse] at hr
    obtain ⟨p,hp,hp1,hrow⟩ := hit_row hc
    have hv' : V.erase i ⊆ range i := by
      intro t ht
      obtain ⟨hne,ht⟩ := mem_erase.mp ht
      have := mem_range.mp (hv ht)
      exact mem_range.mpr (by omega)
    have hzero : V.erase i = ∅ := by
      refine ih (step i x) (by omega) hr _ hv' ?_
      intro j hj
      have ht : ∀ t ∈ V, t < 128 := fun t ht => by
        have := mem_range.mp (hv ht)
        omega
      apply killed_erase (i := i)
      · by_cases hh : x.testBit (128*j+i) = true
        · refine killed_congr (killed_add (ha j hj) (ha p hp)) ?_
          intro t h
          unfold row
          rw [step_bit _ _ _ _ hj (ht t h), hh, Bool.true_and, hrow t (ht t h)]
        · refine killed_congr (ha j hj) ?_
          intro t h
          unfold row
          rw [step_bit _ _ _ _ hj (ht t h), Bool.eq_false_iff.mpr hh, Bool.false_and]
          simp
      · unfold row
        rw [step_bit _ _ _ _ hj (by omega), hrow i (by omega), hp1, Bool.and_true]
        cases x.testBit (128*j+i) <;> rfl
    by_cases hi : i ∈ V
    · have hsum := sum_erase_add V (fun t => (row x p t).toNat) hi
      rw [hzero, sum_empty, Nat.zero_add, row, hp1, Bool.toNat_true] at hsum
      have bad := ha p hp
      rw [killed, ← hsum, Nat.even_iff] at bad
      contradiction
    · rwa [erase_eq_of_notMem hi] at hzero

end H6

import Conjectures.TriangleLogSaving.Kb06.Rows

/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's JR06 (goldbach-proofs, 8be4850a7), in turn
based on JE02 and carl-joseph-lee's JE01. The index bound includes the
last supplementary row. -/

namespace KB06
open Finset
open Puncture (mask mark twice avoids twice_ok)

def Clash (S A : Finset ℕ) (e : ℕ) :=
  ∃ i ∈ I, i ≠ e ∧ ∃ j ∈ I, j ≠ e ∧
    (R i ∩ A).card = 1 ∧ (R j ∩ A).card = 1 ∧ Disjoint (R i ∩ S) (R j ∩ S)

def iso (a x i : ℕ) : Bool := decide (i < 176) && ((rb i &&& a) == 2^x)

lemma iso_ok {A : List ℕ} {x i : ℕ} (h : iso (mask A) x i = true) :
    i ∈ I ∧ R i ∩ A.toFinset = {x} := by
  simp only [iso,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hi : i ∈ I := mem_range.mpr h.1
  refine ⟨hi,?_⟩
  ext y
  have hz := congrArg (fun n : ℕ => n.testBit y = true) h.2
  simp only [Nat.testBit_and,Bool.and_eq_true,bit hi,mark,Nat.testBit_two_pow,
    decide_eq_true_eq] at hz
  rw [mem_inter,List.mem_toFinset,mem_singleton,eq_comm (a:=y)]
  exact Iff.of_eq hz

def opts (a : ℕ) (xs : List ℕ) :=
  xs.flatMap fun x => (cols x).filter (iso a x)

end KB06

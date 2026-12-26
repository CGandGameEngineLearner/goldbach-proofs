import Mathlib
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Laws

/- SPDX-License-Identifier: Apache-2.0
The sets and owner map come from dududuguo's KT05 construction, via Laws.
Each mask records the members of a row, and its additive weight records
the four counts in its profile. -/
open Finset OA09Fix
namespace OA09Search

def mark (S : Finset ℕ) : ℕ := S.fold (· ||| ·) 0 (fun x => 2^x)
lemma bit_mark (S : Finset ℕ) (x : ℕ) :
    (mark S).testBit x = true ↔ x ∈ S := by
  induction S using Finset.induction_on with
  | empty => simp [mark]
  | @insert a S ha ih =>
    simp only [mark, fold_insert ha, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_two_pow, decide_eq_true_eq, mem_insert]
    exact or_congr eq_comm ih

lemma mark_empty : mark ∅ = 0 := by simp [mark]
lemma mark_insert {x : ℕ} {S : Finset ℕ} (h : x ∉ S) :
    mark (insert x S) = 2^x ||| mark S := fold_insert h

def readRow (b : ℕ) : Finset ℕ := D.filter (fun x => b.testBit x)
lemma read_mark {U : Finset ℕ} (h : U ⊆ D) : readRow (mark U) = U := by
  ext x
  simp only [readRow, mem_filter, bit_mark]
  exact and_iff_right_of_imp (@h x)

lemma mark_inj {S T : Finset ℕ} (h : mark S = mark T) : S = T := by
  ext x
  rw [← bit_mark, ← bit_mark, h]

lemma bitwise_eq {a b : ℕ} (h : ∀ i, a.testBit i = true ↔ b.testBit i = true) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  exact Bool.eq_iff_iff.mpr (h i)

lemma submark {S T : Finset ℕ} (h : S ⊆ T) : mark S &&& mark T = mark S := by
  apply bitwise_eq
  intro i
  simp only [Nat.testBit_and, Bool.and_eq_true, bit_mark]
  exact and_iff_left_of_imp (@h i)

lemma nodouble {a b : ℕ} (h : ∀ i, a.testBit i = true → b.testBit i ≠ true) :
    a &&& b = 0 := by
  apply bitwise_eq
  intro i
  simp [Nat.testBit_and]
  simpa using h i

def hue (x : ℕ) : ℕ :=
  1 + 32 * (if x ∈ KAO.A then 1 else 0) +
    1024 * (if x ∈ KAO.B then 1 else 0) +
      32768 * (if x ∈ KAO.A ∩ KAO.B then 1 else 0)
def grade (U : Finset ℕ) : ℕ := ∑ x ∈ U, hue x
lemma grade_formula (U : Finset ℕ) :
    grade U = U.card + 32 * (U ∩ KAO.A).card + 1024 * (U ∩ KAO.B).card +
      32768 * (U ∩ KAO.A ∩ KAO.B).card := by
  simp only [grade, hue, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
    ← mul_sum, sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_assoc]

structure Vtx where
  pt : ℕ
  val : ℕ
  ban : ℕ

def fits (U : Finset ℕ) (v : Vtx) : Prop :=
  v.val = hue v.pt ∧ (v.pt ∈ U → ∀ y ∈ U, v.ban.testBit y ≠ true)

def grow (ts : List ℕ) : List Vtx → ℕ → ℕ → List (ℕ × ℕ)
  | [], b, g => if ts.contains g then [(b,g)] else []
  | v :: vs, b, g =>
    grow ts vs b g ++
    (if b &&& v.ban == 0 then grow ts vs ((2^v.pt) ||| b) (g + v.val) else [])

set_option maxHeartbeats 1200000 in
theorem grow_mem {ts : List ℕ} {U : Finset ℕ} (hg : grade U ∈ ts)
    (vs : List Vtx) (V : Finset ℕ) (hv : V ⊆ U)
    (hc : ∀ x ∈ U, x ∉ V → x ∈ vs.map Vtx.pt)
    (hf : ∀ v ∈ vs, fits U v) :
    (mark U, grade U) ∈ grow ts vs (mark V) (grade V) := by
  induction vs generalizing V with
  | nil =>
    have eq : V = U := Finset.Subset.antisymm hv (by
      intro x hx
      by_contra hn
      simpa using hc x hx hn)
    subst V
    simp [grow, hg]
  | cons v vs ih =>
    have ht : ∀ u ∈ vs, fits U u :=
      fun u hu => hf u (List.mem_cons_of_mem v hu)
    rw [grow, List.mem_append]
    by_cases h : v.pt ∈ U ∧ v.pt ∉ V
    · right
      obtain ⟨hval, hh⟩ := hf v List.mem_cons_self
      have ban : mark V &&& v.ban = 0 :=
        nodouble fun i hi => hh h.1 i (hv ((bit_mark _ _).mp hi))
      have tg : grade V + v.val = grade (insert v.pt V) := by
        rw [grade, grade, sum_insert h.2, hval, Nat.add_comm]
      simp only [ban, beq_self_eq_true, ite_true, ← mark_insert h.2, tg]
      apply ih (insert v.pt V) (insert_subset h.1 hv) _ ht
      intro x hx hn
      have a := hc x hx (fun z => hn (mem_insert_of_mem z))
      rcases List.mem_cons.mp a with e | e
      · exact (hn (mem_insert.mpr (Or.inl e))).elim
      · exact e
    · left
      apply ih V hv _ ht
      intro x hx hn
      rcases List.mem_cons.mp (hc x hx hn) with e | e
      · change x = v.pt at e
        subst x
        exact (h ⟨hx, hn⟩).elim
      · exact e

end OA09Search

import Conjectures.TriangleLogSaving.Oa01.P1
import Conjectures.TriangleLogSaving.Oa01.P3

open Finset

namespace WOa01

def lin (U : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ x ∈ D, if x ∈ U then -w x else w x
def atU (U : Finset ℕ) (x : ℕ) : ℤ := if x ∈ U then -1 else 1
def atL (U : List ℕ) (x : ℕ) : ℤ := if U.contains x then -1 else 1



def vecGet (v : List ℤ) (i : ℕ) : ℤ := v.getD i 0

def pairContrib (v : List ℤ) (H U : List ℕ) (i j x : ℕ) : ℤ :=
  if U.contains x then -vecGet v i + vecGet v j
  else if H.contains x then vecGet v i - vecGet v j
  else vecGet v i + vecGet v j

def pairContribSym (v : List ℤ) (H : List ℕ) (i x : ℕ) : ℤ :=
  if H.contains x then 0 else 2 * vecGet v i

def sumIfixFast (v : List ℤ) : ℤ :=
  v.sum - vecGet v 94 - vecGet v 95 - vecGet v 138 - vecGet v 140 - vecGet v 175 - vecGet v 176

def coeffFixFast (v : List ℤ) (s : ℤ) (x : ℕ) : ℤ :=
  s - 2 * ((colFix x).map (vecGet v)).sum

def coeffFix (v : List ℤ) (x : ℕ) : ℤ :=
  (∑ i ∈ Ifix, vecGet v i) - 2 * ∑ i ∈ (colFix x).toFinset, vecGet v i

def coeffSymF (v : List ℤ) (s : ℤ) (x : ℕ) : ℤ :=
  coeffFixFast v s x + pairContribSym v H1L 94 x + pairContribSym v H2L 138 x + pairContribSym v H3L 175 x

def coeffWith1F (v : List ℤ) (s : ℤ) (U1 : List ℕ) (x : ℕ) : ℤ :=
  coeffFixFast v s x + pairContrib v H1L U1 94 95 x + pairContribSym v H2L 138 x + pairContribSym v H3L 175 x

def coeffWith2F (v : List ℤ) (s : ℤ) (U2 : List ℕ) (x : ℕ) : ℤ :=
  coeffFixFast v s x + pairContribSym v H1L 94 x + pairContrib v H2L U2 138 140 x + pairContribSym v H3L 175 x

def coeffWith3F (v : List ℤ) (s : ℤ) (U3 : List ℕ) (x : ℕ) : ℤ :=
  coeffFixFast v s x + pairContribSym v H1L 94 x + pairContribSym v H2L 138 x + pairContrib v H3L U3 175 176 x

abbrev symPairs (v : List ℤ) (b1 b2 b3 : Bool) : Prop :=
  (b1 = true → vecGet v 94 = vecGet v 95) ∧
  (b2 = true → vecGet v 138 = vecGet v 140) ∧
  (b3 = true → vecGet v 175 = vecGet v 176)

lemma list_sum_eq_finset_range (v : List ℤ) (hlen : v.length = 179) :
    (∑ i ∈ I, vecGet v i) = v.sum := by
  have h : ∀ (l : List ℤ), (∑ i ∈ range l.length, l.getD i 0) = l.sum := by
    intro l; induction l with
    | nil => simp
    | cons a rest ih =>
      rw [List.length_cons, List.sum_cons, sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]
  unfold I vecGet
  rw [← hlen, h v]

lemma sumIfix_eq (v : List ℤ) (hlen : v.length = 179) :
    (∑ i ∈ Ifix, vecGet v i) = sumIfixFast v := by
  have hpart : I = Ifix ∪ ({94, 95} ∪ ({138, 140} ∪ {175, 176})) := by decide +kernel
  have hd1 : Disjoint Ifix ({94, 95} ∪ ({138, 140} ∪ {175, 176})) := by decide +kernel
  have hd2 : Disjoint ({94, 95} : Finset ℕ) ({138, 140} ∪ {175, 176}) := by decide +kernel
  have hd3 : Disjoint ({138, 140} : Finset ℕ) {175, 176} := by decide +kernel
  have htot := list_sum_eq_finset_range v hlen
  rw [hpart, sum_union hd1, sum_union hd2, sum_union hd3,
    sum_pair (by decide), sum_pair (by decide), sum_pair (by decide)] at htot
  unfold sumIfixFast; linarith

lemma coeffFix_eq_fast (v : List ℤ) (hlen : v.length = 179) {x : ℕ} (hx : x ∈ D) :
    coeffFix v x = coeffFixFast v (sumIfixFast v) x := by
  unfold coeffFix coeffFixFast
  rw [sumIfix_eq v hlen, List.sum_toFinset _ (nodupColFix x hx)]

set_option maxHeartbeats 80000000 in
lemma restoreOK : ∀ j ∈ range 3,
    (restoreMasks.getD j []).length = 179 ∧
    restoreFactors.getD j 0 ≠ 0 ∧
    symPairs (restoreMasks.getD j []) true true true ∧
    let v := restoreMasks.getD j []; let s := sumIfixFast v
    ∀ x ∈ D, coeffSymF v s x =
      restoreFactors.getD j 0 * atL (row0 (restoredRows.getD j 0)) x := by decide +kernel

set_option maxHeartbeats 80000000 in
lemma lker0_ok : lker0.length = 179 ∧ symPairs lker0 true true true ∧
    let s := sumIfixFast lker0
    ∀ x ∈ D, coeffSymF lker0 s x = 0 := by decide +kernel

set_option maxHeartbeats 80000000 in
lemma v1_ok : ∀ a ∈ range 2,
    (v1List.getD a []).length = 179 ∧
    symPairs (v1List.getD a []) false true true ∧
    let v := v1List.getD a []; let s := sumIfixFast v
    ∀ x ∈ D, coeffWith1F v s (S1TQL.getD a []) x = 0 := by decide +kernel

set_option maxHeartbeats 80000000 in
lemma v2_ok : ∀ b ∈ range 8,
    (v2List.getD b []).length = 179 ∧
    symPairs (v2List.getD b []) true false true ∧
    let v := v2List.getD b []; let s := sumIfixFast v
    ∀ x ∈ D, coeffWith2F v s (S2TQL.getD b []) x = 0 := by decide +kernel

set_option maxHeartbeats 80000000 in
lemma v3_ok : ∀ c ∈ range 4,
    (v3List.getD c []).length = 179 ∧
    symPairs (v3List.getD c []) true true false ∧
    let v := v3List.getD c []; let s := sumIfixFast v
    ∀ x ∈ D, coeffWith3F v s (S3TQL.getD c []) x = 0 := by decide +kernel

set_option maxHeartbeats 80000000 in
def cover4 : List ℤ → List ℤ → List ℤ → List ℤ → Bool
  | [], [], [], [] => true
  | a :: as, b :: bs, c :: cs, d :: ds =>
    (a != 0 || b != 0 || c != 0 || d != 0) && cover4 as bs cs ds
  | _, _, _, _ => false

set_option maxHeartbeats 80000000 in
lemma cover_all_64 :
    lker0.length = 179 ∧
    ∀ a ∈ range 2, ∀ b ∈ range 8, ∀ c ∈ range 4,
      cover4 lker0 (v1List.getD a []) (v2List.getD b []) (v3List.getD c []) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
lemma old_pairs_disjoint :
    Disjoint (r0 94) (r0 95) ∧ Disjoint (r0 138) (r0 140) ∧ Disjoint (r0 175) (r0 176) := by decide +kernel

set_option maxHeartbeats 80000000 in
lemma tq_sub_H :
    (∀ a ∈ range 2, ∀ x ∈ S1TQL.getD a [], x ∈ H1L) ∧
    (∀ b ∈ range 8, ∀ x ∈ S2TQL.getD b [], x ∈ H2L) ∧
    (∀ c ∈ range 4, ∀ x ∈ S3TQL.getD c [], x ∈ H3L) := by decide +kernel

set_option maxHeartbeats 80000000 in
lemma tq_lens : S1TQL.length = 2 ∧ S2TQL.length = 8 ∧ S3TQL.length = 4 := by decide +kernel

end WOa01

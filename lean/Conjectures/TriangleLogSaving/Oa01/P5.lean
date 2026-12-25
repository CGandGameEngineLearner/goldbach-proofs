import Conjectures.TriangleLogSaving.Oa01.P1
import Conjectures.TriangleLogSaving.Oa01.P3
import Conjectures.TriangleLogSaving.Oa01.P4

open Finset

namespace WOa01

lemma count_total_eq {x y z w : ℕ} (hx : x ∈ D) (hy : y ∈ D)
    (U1 U2 U3 : List ℕ) :
    (I.filter fun k => sep (tab (U1.toFinset, U2.toFinset, U3.toFinset) k) x y ∧
        ¬ sep (tab (U1.toFinset, U2.toFinset, U3.toFinset) k) z w).card =
      condFix x y z w + condPairL H1L U1 x y z w +
      condPairL H2L U2 x y z w + condPairL H3L U3 x y z w := by
  set c := (U1.toFinset, U2.toFinset, U3.toFinset)
  have hpart : I = Ifix ∪ ({94, 95} ∪ ({138, 140} ∪ {175, 176})) := by decide +kernel
  have hd1 : Disjoint Ifix ({94, 95} ∪ ({138, 140} ∪ {175, 176})) := by decide +kernel
  have hd2 : Disjoint ({94, 95} : Finset ℕ) ({138, 140} ∪ {175, 176}) := by decide +kernel
  have hd3 : Disjoint ({138, 140} : Finset ℕ) {175, 176} := by decide +kernel
  rw [hpart, filter_union, card_union_of_disjoint (hd1.mono (filter_subset _ _) (filter_subset _ _)),
    filter_union, card_union_of_disjoint (hd2.mono (filter_subset _ _) (filter_subset _ _)),
    filter_union, card_union_of_disjoint (hd3.mono (filter_subset _ _) (filter_subset _ _))]
  have h0 := condFix_eq_card (z := z) (w := w) hx hy c
  have h1 := condPairL_eq_card H1L U1 94 95 (by decide) (tab c) (by simp [tab, c]) (by simp [tab, c, H1]) x y z w
  have h2 := condPairL_eq_card H2L U2 138 140 (by decide) (tab c) (by simp [tab, c]) (by simp [tab, c, H2]) x y z w
  have h3 := condPairL_eq_card H3L U3 175 176 (by decide) (tab c) (by simp [tab, c]) (by simp [tab, c, H3]) x y z w
  omega

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma triExcOK : ∀ x ∈ D, ∀ e ∈ excRow x, ∀ p ∈ e.2,
    (p.1 = x ∨ p.1 = e.1 ∨ p.2 = x ∨ p.2 = e.1) →
    2 ≤ condFix x e.1 p.1 p.2 + minPair H1L S1TriL x e.1 p.1 p.2 +
        minPair H2L S2TriL x e.1 p.1 p.2 + minPair H3L S3TriL x e.1 p.1 p.2 := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma quadExcOK : ∀ x ∈ D, ∀ e ∈ excRow x, ∀ p ∈ e.2,
    (p.1 ≠ x ∧ p.1 ≠ e.1 ∧ p.2 ≠ x ∧ p.2 ≠ e.1) →
    2 ≤ condFix x e.1 p.1 p.2 + minPair H1L S1QuadL x e.1 p.1 p.2 +
        minPair H2L S2L x e.1 p.1 p.2 + minPair H3L S3QuadL x e.1 p.1 p.2 := by decide +kernel


set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def witMax (coord a b x y z w : ℕ) : ℕ :=
  condFix x y z w +
    maxPair H1L S1L (if coord == 1 then fun U => !sepL U a b else fun _ => true) x y z w +
    maxPair H2L S2L (if coord == 2 then fun U => !sepL U a b else fun _ => true) x y z w +
    maxPair H3L S3L (if coord == 3 then fun U => !sepL U a b else fun _ => true) x y z w

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma triWitsOK : ∀ w ∈ triWits,
    w.2.2.2.1 ∈ D ∧ w.2.2.2.2.1 ∈ D ∧ w.2.2.2.2.2 ∈ D ∧
    w.2.2.2.1 ≠ w.2.2.2.2.1 ∧ w.2.2.2.1 ≠ w.2.2.2.2.2 ∧ w.2.2.2.2.1 ≠ w.2.2.2.2.2 ∧
    witMax w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 < 2 := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma quadWitsOK : ∀ w ∈ quadWits,
    w.2.2.2.1 ∈ D ∧ w.2.2.2.2.1 ∈ D ∧ w.2.2.2.2.2.1 ∈ D ∧ w.2.2.2.2.2.2 ∈ D ∧
    w.2.2.2.1 ≠ w.2.2.2.2.1 ∧ w.2.2.2.1 ≠ w.2.2.2.2.2.1 ∧ w.2.2.2.1 ≠ w.2.2.2.2.2.2 ∧
    w.2.2.2.2.1 ≠ w.2.2.2.2.2.1 ∧ w.2.2.2.2.1 ≠ w.2.2.2.2.2.2 ∧ w.2.2.2.2.2.1 ≠ w.2.2.2.2.2.2 ∧
    witMax w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2 < 2 := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma S_sub_H :
    (∀ U ∈ S1L, ∀ a ∈ U, a ∈ H1L) ∧
    (∀ U ∈ S2L, ∀ a ∈ U, a ∈ H2L) ∧
    (∀ U ∈ S3L, ∀ a ∈ U, a ∈ H3L) := by decide +kernel

end WOa01

import Conjectures.TriangleLogSaving.Pa05.Dim.UpperLinear

/- SPDX-License-Identifier: Apache-2.0
   Generalization of the strict positivity argument in OV/Positive,
   based on lausegeorge's Nx01 in goldbach-proofs, commit
   88b09b7f12c5d2683f88a6d290bc242fe1374961.
   A balanced additional row must cross each balanced old row.
   Three balanced old rows already preclude an additional one. -/
namespace CollisionSpan.Up
open XFour Finset
open scoped Classical

lemma sc_sub (x y : ℕ → ℝ) (A : Finset ℕ) :
    sc (x-y) A = sc x A - sc y A := by
  unfold sc
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply]
  split <;> ring

lemma bisect {x y : ℕ → ℝ} {A : Finset ℕ}
    (sq : sc x A ^ 2 = sc y A ^ 2) (ne : sc (x-y) A ≠ 0) : sc (x+y) A = 0 := by
  rw [sc_sub] at ne
  have sum := (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_left (fun h => ne (sub_eq_zero.mpr h))
  rw [XFour.Balance.sc_add, sum, neg_add_cancel]

lemma extra_cross {A : Finset ℕ} {m : ℕ → ℝ} {i : ℕ} (hi : i ∈ I)
    (ha : A ⊆ D) (out : A ∉ M) (sz : A.card ≤ 4)
    (pm : pos m) (li : sc m (r i) = 0) (la : sc m A = 0) : fits (r i) A := by
  obtain ⟨si,ci⟩ := rowOK i hi
  rw [measure m _ si] at li
  rw [measure m _ ha] at la
  have ne : r i ≠ A := fun h => out (mem_image.mpr ⟨i,hi,h⟩)
  have eq : ∑ x ∈ r i, m x = ∑ x ∈ A, m x := by linarith only [li,la]
  have di : ¬ r i ⊆ A := fun h => ne (rigid m pm h ha eq)
  have da : ¬ A ⊆ r i := fun h => ne (rigid m pm h si eq.symm).symm
  refine ⟨not_disjoint_iff.mp ?_,not_subset.mp di,not_subset.mp da⟩
  intro dis
  have full : r i ∪ A = D := by
    apply rigid m pm (union_subset si ha) Subset.rfl
    rw [sum_union dis]
    linarith only [li,la]
  have c := card_union_le (r i) A
  rw [full,D,card_range] at c
  omega

lemma triple_quiet {A T : Finset ℕ} {x y : ℕ → ℝ} (ti : T ⊆ I)
    (tout : A ∉ M) (size : T.card = 3)
    (free : ∀ F ∈ (insert A M).powersetCard 4,
      ¬ ∃ m, pos m ∧ ∀ U ∈ F, sc m U = 0)
    (pm : pos (x+y)) (half : ∀ i ∈ T, sc (x+y) (r i) = 0) (ha : sc x A ^ 2 = sc y A ^ 2) :
    sc (x-y) A = 0 := by
  by_contra hn
  have old : T.image r ⊆ M := image_mono r ti
  have outside : A ∉ T.image r := fun h => tout (old h)
  have count : (T.image r).card = T.card := by
    apply card_image_of_injOn
    intro i hi j hj eq
    exact by_contra fun ni => nonrepeat (ti hi) (ti hj) ni eq
  have member : insert A (T.image r) ∈ (insert A M).powersetCard 4 := by
    refine mem_powersetCard.mpr ⟨insert_subset (mem_insert_self A M)
      (old.trans (subset_insert A M)),?_⟩
    rw [card_insert_of_notMem outside,count,size]
  apply free _ member
  refine ⟨x+y,pm,?_⟩
  intro U hu
  rcases mem_insert.mp hu with rfl|ho
  · exact bisect ha hn
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp ho
    exact half i hi

end CollisionSpan.Up

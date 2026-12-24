import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Conjectures.Cuts.Refute8e28fb178936150f184b229a.Data

namespace KAO
open Finset

lemma edgeSc (w : ℕ → ℝ) {u : Finset ℕ} (hu : u ⊆ D) :
    sc w u = ∑ x ∈ D, w x - 2 * ∑ x ∈ u, w x := by
  have h : (∑ x ∈ D, if x ∈ u then w x else 0) = ∑ x ∈ u, w x := by
    rw [sum_ite_mem, inter_eq_right.mpr hu]
  unfold sc
  rw [← h, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  split <;> ring

lemma upperScSub (w v : ℕ → ℝ) (u : Finset ℕ) :
    sc (fun x => w x - v x) u = sc w u - sc v u := by
  unfold sc
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  split <;> ring

lemma upperHalf {w v : ℕ → ℝ} {u : Finset ℕ} (hu : u ⊆ D)
    (h : sc w u + sc v u = 0) :
    ∑ x ∈ D, (w x + v x) = 2 * ∑ x ∈ u, (w x + v x) := by
  rw [edgeSc w hu, edgeSc v hu] at h
  rw [sum_add_distrib, sum_add_distrib]
  linarith only [h]

lemma upperNoSubset {m : ℕ → ℝ} (hm : ∀ x ∈ D, 0 < m x)
    {u p : Finset ℕ} (hp : p ⊆ D) (hsub : u ⊂ p)
    (hu' : ∑ x ∈ D, m x = 2 * ∑ x ∈ u, m x)
    (hp' : ∑ x ∈ D, m x = 2 * ∑ x ∈ p, m x) : False := by
  obtain ⟨x,hx,hx'⟩ := (ssubset_iff_of_subset hsub.1).mp hsub
  have hpos := sum_pos (f := m) (s := p \ u)
    (fun y hy => hm y (hp (mem_sdiff.mp hy).1)) ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩
  linarith only [hu', hp', hpos, sum_sdiff (f := m) hsub.1]

lemma upperNoDisj {m : ℕ → ℝ} (hm : ∀ x ∈ D, 0 < m x)
    {u p : Finset ℕ} (hu : u ⊆ D ∧ u.card ≤ 26) (hp : p ⊆ D ∧ p.card ≤ 26)
    (hd : Disjoint u p)
    (hu' : ∑ x ∈ D, m x = 2 * ∑ x ∈ u, m x)
    (hp' : ∑ x ∈ D, m x = 2 * ∑ x ∈ p, m x) : False := by
  have hsub := union_subset hu.1 hp.1
  have hn : (D \ (u ∪ p)).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hsub]
    have hbound := (card_union_le u p).trans (Nat.add_le_add hu.2 hp.2)
    have hcard : D.card = 171 := by simp [D]
    omega
  have hpos := sum_pos (f := m) (fun y hy => hm y (mem_sdiff.mp hy).1) hn
  have heq := sum_sdiff (f := m) hsub
  rw [sum_union hd] at heq
  linarith only [hu', hp', hpos, heq]

lemma upper
    (hs : ∀ i ∈ I, r i ⊆ D ∧ (r i).card ≤ 26)
    (hg : ∀ i ∈ I, ∀ j ∈ I, i < j → j ∈ nbr i ∨
      Disjoint (r i) (r j) ∨ r i ⊂ r j ∨ r j ⊂ r i)
    (hcl : ∀ d : ℕ → ℝ, (∀ i ∈ I, ∀ j ∈ I, i < j → sc d (r i) ≠ 0 →
      sc d (r j) ≠ 0 → j ∈ nbr i) → ∀ x ∈ D, d x = 0) :
    ∀ w v : ℕ → ℝ, (∀ i ∈ D, 0 < w i) → (∀ i ∈ D, 0 < v i) →
    (∀ U ∈ I.image r, sc w U ^ 2 = sc v U ^ 2) → ∀ i ∈ D, w i = v i := by
  intro w v hw hv he
  let d := fun x => w x - v x
  have hm : ∀ x ∈ D, 0 < w x + v x := fun x hx => add_pos (hw x hx) (hv x hx)
  have hz (i : ℕ) (hi : i ∈ I) (hd : sc d (r i) ≠ 0) : sc w (r i) + sc v (r i) = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he _ (mem_image_of_mem r hi)) with a|a
    · exact False.elim (hd ((upperScSub w v (r i)).trans (sub_eq_zero.mpr a)))
    · exact eq_neg_iff_add_eq_zero.mp a
  have hzero := hcl d (by
    intro i hi j hj hij hdi hdj
    have hzi := hz i hi hdi
    have hzj := hz j hj hdj
    have bi := upperHalf (hs i hi).1 hzi
    have bj := upperHalf (hs j hj).1 hzj
    rcases hg i hi j hj hij with hgood|hdis|hij'|hji'
    · exact hgood
    · exact False.elim (upperNoDisj hm (hs i hi) (hs j hj) hdis bi bj)
    · exact False.elim (upperNoSubset hm (hs j hj).1 hij' bi bj)
    · exact False.elim (upperNoSubset hm (hs i hi).1 hji' bj bi))
  exact fun x hx => sub_eq_zero.mp (hzero x hx)

end KAO

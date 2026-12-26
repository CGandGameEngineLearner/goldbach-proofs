import Conjectures.TriangleLogSaving.Or02.Plan

namespace OR02.Cert
open Finset
open scoped Classical

/- Give the original rows and eight supplements weight two, and the remaining
three supplements weight one. The heavy and light alternatives both supply
weight at least four. -/

private def enough (t : Trial) : Prop :=
  2 ≤ (heavy.filter fun i => hit (r' i) t).card ∨
  (1 ≤ (heavy.filter fun i => hit (r' i) t).card ∧ 2 ≤ (light.filter fun i => hit (r' i) t).card)

private theorem good_order (h : Covers) {x y z u : ℕ}
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hu : u ∈ D)
    (hxy : x < y) (hne : ({x,y} : Finset ℕ) ≠ {z,u}) (t : Trial)
    (hh : ∀ i, edge x y z u i ↔ hit (r' i) t) : enough t := by
  have e (s : Finset ℕ) :
      s.filter (edge x y z u) = s.filter (fun i => hit (r' i) t) :=
    filter_congr fun i _ => hh i
  have p := h x hx y hy hxy z hz u hu hne
  rw [e heavy,e light] at p
  exact p

set_option maxRecDepth 8192 in
private theorem test_enough (h : Covers) (t : Trial) (ht : t ∈ tests) :
    enough t := by
  obtain ⟨x,y,z,u⟩ := t
  simp only [tests,mem_filter,mem_product] at ht
  obtain ⟨⟨hx,hy,hz,hu⟩,hl⟩ := ht
  rcases hl with ⟨rfl,_,hxy,hxu⟩ | ⟨hxy,_,hc⟩
  · rcases lt_or_gt_of_ne hxy with g|g
    · refine good_order h hx hy hy hu g ?_ _ ?_
      · intro e
        have a : x ∈ ({y,u} : Finset ℕ) := e ▸ (show x ∈ ({x,y} : Finset ℕ) by simp)
        simp [hxy,hxu] at a
      · intro i
        simp only [edge,hit,ite_true]
        tauto
    · refine good_order h hy hx hy hu g ?_ _ ?_
      · intro e
        have a : x ∈ ({y,u} : Finset ℕ) := e ▸ (show x ∈ ({y,x} : Finset ℕ) by simp)
        simp [hxy,hxu] at a
      · intro i
        simp only [edge,hit,ite_true]
        tauto
  · have low : ({z,u} : Finset ℕ).card ≤ 2 := by
      simpa using card_insert_le z ({u} : Finset ℕ)
    have xz : x ≠ z := by
      intro e
      subst x
      rw [insert_comm,insert_idem] at hc
      have q := card_insert_le y ({z,u} : Finset ℕ)
      omega
    refine good_order h hx hy hz hu hxy ?_ _ ?_
    · intro e
      have k : (({x,y} : Finset ℕ) ∪ {z,u}).card = 4 := by
        simpa only [insert_union,singleton_union] using hc
      rw [e,union_idempotent] at k
      omega
    · intro i
      simp only [edge,hit,ite_eq_right xz]

private def twice : List ℕ := [0,1,2,3,4,6,7,10]
private def once : List ℕ := [5,8,9]
private def shift (i : ℕ) := i+175

private theorem credits (p : ℕ → Bool) :
    (supplements.filter p).length =
      2 * (twice.filter p).length + (once.filter p).length := by
  have e : supplements.Perm (twice ++ twice ++ once) := by decide +kernel
  rw [(e.filter p).length_eq]
  simp only [List.filter_append,List.length_append,two_mul]

private theorem credit_bound (s : Finset ℕ) (q : List ℕ) (t : Trial)
    (e : s = (q.map shift).toFinset) :
    (s.filter fun i => hit (r' i) t).card ≤
      (q.filter fun i => decide (hit (cand i) t)).length := by
  let f := (q.filter fun i => decide (hit (cand i) t)).map shift
  have sub : (s.filter fun i => hit (r' i) t) ⊆ f.toFinset := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    rw [e,List.mem_toFinset,List.mem_map] at a
    obtain ⟨j,hj,rfl⟩ := a
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,?_⟩,rfl⟩)
    simpa [r',shift] using b
  simpa [f] using (card_le_card sub).trans (List.toFinset_card_le f)

private theorem old_count (t : Trial) :
    ((I \ L).filter fun i => hit (r' i) t).card = count B t := by
  have e : (I \ L).filter (fun i => hit (r' i) t) =
      (I \ L).filter (fun i => hit (r i) t) := by
    apply filter_congr
    intro i hi
    have l : i < 175 := mem_range.mp (mem_sdiff.mp hi).1
    simp [r',l]
  rw [e,count,B,filter_image]
  symm
  exact card_image_of_injOn fun _ hi _ hj =>
    row_inj (mem_filter.mp hi).1 (mem_filter.mp hj).1

set_option maxRecDepth 8192 in
theorem cover_of (h : Covers) (t : Trial) (ht : t ∈ tests) :
    2 * (2 - count B t) ≤ (supplements.filter fun i => decide (hit (cand i) t)).length := by
  let A : Finset ℕ := {175,176,177,178,179,181,182,185}
  have a := credit_bound A twice t (by decide +kernel)
  have b := credit_bound light once t (by decide +kernel)
  have p := test_enough h t ht
  unfold enough heavy at p
  rw [filter_union] at p
  have m := card_union_le ((I \ L).filter fun i => hit (r' i) t) (A.filter fun i => hit (r' i) t)
  rw [old_count] at m
  rw [credits]
  dsimp only [A] at m a
  omega

end OR02.Cert

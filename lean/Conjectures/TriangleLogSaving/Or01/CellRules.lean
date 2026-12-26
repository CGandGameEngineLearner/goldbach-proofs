import Conjectures.TriangleLogSaving.Ok01.Weights
import Conjectures.TriangleLogSaving.Or01.Sweep
import Conjectures.TriangleLogSaving.Or01.Row

/- Use the five-cell positive mass construction from OK01 (K.bmBalanced).
We may complement any of the four cuts without changing whether its
reading vanishes. The first three are retained rows and the fourth is
an arbitrary candidate C. -/
namespace OR01.Sweep
open Finset
open scoped Classical

def cell (a b c : ℕ) (x y z : Bool) : ℕ :=
  (2^171 - 1) &&& K.bmFlip a (!x) &&& K.bmFlip b (!y) &&& K.bmFlip c (!z)

def table (a b c : ℕ) : Cells :=
  ⟨cell a b c false false false, cell a b c true true true,
   cell a b c true false false, cell a b c false true false,
   cell a b c false false true⟩

private lemma small_cell (a b c : ℕ) (x y z : Bool) :
    Small (cell a b c x y z) := by
  intro i hi
  simp only [cell,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq] at hi
  exact hi.1.1.1

private lemma limited_table (a b c : ℕ) : Limited (table a b c) :=
  ⟨small_cell _ _ _ _ _ _,small_cell _ _ _ _ _ _,small_cell _ _ _ _ _ _,
    small_cell _ _ _ _ _ _,small_cell _ _ _ _ _ _⟩

private lemma read_mark {C : Finset ℕ} {m : ℕ → ℝ} {f : Bool}
    (h : ∑ x ∈ D, K.bmSign (K.bmFlip (mark C) f) x * m x = 0) :
    lin C m = 0 := by
  have eq : lin C m = ∑ x ∈ D, K.bmSign (mark C) x * m x := by
    unfold lin K.lin
    refine sum_congr rfl fun x _ => ?_
    simp [K.bmSign,mem_mark,ite_mul]
  rw [eq]
  cases f
  · exact h
  · have h' : ∑ x ∈ D, K.bmSign (mark C) x * m x =
        -(∑ x ∈ D, K.bmSign (K.bmFlip (mark C) true) x * m x) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x hx => ?_
      have e : (K.bmFlip (mark C) true).testBit x = !((mark C).testBit x) :=
        flip_bit (mark C) (mem_range.mp hx)
      cases b : (mark C).testBit x <;> simp [K.bmSign,e,b]
    rw [h',h,neg_zero]

private lemma no_four {C : Finset ℕ} (hc : C ∈ E) {i j k : ℕ}
    (hi : i ∈ I \ L) (hj : j ∈ I \ L) (hk : k ∈ I \ L)
    (ij : i < j) (jk : j < k) (x y z f : Bool) :
    Ban (table (K.bmFlip (K.code false i) x) (K.bmFlip (K.code false j) y)
      (K.bmFlip (K.code false k) z)) (K.bmFlip (mark C) f) := by
  intro ha hb hu hv hw
  obtain ⟨m,hm,m1,m2,m3,m4⟩ := K.bmBalanced (a := K.bmFlip (K.code false i) x)
    (b := K.bmFlip (K.code false j) y) (c := K.bmFlip (K.code false k) z)
    (d := K.bmFlip (mark C) f) (by
      simp only [K.bmCheck,Bool.and_eq_true]
      exact ⟨⟨⟨⟨hu,hv⟩,hw⟩,ha⟩,hb⟩)
  have h1 : lin (r i) m = 0 := (row_eq hi).symm ▸ K.bmLin m1
  have h2 : lin (r j) m = 0 := (row_eq hj).symm ▸ K.bmLin m2
  have h3 : lin (r k) m = 0 := (row_eq hk).symm ▸ K.bmLin m3
  have h4 : lin C m = 0 := read_mark m4
  obtain ⟨⟨_,notin,_⟩,_,fr⟩ := (mem_filter.mp hc).2
  have ri : r i ∈ B := mem_image_of_mem r hi
  have rj : r j ∈ B := mem_image_of_mem r hj
  have rk : r k ∈ B := mem_image_of_mem r hk
  have hi' : r i ≠ r j := fun e => ij.ne (row_inj hi hj e)
  have hk' : r i ≠ r k := fun e => (ij.trans jk).ne (row_inj hi hk e)
  have hj' : r j ≠ r k := fun e => jk.ne (row_inj hj hk e)
  have card : ({r i,r j,r k} : Finset (Finset ℕ)).card = 3 :=
    card_eq_three.mpr ⟨r i,r j,r k,hi',hk',hj',rfl⟩
  have sub : ({r i,r j,r k} : Finset (Finset ℕ)) ⊆ B :=
    insert_subset ri (insert_subset rj (singleton_subset_iff.mpr rk))
  have bad : insert C {r i,r j,r k} ∈ quads (insert C B) := by
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨insert_subset_insert C sub,?_⟩,m,hm,?_⟩
    · rw [card_insert_of_notMem (fun he => notin (sub he)),card]
    · intro Z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact h4
      · exact h1
      · exact h2
      · exact h3
  unfold free at fr
  rw [fr] at bad
  exact notMem_empty _ bad

def valid (i j k : ℕ) : Bool :=
  decide (i < j ∧ j < k ∧ k < 175 ∧ i ∉ L ∧ j ∉ L ∧ k ∉ L)

def step (s : State) (n : ℕ) : State :=
  let i := n % 256
  let j := (n >>> 8) % 256
  let k := (n >>> 16) % 256
  if valid i j k then
    let t := table (K.bmFlip (K.code false i) (n.testBit 24))
      (K.bmFlip (K.code false j) (n.testBit 25))
      (K.bmFlip (K.code false k) (n.testBit 26))
    if n.testBit 27 then (extend t s.swap).swap else extend t s
  else s

lemma step_known {C : Finset ℕ} (hc : C ∈ E) {s : State} (hs : Known (mark C) s)
    (n : ℕ) : Known (mark C) (step s n) := by
  let i := n % 256
  let j := (n >>> 8) % 256
  let k := (n >>> 16) % 256
  by_cases h : valid i j k = true
  · obtain ⟨ij,jk,bk,ni,nj,nk⟩ := of_decide_eq_true h
    have hi : i ∈ I \ L := mem_sdiff.mpr ⟨mem_range.mpr ((ij.trans jk).trans bk),ni⟩
    have hj : j ∈ I \ L := mem_sdiff.mpr ⟨mem_range.mpr (jk.trans bk),nj⟩
    have hk : k ∈ I \ L := mem_sdiff.mpr ⟨mem_range.mpr bk,nk⟩
    have ban := no_four hc hi hj hk ij jk (n.testBit 24) (n.testBit 25) (n.testBit 26)
    simp only [step,show valid (n % 256) ((n >>> 8) % 256) ((n >>> 16) % 256) = true from h,ite_true]
    split
    · have r := swap_known (extend_known (limited_table _ _ _) (ban true) (swap_known hs))
      have eq : complement (K.bmFlip (mark C) true) = mark C := by
        change (mark C ^^^ (2^171-1)) ^^^ (2^171-1) = mark C
        rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
      rw [eq] at r
      exact r
    · exact extend_known (limited_table _ _ _) (ban false) hs
  · have hh : valid (n % 256) ((n >>> 8) % 256) ((n >>> 16) % 256) ≠ true := h
    simpa only [step,ite_eq_right hh] using hs

end OR01.Sweep

import Conjectures.TriangleLogSaving.Or03.CellRules
import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.Row

/- Extend the positive five-cell obstruction of OR03.CellRules to the
   whole old family, and to either choice of side for the proposed cut. -/
namespace OT03.Deduce
open Finset OR03.Sweep
open scoped Classical

abbrev cut := r
def code (i : ℕ) := K.code false i
def Good (i : ℕ) : Prop := i < 175 ∧ i ∉ L

private theorem in_range {i : ℕ} (h : Good i) : i ∈ I \ L :=
  mem_sdiff.mpr ⟨mem_range.mpr h.1,h.2⟩

private theorem cut_in {i : ℕ} (h : Good i) : cut i ∈ B :=
  mem_image_of_mem r (in_range h)

private theorem cut_code {i : ℕ} (h : Good i) : mark (cut i) = code i :=
  mark_row (in_range h)

private theorem inj {i j : ℕ} (hi : Good i) (hj : Good j) (e : cut i = cut j) : i = j :=
  row_inj (in_range hi) (in_range hj) e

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

private lemma no_four {C : Finset ℕ} (hc : C ∈ E) {X : Finset ℕ} (side : ∀ m, lin X m = 0 → lin C m = 0) {i j k : ℕ}
    (hi : Good i) (hj : Good j) (hk : Good k)
    (ij : i < j) (jk : j < k) (x y z f : Bool) :
    Ban (table (K.bmFlip (code i) x) (K.bmFlip (code j) y)
      (K.bmFlip (code k) z)) (K.bmFlip (mark X) f) := by
  intro ha hb hu hv hw
  obtain ⟨m,hm,m1,m2,m3,m4⟩ := K.bmBalanced (a := K.bmFlip (code i) x)
    (b := K.bmFlip (code j) y) (c := K.bmFlip (code k) z)
    (d := K.bmFlip (mark X) f) (by
      simp only [K.bmCheck,Bool.and_eq_true]
      exact ⟨⟨⟨⟨hu,hv⟩,hw⟩,ha⟩,hb⟩)
  have h1 : lin (cut i) m = 0 := read_mark (by rw [cut_code hi]; exact m1 : ∑ v ∈ D,
      K.bmSign (K.bmFlip (mark (cut i)) x) v * m v = 0)
  have h2 : lin (cut j) m = 0 := read_mark (by rw [cut_code hj]; exact m2 : ∑ v ∈ D,
      K.bmSign (K.bmFlip (mark (cut j)) y) v * m v = 0)
  have h3 : lin (cut k) m = 0 := read_mark (by rw [cut_code hk]; exact m3 : ∑ v ∈ D,
      K.bmSign (K.bmFlip (mark (cut k)) z) v * m v = 0)
  have h4 : lin C m = 0 := side m (read_mark m4)
  obtain ⟨⟨_,notin,_⟩,_,fr⟩ := (mem_filter.mp hc).2
  have ri := cut_in hi
  have rj := cut_in hj
  have rk := cut_in hk
  have hi' : cut i ≠ cut j := fun e => ij.ne (inj hi hj e)
  have hk' : cut i ≠ cut k := fun e => (ij.trans jk).ne (inj hi hk e)
  have hj' : cut j ≠ cut k := fun e => jk.ne (inj hj hk e)
  have card : ({cut i,cut j,cut k} : Finset (Finset ℕ)).card = 3 :=
    card_eq_three.mpr ⟨cut i,cut j,cut k,hi',hk',hj',rfl⟩
  have sub : ({cut i,cut j,cut k} : Finset (Finset ℕ)) ⊆ B :=
    insert_subset ri (insert_subset rj (singleton_subset_iff.mpr rk))
  have bad : insert C {cut i,cut j,cut k} ∈ quads (insert C B) := by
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

def usable (i j k : ℕ) : Bool :=
  decide (i < j ∧ j < k ∧ k < 175 ∧ i ∉ L ∧ j ∉ L ∧ k ∉ L)

def push (s : State) (n : ℕ) : State :=
  let i := n % 256
  let j := (n >>> 8) % 256
  let k := (n >>> 16) % 256
  if usable i j k then
    let t := table (K.bmFlip (code i) (n.testBit 24))
      (K.bmFlip (code j) (n.testBit 25))
      (K.bmFlip (code k) (n.testBit 26))
    if n.testBit 27 then (extend t s.swap).swap else extend t s
  else s

lemma preserve {C : Finset ℕ} (hc : C ∈ E) {X : Finset ℕ} (side : ∀ m, lin X m = 0 → lin C m = 0) {s : State} (hs : Known (mark X) s)
    (n : ℕ) : Known (mark X) (push s n) := by
  let i := n % 256
  let j := (n >>> 8) % 256
  let k := (n >>> 16) % 256
  by_cases h : usable i j k = true
  · obtain ⟨ij,jk,bk,ni,nj,nk⟩ := of_decide_eq_true h
    have hi : Good i := ⟨(ij.trans jk).trans bk,ni⟩
    have hj : Good j := ⟨jk.trans bk,nj⟩
    have hk : Good k := ⟨bk,nk⟩
    have ban := no_four hc side hi hj hk ij jk (n.testBit 24) (n.testBit 25) (n.testBit 26)
    simp only [push,show usable (n % 256) ((n >>> 8) % 256) ((n >>> 16) % 256) = true from h,ite_true]
    split
    · have r := swap_known (extend_known (limited_table _ _ _) (ban true) (swap_known hs))
      have eq : complement (K.bmFlip (mark X) true) = mark X := by
        change (mark X ^^^ (2^171-1)) ^^^ (2^171-1) = mark X
        rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
      rw [eq] at r
      exact r
    · exact extend_known (limited_table _ _ _) (ban false) hs
  · have hh : usable (n % 256) ((n >>> 8) % 256) ((n >>> 16) % 256) ≠ true := h
    simpa only [push,ite_eq_right hh] using hs

end OT03.Deduce

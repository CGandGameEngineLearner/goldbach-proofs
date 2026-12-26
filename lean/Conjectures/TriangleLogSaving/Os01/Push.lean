import Conjectures.TriangleLogSaving.Or03.Check
import Conjectures.TriangleLogSaving.Os01.Row

/- Adapt the preservation proof from OR03.CellRules and OS02.Push to arbitrary small
   free supplements. This uses no parity hypothesis. -/
namespace OS01.Push
open Finset OR03.Sweep
open scoped Classical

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

private lemma no_four {C : Finset ℕ} (hc : small C ∧ free (insert C B)) {i j k : ℕ}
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
  obtain ⟨⟨_,notin,_⟩,fr⟩ := hc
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

lemma keep_step {C : Finset ℕ} (hc : small C ∧ free (insert C B)) {s : State} (hs : Known (mark C) s)
    (n : ℕ) : Known (mark C) (step s n) := by
  let i := n % 256
  let j := (n >>> 8) % 256
  let k := (n >>> 16) % 256
  by_cases h : OR03.Sweep.valid i j k = true
  · obtain ⟨ij,jk,bk,ni,nj,nk⟩ := of_decide_eq_true h
    have hi : i ∈ I \ L := mem_sdiff.mpr ⟨mem_range.mpr ((ij.trans jk).trans bk),ni⟩
    have hj : j ∈ I \ L := mem_sdiff.mpr ⟨mem_range.mpr (jk.trans bk),nj⟩
    have hk : k ∈ I \ L := mem_sdiff.mpr ⟨mem_range.mpr bk,nk⟩
    have ban := no_four hc hi hj hk ij jk (n.testBit 24) (n.testBit 25) (n.testBit 26)
    simp only [step,show OR03.Sweep.valid (n % 256) ((n >>> 8) % 256) ((n >>> 16) % 256) = true from h,ite_true]
    split
    · have r := swap_known (extend_known (limited_table _ _ _) (ban true) (swap_known hs))
      have eq : complement (K.bmFlip (mark C) true) = mark C := by
        change (mark C ^^^ (2^171-1)) ^^^ (2^171-1) = mark C
        rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
      rw [eq] at r
      exact r
    · exact extend_known (limited_table _ _ _) (ban false) hs
  · have hh : OR03.Sweep.valid (n % 256) ((n >>> 8) % 256) ((n >>> 16) % 256) ≠ true := h
    simpa only [step,ite_eq_right hh] using hs

private lemma known_of {C : Finset ℕ} {s : State} (h : respects C s.1 s.2) :
    Known (mark C) s := by
  intro i _
  constructor
  · intro hi
    have z := congrArg (fun n : ℕ => n.testBit i) h.1
    simpa only [Nat.testBit_and,hi,Bool.true_and] using z
  · intro hi
    have z := congrArg (fun n : ℕ => n.testBit i) h.2
    simpa only [Nat.testBit_and,hi,Bool.true_and,Nat.zero_testBit] using z


private theorem keep {C : Finset ℕ} (hc : small C ∧ free (insert C B)) {s : State}
    (h : Known (mark C) s) (js : List ℕ) : Known (mark C) (js.foldl step s) := by
  induction js generalizing s with
  | nil => exact h
  | cons j js ih => exact ih (keep_step hc h j)

private lemma leaf_false {w d : ℕ} {s : State} (h : Known d s)
    (hw : OL.Law.dot d w = false) (ok : leaf w s = true) : False := by
  simp only [leaf,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
  rcases ok with nz | ⟨⟨bound,cov⟩,odd⟩
  · exact nz (known_disjoint h)
  have eq : s.1 &&& w = d &&& w := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_and]
    cases bit : w.testBit i
    · simp
    · have small := congrArg (fun n : ℕ => n.testBit i) bound
      simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,bit,Bool.true_and,
        decide_eq_true_eq] at small
      have occ := congrArg (fun n : ℕ => n.testBit i) cov
      simp only [Nat.testBit_and,Nat.testBit_or,bit,Bool.true_and,Bool.or_eq_true] at occ
      rcases occ with a | b
      · rw [(h i small).1 a,a]
      · have x : s.1.testBit i = false := Bool.eq_false_iff.mpr fun a =>
          Bool.false_ne_true (((h i small).2 b).symm.trans ((h i small).1 a))
        rw [(h i small).2 b,x]
  unfold OL.Law.dot at hw odd
  rw [eq,hw] at odd
  contradiction

private lemma impossible {C : Finset ℕ} (hc : small C ∧ free (insert C B)) {w : ℕ}
    (hw : OL.Law.dot (mark C) w = false) {t : Trace} {s : State}
    (h : Known (mark C) s) (ok : run w t s = true) : False := by
  induction t generalizing s with
  | stop js => exact leaf_false (keep hc h js) hw ok
  | split js i l r il ir =>
    rw [run] at ok
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    rcases branch (i := i) (keep hc h js) with hs|hs
    · exact il hs hl
    · exact ir hs hr

theorem exclude {C : Finset ℕ} (hc : small C ∧ free (insert C B)) {w : ℕ}
    (hw : OL.Law.dot (mark C) w = false) {ss : List State} {ts : List Trace}
    (ok : check w ss ts = true) : ∀ s ∈ ss, ¬ respects C s.1 s.2 := by
  induction ss generalizing ts with
  | nil => simp
  | cons s ss ih =>
    cases ts with
    | nil => simp [check] at ok
    | cons t ts =>
      obtain ⟨hs,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact fun e => impossible hc hw (t := t) (known_of (s := x) e) hs
      · exact ih rest x hx

end OS01.Push

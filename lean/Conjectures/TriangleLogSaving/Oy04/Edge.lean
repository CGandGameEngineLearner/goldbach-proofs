import Conjectures.TriangleLogSaving.Oy04.Core

open Finset

private def y4Big (i j : ℕ) : ℕ :=
  if (y4RM i &&& y4RM j) == 0 then
    (((2^171-1) ^^^ y4RM i) % 2^171)
  else y4RM i

private def y4Cut (s : ℕ) : Finset ℕ := (range 171).filter fun x => s.testBit x

private theorem y4BigLin (i j : ℕ) (m : ℕ → ℝ) (hi : ouLin (y4Row i) m = 0) :
    ouLin (y4Cut (y4Big i j)) m = 0 := by
  unfold y4Big
  split
  · refine Eq.trans (b := -ouLin (y4Row i) m) ?_ (by rw [hi,neg_zero])
    unfold ouLin
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x hx
    have h := mem_range.mp hx
    simp only [y4Cut,y4Row,mem_filter,hx,true_and,Nat.testBit_mod_two_pow,
      Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true h]
    cases (y4RM i).testBit x <;> simp
  · exact hi

set_option maxRecDepth 4096 in
private theorem y4Strict (A B : ℕ) (ha : A < 2^171) (hb : B < 2^171)
    (hs : A &&& B = B) (hn : A ≠ B)
    (m : ℕ → ℝ) (hm : ∀ x ∈ range 171, 0 < m x) :
    ouLin (y4Cut A) m < ouLin (y4Cut B) m := by
  have sub : ∀ x, B.testBit x = true → A.testBit x = true := by
    intro x hx
    have ht := congrArg (fun t : ℕ => t.testBit x) hs
    change (A &&& B).testBit x = B.testBit x at ht
    simpa only [Nat.testBit_and,hx,Bool.and_true] using ht
  have witness : ∃ x ∈ range 171, A.testBit x = true ∧ B.testBit x = false := by
    by_contra hh
    apply hn
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases he : x < 171
    · cases hb' : B.testBit x with
      | true => exact sub x hb'
      | false =>
        cases ha' : A.testBit x with
        | true => exact False.elim (hh ⟨x,mem_range.mpr he,ha',hb'⟩)
        | false => rfl
    · have hv : (2:ℕ)^171 ≤ 2^x := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (ha.trans_le hv), Nat.testBit_lt_two_pow (hb.trans_le hv)]
  obtain ⟨x,hx,ha',hb'⟩ := witness
  unfold ouLin
  apply sum_lt_sum
  · intro y hy
    simp only [y4Cut,mem_filter,hy,true_and]
    by_cases hby : B.testBit y = true
    · rw [ite_eq_left hby, ite_eq_left (sub _ hby)]
    · rw [ite_eq_right hby]
      split
      · exact le_trans (neg_nonpos.mpr (hm y hy).le) (hm y hy).le
      · exact le_rfl
  · refine ⟨x,hx,?_⟩
    simp only [y4Cut,mem_filter,hx,true_and,ha',hb',Bool.false_eq_true,ite_true,ite_false]
    exact lt_trans (neg_lt_zero.mpr (hm x hx)) (hm x hx)


private def y4Prune (i j : ℕ) : Bool :=
  i == j || y4Cross i j ||
  ((y4Big i j &&& y4RM j) == y4RM j && y4Big i j != y4RM j) ||
  ((y4RM j &&& y4RM i) == y4RM i && y4RM j != y4RM i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem y4Certified :
    ((List.range 185).all fun i => (List.range 185).all (y4Prune i)) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem y4Cross_of (m : ℕ → ℝ) (hm : o4pos m) (i j : ℕ) (hi : i < 185) (hj : j < 185)
    (hij : i ≠ j) (hi' : ouLin (y4Row i) m = 0) (hj' : ouLin (y4Row j) m = 0) :
    y4Cross i j = true := by
  by_contra he
  have hu := List.all_eq_true.mp (List.all_eq_true.mp y4Certified i
    (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  simp only [y4Prune,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,hij,he,false_or] at hu
  have ha : y4Big i j < 2^171 := by
    unfold y4Big
    split
    · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    · exact y4RMlt i
  rcases hu with hu|hu
  · have hlt := y4Strict _ _ ha (y4RMlt j) hu.1 hu.2 m hm
    rw [y4BigLin i j m hi'] at hlt
    exact (ne_of_gt hlt) hj'
  · have hlt := y4Strict _ _ (y4RMlt j) (y4RMlt i) hu.1 hu.2 m hm
    change ouLin (y4Row j) m < ouLin (y4Row i) m at hlt
    rw [hj',hi'] at hlt
    exact lt_irrefl _ hlt

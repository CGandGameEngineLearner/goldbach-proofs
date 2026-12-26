import Conjectures.TriangleLogSaving.Ox04.Data
namespace OX4
open F Finset
noncomputable section

private def value (d : ℕ → ℝ) : List (ℕ × ℤ) → ℝ
  | [] => 0
  | t :: ts => (t.2 : ℝ) * lin (r t.1) d + value d ts
private def digit (x : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | t :: ts => (if (F.code t.1).testBit x then -t.2 else t.2) + digit x ts

private def verify (j : ℕ) : Prop :=
  0 < (comboData j).1 ∧ ((comboData j).2.map Prod.fst).Nodup ∧
  (∀ t ∈ (comboData j).2, t.1 ∈ I \ L ∧ t.2 ≠ 0) ∧
  ∀ x ∈ List.range 171, digit x (comboData j).2 =
    if (smallCode j).testBit x then -((comboData j).1 : ℤ) else ((comboData j).1 : ℤ)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
private lemma verified : ∀ j ∈ allIds, verify j := by
  unfold verify
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private lemma distribute (d : ℕ → ℝ) (l : List (ℕ × ℤ)) :
    value d l = ∑ x ∈ D, (digit x l : ℝ) * d x := by
  induction l with
  | nil => simp [value,digit]
  | cons t ts ih =>
    rw [value,ih,lin,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    by_cases h : (F.code t.1).testBit x = true
    · simp only [digit,Int.cast_add,r,mem_filter,hx,true_and,if_pos h,Int.cast_neg] <;> ring
    · simp only [digit,Int.cast_add,r,mem_filter,hx,true_and,if_neg h] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private lemma expansion {j : ℕ} (hj : j ∈ allIds) (d : ℕ → ℝ) :
    value d (comboData j).2 = ((comboData j).1 : ℝ) * lin (tile j) d := by
  rw [distribute,lin,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [(verified j hj).2.2.2 x (List.mem_range.mpr (mem_range.mp hx))]
  by_cases h : (smallCode j).testBit x = true
  · simp only [tile,paint,mem_filter,hx,true_and,if_pos h,Int.cast_neg,Int.cast_natCast] <;> ring
  · simp only [tile,paint,mem_filter,hx,true_and,if_neg h,Int.cast_natCast] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private lemma one {i : ℕ} (d : ℕ → ℝ)
    (hz : ∀ x ∈ I \ L, x ≠ i → lin (r x) d = 0) (hn : lin (r i) d ≠ 0)
    (l : List (ℕ × ℤ)) (nd : (l.map Prod.fst).Nodup)
    (good : ∀ t ∈ l, t.1 ∈ I \ L ∧ t.2 ≠ 0) :
    value d l = 0 ↔ i ∉ l.map Prod.fst := by
  induction l with
  | nil => simp [value]
  | cons t l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    have tail := ih nd.2 (fun u hu => good u (List.mem_cons_of_mem _ hu))
    obtain ⟨ht,ne⟩ := good t List.mem_cons_self
    by_cases e : t.1 = i
    · have z : i ∉ l.map Prod.fst := e ▸ nd.1
      have nz : (t.2 : ℝ) * lin (r i) d ≠ 0 := mul_ne_zero (by exact_mod_cast ne) hn
      simp only [value,e,tail.mpr z,add_zero,List.map_cons,List.mem_cons,
        eq_self,true_or,not_true_eq_false,iff_false]
      exact nz
    · simp only [value,hz t.1 ht e,mul_zero,zero_add,List.map_cons,List.mem_cons,
        Ne.symm e,false_or,tail]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma response {i j : ℕ} (_hi : i ∈ I \ L) (hj : j ∈ allIds) (d : ℕ → ℝ)
    (hz : ∀ x ∈ I \ L, x ≠ i → lin (r x) d = 0) (hn : lin (r i) d ≠ 0) :
    lin (tile j) d = 0 ↔ i ∉ denied j := by
  have ok := verified j hj
  have nz : ((comboData j).1 : ℝ) ≠ 0 := by exact_mod_cast ok.1.ne'
  have eq := one d hz hn _ ok.2.1 ok.2.2.1
  rw [expansion hj,mul_eq_zero,or_iff_right nz] at eq
  simpa only [denied,List.mem_toFinset] using eq

end
end OX4

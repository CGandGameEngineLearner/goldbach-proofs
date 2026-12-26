import Conjectures.TriangleLogSaving.Oy01.Base
namespace OY1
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

private def coeff (i : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | t :: ts => (if t.1 = i then t.2 else 0) + coeff i ts
def wt (p i : ℕ) := coeff i (comboData p).2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private lemma two (i j : ℕ) (ij : i ≠ j) (d : ℕ → ℝ) (a b : ℝ)
    (h : ∀ x ∈ I \ L, lin (r x) d = if x = i then a else if x = j then b else 0)
    (l : List (ℕ × ℤ)) (good : ∀ t ∈ l, t.1 ∈ I \ L ∧ t.2 ≠ 0) :
    value d l = coeff i l * a + coeff j l * b := by
  induction l with
  | nil => simp [value,coeff]
  | cons t l ih =>
    rw [value,h _ (good t List.mem_cons_self).1,ih (fun u hu =>
      good u (List.mem_cons_of_mem _ hu)),coeff,coeff]
    by_cases ti : t.1 = i
    · have tj : t.1 ≠ j := fun e => ij (ti.symm.trans e)
      simp only [if_pos ti,if_neg tj,Int.cast_add,Int.cast_zero]
      ring
    · by_cases tj : t.1 = j
      · simp only [if_neg ti,if_pos tj,Int.cast_add,Int.cast_zero] <;> ring
      · simp only [if_neg ti,if_neg tj,Int.cast_add,Int.cast_zero] <;> ring

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
lemma response {i j p : ℕ} (ij : i ≠ j) (hp : p ∈ allIds)
    {d : ℕ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ I \ L, lin (r x) d = if x = i then a else if x = j then b else 0) :
    lin (tile p) d = 0 ↔ (wt p i : ℝ) * a + (wt p j : ℝ) * b = 0 := by
  have ok := verified p hp
  have nz : ((comboData p).1 : ℝ) ≠ 0 := by exact_mod_cast ok.1.ne'
  have eq := two i j ij d a b h _ ok.2.2.1
  rw [expansion hp] at eq
  unfold wt
  rw [← eq,mul_eq_zero,or_iff_right nz]

def pin (p s i j : ℕ) : Prop :=
  (wt p i = 0 ∧ wt p j ≠ 0) ∨ (wt s i = 0 ∧ wt s j ≠ 0) ∨
    wt p i * wt s j ≠ wt p j * wt s i
instance (p s i j : ℕ) : Decidable (pin p s i j) := by unfold pin; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
lemma forced {p s i j : ℕ} {x y : ℝ}
    (test : pin p s i j)
    (h : (wt p i : ℝ) * x + (wt p j : ℝ) * y = 0)
    (g : (wt s i : ℝ) * x + (wt s j : ℝ) * y = 0) : y = 0 := by
  rcases test with t|t|t
  · rw [t.1,Int.cast_zero,zero_mul,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast t.2)
  · rw [t.1,Int.cast_zero,zero_mul,zero_add] at g
    exact (mul_eq_zero.mp g).resolve_left (by exact_mod_cast t.2)
  · have nz : (wt p i : ℝ) * (wt s j : ℝ) - (wt p j : ℝ) * (wt s i : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast t)
    refine (mul_eq_zero.mp ?_).resolve_left nz
    linear_combination (wt p i : ℝ) * g - (wt s i : ℝ) * h

end
end OY1

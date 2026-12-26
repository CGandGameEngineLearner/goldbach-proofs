import Mathlib
import Conjectures.TriangleLogSaving.Dy17.Core

open Finset ArithmeticFunction Filter
open scoped BigOperators
noncomputable section
namespace DYSeparation

/-- Bounds needed of a weight. Two differences, not just one, matter here. -/
structure Regular (f : ℝ → ℝ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  first (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) :
    |f x - f y| ≤ C * |x-y|
  second (x a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |f x - f (x-a) - (f (x-b) - f (x-b-a))| ≤ C * a * b

lemma Regular.add {f g : ℝ → ℝ} {C D : ℝ} (hf : Regular f C) (hg : Regular g D) :
    Regular (fun x => f x + g x) (C + D) where
  pos := add_nonneg hf.pos hg.pos
  first x y hx hy := by
    rw [show f x + g x - (f y + g y) = (f x - f y) + (g x - g y) by ring, add_mul]
    exact (abs_add_le ..).trans (add_le_add (hf.first _ _ hx hy) (hg.first _ _ hx hy))
  second x a b ha hb := by
    rw [show f x + g x - (f (x-a) + g (x-a)) - (f (x-b) + g (x-b) -
        (f (x-b-a) + g (x-b-a))) = (f x - f (x-a) - (f (x-b) - f (x-b-a))) +
        (g x - g (x-a) - (g (x-b) - g (x-b-a))) by ring, add_mul, add_mul]
    exact (abs_add_le ..).trans (add_le_add (hf.second x a b ha hb) (hg.second x a b ha hb))

lemma Regular.mul {f : ℝ → ℝ} {C : ℝ} (hf : Regular f C) (c : ℝ) :
    Regular (fun x => c * f x) (|c| * C) where
  pos := mul_nonneg (abs_nonneg _) hf.pos
  first x y hx hy := by
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.first x y hx hy) (abs_nonneg _)
  second x a b ha hb := by
    rw [← mul_sub, ← mul_sub, ← mul_sub, abs_mul, mul_assoc, mul_assoc, ← mul_assoc C a b]
    exact mul_le_mul_of_nonneg_left (hf.second x a b ha hb) (abs_nonneg _)

def ramp (x : ℝ) := (max 0 x)^2

lemma ramp_neg {x : ℝ} (h : x ≤ 0) : ramp x = 0 := by
  simp [ramp, max_eq_left h]

lemma ramp_pos {x : ℝ} (h : 0 ≤ x) : ramp x = x^2 := by
  simp [ramp, max_eq_right h]

lemma ramp_add (x : ℝ) : ramp x + ramp (-x) = x^2 := by
  rcases le_total 0 x with h|h
  · rw [ramp_pos h, ramp_neg (by linarith), add_zero]
  · rw [ramp_neg h, ramp_pos (by linarith), zero_add, neg_sq]

lemma ramp_diff (x a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ ramp x - ramp (x-a) - (ramp (x-b) - ramp (x-b-a)) := by
  by_cases hx : x ≤ 0
  · rw [ramp_neg hx, ramp_neg (by linarith), ramp_neg (by linarith), ramp_neg (by linarith)]
    norm_num
  rw [ramp_pos (by linarith : 0 ≤ x)]
  by_cases h : 0 ≤ x-b-a
  · rw [ramp_pos (by linarith), ramp_pos (by linarith), ramp_pos h]
    nlinarith
  rw [ramp_neg (le_of_not_ge h)]
  rcases le_total 0 (x-a) with h1|h1 <;> rcases le_total 0 (x-b) with h2|h2
  · rw [ramp_pos h1, ramp_pos h2]
    nlinarith [mul_nonneg (show 0 ≤ a-(x-b) by linarith) (show 0 ≤ a+(x-b) by linarith),
      mul_nonneg (show 0 ≤ a-(x-b) by linarith) h1, mul_nonneg h1 h2]
  · rw [ramp_pos h1, ramp_neg h2]; nlinarith
  · rw [ramp_neg h1, ramp_pos h2]; nlinarith
  · rw [ramp_neg h1, ramp_neg h2]; nlinarith

lemma ramp_reg (c : ℝ) (hc : 0 ≤ c) : Regular (fun x => ramp (x-c)) 2 where
  pos := by norm_num
  first x y hx hy := by
    have h1 : |max 0 (x-c) - max 0 (y-c)| ≤ |x-y| := by
      rcases le_total 0 (x-c) with h|h <;> rcases le_total 0 (y-c) with h'|h'
      · rw [max_eq_right h, max_eq_right h', sub_sub_sub_cancel_right]
      · rw [max_eq_right h, max_eq_left h', sub_zero, abs_of_nonneg h]; linarith [le_abs_self (x-y)]
      · rw [max_eq_left h, max_eq_right h', zero_sub, abs_neg, abs_of_nonneg h']; linarith [neg_le_abs (x-y)]
      · simp [max_eq_left h, max_eq_left h']
    have h2 : |max 0 (x-c) + max 0 (y-c)| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact (add_le_add (max_le (by norm_num) (by linarith) : max 0 (x-c) ≤ 1)
        (max_le (by norm_num) (by linarith) : max 0 (y-c) ≤ 1)).trans (by norm_num)
    unfold ramp; rw [sq_sub_sq, abs_mul]
    exact mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
  second x a b ha hb := by
    rw [show x-a-c=x-c-a by ring, show x-b-c=x-c-b by ring, show x-b-a-c=x-c-b-a by ring]
    rw [abs_of_nonneg (ramp_diff _ _ _ ha hb)]
    have h := ramp_diff (-(x-c-b-a)) a b ha hb
    rw [show -(x-c-b-a)-a=-(x-c-b) by ring, show -(x-c-b-a)-b=-(x-c-a) by ring,
        show -(x-c-a)-a=-(x-c) by ring] at h
    linarith [ramp_add (x-c), ramp_add (x-c-a), ramp_add (x-c-b), ramp_add (x-c-b-a)]

structure Window (θ : ℝ) where
  f : ℝ → ℝ
  C : ℝ
  reg : Regular f C
  bottom (x : ℝ) : x ≤ max (1/2) (2-2*θ) → f x = 0
  top (x : ℝ) : θ ≤ x → f x = x

lemma window_exists {θ : ℝ} (ht : 2/3 < θ) : Nonempty (Window θ) := by
  let a : ℝ := max (1/2) (2-2*θ)
  let b := (a+θ)/2
  have ha : 0 ≤ a := le_trans (by norm_num) (le_max_left ..)
  have h : a < θ := max_lt (by linarith) (by linarith)
  have hab : a ≤ b := by dsimp [b]; linarith
  have hbt : b ≤ θ := by dsimp [b]; linarith
  let u := (θ+a)/(θ-a)^2
  let v := 1/(2*(θ-a))
  have hreg := (((ramp_reg a ha).mul (u+v)).add
      ((ramp_reg b (ha.trans hab)).mul (-2*u))).add
      ((ramp_reg θ (ha.trans h.le)).mul (u-v))
  refine ⟨⟨_,_,hreg,?_,?_⟩⟩
  · intro x hx
    change x ≤ a at hx
    rw [ramp_neg (by linarith), ramp_neg (by linarith), ramp_neg (by linarith)]
    ring
  · intro x hx
    rw [ramp_pos (by linarith), ramp_pos (by linarith), ramp_pos (by linarith)]
    unfold u v b
    have hd : θ-a ≠ 0 := by linarith
    field_simp
    ring

variable {θ : ℝ}

lemma Window.zero (w : Window θ) : w.f 0 = 0 :=
  w.bottom 0 (le_trans (by norm_num) (le_max_left ..))

lemma Window.bound (w : Window θ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |w.f t| ≤ w.C * t := by
  simpa [w.zero,abs_of_nonneg ht] using w.reg.first t 0 ht' (by norm_num)

end DYSeparation


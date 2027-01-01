import Conjectures.EdgePublic.FerroPressureDifferentiability.Core

noncomputable section
namespace FTOD.Press.Disc
open Finset Equiv Matrix NormedSpace Lee
open scoped Classical

variable {Ω : Type} [Fintype Ω]

def wire (x y : ℂ) (u v : Bool) := tag x u * tag y v

def tie (a b : ℂ) (u v : Bool) := if u = v then (if u then a else b) else 0

def value (f : Ω → ℂ) (u v : Ω → Bool) (x y : ℂ) :=
  ∑ w, f w * wire x y (u w) (v w)

def close (f : Ω → ℂ) (u v : Ω → Bool) (a b : ℂ) :=
  ∑ w, f w * tie a b (u w) (v w)

def cell (f : Ω → ℂ) (u v : Ω → Bool) (i j : Bool) :=
  ∑ w, if u w = i ∧ v w = j then f w else 0

def regular (f : Ω → ℂ) (u v : Ω → Bool) : Prop :=
  ∀ x : ℂ, ‖x‖ < 1 → ∀ y : ℂ, ‖y‖ < 1 → value f u v x y ≠ 0

lemma unfold_value (f : Ω → ℂ) (u v : Ω → Bool) (x y : ℂ) :
    value f u v x y =
    bil (cell f u v true true) (cell f u v false true)
      (cell f u v true false) (cell f u v false false) x y := by
  unfold value cell bil
  simp only [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by cases u w <;> cases v w <;> simp [wire,tag,mul_assoc]

lemma unfold_close (f : Ω → ℂ) (u v : Ω → Bool) (a b : ℂ) :
    close f u v a b = cell f u v true true * a + cell f u v false false * b := by
  unfold close cell
  simp only [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by cases u w <;> cases v w <;> simp [tie]

lemma slot_bound {f : Ω → ℂ} {u v : Ω → Bool} (h : regular f u v) (a b : ℂ) :
    (‖a‖-‖b‖) * ‖value f u v 0 0‖ ≤ ‖close f u v a b‖ ∧
    ‖close f u v a b‖ ≤ (‖a‖+‖b‖) * ‖value f u v 0 0‖ := by
  have h' : PairFree (cell f u v true true) (cell f u v false true)
      (cell f u v true false) (cell f u v false false) := by
    intro x hx y hy
    rw [← unfold_value]
    exact h x hx y hy
  have hw := mul_le_mul_of_nonneg_right h'.diagonal_bound (norm_nonneg b)
  rw [unfold_close, unfold_value]
  simp only [bil, mul_zero, add_zero]
  have h1 := norm_sub_norm_le (cell f u v true true * a) (-(cell f u v false false * b))
  rw [norm_neg, sub_neg_eq_add, norm_mul, norm_mul] at h1
  have h2 := norm_add_le (cell f u v true true * a) (cell f u v false false * b)
  rw [norm_mul, norm_mul] at h2
  constructor <;> linarith only [hw,h1,h2]

lemma slot_ne {f : Ω → ℂ} {u v : Ω → Bool} (h : regular f u v)
    {a b : ℂ} (hb : ‖b‖ < ‖a‖) : close f u v a b ≠ 0 :=
  norm_pos_iff.mp ((mul_pos (sub_pos.mpr hb)
    (norm_pos_iff.mpr (h 0 (by simp) 0 (by simp)))).trans_le (slot_bound h a b).1)

def quadVal (f : Ω → ℂ) (u v p q : Ω → Bool) (x y r s : ℂ) :=
  ∑ w, f w * wire x y (u w) (v w) * wire r s (p w) (q w)

def quadFree (f : Ω → ℂ) (u v p q : Ω → Bool) : Prop :=
  ∀ x : ℂ, ‖x‖ < 1 → ∀ y : ℂ, ‖y‖ < 1 → ∀ r : ℂ, ‖r‖ < 1 → ∀ s : ℂ, ‖s‖ < 1 →
    quadVal f u v p q x y r s ≠ 0

def dualTie (f : Ω → ℂ) (u v p q : Ω → Bool) (a b : ℂ) :=
  ∑ w, f w * tie a b (u w) (v w) * tie a b (p w) (q w)

lemma quad_bound {f : Ω → ℂ} {u v p q : Ω → Bool} (h : quadFree f u v p q)
    {a b : ℂ} (hb : ‖b‖ < ‖a‖) :
    (‖a‖-‖b‖)^2 * ‖quadVal f u v p q 0 0 0 0‖ ≤ ‖dualTie f u v p q a b‖ ∧
    ‖dualTie f u v p q a b‖ ≤ (‖a‖+‖b‖)^2 * ‖quadVal f u v p q 0 0 0 0‖ := by
  have hs (r s : ℂ) (hr : ‖r‖ < 1) (hs : ‖s‖ < 1) :
      regular (fun w => f w * wire r s (p w) (q w)) u v := by
    intro x hx y hy
    refine Ne.symm ((Ne.symm (h x hx y hy r hr s hs)).trans_eq ?_)
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
  let g (w : Ω) := f w * tie a b (u w) (v w)
  have hc (r s : ℂ) :
      close (fun w => f w * wire r s (p w) (q w)) u v a b = value g p q r s :=
    sum_congr rfl fun _ _ => mul_right_comm _ _ _
  have hg : regular g p q := by
    intro r hr s hd
    rw [← hc]
    exact slot_ne (hs r s hr hd) hb
  have hp := slot_bound (hs 0 0 (by simp) (by simp)) a b
  have he : value (fun w => f w * wire 0 0 (p w) (q w)) u v 0 0 =
      quadVal f u v p q 0 0 0 0 := sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [hc,he] at hp
  rw [sq,sq,mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left hp.1 (sub_nonneg.mpr hb.le)).trans (slot_bound hg a b).1,
    (slot_bound hg a b).2.trans (mul_le_mul_of_nonneg_left hp.2 (by positivity))⟩

end FTOD.Press.Disc

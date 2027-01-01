import Conjectures.EdgePublic.FerroHalfCircleClockTail.PulseBase

noncomputable section
namespace FTOD.HalfPulse.Scalar
open Finset
open scoped Classical ComplexConjugate

structure Cell where
  y : ℂ
  q : ℂ
  c : ℝ

def Cell.flip (u : Cell) : Cell := ⟨conj u.y, conj u.q, u.c⟩

def Cell.Ok (u : Cell) (a κ : ℝ) : Prop :=
  ‖u.y - 1‖ ≤ κ ∧ ‖u.y - 1 - u.q‖ ≤ 2*a ∧ |(u.y - 1 - u.q).re| ≤ a*κ ∧ |u.c| ≤ 1

def Cell.read (a : ℝ) (z : ℂ) (u : Cell) := u.y + a*z*u.c

def cross (u v : Cell) := (u.q * v.y + v.q).re

variable {u v : Cell} {κ a p x : ℝ} {z w : ℂ}

lemma Cell.Ok.flip (h : u.Ok a κ) : u.flip.Ok a κ := by
  unfold Cell.Ok Cell.flip
  have he : conj u.y - 1 = conj (u.y - 1) := by simp
  simp only [he, ← map_sub, RCLike.norm_conj, Complex.conj_re]
  exact h

lemma Cell.Ok.norm (h : u.Ok a κ) (hk : κ ≤ 1) : ‖u.y‖ ≤ 2 := by
  have := norm_sub_norm_le u.y 1
  rw [norm_one] at this
  linarith only [this,h.1,hk]

lemma Cell.Ok.linear (h : u.Ok a κ) (ha : 0 < a) :
    ‖(a:ℂ)*z*u.c‖ ≤ a*‖z‖ := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos ha]
  exact mul_le_of_le_one_right (by positivity) h.2.2.2

lemma Cell.Ok.size (h : u.Ok a κ) (ha : 0 < a) (ha' : a ≤ κ) (hk : κ ≤ 1)
    (hz : ‖z‖ ≤ 1) : ‖u.read a z‖ ≤ 3 := by
  refine (norm_add_le _ _).trans ?_
  have hx := (h.linear (z:=z) ha).trans (mul_le_of_le_one_right ha.le hz)
  linarith only [hx,h.norm hk,ha',hk]

def effect (a : ℝ) (z w : ℂ) (u v : Cell) := u.read a z * v.read a w - 1

lemma effect_size (h : u.Ok a κ) (g : v.Ok a κ)
    (ha : 0 < a) (ha' : a ≤ κ) (hk : κ ≤ 1) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖effect a z w u v‖ ≤ 10 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_one]
  linarith only [mul_le_mul (h.size ha ha' hk hz) (g.size ha ha' hk hw) (norm_nonneg _)
    (by norm_num)]

lemma effect_re (h : u.Ok a κ) (g : v.Ok a κ)
    (ha : 0 < a) (ha' : a ≤ κ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |(effect a z w u v).re - cross u v - (a*z.re*u.c + a*w.re*v.c)| ≤ 7*a*κ := by
  have h₁ := (h.linear (z:=z) ha).trans (mul_le_of_le_one_right ha.le hz)
  have h₂ := (g.linear (z:=w) ha).trans (mul_le_of_le_one_right ha.le hw)
  have hp : ‖u.read a z - 1‖ ≤ 2*κ := by
    rw [Cell.read,add_sub_right_comm]
    exact (norm_add_le _ _).trans (by linarith only [h.1,h₁,ha'])
  have hq : ‖u.y - 1 - u.q + a*z*u.c‖ ≤ 3*a :=
    (norm_add_le _ _).trans (by linarith only [h.2.1,h₁])
  have he :
      effect a z w u v - (u.q*v.y+v.q) - (a*z*u.c+a*w*v.c) =
      (u.y-1-u.q) + (v.y-1-v.q) +
      (u.y-1-u.q+a*z*u.c)*(v.y-1) + (u.read a z-1)*(a*w*v.c) := by
    unfold effect Cell.read
    ring
  have h₃ := (Complex.abs_re_le_norm ((u.y-1-u.q+a*z*u.c)*(v.y-1))).trans
    ((norm_mul_le _ _).trans (mul_le_mul hq g.1 (norm_nonneg _) (by positivity)))
  have h₄ := (Complex.abs_re_le_norm ((u.read a z-1)*(a*w*v.c))).trans
    ((norm_mul_le _ _).trans (mul_le_mul hp h₂ (norm_nonneg _) (by linarith)))
  unfold cross
  have ht : (a*z.re*u.c + a*w.re*v.c) = ((a:ℂ)*z*u.c+a*w*v.c).re := by simp
  rw [ht,← Complex.sub_re,← Complex.sub_re,he,Complex.add_re,Complex.add_re,Complex.add_re]
  exact (Press.Sample.Slot.abs_plus
    (Press.Sample.Slot.abs_plus (Press.Sample.Slot.abs_plus h.2.2.1 g.2.2.1) h₃) h₄).trans
    (by linarith)

end FTOD.HalfPulse.Scalar

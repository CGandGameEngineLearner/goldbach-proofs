import Conjectures.EdgePublic.FerroHalfCircleClockTail.PulseScalarLocal

noncomputable section
namespace FTOD.HalfPulse.Scalar
open Finset
open scoped Classical ComplexConjugate

open Press.Sample

variable {u v : Cell} {κ a p x : ℝ} {z : ℂ}

def Cell.pick (u : Cell) (a : ℝ) (z : ℂ) : Option Bool → ℂ
  | none => 1
  | some true => u.read a z
  | some false => u.flip.read a z

def same (p a x : ℝ) (u v : Cell) := 1+p*(effect a x (-x) u v).re

def mix (p a : ℝ) (z : ℂ) (u v : Cell) :=
  ∑ i, (Press.Sample.mass p i:ℂ)*(u.pick a z i * conj (v.pick a z i))

theorem same_eq (u v : Cell) (p a x : ℝ) :
    ∑ i, (Press.Sample.mass p i:ℂ)*(u.pick a x i * v.pick a (-x) i) = (same p a x u v : ℂ) := by
  rw [Fintype.sum_option,Fintype.sum_bool,same,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.re_eq_add_conj]
  simp only [Cell.pick, Cell.read,Cell.flip,Press.Sample.mass,effect,map_sub,map_add,map_mul,
    map_neg,Complex.conj_ofReal,map_one,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem mix_zero (u v : Cell) (p a : ℝ) :
    mix p a 0 u v = (same p a 0 u v.flip : ℂ) := by
  rw [← same_eq,mix]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i with
  | none => simp [Cell.pick]
  | some b => cases b <;> simp [Cell.pick,Cell.read,Cell.flip]

structure Budget (a κ p : ℝ) : Prop where
  ha : 0 < a
  ha' : a ≤ κ
  hk : κ ≤ 1
  hp : 0 < p
  hl : p ≤ 1/20
  hs : p ≤ a*κ

private lemma exp_minor {u : ℝ} (hu : -(1/2) ≤ u) :
    Real.exp (u - 2*u^2) ≤ 1+u := by
  have h : 0 < 1+u := by linarith
  rw [← Real.le_log_iff_exp_le h]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h)
  rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg u)]

lemma same_lo (h : u.Ok a κ) (g : v.Ok a κ) (b : Budget a κ p)
    (hx : |x| ≤ 1) :
    Real.exp (p*(cross u v + a*x*(u.c-v.c) - 207*a*κ)) ≤ same p a x u v := by
  have hx' : ‖(x:ℂ)‖ ≤ 1 := by simpa using hx
  have hy : ‖(-(x:ℂ))‖ ≤ 1 := (norm_neg _).le.trans hx'
  have hq := (abs_le.mp (effect_re h g b.ha b.ha' hx' hy)).1
  rw [Complex.neg_re,Complex.ofReal_re] at hq
  have hd := (Complex.abs_re_le_norm _).trans (effect_size h g b.ha b.ha' b.hk hx' hy)
  have hr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd 2) b.hp.le
  rw [sq_abs] at hr
  have hmin : -(1/2) ≤ p * (effect a x (-x) u v).re := by
    linarith only [b.hl,mul_le_mul_of_nonneg_left (abs_le.mp hd).1 b.hp.le]
  refine le_trans (Real.exp_le_exp.mpr ?_) (exp_minor hmin)
  rw [mul_pow,pow_two p]
  linarith only [mul_le_mul_of_nonneg_left hq b.hp.le, mul_le_mul_of_nonneg_left hr b.hp.le,
    mul_le_mul_of_nonneg_left b.hs b.hp.le]

lemma read_diff (h : u.Ok a κ) (g : v.Ok a κ) (b : Budget a κ p) (hz : ‖z‖ ≤ 1) :
    ‖u.read a z * conj (v.read a z) - u.read a 0 * conj (v.read a 0)‖ ≤ 5*a*‖z‖ := by
  have ha := b.ha
  rw [show u.read a z * conj (v.read a z) - u.read a 0 * conj (v.read a 0) =
    (a*z*u.c)*conj (v.read a z) + u.y*conj (a*z*v.c) by
      simp only [Cell.read,map_add,map_mul,map_zero]
      ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul u.y,RCLike.norm_conj,RCLike.norm_conj]
  linarith only [mul_le_mul (h.linear ha) (g.size ha b.ha' b.hk hz)
      (norm_nonneg _) (show 0 ≤ a*‖z‖ by positivity),
    mul_le_mul (h.norm b.hk) (g.linear (z:=z) ha) (norm_nonneg _) (by norm_num)]

lemma mix_diff (h : u.Ok a κ) (g : v.Ok a κ) (b : Budget a κ p) (hz : ‖z‖ ≤ 1) :
    ‖mix p a z u v - mix p a 0 u v‖ ≤ p*(5*a*‖z‖) := by
  rw [mix,mix,Fintype.sum_option,Fintype.sum_option,Fintype.sum_bool,Fintype.sum_bool]
  simp only [Cell.pick,Press.Sample.mass,add_sub_add_left_eq_sub,← mul_add,← mul_sub, add_sub_add_comm (u.read a z * _) (u.flip.read a z * _) _ _]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos b.hp)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    (read_diff h g b hz) (read_diff h.flip g.flip b hz))) (half_pos b.hp).le).trans ?_
  exact le_of_eq (by ring)

lemma mix_hi (h : u.Ok a κ) (g : v.Ok a κ) (b : Budget a κ p) (hz : ‖z‖ ≤ 1) :
    ‖mix p a z u v‖ ≤ Real.exp (p*(cross u v.flip + 7*a*κ + 5*a*‖z‖)) := by
  have hq := (abs_le.mp (effect_re h g.flip b.ha b.ha' (z:=0) (w:=0)
    (by simp) (by simp))).2
  simp only [Complex.zero_re,mul_zero,zero_mul,add_zero,sub_zero] at hq
  have hp := (norm_sub_norm_le (mix p a z u v) (mix p a 0 u v)).trans (mix_diff h g b hz)
  rw [mix_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ((Real.exp_pos _).trans_le
    (same_lo h g.flip b (x:=0) (by norm_num)))] at hp
  simp only [same,Complex.ofReal_zero,neg_zero] at hp
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [hp,mul_le_mul_of_nonneg_left hq b.hp.le]

end FTOD.HalfPulse.Scalar

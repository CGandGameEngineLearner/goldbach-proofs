import Conjectures.Goldbach.PoleLong.EvenArithmetic
import Conjectures.Goldbach.PoleLong.PrimePool

/-! Two expressions for the Abel mean of squared even-frequency traces. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter EvenKernel
open scoped Topology

def lens (r a : ℝ) := (1-r)^2 / ((1-r)^2 + 4*r*Real.sin a ^ 2)
def point (r a : ℝ) := ((1-r) + (1+r)*lens r a) / 2
def kernel (r a b : ℝ) := (point r (a-b) + point r (a+b))/2
def coeff (S : Finset ℕ) (k : ℕ) := ∑ p ∈ S, EvenKernel.wave k (angle p)
def trace (S : Finset ℕ) (r : ℝ) :=
  ∑ p ∈ S, ∑ q ∈ S, kernel r (angle p) (angle q)

theorem den_pos {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (a : ℝ) :
    0 < (1-r)^2 + 4*r*Real.sin a ^ 2 := by
  have := sub_pos.mpr hu
  positivity

theorem point_nn {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (a : ℝ) : 0 ≤ point r a := by
  have := sub_pos.mpr hu
  unfold point lens
  positivity

theorem kernel_nn {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (a b : ℝ) :
    0 ≤ kernel r a b := div_nonneg (add_nonneg (point_nn hr hu _) (point_nn hr hu _)) (by norm_num)

theorem point_eq {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (a : ℝ) :
    point r a = (1-r) * ((1-r*Real.cos (2*a))/((1-r)^2 + 4*r*Real.sin a^2)) := by
  have hd := den_pos hr hu a
  rw [point,lens,Real.cos_two_mul,show Real.cos a ^ 2 = 1-Real.sin a ^ 2 by
    linarith [Real.sin_sq_add_cos_sq a]]
  field_simp
  ring

open Complex in
theorem point_sum {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (a : ℝ) :
    HasSum (fun k : ℕ => (1-r)*r^k * EvenKernel.wave k a) (point r a) := by
  let z := (r:ℂ) * exp ((↑(2*a):ℂ) * I)
  have hz : ‖z‖ < 1 := by simp [z,norm_exp,abs_of_nonneg hr,hu]
  have h := (hasSum_re (hasSum_geometric_of_norm_lt_one hz)).mul_left (1-r)
  have he : (1-r) * ((1-z)⁻¹).re = point r a := by
    have ha : z.re = r * Real.cos (2*a) := by simp [z, exp_re]
    have hb : z.im = r * Real.sin (2*a) := by simp [z, exp_im]
    have hd : normSq (1-z) = (1-r)^2 + 4*r*Real.sin a^2 := by
      rw [normSq_apply,sub_re,one_re,sub_im,one_im,ha,hb]
      have hc : Real.cos (2*a) = 1 - 2*Real.sin a^2 := by
        rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq a]
      linear_combination r^2 * Real.sin_sq_add_cos_sq (2*a) - 2*r*hc
    rw [point_eq hr hu,inv_re,hd,sub_re,one_re,ha]
  rw [← he]
  refine h.congr_fun fun k => ?_
  have ha : z^k = (↑(r^k):ℂ) * exp ((↑(↑(2*k:ℕ)*a:ℝ):ℂ)*I) := by
    unfold z
    rw [mul_pow,← exp_nat_mul,ofReal_pow]
    push_cast
    congr 2
    ring
  rw [ha,mul_re,ofReal_re,ofReal_im]
  simp [exp_re,EvenKernel.wave,mul_assoc]

theorem kernel_sum {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (a b : ℝ) :
    HasSum (fun k : ℕ => (1-r)*r^k * (EvenKernel.wave k a * EvenKernel.wave k b)) (kernel r a b) := by
  refine (((point_sum hr hu (a-b)).add (point_sum hr hu (a+b))).div_const 2).congr_fun fun k => ?_
  simp only [EvenKernel.wave,mul_sub,mul_add,Real.cos_sub,Real.cos_add]
  ring

theorem two_traces {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (S : Finset ℕ) :
    HasSum (fun k : ℕ => (1-r)*r^k * (coeff S k)^2) (trace S r) := by
  have h := hasSum_sum (s:=S) fun p _ => hasSum_sum (s:=S) fun q _ =>
    kernel_sum hr hu (angle p) (angle q)
  refine h.congr_fun fun k => ?_
  rw [coeff,pow_two,sum_mul_sum]
  simp only [mul_sum]

end HeckeShadow.Pole

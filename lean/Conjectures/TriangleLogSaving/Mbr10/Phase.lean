import Conjectures.TriangleLogSaving.Mbr10.Groups

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset
open GammaSketch (E)
open scoped Classical
noncomputable section
namespace MBR.Kernel

def spin (a : ℝ) := sin (3*a)
def width (a : ℝ) := spin a ^ 3 / 1000000

theorem spin_pos {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/1000) : 0 < spin a :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_gt_three])

theorem width_pos {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/1000) : 0 < width a := by
  have := spin_pos ha ha'
  unfold width; positivity

theorem width_le (a : ℝ) : width a ≤ 1 := by
  have hs : spin a ≤ 1 := sin_le_one _
  have : spin a ^ 3 ≤ 1 := by
    rcases le_total 0 (spin a) with h|h
    · simpa using pow_le_pow_left₀ h hs 3
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (spin a)) h]
  unfold width
  linarith

def multiplier (a : ℝ) (o : Act) := E (3*offset a o)
def diff (a : ℝ) (b j : Bool) := multiplier a (some (b,j)) - 1

theorem mult_none (a : ℝ) : multiplier a none = 1 := by simp [multiplier,offset,E]
theorem mult_norm (a : ℝ) (o : Act) : ‖multiplier a o‖ = 1 := GammaSketch.Wave.phase _

theorem osc_shift {T : ℝ} (hT : 1 < T) (a z : ℝ) (o : Act) :
    osc T (shift T a z o) = osc T z * multiplier a o := by
  rw [osc,osc,shift,multiplier,GammaSketch.Wave.comp]
  have hl := (log_pos hT).ne'
  congr 1
  field_simp

theorem diff_factor (a : ℝ) (b : Bool) :
    diff a b false = diff a b true * (1 + multiplier a (some (b,true))) := by
  let q := multiplier a (some (b,true))
  have he : multiplier a (some (b,false)) = q*q := by
    change E (3*(2*step a b)) = E (3*step a b)*E (3*step a b)
    rw [GammaSketch.Wave.comp]
    congr 1
    ring
  rw [diff,diff,he]
  change q*q-1 = (q-1)*(1+q)
  ring

theorem mult_im {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/1000) (b : Bool) :
    |(multiplier a (some (b,true))).im| = spin a := by
  have hh : 0 < sin (3*a) := spin_pos ha ha'
  change |(E (3*step a b)).im| = sin (3*a)
  rw [E,mul_comm,Complex.exp_ofReal_mul_I_im]
  cases b <;> simp [step,abs_of_pos hh]

theorem planar (q u : ℂ) (hq : ‖q‖ = 1) :
    |q.im| *‖u‖ ≤ 3*|u.re| + |(u*(1+q)).re| := by
  have ha := Complex.abs_re_le_norm q
  have hb := Complex.abs_im_le_norm q
  have he : u.im * q.im = u.re * (1+q.re) - (u*(1+q)).re := by
    simp [Complex.mul_re]
  have h : |u.im| *|q.im| ≤ |u.re| *2 + |(u*(1+q)).re| := by
    rw [←abs_mul,he]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have hh : |1+q.re| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one];linarith)
    gcongr
  have hh := mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im u) (abs_nonneg q.im)
  linarith [mul_le_mul_of_nonneg_right (hb.trans_eq hq) (abs_nonneg u.re)]

theorem phase_lower {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/1000) (b : Bool) (z : ℂ) :
    spin a ^ 3 * ‖z‖ ≤ 3*|(z * (diff a b true * diff a b true)).re| +
      |(z * (diff a b true * diff a b false)).re| := by
  let q := multiplier a (some (b,true))
  let p := diff a b true
  have hi : |q.im| = spin a := mult_im ha ha' b
  have hp : spin a ≤ ‖p‖ := by
    rw [←hi]
    have hh := Complex.abs_im_le_norm (q-1)
    simpa [p,diff,q] using hh
  have hs := spin_pos ha ha'
  have hh := planar q (z*(p*p)) (mult_norm _ _)
  rw [hi,norm_mul,norm_mul, mul_assoc z, mul_assoc p p] at hh
  rw [diff_factor]
  apply le_trans _ hh
  calc
    _ = spin a * (‖z‖ * (spin a * spin a)) := by ring
    _ ≤ _ := by gcongr

end MBR.Kernel
end

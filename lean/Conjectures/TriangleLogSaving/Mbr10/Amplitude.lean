import Conjectures.TriangleLogSaving.Mbr10.Digamma

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real
open GammaSketch (ρ E)
open scoped Classical
noncomputable section
namespace MBR.Kernel

def amp (T y v : ℝ) := ((√T:ℝ):ℂ)^3 *
  (Complex.Gamma (ρ y) * Complex.Gamma (ρ v) / Complex.Gamma (1+ρ y+ρ v))

def osc (T x : ℝ) := E (3*log T*x)

def raw (T y v : ℝ) := amp T y v * (osc T y * osc T v)

def entry (T y v : ℝ) := (raw T y v).re

theorem amp_symm (T y v : ℝ) : amp T y v = amp T v y := by
  unfold amp
  rw [add_right_comm (1:ℂ),mul_comm (Complex.Gamma (ρ y))]

theorem raw_symm (T y v : ℝ) : raw T y v = raw T v y := by
  rw [raw,raw,amp_symm T y v,mul_comm (osc T y)]

theorem entry_symm (T y v : ℝ) : entry T y v = entry T v y := congrArg Complex.re (raw_symm T y v)

theorem raw_eq (T y v : ℝ) :
    raw T y v = ((√T:ℝ):ℂ)^3 * GammaSketch.K (T^3) y v := by
  rw [raw,amp,osc,osc,GammaSketch.Wave.comp,GammaSketch.K,Real.log_pow,Nat.cast_ofNat,
    show 3 * log T * y + 3 * log T * v = (y+v)*(3*log T) by ring]
  ring

theorem osc_norm (T y : ℝ) : ‖osc T y‖ = 1 := GammaSketch.Wave.phase _

theorem raw_norm (T y v : ℝ) : ‖raw T y v‖ = ‖amp T y v‖ := by
  rw [raw,norm_mul,norm_mul,osc_norm,osc_norm,mul_one,mul_one]

theorem amp_sq {T : ℝ} (hT : 0 ≤ T) (y v : ℝ) :
    ‖amp T y v‖ ^ 2 = T * (T^2 * ‖GammaSketch.K (T^3) y v‖^2) := by
  rw [←raw_norm,raw_eq,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),mul_pow,←pow_mul,mul_comm (3:ℕ),pow_mul,sq_sqrt hT]
  ring

theorem amp_lower {T y v : ℝ} (hT : 1 ≤ T)
    (hy : y ∈ Set.Icc T (2*T)) (hv : v ∈ Set.Icc T (2*T)) :
    1/10 ≤ ‖amp T y v‖ := by
  have hh := GammaSketch.GD.scaled (N:=T^3) hT (hT.trans hy.1) (hT.trans hv.1)
    (by linarith [hy.2,hv.2])
  rw [←amp_sq (by linarith : 0 ≤ T)] at hh
  nlinarith [pi_gt_three,norm_nonneg (amp T y v)]

theorem growth_ratio (y v : ℝ) :
    sinh (π*(y+v)) / (cosh (π*y)*cosh (π*v)) ≤ 2 := by
  have hy := cosh_pos (π*y)
  have hv := cosh_pos (π*v)
  rw [div_le_iff₀ (mul_pos hy hv),mul_add,sinh_add]
  linarith [mul_le_mul_of_nonneg_right (sinh_lt_cosh (π*y)).le hv.le,
    mul_le_mul_of_nonneg_left (sinh_lt_cosh (π*v)).le hy.le]

theorem amp_upper {T y v : ℝ} (hT : 1 ≤ T) (hy : T ≤ y) (hv : T ≤ v) :
    ‖amp T y v‖ ≤ 3 := by
  have ht : 0 < T := by linarith
  have h : 0 < y+v := by linarith
  have hs := sinh_pos_iff.mpr (show 0 < π*(y+v) by positivity)
  have h1 := cosh_pos (π*y)
  have h2 := cosh_pos (π*v)
  have hratio := growth_ratio y v
  have hd : T^3 / ((1+(y+v)^2)*(y+v)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ ht.le (by linarith : T ≤ y+v) 3]
  have he : ‖amp T y v‖^2 = π*(T^3 / ((1+(y+v)^2)*(y+v))) *
      (sinh (π*(y+v)) / (cosh (π*y)*cosh (π*v))) := by
    rw [amp_sq ht.le,GammaSketch.GD.size_K _ _ _ h]
    field_simp
  have hb : ‖amp T y v‖^2 ≤ 4*1*2 := by
    rw [he]
    exact mul_le_mul (mul_le_mul pi_lt_four.le hd (by positivity) (by norm_num)) hratio
      (by positivity) (by norm_num)
  nlinarith

theorem entry_abs {T y v : ℝ} (hT : 1 ≤ T) (hy : T ≤ y) (hv : T ≤ v) :
    |entry T y v| ≤ 3 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [raw_norm]
  exact amp_upper hT hy hv

end MBR.Kernel
end

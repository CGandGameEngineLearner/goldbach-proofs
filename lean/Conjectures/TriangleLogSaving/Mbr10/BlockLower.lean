import Conjectures.TriangleLogSaving.Mbr10.Second

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset
open scoped Classical
noncomputable section
namespace MBR.Kernel

open Clusters
variable {ι : Type} {T a B : ℝ} {z : ι → ℝ} {x : ι → Act → ℝ} {D : Finset ι} {n : ℕ}

def mainValue (g : Groups T B (width a) z D n) (i r : Fin n) :=
  amp T (z (g.center i)) (z (g.center r)) *
  ((∑ t ∈ g.rows i, osc T (z t)) * (∑ t ∈ g.rows r, osc T (z t)))

theorem main_large (ht : 2 ≤ T) (h : Aligned T a z x D)
    (g : Groups T B (width a) z D n) (i r : Fin n) :
    1/40 * ((g.rows i).card:ℝ) * (g.rows r).card ≤ ‖mainValue g i r‖ := by
  have hu := amp_lower (by linarith : 1 ≤ T) (h.mem (g.sub i (g.mem i))) (h.mem (g.sub r (g.mem r)))
  rw [mainValue,norm_mul,norm_mul]
  have hc (j : Fin n) : (g.rows j).card/2 ≤ ‖∑ t ∈ g.rows j, osc T (z t)‖ := by
    linarith [g.coherent j]
  calc
    _ = 1/10 * (((g.rows i).card:ℝ)/2 * ((g.rows r).card/2)) := by ring
    _ ≤ _ := mul_le_mul hu (mul_le_mul (hc i) (hc r) (by positivity) (by positivity))
      (by positivity) (by positivity)

theorem block_err (ht : 2 ≤ T) (h : Aligned T a z x D)
    (g : Groups T B (width a) z D n) (i r : Fin n) (b j k : Bool) :
    |block (matrix T x) b (g.rows i) (g.rows r) j k -
      (mainValue g i r * (diff a b j * diff a b k)).re| ≤
      (g.rows i).card * ((g.rows r).card * (1120 * width a)) := by
  let y := z (g.center i)
  let w := z (g.center r)
  let V (t s : ι) := (amp T y w * (osc T (z t)*osc T (z s)) * (diff a b j * diff a b k)).re
  have he : (mainValue g i r * (diff a b j * diff a b k)).re =
      ∑ t ∈ g.rows i, ∑ s ∈ g.rows r, V t s := by
    unfold mainValue V y w
    simp only [sum_mul,mul_sum,Complex.re_sum]
    exact sum_comm
  rw [he,block,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro t ht'
  rw [←sum_sub_distrib,←nsmul_eq_mul,←sum_const]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun s hs => approx_cross ht h (g.sub i ht') (g.sub r hs)
    (h.mem (g.sub i (g.mem i))) (h.mem (g.sub r (g.mem r))) (g.close i t ht') (g.close r s hs) b j k

theorem block_estimate (ha : 0 < a) (ha' : a ≤ 1/1000) (ht : 2 ≤ T) (h : Aligned T a z x D)
    (g : Groups T B (width a) z D n) (i r : Fin n) (b : Bool) :
    spin a ^ 3/100 * (g.rows i).card * (g.rows r).card ≤
    3*|block (matrix T x) b (g.rows i) (g.rows r) true true| +
      |block (matrix T x) b (g.rows i) (g.rows r) true false| := by
  have hs := spin_pos ha ha'
  have hm := mul_le_mul_of_nonneg_left (main_large ht h g i r)
    (show 0 ≤ spin a ^ 3 by positivity)
  have he (j : Bool) := block_err ht h g i r b true j
  have he' (j : Bool) :
      |(mainValue g i r * (diff a b true * diff a b j)).re| -
        |block (matrix T x) b (g.rows i) (g.rows r) true j| ≤
        (g.rows i).card * ((g.rows r).card * (1120 * (spin a ^ 3/1000000))) := by
    apply (abs_sub_abs_le_abs_sub _ _).trans
    rw [abs_sub_comm]
    exact he j
  have hh := phase_lower ha ha' b (mainValue g i r)
  linarith only [hh,he' true,he' false,hm,show 0 ≤ spin a ^ 3*
    ((g.rows i).card:ℝ) * (g.rows r).card by positivity]

def gap (a : ℝ) := spin a ^ 3/100 * (rate (width a))^2

theorem gap_pos (ha : 0 < a) (ha' : a ≤ 1/1000) : 0 < gap a := by
  have := spin_pos ha ha'
  have := rate_pos (width_pos ha ha')
  unfold gap
  positivity

theorem block_sq (ha : 0 < a) (ha' : a ≤ 1/1000) (ht : 2 ≤ T) (h : Aligned T a z x D)
    (g : Groups T B (width a) z D n) (i r : Fin n) (b : Bool) :
    (gap a * log T ^ 2)^2/10 ≤ ∑ j, ∑ k,
      (block (matrix T x) b (g.rows i) (g.rows r) j k)^2 := by
  have hs := spin_pos ha ha'
  have hL := log_pos (by linarith : 1 < T)
  have hr := rate_pos (width_pos ha ha')
  let u (j k : Bool) := block (matrix T x) b (g.rows i) (g.rows r) j k
  have hh : gap a * log T ^ 2 ≤ 3*|u true true| + |u true false| := by
    refine le_trans ?_ (block_estimate ha ha' ht h g i r b)
    rw [gap,show spin a ^ 3 / 100 * rate (width a)^2 * log T^2 =
      spin a ^ 3 / 100 * (rate (width a)*log T) * (rate (width a)*log T) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (g.large i) (by positivity)) (g.large r)
      (by positivity) (by positivity)
  have hp := gap_pos ha ha'
  have hh' := pow_le_pow_left₀ (by positivity) hh 2
  change _ ≤ ∑ j, ∑ k, u j k ^ 2
  simp only [Fintype.sum_bool]
  have hxy (x y : ℝ) : (3*|x|+|y|)^2 ≤ 10*(x^2+y^2) := by
    nlinarith [sq_nonneg (|x| - 3*|y|),sq_abs x,sq_abs y]
  linarith only [hh',hxy (u true true) (u true false),
    sq_nonneg (u false true),sq_nonneg (u false false)]

end MBR.Kernel
end

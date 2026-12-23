import Conjectures.TriangleLogSaving.Mbr10.Packets

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset
open GammaSketch (ρ)
open scoped Classical
noncomputable section
namespace MBR.Beta

open Kernel (osc osc_norm raw amp entry)

def u (T y : ℝ) := osc T y * (T:ℂ) / ρ y
def p (T y : ℝ) := osc T y * (1+1/ρ y)

theorem rho_ge {T y : ℝ} (h : T ≤ y) : T ≤ ‖ρ y‖ := by
  apply h.trans
  simpa [ρ] using Complex.im_le_norm (ρ y)

theorem u_cap {T y : ℝ} (ht : 1 ≤ T) (hy : T ≤ y) : ‖u T y‖ ≤ 2 := by
  rw [u,norm_div,norm_mul,osc_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ T)]
  exact (div_le_one_of_le₀ (rho_ge hy) (norm_nonneg _)).trans (by norm_num)

theorem p_cap {T y : ℝ} (ht : 1 ≤ T) (hy : T ≤ y) : ‖p T y‖ ≤ 2 := by
  rw [p,norm_mul,osc_norm,one_mul]
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_div,norm_one]
  linarith [div_le_one_of_le₀ (ht.trans (rho_ge hy)) (norm_nonneg _)]

theorem factor {T : ℝ} (ht : 1 ≤ T) (y v : ℝ) :
    raw T y v = ((√T:ℝ):ℂ) * ((u T y * osc T v + p T y * u T v) *
      Complex.betaIntegral (ρ y+1) (ρ v+1)) := by
  rw [raw,amp,GammaSketch.Wave.beta_factor _ _ (by norm_num [ρ]) (by norm_num [ρ])]
  rw [show ((√T:ℝ):ℂ)^3 = ((√T:ℝ):ℂ) * T by
    rw [pow_succ,←Complex.ofReal_pow,sq_sqrt (by linarith),mul_comm]]
  unfold u p
  ring

variable {ι : Type} {S : Finset ι} {z : ι → ℝ} {T M : ℝ}

def reEnergy (S : Finset ι) (x : ι → ℝ) := ∑ i ∈ S, x i ^ 2

theorem adjust (x : ι → ℝ) (f : ι → ℂ) (hf : ∀ i ∈ S, ‖f i‖ ≤ 2) :
    energy S (fun i => (x i:ℂ) * f i) ≤ 4 * reEnergy S x := by
  rw [energy,reEnergy,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hf i hi,norm_nonneg (f i)]) (sq_nonneg _)

theorem pair_cap (hm : 0 ≤ M) (hl : Local z S M) (x y : ι → ℝ)
    (f g : ι → ℂ) (hf : ∀ i ∈ S, ‖f i‖ ≤ 2) (hg : ∀ i ∈ S, ‖g i‖ ≤ 2) :
    ‖pair S z (fun i => (x i:ℂ)*f i) (fun i => (y i:ℂ)*g i)‖ ≤
      32*M*GammaSketch.Wave.total * (reEnergy S x + reEnergy S y) := by
  have htot := GammaSketch.Wave.total_nonneg
  apply (beta_bound hm hl _ _).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (adjust x f hf) (adjust y g hg))
    (show 0 ≤ 8*M*GammaSketch.Wave.total by positivity)).trans_eq
  ring

def bound := 64*GammaSketch.Wave.total + 1

theorem bound_pos : 0 < bound := by unfold bound; linarith [GammaSketch.Wave.total_nonneg]

theorem both_cap (ht : 1 ≤ T) (hm : 0 ≤ M) (hl : Local z S M)
    (hz : ∀ i ∈ S, T ≤ z i) (x y : ι → ℝ) :
    ‖∑ i ∈ S, ∑ j ∈ S, (x i:ℂ) * (y j:ℂ) * raw T (z i) (z j)‖ ≤
    bound * (√T*M) * (reEnergy S x + reEnergy S y) := by
  let f (i : ι) := u T (z i)
  let g (i : ι) := osc T (z i)
  let r (i : ι) := p T (z i)
  have hf (i : ι) (hi : i ∈ S) : ‖f i‖ ≤ 2 := u_cap ht (hz i hi)
  have hg (i : ι) (_ : i ∈ S) : ‖g i‖ ≤ 2 := (osc_norm _ _).le.trans (by norm_num)
  have hr (i : ι) (hi : i ∈ S) : ‖r i‖ ≤ 2 := p_cap ht (hz i hi)
  have he : (∑ i ∈ S, ∑ j ∈ S, (x i:ℂ) * (y j:ℂ) * raw T (z i) (z j)) =
      ((√T:ℝ):ℂ) * (pair S z (fun i => (x i:ℂ)*f i) (fun j => (y j:ℂ)*g j) +
        pair S z (fun i => (x i:ℂ)*r i) (fun j => (y j:ℂ)*f j)) := by
    rw [pair,pair,←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [factor ht]
    unfold f g r
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (pair_cap hm hl x y f g hf hg) (pair_cap hm hl x y r f hr hf))) (sqrt_nonneg _)).trans
  have hn (x : ι → ℝ) : 0 ≤ reEnergy S x := sum_nonneg fun _ _ => sq_nonneg _
  have hh := mul_nonneg (mul_nonneg (sqrt_nonneg T) hm) (add_nonneg (hn x) (hn y))
  unfold bound
  linarith only [hh]

theorem weak (ht : 1 ≤ T) (hm : 0 ≤ M) (hl : Local z S M)
    (hz : ∀ i ∈ S, T ≤ z i) (x y : ι → ℝ) :
    |∑ i ∈ S, ∑ j ∈ S, x i * y j * entry T (z i) (z j)| ≤
    bound * (√T*M) * (reEnergy S x + reEnergy S y) := by
  have hh := (Complex.abs_re_le_norm _).trans (both_cap ht hm hl hz x y)
  simpa only [Complex.re_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero,add_zero,entry] using hh

end MBR.Beta
end

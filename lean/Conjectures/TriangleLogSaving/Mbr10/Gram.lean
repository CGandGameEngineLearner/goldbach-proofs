import Conjectures.TriangleLogSaving.Mbr10.Quadratic
import Conjectures.TriangleLogSaving.Mbr10.Count

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset Filter MBar MBarLog
open AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open scoped ComplexConjugate
noncomputable section
namespace MBR

def single (c : ℕ → ℂ) (i : ℕ) (y : ℝ) := (c i * wave (log i) y).re
def dirpoly (K : ℕ) (c : ℕ → ℂ) (y : ℝ) := ∑ i ∈ grid K, single c i y
def zeroWt (Z : ZetaZeroEnumeration) (T : ℝ) (n : ℕ) :=
  2*π*cutw T (Z.zero n).im

theorem wave_sub (a b t : ℝ) : wave (a-b) t = wave a t * conj (wave b t) := by
  change cis ((a-b)*t) = cis (a*t)*conj (cis (b*t))
  rw [sub_mul,cis_sub]

theorem re_prod (z w : ℂ) : 2*z.re*w.re = (z*conj w).re + (z*w).re := by
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem single_prod (c : ℕ → ℂ) (i j : ℕ) (t : ℝ) :
    2*single c i t*single c j t =
    (wave (log i-log j) t * (c i*conj (c j))).re +
    (wave (log i+log j) t * (c i*c j)).re := by
  rw [single,single,re_prod,wave_sub,wave_add,map_mul]
  exact congrArg₂ (·+·) (congrArg Complex.re (by ring)) (congrArg Complex.re (by ring))

theorem sum_re (Z : ZetaZeroEnumeration) (T x : ℝ) (z : ℂ) :
    (FT Z T x * z).re = ∑ n ∈ posNum Z (3*T),
      zeroWt Z T n * (wave x (Z.zero n).im * z).re := by
  rw [FT,mul_sum,sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro n _
  rw [←mul_assoc, mul_assoc (((2*π:ℝ):ℂ)*_),←Complex.ofReal_mul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zeroWt]

theorem pair_formula (Z : ZetaZeroEnumeration) (T : ℝ) (c : ℕ → ℂ) (i j : ℕ) :
    (∑ n ∈ posNum Z (3*T), zeroWt Z T n *
      (2*single c i (Z.zero n).im * single c j (Z.zero n).im)) =
    (FT Z T (log i-log j)*(c i*conj (c j))).re +
    (FT Z T (log i+log j)*(c i*c j)).re := by
  simp only [single_prod,mul_add,sum_add_distrib,sum_re]

theorem diag_part (Z : ZetaZeroEnumeration) (K : ℕ) (c : ℕ → ℂ) (i j : ℕ) :
    (if i = j then (FT Z (ht K) 0).re * ‖c i‖^2 else 0) -
      wdiff Z K i j * (‖c i‖ * ‖c j‖) ≤
    (FT Z (ht K) (log i-log j)*(c i*conj (c j))).re := by
  by_cases h : i = j
  · subst j
    simp only [wdiff,↓reduceIte,sub_self,Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,zero_mul,Complex.sq_norm,le_refl]
  · rw [wdiff,ite_eq_right h,ite_eq_right h,zero_sub]
    have hh := Complex.abs_re_le_norm (FT Z (ht K) (log i-log j)*(c i*conj (c j)))
    rw [norm_mul,norm_mul,Complex.norm_conj] at hh
    exact (abs_le.mp hh).1

theorem pair_lower (Z : ZetaZeroEnumeration) (K : ℕ) (c : ℕ → ℂ) (i j : ℕ) :
    (if i = j then (FT Z (ht K) 0).re * ‖c i‖^2 else 0) -
      wdiff Z K i j * (‖c i‖ * ‖c j‖) - wplus Z K i j * (‖c i‖*‖c j‖) ≤
    ∑ n ∈ posNum Z (3*ht K), zeroWt Z (ht K) n *
      (2*single c i (Z.zero n).im * single c j (Z.zero n).im) := by
  rw [pair_formula,sub_eq_add_neg _ (wplus _ _ _ _ * _)]
  apply add_le_add (diag_part Z K c i j)
  have hh := Complex.abs_re_le_norm (FT Z (ht K) (log i+log j)*(c i*c j))
  rw [norm_mul,norm_mul] at hh
  exact (abs_le.mp hh).1

theorem whole_diag (Z : ZetaZeroEnumeration) (K : ℕ) (c : ℕ → ℂ) :
    (∑ i ∈ grid K, ∑ j ∈ grid K, if i = j then (FT Z (ht K) 0).re * ‖c i‖^2 else 0) =
    (FT Z (ht K) 0).re * energy K (fun i => ‖c i‖) := by
  rw [energy,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_ite_eq,ite_eq_left hi]

theorem square_sum (Z : ZetaZeroEnumeration) (K : ℕ) (c : ℕ → ℂ) :
    (∑ i ∈ grid K, ∑ j ∈ grid K, ∑ n ∈ posNum Z (3*ht K), zeroWt Z (ht K) n *
      (2*single c i (Z.zero n).im * single c j (Z.zero n).im)) =
    2 * ∑ n ∈ posNum Z (3*ht K), zeroWt Z (ht K) n * (dirpoly K c (Z.zero n).im)^2 := by
  have he (i : ℕ) :
      (∑ j ∈ grid K, ∑ n ∈ posNum Z (3*ht K), zeroWt Z (ht K) n *
        (2*single c i (Z.zero n).im * single c j (Z.zero n).im)) =
      ∑ n ∈ posNum Z (3*ht K), ∑ j ∈ grid K, zeroWt Z (ht K) n *
        (2*single c i (Z.zero n).im * single c j (Z.zero n).im) := sum_comm
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro n _
  rw [dirpoly,sq]
  simp only [sum_mul,mul_sum,mul_assoc]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem FT_large (Z : ZetaZeroEnumeration) :
    ∀ᶠ K : ℕ in atTop, (52/100)*(ht K * log (ht K)) ≤ (FT Z (ht K) 0).re := by
  filter_upwards [ht_tend.eventually (weighted_lower Z)] with K hK
  rw [FT_zero,Complex.ofReal_re,←mass_id]
  exact (mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left hK (by positivity))

theorem gram (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∀ᶠ K : ℕ in atTop, screened K sieveLevel → ∀ c : ℕ → ℂ,
      (1/200)*(ht K*log (ht K))*energy K (fun i => ‖c i‖) ≤
      ∑ n ∈ posNum Z (3*ht K), zeroWt Z (ht K) n * (dirpoly K c (Z.zero n).im)^2 := by
  filter_upwards [FT_large Z,both_bil Z rh] with K hh hu
  intro hk c
  let u := fun i => ‖c i‖
  have hp := sum_le_sum (s:=grid K) (fun i _ => sum_le_sum (s:=grid K)
    (fun j _ => pair_lower Z K c i j))
  simp only [sum_sub_distrib] at hp
  rw [whole_diag,square_sum] at hp
  have h1 := hu hk u fun _ _ => norm_nonneg _
  unfold bil u at h1
  have h2 := mul_le_mul_of_nonneg_right hh (energy_nn K u)
  unfold u at h2
  linarith

end MBR
end

import Conjectures.TriangleLogSaving.Mbr10.PriceRow

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Finset Filter MeasureTheory Topology
open GammaSketch (ρ)
open GammaSketch.Wave (atom measurable_atom small flip integ ai bi norm_mul_conj overlap beta kern)
open scoped Classical ComplexConjugate
noncomputable section
namespace MBR.Beta

/- Interval-integral formulas generalized from the packet calculation in
   Conjectures.TriangleLogSaving.Mbr07, GammaSketch.Wave, to arbitrary ordinates. -/

variable {ι : Type} (S : Finset ι) (z : ι → ℝ)

def pack (x : ι → ℂ) (t : ℝ) := ∑ i ∈ S, x i * atom (z i) t

theorem meas (x : ι → ℂ) : Measurable (pack S z x) := by
  unfold pack
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (measurable_atom _)

theorem pcap (x : ι → ℂ) {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) :
    ‖pack S z x t‖ ≤ ∑ i ∈ S, ‖x i‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (GammaSketch.Wave.small h _)

theorem int_sq (x : ι → ℂ) :
    IntervalIntegrable (fun t => ‖pack S z x t‖^2) volume 0 1 := by
  refine integ ((meas S z x).norm.pow_const _) ((∑ i ∈ S, ‖x i‖)^2) ?_
  intro t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (pcap S z _ ht) _

theorem int_pair (x y : ι → ℂ) :
    IntervalIntegrable (fun t => pack S z x t * pack S z y (1-t)) volume 0 1 := by
  refine integ ((meas S z x).mul ((meas S z y).comp (measurable_const.sub measurable_id)))
    ((∑ i ∈ S, ‖x i‖) * (∑ i ∈ S, ‖y i‖)) ?_
  intro t ht
  rw [norm_mul]
  exact mul_le_mul (pcap S z x ht) (pcap S z y (flip ht)) (norm_nonneg _) (by positivity)

theorem both {f : ι → ι → ℝ → ℂ}
    (h : ∀ i j, IntervalIntegrable (f i j) volume 0 1) :
    (∫ t in (0:ℝ)..1, ∑ i ∈ S, ∑ j ∈ S, f i j t) =
      ∑ i ∈ S, ∑ j ∈ S, ∫ t in (0:ℝ)..1, f i j t := by
  rw [intervalIntegral.integral_finsetSum (f:=fun i t => ∑ j ∈ S, f i j t)]
  · exact sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum (fun j _ => h i j)
  · intro i _
    rw [show (fun t => ∑ j ∈ S, f i j t) = ∑ j ∈ S, f i j by ext t; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum S (fun j _ => h i j)

theorem square (x : ι → ℂ) :
    (↑(∫ t in (0:ℝ)..1, ‖pack S z x t‖^2):ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, (x i * conj (x j)) * kern (z i-z j) := by
  rw [←intervalIntegral.integral_ofReal]
  let f := fun i j t => (x i * conj (x j)) * (atom (z i) t * conj (atom (z j) t))
  have he (t : ℝ) : (↑(‖pack S z x t‖^2):ℂ) = ∑ i ∈ S, ∑ j ∈ S, f i j t := by
    rw [norm_mul_conj]
    unfold pack f
    simp_rw [map_sum,sum_mul,mul_sum,map_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  rw [both S (f:=f) (fun i j => (ai (z i) (z j)).const_mul _)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    unfold f
    rw [intervalIntegral.integral_const_mul,overlap]

def pair (x y : ι → ℂ) :=
  ∑ i ∈ S, ∑ j ∈ S, (x i * y j) * Complex.betaIntegral (ρ (z i)+1) (ρ (z j)+1)

theorem integral (x y : ι → ℂ) :
    (∫ t in (0:ℝ)..1, pack S z x t * pack S z y (1-t)) = pair S z x y := by
  let f := fun i j t => (x i * y j) * (atom (z i) t * atom (z j) (1-t))
  have he (t : ℝ) : pack S z x t * pack S z y (1-t) = ∑ i ∈ S, ∑ j ∈ S, f i j t := by
    unfold pack f
    simp_rw [sum_mul,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  rw [both S (f:=f) (fun i j => (bi (z i) (z j)).const_mul _),pair]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    unfold f
    rw [intervalIntegral.integral_const_mul,beta]

variable {S z} {M : ℝ}

theorem sq_bound (hm : 0 ≤ M) (hl : Local z S M) (x : ι → ℂ) :
    (∫ t in (0:ℝ)..1, ‖pack S z x t‖^2) ≤ 8*M*GammaSketch.Wave.total*energy S x := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,←Complex.norm_real,square]
  exact majorant hm hl x

theorem beta_bound (hm : 0 ≤ M) (hl : Local z S M) (x y : ι → ℂ) :
    ‖pair S z x y‖ ≤ 8*M*GammaSketch.Wave.total*(energy S x + energy S y) := by
  have hf : IntervalIntegrable (fun t => ‖pack S z y (1-t)‖^2) volume 0 1 := by
    simpa using ((int_sq S z y).comp_sub_left 1).symm
  rw [←integral]
  apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ) ≤ 1)).trans
  have hu := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (int_pair S z x y).norm ((int_sq S z x).add hf) (fun t _ => by
      rw [norm_mul]
      nlinarith only [sq_nonneg (‖pack S z x t‖ - ‖pack S z y (1-t)‖),
        sq_nonneg ‖pack S z x t‖,sq_nonneg ‖pack S z y (1-t)‖])
  refine hu.trans ?_
  rw [intervalIntegral.integral_add (int_sq S z x) hf,
    intervalIntegral.integral_comp_sub_left (fun t => ‖pack S z y t‖^2) 1,sub_self,sub_zero,
    mul_add]
  exact add_le_add (sq_bound hm hl x) (sq_bound hm hl y)

end MBR.Beta
end

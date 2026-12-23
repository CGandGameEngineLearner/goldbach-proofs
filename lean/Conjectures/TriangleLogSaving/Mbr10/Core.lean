import Conjectures.TriangleLogSaving.Mbr10.Interior

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset MBar MBarLog
open AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open scoped Classical
noncomputable section
namespace MBR

theorem dirpoly_le (K : ℕ) (c : ℕ → ℂ) (y : ℝ) :
    dirpoly K c y ^ 2 ≤ (K:ℝ) * energy K (fun i => ‖c i‖) := by
  have hs : ∑ i ∈ grid K, single c i y ^ 2 ≤ energy K (fun i => ‖c i‖) := by
    apply sum_le_sum
    intro i _
    have hv := Complex.abs_re_le_norm (c i * wave (log i) y)
    rw [norm_mul,wave_norm,mul_one] at hv
    exact sq_le_sq.mpr (hv.trans (le_abs_self _))
  have hh := sum_mul_sq_le_sq_mul_sq (grid K) (fun _ => (1:ℝ)) (fun i => single c i y)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (mul_le_mul (grid_size K) hs (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))

theorem weight_cap (Z : ZetaZeroEnumeration) {T : ℝ} (ht : 0 < T) (n : ℕ) :
    zeroWt Z T n ≤ 240 := by
  rw [zeroWt,cutw]
  split
  next hy =>
    have hu : (Z.zero n).im/T ∈ Set.Icc (1:ℝ) 2 :=
      ⟨(le_div_iff₀ ht).mpr (by linarith [hy.1]),(div_le_iff₀ ht).mpr hy.2⟩
    exact (mul_le_mul_of_nonneg_left (w_upper hu) (by positivity : 0 ≤ 2*π)).trans
      (by linarith [pi_lt_four])
  next => norm_num

theorem unweighted_lower (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∀ᶠ K : ℕ in atTop, screened K sieveLevel → ∀ c : ℕ → ℂ,
      1/48000*(ht K*log (ht K))*energy K (fun i => ‖c i‖) ≤
      ∑ n ∈ wide Z (ht K), dirpoly K c (height Z n)^2 := by
  filter_upwards [gram Z rh,eventually_ge_atTop 2] with K hg hK
  have hT := ht_pos (by omega : 0 < K)
  intro hv c
  have hh := hg hv c
  let f (n : ℕ) := zeroWt Z (ht K) n * dirpoly K c (height Z n)^2
  have he : ∑ n ∈ wide Z (ht K), f n = ∑ n ∈ posNum Z (3*ht K), f n := by
    apply sum_subset (filter_subset _ _)
    intro n _ hn
    change n ∉ wide Z (ht K) at hn
    rw [mem_wide hT] at hn
    unfold height at hn
    unfold f
    rw [zeroWt,cutw,ite_eq_right hn,mul_zero,zero_mul]
  have hu : ∑ n ∈ wide Z (ht K), f n ≤
      240 * ∑ n ∈ wide Z (ht K), dirpoly K c (height Z n)^2 := by
    rw [mul_sum]
    exact sum_le_sum (fun n _ => mul_le_mul_of_nonneg_right (weight_cap Z hT n) (sq_nonneg _))
  rw [he] at hu
  have := hh.trans hu
  linarith

theorem gram_core (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∀ᶠ K : ℕ in atTop, screened K sieveLevel → ∀ c : ℕ → ℂ,
      1/100000*(ht K*log (ht K))*energy K (fun i => ‖c i‖) ≤
      ∑ n ∈ coreSet Z (ht K), dirpoly K c (height Z n)^2 := by
  obtain ⟨B,hB,h⟩ := loc_data Z rh
  filter_upwards [unweighted_lower Z rh,eventually_ge_atTop 2,ht_tend.eventually h,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (200000*B))] with K hu hK hl hb
  intro hv c
  have hT := ht_pos (by omega : 0 < K)
  have hL := log_pos (ht_gt hK)
  let e := energy K (fun i => ‖c i‖)
  let f (n : ℕ) := dirpoly K c (height Z n)^2
  have he : 0 ≤ e := energy_nn _ _
  have hf : ∑ n ∈ wide Z (ht K) \ coreSet Z (ht K), f n ≤
      1/100000*(ht K*log (ht K))*e := by
    have hp : (2 * (B * log (ht K))) * ((K:ℝ) * e) ≤ 1/100000*(ht K*log (ht K))*e := by
      have := mul_le_mul_of_nonneg_right hb
        (show 0 ≤ log (ht K) * K * e by positivity)
      unfold ht at *
      linarith
    apply le_trans _ ((mul_le_mul_of_nonneg_right (fringe hT hl.1)
      (show 0 ≤ (K:ℝ) * e by positivity)).trans hp)
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun n _ => dirpoly_le K c (height Z n)
  have hsub := (core_pop hT Z).trans (pop_wide hT Z)
  have hx := hu hv c
  change 1/48000*(ht K*log (ht K))*e ≤ ∑ n ∈ wide Z (ht K), f n at hx
  rw [←sum_sdiff hsub] at hx
  change 1/100000*(ht K*log (ht K))*e ≤ ∑ n ∈ coreSet Z (ht K), f n
  linarith [show 0 ≤ ht K*log (ht K)*e by positivity]

end MBR
end

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CyclicFourierFejer
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDetours
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseCapacity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrapBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrap
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAssign
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAvg
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceQ5
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyFejer
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancySource
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyQ18
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyDirichlet
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyTerms
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyEnergy

/-!
# Final Arc Discrepancy Rate Assembly (Section 15.8 -> Continuous-Time Uniform Theorem)

Combines:
1. `discAvg_arcDiscrep_le_Q16`: plugs `BoxVarianceQ5.box_sHit_avg_Q5`,
   `ArcDiscrepancyQ18.source_L1_error_Q18`, and `ArcDiscrepancyEnergy.source_energy_Q21`
   into `ArcDiscrepancyFejer.discAvg_arcDiscrep_from_Q5_Q18_Q21` to bound
   `discAvg d l N β (arcDiscrep d l r z) ≤ C_Q16 d β * r ^ ((2 - d) / 4)`.
2. Uniform-in-`β ∈ [β₀_Q5 d, M]` threshold monotonicity (`L₀_Q5`, `r₀_Q16`) and
   constant envelope (`C_Q16 d β ≤ C_Q16_up d M`).
3. `avg_arcDiscrep_uniform_bound`: passes `N → ∞` via `TorusModel.avg_le_of_eventually_discAvg_le`
   and absorbs small `(l, r)` via `arcDiscrep_le_one`, yielding the uniform continuous-time bound
   matching `Conjectures.EdgePublic.TothArcDiscrepancyRate`.
-/

noncomputable section

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancy

open Finset BigOperators
open TorusModel CyclicFourierFejer LatticeNashFlows DiscreteExposureBase DiscreteExposure
open CoarseDirtyTail CoarseGeometry CoarseDetours CoarseCapacity
open SparsityBootstrapBase SparsityBootstrap
open BoxVarianceAssign BoxVarianceAvg BoxVarianceQ5
open ArcDiscrepancyFejer ArcDiscrepancySource ArcDiscrepancyQ18
open ArcDiscrepancyDirichlet ArcDiscrepancyTerms ArcDiscrepancyEnergy

section DiscreteTimeRate

/-- Fixed-`β` arc-discrepancy constant `C_Q16 d β`. -/
noncomputable def C_Q16 (d : ℕ) (β : ℝ) : ℝ :=
  Real.sqrt (1 + 16 * C_Q5 d β) + 1 +
    2 * C_fejer * (Real.sqrt 2 + 1 + C_Q18 d β + Real.sqrt ((1 + 4 * Real.pi ^ 2) * C_Q21 d β))

lemma C_Q16_pos {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : 0 < C_Q16 d β := by
  unfold C_Q16 C_fejer
  have h5 := C_Q5_pos hd hβ
  have h18 := C_Q18_pos hd hβ
  have h21 := C_Q21_pos hd hβ
  positivity

private lemma bL_nonneg_of_params {d l N : ℕ} {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ bL d l N p q := by
  unfold bL
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun cfg _ => mul_nonneg (jointWeight_nonneg d l N hp0 hp1 hq0 hq1 cfg) (Nat.cast_nonneg _))

open Classical in
/-- Section 15.8 discrete-time arc-discrepancy rate bound for all `N ≥ N_Q21 d l β r`. -/
theorem discAvg_arcDiscrep_le_Q16 {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) {r : ℕ} (hr_lo : r₀_Q16 d β ≤ r) (hr_hi : r ≤ l + 3)
    (hN : N_Q21 d l β r ≤ N) (z : X d l) :
    discAvg d l N β (arcDiscrep d l r z) ≤ C_Q16 d β * (r : ℝ) ^ ((2 - (d : ℝ)) / 4) := by
  let b := b0_coarse d β
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  let q : ℝ := t / (V d l : ℝ)
  let p : ℝ := β / (N : ℝ)
  let θ : ℝ := 1 - bL d l N p q
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hb1 : 1 ≤ b := by omega
  have hβ_boot : β₀_boot d ≤ β := le_trans (β₀_boot_le_β₀_Q5 d) hβ
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hL_boot : L₀_boot d β ≤ l + 3 := le_trans (le_max_left _ _) hL
  have hL_200 : 200 * b ≤ l + 3 := le_trans (le_max_right _ _) hL
  have hN_Q16 : N_Q16 d l β r ≤ N := le_trans (le_max_left _ _) hN
  have hN_Q5 : N_Q5 d l β r q ≤ N := le_trans (le_max_left _ _) hN_Q16
  have hN_boot : N₀_boot d l β ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_Q5
  have hN_b : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_Q5
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  haveI : NeZero ((l + 3) / b) := ⟨by have := (Nat.le_div_iff_mul_le hb1).mpr hL_200; omega⟩
  obtain ⟨hr2b, _, hr16, ht1, hq0, hq14, hq_lo, hr2d_le, _⟩ := r_Q16_basic_bounds hd hβ hr_lo hr_hi
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have h2β_le_N : 2 * β ≤ (N : ℝ) := by
    have h1 : Nat.ceil (2 * β) + 1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    exact (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_trans (Nat.le_succ _) h1))
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr (by linarith)
  have hbL_nn : 0 ≤ bL d l N p q := bL_nonneg_of_params hp0 hp1 hq0.le (by linarith)
  have hbL_le : bL d l N p q ≤ 1 / 2 := (bL_le_half_of_q_ge hd hβ_boot hL_boot hN_boot hq_lo (by linarith)).2
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_le1 : θ ≤ 1 := by dsimp only [θ]; linarith
  have hqV_eq : q * (V d l : ℝ) = t := by dsimp only [q]; field_simp [hV_pos.ne']
  have hQ5 : ∀ x ∈ box d l z r,
      (1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l z r).erase x, sHit d l N (β / (N : ℝ)) q i x ≤
        C_Q5 d β * (2 * t⁻¹) := by
    intro x _
    have h5 := box_sHit_avg_Q5 hd hβ hL hr2b hr_hi hq_lo hq14 hN_Q5 z x
    rw [hqV_eq] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left (by linarith only [hr2d_le]) (C_Q5_pos hd (by linarith)).le)
  have hQ18 := source_L1_error_Q18 hd hβ hL hr_lo hr_hi hN_Q16 z
  have hQ21 := source_energy_Q21 hd hβ hL hr_lo hr_hi hN z
  dsimp only at hQ18 hQ21
  have hfejer := discAvg_arcDiscrep_from_Q5_Q18_Q21 d l N r hr1 hr_hi z
    (by linarith : (0 : ℝ) ≤ β) (by linarith : β ≤ (N : ℝ)) hq0 (by linarith : q ≤ 1 / 2)
    hθ_pos (mul_nonneg (C_Q21_pos hd (by linarith)).le (Real.rpow_nonneg hr_pos.le _))
    (f_src b r hN1 β p q θ z) hQ5 hQ18 hQ21
  dsimp only at hfejer
  rw [hqV_eq] at hfejer
  set R : ℝ := (r : ℝ) ^ ((2 - (d : ℝ)) / 4)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ht_half : t ^ (-(1 / 2 : ℝ)) = R := by
    dsimp only [t, R]
    rw [← Real.rpow_mul hr_pos.le]; congr 1; ring
  have hsqrt_tinv : Real.sqrt t⁻¹ = R := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one t, ← Real.rpow_mul ht_pos.le,
        show (-1 : ℝ) * (1 / 2) = -(1 / 2) by norm_num, ht_half]
  have h1_sqrt_t : 1 / Real.sqrt t = R := by
    rw [one_div, ← Real.sqrt_inv, hsqrt_tinv]
  have h1_t_le : 1 / t ≤ R := by
    rw [one_div, ← ht_half, ← Real.rpow_neg_one t]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have h1_rd_le_tinv : 1 / (r : ℝ) ^ d ≤ t⁻¹ := by
    have h1 : 1 / (r : ℝ) ^ d = (r : ℝ) ^ (-(d : ℝ)) := by
      rw [one_div, ← Real.rpow_natCast (r : ℝ) d, ← Real.rpow_neg hr_pos.le]
    have h2 : t⁻¹ = (r : ℝ) ^ ((2 - (d : ℝ)) / 2) := by
      dsimp only [t]; rw [← Real.rpow_neg hr_pos.le]; congr 1; ring
    rw [h1, h2]
    exact Real.rpow_le_rpow_of_exponent_le hr1R (by linarith)
  have h1_V_le : 1 / (V d l : ℝ) ≤ R := by
    have hrd_le_V : (r : ℝ) ^ d ≤ (V d l : ℝ) := by
      unfold V; exact_mod_cast Nat.pow_le_pow_left hr_hi d
    calc 1 / (V d l : ℝ) ≤ 1 / (r : ℝ) ^ d := one_div_le_one_div_of_le (pow_pos hr_pos d) hrd_le_V
      _ ≤ t⁻¹ := h1_rd_le_tinv
      _ ≤ R := by rw [← one_div]; exact h1_t_le
  have hterm_sm : Real.sqrt (1 / (r : ℝ) ^ d + 8 * (C_Q5 d β * (2 * t⁻¹))) ≤
      Real.sqrt (1 + 16 * C_Q5 d β) * R := by
    have h1 : 1 / (r : ℝ) ^ d + 8 * (C_Q5 d β * (2 * t⁻¹)) ≤ (1 + 16 * C_Q5 d β) * t⁻¹ := by
      linarith only [h1_rd_le_tinv]
    calc Real.sqrt (1 / (r : ℝ) ^ d + 8 * (C_Q5 d β * (2 * t⁻¹)))
        ≤ Real.sqrt ((1 + 16 * C_Q5 d β) * t⁻¹) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (1 + 16 * C_Q5 d β) * Real.sqrt t⁻¹ :=
          Real.sqrt_mul (by have := C_Q5_pos hd hβ1; positivity) _
      _ = Real.sqrt (1 + 16 * C_Q5 d β) * R := by rw [hsqrt_tinv]
  have hterm_18 : θ * (C_Q18 d β * t ^ (-(1 / 2 : ℝ))) ≤ C_Q18 d β * R := by
    rw [ht_half]
    exact mul_le_of_le_one_left (mul_nonneg (C_Q18_pos hd hβ1).le (Real.rpow_nonneg hr_pos.le _)) hθ_le1
  have hterm_21 : θ * Real.sqrt ((1 + 4 * Real.pi ^ 2) * t * (C_Q21 d β * (r : ℝ) ^ (2 - (d : ℝ)))) ≤
      Real.sqrt ((1 + 4 * Real.pi ^ 2) * C_Q21 d β) * R := by
    have ht_mul_r : t * (r : ℝ) ^ (2 - (d : ℝ)) = t⁻¹ := by
      dsimp only [t]
      rw [← Real.rpow_add hr_pos, ← Real.rpow_neg hr_pos.le]; congr 1; ring
    have hre : (1 + 4 * Real.pi ^ 2) * t * (C_Q21 d β * (r : ℝ) ^ (2 - (d : ℝ))) =
        ((1 + 4 * Real.pi ^ 2) * C_Q21 d β) * t⁻¹ := by
      rw [← ht_mul_r]; ring
    rw [hre, Real.sqrt_mul (by have := C_Q21_pos hd hβ1; positivity), hsqrt_tinv]
    exact mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hr_pos.le _)) hθ_le1
  have hsqrt2_t : Real.sqrt 2 / Real.sqrt t = Real.sqrt 2 * R := by
    rw [div_eq_mul_one_div, h1_sqrt_t]
  have hCf_nn : 0 ≤ 2 * C_fejer := by unfold C_fejer; norm_num
  have hlg_le : 2 * C_fejer * (Real.sqrt 2 / Real.sqrt t + 1 / (V d l : ℝ) +
        θ * (C_Q18 d β * t ^ (-(1 / 2 : ℝ))) +
        θ * Real.sqrt ((1 + 4 * Real.pi ^ 2) * t * (C_Q21 d β * (r : ℝ) ^ (2 - (d : ℝ))))) ≤
      2 * C_fejer * (Real.sqrt 2 + 1 + C_Q18 d β + Real.sqrt ((1 + 4 * Real.pi ^ 2) * C_Q21 d β)) * R := by
    rw [mul_assoc (2 * C_fejer)]
    apply mul_le_mul_of_nonneg_left _ hCf_nn
    rw [hsqrt2_t]
    have hsum : Real.sqrt 2 * R + R + C_Q18 d β * R + Real.sqrt ((1 + 4 * Real.pi ^ 2) * C_Q21 d β) * R =
        (Real.sqrt 2 + 1 + C_Q18 d β + Real.sqrt ((1 + 4 * Real.pi ^ 2) * C_Q21 d β)) * R := by ring
    linarith only [h1_V_le, hterm_18, hterm_21, hsum]
  refine hfejer.trans ?_
  unfold C_Q16
  have htot : Real.sqrt (1 + 16 * C_Q5 d β) * R + R +
      2 * C_fejer * (Real.sqrt 2 + 1 + C_Q18 d β + Real.sqrt ((1 + 4 * Real.pi ^ 2) * C_Q21 d β)) * R =
      (Real.sqrt (1 + 16 * C_Q5 d β) + 1 +
        2 * C_fejer * (Real.sqrt 2 + 1 + C_Q18 d β + Real.sqrt ((1 + 4 * Real.pi ^ 2) * C_Q21 d β))) * R := by ring
  linarith only [hterm_sm, h1_t_le, hlg_le, htot]

end DiscreteTimeRate

section UniformInBetaEnvelope

private lemma p_boot_anti {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h : β₁ ≤ β₂) :
    p_boot β₂ ≤ p_boot β₁ :=
  Real.rpow_le_rpow_of_nonpos h1 h (by norm_num)

private lemma A_boot_mono (d : ℕ) {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) :
    A_boot d β₁ ≤ A_boot d β₂ := by
  unfold A_boot
  exact Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_left h (by positivity))) _

private lemma B_boot_mono (d : ℕ) {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h : β₁ ≤ β₂) :
    B_boot d β₁ ≤ B_boot d β₂ := by
  unfold B_boot
  have hpb2 : 0 < p_boot β₂ := p_boot_pos (lt_of_lt_of_le h1 h)
  have hC0 : 0 ≤ C0_boot d := le_trans zero_le_one (C0_boot_ge_one d)
  exact div_le_div_of_nonneg_left hC0 hpb2 (p_boot_anti h1 h)

private lemma k_boot_mono (d : ℕ) {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h : β₁ ≤ β₂) :
    k_boot d β₁ ≤ k_boot d β₂ := by
  unfold k_boot
  apply max_le_max_left
  apply Nat.add_le_add_right
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpb1 : 0 < p_boot β₁ := p_boot_pos h1
  have hpb2 : 0 < p_boot β₂ := p_boot_pos (lt_of_lt_of_le h1 h)
  exact Real.log_le_log (one_div_pos.mpr hpb1) (one_div_le_one_div_of_le hpb2 (p_boot_anti h1 h))

private lemma L₀_boot_mono (d : ℕ) {β₁ β₂ : ℝ} (h1 : 1 ≤ β₁) (h : β₁ ≤ β₂) :
    L₀_boot d β₁ ≤ L₀_boot d β₂ := by
  have h1pos : 0 < β₁ := lt_of_lt_of_le zero_lt_one h1
  have h2pos : 0 < β₂ := lt_of_lt_of_le h1pos h
  have hpb1_pos : 0 < p_boot β₁ := p_boot_pos h1pos
  have hpb2_pos : 0 < p_boot β₂ := p_boot_pos h2pos
  have hpb2_le1 : p_boot β₂ ≤ 1 := p_boot_le_one (le_trans h1 h)
  have hk_le : k_boot d β₁ ≤ k_boot d β₂ := k_boot_mono d h1pos h
  have hk_leR : (k_boot d β₁ : ℝ) ≤ (k_boot d β₂ : ℝ) := by exact_mod_cast hk_le
  unfold L₀_boot
  refine max_le_max (Nat.mul_le_mul_left 40 (A_boot_mono d h)) ?_
  refine max_le_max (Nat.add_le_add_right (Nat.ceil_mono ?_) 4) ?_
  · have hM_nn : 0 ≤ DetourFlowEnergy.M0_sp d + 1 := by
      have : (1 : ℝ) ≤ DetourFlowEnergy.M0_sp d := le_max_right _ _
      linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (B_boot_mono d h1pos h) (by norm_num)) hM_nn
  · refine max_le_max (Nat.add_le_add_right (Nat.ceil_mono ?_) 4)
        (Nat.add_le_add_right (Nat.pow_le_pow_left hk_le 20) 4)
    have hnum_le : (k_boot d β₁ : ℝ) ^ 2 * (4 * (k_boot d β₁ : ℝ) ^ 20 + 1) ^ d ≤
        (k_boot d β₂ : ℝ) ^ 2 * (4 * (k_boot d β₂ : ℝ) ^ 20 + 1) ^ d := by
      apply mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hk_leR 2) _ (by positivity) (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      have h20 : (k_boot d β₁ : ℝ) ^ 20 ≤ (k_boot d β₂ : ℝ) ^ 20 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_leR 20
      linarith
    have hden_le : (p_boot β₂) ^ (k_boot d β₂) ≤ (p_boot β₁) ^ (k_boot d β₁) := by
      calc (p_boot β₂) ^ (k_boot d β₂)
          ≤ (p_boot β₂) ^ (k_boot d β₁) := pow_le_pow_of_le_one hpb2_pos.le hpb2_le1 hk_le
        _ ≤ (p_boot β₁) ^ (k_boot d β₁) := pow_le_pow_left₀ hpb2_pos.le (p_boot_anti h1pos h) _
    exact div_le_div₀ (by positivity) hnum_le (pow_pos hpb2_pos _) hden_le

lemma L₀_Q5_mono (d : ℕ) {β₁ β₂ : ℝ} (h1 : 1 ≤ β₁) (h : β₁ ≤ β₂) :
    L₀_Q5 d β₁ ≤ L₀_Q5 d β₂ := by
  unfold L₀_Q5
  exact max_le_max (L₀_boot_mono d h1 h) (Nat.mul_le_mul_left 200 (b0_coarse_mono d h))

lemma r₀_Q16_mono (d : ℕ) {β₁ β₂ : ℝ} (h1 : 1 ≤ β₁) (h : β₁ ≤ β₂) :
    r₀_Q16 d β₁ ≤ r₀_Q16 d β₂ := by
  have h1pos : 0 < β₁ := lt_of_lt_of_le zero_lt_one h1
  have hb_le : b0_coarse d β₁ ≤ b0_coarse d β₂ := b0_coarse_mono d h
  unfold r₀_Q16; dsimp only
  refine max_le_max (max_le_max (Nat.mul_le_mul_left 2 hb_le)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 120 hb_le) (8 * d))) ?_
  apply Nat.add_le_add_right
  apply Nat.ceil_mono
  have hB_nn : 0 ≤ B_boot d β₁ := by
    unfold B_boot; exact div_nonneg (le_trans zero_le_one (C0_boot_ge_one d)) (p_boot_pos h1pos).le
  have hprod : B_boot d β₁ * (k_boot d β₁ : ℝ) ≤ B_boot d β₂ * (k_boot d β₂ : ℝ) :=
    mul_le_mul (B_boot_mono d h1pos h) (by exact_mod_cast k_boot_mono d h1pos h)
      (Nat.cast_nonneg _) (le_trans hB_nn (B_boot_mono d h1pos h))
  exact pow_le_pow_left₀ (mul_nonneg hB_nn (Nat.cast_nonneg _)) hprod 2

/-- Fixed-`b` uniform upper bound for `C_exc d b β` over `β ∈ [16, M]`. -/
noncomputable def C_exc_up (d b : ℕ) (M : ℝ) : ℝ :=
  3 + 256 * (d : ℝ) * M + 320 * (5 : ℝ) ^ d * C_blk d b / 16

/-- Fixed-`b` uniform upper bound for `C_15_4 d b β` over `β ∈ [16, M]`. -/
noncomputable def C_15_4_up (d b : ℕ) (M : ℝ) : ℝ :=
  let θ : ℝ := 1 - 1 / (2 * (d : ℝ))
  let lam : ℝ := θ / (1 - 3 / (2 * (d : ℝ)))
  let MA : ℝ := momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)
  let MB : ℝ := M_Q d b 4
  let C_rad : ℝ := (18 : ℝ) ^ d * C_7 d * polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)
  let C_term1 : ℝ := max 1 ((54 : ℝ) ^ d * (C_12 d 16) ^ θ * (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ lam *
    Real.sqrt (1 + MA) * Real.sqrt (1 + MB))
  let C_term2 : ℝ := max 1 ((54 : ℝ) ^ d * (C_exc_up d b M * (2 * (b : ℝ)) ^ d) ^ θ * (1 + MA))
  2 * (1 + C_b d + 100 * C_10 d b 2 + C_rad + C_term1 + C_term2)

/-- Fixed-`b` uniform upper bound for `C_Q5_abs d b β` over `β ∈ [16, M]`. -/
noncomputable def C_Q5_abs_up (d b : ℕ) (M : ℝ) : ℝ :=
  let θ : ℝ := 1 - 1 / (2 * (d : ℝ))
  let lam : ℝ := θ / (1 - 3 / (2 * (d : ℝ)))
  1 + C_15_4_up d b M * (10 + 4 / (lam - 1) + 4 / (1 - θ))

/-- Fixed-`b` uniform upper bound for `C_Q5` evaluated at coarse scale `b` over `β ∈ [16, M]`. -/
noncomputable def C_Q5_at (d b : ℕ) (M : ℝ) : ℝ :=
  let C_geom : ℝ := (200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)
  C_Q5_abs_up d b M * (3 + 4 / (9 * (p_boot M) ^ 2) + C_geom)

/-- Uniform upper bound for `C_Q5 d β` over `β ∈ [16, M]`. -/
noncomputable def C_Q5_up (d : ℕ) (M : ℝ) : ℝ :=
  ∑ b ∈ Finset.Icc 4 (b0_coarse d M), C_Q5_at d b M

/-- Fixed-`b` formula matching `C_T2`. -/
noncomputable def C_T2_at (d b : ℕ) : ℝ :=
  4 * Real.sqrt ((9 : ℝ) ^ d * (6 : ℝ) ^ (2 * d) * (b : ℝ) ^ d *
    momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d) * C_blk d b * (5 : ℝ) ^ d)

/-- Fixed-`b` formula matching `C_T3`. -/
noncomputable def C_T3_at (d b : ℕ) : ℝ :=
  4 * Real.sqrt ((6 : ℝ) ^ (2 * d) * (9 : ℝ) ^ (d + 2) * (b : ℝ) ^ (d - 2) *
    (C_tflow d) ^ 2 * (d : ℝ) * C_conv d * (4 + (d : ℝ)) * (3 : ℝ) ^ d *
    Real.sqrt (momentConst (C_8 d) (c_8 d b) (ξ_8 d) 2) *
    Real.sqrt (momentConst (C_7 d) (c_7 d) (γ_7 d) (4 * d)))

/-- Uniform upper bound for `C_T2 d β` over `β ≤ M`. -/
noncomputable def C_T2_up (d : ℕ) (M : ℝ) : ℝ :=
  ∑ b ∈ Finset.Icc 4 (b0_coarse d M), C_T2_at d b

/-- Uniform upper bound for `C_T3 d β` over `β ≤ M`. -/
noncomputable def C_T3_up (d : ℕ) (M : ℝ) : ℝ :=
  ∑ b ∈ Finset.Icc 4 (b0_coarse d M), C_T3_at d b

/-- Uniform upper bound for `C_Q18 d β` over `β ∈ [16, M]`. -/
noncomputable def C_Q18_up (d : ℕ) (M : ℝ) : ℝ :=
  16 * (Real.sqrt (2 * (2 + 3 * C_Q5_up d M)) + Real.sqrt 5 + 2 * C_Q17_fail d M) + 4

/-- Uniform upper bound for `C_Q21 d β` over `β ∈ [16, M]`. -/
noncomputable def C_Q21_up (d : ℕ) (M : ℝ) : ℝ :=
  let K := 2 * (C_T1 d M + C_T2_up d M + C_T3_up d M)
  K ^ 2 + 2 * K

/-- Uniform upper bound for `C_Q16 d β` over `β ∈ [16, M]`. -/
noncomputable def C_Q16_up (d : ℕ) (M : ℝ) : ℝ :=
  Real.sqrt (1 + 16 * C_Q5_up d M) + 1 +
    2 * C_fejer * (Real.sqrt 2 + 1 + C_Q18_up d M + Real.sqrt ((1 + 4 * Real.pi ^ 2) * C_Q21_up d M))

private lemma C_Q5_le_up {d : ℕ} (hd : 3 ≤ d) {β M : ℝ} (hβ16 : 16 ≤ β) (hβM : β ≤ M) :
    C_Q5 d β ≤ C_Q5_up d M := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hβ_pos : 0 < β := by linarith
  have hM_pos : 0 < M := by linarith
  have hθ_pos : 0 < 1 - 1 / (2 * (d : ℝ)) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hden_pos : 0 < 1 - 3 / (2 * (d : ℝ)) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
  have h1mθ_pos : 0 < 1 - (1 - 1 / (2 * (d : ℝ))) := by ring_nf; positivity
  have hlam1_pos : 0 < (1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ))) - 1 := by
    rw [sub_pos, one_lt_div hden_pos]
    have : 1 / (2 * (d : ℝ)) < 3 / (2 * (d : ℝ)) := div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  have hC12_le : C_12 d β ≤ C_12 d 16 := by
    unfold C_12
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hβ16)
      (div_nonneg zero_le_one hden_pos.le)
  have hCexc_le : ∀ b : ℕ, C_exc d b β ≤ C_exc_up d b M := fun b => by
    unfold C_exc C_exc_up
    have h1 : 256 * (d : ℝ) * β ≤ 256 * (d : ℝ) * M := mul_le_mul_of_nonneg_left hβM (by positivity)
    have hCblk : 0 ≤ C_blk d b := (C_blk_pos (d := d) (by omega) b).le
    have h2 : 320 * (5 : ℝ) ^ d * C_blk d b / β ≤ 320 * (5 : ℝ) ^ d * C_blk d b / 16 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hβ16
    linarith
  have hC154_le : ∀ b : ℕ, C_15_4 d b β ≤ C_15_4_up d b M := fun b => by
    unfold C_15_4 C_15_4_up; dsimp only
    have hC12_nn : 0 ≤ C_12 d β := by unfold C_12; positivity
    have hCexc_nn : 0 ≤ C_exc d b β := (C_exc_pos (by omega) hβ_pos).le
    have hMA_nn : 0 ≤ momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2) :=
      momentConst_nonneg (C_7_pos d).le (c_7 d) (γ_7 d) (2 * d ^ 2)
    have ht1 : max 1 ((54 : ℝ) ^ d * (C_12 d β) ^ (1 - 1 / (2 * (d : ℝ))) *
          (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ ((1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ)))) *
          Real.sqrt (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)) * Real.sqrt (1 + M_Q d b 4)) ≤
        max 1 ((54 : ℝ) ^ d * (C_12 d 16) ^ (1 - 1 / (2 * (d : ℝ))) *
          (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ ((1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ)))) *
          Real.sqrt (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)) * Real.sqrt (1 + M_Q d b 4)) := by
      apply max_le_max_left
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow hC12_nn hC12_le hθ_pos.le
    have ht2 : max 1 ((54 : ℝ) ^ d * (C_exc d b β * (2 * (b : ℝ)) ^ d) ^ (1 - 1 / (2 * (d : ℝ))) *
          (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2))) ≤
        max 1 ((54 : ℝ) ^ d * (C_exc_up d b M * (2 * (b : ℝ)) ^ d) ^ (1 - 1 / (2 * (d : ℝ))) *
          (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2))) := by
      apply max_le_max_left
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right (hCexc_le b) (by positivity)) hθ_pos.le
    linarith
  have hQ5abs_le : ∀ b : ℕ, C_Q5_abs d b β ≤ C_Q5_abs_up d b M := fun b => by
    unfold C_Q5_abs C_Q5_abs_up; dsimp only
    have hfac_nn : 0 ≤ 10 + 4 / ((1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ))) - 1) +
        4 / (1 - (1 - 1 / (2 * (d : ℝ)))) := by positivity
    linarith [mul_le_mul_of_nonneg_right (hC154_le b) hfac_nn]
  have hQ5_at_nn : ∀ b : ℕ, 0 ≤ C_Q5_at d b M := fun b => by
    unfold C_Q5_at C_Q5_abs_up C_15_4_up; dsimp only
    have h1 : 0 ≤ C_b d := (C_b_pos d).le
    have h2 : 0 ≤ C_10 d b 2 := (C_10_pos d b 2).le
    have h3 : 0 ≤ polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) := (polyExpConst_pos _ _ _).le
    have h4 : 0 ≤ polyExpConst (c_b d) (γ_b d) (2 * d - 2) := (polyExpConst_pos _ _ _).le
    have h5 : 0 ≤ C_7 d := (C_7_pos d).le
    have h6 : 0 ≤ 10 + 4 / ((1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ))) - 1) +
        4 / (1 - (1 - 1 / (2 * (d : ℝ)))) := by positivity
    have hm1 : (0 : ℝ) ≤ max 1 ((54 : ℝ) ^ d * (C_12 d 16) ^ (1 - 1 / (2 * (d : ℝ))) *
        (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ ((1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ)))) *
        Real.sqrt (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)) * Real.sqrt (1 + M_Q d b 4)) :=
      le_trans zero_le_one (le_max_left _ _)
    have hm2 : (0 : ℝ) ≤ max 1 ((54 : ℝ) ^ d * (C_exc_up d b M * (2 * (b : ℝ)) ^ d) ^ (1 - 1 / (2 * (d : ℝ))) *
        (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2))) :=
      le_trans zero_le_one (le_max_left _ _)
    have hC154_up_nn : 0 ≤ 2 * (1 + C_b d + 100 * C_10 d b 2 +
        (18 : ℝ) ^ d * C_7 d * polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2) +
        max 1 ((54 : ℝ) ^ d * (C_12 d 16) ^ (1 - 1 / (2 * (d : ℝ))) *
          (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ ((1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ)))) *
          Real.sqrt (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)) * Real.sqrt (1 + M_Q d b 4)) +
        max 1 ((54 : ℝ) ^ d * (C_exc_up d b M * (2 * (b : ℝ)) ^ d) ^ (1 - 1 / (2 * (d : ℝ))) *
          (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)))) := by positivity
    have hpbM_pos : 0 < p_boot M := p_boot_pos hM_pos
    exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg hC154_up_nn h6)) (by positivity)
  have hQ5_at_le : C_Q5 d β ≤ C_Q5_at d (b0_coarse d β) M := by
    unfold C_Q5 C_Q5_at; dsimp only
    have hb1 : 1 ≤ b0_coarse d β := le_trans (by norm_num) (b0_coarse_ge_4 d β)
    have hβ1 : 1 ≤ β := by linarith
    have h1 := C_Q5_abs_pos (b := b0_coarse d β) hd hb1 hβ1
    have hpe := (polyExpConst_pos (c_b d) (γ_b d) (2 * d - 2)).le
    have hpbM_pos : 0 < p_boot M := p_boot_pos hM_pos
    have hp_sq : (p_boot M) ^ 2 ≤ (p_boot β) ^ 2 := pow_le_pow_left₀ hpbM_pos.le (p_boot_anti hβ_pos hβM) 2
    have h49 : 4 / (9 * (p_boot β) ^ 2) ≤ 4 / (9 * (p_boot M) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    exact mul_le_mul (hQ5abs_le (b0_coarse d β)) (by linarith) (by positivity) (le_trans h1.le (hQ5abs_le _))
  have hb_mem : b0_coarse d β ∈ Finset.Icc 4 (b0_coarse d M) :=
    Finset.mem_Icc.mpr ⟨b0_coarse_ge_4 d β, b0_coarse_mono d hβM⟩
  exact hQ5_at_le.trans (Finset.single_le_sum (fun b _ => hQ5_at_nn b) hb_mem)

private lemma C_Q17_fail_mono {d : ℕ} (hd : 3 ≤ d) {β M : ℝ} (hβ16 : 16 ≤ β) (hβM : β ≤ M) :
    C_Q17_fail d β ≤ C_Q17_fail d M := by
  have hβ_pos : 0 < β := by linarith
  have hM_pos : 0 < M := by linarith
  have hb_le : (b0_coarse d β : ℝ) ≤ (b0_coarse d M : ℝ) := by exact_mod_cast b0_coarse_mono d hβM
  have hpbM_pos : 0 < p_boot M := p_boot_pos hM_pos
  have hp_sq : (p_boot M) ^ 2 ≤ (p_boot β) ^ 2 := pow_le_pow_left₀ hpbM_pos.le (p_boot_anti hβ_pos hβM) 2
  unfold C_Q17_fail; dsimp only
  have h1 : 4 / (9 * (p_boot β) ^ 2) ≤ 4 / (9 * (p_boot M) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have h2 : C_b d * ((200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b0_coarse d β : ℝ)) ^ (d - 2)) ≤
      C_b d * ((200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b0_coarse d M : ℝ)) ^ (d - 2)) := by
    have := (C_b_pos d).le; have := (polyExpConst_pos (c_b d) (γ_b d) (2 * d - 2)).le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : C_7 d * polyExpConst (c_7 d) (γ_7 d) (4 * d ^ 2) * (24 * (b0_coarse d β : ℝ)) ^ (4 * d ^ 2) ≤
      C_7 d * polyExpConst (c_7 d) (γ_7 d) (4 * d ^ 2) * (24 * (b0_coarse d M : ℝ)) ^ (4 * d ^ 2) := by
    have := (C_7_pos d).le; have := (polyExpConst_pos (c_7 d) (γ_7 d) (4 * d ^ 2)).le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h4 : 2 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 ≤ 2 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * M) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [show (0 : ℝ) ≤ (d : ℝ) * (4 : ℝ) ^ d by positivity]) 2
  linarith

private lemma C_Q17_rho_mono (d : ℕ) {β M : ℝ} (hβ0 : 0 ≤ β) (hβM : β ≤ M) :
    C_Q17_rho d β ≤ C_Q17_rho d M := by
  unfold C_Q17_rho
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq : (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 ≤ (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * M) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [show (0 : ℝ) ≤ (d : ℝ) * (4 : ℝ) ^ d by positivity]) 2
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 16))
    (show 0 ≤ 3 + 8 * (d : ℝ) / Real.log 2 by positivity)
  linarith

private lemma C_Q16_le_up {d : ℕ} (hd : 3 ≤ d) {β M : ℝ} (hβ16 : 16 ≤ β) (hβM : β ≤ M) :
    C_Q16 d β ≤ C_Q16_up d M := by
  have hQ5 := C_Q5_le_up hd hβ16 hβM
  have hQ17f := C_Q17_fail_mono hd hβ16 hβM
  have hQ17r := C_Q17_rho_mono d (by linarith) hβM
  have hT1 : C_T1 d β ≤ C_T1 d M := by
    unfold C_T1
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    have hr_nn : 0 ≤ C_Q17_rho d β := (C_Q17_rho_pos (d := d) (β := β)).le
    have hmul1 : 12 * (7 : ℝ) ^ d * (d : ℝ) * β ≤ 12 * (7 : ℝ) ^ d * (d : ℝ) * M :=
      mul_le_mul_of_nonneg_left hβM (by positivity)
    have hM0 : 0 ≤ M := by linarith
    exact mul_le_mul hmul1 hQ17r hr_nn (by positivity)
  have hb_mem : b0_coarse d β ∈ Finset.Icc 4 (b0_coarse d M) :=
    Finset.mem_Icc.mpr ⟨b0_coarse_ge_4 d β, b0_coarse_mono d hβM⟩
  have hT2 : C_T2 d β ≤ C_T2_up d M :=
    Finset.single_le_sum (f := C_T2_at d) (fun b _ => mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hb_mem
  have hT3 : C_T3 d β ≤ C_T3_up d M :=
    Finset.single_le_sum (f := C_T3_at d) (fun b _ => mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hb_mem
  have hQ18 : C_Q18 d β ≤ C_Q18_up d M := by
    unfold C_Q18 C_Q18_up
    have hsq : Real.sqrt (2 * (2 + 3 * C_Q5 d β)) ≤ Real.sqrt (2 * (2 + 3 * C_Q5_up d M)) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  have hQ21 : C_Q21 d β ≤ C_Q21_up d M := by
    unfold C_Q21 C_Q21_up; dsimp only
    have hK_nn : 0 ≤ 2 * (C_T1 d β + C_T2 d β + C_T3 d β) :=
      mul_nonneg (by norm_num) (add_nonneg (add_nonneg (C_T1_nonneg d β) (C_T2_nonneg d β)) (C_T3_nonneg d β))
    have hK_le : 2 * (C_T1 d β + C_T2 d β + C_T3 d β) ≤ 2 * (C_T1 d M + C_T2_up d M + C_T3_up d M) := by
      linarith
    have hsq := pow_le_pow_left₀ hK_nn hK_le 2
    linarith
  unfold C_Q16 C_Q16_up
  have hCf_nn : 0 ≤ 2 * C_fejer := by unfold C_fejer; norm_num
  have hsq1 : Real.sqrt (1 + 16 * C_Q5 d β) ≤ Real.sqrt (1 + 16 * C_Q5_up d M) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsq2 : Real.sqrt ((1 + 4 * Real.pi ^ 2) * C_Q21 d β) ≤ Real.sqrt ((1 + 4 * Real.pi ^ 2) * C_Q21_up d M) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQ21 (by positivity))
  have hmul := mul_le_mul_of_nonneg_left (show Real.sqrt 2 + 1 + C_Q18 d β +
        Real.sqrt ((1 + 4 * Real.pi ^ 2) * C_Q21 d β) ≤
      Real.sqrt 2 + 1 + C_Q18_up d M + Real.sqrt ((1 + 4 * Real.pi ^ 2) * C_Q21_up d M) by linarith) hCf_nn
  linarith

end UniformInBetaEnvelope

section ContinuousTimeTheorem

/-- Uniform continuous-time arc-discrepancy rate theorem on `β ∈ [β₀_Q5 d, M]`
for all `l, r, z` with `1 ≤ r ≤ l + 3`. -/
theorem avg_arcDiscrep_uniform_bound {d : ℕ} (hd : 3 ≤ d) :
    ∃ b : ℝ, 1 < b ∧ ∀ M : ℝ, b < M → ∃ C : ℝ, 0 < C ∧
      ∀ β : ℝ, b ≤ β → β ≤ M →
        ∀ (l r : ℕ) (z : X d l), 1 ≤ r → r ≤ l + 3 →
          avg d l β (arcDiscrep d l r z) ≤ C * (r : ℝ) ^ ((2 - (d : ℝ)) / 4) := by
  refine ⟨β₀_Q5 d, lt_of_lt_of_le (by norm_num) (sixteen_le_β₀_Q5 d), ?_⟩
  intro M hM
  have hM16 : 16 < M := lt_of_le_of_lt (sixteen_le_β₀_Q5 d) hM
  let R₀ : ℕ := max (L₀_Q5 d M) (r₀_Q16 d M)
  let C : ℝ := max (C_Q16_up d M) ((R₀ : ℝ) ^ (((d : ℝ) - 2) / 4))
  have hC_pos : 0 < C := by
    have h1 : 0 < C_Q16 d M := C_Q16_pos hd (by linarith)
    have h2 : C_Q16 d M ≤ C_Q16_up d M := C_Q16_le_up hd hM16.le le_rfl
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro β hβ_lo hβ_hi l r z hr1 hr_hi
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ_lo
  have hβ0 : 0 ≤ β := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  by_cases hbig : L₀_Q5 d M ≤ l + 3 ∧ r₀_Q16 d M ≤ r
  · have hL : L₀_Q5 d β ≤ l + 3 := (L₀_Q5_mono d (by linarith) hβ_hi).trans hbig.1
    have hr_lo : r₀_Q16 d β ≤ r := (r₀_Q16_mono d (by linarith) hβ_hi).trans hbig.2
    have hCβ : C_Q16 d β ≤ C := (C_Q16_le_up hd hβ16 hβ_hi).trans (le_max_left _ _)
    apply avg_le_of_eventually_discAvg_le d l β hβ0 (arcDiscrep d l r z)
    rw [Filter.eventually_atTop]
    refine ⟨N_Q21 d l β r, fun N hN => ?_⟩
    exact (discAvg_arcDiscrep_le_Q16 hd hβ_lo hL hr_lo hr_hi hN z).trans
      (mul_le_mul_of_nonneg_right hCβ (Real.rpow_nonneg hr_pos.le _))
  · have hr_le_R0 : r ≤ R₀ := by
      dsimp only [R₀]
      by_cases hL : L₀_Q5 d M ≤ l + 3
      · have hr_lt : r < r₀_Q16 d M := by
          by_contra hge; exact hbig ⟨hL, Nat.le_of_not_lt hge⟩
        exact le_trans hr_lt.le (le_max_right _ _)
      · have hL_lt : l + 3 < L₀_Q5 d M := Nat.lt_of_not_ge hL
        exact le_trans (le_trans hr_hi hL_lt.le) (le_max_left _ _)
    have hr_pow_le : (r : ℝ) ^ (((d : ℝ) - 2) / 4) ≤ C := by
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h1 : (r : ℝ) ^ (((d : ℝ) - 2) / 4) ≤ (R₀ : ℝ) ^ (((d : ℝ) - 2) / 4) :=
        Real.rpow_le_rpow hr_pos.le (by exact_mod_cast hr_le_R0) (by linarith)
      exact h1.trans (le_max_right _ _)
    have h1_le_RHS : (1 : ℝ) ≤ C * (r : ℝ) ^ ((2 - (d : ℝ)) / 4) := by
      have hprod : (r : ℝ) ^ (((d : ℝ) - 2) / 4) * (r : ℝ) ^ ((2 - (d : ℝ)) / 4) = 1 := by
        rw [← Real.rpow_add hr_pos, show (((d : ℝ) - 2) / 4) + ((2 - (d : ℝ)) / 4) = 0 by ring, Real.rpow_zero]
      rw [← hprod]
      exact mul_le_mul_of_nonneg_right hr_pow_le (Real.rpow_nonneg hr_pos.le _)
    have havg_le1 : avg d l β (arcDiscrep d l r z) ≤ 1 := by
      calc avg d l β (arcDiscrep d l r z)
          ≤ avg d l β (fun _ => 1) := avg_mono d l β hβ0 _ _ (fun σ => arcDiscrep_le_one d l r z σ hr1 hr_hi)
        _ = 1 := avg_const d l β 1
    exact havg_le1.trans h1_le_RHS

end ContinuousTimeTheorem

end Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancy

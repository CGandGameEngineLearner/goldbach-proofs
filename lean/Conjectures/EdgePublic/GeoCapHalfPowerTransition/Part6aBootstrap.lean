import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedCore
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5StressRecursion
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aFirstVar
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aPotFromDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aCountKern
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aCountUpgrade
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6bCapDiscrepancy

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal ENNReal
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3dSepAndInitialCount
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5StressRecursion
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aFirstVar
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aPotFromDiv
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aCountKern
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aCountUpgrade
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6bCapDiscrepancy

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aBootstrap

/-! ### 1. Monotonicity of `SmoothCountConfig` in the Exponent `p` -/

/-- Decreasing the discrepancy exponent `p' ≤ p` preserves `SmoothCountConfig` (since `t ≥ 1`). -/
private lemma smoothCountConfig_mono_p {d N : ℕ} {s p p' c_sep C_cov C_sc : ℝ} {m_ord : ℕ}
    {x : Fin N → S d} (hpp' : p' ≤ p)
    (hcfg : Part4bClippedEnergy.SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x) :
    Part4bClippedEnergy.SmoothCountConfig d N s p' m_ord c_sep C_cov C_sc x := by
  refine ⟨hcfg.hN, hcfg.hmin, hcfg.hc_sep, hcfg.hC_cov, hcfg.hC_sc, hcfg.hsep, hcfg.hcov, ?_⟩
  intro R x₀ t B ψ hx₀ ht1 ht3R hB hψ_cd hψ_supp hψ_der
  have h1 := hcfg.hcount x₀ t B ψ hx₀ ht1 ht3R hB hψ_cd hψ_supp hψ_der
  have hpow : t ^ ((d : ℝ) - p) ≤ t ^ ((d : ℝ) - p') :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hcfg.hC_sc.le hB))

/-! ### 2. Single Bootstrap Step: `SmoothCountConfig(p) → PotBound(γ)` -/

/-- One pass of §S10: from uniform `SmoothCountConfig` at `(p, m_ord)` and any admissible gain `γ`,
combine `Part5StressRecursion.first_var_bound`, `Part6aFirstVar.first_var_identity`, and
`Part6aPotFromDiv.potential_bound_of_div_bound` to obtain a uniform `PotBound` at gain `γ`. -/
private lemma potBound_of_smoothCountConfig {d : ℕ} (hd : 2 ≤ d) {s p γ : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hp_hi : p < 1)
    (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → γ < (2 * p - ((d : ℝ) - s)) / 2) ∧
             (1 < 2 * p - ((d : ℝ) - s) → γ ≤ 1 / 2))
    (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_cov : 0 < C_cov) (hC_sc : 0 < C_sc)
    (hcfg_all : ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → S d}, IsMinimizer d s N x →
      Part4bClippedEnergy.SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x) :
    ∃ (m_pot : ℕ) (c_pot C_pot : ℝ), 0 < c_pot ∧ c_pot ≤ 1 ∧ 0 < C_pot ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → S d}, IsMinimizer d s N x →
        PotBound d s N x m_pot c_pot C_pot γ := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hA_pos : 0 < sphereArea d := sphereArea_pos d
  obtain ⟨m_v, C_v, hm_v2, hCv, hfv⟩ :=
    first_var_bound hd hs_gt hsd hp_lo hp_hi hγ_pos hγ_hi m_ord hm_ord hc_sep hC_cov hC_sc
  let C_div : ℝ := (sphereArea d / 2) * C_v
  have hCdiv : 0 < C_div := by positivity
  obtain ⟨c_pot, C_pot, hcpot_pos, _, hCpot, hpot_of_div⟩ :=
    potential_bound_of_div_bound hd hs_gt hsd m_v hγ_pos hCdiv
  let c_pot' : ℝ := min c_pot 1
  refine ⟨m_v + 1, c_pot', C_pot, lt_min hcpot_pos zero_lt_one, min_le_right _ _, hCpot,
    fun {N} hN {x} hmin => ?_⟩
  have hcfg := hcfg_all hN hmin
  have hdiv : ∀ (z : S d) {T B : ℝ} (v : Amb d → Amb d),
      let R := ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
      1 ≤ T → T ≤ 3 * R → 0 ≤ B →
      ContDiff ℝ (m_v : ℕ) v →
      (∀ a : Amb d, T < ‖a - R • (z : Amb d)‖ → v a = 0) →
      (∀ y : S d, ⟪v (R • (y : Amb d)), (y : Amb d)⟫ = 0) →
      (∀ j ≤ m_v, ∀ a : Amb d, ‖iteratedFDeriv ℝ j v a‖ ≤ B * T ^ (1 - (j : ℝ))) →
      |R ^ d * ∫ y : S d, F0 s x y * sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d)| ≤
        C_div * B * T ^ ((d : ℝ) - γ) := by
    intro z T B v R hT1 hT3R hB hv_cd hv_supp hv_tan hv_der
    have hR : 0 < R := Part4bClippedEnergy.scaleR_pos hN
    have hRz : ‖R • (z : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hR.le]; simp
    have hv_tan_R : ∀ y : Amb d, ‖y‖ = R → ⟪v y, y⟫ = 0 := fun y hy => by
      let y' : S d := ⟨R⁻¹ • y, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
          hy, inv_mul_cancel₀ hR.ne']⟩
      have hRy' : R • (y' : Amb d) = y := by
        change R • (R⁻¹ • y) = y
        rw [smul_inv_smul₀ hR.ne']
      rw [← hRy', real_inner_smul_right, hv_tan y', mul_zero]
    have hbd_nu := hfv N x hcfg (R • (z : Amb d)) T B v hRz hT1 hT3R hB hv_cd hv_supp hv_tan_R hv_der
    have hv1 : ContDiff ℝ 1 v :=
      hv_cd.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast (show 1 ≤ m_v by omega)))
    have hid := first_var_identity hd hN hs0 hsd hmin hv1 hv_tan
    dsimp only at hid
    rw [hid] at hbd_nu
    have hfac_eq : 2 * (sphereArea d)⁻¹ * R ^ d *
        ∫ y : S d, F0 s x y * sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d) =
        (2 * (sphereArea d)⁻¹) *
          (R ^ d * ∫ y : S d, F0 s x y * sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d)) := by ring
    rw [hfac_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * (sphereArea d)⁻¹)] at hbd_nu
    have hmul := mul_le_mul_of_nonneg_left hbd_nu (by positivity : 0 ≤ sphereArea d / 2)
    have hcancel : (sphereArea d / 2) * (2 * (sphereArea d)⁻¹) = 1 := by
      field_simp [hA_pos.ne']
    rw [← mul_assoc, hcancel, one_mul] at hmul
    refine hmul.trans_eq ?_
    dsimp only [C_div]; ring
  have hpot := hpot_of_div hN hmin hdiv
  intro z T B ψ hT1 hT_le hB hψ_cd hψ_supp hψ_der
  have hR : 0 < (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := Part4bClippedEnergy.scaleR_pos hN
  have hT_cpot : T ≤ c_pot * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    hT_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)
  exact hpot z ψ hT1 hT_cpot hB hψ_cd hψ_supp hψ_der

/-- Final step: once uniform `SmoothCountConfig` reaches `p ∈ ((1 + α) / 2, 1)`, one pass with
`γ = 1/2` yields `Part6bCapDiscrepancy.SmoothCountHalfPower d s`. -/
private lemma smoothCountHalfPower_of_supercritical_config {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hp_hi : p < 1) (ha_gt1 : 1 < 2 * p - ((d : ℝ) - s))
    (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_cov : 0 < C_cov) (hC_sc : 0 < C_sc)
    (hcfg_all : ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → S d}, IsMinimizer d s N x →
      Part4bClippedEnergy.SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x) :
    SmoothCountHalfPower d s := by
  have hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → (1 / 2 : ℝ) < (2 * p - ((d : ℝ) - s)) / 2) ∧
      (1 < 2 * p - ((d : ℝ) - s) → (1 / 2 : ℝ) ≤ 1 / 2) :=
    ⟨fun hle => absurd ha_gt1 (not_lt.mpr hle), fun _ => le_rfl⟩
  obtain ⟨m_pot, c_pot, C_pot, hcpot, hcpot_le, hCpot, hpot⟩ :=
    potBound_of_smoothCountConfig hd hs_gt hsd hp_lo hp_hi (by norm_num : (0 : ℝ) < 1 / 2)
      hγ_hi m_ord hm_ord hc_sep hC_cov hC_sc hcfg_all
  exact smoothCountHalfPower_of_potBound_half hd hs_gt hsd m_pot hcpot hcpot_le hCpot hpot

/-! ### 3. Finite-Step §S10 Bootstrap Iteration (`p_0 = α → ... → SmoothCountHalfPower`) -/

/-- Master §S10 bootstrap theorem: for every `d ≥ 2` and `d - 1 < s < d`, the initial smooth-count
bound at `p_0 = α = d - s` bootstraps in `⌈4 / α⌉` steps to `SmoothCountHalfPower d s`. -/
theorem smooth_count_half_power {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) :
    SmoothCountHalfPower d s := by
  let α : ℝ := (d : ℝ) - s
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  have hboot : ∀ k : ℕ, SmoothCountHalfPower d s ∨
      ∃ (p : ℝ) (m_ord : ℕ) (c_sep C_cov C_sc : ℝ),
        α ≤ p ∧ p < 1 ∧ α + (k : ℝ) * (α / 4) ≤ p ∧ 1 ≤ m_ord ∧
        0 < c_sep ∧ 0 < C_cov ∧ 0 < C_sc ∧
        ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → S d}, IsMinimizer d s N x →
          Part4bClippedEnergy.SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x := by
    intro k
    induction k with
    | zero =>
      obtain ⟨c_sep, C_cov, C_sc, hc_sep, hC_cov, hC_sc, hinit⟩ :=
        initial_smoothCountConfig hd hs_gt hsd
      exact Or.inr ⟨α, 2, c_sep, C_cov, C_sc, le_rfl, hα1, by simp, by omega,
        hc_sep, hC_cov, hC_sc, hinit⟩
    | succ k ih =>
      rcases ih with hHalf | ⟨p, m_ord, c_sep, C_cov, C_sc, hp_lo, hp_hi, hp_ge, hm_ord,
          hc_sep, hC_cov, hC_sc, hcfg⟩
      · exact Or.inl hHalf
      · by_cases ha : 1 < 2 * p - α
        · exact Or.inl (smoothCountHalfPower_of_supercritical_config hd hs_gt hsd hp_lo hp_hi ha
            m_ord hm_ord hc_sep hC_cov hC_sc hcfg)
        · push Not at ha
          let γ : ℝ := p - (3 / 4 : ℝ) * α
          have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
          have hγ_le1 : γ ≤ 1 := by dsimp only [γ]; linarith
          have hγ_hi : (2 * p - α ≤ 1 → γ < (2 * p - α) / 2) ∧ (1 < 2 * p - α → γ ≤ 1 / 2) :=
            ⟨fun _ => by dsimp only [γ]; linarith, fun hgt => absurd hgt (not_lt.mpr ha)⟩
          obtain ⟨m_pot, c_pot, C_pot, hcpot, hcpot_le, hCpot, hpot⟩ :=
            potBound_of_smoothCountConfig hd hs_gt hsd hp_lo hp_hi hγ_pos hγ_hi
              m_ord hm_ord hc_sep hC_cov hC_sc hcfg
          obtain ⟨c_sep', C_cov', C_sc', hc_sep', hC_cov', hC_sc', hupg⟩ :=
            smoothCountConfig_of_potBound hd hs_gt hsd m_pot hcpot hcpot_le hCpot hγ_pos hγ_le1
          have hnew_eq : α + γ = p + α / 4 := by dsimp only [γ]; ring
          by_cases hcap : (3 + α) / 4 ≤ p + α / 4
          · let p_sup : ℝ := (3 + α) / 4
            have hpsup_lo : α ≤ p_sup := by dsimp only [p_sup]; linarith
            have hpsup_hi : p_sup < 1 := by dsimp only [p_sup]; linarith
            have hpsup_a : 1 < 2 * p_sup - α := by dsimp only [p_sup]; linarith
            have hcfg_sup : ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → S d}, IsMinimizer d s N x →
                Part4bClippedEnergy.SmoothCountConfig d N s p_sup (m_pot + 1) c_sep' C_cov' C_sc' x := fun {N} hN {x} hmin =>
              smoothCountConfig_mono_p (show p_sup ≤ ((d : ℝ) - s) + γ by dsimp only [p_sup]; rw [← hnew_eq] at hcap; exact hcap)
                (hupg hN hmin (hpot hN hmin))
            exact Or.inl (smoothCountHalfPower_of_supercritical_config hd hs_gt hsd hpsup_lo
              hpsup_hi hpsup_a (m_pot + 1) (by omega) hc_sep' hC_cov' hC_sc' hcfg_sup)
          · push Not at hcap
            refine Or.inr ⟨p + α / 4, m_pot + 1, c_sep', C_cov', C_sc',
              by linarith, by linarith, ?_, by omega, hc_sep', hC_cov', hC_sc', fun {N} hN {x} hmin => ?_⟩
            · push_cast; linarith
            · rw [← hnew_eq]; exact hupg hN hmin (hpot hN hmin)
  let K : ℕ := Nat.ceil (4 / α)
  rcases hboot K with hHalf | ⟨p, _, _, _, _, _, hp_hi, hp_ge, _, _, _, _, _⟩
  · exact hHalf
  · exfalso
    have hK_ge : 4 / α ≤ (K : ℝ) := Nat.le_ceil (4 / α)
    have hK_mul : 1 ≤ (K : ℝ) * (α / 4) := by
      have h1 := mul_le_mul_of_nonneg_right hK_ge (by positivity : 0 ≤ α / 4)
      have h2 : (4 / α) * (α / 4) = 1 := by field_simp [hα0.ne']
      linarith
    linarith

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aBootstrap

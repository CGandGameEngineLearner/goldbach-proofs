module

public import EHP.CenteredCutoffShell
public import EHP.RadialShellMeasure

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace EHP

theorem centered_cutoff_integral_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (f : ℂ → ℝ)
    (hi : ∀ R : ℝ, 0<R → IntegrableOn f (closedBall 0 R))
    (C R : ℝ) (hC : 0≤C) (hR : 0<R)
    (htail : ∀ z : ℂ, R≤‖z‖ → |f z|≤C/‖z‖) :
    Tendsto (fun T : ℝ => (∫ z in {z : ℂ | ‖p.eval z‖≤T^p.natDegree}, f z)-
      (∫ z in closedBall (0:ℂ) T, f z)) atTop (𝓝 0) := by
  obtain ⟨A,B,hA,hB,hshell⟩ := centered_cutoff_shell p hp hn hc
  let T₀ := max B (max (2*R) (max 2 (2*A)))
  have hbound : ∀ᶠ T : ℝ in atTop,
      |(∫ z in {z : ℂ | ‖p.eval z‖≤T^p.natDegree}, f z)-
        (∫ z in closedBall (0:ℂ) T, f z)|≤(8*Real.pi*C*A)/T := by
    filter_upwards [eventually_ge_atTop T₀] with T hT
    have hBT : B≤T := (le_max_left _ _).trans hT
    have hRT : 2*R≤T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
    have h2T : 2≤T := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hT))
    have hAT : 2*A≤T := (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hT))
    have hTp : 0<T := by linarith
    have hδ : 0≤A/T := div_nonneg hA.le hTp.le
    have hδhalf : A/T≤T/2 := by
      have hh : A/T≤A := (div_le_iff₀ hTp).mpr (by nlinarith)
      linarith
    let S : Set ℂ := {z : ℂ | ‖p.eval z‖≤T^p.natDegree}
    have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
    have hcompact : IsCompact S := by
      have hh := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp (by omega))).isCompact_preimage
        (isCompact_closedBall (0:ℂ) (T^p.natDegree))
      convert hh using 1
      ext z
      simp only [S,mem_preimage,mem_closedBall,dist_zero_right,mem_ofPred_eq]
    obtain ⟨b,hb,hSb⟩ := hcompact.isBounded.exists_pos_norm_le
    have hiS : IntegrableOn f S := (hi b hb).mono_set (fun z hz => by
      rw [mem_closedBall,dist_zero_right]
      exact hSb z hz)
    have hs : ∀ z, ¬ (z ∈ S ↔ z ∈ closedBall (0:ℂ) T) → z ∈ radialShell T (A/T) := by
      intro z hz
      apply hshell T hBT z
      simpa only [S,mem_ofPred_eq,mem_closedBall,dist_zero_right] using hz
    have hf : ∀ z ∈ radialShell T (A/T), |f z|≤2*C/T := by
      intro z hz
      change |‖z‖-T|≤A/T at hz
      have hrz : T-A/T≤‖z‖ := by
        have hh := (abs_le.mp hz).1
        linarith
      have hzr : R≤‖z‖ := by linarith
      apply (htail z hzr).trans
      apply (div_le_div_iff₀ (hR.trans_le hzr) hTp).mpr
      nlinarith
    have hh := setIntegral_difference_bound_shell f S (closedBall (0:ℂ) T) (radialShell T (A/T))
      hS measurableSet_closedBall (measurableSet_radialShell _ _) (radialShell_measure_lt_top _ _)
      hiS (hi T hTp) hs (2*C/T) (by positivity) hf
    rw [radialShell_real_volume T (A/T) hδ (by linarith)] at hh
    convert hh using 1; field_simp; ring
  have hzero : Tendsto (fun T : ℝ => (8*Real.pi*C*A)/T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.const_mul (8*Real.pi*C*A) :
        Tendsto (fun T : ℝ => (8*Real.pi*C*A)*T⁻¹) atTop (𝓝 ((8*Real.pi*C*A)*0)))
  apply squeeze_zero_norm' _ hzero
  simpa only [Real.norm_eq_abs] using hbound

end EHP

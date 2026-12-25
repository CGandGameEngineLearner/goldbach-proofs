import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1

private lemma zoom_mono {x y : ℚ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x + x⁻¹ ≤ y + y⁻¹ := by
  have ax : 0 < x := by linarith
  have ay : 0 < y := ax.trans_le hxy
  have h : 1 ≤ x*y := one_le_mul_of_one_le_of_one_le hx (hx.trans hxy)
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h)]

theorem Conjectures.Bsd.WaveeP347PairedZoomAlgebra : (∀ n : ℕ, 2 ≤ Conjectures.Bsd.LowerWaveEV1.pairedZoom n ∧ Conjectures.Bsd.LowerWaveEV1.pairedStretch n = Conjectures.Bsd.LowerWaveEV1.pairedZoom n ^ 2 ∧ 4 ≤ Conjectures.Bsd.LowerWaveEV1.pairedStretch n ∧ Conjectures.Bsd.LowerWaveEV1.pairedZoom n ≤ Conjectures.Bsd.LowerWaveEV1.pairedZoom (n + 1) ∧ Conjectures.Bsd.LowerWaveEV1.pairedMeter n = (n : ℚ) + 1 ∧ 0 < Conjectures.Bsd.LowerWaveEV1.pairedLevel ∧ Conjectures.Bsd.LowerWaveEV1.pairedLevel < 1) := by
  intro n
  have h : 1 ≤ pairedMeter n := by simp [pairedMeter]
  have low : 2 ≤ pairedZoom n := by
    simpa only [pairedZoom,inv_one,show (1:ℚ)+1 = 2 by norm_num] using
      zoom_mono (x := 1) le_rfl h
  refine ⟨low, rfl, ?_, zoom_mono h ?_, rfl, ?_, ?_⟩
  · unfold pairedStretch
    nlinarith
  · simp [pairedMeter]
  · norm_num [pairedLevel]
  · norm_num [pairedLevel]

import Mathlib
import Conjectures.Bsd.ClosureUpperPorEchoV1

open Filter Topology in
private theorem Conjectures.Bsd.UpperPorRatioZoom.aux_lim (p : ℕ) (hp : 1 < p) :
    Tendsto (Conjectures.Bsd.UpperPorEchoV1.Por.groveRatio p) atTop (𝓝 0) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hlim : Tendsto (fun j : ℤ => ((j : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_intCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun j => (zpow_pos hp0 _).le
  · filter_upwards [eventually_ge_atTop (1 : ℤ)] with j hj
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ j by omega)
    have hn : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := by omega
      exact_mod_cast (show 0 < n by omega)
    have hle : (n : ℝ) ≤ (p : ℝ) ^ n := by
      exact_mod_cast (Nat.lt_pow_self hp).le
    unfold Conjectures.Bsd.UpperPorEchoV1.Por.groveRatio
    rw [zpow_neg, zpow_natCast]
    push_cast
    exact inv_anti₀ hn hle

theorem Conjectures.Bsd.UpperPorRatioZoom : (Conjectures.Bsd.UpperPorEchoV1.Por.PePorRatioZoom) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    refine ⟨fun j => zpow_pos hp0 _, Conjectures.Bsd.UpperPorRatioZoom.aux_lim p hp, fun s => ?_⟩
    have h := (Conjectures.Bsd.UpperPorRatioZoom.aux_lim p hp).const_mul s
    rw [mul_zero] at h
    exact h
  · intro ι m f g h b
    refine ⟨fun hfg hg => ⟨g, hfg, hg⟩, ?_⟩
    rintro ⟨g', h1, h2⟩ hhf
    exact ⟨g', fun j => (hhf j).trans (h1 j), h2⟩

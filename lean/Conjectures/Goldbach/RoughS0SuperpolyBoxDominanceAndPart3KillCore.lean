import Mathlib

open Filter Topology

theorem Conjectures.Goldbach.RoughS0SuperpolyBoxDominanceAndPart3KillCore : (by
  classical
  exact
    (∀ (γ L : ℝ), 0 < γ → γ < 1 / 2 → 1 < L →
      0 < 1 - 2 * γ ∧ 1 - 2 * γ < 1 - γ ∧
      L ^ (1 - 2 * γ) * L ^ γ = L ^ (1 - γ)) ∧
    (∀ (γ : ℝ), 0 < γ → γ < 1 / 2 →
      Filter.Tendsto (fun L : ℝ => L ^ (1 - γ) * Real.log L / L) Filter.atTop (nhds 0)) ∧
    (∀ (γ As θ : ℝ), 0 < γ → γ < 1 / 2 → 0 < As → 1 / 2 ≤ θ → θ < 1 →
      ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L →
        (2 * As + 1) * L ^ (1 - γ) * Real.log L / L < (1 - θ) / 4) ∧
    (∀ (c w : ℝ), 1 < c → 0 < w →
      Real.log (c * w) - Real.log w = Real.log c ∧ 0 < Real.log c)) := by
  have lim (g : ℝ) (hg : 0 < g) :
      Tendsto (fun L : ℝ => L ^ (1 - g) * Real.log L / L) atTop (𝓝 0) := by
    apply (isLittleO_log_rpow_atTop hg).tendsto_div_nhds_zero.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_sub hx, Real.rpow_one]
    field_simp
  refine ⟨?_,fun g hg _ => lim g hg,?_,?_⟩
  · intro g L hg h hL
    refine ⟨by linarith,by linarith,?_⟩
    rw [← Real.rpow_add (by linarith : 0 < L)]
    ring_nf
  · intro g a t hg _ _ _ ht
    have h := (lim g hg).const_mul (2*a+1)
    rw [mul_zero] at h
    obtain ⟨b,hb⟩ := eventually_atTop.1 (h.eventually_lt_const (show (0:ℝ) < (1-t)/4 by linarith))
    refine ⟨b,fun x hx => ?_⟩
    simpa only [← mul_div_assoc, ← mul_assoc] using hb x hx
  · intro c w hc hw
    rw [Real.log_mul (by linarith : c ≠ 0) hw.ne',add_sub_cancel_right]
    exact ⟨rfl,Real.log_pos hc⟩

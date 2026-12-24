import Conjectures.Bsd.PortErFactorRadius
import Conjectures.Bsd.PortErHalfGapLift

/-
SPDX-License-Identifier: Apache-2.0
Internal analytic receiver for the fixed-rank deficit.
Unlike the positive-rank input, the zero-rank endpoint follows from
finite order at the central point and the accepted radius estimate.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace DotTwoBSDPrivateErRadius

theorem zero_rank_estimate (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hNZ : ∃ s : ℂ, L s ≠ 0) :
    ∀ c : ℝ, c < 0 → ∀ᶠ x : ℝ in nhdsWithin (0:ℝ) (Set.Ioi 0),
      c < x * (deriv L (1+(x:ℂ)) / L (1+(x:ℂ))).re := by
  classical
  obtain ⟨s,hs⟩ := hNZ
  have hfin : analyticOrderAt L 1 ≠ ⊤ := by
    intro ht
    rw [analyticOrderAt_eq_top] at ht
    have hz : L = 0 := AnalyticOnNhd.eq_of_eventuallyEq
      (fun z _ => hL.analyticAt z) (fun z _ => analyticAt_const) ht
    exact hs (by simp [hz])
  obtain ⟨a,ha⟩ := ENat.ne_top_iff_exists.mp hfin
  obtain ⟨C,hC,hB⟩ := Conjectures.Bsd.PortErFactorRadius L hL a ha.symm
  intro c hc
  have hsmall : ∀ᶠ x : ℝ in nhdsWithin (0:ℝ) (Set.Ioi 0), x < -c/C := by
    have h0 : ∀ᶠ x : ℝ in nhds (0:ℝ), x < -c/C :=
      Iio_mem_nhds (div_pos (neg_pos.mpr hc) hC)
    exact h0.filter_mono nhdsWithin_le_nhds
  filter_upwards [hB,hsmall] with x hx hb
  have hCx : C*x < -c := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hb
  have hlo := (abs_le.mp hx).1
  have ha0 : (0:ℝ) ≤ a := by positivity
  linarith

theorem lift_fixed_rank (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hNZ : ∃ s : ℂ, L s ≠ 0) (r : ℕ)
    (hGap : 0 < r →
      ∀ᶠ x : ℝ in nhdsWithin (0:ℝ) (Set.Ioi 0),
        (r:ℝ)-1/2 < x * (deriv L (1+(x:ℂ)) / L (1+(x:ℂ))).re) :
    ∀ c : ℝ, c < (r:ℝ) → ∀ᶠ x : ℝ in nhdsWithin (0:ℝ) (Set.Ioi 0),
      c < x * (deriv L (1+(x:ℂ)) / L (1+(x:ℂ))).re := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simpa only [Nat.cast_zero] using zero_rank_estimate L hL hNZ
  · exact Conjectures.Bsd.PortErHalfGapLift L hL hNZ r (hGap hr)

end DotTwoBSDPrivateErRadius

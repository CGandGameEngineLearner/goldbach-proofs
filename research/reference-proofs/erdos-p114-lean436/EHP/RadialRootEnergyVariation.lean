module

public import EHP.RadialRootVector
public import EHP.UniformIntegratedEnergy

@[expose] public section

noncomputable section

open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal

namespace EHP

theorem seriesPerturbationFactor_le_two_div (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    seriesPerturbationFactor q ≤ 2*q/(1-q) := by
  have hden : 0 < 1-q := sub_pos.mpr hq1
  have hden2 : 0 < 1-q^2 := by nlinarith
  have hs : 1-q ≤ Real.sqrt (1-q^2) := (Real.le_sqrt hden.le hden2.le).mpr (by nlinarith)
  have hfirst : q/Real.sqrt (1-q^2) ≤ q/(1-q) :=
    div_le_div_of_nonneg_left hq0 hden hs
  have hsecond : (q/Real.sqrt (1-q^2))^2 ≤ q/(1-q) := by
    rw [div_pow, Real.sq_sqrt hden2.le, div_le_div_iff₀ hden2 hden]
    nlinarith
  unfold seriesPerturbationFactor
  calc
    _ ≤ q/(1-q)+q/(1-q) := add_le_add hfirst hsecond
    _ = _ := by ring

theorem radialRootVector_analytic_in_parameter (m : ℕ) [NeZero m]
    (H : ℂ → ℂ → ℂ) (U : Set ℂ) (c x R : ℝ)
    (hc : 0 < c) (hx : 0 < x) (hRc : c < R)
    (ha : ∀ t ∈ ball (0 : ℂ) 1, AnalyticOnNhd ℂ (fun β => H β t) U)
    (z : ℝ × ZMod m) :
    AnalyticOnNhd ℂ (fun β => radialRootVector m (H β) c x R z) U := by
  have hR : 0 < R := hc.trans hRc
  have hm : 0 < max z.1 R := hR.trans_le (le_max_right _ _)
  have hq : 0 < c/max z.1 R := div_pos hc hm
  have hqt : c/max z.1 R < 1 := (div_lt_one hm).mpr (hRc.trans_le (le_max_right _ _))
  have ht : ((((c/max z.1 R)^x : ℝ) : ℂ)*ZMod.stdAddChar z.2) ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hq x), AddChar.norm_apply, mul_one] using
      Real.rpow_lt_one hq.le hqt hx
  exact analyticOnNhd_const.mul ((ha _ ht).sub analyticOnNhd_const)

/-- The quadratic exterior-ray energy varies by at most the same
constant as the Hilbert-space estimate in the manuscript. Here the
proof uses scalar analytic estimates and a proved product integral. -/
theorem radialRootEnergy_variation (m : ℕ) [NeZero m]
    (H : ℂ → ℂ → ℂ) (b c x R E : ℝ) (hb : 0 < b)
    (hc : 0 < c) (hx : 0 < x) (hmx : (m : ℝ)*x = 2) (hRc : c < R)
    (ha : ∀ β ∈ ball (0 : ℂ) b, AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1))
    (hparam : ∀ t ∈ ball (0 : ℂ) 1,
      AnalyticOnNhd ℂ (fun β => H β t) (ball (0 : ℂ) b))
    (h0 : ∀ β ∈ ball (0 : ℂ) b, H β 0 = 1)
    (h1 : ∀ β ∈ ball (0 : ℂ) b, deriv (H β) 0 = 0)
    (hu : ∀ β ∈ ball (0 : ℂ) b, Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖^2))
    (hE : ∀ β ∈ ball (0 : ℂ) b, (∑' k : ℕ,
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖^2) ≤ E)
    (β : ℂ) (hβ : ‖β‖ < b) :
    (∫ r in Ioi R, radialRootEnergy m (H β) c x r) -
      (∫ r in Ioi R, radialRootEnergy m (H 0) c x r) ≤
        2*(2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4)))*‖β‖/(b-‖β‖) := by
  let : MeasurableSpace (ZMod m) := ⊤
  let : MeasurableSingletonClass (ZMod m) := ⟨fun _ => trivial⟩
  let μ : Measure (ℝ × ZMod m) := (volume.restrict (Ioi R)).prod Measure.count
  let V : (ℝ × ZMod m) → ℂ → ℂ := fun z t => radialRootVector m (H t) c x R z
  let B : ℝ := 2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4))
  have hb0 : (0 : ℂ) ∈ ball 0 b := mem_ball_self hb
  have hβb : β ∈ ball (0 : ℂ) b := by simpa only [mem_ball, dist_zero_right] using hβ
  have hR : 0 < R := hc.trans hRc
  have hE0 : 0 ≤ E := (tsum_nonneg (fun _ => sq_nonneg _)).trans (hE 0 hb0)
  have hden : 0 < 1-(c/R)^4 := sub_pos.mpr
    (pow_lt_one₀ (div_pos hc hR).le ((div_lt_one hR).mpr hRc) (by norm_num))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have he (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :=
    radialRootEnergy_integral_bound m (H t) (ha t ht) (h0 t ht) (h1 t ht)
      c x R E hc hx hmx hRc (hu t ht) (hE t ht)
  have hvec (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :
      (∫⁻ z, ENNReal.ofReal (‖V z t‖^2) ∂μ) =
        ENNReal.ofReal (∫ r in Ioi R, radialRootEnergy m (H t) c x r) :=
    radialRootVector_integral m (H t) (ha t ht) c x R hc hx hRc (he t ht).1
  have hbound (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :
      (∫⁻ z, ENNReal.ofReal (‖V z t‖^2) ∂μ) ≤ ENNReal.ofReal B := by
    rw [hvec t ht]
    exact ENNReal.ofReal_le_ofReal (he t ht).2
  have hg := integrated_energy_growth_open_disk μ V b B hb hB
    (fun z => radialRootVector_analytic_in_parameter m H _ c x R hc hx hRc hparam z)
    (fun t ht => radialRootVector_measurable m (H t) (ha t ht) c x R hc hx hRc)
    hbound β hβ
  rw [hvec β hβb, hvec 0 hb0] at hg
  have hnon (t : ℂ) : 0 ≤ ∫ r in Ioi R, radialRootEnergy m (H t) c x r := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact radialRootEnergy_nonneg m (H t) c x r (hR.trans hr).le
  have heps : 0 ≤ seriesPerturbationFactor (‖β‖/b)*B :=
    mul_nonneg (seriesPerturbationFactor_nonneg _ (div_nonneg (norm_nonneg _) hb.le)) hB
  have hgR := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hg
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (hnon β), ENNReal.toReal_ofReal (hnon 0),
    ENNReal.toReal_ofReal heps] at hgR
  have hfac := seriesPerturbationFactor_le_two_div (‖β‖/b)
    (div_nonneg (norm_nonneg _) hb.le) ((div_lt_one hb).mpr hβ)
  calc
    _ ≤ seriesPerturbationFactor (‖β‖/b)*B := by linarith
    _ ≤ (2*(‖β‖/b)/(1-‖β‖/b))*B := mul_le_mul_of_nonneg_right hfac hB
    _ = _ := by change _ = 2*B*‖β‖/(b-‖β‖); field_simp

end EHP

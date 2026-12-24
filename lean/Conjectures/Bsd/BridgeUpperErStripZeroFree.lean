import Mathlib
import Conjectures.Bsd.ClosureBridgeUpperMega
import Conjectures.Bsd.ClosureExportErUpperMegaB
import Conjectures.Bsd.ClosureExportErUpperMegaA
import Conjectures.Bsd.ClosureExportHwCoreMega

namespace QuickBridgeStrip

open Conjectures.Bsd Conjectures.Bsd.ErUpperMegaB
open scoped Topology

/-- 两个连续化的 L 在 Re s > 1 上相等：Re s > 3/2 处欧拉乘积唯一，再用解析延拓唯一性。 -/
theorem eq_on (E : WeierstrassCurve ℚ) {L L' : ℂ → ℂ} (h : HW.Continued E L)
    (h' : HW.Continued E L') : Set.EqOn L L' {s : ℂ | 1 < s.re} := by
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hc : IsPreconnected {s : ℂ | 1 < s.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have ha : AnalyticOnNhd ℂ L {s : ℂ | 1 < s.re} :=
    DifferentiableOn.analyticOnNhd (fun s hs => (h.diff hs).differentiableWithinAt) hU
  have ha' : AnalyticOnNhd ℂ L' {s : ℂ | 1 < s.re} :=
    DifferentiableOn.analyticOnNhd (fun s hs => (h'.diff hs).differentiableWithinAt) hU
  have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
  refine ha.eqOn_of_preconnected_of_eventuallyEq ha' hc h2 ?_
  have hV : {s : ℂ | 3 / 2 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hV] with s hs
  exact (h.euler s hs).unique (h'.euler s hs)

theorem radial (hR : Window.RadialOfCellTestsTheory) (hC : HW.ContinuedScoresTheory)
    (hK : HW.ScalarKernelTheory) (hpnt : PNT.Effective)
    (hin : BridgeUpperMega.Adapters.ErAEnvToRadialInput)
    (hex : ErUpperMegaA.EC.Existence) (ht : ErUpperMegaA.HW.Tests)
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) : HW.Radial E := by
  have get : ∀ r : ℕ, (r : Cardinal) ≤ HW.pointRank E →
      ∃ L : ℂ → ℂ, HW.Continued E L ∧ (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧ HW.Estimate L r := by
    intro r hr
    obtain ⟨S, θ, hS, hnice, htr, -, hct⟩ := hin hex ht E hE r hr
    have hkf := hK.kernel_facts S hpnt hS
    have hrs := hR.radial S θ Window.clear r hct hS htr hkf
    have hcol : Window.colored θ Window.clear = θ :=
      funext fun p => by simp [Window.colored, Window.clear]
    rw [hcol] at hrs
    exact hC.continued_scores E S θ r hS hrs hnice
  obtain ⟨L, hL, hnz, -⟩ := get 0 (by simp)
  refine ⟨L, hL.euler, fun s hs => ⟨hL.diff hs, hnz s hs⟩, ?_⟩
  intro r hr c hc
  obtain ⟨L', hL', -, hest⟩ := get r hr
  have heq := eq_on E hL hL'
  filter_upwards [hest c hc, self_mem_nhdsWithin] with x hx hx0
  have hx0' : (0 : ℝ) < x := hx0
  have hz : (1 + (x : ℂ)) ∈ {s : ℂ | 1 < s.re} := by
    simp only [Set.mem_setOf_eq, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith
  have hev : L =ᶠ[𝓝 (1 + (x : ℂ))] L' := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with s hs
    exact heq hs
  rw [hev.deriv_eq, heq hz]
  simpa [logDeriv_apply] using hx

end QuickBridgeStrip

theorem Conjectures.Bsd.BridgeUpperErStripZeroFree : (Conjectures.Bsd.BridgeUpperMega.Adapters.StitchToFrozenErStripZeroFree) := by
  intro _ _ _ hclean hfold hprism hpntA hK _ hR hC hW hex ht hin
  have hpnt : Conjectures.Bsd.ErUpperMegaB.PNT.Effective := hpntA hclean hfold hprism
  exact hW.strip_of_radial (fun E hE => QuickBridgeStrip.radial hR hC hK hpnt hin hex ht E hE)

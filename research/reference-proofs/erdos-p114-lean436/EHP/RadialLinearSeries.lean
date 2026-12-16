module

public import EHP.RadialLinearKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section

open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators

namespace EHP

/-- Integration of the exterior linear series is justified by one
integrable geometric majorant on the whole ray, not just on compact
subintervals. -/
theorem radialLinearSeries_integral (u : ℕ → ℂ) (f : ℝ → ℂ)
    (c x R B : ℝ) (hc : 0 < c) (hRc : c < R) (hx : x < 2)
    (hu : ∀ k, ‖u k‖ ≤ B)
    (hf : ContinuousOn f (Ioi R))
    (hseries : ∀ r ∈ Ioi R,
      HasSum (fun k => (radialLinearKernel c x k r : ℂ) * u k) (f r)) :
    IntegrableOn f (Ioi R) ∧
      (∫ r in Ioi R, f r) = (R^x : ℝ) *
        ∑' k : ℕ, (linearTailWeight ((c/R)^2) x k : ℂ) * u k := by
  have hR : 0 < R := hc.trans hRc
  have hB : 0 ≤ B := (norm_nonneg (u 0)).trans (hu 0)
  let q : ℝ := (c/R)^2
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q < 1 := pow_lt_one₀ (div_pos hc hR).le ((div_lt_one hR).mpr hRc) (by norm_num)
  let a : ℕ → ℝ → ℝ := fun k r => B*c^2*q^k*r^(x-3)
  let major : ℝ → ℝ := fun r => (B*c^2/(1-q))*r^(x-3)
  have hmajor : IntegrableOn major (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : x-3 < -1) hR).const_mul _
  have hsum (r : ℝ) : HasSum (fun k => a k r) (major r) := by
    convert! (hasSum_geometric_of_lt_one hq0 hq1).mul_left (B*c^2*r^(x-3)) using 1
    · ext k; dsimp only [a]; ring
    · dsimp only [major]; ring
  have hbound (k : ℕ) (r : ℝ) (hr : r ∈ Ioi R) :
      ‖(radialLinearKernel c x k r : ℂ)*u k‖ ≤ a k r := by
    have hr0 : 0 < r := hR.trans hr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (radialLinearKernel_nonneg c x k r (hR.trans hr).le)]
    calc
      _ ≤ (c^2*((c/R)^2)^k*r^(x-3))*B :=
        mul_le_mul (radialLinearKernel_le c x R r k hc.le hR hr.le) (hu k)
          (norm_nonneg _) (by positivity)
      _ = _ := by dsimp only [a, q]; ring
  have hi : IntegrableOn f (Ioi R) := by
    apply hmajor.mono' (hf.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (hseries r hr).norm_le_of_bounded (hsum r) (fun k => hbound k r hr)
  have hterms (k : ℕ) : IntegrableOn
      (fun r => (radialLinearKernel c x k r : ℂ)*u k) (Ioi R) :=
    ((radialLinearKernel_integral c x R k hR hx).1.ofReal).mul_const (u k)
  have hs := hasSum_integral_of_dominated_convergence a
    (fun k => (hterms k).aestronglyMeasurable)
    (fun k => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hbound k r hr)
    (Eventually.of_forall (fun r => (hsum r).summable))
    (by
      have he : (fun r => ∑' k, a k r) = major := funext (fun r => (hsum r).tsum_eq)
      rw [he]
      exact hmajor)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hseries r hr)
  have he (k : ℕ) : (∫ r in Ioi R, (radialLinearKernel c x k r : ℂ)*u k) =
      (R^x : ℝ) * ((linearTailWeight ((c/R)^2) x k : ℂ)*u k) := by
    rw [integral_mul_const, integral_complex_ofReal,
      (radialLinearKernel_integral c x R k hR hx).2, Complex.ofReal_mul]
    ring
  refine ⟨hi, ?_⟩
  rw [← hs.tsum_eq]
  simp only [he, tsum_mul_left]

end EHP

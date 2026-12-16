module

public import EHP.RadialRootLinear
public import EHP.RadialRootEnergy

@[expose] public section

noncomputable section

open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators

namespace EHP

/-- The signed excess of the complete root-average speed over the
power-map speed, summed over the two target rays. -/
def radialRootExcess (m : ℕ) [NeZero m] (H : ℂ → ℂ) (c x r : ℝ) : ℝ :=
  2*r^(x-1) *
    ((∑ ν : ZMod m, ‖H (((c/r)^x : ℝ) * ZMod.stdAddChar ν)‖^2)/(m : ℝ)-1)

theorem radialRootExcess_eq (m : ℕ) [NeZero m] (H : ℂ → ℂ) (c x r : ℝ) :
    radialRootExcess m H c x r =
      4*(radialRootLinear m H c x r).re + radialRootEnergy m H c x r := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have he (z : ℂ) : ‖z‖^2 = 2*z.re-1+‖z-1‖^2 := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero]
    ring
  have hs (z : ZMod m → ℂ) :
      (∑ ν, ‖z ν‖^2) = 2*(∑ ν, z ν).re-(m : ℝ)+∑ ν, ‖z ν-1‖^2 := by
    calc
      _ = ∑ ν, (2*(z ν).re-1+‖z ν-1‖^2) := Finset.sum_congr rfl (fun ν _ => he (z ν))
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, 
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      Finset.mul_sum, Complex.re_sum]
  unfold radialRootExcess radialRootLinear radialRootEnergy
  rw [hs]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re,
    one_re, ← Complex.ofReal_natCast, div_ofReal_re]
  field_simp
  ring

/-- Exact decomposition of the exterior integral into its linear
coefficient series and its nonnegative square remainder. -/
theorem radialRootExcess_integral (m : ℕ) (hm : 2 ≤ m) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0)
    (c x R E : ℝ) (hc : 0 < c) (hx : 0 < x) (hx2 : x < 2)
    (hmx : (m : ℝ)*x = 2) (hRc : c < R)
    (hu : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) H 0 / ((k+2).factorial : ℂ)‖ ^ 2))
    (hE : (∑' k : ℕ, ‖iteratedDeriv (k+2) H 0 /
      ((k+2).factorial : ℂ)‖ ^ 2) ≤ E) :
    IntegrableOn (radialRootExcess m H c x) (Ioi R) ∧
      (∫ r in Ioi R, radialRootExcess m H c x r) =
        4*(exteriorLinearTail m H c x R).re +
          ∫ r in Ioi R, radialRootEnergy m H c x r := by
  obtain ⟨hi, he⟩ := radialRootLinear_integral m hm H hHa hH0 c x R E hc hx hx2 hmx hRc hu hE
  obtain ⟨hj, _⟩ := radialRootEnergy_integral_bound m H hHa hH0 hH1 c x R E hc hx hmx hRc hu hE
  have hf : radialRootExcess m H c x =
      (fun r => 4*(radialRootLinear m H c x r).re + radialRootEnergy m H c x r) :=
    funext (radialRootExcess_eq m H c x)
  have hir : IntegrableOn (fun r => (radialRootLinear m H c x r).re) (Ioi R) := by
    simpa only [RCLike.re_eq_complex_re] using hi.re
  have hire : (∫ r in Ioi R, (radialRootLinear m H c x r).re) =
      (∫ r in Ioi R, radialRootLinear m H c x r).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re hi
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact (hir.const_mul 4).add hj
  · rw [hf, integral_add (hir.const_mul 4) hj, integral_const_mul, hire, he]

end EHP

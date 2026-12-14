import Conjectures.Goldbach.F8Direct.EMFinite

namespace F8Direct.EM10
open Finset Set Filter MeasureTheory
open AnalyticNumberTheory.AnalyticTools.Summation
open scoped Topology
noncomputable section

def boundarySum (l : ℕ) (s : ℂ) (a x : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 l, (-1 : ℝ)^j •
    (bernoulliKernel j x • powerDerivative s a (j-1) x)

def kernelDerivative (l : ℕ) (s : ℂ) (a x : ℝ) : ℂ :=
  bernoulliKernel l x • powerDerivative s a l x

theorem shifted_power_tendsto_zero {s : ℂ} (hs : 0 < s.re) (a : ℝ) (n : ℕ) :
    Tendsto (fun N : ℕ => (((N : ℝ)+a : ℝ) : ℂ)^(-s-n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hadd : Tendsto (fun N : ℕ => (N : ℝ)+a) atTop atTop :=
    tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop
  have hpos : 0 < s.re+(n : ℝ) := by positivity
  have hreal := (tendsto_rpow_neg_atTop hpos).comp hadd
  refine hreal.congr' ?_
  filter_upwards [hadd.eventually (eventually_gt_atTop 0)] with N hN
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hN]
  change ((N : ℝ)+a)^(-(s.re+(n : ℝ))) = ((N : ℝ)+a)^((-s-(n : ℂ)).re)
  apply congrArg (fun r : ℝ => ((N : ℝ)+a)^r)
  change -(s.re+(n : ℝ)) = -s.re-(n : ℝ)
  ring

theorem powerDerivative_tendsto_zero {s : ℂ} (hs : 0 < s.re) (a : ℝ) (n : ℕ) :
    Tendsto (fun N : ℕ => powerDerivative s a n N) atTop (𝓝 0) := by
  simpa only [powerDerivative, mul_zero] using
    (shifted_power_tendsto_zero hs a n).const_mul
      ((-1 : ℂ)^n * (ascPochhammer ℂ n).eval s)

theorem boundarySum_tendsto_zero {s : ℂ} (hs : 0 < s.re) (a : ℝ) (l : ℕ) :
    Tendsto (fun N : ℕ => boundarySum l s a N) atTop (𝓝 0) := by
  have hterm (j : ℕ) : Tendsto
      (fun N : ℕ => (-1 : ℝ)^j •
        (bernoulliKernel j N • powerDerivative s a (j-1) N)) atTop (𝓝 0) := by
    have hb (N : ℕ) : bernoulliKernel j (N : ℝ) =
        (bernoulli j : ℝ) / (j.factorial : ℝ) := by
      simpa only [Int.cast_natCast] using bernoulliKernel_intCast j (N : ℤ)
    simp_rw [hb]
    simpa only [smul_zero] using
      ((powerDerivative_tendsto_zero hs a (j-1)).const_smul
        ((bernoulli j : ℝ)/(j.factorial : ℝ))).const_smul ((-1 : ℝ)^j)
  have hsum (u : Finset ℕ) : Tendsto
      (fun N : ℕ => ∑ j ∈ u, (-1 : ℝ)^j •
        (bernoulliKernel j N • powerDerivative s a (j-1) N)) atTop (𝓝 0) := by
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (tendsto_const_nhds (x := (0 : ℂ)))
    | @insert j u hj ih =>
      simp only [Finset.sum_insert hj]
      simpa only [add_zero] using (hterm j).add ih
  exact hsum (Finset.Icc 1 l)

theorem kernelDerivative_integrable {s : ℂ} (hs : 0 < s.re) {a : ℝ}
    (ha : 0 ≤ a) {l M : ℕ} (hl : 2 ≤ l) (hM : 0 < M) :
    IntegrableOn (kernelDerivative l s a) (Ioi (M : ℝ)) := by
  obtain ⟨B, hB, hbound⟩ := bernoulliKernel_bounded l
  let C : ℂ := (-1 : ℂ)^l * (ascPochhammer ℂ l).eval s
  have hexp : -s.re-(l : ℝ) < -1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hdom := (integrableOn_Ioi_rpow_of_lt hexp
    (by exact_mod_cast hM : (0 : ℝ) < M)).const_mul (B*‖C‖)
  have hc : ContinuousOn (kernelDerivative l s a) (Ioi (M : ℝ)) := by
    apply (continuous_bernoulliKernel (by omega : l ≠ 1)).continuousOn.smul
    intro x hx
    exact (powerDerivative_hasDerivAt s a l (by
      have : (0 : ℝ) < M := by exact_mod_cast hM
      change (M : ℝ) < x at hx
      linarith)).continuousAt.continuousWithinAt
  refine hdom.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hx0 : 0 < x := lt_trans hMr hx
  have hxa : 0 < x+a := by linarith
  change ‖bernoulliKernel l x • (C*((x+a : ℝ) : ℂ)^(-s-l))‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxa]
  simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re]
  calc |bernoulliKernel l x| * (‖C‖*(x+a)^(-s.re-(l : ℝ)))
      ≤ B * (‖C‖*(x+a)^(-s.re-(l : ℝ))) :=
        mul_le_mul_of_nonneg_right (hbound x) (by positivity)
    _ ≤ B * (‖C‖*x^(-s.re-(l : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg C)
      exact Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
    _ = B*‖C‖*x^(-s.re-(l : ℝ)) := by ring

theorem kernelDerivative_integral_tendsto {s : ℂ} (hs : 0 < s.re) {a : ℝ}
    (ha : 0 ≤ a) {l M : ℕ} (hl : 2 ≤ l) (hM : 0 < M) :
    Tendsto (fun N : ℕ => ∫ x in (M : ℝ)..N, kernelDerivative l s a x) atTop
      (𝓝 (∫ x in Ioi (M : ℝ), kernelDerivative l s a x)) :=
  (intervalIntegral_tendsto_integral_Ioi M
    (kernelDerivative_integrable hs ha hl hM) tendsto_id).comp tendsto_natCast_atTop_atTop

end
end F8Direct.EM10

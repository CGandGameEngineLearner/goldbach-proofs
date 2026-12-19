import Conjectures.Goldbach.F8Direct.EMTailLimits

namespace F8Direct.EM10
open Finset Set Filter MeasureTheory
open AnalyticNumberTheory.AnalyticTools.Summation
open scoped Topology
noncomputable section

def tailCorrection (l : ℕ) (s : ℂ) (a : ℝ) (M : ℕ) : ℂ :=
  -boundarySum l s a M +
    (-1 : ℝ)^(l+1) • (∫ x in Set.Ioi (M : ℝ), kernelDerivative l s a x)

theorem boundarySum_sub (l : ℕ) (s : ℂ) (a x y : ℝ) :
    (∑ j ∈ Finset.Icc 1 l, (-1 : ℝ)^j •
      (bernoulliKernel j y • powerDerivative s a (j-1) y -
        bernoulliKernel j x • powerDerivative s a (j-1) x)) =
      boundarySum l s a y - boundarySum l s a x := by
  simp only [boundarySum, smul_sub, Finset.sum_sub_distrib]

theorem finite_correction_eq {l k M N : ℕ} (hl : 2 ≤ l) (hk : 2 ≤ k)
    (hMN : M ≤ N) (s : ℂ) (a : ℝ) (ha : 0 < (M : ℝ)+a) :
    boundarySum l s a N - boundarySum l s a M +
      (-1 : ℝ)^(l+1) • (∫ x in (M : ℝ)..N, kernelDerivative l s a x) =
    boundarySum k s a N - boundarySum k s a M +
      (-1 : ℝ)^(k+1) • (∫ x in (M : ℝ)..N, kernelDerivative k s a x) := by
  have hleft := complex_eulerMaclaurin hl hMN s a ha
  have hright := complex_eulerMaclaurin hk hMN s a ha
  rw [boundarySum_sub] at hleft hright
  dsimp only [kernelDerivative]
  linear_combination hright - hleft

theorem finite_correction_tendsto {s : ℂ} (hs : 0 < s.re) {a : ℝ}
    (ha : 0 ≤ a) {l M : ℕ} (hl : 2 ≤ l) (hM : 0 < M) :
    Tendsto (fun N : ℕ => boundarySum l s a N - boundarySum l s a M +
      (-1 : ℝ)^(l+1) • (∫ x in (M : ℝ)..N, kernelDerivative l s a x)) atTop
      (𝓝 (tailCorrection l s a M)) := by
  simpa only [tailCorrection, zero_sub] using
    ((boundarySum_tendsto_zero hs a l).sub_const (boundarySum l s a M)).add
      ((kernelDerivative_integral_tendsto hs ha hl hM).const_smul ((-1 : ℝ)^(l+1)))

theorem tailCorrection_eq {s : ℂ} (hs : 0 < s.re) {a : ℝ}
    (ha : 0 ≤ a) {l k M : ℕ} (hl : 2 ≤ l) (hk : 2 ≤ k) (hM : 0 < M) :
    tailCorrection l s a M = tailCorrection k s a M := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have he : (fun N : ℕ => boundarySum l s a N - boundarySum l s a M +
      (-1 : ℝ)^(l+1) • (∫ x in (M : ℝ)..N, kernelDerivative l s a x)) =ᶠ[atTop]
      (fun N : ℕ => boundarySum k s a N - boundarySum k s a M +
      (-1 : ℝ)^(k+1) • (∫ x in (M : ℝ)..N, kernelDerivative k s a x)) := by
    filter_upwards [eventually_ge_atTop M] with N hN
    exact finite_correction_eq hl hk hN s a (by linarith)
  exact tendsto_nhds_unique (finite_correction_tendsto hs ha hl hM)
    ((finite_correction_tendsto hs ha hk hM).congr' he.symm)

end
end F8Direct.EM10

import AnalyticNumberTheory.AnalyticTools.Summation.EulerMaclaurin
import Conjectures.Goldbach.F8Direct.EMPowerDerivatives

namespace F8Direct.EM10
open Finset Set MeasureTheory
open AnalyticNumberTheory.AnalyticTools.Summation
noncomputable section

theorem component_eulerMaclaurin {l M N : ℕ} (hl : 1 ≤ l) (hMN : M ≤ N)
    (s : ℂ) (a : ℝ) (ha : 0 < (M : ℝ)+a) (p : ℂ →L[ℝ] ℝ) :
    ∑ n ∈ Finset.Ioc M N, p ((((n : ℝ)+a : ℝ) : ℂ)^(-s)) =
      (∫ t in (M : ℝ)..N, p (((t+a : ℝ) : ℂ)^(-s))) +
        (∑ j ∈ Finset.Icc 1 l, (-1 : ℝ)^j *
          (bernoulliKernel j N * p (powerDerivative s a (j-1) N) -
            bernoulliKernel j M * p (powerDerivative s a (j-1) M))) +
        (-1 : ℝ)^(l+1) * (∫ t in (M : ℝ)..N,
          bernoulliKernel l t * p (powerDerivative s a l t)) := by
  have hpos : ∀ t ∈ Set.Icc (M : ℝ) N, 0 < t+a := by
    intro t ht
    linarith [ht.1]
  have h := euler_maclaurin_higher_order_Ioc hl hMN
    (fun j _ t ht => power_component_hasDerivAt s a p j (hpos t ht))
    ((power_component_continuousOn s a p l).mono (fun t ht => hpos t ht))
  rw [h]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [iteratedDeriv_power_component s a p (j-1) (hpos N ⟨by exact_mod_cast hMN, le_rfl⟩),
      iteratedDeriv_power_component s a p (j-1) ha]
  · congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by exact_mod_cast hMN)] at ht
    dsimp only
    rw [iteratedDeriv_power_component s a p l (hpos t ht)]

theorem complex_eulerMaclaurin {l M N : ℕ} (hl : 2 ≤ l) (hMN : M ≤ N)
    (s : ℂ) (a : ℝ) (ha : 0 < (M : ℝ)+a) :
    ∑ n ∈ Finset.Ioc M N, ((((n : ℝ)+a : ℝ) : ℂ)^(-s)) =
      (∫ t in (M : ℝ)..N, ((t+a : ℝ) : ℂ)^(-s)) +
        (∑ j ∈ Finset.Icc 1 l, (-1 : ℝ)^j •
          (bernoulliKernel j N • powerDerivative s a (j-1) N -
            bernoulliKernel j M • powerDerivative s a (j-1) M)) +
        (-1 : ℝ)^(l+1) • (∫ t in (M : ℝ)..N,
          bernoulliKernel l t • powerDerivative s a l t) := by
  have hmn : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hpos : ∀ t ∈ Set.uIcc (M : ℝ) N, 0 < t+a := by
    rw [Set.uIcc_of_le hmn]
    intro t ht
    linarith [ht.1]
  have hpow : IntervalIntegrable (fun t : ℝ => ((t+a : ℝ) : ℂ)^(-s)) volume M N :=
    (show ContinuousOn (fun t : ℝ => ((t+a : ℝ) : ℂ)^(-s)) (Set.uIcc (M : ℝ) N) from
      fun t ht => (shifted_power_hasDerivAt (hpos t ht) (-s)).continuousAt.continuousWithinAt).intervalIntegrable
  have hder : ContinuousOn (powerDerivative s a l) (Set.uIcc (M : ℝ) N) :=
    fun t ht => (powerDerivative_hasDerivAt s a l (hpos t ht)).continuousAt.continuousWithinAt
  have hrem : IntervalIntegrable
      (fun t : ℝ => bernoulliKernel l t • powerDerivative s a l t) volume M N :=
    ((continuous_bernoulliKernel (by omega : l ≠ 1)).continuousOn.smul hder).intervalIntegrable
  have hp (p : ℂ →L[ℝ] ℝ) :
      p (∑ n ∈ Finset.Ioc M N, ((((n : ℝ)+a : ℝ) : ℂ)^(-s))) =
        p ((∫ t in (M : ℝ)..N, ((t+a : ℝ) : ℂ)^(-s)) +
          (∑ j ∈ Finset.Icc 1 l, (-1 : ℝ)^j •
            (bernoulliKernel j N • powerDerivative s a (j-1) N -
              bernoulliKernel j M • powerDerivative s a (j-1) M)) +
          (-1 : ℝ)^(l+1) • (∫ t in (M : ℝ)..N,
            bernoulliKernel l t • powerDerivative s a l t)) := by
    simp only [map_sum, map_add, map_sub, map_smul]
    rw [← p.intervalIntegral_comp_comm hpow, ← p.intervalIntegral_comp_comm hrem]
    simpa only [map_smul, smul_eq_mul] using
      component_eulerMaclaurin (by omega) hMN s a ha p
  exact Complex.ext (hp Complex.reCLM) (hp Complex.imCLM)

end
end F8Direct.EM10

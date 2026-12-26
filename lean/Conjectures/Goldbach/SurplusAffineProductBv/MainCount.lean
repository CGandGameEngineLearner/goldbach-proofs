import Conjectures.Goldbach.SurplusAffineProductBv.CountUniform

noncomputable section
open Finset Filter
namespace SAPB
open PrimeScale

private lemma count_close {b W T ε t : ℝ} (he : 0 < ε) (ht : 0 < t)
    (ht' : t * (|b| + 1) ≤ ε / 6) (hw : |W - b| ≤ min (ε/2) 1)
    (hl : (1-3*t)*W ≤ T) (hu : T ≤ (1+t)*W) :
    |T-b| ≤ ε := by
  obtain ⟨hl',hu'⟩ := abs_le.mp (hw.trans (min_le_left _ _))
  have hw' := (abs_le.mp (hw.trans (min_le_right _ _))).2
  have htw := (mul_le_mul_of_nonneg_left (show W ≤ |b|+1 by linarith [le_abs_self b]) ht.le).trans ht'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem main_count {c ε : ℝ} (hc : 1/3 < c) (hc' : c < 1/2) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, |(∑ p ∈ R N c, ((Z N (bin N p)).card:ℝ)) * L N / N -
      Real.log (2*c/(1-c))| ≤ ε := by
  let b := Real.log (2*c/(1-c))
  let t := min 1 (ε/6/(|b|+1))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * (|b|+1) ≤ ε/6 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [count_weight hc hc' (by positivity : 0 < min (ε/2) 1),
    count_uniform hc' ht (min_le_left _ _)] with N hw hq
  apply count_close he ht ht' hw
  · rw [mul_sum, sum_mul, sum_div]
    exact sum_le_sum fun p hp => (hq p hp).1
  · rw [mul_sum, sum_mul, sum_div]
    exact sum_le_sum fun p hp => (hq p hp).2

end SAPB

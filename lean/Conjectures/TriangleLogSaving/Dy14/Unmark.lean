import Conjectures.TriangleLogSaving.Dy14.UnmarkCount
import Conjectures.TriangleLogSaving.Dy14.MarkPairs

/-! Removal of the divisor marks by averaging distinct prime windows. -/

namespace TriangleDensity

open KcSieveInterior

theorem unmark {f : ℕ → ℕ → ℝ}
    (hap : ∃ C : ℝ, 0 < C ∧ KcSieveInterior.ProgressionEstimate C)
    (hg : ∀ e : ℝ, 0 < e → e < 1 / 10 →
      ∀ᶠ N : ℕ in Filter.atTop, Dyadic N → AGood zeta e N bands)
    (hf : ∀ᶠ N : ℕ in Filter.atTop, Dyadic N → ∀ n : ℕ, |f N n| ≤ 1)
    (hm : MarkedSmall f) : SmallMean f :=
  Unmark.of_pairs hap hg hf hm same_pair_bound different_marks

end TriangleDensity

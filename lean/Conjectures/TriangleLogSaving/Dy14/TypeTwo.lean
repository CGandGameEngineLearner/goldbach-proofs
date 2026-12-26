import Conjectures.TriangleLogSaving.Dy14.TypeTwoBoxes
import Conjectures.Goldbach.KcOmegaTargetBetahat.WindowEta

/-!
The analytic input is KcOmegaBH.fixedK_window_for_theta from
Conjectures.Goldbach.KcOmegaTargetBetahat.WindowEta (Apache-2.0).
With 32 bands the exponent covers both partitions, normalization of the
second coefficient and the three logarithms in the conclusion.
-/

namespace TriangleDensity

open KcOmegaBH

set_option maxHeartbeats 1000000 in
theorem type_two {s e : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 4000)
    (he : 0 < e) (he' : e < 1 / 10) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in Filter.atTop, Dyadic N →
      ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) → lg N ^ 3 * ‖third s N (testWeight e N f)‖ ≤ t * (N : ℝ) := by
  have hk : 7 ≤ bands := by norm_num [bands]
  have hθ : (1 : ℝ) / 10 < gamma bands := by norm_num [gamma, bands]
  have hz : 1 - etaK bands (1 / 10) ≤ zeta := by norm_num [etaK, gapK, bands, zeta]
  let ρ := etaK bands (1 / 10)
  let E := ((1 - 2 * (1 / 10) - 2 * ρ) * (bands : ℝ) / 2 - ρ) + 2 * zeta - 4 * ρ
  have hw : TypeTwo.FixedKRoughWindowBoundEta (1 / 10) zeta ρ E 1 (1 / 10) bands :=
    (fixedK_window_for_theta hk (by norm_num) hθ hz (by norm_num [zeta])).2.1
  have ha : 6 < E / 2 + 0 / 2 - 1 / 10 - 1 := by
    norm_num [E, ρ, etaK, gapK, bands, zeta]
  exact TypeTwo.of_window hw ha hs hs' he he' ht

end TriangleDensity

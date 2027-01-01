import Conjectures.EdgePublic.FerroDisjointBlockDeficit.LowerProduct
import Conjectures.EdgePublic.FerroDisjointBlockDeficit.LowerJensen

noncomputable section
namespace FTOD.EndWindow
open Finset Last
open scoped Classical

variable {l : ℕ}

/-- Use the tilted measure on the full list of clock rings. A local register retains
the internal permutation until the first crossing. Its likelihood factor replaces
the internal clock law by the given signed expansion. -/
theorem window_lower {B G : Finset (X l)} {q N : ℕ} {C β t s a : ℝ}
    (P : Expansion B G q C N) (k : ℕ)
    (ht : 0 < t) (hb : t ≤ β/2) (hs : 0 ≤ s) (ha : 0 ≤ a)
    (hC : 0 ≤ C) (hsmall : s * envelope t C N ≤ 1/2)
    (hz : 0 < base l β a k) :
    0 < window B G β t q s ∧
    Real.log (base l β a k) - s * (∑ j, singleTerm P β t a k j) / base l β a k -
      2 * (s * envelope t C N)^2 * G.card ≤ Real.log (window B G β t q s) := by
  have hz' : 0 < ∑ x, Last.density P β t a k x := by
    rw [density_total P]
    exact hz
  have h := tilt_prod (Last.density P β t a k) (Last.density P β t 0 k)
    (pay P t) (density_nonneg P ht hb a k) (density_le P ht hb ha k)
    hz' hs hsmall (pay_bd P ht hC)
  simpa only [density_product P ht β s k, density_total P, density_single P ht,
    Fintype.card_coe] using h

end FTOD.EndWindow

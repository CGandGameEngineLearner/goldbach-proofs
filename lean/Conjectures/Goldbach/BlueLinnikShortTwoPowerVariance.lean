import Mathlib
import Conjectures.Goldbach.LinnikFiveUnconditional
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.Finish
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.Wheel
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.X03
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.V09
-- SPDX-License-Identifier: Apache-2.0

/- Prime-mass variance for two short binary shifts.

The equal and unequal residue estimates are adapted from the verified
proofs of quietsmile in the Apache-2.0 Goldbach repository
(commit c4e02a3780c8e4384a96b6199cc57c929628b6f9 for the unequal case,
commit c2bccb448e7789569ae89675e0cd08da77cf2cee for the equal case).
The original dependencies clash with LinnikFiveUnconditional. Here the
two arguments use a common set of previously verified progression
estimates from RedTeamBLinnikFiveShortFirstMoment. The numerical bounds
are checked again in this environment. The two estimates apply to
disjoint parts of the off-diagonal sum with the same factor 15/8.

The new fourth moment estimate, progression remainder and centering
give a variance bound of 1.958 times N. -/

theorem Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance : (by
  classical
  exact
    let w := fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0
    ∃ δ : ℝ, 0 < δ ∧ δ < 2 ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D₂ := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2:ℕ)^j)
      let A := fun m : ℕ => (∑ d ∈ D₂, w (m-d)) / (D₂.card:ℝ)
      (∑ m ∈ (Finset.Ico 1 N).filter Odd, (A m - 2)^2) ≤ (2-δ)*(N:ℝ)) := by
  exact Linnik2.Short.finish (fun {_} ho hs {_} he => Linnik2.Short.wheel_le ho hs he)
    Linnik2.Short.eq_cell Linnik2.Short.ne_cell

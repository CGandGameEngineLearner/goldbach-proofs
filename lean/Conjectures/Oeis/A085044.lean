import Mathlib
import Conjectures.Oeis.A085044.Assembly
import Conjectures.Oeis.A085044.Balance
import Conjectures.Oeis.A085044.Coordinates
import Conjectures.Oeis.A085044.Progressions

/- SPDX-License-Identifier: Apache-2.0
A085044. We obtain arbitrarily large solutions k by writing k = n * (t^2 - 1).
The overlapping words and the use of labels before sieving are inspired by
Qi-Yang Zheng, Divisor counts and distinct prime factors on consecutive
integers and linear forms, sections 3 to 7 (hexagonmath.org/pdf/2612.03710v1).
Two three-term progressions sharing their centre allow a parity choice.
The auxiliary modules prove the finite sieve and the estimates for both rounds. -/

namespace Winter

theorem construct (n : ℕ) (hn : 0 < n) : Reduction.firstStage n := by
  obtain ⟨A⟩ := seed_exists n
  obtain ⟨P⟩ := plan_from_seed A
  obtain ⟨F⟩ := frame_from_plan hn A P
  obtain ⟨H,hH,fund⟩ := fund_frame F
  refine ⟨F.z,F.B.card,H,hH,?_⟩
  intro label x y hx hy ho
  obtain ⟨G⟩ := fund label x y hx hy ho
  exact use_budget hn F G

theorem arbitrarily_large (n : ℕ) (hn : 0 < n) (b : ℕ) :
    ∃ k : ℕ, b < k ∧ (Nat.divisors n).card + (Nat.divisors k).card =
      (Nat.divisors (n + k)).card :=
  Pipeline.result XmasBounds.estimates_all construct n hn b
end Winter

theorem Conjectures.Oeis.A085044 : (∀ n : ℕ, n ≥ 1 → ∃ k : ℕ, k ≥ 1 ∧ (Nat.divisors n).card + (Nat.divisors k).card = (Nat.divisors (n + k)).card) := by
  exact fun n hn => Winter.arbitrarily_large n hn 0

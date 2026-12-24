import Mathlib
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.HeightSum

/- Apply the cyclic estimate proved by OpenAI in Beal's conjecture and primes
   of order three, via its verified port at Conjectures.Erdos.Oai14Beal. -/

namespace M25

open OAI.NumberTheory.Beal

theorem quintic_height {x y : ℤ} (hxy : |y| < |x|) (hc : IsCoprime x y)
    (hv : ∀ (p : ℕ) [Fact p.Prime], p ≠ 5 → 5 ∣ padicValInt p (form x y)) :
    Real.log |(x:ℝ)| < 180 :=
  Height.compare (Cyclic.global_of_spectral @Spectral.inequality Cyclic.localBridge) hxy hc hv

end M25

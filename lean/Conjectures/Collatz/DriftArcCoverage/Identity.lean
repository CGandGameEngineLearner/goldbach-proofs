import Conjectures.Collatz.DriftArcCoverage.Jump
import Conjectures.Collatz.DriftArcCoverage.Integral

namespace DAC
open Finset

theorem identity {S : Finset ℕ} (hs : Good S) (a : ℝ) :
    visits (odds S) a + read (odds S) a = (S.card:ℝ) - ((odds S).card:ℝ) :=
  telescope arc_formula hs a

end DAC

import Conjectures.Oeis.A256544Problem.LowR0
import Conjectures.Oeis.A256544Problem.LowR1
import Conjectures.Oeis.A256544Problem.LowR2
import Conjectures.Oeis.A256544Problem.LowR3
import Conjectures.Oeis.A256544Problem.LowR4
import Conjectures.Oeis.A256544Problem.LowR5
import Conjectures.Oeis.A256544Problem.LowR6
import Conjectures.Oeis.A256544Problem.LowR7
import Conjectures.Oeis.A256544Problem.LowR8
import Conjectures.Oeis.A256544Problem.Floor
import Conjectures.Oeis.A256544Problem.Arrange

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad
open Local

theorem smallMod {m n : ℕ} (hm : 0 < m) (hu : m<120) : Rep m n := by
  by_cases h : n<38*m
  · exact start hm h
  have a : Lows 1 120 :=
    (Lows.join (Lows.join (Lows.join lowR0 lowR1) (Lows.join lowR2 lowR3)) (Lows.join (Lows.join lowR4 lowR5) (Lows.join lowR6 (Lows.join lowR7 lowR8))))
  exact a.represent hm hu (by omega)

end Triad

end A256544ProblemProof

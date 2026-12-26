import Conjectures.Oeis.A153330Goal3.Strata.Batch5
import Conjectures.Oeis.A153330Goal3.Strata.Batch11
import Conjectures.Oeis.A153330Goal3.Strata.Batch17
import Conjectures.Oeis.A153330Goal3.Strata.Batch23
import Conjectures.Oeis.A153330Goal3.Strata.Batch29
import Conjectures.Oeis.A153330Goal3.Strata.Batch35
import Conjectures.Oeis.A153330Goal3.Strata.Batch41
import Conjectures.Oeis.A153330Goal3.Strata.Batch47
import Conjectures.Oeis.A153330Goal3.Strata.Batch53
import Conjectures.Oeis.A153330Goal3.Strata.Batch59
import Conjectures.Oeis.A153330Goal3.Strata.Batch65
import Mathlib.Tactic.IntervalCases

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Term
open Strata.Packed

theorem all_slopes (s : ℕ) (hs : 5 ≤ s) (hu : s ≤ 70) : portion s caps = true := by
  interval_cases s
  · exact slope5
  · exact slope6
  · exact slope7
  · exact slope8
  · exact slope9
  · exact slope10
  · exact slope11
  · exact slope12
  · exact slope13
  · exact slope14
  · exact slope15
  · exact slope16
  · exact slope17
  · exact slope18
  · exact slope19
  · exact slope20
  · exact slope21
  · exact slope22
  · exact slope23
  · exact slope24
  · exact slope25
  · exact slope26
  · exact slope27
  · exact slope28
  · exact slope29
  · exact slope30
  · exact slope31
  · exact slope32
  · exact slope33
  · exact slope34
  · exact slope35
  · exact slope36
  · exact slope37
  · exact slope38
  · exact slope39
  · exact slope40
  · exact slope41
  · exact slope42
  · exact slope43
  · exact slope44
  · exact slope45
  · exact slope46
  · exact slope47
  · exact slope48
  · exact slope49
  · exact slope50
  · exact slope51
  · exact slope52
  · exact slope53
  · exact slope54
  · exact slope55
  · exact slope56
  · exact slope57
  · exact slope58
  · exact slope59
  · exact slope60
  · exact slope61
  · exact slope62
  · exact slope63
  · exact slope64
  · exact slope65
  · exact slope66
  · exact slope67
  · exact slope68
  · exact slope69
  · exact slope70

end Strata.Term

end A153330Goal3Proof

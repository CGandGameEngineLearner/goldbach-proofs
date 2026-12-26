import Conjectures.Oeis.A153330Goal3.Middle.Base0
import Conjectures.Oeis.A153330Goal3.Middle.Base1
import Conjectures.Oeis.A153330Goal3.Middle.Base2
import Conjectures.Oeis.A153330Goal3.Middle.Base3
import Mathlib.Tactic.IntervalCases

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Mid

theorem zone_ok (j : ℕ) (hj : j < 32) : zone j := by
  interval_cases j
  · exact zone0.checked
  · exact zone1.checked
  · exact zone2.checked
  · exact zone3.checked
  · exact zone4.checked
  · exact zone5.checked
  · exact zone6.checked
  · exact zone7.checked
  · exact zone8.checked
  · exact zone9.checked
  · exact zone10.checked
  · exact zone11.checked
  · exact zone12.checked
  · exact zone13.checked
  · exact zone14.checked
  · exact zone15.checked
  · exact zone16.checked
  · exact zone17.checked
  · exact zone18.checked
  · exact zone19.checked
  · exact zone20.checked
  · exact zone21.checked
  · exact zone22.checked
  · exact zone23.checked
  · exact zone24.checked
  · exact zone25.checked
  · exact zone26.checked
  · exact zone27.checked
  · exact zone28.checked
  · exact zone29.checked
  · exact zone30.checked
  · exact zone31.checked

theorem row_ok (i : ℕ) (hi : i < 1024) : baseRow i = true := by
  have h := zone_ok (i/32) (by omega) ⟨i % 32,by omega⟩
  change baseRow (32*(i/32)+i % 32) = true at h
  rwa [show 32*(i/32)+i % 32=i by omega] at h
end Strata.Mid

end A153330Goal3Proof

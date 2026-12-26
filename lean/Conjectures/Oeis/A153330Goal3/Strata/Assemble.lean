import Conjectures.Oeis.A153330Goal3.Strata.Cover
import Conjectures.Oeis.A153330Goal3.Strata.AllSlopes
import Conjectures.Oeis.A153330Goal3.Middle.Reserve
import Conjectures.Oeis.A153330Goal3.Strata.Low
import Conjectures.Oeis.A153330Goal3.Strata.Hits

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata

theorem progressions : Drift.AP := Term.all_slopes

theorem bound (checked : Mid.inspect 21 ⟨0,0,0,0⟩ = true) : High := by
  intro n y xs e u seg hy hd hh
  obtain ⟨z,as,bs,k,v,m,w,hz,hxs,ha,sa,sb⟩ :=
    seg.cut Drift.M (hy.trans (by decide))
  subst xs
  have hu (j : ℕ) (hj : j ∈ as) : Drift.M < j ∧ j % 3 ≠ 0 :=
    ⟨ha j hj,(hh j (List.mem_append_left _ hj)).2⟩
  have hv (i : ℕ) (hi : i < m) :
      65536 < shortcutOrbit z i ∧ shortcutOrbit z i % 3 ≠ 0 :=
    hh _ (List.mem_append_right _ (segment_orbit_mem sb hi))
  have hh' := Drift.high_prefix progressions sa (List.nodup_append.mp hd).1 hu
  have hl := Mid.middle_prefix (k:=m) checked hz (fun i hi => (hv i hi).1)
    (fun i hi => (hv i hi).2)
  have he := seg.length_eq
  rw [List.length_append,sa.length_eq,sb.length_eq] at he
  rw [← he,oddRecipPrefix_add,segment_end_eq_orbit sa]
  exact (add_le_add hh' hl).trans (by norm_num)

theorem obtain_wide (checked : Mid.inspect 21 ⟨0,0,0,0⟩ = true) : Wide :=
  high_to_wide Floor.certified (bound checked)

end Strata

end A153330Goal3Proof

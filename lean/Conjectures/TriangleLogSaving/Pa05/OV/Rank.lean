import Conjectures.TriangleLogSaving.Pa05.OV.RankCode

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for the 181-row OV01 design with ten null relations. -/

namespace XFour.Digit
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem blockEq0 : ∀ t : Fin 46, total (0 + t.val) = target (0 + t.val) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem blockEq1 : ∀ t : Fin 45, total (46 + t.val) = target (46 + t.val) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem blockEq2 : ∀ t : Fin 45, total (91 + t.val) = target (91 + t.val) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem blockEq3 : ∀ t : Fin 45, total (136 + t.val) = target (136 + t.val) := by
  decide +kernel

theorem all (j : ℕ) (hj : j ∈ I) : total j = target j := by
  have hu : j < 181 := mem_range.mp hj
  by_cases h0 : j < 46
  · have h : total (0 + (j - 0)) = target (0 + (j - 0)) :=
      blockEq0 ⟨j - 0, by omega⟩
    rwa [show 0 + (j - 0) = j by omega] at h
  by_cases h1 : j < 91
  · have h : total (46 + (j - 46)) = target (46 + (j - 46)) :=
      blockEq1 ⟨j - 46, by omega⟩
    rwa [show 46 + (j - 46) = j by omega] at h
  by_cases h2 : j < 136
  · have h : total (91 + (j - 91)) = target (91 + (j - 91)) :=
      blockEq2 ⟨j - 91, by omega⟩
    rwa [show 91 + (j - 91) = j by omega] at h
  by_cases h3 : j < 181
  · have h : total (136 + (j - 136)) = target (136 + (j - 136)) :=
      blockEq3 ⟨j - 136, by omega⟩
    rwa [show 136 + (j - 136) = j by omega] at h
  omega

end XFour.Digit

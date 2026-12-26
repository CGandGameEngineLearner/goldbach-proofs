import Mathlib
import Conjectures.TriangleLogSaving.Os04.Gaps
import Conjectures.TriangleLogSaving.Os04.Witness

namespace F
open Finset
open scoped Classical
namespace GapSolve

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem all_samples : ∀ k ∈ List.range 12, every (word k) = true ∧ twice (word k) = true := by
  decide +kernel

end GapSolve

theorem sep_sample (k : ℕ) (hk : k < 12) (h : sample k ⊆ E) : sep (B ∪ sample k) := by
  obtain ⟨ha,hb⟩ := GapSolve.all_samples k (List.mem_range.mpr hk)
  exact GapSolve.works (R := word k) h (fun _ hj => mem_image_of_mem (showrow k) hj) ha hb

end F

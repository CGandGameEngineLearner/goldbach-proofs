import Conjectures.TriangleLogSaving.Pa04.ExceptionalCover
import Conjectures.TriangleLogSaving.Pa04.Modes

namespace PA4
open Finset

set_option maxRecDepth 12000 in
theorem exceptional : Module.finrank ℝ (fixed 2) ≤ 31 := by
  have hb : 2 ∈ range 42 := by decide
  have reps : ∀ s ∈ parts 2, ∃ d, exactOn s d ∧
      (s ∈ cores → rd (OU02.winner 2) d = 0) := by
    intro s hs
    obtain ⟨d,_,hd⟩ := parts_rep hb hs
    exact ⟨d,hd⟩
  obtain ⟨T,hT,h⟩ := Exceptional.cover (P := fun s d =>
    s ∈ cores → rd (OU02.winner 2) d = 0) reps
  exact (Submodule.finrank_mono (parts_le hb h)).trans hT

end PA4

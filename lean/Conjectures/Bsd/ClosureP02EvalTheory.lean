import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04b
import Conjectures.Bsd.ClosureP02EvalTheory.Rectangles

theorem Conjectures.Bsd.ClosureP02EvalTheory : (Conjectures.Bsd.SeedC04.EvalTheory) := by
  exact EvalReduction.Core.of_rectangles (fun v => EvalReduction.Core.rectangles v)

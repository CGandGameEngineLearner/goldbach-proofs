import Mathlib
import Conjectures.Bsd.ClosureUpperAssemblyBalletV5

noncomputable section

open Conjectures.Bsd.UpperAssemblyBalletV5.Pillars

theorem Conjectures.Bsd.UpperPasLongDiagBounds :
    Conjectures.Bsd.UpperAssemblyBalletV5.Pillars.PasLongDiagBounds := by
  refine ⟨?_, ?_, ?_⟩
  · intro Flag d sym tri a b c δ h1 h2
    linarith [tri a b c, h1, h2]
  · intro S Q Good Match h s hs
    exact h s hs
  · intro Slot Param Flag P s q r
    rw [← P.compose s q r]
    exact P.upper s q r

import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests

theorem Conjectures.Bsd.ClosureHwUntwistedFlipClear : (∀ (e : Conjectures.Bsd.SeedEc.Env), e.Untwisted → e.flip = Conjectures.Bsd.SeedTests.Window.clear) := by
  intro e h
  have hrad : e.rad = 1 := h
  funext p
  have hsq : IsSquare ((e.rad : ℤ) : ZMod p.val) := by
    rw [hrad]
    exact ⟨1, by simp⟩
  simp [Conjectures.Bsd.SeedEc.Base.flip,
    Conjectures.Bsd.SeedTests.Window.clear, hsq]

import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Cuts.Refutea63b9703b11a217a31427206.CohInst

theorem Conjectures.Cuts.Refutea63b9703b11a217a31427206 : ¬ (∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Strict] [W.Metric] [W.Dense], W.TiltCompat) := by
  exact Conjectures.Cuts.Refutea63b9703b11a217a31427206.Counterexample.refute_main

import Conjectures.Bsd.ClosureHwCelllongZero.Proof.Close33
import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests

theorem Conjectures.Bsd.ClosureHwCelllongZero : (∀ (e : Conjectures.Bsd.SeedEc.Env) (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip 0) := by
  exact ShortPhase.TileLift.cellLongZero33

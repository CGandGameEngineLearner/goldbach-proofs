import Mathlib
import Conjectures.Bsd.ClosureP15RfWeakV2
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

theorem Conjectures.Bsd.ClosureP15RfWeakTotal : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here] {F : W.C.Map V.C} [F.Total] {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z) {P : Conjectures.Bsd.SeedC04.GoodSet} {Y : W.C.RF} (h : Y.WeakRF P), (F.table Y).WeakRF P) := by
  exact @Conjectures.Bsd.ClosureP15RfWeakV2

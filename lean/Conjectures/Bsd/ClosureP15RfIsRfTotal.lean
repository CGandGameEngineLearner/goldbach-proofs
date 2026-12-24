import Mathlib
import Conjectures.Bsd.ClosureP15RfIsRfV2
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

theorem Conjectures.Bsd.ClosureP15RfIsRfTotal : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here] {F : W.C.Map V.C} [F.Total] {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z) {P : Conjectures.Bsd.SeedC04.GoodSet} {Y : W.C.RF} (h : Y.IsRF P), (F.table Y).IsRF P) := by
  exact @Conjectures.Bsd.ClosureP15RfIsRfV2

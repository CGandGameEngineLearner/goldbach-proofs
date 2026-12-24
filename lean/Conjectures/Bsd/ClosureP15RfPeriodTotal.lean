import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3
import Conjectures.Bsd.ClosureP15RfBaseTotal
import Conjectures.Bsd.ClosureP15RfLocalIso

theorem Conjectures.Bsd.ClosureP15RfPeriodTotal : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here] {F : W.C.Map V.C} [F.Total] {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z) {P : Conjectures.Bsd.SeedC04.GoodSet} {Y : W.C.RF} (h : Y.PeriodRF P), (F.table Y).PeriodRF P) := by
  intro W V _ _ F _ z H P Y h
  refine ⟨Conjectures.Bsd.ClosureP15RfBaseTotal H h.toBaseRF, ?_⟩
  intro B _ _ hp hq ne _ _ hu
  exact Conjectures.Bsd.ClosureP15RfLocalIso H (h.other B hp hq ne hu)

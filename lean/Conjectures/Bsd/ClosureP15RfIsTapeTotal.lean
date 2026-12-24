import Mathlib
import Conjectures.Bsd.ClosureP15RfIsTapeV2
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

theorem Conjectures.Bsd.ClosureP15RfIsTapeTotal : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here] {F : W.C.Map V.C} [F.Total] {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z) {P : Conjectures.Bsd.SeedC04.GoodSet} {X : W.C.Radial} (h : X.IsTape P), (F.table X).IsTape P) := by
  intro W V _ _ F _ z H P X h
  exact Conjectures.Bsd.ClosureP15RfIsTapeV2 H h

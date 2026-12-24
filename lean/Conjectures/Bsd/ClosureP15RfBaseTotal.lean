import Conjectures.Bsd.ClosureP15RfBaseV2

theorem Conjectures.Bsd.ClosureP15RfBaseTotal :
    ∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here]
      {F : W.C.Map V.C} [F.Total] {z : ℝ}
      (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z)
      {P : Conjectures.Bsd.SeedC04.GoodSet} {Y : W.C.RF}
      (h : Y.BaseRF P), (F.table Y).BaseRF P :=
  Conjectures.Bsd.ClosureP15RfBaseV2
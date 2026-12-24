import Conjectures.Bsd.ClosureP15RfSharpV2

theorem Conjectures.Bsd.ClosureP15RfSharpTotal :
    ∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here]
      {F : W.C.Map V.C} [F.Total] {z : ℝ}
      (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z)
      {P : Conjectures.Bsd.SeedC04.GoodSet} {Y : W.C.RF}
      (h : Y.SharpRF P), (F.table Y).SharpRF P :=
  Conjectures.Bsd.ClosureP15RfSharpV2
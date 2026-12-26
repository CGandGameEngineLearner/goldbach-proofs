import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347DiagActsAnchors :
    (∀ {T : Conjectures.Bsd.SeedC06.Tower} {C : Conjectures.Bsd.SeedC03.Sheet} [C.Linear Conjectures.Bsd.SeedC03.KB] (p s : Finset ℕ) (W : Conjectures.Bsd.SeedC04.WallRep C ℤ) (m : Conjectures.Bsd.SeedC06.MarkMap T C), (Conjectures.Bsd.LowerWaveEV1.DiagActs p s W m → W.MarkLaws (Conjectures.Bsd.SeedC04.WallDom.rat p) (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid m ∧ W.MarkLinear (Conjectures.Bsd.SeedC04.WallDom.rat p) m ∧ W.MarkCover (Conjectures.Bsd.SeedC04.WallDom.rat p) (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid m) ∧ ∀ {T' : Conjectures.Bsd.SeedEcTower.Tower} {C' : Conjectures.Bsd.SeedC03.Sheet} [C'.Linear Conjectures.Bsd.SeedC03.KB] [C'.Length] [C'.Tensor], Conjectures.Bsd.LowerWaveEV1.OriAnchors T' C' → ∀ c : Conjectures.Bsd.SeedC03.Color, ∃ (e f : Conjectures.Bsd.C06StageSig.Face) (Fp Gp : Conjectures.Bsd.TowerUnified.Pen T' C'), e.shape = ⟨Conjectures.Bsd.TowerUnified.ColorEquiv c, .M⟩ ∧ f.shape = ⟨Conjectures.Bsd.TowerUnified.ColorEquiv c, .M⟩ ∧ Disjoint e.supp f.supp ∧ Conjectures.Bsd.LowerWaveEV1.OriSingle e Fp ∧ (∀ Wm : Conjectures.Bsd.SeedC03.HMat ℕ, Gp.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ Wm) = Fp.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ Wm)) ∧ Conjectures.Bsd.LowerWaveEV1.oriGap e f Gp 1 = 0 ∧ (c = .M → 0 < Conjectures.Bsd.LowerWaveEV1.oriGap e f Gp ⟨0, 1, 0, 0⟩)) := by
  intro T C _ p s W m
  refine ⟨fun h => ⟨h.laws, h.linear, h.cover⟩, ?_⟩
  intro T' C' _ _ _ h c
  exact h c

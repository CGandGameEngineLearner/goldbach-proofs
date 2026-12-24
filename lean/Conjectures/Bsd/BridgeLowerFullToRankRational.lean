import Mathlib
import Conjectures.Bsd.ClosureBridgeLowerMega
import Conjectures.Bsd.ClosureLowShortBridge
import Conjectures.Bsd.BridgeLowerSpineToShort
import Conjectures.Bsd.BridgeLowerTrackToLowerRational

theorem Conjectures.Bsd.BridgeLowerFullToRankRational : (∀ [Conjectures.Bsd.SeedC03.Sheet.UPTheory] [Conjectures.Bsd.SeedC04.EvalTheory], Conjectures.Bsd.BridgeLowerMega.MegaEcMrpCoreBundle → Conjectures.Bsd.BridgeLowerMega.MegaC04C06Bundle → Conjectures.Bsd.BridgeLowerMega.C07C08LowerSupply → Conjectures.Bsd.BridgeLowerMega.C08SpineBundle → Conjectures.Bsd.BridgeLowerMega.MegaC09C10Bundle → Conjectures.Bsd.BridgeLowerMega.MegaC11C13Bundle → Conjectures.Bsd.BridgeLowerMega.MegaC14C15FullBundle → Conjectures.Bsd.BridgeLowerMega.CrossMegaLowerAdapters → Conjectures.Bsd.BridgeLowerMega.RankUpperRational → Conjectures.Bsd.BridgeLowerMega.RankLowerRational) := by
  intro _ _ foundations packet supply aux early middle last bridges upper
  have short := Conjectures.Bsd.BridgeLowerSpineToShort
    foundations packet supply aux early middle last bridges
  exact ShortLowerBridge.lower upper short

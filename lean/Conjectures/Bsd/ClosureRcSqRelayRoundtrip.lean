import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega

theorem Conjectures.Bsd.ClosureRcSqRelayRoundtrip : (∀ [Conjectures.Bsd.RcSqVfMega.SQ.Soundness] [Conjectures.Bsd.RcSqVfMega.SQ.Tight], Conjectures.Bsd.RcSqVfMega.SQ.RelayRoundtripAndPrizeBound) := by
  intro _ _ z k I inst q i j pd
  exact ⟨⟨pd.offsetCost.val, pd.offset_bound, pd.ineq⟩, pd.prize_bound⟩

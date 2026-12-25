import Mathlib
import Conjectures.Bsd.ClosureLowerMixFixV1
import Conjectures.Bsd.ClosureVmarkWallpencilBridge.Domains

theorem Conjectures.Bsd.LowerMixFixP461Steps : (Conjectures.Bsd.LowerMixFixV1.BlockPenSteps) := by
  constructor
  · intro S a b ha hb h q hq P base step
    exact Conjectures.Bsd.TowerUnified.Pen.smallWalk ha hb h hq base step
  · intro S a ha
    exact Conjectures.Bsd.TowerUnified.Pen.bound_diag ha

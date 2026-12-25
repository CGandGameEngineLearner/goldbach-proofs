import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ClC10Clone

theorem Conjectures.Bsd.SgCloneCompactV1 :
    Conjectures.Bsd.ShaStarGrowV1.SgCloneCompactProp := by
  intro S C d a b v h
  exact Conjectures.Bsd.SgCloneCompactV1.Clone.ready_clone h

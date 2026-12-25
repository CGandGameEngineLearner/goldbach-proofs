import Mathlib
import Conjectures.Bsd.ClosureUpperAssemblyBalletV5

open Conjectures.Bsd.UpperAssemblyBalletV5.Pillars

theorem Conjectures.Bsd.UpperPasPulseBeatPitch : (Conjectures.Bsd.UpperAssemblyBalletV5.Pillars.PasPulseBeatPitch) := by
  constructor
  · intro tick w j b hpos hw
    dsimp only
    constructor
    · exact div_pos hpos (hw (-j))
    constructor
    · have hwne : w (-j) ≠ 0 := ne_of_gt (hw (-j))
      field_simp [hwne]
    · intro s hs hgeo
      have h1 := hgeo (-(j+1))
      have hneg : -(j+1) + 1 = -j := by ring
      rw [hneg] at h1
      have hwne : w (-(j+1)) ≠ 0 := ne_of_gt (hw _)
      rw [h1]
      field_simp [hs, hwne]
  · intro C x v hC hv h
    exact h

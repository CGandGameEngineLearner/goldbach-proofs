import Mathlib
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferUnfreeze :
    (Conjectures.Bsd.LowerWaveEV1.TransferUnfreezeTheory) := by
  constructor
  intro T _ W _ _ _ _ _ _ P _ _ _ _ E K s B Y _ _ h
  choose q m hm using h
  exact ⟨q, m, hm⟩

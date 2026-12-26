import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert113124370143107 : (¬ IsSquare (11717477324574 : ZMod 113124370143107)) := by
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one (a := (11717477324574 : ℤ)) (b := 113124370143107)
  norm_num [jacobiSym]

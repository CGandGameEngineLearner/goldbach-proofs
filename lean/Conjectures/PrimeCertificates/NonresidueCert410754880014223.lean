import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert410754880014223 : (¬ IsSquare (277269072961618 : ZMod 410754880014223)) := by
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one (a := (277269072961618 : ℤ)) (b := 410754880014223)
  norm_num [jacobiSym]

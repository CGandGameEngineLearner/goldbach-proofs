import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert193894003284581 : ¬ IsSquare (33295448915367 : ZMod 193894003284581) := by
  have h : jacobiSym (33295448915367 : ℤ) 193894003284581 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

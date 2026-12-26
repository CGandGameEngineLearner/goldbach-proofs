import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert249195021343183 : ¬ IsSquare (46437124150394 : ZMod 249195021343183) := by
  have h : jacobiSym (46437124150394 : ℤ) 249195021343183 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

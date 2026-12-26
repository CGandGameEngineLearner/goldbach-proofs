import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert835596427999673 : ¬ IsSquare (156127641762396 : ZMod 835596427999673) := by
  have h : jacobiSym (156127641762396 : ℤ) 835596427999673 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

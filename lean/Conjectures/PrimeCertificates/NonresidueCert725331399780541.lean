import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert725331399780541 : ¬ IsSquare (591130814134364 : ZMod 725331399780541) := by
  have h : jacobiSym (591130814134364 : ℤ) 725331399780541 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

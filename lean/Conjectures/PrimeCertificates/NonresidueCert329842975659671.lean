import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert329842975659671 : ¬ IsSquare (213546114896432 : ZMod 329842975659671) := by
  have h : jacobiSym (213546114896432 : ℤ) 329842975659671 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert371406314377451 : ¬ IsSquare (69857620020257 : ZMod 371406314377451) := by
  have h : jacobiSym (69857620020257 : ℤ) 371406314377451 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

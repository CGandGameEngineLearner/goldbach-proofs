import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert222004504436431 : ¬ IsSquare (155593704486398 : ZMod 222004504436431) := by
  have h : jacobiSym (155593704486398 : ℤ) 222004504436431 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

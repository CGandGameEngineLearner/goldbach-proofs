import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert158644825581091 : ¬ IsSquare (89167491372153 : ZMod 158644825581091) := by
  have h : jacobiSym (89167491372153 : ℤ) 158644825581091 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

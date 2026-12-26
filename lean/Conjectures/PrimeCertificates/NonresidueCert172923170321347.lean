import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert172923170321347 : ¬ IsSquare (35385616377068 : ZMod 172923170321347) := by
  have h : jacobiSym (35385616377068 : ℤ) 172923170321347 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

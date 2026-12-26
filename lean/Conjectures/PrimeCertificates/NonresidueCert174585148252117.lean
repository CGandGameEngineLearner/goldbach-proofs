import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert174585148252117 : ¬ IsSquare (146748270336844 : ZMod 174585148252117) := by
  have h : jacobiSym (146748270336844 : ℤ) 174585148252117 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

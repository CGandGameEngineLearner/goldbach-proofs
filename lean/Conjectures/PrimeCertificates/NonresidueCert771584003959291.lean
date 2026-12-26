import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert771584003959291 : ¬ IsSquare (17983130491395 : ZMod 771584003959291) := by
  have h : jacobiSym (17983130491395 : ℤ) 771584003959291 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

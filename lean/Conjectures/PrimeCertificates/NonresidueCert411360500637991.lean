import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert411360500637991 : ¬ IsSquare (384713432583072 : ZMod 411360500637991) := by
  have h : jacobiSym (384713432583072 : ℤ) 411360500637991 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert564234049050421 : ¬ IsSquare (150767071688444 : ZMod 564234049050421) := by
  have h : jacobiSym (150767071688444 : ℤ) 564234049050421 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

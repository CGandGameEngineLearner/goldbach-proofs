import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert927933080624239 : ¬ IsSquare (111295125098398 : ZMod 927933080624239) := by
  have h : jacobiSym (111295125098398 : ℤ) 927933080624239 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

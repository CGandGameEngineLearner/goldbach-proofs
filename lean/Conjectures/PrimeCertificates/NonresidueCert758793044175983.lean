import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert758793044175983 : ¬ IsSquare (25340689151002 : ZMod 758793044175983) := by
  have h : jacobiSym (25340689151002 : ℤ) 758793044175983 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

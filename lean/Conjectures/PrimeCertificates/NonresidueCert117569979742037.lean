import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert117569979742037 : ¬ IsSquare (70706051125880 : ZMod 117569979742037) := by
  have h : jacobiSym (70706051125880 : ℤ) 117569979742037 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

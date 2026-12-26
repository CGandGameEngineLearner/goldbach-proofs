import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert167696770756561 : ¬ IsSquare (80496128489403 : ZMod 167696770756561) := by
  have h : jacobiSym (80496128489403 : ℤ) 167696770756561 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

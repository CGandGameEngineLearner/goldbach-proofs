import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert196386486138929 : ¬ IsSquare (135609839650245 : ZMod 196386486138929) := by
  have h : jacobiSym (135609839650245 : ℤ) 196386486138929 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

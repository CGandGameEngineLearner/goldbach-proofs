import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert475405785175361 : ¬ IsSquare (267128396625495 : ZMod 475405785175361) := by
  have h : jacobiSym (267128396625495 : ℤ) 475405785175361 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

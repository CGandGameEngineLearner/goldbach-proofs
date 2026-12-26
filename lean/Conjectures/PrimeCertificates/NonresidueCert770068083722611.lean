import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert770068083722611 : ¬ IsSquare (471161391649022 : ZMod 770068083722611) := by
  have h : jacobiSym (471161391649022 : ℤ) 770068083722611 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

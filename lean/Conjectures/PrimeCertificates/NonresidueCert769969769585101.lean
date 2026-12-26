import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert769969769585101 : ¬ IsSquare (294944567686001 : ZMod 769969769585101) := by
  have h : jacobiSym (294944567686001 : ℤ) 769969769585101 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

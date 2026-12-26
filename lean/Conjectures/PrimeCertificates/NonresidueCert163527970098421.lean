import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert163527970098421 : ¬ IsSquare (107772329483819 : ZMod 163527970098421) := by
  have h : jacobiSym (107772329483819 : ℤ) 163527970098421 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

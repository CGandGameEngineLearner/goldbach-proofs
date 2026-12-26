import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert210263947135799 : ¬ IsSquare (193929286692798 : ZMod 210263947135799) := by
  have h : jacobiSym (193929286692798 : ℤ) 210263947135799 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

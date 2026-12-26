import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert669140447007733 : ¬ IsSquare (284923512971404 : ZMod 669140447007733) := by
  have h : jacobiSym (284923512971404 : ℤ) 669140447007733 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

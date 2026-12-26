import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert663760699812839 : ¬ IsSquare (607139435987531 : ZMod 663760699812839) := by
  have h : jacobiSym (607139435987531 : ℤ) 663760699812839 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

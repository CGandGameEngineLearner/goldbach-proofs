import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert190418874954589 : ¬ IsSquare (84087468894196 : ZMod 190418874954589) := by
  have h : jacobiSym (84087468894196 : ℤ) 190418874954589 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert255401393571421 : ¬ IsSquare (154070456583409 : ZMod 255401393571421) := by
  have h : jacobiSym (154070456583409 : ℤ) 255401393571421 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

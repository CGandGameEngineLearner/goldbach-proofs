import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert578381266561771 : ¬ IsSquare (198536762608869 : ZMod 578381266561771) := by
  have h : jacobiSym (198536762608869 : ℤ) 578381266561771 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

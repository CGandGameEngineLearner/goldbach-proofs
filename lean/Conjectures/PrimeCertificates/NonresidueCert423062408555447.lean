import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert423062408555447 : ¬ IsSquare (255384766039921 : ZMod 423062408555447) := by
  have h : jacobiSym (255384766039921 : ℤ) 423062408555447 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

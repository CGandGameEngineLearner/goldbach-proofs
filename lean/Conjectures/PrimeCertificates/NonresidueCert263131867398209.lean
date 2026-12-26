import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert263131867398209 : ¬ IsSquare (16634869086173 : ZMod 263131867398209) := by
  have h : jacobiSym (16634869086173 : ℤ) 263131867398209 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

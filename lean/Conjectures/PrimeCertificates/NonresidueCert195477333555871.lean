import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert195477333555871 : ¬ IsSquare (119259785559626 : ZMod 195477333555871) := by
  have h : jacobiSym (119259785559626 : ℤ) 195477333555871 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert978793675398949 : ¬ IsSquare (816883338346023 : ZMod 978793675398949) := by
  have h : jacobiSym (816883338346023 : ℤ) 978793675398949 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert936372910701023 : ¬ IsSquare (611713076466165 : ZMod 936372910701023) := by
  have h : jacobiSym (611713076466165 : ℤ) 936372910701023 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

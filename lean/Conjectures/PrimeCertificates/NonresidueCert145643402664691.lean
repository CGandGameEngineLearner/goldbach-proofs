import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert145643402664691 : ¬ IsSquare (58348570237186 : ZMod 145643402664691) := by
  have h : jacobiSym (58348570237186 : ℤ) 145643402664691 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

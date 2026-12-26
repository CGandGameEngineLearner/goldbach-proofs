import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert789905569680443 : ¬ IsSquare (492894610136692 : ZMod 789905569680443) := by
  have h : jacobiSym (492894610136692 : ℤ) 789905569680443 = -1 := by norm_num
  exact_mod_cast ZMod.nonsquare_of_jacobiSym_eq_neg_one h

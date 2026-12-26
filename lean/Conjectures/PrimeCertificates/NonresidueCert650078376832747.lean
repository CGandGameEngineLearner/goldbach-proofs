import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert650078376832747 :
    ¬ IsSquare (344126209365071 : ZMod 650078376832747) := by
  have h : jacobiSym (344126209365071 : ℤ) 650078376832747 = -1 := by
    norm_num [jacobiSym]
  have h2 := ZMod.nonsquare_of_jacobiSym_eq_neg_one (a := (344126209365071 : ℤ))
    (b := 650078376832747) h
  simpa using h2

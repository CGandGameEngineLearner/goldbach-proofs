import Mathlib

theorem Conjectures.PrimeCertificates.NonresidueCert893950522551811 : (¬ IsSquare (100890205640117 : ZMod 893950522551811)) := by
  refine ZMod.nonsquare_of_jacobiSym_eq_neg_one (a := (100890205640117 : ℤ)) (b := 893950522551811) ?_
  norm_num

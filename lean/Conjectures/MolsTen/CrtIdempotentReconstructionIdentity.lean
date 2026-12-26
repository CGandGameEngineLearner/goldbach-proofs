import Mathlib

theorem Conjectures.MolsTen.CrtIdempotentReconstructionIdentity : ∀ (m n a b e1 e2 x : ℤ), e1 ≡ 1 [ZMOD m] → e2 ≡ 0 [ZMOD m] → e1 ≡ 0 [ZMOD n] → e2 ≡ 1 [ZMOD n] → x = a * e1 + b * e2 → x ≡ a [ZMOD m] ∧ x ≡ b [ZMOD n] := by
  intro m n a b e1 e2 x h1 h2 h3 h4 hx
  subst hx
  constructor
  · have h := (Int.ModEq.mul_left a h1).add (Int.ModEq.mul_left b h2)
    simpa using h
  · have h := (Int.ModEq.mul_left a h3).add (Int.ModEq.mul_left b h4)
    simpa using h

import Mathlib

theorem Conjectures.Goldbach.AlgfRealZsqrtTwoTpBinaryReNormMinmaxNormalization : (∀ z : Zsqrtd 2, 0 < z.re → 0 < z.norm → min z.re z.norm + max z.re z.norm = z.re + z.norm ∧ 0 < min z.re z.norm) := by
  intros; omega

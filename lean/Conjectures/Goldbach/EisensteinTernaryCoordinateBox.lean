import Mathlib

theorem Conjectures.Goldbach.EisensteinTernaryCoordinateBox : (∀ a b x1 y1 x2 y2 x3 y3 : ℤ,
  3 ≤ a → 3 ≤ b →
  0 < x1 → 0 < y1 → 0 < x2 → 0 < y2 → 0 < x3 → 0 < y3 →
  x1 + x2 + x3 = a → y1 + y2 + y3 = b →
  1 ≤ x1 ∧ x1 ≤ a - 2 ∧ 1 ≤ x2 ∧ x2 ≤ a - 2 ∧ 1 ≤ x3 ∧ x3 ≤ a - 2 ∧
  1 ≤ y1 ∧ y1 ≤ b - 2 ∧ 1 ≤ y2 ∧ y2 ≤ b - 2 ∧ 1 ≤ y3 ∧ y3 ≤ b - 2 ∧
  x1 + x2 ≤ a - 1 ∧ y1 + y2 ≤ b - 1) := by
  intro a b x1 y1 x2 y2 x3 y3 ha hb hx1 hy1 hx2 hy2 hx3 hy3 hxa hyb
  omega

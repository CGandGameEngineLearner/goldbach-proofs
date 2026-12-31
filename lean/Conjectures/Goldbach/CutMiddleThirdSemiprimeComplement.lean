import Mathlib

theorem Conjectures.Goldbach.CutMiddleThirdSemiprimeComplement : (∀ N m B u v u2 v2 : ℕ,
  6 ≤ N → Even N → N ≤ 3 * m → 3 * m ≤ 2 * N →
  B < u → u ≤ v → Nat.Prime u → Nat.Prime v → m = u * v →
  B < u2 → u2 ≤ v2 → Nat.Prime u2 → Nat.Prime v2 → N - m = u2 * v2 →
  N ≤ 3 * (N - m) ∧ 3 * (N - m) ≤ 2 * N ∧
  m < N ∧ N - m < N ∧ m + (N - m) = N ∧ 1 ≤ m ∧ 1 ≤ N - m ∧
  B < v ∧ B < v2 ∧ 2 ≤ u ∧ 2 ≤ v ∧ 2 ≤ u2 ∧ 2 ≤ v2) := by
  intro N m B u v u2 v2 hN _hEven h1 h2 hBu huv hu hv _hm hBu2 hu2v2 hu2 hv2 _hNm
  have g1 := hu.two_le
  have g2 := hv.two_le
  have g3 := hu2.two_le
  have g4 := hv2.two_le
  omega

import Mathlib

/-!
# Uniqueness of the prime summand of `n` that divides `n`, in `n = p + r * v`

If `n = p + r * v` with `p`, `r`, `v` prime, `r < v` and `r ∤ n`, then `p = v`:
`p ∣ n` forces `p ∣ r * v`, so `p = r` or `p = v`, and `p = r` would give
`n = r * (1 + v)`, contradicting `r ∤ n`. Hence `n = v * (1 + r)`.

Two such representations give `n = v * (1 + r) = v' * (1 + r')`. If `v ≠ v'`, then
`v ∣ 1 + r'` and `v' ∣ 1 + r`, while `r < v` and `r' < v'` give
`v ≤ 1 + r' < 1 + v' ≤ 1 + (1 + r) ≤ v + 1`, forcing `v' = v`, a contradiction.
-/

theorem Conjectures.Cuts.Taskb688ff562472faed7f30960a :
    ∀ (x1 x2 x3 x4 x5 x6 x7 : ℕ), Nat.Prime x2 → Nat.Prime x3 → Nat.Prime x4 → x3 < x4 →
      ¬x3 ∣ x1 → x1 = x2 + x3 * x4 → x2 ∣ x1 → Nat.Prime x5 → Nat.Prime x6 → Nat.Prime x7 →
      x6 < x7 → ¬x6 ∣ x1 → x1 = x5 + x6 * x7 → x5 ∣ x1 → x2 = x5 := by
  intro x1 x2 x3 x4 x5 x6 x7 h2 h3 h4 h34 hn3 hA hx2dvd h5 h6 h7 h67 hn6 hB hx5dvd
  -- `p ∣ n = p + r * v` forces `p ∣ r * v`
  have hdvd2 : x2 ∣ x3 * x4 := by
    have h : x2 ∣ x2 + x3 * x4 := hA ▸ hx2dvd
    have hsub : x2 ∣ (x2 + x3 * x4) - x2 :=
      Nat.dvd_sub h (dvd_refl x2)
    simpa using hsub
  -- hence `p = r` or `p = v`
  have hcase : x2 = x3 ∨ x2 = x4 := by
    rcases h2.dvd_mul.mp hdvd2 with h | h
    · exact Or.inl ((h3.dvd_iff_eq h2.ne_one).mp h).symm
    · exact Or.inr ((h4.dvd_iff_eq h2.ne_one).mp h).symm
  -- `p = r` is impossible: it would give `r ∣ n`
  have hne23 : x2 ≠ x3 := by
    intro heq
    apply hn3
    rw [hA, heq]
    exact dvd_add (dvd_refl x3) (dvd_mul_right x3 x4)
  have h24 : x2 = x4 := by
    rcases hcase with h | h
    · exact absurd h hne23
    · exact h
  -- the same argument for the second representation
  have hdvd5 : x5 ∣ x6 * x7 := by
    have h : x5 ∣ x5 + x6 * x7 := hB ▸ hx5dvd
    have hsub : x5 ∣ (x5 + x6 * x7) - x5 :=
      Nat.dvd_sub h (dvd_refl x5)
    simpa using hsub
  have hcase5 : x5 = x6 ∨ x5 = x7 := by
    rcases h5.dvd_mul.mp hdvd5 with h | h
    · exact Or.inl ((h6.dvd_iff_eq h5.ne_one).mp h).symm
    · exact Or.inr ((h7.dvd_iff_eq h5.ne_one).mp h).symm
  have hne56 : x5 ≠ x6 := by
    intro heq
    apply hn6
    rw [hB, heq]
    exact dvd_add (dvd_refl x6) (dvd_mul_right x6 x7)
  have h57 : x5 = x7 := by
    rcases hcase5 with h | h
    · exact absurd h hne56
    · exact h
  -- compare the two factorisations of `n`
  have h47 : x4 = x7 := by
    by_contra hne
    have hx4dvd : x4 ∣ x1 := h24 ▸ hx2dvd
    have hx7dvd : x7 ∣ x1 := h57 ▸ hx5dvd
    have hd4 : x4 ∣ 1 + x6 := by
      have hx1' : x1 = x7 * (1 + x6) := by
        rw [hB, h57]
        ring_nf
      have h : x4 ∣ x7 * (1 + x6) := by
        rw [hx1'] at hx4dvd
        exact hx4dvd
      rcases h4.dvd_mul.mp h with h' | h'
      · exact absurd ((h7.dvd_iff_eq h4.ne_one).mp h').symm hne
      · exact h'
    have hd7 : x7 ∣ 1 + x3 := by
      have hx1'' : x1 = x4 * (1 + x3) := by
        rw [hA, h24, mul_add, mul_one, mul_comm x3 x4]
      have h : x7 ∣ x4 * (1 + x3) := by
        rw [hx1''] at hx7dvd
        exact hx7dvd
      rcases h7.dvd_mul.mp h with h' | h'
      · exact absurd ((h4.dvd_iff_eq h7.ne_one).mp h') hne
      · exact h'
    have hle1 : x4 ≤ 1 + x6 := Nat.le_of_dvd (by omega) hd4
    have hle2 : x7 ≤ 1 + x3 := Nat.le_of_dvd (by omega) hd7
    omega
  omega

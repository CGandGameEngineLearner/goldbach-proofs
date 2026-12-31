import Mathlib

theorem Conjectures.Goldbach.LiLiuFilteredPlaneQuadraticPositivity : (∀ d₀ d₁ e b x y : ℝ,
  0 < d₀ → e ^ 2 < d₀ * d₁ → x ^ 2 + y ^ 2 = 1 →
  0 < d₁ ∧ 0 < d₀ * d₁ - e ^ 2 ∧
  0 < d₀ * x ^ 2 + 2 * e * x * y + d₁ * y ^ 2 ∧
  b < (d₀ + b) * x ^ 2 + 2 * e * x * y + (d₁ + b) * y ^ 2 ∧
  (∀ z w : ℝ, z ^ 2 + w ^ 2 = 1 →
    0 < d₀ * z ^ 2 + 2 * e * z * w + d₁ * w ^ 2)) := by
  intro d₀ d₁ e b x y hd0 hdet hxy
  have hdet' : 0 < d₀ * d₁ - e ^ 2 := by linarith
  have hd01 : 0 < d₀ * d₁ := lt_of_le_of_lt (sq_nonneg e) hdet
  have hd1 : 0 < d₁ := (mul_pos_iff_of_pos_left hd0).mp hd01
  have hquad : ∀ z w : ℝ, z ^ 2 + w ^ 2 = 1 →
      0 < d₀ * z ^ 2 + 2 * e * z * w + d₁ * w ^ 2 := by
    intro z w hzw
    by_cases hw : w = 0
    · subst hw
      have hz : z ^ 2 = 1 := by simpa using hzw
      simpa [hz] using hd0
    · have hkey : d₀ * (d₀ * z ^ 2 + 2 * e * z * w + d₁ * w ^ 2)
          = (d₀ * z + e * w) ^ 2 + (d₀ * d₁ - e ^ 2) * w ^ 2 := by ring
      have hpos : 0 < (d₀ * z + e * w) ^ 2 + (d₀ * d₁ - e ^ 2) * w ^ 2 := by
        have h1 : 0 ≤ (d₀ * z + e * w) ^ 2 := sq_nonneg _
        have h2 : 0 < (d₀ * d₁ - e ^ 2) * w ^ 2 :=
          mul_pos hdet' (sq_pos_of_ne_zero hw)
        linarith
      rw [← hkey] at hpos
      exact (mul_pos_iff_of_pos_left hd0).mp hpos
  have hxy' := hquad x y hxy
  refine ⟨hd1, hdet', hxy', ?_, hquad⟩
  have hshift : (d₀ + b) * x ^ 2 + 2 * e * x * y + (d₁ + b) * y ^ 2
      = (d₀ * x ^ 2 + 2 * e * x * y + d₁ * y ^ 2) + b := by
    have : b * (x ^ 2 + y ^ 2) = b := by rw [hxy]; ring
    linarith [this]
  rw [hshift]
  linarith

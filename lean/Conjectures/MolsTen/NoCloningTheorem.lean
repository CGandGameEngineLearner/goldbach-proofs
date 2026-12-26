import Mathlib

theorem Conjectures.MolsTen.NoCloningTheorem : ∀ T : (ℂ × ℂ) → (ℂ × ℂ × ℂ × ℂ), (∀ x y : ℂ × ℂ, T (x + y) = T x + T y) → (∀ (c : ℂ) (x : ℂ × ℂ), T (c • x) = c • T x) → ¬ ∀ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 → T (a, b) = (a * a, a * b, b * a, b * b) := by
  intro T hadd hsmul hclone
  have h1 := hclone 1 0 (by simp)
  have h2 := hclone 0 1 (by simp)
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hs
  have hs2 : s * s = 1 / 2 := by
    rw [hs]
    push_cast
    rw [← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hnorm : Complex.normSq s + Complex.normSq s = 1 := by
    have h : Complex.normSq s = 1 / 2 := by
      rw [hs]
      simp [Complex.normSq_ofReal]
    rw [h]; norm_num
  have h3 := hclone s s hnorm
  have hdecomp : (s, s) = s • (1, 0) + s • (0, 1) := by
    ext <;> simp
  rw [hdecomp, hadd, hsmul, hsmul, h1, h2] at h3
  have hcoord := congrArg (fun p : ℂ × ℂ × ℂ × ℂ => p.2.1) h3
  simp at hcoord
  have hsne : s ≠ 0 := by
    rw [hs]
    simp
  exact hsne hcoord

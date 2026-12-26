import Mathlib

theorem Conjectures.Goldbach.SurplusAffineMarkedProduct : (by
  classical
  exact
    ∀ (s : Finset ℕ) (h : ℕ → ℝ), s.card ≤ 2 →
      let z := fun r => 1 - (h r:ℂ)/2 + Complex.I*(h r:ℂ)/2
      1 + ∑ r ∈ s, h r = 3 - 2 * (∏ r ∈ s, z r).re) := by
  intro s h hs z
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with ha | ha | ha
  · rw [Finset.card_eq_zero.mp ha]
    norm_num
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp ha
    norm_num [z, Complex.div_re, Complex.div_im] <;> ring
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp ha
    norm_num [z, hab, Complex.div_re, Complex.div_im] <;> ring

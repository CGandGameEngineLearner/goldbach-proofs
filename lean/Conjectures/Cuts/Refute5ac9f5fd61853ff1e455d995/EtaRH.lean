module
public import Mathlib

public section
namespace BH01

theorem rh_of_character_zeros
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) :
    RiemannHypothesis := by
  intro s hz hn _
  have hp : 0 < s.re := by
    by_contra! hc
    exact hn ((riemannZeta_eq_zero_iff_of_re_nonpos hc).mp hz)
  have hl : s.re < 1 := by
    by_contra! hc
    exact riemannZeta_ne_zero_of_one_le_re hc hz
  apply h 1 (1 : DirichletCharacter ℂ 1) s hp hl
  rwa [DirichletCharacter.LFunction_modOne_eq]

end BH01

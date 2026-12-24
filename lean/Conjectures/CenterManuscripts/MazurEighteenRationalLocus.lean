import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D86

theorem Conjectures.CenterManuscripts.MazurEighteenRationalLocus : (by
  classical
  exact ∀ x y : ℚ, y^2 = x^6 - 4*x^5 + 10*x^4 - 10*x^3 + 5*x^2 - 2*x + 1 → x = 0 ∨ x = 1) := by
  intro x y h
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  by_contra hx1
  exact MazurTorsion.XOneEighteenDescent.no_noncuspidal_point x y hx hx1 h

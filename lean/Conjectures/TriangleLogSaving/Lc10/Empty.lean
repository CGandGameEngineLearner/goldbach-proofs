import Mathlib
import Conjectures.TriangleLogSaving.Lc10.Core
import Conjectures.TriangleLogSaving.Lc10.Witness

namespace LCTen

theorem vacant : ∅ ∈ B := by
  have hl : Nat.Coprime (prodY 7898 * X 7898 1) core := by decide +kernel
  have hc := core_ok hl
  have hx : Nat.Coprime (prodX 7898) low := by decide +kernel
  have hj : 7898 ∈ A := col_of_ok (j := 7898) (by decide +kernel) (dvd_refl _) (dvd_mul_right _ _) hx hc
  exact empty_of_prime (x := X 7898 1) (row_of_col (j := 7898) (i := 1) hj (by decide : 1 < 3))
    (prime_of_cover (r := X 7898 1) (by decide) (by decide) (dvd_mul_left _ _) hc)

end LCTen

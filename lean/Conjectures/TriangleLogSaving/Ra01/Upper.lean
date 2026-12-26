import Conjectures.TriangleLogSaving.Ra01.Row0
import Conjectures.TriangleLogSaving.Ra01.Row1
import Conjectures.TriangleLogSaving.Ra01.Row2
import Conjectures.TriangleLogSaving.Ra01.Row3
import Conjectures.TriangleLogSaving.Ra01.Counts

namespace RAOne
open Ra05Bridge

lemma combine_upper {a b c d A B C D x y z w den : ℕ}
    (ha : a * den ≤ x * A) (hb : b * den ≤ y * B)
    (hc : c * den ≤ z * C) (hd : d * den ≤ w * D)
    (hdn : 0 < den ^ 4) (hnum : 10 ^ 20 * (x * y * z * w) ≤ den ^ 4) :
    10 ^ 20 * (a * b * c * d) ≤ A * B * C * D := by
  apply Nat.le_of_mul_le_mul_right _ hdn
  calc
    _ = 10 ^ 20 * (a * den * (b * den) * (c * den) * (d * den)) := by ring
    _ ≤ 10 ^ 20 * (x * A * (y * B) * (z * C) * (w * D)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd)
    _ = A * B * C * D * (10 ^ 20 * (x * y * z * w)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hnum

theorem upper :
    10 ^ 20 * (count48 G0 * count43 G1 * count43 G2 * count37 G3) ≤ total :=
  combine_upper upper0 upper1 upper2 upper3 (by decide) (by decide)

end RAOne

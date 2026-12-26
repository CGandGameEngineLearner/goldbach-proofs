import Conjectures.TriangleLogSaving.Ra01.Assemble
import Conjectures.TriangleLogSaving.Ra01.Log0
import Conjectures.TriangleLogSaving.Ra01.Log1
import Conjectures.TriangleLogSaving.Ra01.Log2
import Conjectures.TriangleLogSaving.Ra01.Log3
import Conjectures.TriangleLogSaving.Ra01.Counts

namespace RAOne
open Ra05Graph Ra05Bridge Ra05Data LB Table

private lemma lift48 (G : Fin 48 → Fin 48 → Bool) (b : ℕ)
    (h : ∀ hp : 3 * 16 ≤ 48, (48:ℕ).factorial ≤ b * (canonGoodPerms G 16 hp).card) :
    (48:ℕ).factorial ≤ b * count48 G := by
  unfold count48
  apply h

lemma lower0 : (48:ℕ).factorial ≤ divisor0 * count48 G0 := by
  apply lift48
  exact Rule.certify gMasks0 (⟨6, by decide⟩ : Fin 48) (order (s:=0) (k:=16) (m:=32) (by decide))
    rule0 (by decide) (by decide) (by decide +kernel) cert0.1 cert0.2.1
    tableOuter0 tableInner0 calc0 positive0 exp0 ratio0 board0

private lemma lift43 (G : Fin 43 → Fin 43 → Bool) (b : ℕ)
    (h : ∀ hp : 3 * 8 ≤ 43, (43:ℕ).factorial ≤ b * (canonGoodPerms G 8 hp).card) :
    (43:ℕ).factorial ≤ b * count43 G := by
  unfold count43
  apply h

lemma lower1 : (43:ℕ).factorial ≤ divisor1 * count43 G1 := by
  apply lift43
  exact Rule.certify gMasks1 (⟨29, by decide⟩ : Fin 43) (order (s:=19) (k:=8) (m:=35) (by decide))
    rule1 (by decide) (by decide) (by decide +kernel) cert1.1 cert1.2.1
    tableOuter1 tableInner1 calc1 positive1 exp1 ratio1 board1

lemma lower2 : (43:ℕ).factorial ≤ divisor2 * count43 G2 := by
  apply lift43
  exact Rule.certify gMasks2 (⟨39, by decide⟩ : Fin 43) (order (s:=19) (k:=8) (m:=35) (by decide))
    rule2 (by decide) (by decide) (by decide +kernel) cert2.1 cert2.2.1
    tableOuter2 tableInner2 calc2 positive2 exp2 ratio2 board2

private lemma lift37 (G : Fin 37 → Fin 37 → Bool) (b : ℕ)
    (h : ∀ hp : 3 * 8 ≤ 37, (37:ℕ).factorial ≤ b * (canonGoodPerms G 8 hp).card) :
    (37:ℕ).factorial ≤ b * count37 G := by
  unfold count37
  apply h

lemma lower3 : (37:ℕ).factorial ≤ divisor3 * count37 G3 := by
  apply lift37
  exact Rule.certify gMasks3 (⟨11, by decide⟩ : Fin 37) (order (s:=13) (k:=8) (m:=29) (by decide))
    rule3 (by decide) (by decide) (by decide +kernel) cert3.1 cert3.2.1
    tableOuter3 tableInner3 calc3 positive3 exp3 ratio3 board3

lemma combine_lower {a b c d A B C D u v w z : ℕ}
    (ha : A ≤ u*a) (hb : B ≤ v*b) (hc : C ≤ w*c) (hd : D ≤ z*d)
    (h : u*v*w*z ≤ 10^30) :
    A*B*C*D ≤ 10^30 * (a*b*c*d) := by
  calc
    _ ≤ u*a*(v*b)*(w*c)*(z*d) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd
    _ = u*v*w*z * (a*b*c*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

theorem lower :
    total ≤ 10 ^ 30 * (count48 G0 * count43 G1 * count43 G2 * count37 G3) :=
  combine_lower lower0 lower1 lower2 lower3 (by decide +kernel)

end RAOne

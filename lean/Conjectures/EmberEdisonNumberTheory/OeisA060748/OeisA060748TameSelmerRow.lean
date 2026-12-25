import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! The row of the A060748 Selmer matrix contributed by one tame prime. -/

namespace OEIS.A060748

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Away from the column of the chosen uniformizer, the entries are the
characters of the generator units. The remaining entry uses the total
valuation and the character of the unit part of `m`. -/
def tameSelmerRow {I : Type*} [DecidableEq I] (i : I) (e μ : ZMod 3)
    (χ : I → ZMod 3) (j : I) : ZMod 3 :=
  if j = i then -(μ / e) else χ j

/-- The matrix row tests the exponent-weighted character of the unit part of
a product of global generators. -/
theorem tameSelmerRow_eval_eq_zero_iff {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) {e : ZMod 3} (he : e ≠ 0) (μ : ZMod 3) (χ x : I → ZMod 3) :
    (∑ j, tameSelmerRow i e μ χ j * x j) = 0 ↔
      e * (∑ j ∈ Finset.univ.erase i, χ j * x j) = μ * x i := by
  have hsum :
      (∑ j ∈ Finset.univ.erase i, tameSelmerRow i e μ χ j * x j) =
        ∑ j ∈ Finset.univ.erase i, χ j * x j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [tameSelmerRow, ite_eq_right (Finset.mem_erase.mp hj).1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hsum]
  have hii : tameSelmerRow i e μ χ i = -(μ / e) := by simp [tameSelmerRow]
  rw [hii, neg_mul, ← sub_eq_add_neg]
  rw [sub_eq_zero, div_mul_eq_mul_div, eq_div_iff he, mul_comm _ e]

end OEIS.A060748

#print axioms OEIS.A060748.tameSelmerRow_eval_eq_zero_iff

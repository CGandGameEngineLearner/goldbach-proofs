import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Defs

/-! A rank bound from checked row combinations and the size of the descent quotient. -/

namespace OEIS.A060748

variable {R J P F : Type*} [CommRing R] [Fintype J] [Fintype P] [Fintype F]

private theorem combinedRows_vanish (A : J → P ⊕ F → R) (combine : P → J → R)
    (x : P ⊕ F → R) (hx : ∀ j, (∑ i, A j i * x i) = 0) (p : P) :
    (∑ i, (∑ j, combine p j * A j i) * x i) = 0 := by
  calc
    _ = ∑ i, ∑ j, combine p j * (A j i * x i) := by
      simp_rw [Finset.sum_mul, mul_assoc]
    _ = ∑ j, combine p j * ∑ i, A j i * x i := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = 0 := by simp [hx]

/-- If checked row combinations give the identity on the pivot columns,
the free coordinates determine any exponent vector satisfying the rows. -/
theorem exponent_eq_of_free_coordinates [DecidableEq P]
    (A : J → P ⊕ F → R) (combine : P → J → R)
    (hpivot : ∀ p i, (∑ j, combine p j * A j (Sum.inl i)) = if i = p then 1 else 0)
    {x y : P ⊕ F → R} (hx : ∀ j, (∑ i, A j i * x i) = 0)
    (hy : ∀ j, (∑ i, A j i * y i) = 0)
    (hfree : ∀ i, x (Sum.inr i) = y (Sum.inr i)) : x = y := by
  have pivotEquation (z : P ⊕ F → R) (hz : ∀ j, (∑ i, A j i * z i) = 0) (p : P) :
      z (Sum.inl p) + ∑ i, (∑ j, combine p j * A j (Sum.inr i)) * z (Sum.inr i) = 0 := by
    have h := combinedRows_vanish A combine z hz p
    rw [Fintype.sum_sum_type] at h
    simpa only [hpivot, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] using h
  funext i
  cases i with
  | inl p =>
    have hx' := pivotEquation x hx p
    simp only [hfree] at hx'
    exact add_right_cancel (hx'.trans (pivotEquation y hy p).symm)
  | inr f => exact hfree f

/-- An injective descent encoding and a left inverse on the pivot columns
certify that `r + 1` plus the number of pivots is at most the number of columns. -/
theorem rank_succ_add_pivots_le_of_row_certificate [DecidableEq P] [Fintype R]
    (hR : 1 < Fintype.card R) (A : J → P ⊕ F → R) (combine : P → J → R)
    (hpivot : ∀ p i, (∑ j, combine p j * A j (Sum.inl i)) = if i = p then 1 else 0)
    {Q : Type*} [Fintype Q] {r : ℕ} (hQ : Fintype.card R ^ (r + 1) ≤ Fintype.card Q)
    (encode : Q → P ⊕ F → R) (hencode : Function.Injective encode)
    (hrows : ∀ q j, (∑ i, A j i * encode q i) = 0) :
    r + 1 + Fintype.card P ≤ Fintype.card (P ⊕ F) := by
  classical
  let freeCoordinates (q : Q) (i : F) := encode q (Sum.inr i)
  have hinj : Function.Injective freeCoordinates := by
    intro q q' h
    exact hencode (exponent_eq_of_free_coordinates A combine hpivot (hrows q) (hrows q')
      (congrFun h))
  have hcard := Fintype.card_le_of_injective freeCoordinates hinj
  rw [Fintype.card_fun] at hcard
  have hfree := (Nat.pow_le_pow_iff_right hR).mp (hQ.trans hcard)
  rw [Fintype.card_sum]
  omega

/-- The certificate bound over the three-element ring used by the descent. -/
theorem rank_succ_add_pivots_le_of_selmer_rows [DecidableEq P]
    (A : J → P ⊕ F → ZMod 3) (combine : P → J → ZMod 3)
    (hpivot : ∀ p i, (∑ j, combine p j * A j (Sum.inl i)) = if i = p then 1 else 0)
    {Q : Type*} [Fintype Q] {r : ℕ} (hQ : 3 ^ (r + 1) ≤ Fintype.card Q)
    (encode : Q → P ⊕ F → ZMod 3) (hencode : Function.Injective encode)
    (hrows : ∀ q j, (∑ i, A j i * encode q i) = 0) :
    r + 1 + Fintype.card P ≤ Fintype.card (P ⊕ F) := by
  have hQ' : Fintype.card (ZMod 3) ^ (r + 1) ≤ Fintype.card Q := by
    simpa only [ZMod.card] using hQ
  exact rank_succ_add_pivots_le_of_row_certificate (by simp) A combine hpivot
    hQ' encode hencode hrows

end OEIS.A060748

#print axioms OEIS.A060748.rank_succ_add_pivots_le_of_selmer_rows

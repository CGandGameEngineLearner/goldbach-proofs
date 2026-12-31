import Mathlib
import Conjectures.TriangleLogSaving.Lc10.Pool
import Conjectures.TriangleLogSaving.Lc10.Wheel

namespace LCTen

open Finset

/-- One record either excludes the column or describes its three rows.
The bottom three bits indicate rows to be included in the primality product.
A nonzero quotient above them replaces the final bit by a singleton witness. -/
def leafOK (j c : ℕ) : Bool :=
  if c < 40000 then
    let p := c / 8
    if p = 0 then true else decide (p ∈ pool ∧ p ∣ X j 2 ∧ D < X j 2 / p)
  else if c < 900000 then
    let p := (c - 40000) / 3
    let i := (c - 40000) % 3
    decide (2 ≤ p ∧ p ≤ 262144 ∧ p ∣ N - X j i)
  else if c < 1000000 then decide (j = 251648409 ∨ j = 1548486489 ∨ j = 2756768949)
  else decide (3400249653 ≤ j)

private def debt (w : ℕ) : ℕ := if w % 2 = 1 then 0 else 1
private def factorRow (x w : ℕ) : ℕ := if w % 2 = 1 then x else 1

def leafCost (c : ℕ) : ℕ :=
  if c < 40000 then debt c + debt (c/2) + (if c/8 = 0 then debt (c/4) else 0)
  else 0

def leafProd (j c : ℕ) : ℕ :=
  if c < 40000 then
    factorRow (X j 0) c * factorRow (X j 1) (c/2) *
      (if c/8 = 0 then factorRow (X j 2) (c/4) else 1)
  else 1

private theorem price_bit {j i w M : ℕ} (hj : j ∈ A) (hi : i < 3)
    (hd : factorRow (X j i) w ∣ M) (hc : Nat.Coprime M (cover 18 0)) :
    price (X j i) ≤ debt w := by
  unfold debt
  by_cases h : w % 2 = 1
  · rw [if_pos h]
    rw [factorRow, if_pos h] at hd
    have hx : X j i ∈ R := row_of_col (j := j) (i := i) hj hi
    have hu : N ≤ 4 * X j i ∧ 2 * X j i < N := by
      unfold A at hj
      rw [unwrap] at hj
      have hcol := (mem_filter.mp hj).2 (X j i) (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)
      exact ⟨hcol.1, hcol.2.1⟩
    unfold N at hu
    exact (price_prime hx (prime_of_cover (r := X j i) (by omega) (by omega) hd hc)).le
  · rw [if_neg h]
    exact price_le _

private theorem noSquare {j r : ℕ} (hj : j ∈ A) (he : X j 0 = r^2) : False := by
  unfold A at hj
  rw [unwrap] at hj
  have hn := ((mem_filter.mp hj).2 (X j 0)
    (mem_image.mpr ⟨0, mem_range.mpr (by decide), rfl⟩)).2.2.2.2
  rw [he, Nat.sqrt_eq'] at hn
  exact hn rfl

theorem leaf_bound {j c M : ℕ} (hok : leafOK j c = true) (hd : leafProd j c ∣ M)
    (hc : Nat.Coprime M (cover 18 0)) : bill j ≤ leafCost c := by
  by_cases hj : j ∈ A
  · rw [bill, if_pos hj]
    by_cases hsmall : c < 40000
    · rw [leafProd, if_pos hsmall] at hd
      rw [leafCost, if_pos hsmall]
      have h01 := (dvd_mul_right _ _).trans hd
      have h₂ := (dvd_mul_left _ _).trans hd
      refine Nat.add_le_add (Nat.add_le_add
        (price_bit hj (by decide : 0 < 3) ((dvd_mul_right _ _).trans h01) hc)
        (price_bit hj (by decide : 1 < 3) ((dvd_mul_left _ _).trans h01) hc)) ?_
      by_cases hp : c/8 = 0
      · rw [if_pos hp] at h₂ ⊢
        exact price_bit hj (by decide) h₂ hc
      · simp only [leafOK, if_pos hsmall, if_neg hp, decide_eq_true_eq] at hok
        rw [if_neg hp]
        exact (price_rare (x := X j 2) (p := c/8) (row_of_col (j := j) (i := 2) hj (by decide : 2 < 3)) hok.1 hok.2.1 hok.2.2).le
    · by_cases hmid : c < 900000
      · simp only [leafOK, if_neg hsmall, if_pos hmid, decide_eq_true_eq] at hok
        exact (right_avoid hj (Nat.mod_lt _ (by decide : 0 < 3)) hok.1 hok.2.1 hok.2.2).elim
      · by_cases hs : c < 1000000
        · simp only [leafOK, if_neg hsmall, if_neg hmid, if_pos hs, decide_eq_true_eq] at hok
          exfalso
          rcases hok with rfl | rfl | rfl
          · exact noSquare (r := 145777) hj (by decide)
          · exact noSquare (r := 154417) hj (by decide)
          · exact noSquare (r := 162053) hj (by decide)
        · simp only [leafOK, if_neg hsmall, if_neg hmid, if_neg hs, decide_eq_true_eq] at hok
          exact ((col_limit hj).not_ge hok).elim
  · rw [bill, if_neg hj]
    exact Nat.zero_le _

end LCTen

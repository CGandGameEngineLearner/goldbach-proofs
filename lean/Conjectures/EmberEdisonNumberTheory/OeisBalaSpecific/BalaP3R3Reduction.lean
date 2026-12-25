import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Oeis.Bala

open scoped BigOperators

/-! The algebraic reduction of the three Apéry combinations to the
four level-to-level congruences called Hypothesis Q. -/

private theorem cubicProduct {R : Type*} [CommRing R] (b c t : R)
    (hsq : t ^ 2 = 0) (hlin : t * (3 * c - b) = 0) :
    (b + 15 * t) ^ 3 * (c - 15 * t) = b ^ 3 * c := by
  have hc : (b + 15 * t) ^ 3 = b ^ 3 + 45 * b ^ 2 * t := by
    linear_combination (675 * b + 3375 * t) * hsq
  rw [hc]
  linear_combination (15 * b ^ 2) * hlin - (675 * b ^ 2) * hsq

private theorem fifthSeventhProduct {R : Type*} [CommRing R] (b c t : R)
    (hsq : t ^ 2 = 0) (hlin : t * (5 * c - b) = 0) :
    (b + 42 * t) ^ 5 * (c - 6 * t) ^ 7 = b ^ 5 * c ^ 7 := by
  have hfifth (x y : R) (hy : y ^ 2 = 0) : (x + y) ^ 5 = x ^ 5 + 5 * x ^ 4 * y := by
    linear_combination (10 * x ^ 3 + 10 * x ^ 2 * y + 5 * x * y ^ 2 + y ^ 3) * hy
  have hseventh (x y : R) (hy : y ^ 2 = 0) : (x + y) ^ 7 = x ^ 7 + 7 * x ^ 6 * y := by
    linear_combination
      (21 * x ^ 5 + 35 * x ^ 4 * y + 35 * x ^ 3 * y ^ 2 + 21 * x ^ 2 * y ^ 3 +
        7 * x * y ^ 4 + y ^ 5) * hy
  have hy₁ : (42 * t) ^ 2 = 0 := by rw [mul_pow, hsq, mul_zero]
  have hy₂ : (-6 * t) ^ 2 = 0 := by rw [mul_pow, hsq, mul_zero]
  rw [sub_eq_add_neg, ← neg_mul, hfifth b _ hy₁, hseventh c _ hy₂]
  linear_combination (42 * b ^ 4 * c ^ 6) * hlin - (8820 * b ^ 4 * c ^ 6) * hsq

/-- Transfer the four Apéry congruences to the three combinations.
The first conclusion is for twice the averaged sequence. -/
theorem apery_perturbation_modEq {m : ℕ} {b₀ c₀ d₀ e₀ b₁ c₁ d₁ e₁ t : ℤ}
    (hb : b₁ ≡ b₀ + 15 * t [ZMOD (m : ℤ)])
    (hc : c₁ ≡ c₀ - 15 * t [ZMOD (m : ℤ)])
    (hd : d₁ ≡ d₀ + 42 * t [ZMOD (m : ℤ)])
    (he : e₁ ≡ e₀ - 6 * t [ZMOD (m : ℤ)])
    (hsq : (m : ℤ) ∣ t ^ 2)
    (hbc : (m : ℤ) ∣ t * (3 * c₀ - b₀))
    (hde : (m : ℤ) ∣ t * (5 * e₀ - d₀)) :
    (b₁ + c₁ ≡ b₀ + c₀ [ZMOD (m : ℤ)]) ∧
      (b₁ ^ 3 * c₁ ≡ b₀ ^ 3 * c₀ [ZMOD (m : ℤ)]) ∧
      (d₁ ^ 5 * e₁ ^ 7 ≡ d₀ ^ 5 * e₀ ^ 7 [ZMOD (m : ℤ)]) := by
  have hSum : (b₀ + 15 * t) + (c₀ - 15 * t) = b₀ + c₀ := by ring
  have hZero (x : ℤ) (h : (m : ℤ) ∣ x) : (x : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd x m).2 h
  have ht := hZero _ hsq
  have h₃ := hZero _ hbc
  have h₅ := hZero _ hde
  push_cast at ht h₃ h₅
  refine ⟨by simpa only [hSum] using hb.add hc, ?_, ?_⟩
  · refine ((hb.pow 3).mul hc).trans ((ZMod.intCast_eq_intCast_iff _ _ m).1 ?_)
    push_cast
    exact cubicProduct _ _ _ ht h₃
  · refine ((hd.pow 5).mul (he.pow 7)).trans ((ZMod.intCast_eq_intCast_iff _ _ m).1 ?_)
    push_cast
    exact fifthSeventhProduct _ _ _ ht h₅

/-- The Apéry sequence A005258. -/
def aperyA005258 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) ^ 2 * ((n + k).choose k : ℤ)

/-- The Apéry sequence A005259. -/
def aperyA005259 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) ^ 2 * ((n + k).choose k : ℤ) ^ 2

/-- The power-modulus form of the reduction. The two divisibility conditions on
the previous level follow from the classical congruences modulo `p ^ 3`.
The first conclusion concerns twice A352655, the others A357506 and A357507. -/
theorem apery_p3r3_from_hypothesisQ {p r : ℕ} (hr : 2 ≤ r) (t : ℤ)
    (ht : (p : ℤ) ^ (3 * r) ∣ t) :
    let n := p ^ r
    let n₀ := p ^ (r - 1)
    let m := (p : ℤ) ^ (3 * r + 3)
    (aperyA005258 n ≡ aperyA005258 n₀ + 15 * t [ZMOD m]) →
    (aperyA005258 (n - 1) ≡ aperyA005258 (n₀ - 1) - 15 * t [ZMOD m]) →
    (aperyA005259 n ≡ aperyA005259 n₀ + 42 * t [ZMOD m]) →
    (aperyA005259 (n - 1) ≡ aperyA005259 (n₀ - 1) - 6 * t [ZMOD m]) →
    (p : ℤ) ^ 3 ∣ 3 * aperyA005258 (n₀ - 1) - aperyA005258 n₀ →
    (p : ℤ) ^ 3 ∣ 5 * aperyA005259 (n₀ - 1) - aperyA005259 n₀ →
    (aperyA005258 n + aperyA005258 (n - 1) ≡
      aperyA005258 n₀ + aperyA005258 (n₀ - 1) [ZMOD m]) ∧
    (aperyA005258 n ^ 3 * aperyA005258 (n - 1) ≡
      aperyA005258 n₀ ^ 3 * aperyA005258 (n₀ - 1) [ZMOD m]) ∧
    (aperyA005259 n ^ 5 * aperyA005259 (n - 1) ^ 7 ≡
      aperyA005259 n₀ ^ 5 * aperyA005259 (n₀ - 1) ^ 7 [ZMOD m]) := by
  dsimp only
  intro hb hc hd he hbc hde
  have hs : (p : ℤ) ^ (3 * r + 3) ∣ t ^ 2 :=
    (pow_dvd_pow _ (by omega : 3 * r + 3 ≤ (3 * r) * 2)).trans
      (by simpa only [pow_mul] using pow_dvd_pow_of_dvd ht 2)
  have hbc' := mul_dvd_mul ht hbc
  have hde' := mul_dvd_mul ht hde
  rw [← pow_add] at hbc' hde'
  rw [← Nat.cast_pow] at hb hc hd he hs hbc' hde' ⊢
  exact apery_perturbation_modEq hb hc hd he hs hbc' hde'

end Oeis.Bala


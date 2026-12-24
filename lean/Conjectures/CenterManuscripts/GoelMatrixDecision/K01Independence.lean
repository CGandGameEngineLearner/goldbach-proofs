import Conjectures.CenterManuscripts.GoelMatrixDecision.K00Torsion

/-
SPDX-License-Identifier: Apache-2.0
Orbit intersection using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace OrbitMeet

open Module
open scoped Classical

def sepCost (τ : GrowthScale) (t : ℕ) : ℕ :=
  2 ^ τ (t + 14) * (4 * τ t ^ 4 + τ (t + 5) ^ τ t * (1 + τ t * τ t))

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]
  {τ : GrowthScale} {t n H : ℕ} {a b : ι → K}

theorem grouped_zero (degree : finrank ℚ K ≤ τ t)
    (discr : Real.log |(NumberField.discr K : ℝ)| ≤ 4 * finrank ℚ K ^ 4 * (H + 1))
    (card : Fintype.card ι ≤ τ.dim t)
    (ha : ∀ i, absLogHeight₁ (a i) ≤ H) (hb : ∀ i, b i ≠ 0)
    (large : sepCost τ t * (H + 1) ≤ n)
    (vanish : ∑ i, a i * b i ^ n = 0) (i : ι) :
    ∑ j with IsOfFinOrder (b j / b i), a j * b j ^ n = 0 := by
  classical
  apply group_relation (by positivity) ha hb vanish _ i
  intro κ _ c d hcard hc hd nd eq
  by_contra ne
  have cap : Fintype.card ι ≤ τ t := GrowthScale.le_size_of_le_dim card le_rfl
  let A := (4 * (τ t : ℝ) ^ 4 + (τ (t + 5) : ℝ) ^ τ t * (1 + (τ t : ℝ) * τ t)) * (H + 1)
  have discr' : Real.log |(NumberField.discr K : ℝ)| ≤ A := by
    refine discr.trans ?_
    unfold A
    gcongr
    exact (show 4 * (finrank ℚ K : ℝ) ^ 4 ≤ 4 * (τ t : ℝ) ^ 4 by gcongr).trans
      (le_add_of_nonneg_right (by positivity))
  have large' : (2 : ℝ) ^ τ (t + 14) * A ≤ n := by
    dsimp only [A]
    rw [← mul_assoc]
    unfold sepCost at large
    exact_mod_cast large
  refine PowerSum.dotProduct_pow_ne_zero degree discr' large' (hcard.trans card) hd nd ne ?_ eq
  have hc' : affineAbsLogHeight c ≤ (τ t : ℝ) * (τ t * (H + 1)) :=
    affineAbsLogHeight_le_mul (hcard.trans cap) fun j ↦ (hc j).trans (by gcongr)
  have hpow : (τ (t + 5) : ℝ) ^ Fintype.card κ ≤ (τ (t + 5) : ℝ) ^ τ t :=
    pow_le_pow_right₀ (τ.one_le_cast _) (hcard.trans cap)
  have hc'' : 1 + absLogHeight c ≤ (1 + (τ t : ℝ) * τ t) * (H + 1) := by
    grw [absLogHeight_le_affineAbsLogHeight, hc']
    rw [add_mul, one_mul, mul_assoc]
    gcongr
    simp
  calc
    _ ≤ (τ (t + 5) : ℝ) ^ τ t * ((1 + (τ t : ℝ) * τ t) * (H + 1)) :=
      mul_le_mul hpow hc'' (add_nonneg zero_le_one (absLogHeight_nonneg _)) (by positivity)
    _ ≤ A := by
      unfold A
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

omit [NumberField K] in
theorem signed_factor {x : K} (hx : x ≠ 0) {m k p : ℕ} {r : ℤ}
    (h : (m : ℤ) = (k : ℤ) * p + r) :
    x ^ r * (x ^ p) ^ k = x ^ m := by
  rw [← pow_mul, Nat.mul_comm, ← zpow_natCast, ← zpow_natCast x m, ← zpow_add₀ hx,
    h, Nat.cast_mul, add_comm]

theorem powers_grouped {u p : ι → ℕ} {r : ι → ℤ} {g N : ℕ}
    (degree : finrank ℚ K ≤ τ t)
    (discr : Real.log |(NumberField.discr K : ℝ)| ≤ 4 * finrank ℚ K ^ 4 * (g * (N + 1) + 1))
    (card : Fintype.card ι ≤ τ.dim t)
    (ha : ∀ i, absLogHeight₁ (a i) ≤ g * (N + 1))
    (hh : ∀ i, absLogHeight₁ (b i) ≤ g) (hb : ∀ i, b i ≠ 0)
    (hu : ∀ i, (u i : ℤ) = (n : ℤ) * p i + r i)
    (hr : ∀ i, (r i).natAbs ≤ N)
    (large : sepCost τ t * (2 * g * (N + 1) + 1) ≤ n)
    (vanish : ∑ i, a i * b i ^ u i = 0) (i : ι) :
    ∑ j with IsOfFinOrder (b j ^ p j / b i ^ p i), a j * b j ^ u j = 0 := by
  let c j := a j * b j ^ r j
  let d j := b j ^ p j
  have prod (j) : c j * d j ^ n = a j * b j ^ u j := by
    rw [show c j = _ from rfl, mul_assoc, signed_factor (hb j) (hu j)]
  have hc (j) : absLogHeight₁ (c j) ≤ ((2 * g * (N + 1) : ℕ) : ℝ) := by
    refine (absLogHeight₁_mul_le ..).trans ?_
    rw [absLogHeight₁_zpow]
    push_cast
    have sm : |(r j : ℝ)| ≤ N + 1 := by
      have hz : |r j| ≤ (N : ℤ) + 1 := by have := hr j; rw [abs_le]; constructor <;> omega
      exact_mod_cast hz
    have := mul_le_mul sm (hh j) (absLogHeight₁_nonneg _) (by positivity)
    nlinarith [ha j]
  have dc : Real.log |(NumberField.discr K : ℝ)| ≤
      4 * finrank ℚ K ^ 4 * (((2 * g * (N + 1) : ℕ) : ℝ) + 1) := by
    refine discr.trans ?_
    push_cast
    gcongr
    linarith
  have zero : ∑ j, c j * d j ^ n = 0 := by simpa only [prod] using vanish
  simpa only [prod] using grouped_zero (b := d) degree dc card hc (fun j ↦ pow_ne_zero _ (hb j))
    large zero i
end OrbitMeet

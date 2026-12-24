import Conjectures.CenterManuscripts.GoelMatrixDecision.K06PolyGrowth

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

open Size Module IntermediateField

variable {E : Type} [Field E] {x y : E} {p q n m T D B : ℕ}

theorem infinite_match (hy : y ≠ 0) (inf : ¬IsOfFinOrder x) (hp : p ≠ 0)
    (rel : IsOfFinOrder (y ^ q / x ^ p)) : ¬ IsOfFinOrder y := by
  intro h
  obtain ⟨k, hk, eq⟩ := rel.exists_pow_eq_one
  rw [div_pow] at eq
  have same : (y ^ q) ^ k = (x ^ p) ^ k := by
    by_cases h' : (x ^ p) ^ k = 0
    · simp [h'] at eq
    exact (div_eq_one_iff_eq h').1 eq
  exact inf (((same ▸ (h.pow (n := q)).pow (n := k) :
    IsOfFinOrder ((x ^ p) ^ k)).of_pow hk.ne').of_pow hp)

theorem factor_relation (hx : x ≠ 0) (hy : y ≠ 0) :
    y ^ ((q : ℤ) * n - (m : ℤ) * p) = (y ^ q / x ^ p) ^ n * (x ^ n / y ^ m) ^ p := by
  rw [zpow_sub₀ hy, ← Nat.cast_mul, ← Nat.cast_mul, zpow_natCast, zpow_natCast,
    div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    mul_comm n p, div_mul_div_cancel₀ (pow_ne_zero _ hx)]

theorem offset_field [NumberField E] (hx : x ≠ 0) (hy : y ≠ 0) (inf : ¬ IsOfFinOrder y)
    (rel : IsOfFinOrder (y ^ q / x ^ p)) (degree : finrank ℚ E ≤ D) (pb : p ≤ B)
    (bound : absLogHeight₁ (x ^ n / y ^ m) ≤ T) :
    ((q : ℤ) * n - (m : ℤ) * p).natAbs ≤ 2 ^ 16 * D ^ 3 * (B * T) := by
  let l := (q : ℤ) * n - (m : ℤ) * p
  have h : |(l : ℝ)| * absLogHeight₁ y ≤ (B : ℝ) * T := by
    rw [← absLogHeight₁_zpow]
    unfold l
    rw [factor_relation hx hy]
    refine (absLogHeight₁_mul_le ..).trans ?_
    rw [height_of_torsion rel.pow, zero_add, absLogHeight₁_pow]
    exact mul_le_mul (by exact_mod_cast pb) bound (absLogHeight₁_nonneg _) (by positivity)
  have h' := calc |(l : ℝ)|
    _ ≤ |(l : ℝ)| * (2 ^ 16 * finrank ℚ E ^ 3 * absLogHeight₁ y) :=
      le_mul_of_one_le_right (abs_nonneg _) (one_le_mul_absLogHeight₁ hy inf)
    _ = 2 ^ 16 * finrank ℚ E ^ 3 * (|(l : ℝ)| * absLogHeight₁ y) := by ring
    _ ≤ 2 ^ 16 * (D : ℝ) ^ 3 * (B * T) := by
      exact mul_le_mul (by gcongr) h (mul_nonneg (abs_nonneg _) (absLogHeight₁_nonneg _))
        (by positivity)
  have h'' : (l.natAbs : ℝ) ≤ 2 ^ 16 * (D : ℝ) ^ 3 * (B * T) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h'
  change l.natAbs ≤ _
  exact_mod_cast h''

def offsetCap (τ : GrowthScale) (t B : ℕ) := 2 ^ 16 * τ (t+1) ^ 3 * (B * (2 * τ t))

theorem offset_complex {α β : ℂ} {τ : GrowthScale} {t : ℕ}
    (left : α ∈ smallPolyRoots (τ t) ∅) (right : β ∈ smallPolyRoots (τ t) ∅)
    (hx : α ≠ 0) (hy : β ≠ 0) (inf : ¬ IsOfFinOrder β)
    (rel : IsOfFinOrder (β ^ q / α ^ p)) (pb : p ≤ B)
    (bound : α ^ n / β ^ m ∈ smallPolyRoots (τ t) ∅) :
    ((q : ℤ) * n - (m : ℤ) * p).natAbs ≤ offsetCap τ t B := by
  let z : Fin 2 → ℂ := ![α, β]
  have mem (i) : z i ∈ smallPolyRoots (τ t) ∅ := by fin_cases i; exact left; exact right
  let K := adjoin ℚ (Set.range z)
  have incl (i) : z i ∈ K := subset_adjoin _ _ ⟨i, rfl⟩
  obtain ⟨_, degree⟩ : FiniteDimensional ℚ K ∧ finrank ℚ K ≤ τ (t+1) :=
    finrank_adjoin_range_le (Set.empty_subset _) (by simpa using τ.two_le_dim t) mem
  have small : absLogHeight₁ (α ^ n / β ^ m) ≤ ((2 * τ t : ℕ) : ℝ) := by
    push_cast
    exact absLogHeight₁_le_of_mem_smallPolyRoots_empty bound
  clear_value K
  lift α to K using incl 0
  lift β to K using incl 1
  have hx' : α ≠ 0 := by simpa using hx
  have hy' : β ≠ 0 := by simpa using hy
  have inf' : ¬ IsOfFinOrder β := fun h ↦ inf (K.val.toMonoidHom.isOfFinOrder h)
  have rel' : IsOfFinOrder (β ^ q / α ^ p) := by
    obtain ⟨l, hl, h⟩ := rel.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨l, hl, by exact_mod_cast h⟩
  have small' : absLogHeight₁ (α ^ n / β ^ m) ≤ ((2 * τ t : ℕ) : ℝ) := by
    rw [← absLogHeight₁_coe]
    simpa using small
  exact offset_field hx' hy' inf' rel' degree pb small'
end OrbitMeet

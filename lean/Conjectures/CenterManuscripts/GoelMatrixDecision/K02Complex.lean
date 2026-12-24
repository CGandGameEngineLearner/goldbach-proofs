import Conjectures.CenterManuscripts.GoelMatrixDecision.K01Independence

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

open Module Size Recurrence IntermediateField
open scoped Classical

variable {ι : Type} [Fintype ι] {τ : GrowthScale} {t n M N : ℕ}
  {a b : ι → ℂ} {u p : ι → ℕ} {r : ι → ℤ}

def slopeCost (τ : GrowthScale) (t : ℕ) : ℕ :=
  sepCost τ (t+2) * (2 * (6 * τ t) + 1) + 1

theorem complex_grouped (card : Fintype.card ι ≤ τ.dim t)
    (ha : ∀ i, a i ∈ smallPolyRoots (τ t) (integersUpTo M))
    (hh : ∀ i, b i ∈ smallPolyRoots (τ t) ∅) (hb : ∀ i, b i ≠ 0)
    (hu : ∀ i, (u i : ℤ) = (n : ℤ) * p i + r i)
    (hr : ∀ i, (r i).natAbs ≤ N) (hM : Nat.log 2 M ≤ N)
    (large : slopeCost τ t * (N + 1) ≤ n)
    (vanish : ∑ i, a i * b i ^ u i = 0) (i : ι) :
    ∑ j with IsOfFinOrder (b j ^ p j / b i ^ p i), a j * b j ^ u j = 0 := by
  classical
  let x := Sum.elim a b
  have size (j) : x j ∈ smallPolyRoots (τ (t+1)) (integersUpTo M) := by
    cases j with
    | inl l => exact smallPolyRoots_mono (τ.mono (Nat.le_succ t)) le_rfl (ha l)
    | inr l => exact smallPolyRoots_mono (τ.mono (Nat.le_succ t)) (Set.empty_subset _) (hh l)
  let g := 6 * τ t
  have hA (j) : absLogHeight₁ (a j) ≤ g * (N + 1) := by
    refine (absLogHeight₁_le_mul_log (ha j)).trans ?_
    dsimp only [g]
    push_cast
    gcongr
  have hB (j) : absLogHeight₁ (b j) ≤ g := by
    refine (absLogHeight₁_le_of_mem_smallPolyRoots_empty (hh j)).trans ?_
    dsimp only [g]
    push_cast
    gcongr
    norm_num
  have hX (j) : absLogHeight₁ (x j) ≤ g * (N + 1) := by
    cases j with
    | inl l => exact hA l
    | inr l => exact (hB l).trans (le_mul_of_one_le_right (by positivity) (by simp))
  have rational : integersUpTo M ⊆ (algebraMap ℚ ℂ).range :=
    Set.image_subset_iff.2 fun z _ => ⟨z, by simp⟩
  have two : Fintype.card (ι ⊕ ι) ≤ τ.dim (t + 1) := by
    rw [Fintype.card_sum, ← two_mul]
    exact (Nat.mul_le_mul_left _ card).trans (τ.two_mul_dim_le t)
  let K := adjoin ℚ (Set.range x)
  have mem (j) : x j ∈ K := subset_adjoin _ _ ⟨j, rfl⟩
  obtain ⟨_, degree⟩ : FiniteDimensional ℚ K ∧ finrank ℚ K ≤ τ (t+2) :=
    finrank_adjoin_range_le rational two size
  have discr : Real.log |(NumberField.discr K : ℝ)| ≤
      4 * finrank ℚ K ^ 4 * (g * (N + 1) + 1) :=
    log_abs_discr_le_of_generators_height_le
      (adjoin_range_coord_eq_top ℚ x) (by positivity)
      (Set.forall_mem_range.2 fun j ↦ by grw [← absLogHeight₁_coe, hX])
  have wide : sepCost τ (t+2) * (2 * g * (N+1) + 1) ≤ n := by
    apply le_trans _ large
    unfold slopeCost g
    rw [add_mul, mul_assoc (sepCost ..)]
    refine le_trans ?_ (Nat.le_add_right _ _)
    apply Nat.mul_le_mul_left
    rw [add_mul, one_mul]
    omega
  clear_value K
  lift a to ι → K using (mem <| .inl ·)
  lift b to ι → K using (mem <| .inr ·)
  have hA' (j) : absLogHeight₁ (a j) ≤ g * (N + 1) := by simpa using hA j
  have hB' (j) : absLogHeight₁ (b j) ≤ g := by simpa using hB j
  have hb' (j) : b j ≠ 0 := by simpa using hb j
  have z : ∑ j, a j * b j ^ u j = 0 := by
    apply K.val.injective
    simpa using vanish
  have sub := powers_grouped degree discr (τ.le_dim_of_level_le card (by omega))
    hA' hB' hb' hu hr wide z i
  have w := congrArg K.val sub
  have test (j) : IsOfFinOrder ((b j : ℂ) ^ p j / (b i : ℂ) ^ p i) ↔
      IsOfFinOrder (b j ^ p j / b i ^ p i) := by
    simp only [isOfFinOrder_iff_pow_eq_one]
    apply exists_congr
    intro m
    apply and_congr_right
    intro _
    norm_cast
  simpa [test] using w
end OrbitMeet

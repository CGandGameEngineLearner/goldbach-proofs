import Conjectures.CenterManuscripts.GoelMatrixDecision.L01Readout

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

open Size Recurrence Polynomial

variable {τ : GrowthScale} {t d : ℕ}

theorem collect {ι : Type} [Fintype ι] {ρ : ι → ℂ} {R : ι → ℂ[X]}
    (width : Fintype.card ι ≤ τ.dim t)
    (ne : ∀ i, ρ i ≠ 0)
    (nd : ∀ i j, IsOfFinOrder (ρ i / ρ j) → ρ i = ρ j)
    (base : ∀ i, ρ i ∈ smallPolyRoots (τ t) ∅)
    (deg : ∀ i, (R i).natDegree ≤ τ.dim t)
    (coeff : ∀ i k, (R i).coeff k ∈ smallPolyRoots (τ t) ∅) :
    ∃ F : Expansion τ (t+11),
      (∀ n, F.seq n = ∑ i, (R i).eval (n : ℂ) * ρ i ^ n) ∧
      ∀ j, ∃ i, F.β j = ρ i := by
  classical
  obtain ⟨s, b, h⟩ := Recurrence.Finset.exists_eq_map_univ (univ.image ρ)
  have lift (j) : ∃ i, b j = ρ i := by
    have h' : b j ∈ univ.image ρ := by rw [h]; simp
    obtain ⟨i, _, eq⟩ := mem_image.1 h'
    exact ⟨i, eq.symm⟩
  choose r hr using lift
  let Q j := ∑ i with ρ i = b j, R i
  have small : s ≤ τ.dim t := by
    have le := (Finset.card_image_le (f := ρ) (s := univ)).trans width
    simpa only [h, card_map, card_univ, Fintype.card_fin] using le
  have next : τ.dim t < τ.dim (t+11) := by
    have := τ.two_le_dim t
    have := (τ.two_mul_dim_le t).trans (τ.dim_mono (show t+1 ≤ t+11 by omega))
    omega
  have good : IsNondegenerate b := by
    intro i j e
    apply b.injective
    rw [hr i, hr j] at e ⊢
    exact nd _ _ e
  have cc (j k) : (Q j).coeff k ∈ smallPolyRoots (τ (t+11)) ∅ := by
    rw [show Q j = _ from rfl, finsetSum_coeff]
    exact sum_mem_smallPolyRoots ((Finset.card_le_univ _).trans width) fun i _ ↦ coeff i k
  have dg (j) : (Q j).natDegree < τ.dim (t+11) :=
    (natDegree_sum_le_of_forall_le _ _ fun i _ ↦ deg i).trans_lt next
  let F : Expansion τ (t+11) := ⟨s, b, Q, small.trans_lt next,
    fun j ↦ by rw [hr]; exact ne _, good, dg,
    fun j ↦ by rw [hr]; exact mem_smallPolyRoots_of_le (base _) le_self_add, cc⟩
  refine ⟨F, ?_, fun j ↦ ⟨r j, hr j⟩⟩
  intro n
  have group := Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image ρ) (g := ρ)
    (fun i hi ↦ mem_image_of_mem _ hi) (fun i ↦ (R i).eval (n : ℂ) * ρ i ^ n)
  rw [h, sum_map] at group
  refine Eq.trans ?_ group
  change (∑ j, (Q j).eval (n : ℂ) * b j ^ n) = _
  apply sum_congr rfl
  intro j _
  change (Q j).eval (n : ℂ) * b j ^ n = _
  unfold Q
  rw [eval_finsetSum, Finset.sum_mul]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2]
end OrbitMeet

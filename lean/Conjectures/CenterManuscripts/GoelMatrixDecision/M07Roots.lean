import Conjectures.CenterManuscripts.GoelMatrixDecision.M06Shift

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

open Recurrence GrowthScale Module Size Polynomial
open IntermediateField

variable {E : LinearRecurrence ℤ} {α β : ℂ} {d r H t : ℕ} {τ : GrowthScale}

-- The degree estimate is adapted from Recurrence.div_pow_eq_one in
-- src/Lib/Recurrence/ClassForm.lean of the abc-lean revision cited above.
theorem torsion_root (mem : α ∈ charRoots E) (ord : E.order ≤ d)
    (finite : IsOfFinOrder (α ^ repeatStep d)) : α ^ repeatStep d = 1 := by
  have h := finite.of_pow (repeatStep_pos d).ne'
  refine orderOf_dvd_iff_pow_eq_one.1 ((Nat.dvd_factorial h.orderOf_pos ?_).trans
    (repeatStep_dvd ord))
  have integral : IsIntegral ℚ α := (isIntegral_of_mem_charRoots mem).tower_top
  have rank : finrank ℚ ℚ⟮α⟯ ≤ E.order := by
    rw [adjoin.finrank integral, ← natDegree_charPoly E,
      ← E.charPoly_monic.natDegree_map (algebraMap ℤ ℚ)]
    exact natDegree_le_natDegree (minpoly.min ℚ α (E.charPoly_monic.map _)
      ((Polynomial.aeval_map_algebraMap ..).trans (Polynomial.mem_aroots.1 mem).2))
  have := adjoin.finiteDimensional integral
  let z : ℚ⟮α⟯ := ⟨α, adjoin_simple_le_iff.1 le_rfl⟩
  calc orderOf α = orderOf z := orderOf_submonoid (H := ℚ⟮α⟯.toSubmonoid) z
    _ ≤ 2 * E.order ^ 2 := by grw [orderOf_le_two_mul_finrank_sq, rank]
    _ ≤ 2 * E.order ^ 4 := by
      rw [show E.order ^ 4 = (E.order ^ 2) ^ 2 by ring]
      exact Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _)

theorem same_root (a : α ∈ charRoots E) (b : β ∈ charRoots E) (ord : E.order ≤ d)
    (h : IsOfFinOrder (α ^ repeatStep d / β ^ repeatStep d)) :
    α ^ repeatStep d = β ^ repeatStep d := by
  apply eq_of_div_eq_one
  rw [← div_pow] at h ⊢
  exact div_pow_eq_one a b (h.of_pow (repeatStep_pos d).ne') (repeatStep_dvd ord)

theorem exists_scalar {u : ℕ → ℤ} (hu : IsBoundedSolution E H u) (ord : E.order ≤ d)
    (hd : d ≤ H) (hL : repeatStep d ≤ H) (hr : r < repeatStep d) :
    ∃ F : Scalar (fixedTower 0) (H+45),
      (∀ n, (u (repeatStep d*n+r) : ℂ) = expPolySum F.β F.Q n) ∧
      ∀ j, ∃ α ∈ charRoots E, α ^ repeatStep d = F.β j := by
  obtain ⟨s, b, P, form⟩ := exists_isClassForm (repeatStep d) r hu.isSolution hu.coeff_ne_zero
  have nd := isNondegenerate_of_factorial_dvd hu.isSolution hu.coeff_ne_zero form
    (repeatStep_pos _) (repeatStep_dvd ord)
  have le : repeatStep d ≤ fixedTower 0 H :=
    GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (hL.trans le_self_add)) le_rfl
  have small := isSmallPowerSum_fixedTower hu (ord.trans hd) le hr form nd
  refine ⟨⟨s, b, P, small⟩, form.2.2.2, ?_⟩
  intro j
  obtain ⟨α, mem, eq, _⟩ := exists_charRoot_pow_eq_natDegree_lt_count
    hu.isSolution hu.coeff_ne_zero form j
  exact ⟨α, mem, eq⟩

theorem forward_rows {A : Mat d} (v : Vec d) (ha : MatBound H A)
    (width : d ≤ τ.dim t) (sz : H ≤ τ.dim t) (i : Fin d) (l : ℕ) (hl : l < τ.dim t) :
    ∃ w : Fin d → ℂ, (∀ j, w j ∈ smallPolyRoots (τ (t+30)) ∅) ∧
      ∀ n, (orbit A v (n+l) i : ℂ) = ∑ j, w j * (orbit A v n j : ℂ) := by
  have mul : d * H ≤ τ (t+1) := GrowthScale.mul_le (le_size_of_le_dim width le_rfl)
    (le_size_of_le_dim sz le_rfl)
  have pow : growth d H l ≤ τ (t+3) :=
    GrowthScale.pow_le_size_succ_of_le_dim (GrowthScale.add_le mul (τ.one_le _))
      (GrowthScale.le_dim_of_level_le hl.le le_self_add)
  refine ⟨fun j ↦ ((A ^ l) i j : ℂ), ?_, ?_⟩
  · intro j
    have ab := ha.pow (Fintype.card_fin d).le l i j
    exact mem_smallPolyRoots_of_le (mem_smallPolyRoots_of_mem_smallPolyValues (σ := τ)
      (s := t+3) (intCast_mem_smallPolyValues (ab.trans (pow.trans Nat.lt_two_pow_self.le))))
      (by omega)
  · intro n
    rw [orbit_add]
    simp [Matrix.mulVec, dotProduct]
end OrbitMeet

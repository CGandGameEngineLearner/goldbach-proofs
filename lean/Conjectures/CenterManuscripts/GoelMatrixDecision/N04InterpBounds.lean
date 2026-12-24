import Conjectures.CenterManuscripts.GoelMatrixDecision.N03Lagrange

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

open Polynomial

variable {ι : Type} {R H B j : ℕ} {P Q : ℤ[X]} {e : ℤ}

theorem PolyBound.sub (hp : PolyBound H P) (hq : PolyBound B Q) :
    PolyBound (H+B) (P-Q) := by
  intro k
  rw [coeff_sub]
  exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (hp k) (hq k))

theorem PolyBound.scale (he : e.natAbs ≤ H) (hp : PolyBound B P) :
    PolyBound (H*B) (C e * P) := by
  intro k
  rw [coeff_C_mul, Int.natAbs_mul]
  exact Nat.mul_le_mul he (hp k)

theorem PolyBound.const (he : e.natAbs ≤ H) : PolyBound H (C e) := by
  intro k
  rw [coeff_C]
  split <;> simp [he]

theorem PolyBound.term : PolyBound 1 (X : ℤ[X]) := by
  intro k
  rw [coeff_X]
  split <;> simp

theorem PolyBound.sum {f : ι → ℤ[X]} {s : Finset ι} (h : ∀ i ∈ s, PolyBound H (f i)) :
    PolyBound (s.card * H) (∑ i ∈ s, f i) := by
  intro k
  rw [finsetSum_coeff]
  exact sum_bound fun i hi ↦ h i hi k

theorem linear_product {f : ι → ℤ} {s : Finset ι} (h : ∀ i ∈ s, (f i).natAbs ≤ H) :
    PolyBound ((H+1)^s.card) (∏ i ∈ s, (X-C (f i))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [prod_empty, coeff_one, card_empty, pow_zero]
    split <;> simp
  | @insert i s hi ih =>
    have low := ih fun j hj ↦ h j (mem_insert_of_mem hj)
    rw [prod_insert hi, sub_mul, card_insert_of_notMem hi, pow_succ', add_mul, one_mul,
      Nat.add_comm (H*_)]
    refine PolyBound.sub ?_ (PolyBound.scale (h i (mem_insert_self ..)) low)
    intro k
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul]; exact low k

def basisCap (R H : ℕ) := (H*R+1)^R
def nodeCap (R H : ℕ) := (R+1) * basisCap R H * (H*R+1)^R
def commonCap (R H : ℕ) := nodeCap R H ^ (R+1)
def interpCap (R H B : ℕ) := (R+1) * (B * nodeCap R H ^ R * basisCap R H)

theorem basis_bound (he : e.natAbs ≤ H) (hj : j ∈ knots R) :
    PolyBound (basisCap R H) (basis e R j) := by
  unfold basisCap basis
  have h (i) (hi : i ∈ (knots R).erase j) : (e * (i : ℤ)).natAbs ≤ H*R := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul he (Nat.le_of_lt_succ (mem_range.1 (mem_erase.1 hi).2))
  simpa only [knot_count hj] using linear_product h

theorem denom_bound (he : e.natAbs ≤ H) (hj : j ∈ knots R) :
    (denom e R j).natAbs ≤ nodeCap R H := by
  have deg : (basis e R j).natDegree ≤ R := by
    refine (natDegree_prod_le ..).trans ?_
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, knot_count hj, le_refl]
  have le : (e * (j : ℤ)).natAbs ≤ H*R := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul he (Nat.le_of_lt_succ (mem_range.1 hj))
  exact (basis_bound he hj).eval deg le

theorem common_bound (he : e.natAbs ≤ H) (R : ℕ) :
    (common e R).natAbs ≤ commonCap R H := by
  rw [common, Int.natAbs_prod]
  simpa [commonCap, knots] using prod_le_pow_card (knots R) _ (nodeCap R H)
    (fun i hi ↦ denom_bound he hi)

theorem interp_bound {a : ℕ → ℤ} (he : e.natAbs ≤ H)
    (ha : ∀ i ≤ R, (a i).natAbs ≤ B) :
    PolyBound (interpCap R H B) (interpolant e R a) := by
  have size : R+1 = #(knots R) := (card_range _).symm
  unfold interpolant interpCap
  rw [size]
  apply PolyBound.sum
  intro i hi
  have weight' : (weight e R i).natAbs ≤ nodeCap R H ^ R := by
    rw [weight, Int.natAbs_prod]
    simpa only [knot_count hi] using prod_le_pow_card ((knots R).erase i) _
      (nodeCap R H) (fun j hj ↦ denom_bound he (mem_erase.1 hj).2)
  refine PolyBound.scale ?_ (basis_bound he hi)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (ha _ (Nat.le_of_lt_succ (mem_range.1 hi))) weight'
end OrbitMeet

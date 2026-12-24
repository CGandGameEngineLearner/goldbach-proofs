import Conjectures.CenterManuscripts.GoelMatrixDecision.N02Modular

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

def knots (R : ℕ) := Finset.range (R+1)

noncomputable def basis (e : ℤ) (R j : ℕ) : ℤ[X] :=
  ∏ i ∈ (knots R).erase j, (X - C (e * i))

noncomputable def denom (e : ℤ) (R j : ℕ) := (basis e R j).eval (e * j)
noncomputable def weight (e : ℤ) (R j : ℕ) := ∏ i ∈ (knots R).erase j, denom e R i
noncomputable def common (e : ℤ) (R : ℕ) := ∏ i ∈ knots R, denom e R i
noncomputable def interpolant (e : ℤ) (R : ℕ) (a : ℕ → ℤ) : ℤ[X] :=
  ∑ j ∈ knots R, C (a j * weight e R j) * basis e R j

variable {R i j : ℕ} {e : ℤ}

theorem knot_count (hj : j ∈ knots R) : #((knots R).erase j) = R := by
  rw [card_erase_of_mem hj, knots, card_range]
  rfl

theorem common_ne (he : e ≠ 0) (R : ℕ) : common e R ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  rw [denom, basis, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  rw [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr fun h ↦ (mem_erase.1 hi).1 (by exact_mod_cast (mul_left_cancel₀ he h).symm)

theorem basis_vanish (hi : i ∈ knots R) (h : j ≠ i) (e : ℤ) :
    (basis e R j).eval (e * i) = 0 := by
  rw [basis, eval_prod]
  exact Finset.prod_eq_zero (mem_erase.2 ⟨h.symm, hi⟩) (by simp)

theorem interp_node (hi : i ∈ knots R) (e : ℤ) (a : ℕ → ℤ) :
    (interpolant e R a).eval (e*i) = common e R * a i := by
  rw [interpolant, eval_finsetSum, sum_eq_single_of_mem i hi]
  · rw [eval_mul, eval_C, mul_assoc, show weight e R i * (basis e R i).eval (e*i) =
      common e R from prod_erase_mul _ _ hi, mul_comm]
  · intro j _ ne
    rw [eval_mul, basis_vanish hi ne, mul_zero]

theorem interp_degree (R : ℕ) (e : ℤ) (a : ℕ → ℤ) : (interpolant e R a).natDegree ≤ R := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le ..).trans
  refine (natDegree_prod_le ..).trans ?_
  simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, knot_count hj]
  exact le_rfl

theorem interp_all (e : ℤ) (a : ℕ → ℤ) {P : ℂ[X]} (deg : P.natDegree ≤ R)
    (ha : ∀ n, (a n : ℂ) = P.eval (n : ℂ)) (n : ℕ) :
    (interpolant e R a).eval (e*n) = common e R * a n := by
  let f := Int.castRingHom ℂ
  let F := ((interpolant e R a).map f).comp (C (e : ℂ) * X)
  let G := C (common e R : ℂ) * P
  have df : F.natDegree ≤ R := by
    unfold F
    rw [natDegree_comp]
    simpa using Nat.mul_le_mul (natDegree_map_le.trans (interp_degree R e a))
      ((natDegree_C_mul_le (e : ℂ) X).trans (le_of_eq natDegree_X))
  have dg : G.natDegree ≤ R := (natDegree_C_mul_le ..).trans deg
  have ev (k : ℕ) : F.eval (k : ℂ) = (((interpolant e R a).eval (e*k) : ℤ) : ℂ) := by
    rw [show F = _ from rfl, eval_comp, eval_mul, eval_C, eval_X]
    simpa using eval_map_apply (p := interpolant e R a) f (e*k)
  have eq : F = G := by
    apply eq_of_degrees_lt_of_eval_index_eq (knots R) (v := fun i : ℕ ↦ (i : ℂ))
      (fun i _ j _ h ↦ Nat.cast_injective h)
    · refine degree_le_natDegree.trans_lt ?_
      rw [knots, card_range]
      exact_mod_cast Nat.lt_succ_of_le df
    · refine degree_le_natDegree.trans_lt ?_
      rw [knots, card_range]
      exact_mod_cast Nat.lt_succ_of_le dg
    intro i hi
    rw [ev, interp_node hi]
    simp [G, ha]
  apply Int.cast_injective (α := ℂ)
  rw [← ev, eq]
  simp [G, ha]
end OrbitMeet

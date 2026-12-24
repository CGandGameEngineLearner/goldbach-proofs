import Conjectures.CenterManuscripts.GoelMatrixDecision.M08Spectrum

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

def PolyBound (H : ℕ) (P : ℤ[X]) := ∀ i, (P.coeff i).natAbs ≤ H

variable {P : ℤ[X]} {H R D B : ℕ} {x y c : ℤ}

theorem PolyBound.mono (hp : PolyBound H P) (le : H ≤ B) : PolyBound B P :=
  fun i ↦ (hp i).trans le

theorem PolyBound.eval (hp : PolyBound H P) (deg : P.natDegree ≤ R) (hx : x.natAbs ≤ B) :
    (P.eval x).natAbs ≤ (R+1) * H * (B+1)^R := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le deg), Nat.mul_assoc]
  have h (i) (hi : i ∈ range (R+1)) : (P.coeff i * x ^ i).natAbs ≤ H * (B+1)^R := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.mul_le_mul (hp i) <| (Nat.pow_le_pow_left (hx.trans (Nat.le_succ _)) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ (mem_range.1 hi)))
  simpa only [card_range] using sum_bound h

theorem horner_sign {v w : ℤ} (hv : (0 < v ↔ 0 < w) ∧ (v < 0 ↔ w < 0))
    (hc : c.natAbs ≤ H) (hx : x < -(H : ℤ)) (hy : y < -(H : ℤ)) :
    (0 < v*x+c ↔ 0 < w*y+c) ∧ (v*x+c < 0 ↔ w*y+c < 0) := by
  rcases lt_trichotomy v 0 with h|h|h
  · have h' : w ≤ -1 := by have := hv.2.mp h; omega
    have ex : -x ≤ v * x := by nlinarith
    have ey : -y ≤ w * y := by nlinarith
    omega
  · have eq : w = 0 := by omega
    rw [h, eq, zero_mul, zero_mul]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have h' : 1 ≤ w := hv.1.mp h
    have ex : v * x ≤ x := by nlinarith
    have ey : w * y ≤ y := by nlinarith
    omega

theorem PolyBound.sign (hp : PolyBound H P) (deg : P.natDegree ≤ R)
    (hx : x < -(H : ℤ)) (hy : y < -(H : ℤ)) :
    (0 < P.eval x ↔ 0 < P.eval y) ∧ (P.eval x < 0 ↔ P.eval y < 0) := by
  induction R generalizing P with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero deg), eval_C, eval_C]
    exact ⟨Iff.rfl, Iff.rfl⟩
  | succ r ih =>
    have bound : PolyBound H P.divX := fun i ↦ by rw [coeff_divX]; exact hp _
    have same := ih bound (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
    have id (z) : P.eval z = P.divX.eval z * z + P.coeff 0 := by
      simpa only [eval_add, eval_mul, eval_X, eval_C] using congrArg (Polynomial.eval z) P.divX_mul_X_add.symm
    rw [id x, id y]
    exact horner_sign same (hp 0) hx hy
end OrbitMeet

import Conjectures.CenterManuscripts.GoelMatrixDecision.M03Operations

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

def limb (B r : ℕ) := (B+1) ^ (r+1)

theorem limb_le (B r : ℕ) : B ≤ limb B r :=
  (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

theorem limb_growth (B r : ℕ) : limb B r * B + B ≤ limb B (r+1) := by
  have h : limb B (r+1) = limb B r * (B+1) := pow_succ _ _
  rw [h, Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_left (limb_le B r) _

theorem Realized.eval_poly {d H r : ℕ} {u : ℕ → ℤ} {P : ℤ[X]}
    (h : Realized d H u) (hp : 1 ≤ H) (deg : P.natDegree ≤ r)
    (coeff : ∀ i, (P.coeff i).natAbs ≤ H) :
    Realized (limb d r) (limb H r) (fun n ↦ P.eval (u n)) := by
  induction r generalizing P with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero deg)]
    simp only [eval_C]
    exact (Realized.const (coeff 0) hp).mono (by simp [limb]) (limb_le H _)
  | succ r ih =>
    have low := ih (P := P.divX) (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
      (fun i ↦ by rw [coeff_divX]; exact coeff (i+1))
    have pred := (low.mul h).add (Realized.const (coeff 0) hp)
    refine (pred.mono ?_ (limb_growth H r)).of_eq ?_
    · have wide : 1 ≤ limb d r := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h' : limb d (r+1) = limb d r * (d+1) := pow_succ _ _
      rw [h', Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_left wide _
    · intro n
      have := congrArg (eval (u n)) P.divX_mul_X_add
      simpa only [eval_add, eval_mul, eval_X, eval_C] using this
end OrbitMeet

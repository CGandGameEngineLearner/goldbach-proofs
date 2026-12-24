import Conjectures.CenterManuscripts.GoelMatrixDecision.N04InterpBounds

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

open Matrix Polynomial

def IsPoly {d : ℕ} (X : Path d) (R : ℕ) :=
  ∀ i, ∃ P : ℂ[X], P.natDegree ≤ R ∧ ∀ n, (X n i : ℂ) = P.eval (n : ℂ)

variable {d R j : ℕ} {A : Mat d} {v : Vec d}

theorem orbit_diff (A : Mat d) (v : Vec d) (n k : ℕ) :
    orbit (A-1) (orbit A v n) (k+1) =
      orbit (A-1) (orbit A v (n+1)) k - orbit (A-1) (orbit A v n) k := by
  rw [orbit_succ A v n, orbit, pow_succ, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub]
  rfl

theorem fixed (h : (A-1).mulVec v = 0) (n : ℕ) : orbit A v n = v := by
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at h
  induction n with
  | zero => exact orbit_zero ..
  | succ n ih => rw [orbit_succ, ih, h]

theorem poly_vanish (h : IsPoly (orbit A v) R) :
    orbit (A-1) v (R+1) = 0 := by
  funext i
  obtain ⟨P, deg, values⟩ := h i
  have eq (k n : ℕ) :
      (orbit (A-1) (orbit A v n) k i : ℂ) =
        ((fwdDiff 1)^[k] fun z : ℂ ↦ P.eval z) (n : ℂ) := by
    induction k generalizing n with
    | zero => simpa only [orbit_zero, Function.iterate_zero_apply] using values n
    | succ k ih =>
      rw [Function.iterate_succ_apply', orbit_diff, Pi.sub_apply, Int.cast_sub, ih, ih]
      simp [fwdDiff]
  have z := eq (R+1) 0
  rw [orbit_zero, fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le deg)] at z
  exact Int.cast_injective (α := ℂ) (by simpa using z)

theorem last_diff (h : IsPoly (orbit A v) R) (ne : (A-1).mulVec v ≠ 0) :
    ∃ j < R, orbit (A-1) v (j+1) ≠ 0 ∧ orbit (A-1) v (j+2) = 0 := by
  have ex : ∃ k : ℕ, orbit (A-1) v (k+1) = 0 := ⟨R, poly_vanish h⟩
  have first := Nat.find_spec ex
  have le : Nat.find ex ≤ R := Nat.find_min' ex (poly_vanish h)
  have pos : 0 < Nat.find ex := by
    by_contra! neg
    rw [Nat.eq_zero_of_le_zero neg, orbit_succ, orbit_zero] at first
    exact ne first
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one.2 pos
  refine ⟨j, by omega, Nat.find_min ex (by omega), ?_⟩
  rw [hj] at first
  exact first

theorem linear_value (h : orbit (A-1) v (j+2) = 0) (i : Fin d) (n : ℕ) :
    ((A-1)^j) i ⬝ᵥ orbit A v n = orbit (A-1) v j i + orbit (A-1) v (j+1) i * n := by
  have const (k : ℕ) : orbit (A-1) (orbit A v k) (j+1) = orbit (A-1) v (j+1) := by
    rw [orbit_succ (A-1) v (j+1)] at h
    refine Eq.trans ?_ (fixed h k)
    have comm : Commute (A-1) A := (Commute.refl A).sub_left (Commute.one_left _)
    simp only [orbit, mulVec_mulVec, (comm.pow_pow (j+1) k).eq]
  change orbit (A-1) (orbit A v n) j i = _
  induction n with
  | zero => simp [orbit_zero]
  | succ n ih =>
    have e := congrFun ((orbit_diff A v n j).symm.trans (const n)) i
    rw [Pi.sub_apply] at e
    push_cast
    linarith
end OrbitMeet

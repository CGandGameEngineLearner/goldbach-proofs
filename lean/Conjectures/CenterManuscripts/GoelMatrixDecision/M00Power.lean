import Conjectures.CenterManuscripts.GoelMatrixDecision.L04Compare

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

open Matrix

def MatBound {ι : Type} (H : ℕ) (A : Matrix ι ι ℤ) := ∀ i j, (A i j).natAbs ≤ H
def VecBound {ι : Type} (H : ℕ) (v : ι → ℤ) := ∀ i, (v i).natAbs ≤ H
def growth (d H k : ℕ) := (d * H + 1) ^ k

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ
def orbit {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (v : ι → ℤ) (k : ℕ) :=
  (A ^ k).mulVec v

variable {ι : Type} {d B H D M k n : ℕ} {v w : ι → ℤ} {A C : Matrix ι ι ℤ}

theorem MatBound.mono (ha : MatBound H A) (le : H ≤ B) : MatBound B A :=
  fun i j ↦ (ha i j).trans le

theorem VecBound.mono (hv : VecBound H v) (le : H ≤ B) : VecBound B v :=
  fun i ↦ (hv i).trans le

theorem growth_mono (hd : d ≤ D) (h : H ≤ B) (hk : k ≤ n) : growth d H k ≤ growth D B n := by
  unfold growth
  gcongr
  omega

variable [Fintype ι]

omit [Fintype ι] in
theorem sum_bound {a : ι → ℤ} {s : Finset ι} (h : ∀ i ∈ s, (a i).natAbs ≤ H) :
    (∑ i ∈ s, a i).natAbs ≤ s.card * H := by
  exact (Int.natAbs_sum_le ..).trans (by simpa only [smul_eq_mul] using sum_le_card_nsmul s _ H h)

theorem VecBound.dot (hv : VecBound H v) (hw : VecBound B w) (hd : Fintype.card ι ≤ d) :
    (v ⬝ᵥ w).natAbs ≤ d * H * B := by
  rw [Nat.mul_assoc]
  refine (sum_bound (H := H*B) ?_).trans (Nat.mul_le_mul_right _ (by simpa))
  exact fun i _ ↦ by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hv i) (hw i)

theorem MatBound.mul (ha : MatBound H A) (hc : MatBound B C) (hd : Fintype.card ι ≤ d) :
    MatBound (d * H * B) (A * C) := by
  intro i j
  exact VecBound.dot (v := A i) (w := fun k ↦ C k j) (ha i) (fun k ↦ hc k j) hd

theorem MatBound.vec (ha : MatBound H A) (hv : VecBound B v) (hd : Fintype.card ι ≤ d) :
    VecBound (d * H * B) (A.mulVec v) :=
  fun i ↦ VecBound.dot (v := A i) (ha i) hv hd

variable [DecidableEq ι]

theorem MatBound.pow (ha : MatBound H A) (hd : Fintype.card ι ≤ d) (k : ℕ) :
    MatBound (growth d H k) (A ^ k) := by
  induction k with
  | zero =>
    intro i j
    simp only [growth, pow_zero, Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ']
    apply (ha.mul ih hd).mono
    unfold growth
    rw [pow_succ']
    gcongr
    omega

theorem MatBound.orbit (ha : MatBound H A) (hv : VecBound B v) (hd : Fintype.card ι ≤ d) (k : ℕ) :
    VecBound (d * growth d H k * B) (OrbitMeet.orbit A v k) :=
  (ha.pow hd k).vec hv hd

theorem orbit_add (A : Matrix ι ι ℤ) (v : ι → ℤ) (k n : ℕ) :
    orbit A v (k+n) = (A ^ n).mulVec (orbit A v k) := by
  rw [orbit, orbit, add_comm, pow_add, mulVec_mulVec]

theorem orbit_zero (A : Matrix ι ι ℤ) (v : ι → ℤ) : orbit A v 0 = v := by
  simp [orbit]

theorem orbit_succ (A : Matrix ι ι ℤ) (v : ι → ℤ) (k : ℕ) :
    orbit A v (k+1) = A.mulVec (orbit A v k) := by rw [orbit_add, pow_one]

theorem orbit_ray (A : Matrix ι ι ℤ) (v : ι → ℤ) (p r k : ℕ) :
    orbit A v (p*k+r) = orbit (A ^ p) (orbit A v r) k := by
  rw [Nat.add_comm, orbit_add, pow_mul]
  rfl
end OrbitMeet

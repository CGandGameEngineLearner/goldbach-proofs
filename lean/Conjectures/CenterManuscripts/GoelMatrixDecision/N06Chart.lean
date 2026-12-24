import Conjectures.CenterManuscripts.GoelMatrixDecision.N05Differences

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

def samples (d H R : ℕ) := d * growth d H R * H
def diffCap (d H R : ℕ) := growth d (H+1) R + samples d (H+1) R
def linearCap (d H R : ℕ) := diffCap d H R * diffCap d H R
def chartCap (d H R : ℕ) := H + linearCap d H R + commonCap R (linearCap d H R) +
  interpCap R (linearCap d H R) (samples d H R) + 1

structure Chart (R H d : ℕ) (X : Path d) where
  w : Vec d
  c : ℤ
  e : ℤ
  D : ℤ
  P : Fin d → ℤ[X]
  pos : 0 < e
  ne : D ≠ 0
  row : VecBound H w
  offset : c.natAbs ≤ H
  slope : e.natAbs ≤ H
  scale : D.natAbs ≤ H
  deg : ∀ i, (P i).natDegree ≤ R
  coeff : ∀ i, PolyBound H (P i)
  read : ∀ n, w ⬝ᵥ X n - c = e * n
  point : ∀ (n : ℕ) i, (P i).eval (e*n) = D * X n i

variable {d H R : ℕ} {A : Mat d} {v : Vec d}

theorem samples_le (ha : MatBound H A) (hv : VecBound H v) {k : ℕ} (hk : k ≤ R) :
    VecBound (samples d H R) (orbit A v k) := by
  apply (ha.orbit hv (Fintype.card_fin d).le k).mono
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (growth_mono le_rfl le_rfl hk))

theorem linear_data (ha : MatBound H A) (hv : VecBound H v)
    (poly : IsPoly (orbit A v) R) (ne : (A-1).mulVec v ≠ 0) :
    ∃ (w : Vec d) (c e : ℤ), 0 < e ∧ VecBound (linearCap d H R) w ∧
      c.natAbs ≤ linearCap d H R ∧ e.natAbs ≤ linearCap d H R ∧
      ∀ n, w ⬝ᵥ orbit A v n - c = e * n := by
  obtain ⟨j, le, hn, zero⟩ := last_diff poly ne
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  let u := ((A-1)^j) i
  let b := orbit (A-1) v j i
  let a := orbit (A-1) v (j+1) i
  have nz : a ≠ 0 := hi
  have mat : MatBound (H+1) (A-1) := by
    intro k l
    rw [Matrix.sub_apply]
    refine (Int.natAbs_sub_le ..).trans (Nat.add_le_add (ha _ _) ?_)
    rw [Matrix.one_apply]
    split <;> simp
  have vec := hv.mono (Nat.le_succ H)
  have sa : a.natAbs ≤ diffCap d H R := (samples_le mat vec le i).trans le_add_self
  have sb : b.natAbs ≤ diffCap d H R := (samples_le mat vec le.le i).trans le_add_self
  have su : VecBound (diffCap d H R) u := by
    intro l
    exact (mat.pow (Fintype.card_fin d).le j i l).trans <|
      (growth_mono le_rfl le_rfl le.le).trans le_self_add
  refine ⟨a • u, a*b, a*a, mul_self_pos.mpr nz, ?_, ?_, ?_, ?_⟩
  · intro l
    rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul sa (su l)
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul sa sb
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul sa sa
  · intro n
    rw [smul_dotProduct, smul_eq_mul, show u ⬝ᵥ orbit A v n = b + a*n from linear_value zero i n]
    ring

theorem chart (ha : MatBound H A) (hv : VecBound H v)
    (poly : IsPoly (orbit A v) R) (ne : (A-1).mulVec v ≠ 0) :
    Nonempty (Chart R (chartCap d H R) d (orbit A v)) := by
  obtain ⟨w, c, e, pos, row, hc, he, read⟩ := linear_data ha hv poly ne
  let P (i : Fin d) := interpolant e R fun n ↦ orbit A v n i
  have cap : linearCap d H R ≤ chartCap d H R := by unfold chartCap; omega
  refine ⟨⟨w, c, e, common e R, P, pos, common_ne pos.ne' _, row.mono cap, hc.trans cap,
    he.trans cap, (common_bound he R).trans (by unfold chartCap; omega),
    fun i ↦ interp_degree .., ?_, read, ?_⟩⟩
  · intro i
    exact (interp_bound he (fun n hn ↦ samples_le ha hv (R := R) hn i)).mono
      (by unfold chartCap; omega)
  · intro n i
    obtain ⟨Q, dg, z⟩ := poly i
    exact interp_all e _ dg z n
end OrbitMeet

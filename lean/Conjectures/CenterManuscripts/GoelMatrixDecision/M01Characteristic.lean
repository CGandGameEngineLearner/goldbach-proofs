import Conjectures.CenterManuscripts.GoelMatrixDecision.M00Power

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

def charCost (d H : ℕ) := d.factorial * (H + 1) ^ d

variable {ι : Type} {H d : ℕ} [DecidableEq ι] [Fintype ι] {A : Matrix ι ι ℤ}

theorem MatBound.charTerm (ha : MatBound H A) (σ : Equiv.Perm ι) (s : Finset ι) (k : ℕ) :
    ((∏ i ∈ s, A.charmatrix (σ i) i).coeff k).natAbs ≤ (H+1) ^ s.card := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [prod_empty, coeff_one, card_empty, pow_zero]
    split <;> simp
  | @insert i s hi ih =>
    let P := ∏ j ∈ s, A.charmatrix (σ j) j
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ', add_mul, one_mul]
    have cm : ((C (A (σ i) i) * P).coeff k).natAbs ≤ H * (H+1)^s.card := by
      rw [coeff_C_mul, Int.natAbs_mul]
      exact Nat.mul_le_mul (ha _ _) (ih k)
    rw [Matrix.charmatrix_apply, sub_mul, coeff_sub]
    apply (Int.natAbs_sub_le ..).trans
    rw [Nat.add_comm (H * _)]
    apply Nat.add_le_add _ cm
    by_cases eq : σ i = i
    · simp only [eq, Matrix.diagonal_apply_eq]
      cases k with
      | zero => simp
      | succ k => rw [coeff_X_mul]; exact ih k
    · simp [eq]


theorem MatBound.charpoly (ha : MatBound H A) (hd : Fintype.card ι ≤ d) (k : ℕ) :
    (A.charpoly.coeff k).natAbs ≤ charCost d H := by
  rw [Matrix.charpoly, Matrix.det_apply, finsetSum_coeff]
  refine le_trans (sum_bound (H := (H+1) ^ Fintype.card ι) ?_) ?_
  · intro σ _
    have h := ha.charTerm σ univ k
    rw [card_univ] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e] using h
  · rw [card_univ, Fintype.card_perm]
    unfold charCost
    exact Nat.mul_le_mul (Nat.factorial_le hd) (Nat.pow_le_pow_right (Nat.succ_pos _) hd)

noncomputable def equation (A : Matrix ι ι ℤ) : LinearRecurrence ℤ :=
  ⟨Fintype.card ι, fun i ↦ -A.charpoly.coeff i.val⟩

theorem equation_order (A : Matrix ι ι ℤ) : (equation A).order = Fintype.card ι := rfl

theorem equation_coeff (ha : MatBound H A) (hd : Fintype.card ι ≤ d)
    (i : Fin (equation A).order) : ((equation A).coeffs i).natAbs ≤ charCost d H := by
  simpa [equation] using ha.charpoly hd i.val

theorem power_equation (A : Matrix ι ι ℤ) :
    A ^ (equation A).order = ∑ i, (equation A).coeffs i • A ^ i.val := by
  have h := Matrix.aeval_self_charpoly A
  rw [aeval_eq_sum_range, sum_range_succ, A.charpoly_monic.coeff_natDegree,
    one_smul, Matrix.charpoly_natDegree_eq_dim, add_comm, add_eq_zero_iff_eq_neg] at h
  refine h.trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [equation, neg_smul, Finset.sum_neg_distrib] <;> rfl

theorem solution (A : Matrix ι ι ℤ) (v w : ι → ℤ) :
    (equation A).IsSolution (fun n ↦ w ⬝ᵥ orbit A v n) := by
  intro n
  simp only [orbit_add A v n, power_equation A, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_sum, dotProduct_smul, smul_eq_mul]

theorem coord_solution (A : Matrix ι ι ℤ) (v : ι → ℤ) (i : ι) :
    (equation A).IsSolution (fun n ↦ orbit A v n i) := by
  intro n
  simp only [orbit_add A v n, power_equation A, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
end OrbitMeet

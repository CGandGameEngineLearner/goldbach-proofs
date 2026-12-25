import Mathlib
import Conjectures.Bsd.ClosureRcCoreP331V1

/- SPDX-License-Identifier: Apache-2.0
Proof of Conjectures.Bsd.RcCoreP331SpdBlockBerth
(Conjectures.Bsd.RcCoreP331V1.SpdGrid.SpdBlockBerthMetricProp).
Adapted to the interface in Conjectures.Bsd.ClosureRcCoreP331V1
(originating from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
-/

noncomputable section

namespace RcCoreP331SpdBlockBerthProof

open Matrix
open Conjectures.Bsd.RcCoreP331V1.Frames (SPD)
open Conjectures.Bsd.RcCoreP331V1.SpdGrid

private lemma exists_mul_transpose_eq {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ X : Matrix n n ℝ, X * Xᵀ = A := by
  let U : Matrix n n ℝ := hA.isHermitian.eigenvectorUnitary.val
  let d : n → ℝ := fun i => Real.sqrt (hA.isHermitian.eigenvalues i)
  refine ⟨U * Matrix.diagonal d, ?_⟩
  have hspec := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hstar : star U = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hdiag : Matrix.diagonal d * Matrix.diagonal d =
      Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, d]
    exact Real.mul_self_sqrt (hA.eigenvalues_pos i).le
  calc (U * Matrix.diagonal d) * (U * Matrix.diagonal d)ᵀ
      = U * Matrix.diagonal d * (Matrix.diagonal d * Uᵀ) := by
          rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * star U := by
          rw [hdiag, hstar]
    _ = A := hspec.symm

private lemma trace_mul_transpose_eq {n : Type} [Fintype n] (C : Matrix n n ℝ) :
    (C * Cᵀ).trace = ∑ i : n, ∑ j : n, (C i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma spd_mul_inv {n : Type} [Fintype n] [DecidableEq n] (p : SPD n) :
    p.mat * p.mat⁻¹ = 1 :=
  Matrix.mul_nonsing_inv p.mat (isUnit_iff_ne_zero.mpr p.posDef.det_pos.ne')

private lemma spd_inv_mul {n : Type} [Fintype n] [DecidableEq n] (p : SPD n) :
    p.mat⁻¹ * p.mat = 1 :=
  Matrix.nonsing_inv_mul p.mat (isUnit_iff_ne_zero.mpr p.posDef.det_pos.ne')

private lemma defect_eq_four {n : Type} [Fintype n] [DecidableEq n] (p q : SPD n) :
    defect p q = (p.mat⁻¹ * (p.mat - q.mat) * q.mat⁻¹ * (p.mat - q.mat)).trace := by
  have hdiff : q.mat⁻¹ - p.mat⁻¹ = p.mat⁻¹ * (p.mat - q.mat) * q.mat⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, spd_inv_mul p, Matrix.one_mul,
      Matrix.mul_assoc, spd_mul_inv q, Matrix.mul_one]
  rw [defect, hdiff]

private lemma defect_nonneg_and_eq_zero {n : Type} [Fintype n] [DecidableEq n] (p q : SPD n) :
    0 ≤ defect p q ∧ (defect p q = 0 ↔ p.mat = q.mat) := by
  obtain ⟨X, hX⟩ := exists_mul_transpose_eq p.posDef.inv
  obtain ⟨Y, hY⟩ := exists_mul_transpose_eq q.posDef.inv
  set M : Matrix n n ℝ := p.mat - q.mat
  have hMT : Mᵀ = M := by
    have hpT : p.matᵀ = p.mat := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using p.posDef.isHermitian.eq
    have hqT : q.matᵀ = q.mat := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using q.posDef.isHermitian.eq
    simp only [M, Matrix.transpose_sub, hpT, hqT]
  set C : Matrix n n ℝ := Xᵀ * M * Y
  have hCT : Cᵀ = Yᵀ * M * X := by
    simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, hMT, Matrix.mul_assoc]
  have hdef : defect p q = ∑ i : n, ∑ j : n, (C i j) ^ 2 := by
    rw [defect_eq_four, ← hX, ← hY]
    have hcyc : (X * Xᵀ * M * (Y * Yᵀ) * M).trace = (C * Cᵀ).trace := by
      calc (X * Xᵀ * M * (Y * Yᵀ) * M).trace
          = (X * (Xᵀ * M * Y * (Yᵀ * M))).trace := by simp only [Matrix.mul_assoc]
        _ = (Xᵀ * M * Y * (Yᵀ * M) * X).trace := Matrix.trace_mul_comm _ _
        _ = (C * Cᵀ).trace := by rw [hCT]; simp only [C, Matrix.mul_assoc]
    rw [hcyc, trace_mul_transpose_eq]
  constructor
  · rw [hdef]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · constructor
    · intro hz
      rw [hdef] at hz
      have hrow : ∀ i ∈ (Finset.univ : Finset n), ∑ j : n, (C i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hz
      have hC0 : C = 0 := by
        ext i j
        have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
          (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hij
      have hAMB : p.mat⁻¹ * M * q.mat⁻¹ = 0 := by
        calc p.mat⁻¹ * M * q.mat⁻¹
            = (X * Xᵀ) * M * (Y * Yᵀ) := by rw [hX, hY]
          _ = X * C * Yᵀ := by simp only [C, Matrix.mul_assoc]
          _ = 0 := by simp [hC0]
      have hM0 : M = 0 := by
        calc M = 1 * M * 1 := by simp
          _ = (p.mat * p.mat⁻¹) * M * (q.mat⁻¹ * q.mat) := by rw [spd_mul_inv p, spd_inv_mul q]
          _ = p.mat * (p.mat⁻¹ * M * q.mat⁻¹) * q.mat := by simp only [Matrix.mul_assoc]
          _ = 0 := by simp [hAMB]
      exact sub_eq_zero.mp hM0
    · intro hpq
      simp [defect, hpq]

private lemma inv_diagonal_exp {n : Type} [Fintype n] [DecidableEq n] (a : n → ℝ) :
    (Matrix.diagonal (fun i => Real.exp (a i)))⁻¹ = Matrix.diagonal (fun i => Real.exp (-a i)) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

end RcCoreP331SpdBlockBerthProof

theorem Conjectures.Bsd.RcCoreP331SpdBlockBerth : (Conjectures.Bsd.RcCoreP331V1.SpdGrid.SpdBlockBerthMetricProp) := by
  open Conjectures.Bsd.RcCoreP331V1.SpdGrid in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m _ _ _ _ X g h
    apply Units.ext
    simp [upperGL, glBlock, Matrix.fromBlocks_multiply, Matrix.mul_assoc]
  · intro n m _ _ _ _ p
    have hdis : Disjoint p.slots p.bank := by
      refine Finset.disjoint_left.mpr fun x hx hxb => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact p.separate i hxb
    refine ⟨hdis, ?_⟩
    rw [Berth.support, Finset.card_union_of_disjoint hdis, Berth.slots,
      Finset.card_map, Finset.card_univ]
  · intro n _ _ p q
    exact RcCoreP331SpdBlockBerthProof.defect_nonneg_and_eq_zero p q
  · intro n _ _ a b
    unfold defect diagE
    dsimp only
    rw [RcCoreP331SpdBlockBerthProof.inv_diagonal_exp a,
      RcCoreP331SpdBlockBerthProof.inv_diagonal_exp b,
      Matrix.diagonal_sub, Matrix.diagonal_sub,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : Real.exp (-b i) * Real.exp (a i) = Real.exp (-(b i - a i)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-b i) * Real.exp (b i) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 : Real.exp (-a i) * Real.exp (a i) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h4 : Real.exp (-a i) * Real.exp (b i) = Real.exp (b i - a i) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [sub_mul, mul_sub, mul_sub, h1, h2, h3, h4]
    ring

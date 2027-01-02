import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.SectorWeights

open scoped Classical BigOperators Matrix ComplexOrder
open Matrix

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section SectorTelescoping

noncomputable def sectorF (l : ℕ) (β : ℝ) (p : ℕ) : ℝ := -Real.log (pr l β p) / (β * R l)

noncomputable def Z_sec (l : ℕ) (β : ℝ) (p : ℕ) : ℝ :=
  (P_sec l p * gibbsMat (H_R_herm l) β).trace.re

lemma sectorF_sub_eq_log_ratio (l : ℕ) {β : ℝ} (hβ : 0 < β) {p q : ℕ}
    (hp : 2 * p ≤ V l) (hq : 2 * q ≤ V l) :
    sectorF l β q - sectorF l β p = Real.log (Z_sec l β p / Z_sec l β q) / (β * R l) := by
  have hZp : 0 < Z_sec l β p := sector_Z_pos l β hβ hp
  have hZq : 0 < Z_sec l β q := sector_Z_pos l β hβ hq
  have hZ : 0 < Z l β := Z_pos l hβ.le
  have hprp : pr l β p = Z_sec l β p / Z l β := by
    unfold pr Z_sec; rw [sector_trace_eq l β hp]
  have hprq : pr l β q = Z_sec l β q / Z l β := by
    unfold pr Z_sec; rw [sector_trace_eq l β hq]
  unfold sectorF
  rw [hprp, hprq, Real.log_div hZp.ne' hZ.ne', Real.log_div hZq.ne' hZ.ne',
    Real.log_div hZp.ne' hZq.ne']
  ring

private lemma proj_shift_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {H P : Matrix n n ℂ} (hH : H.IsHermitian) (hP : P.IsHermitian) (hPH : P * H = H * P) :
    (P * (H + 1)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    hH.eq, hP.eq, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hPH]

private lemma proj_shift_eig_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {H P : Matrix n n ℂ} (hH : H.IsHermitian) (hP : P.IsHermitian) (hP2 : P * P = P)
    (hPH : P * H = H * P) (β : ℝ) (i : n)
    (hμ : (proj_shift_isHermitian hH hP hPH).eigenvalues i ≠ 0) :
    let hM := proj_shift_isHermitian hH hP hPH
    let v := hM.eigenvectorBasis i
    let μ := hM.eigenvalues i
    toEucCLM P v = v ∧
    toEucCLM H v = ((μ - 1 : ℝ) : ℂ) • v ∧
    toEucCLM (gibbsMat hH β) v = (Real.exp (-β * (μ - 1)) : ℂ) • v := by
  intro hM v μ
  have hvM : toEucCLM (P * (H + 1)) v = (μ : ℂ) • v := toEucCLM_eigenvector hM i
  have hPv : toEucCLM P v = v := by
    have h1 : (μ : ℂ) • toEucCLM P v = (μ : ℂ) • v := by
      calc (μ : ℂ) • toEucCLM P v
          = toEucCLM P ((μ : ℂ) • v) := (map_smul (toEucCLM P) (μ : ℂ) v).symm
        _ = toEucCLM P (toEucCLM (P * (H + 1)) v) := by rw [hvM]
        _ = toEucCLM (P * (P * (H + 1))) v := by rw [← ContinuousLinearMap.comp_apply, ← toEucCLM_mul]
        _ = toEucCLM (P * (H + 1)) v := by rw [← Matrix.mul_assoc, hP2]
        _ = (μ : ℂ) • v := hvM
    have h2 := congr_arg (((μ : ℂ)⁻¹) • ·) h1
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hμ), one_smul, one_smul] at h2
  have hHv : toEucCLM H v = ((μ - 1 : ℝ) : ℂ) • v := by
    have hcomm : P * (H + 1) = (H + 1) * P := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hPH]
    have h1 : toEucCLM H v + v = (μ : ℂ) • v := by
      calc toEucCLM H v + v
          = toEucCLM (H + 1) v := by
              rw [toEucCLM_add, ContinuousLinearMap.add_apply, toEucCLM_one, ContinuousLinearMap.id_apply]
        _ = toEucCLM (H + 1) (toEucCLM P v) := by rw [hPv]
        _ = toEucCLM ((H + 1) * P) v := by rw [← ContinuousLinearMap.comp_apply, ← toEucCLM_mul]
        _ = toEucCLM (P * (H + 1)) v := by rw [← hcomm]
        _ = (μ : ℂ) • v := hvM
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    exact eq_sub_of_add_eq h1
  have hGv : toEucCLM (gibbsMat hH β) v = (Real.exp (-β * (μ - 1)) : ℂ) • v :=
    toEucCLM_hermFuncC_of_eigenvector hH (fun x => (Real.exp (-β * x) : ℂ)) hHv
  exact ⟨hPv, hHv, hGv⟩

private lemma proj_shift_eig_zero {n : Type*} [Fintype n] [DecidableEq n]
    {H P : Matrix n n ℂ} (hHpsd : H.PosSemidef) (hP : P.IsHermitian) (hP2 : P * P = P)
    (hPH : P * H = H * P) (i : n)
    (hμ : (proj_shift_isHermitian hHpsd.isHermitian hP hPH).eigenvalues i = 0) :
    toEucCLM P ((proj_shift_isHermitian hHpsd.isHermitian hP hPH).eigenvectorBasis i) = 0 := by
  set hM := proj_shift_isHermitian hHpsd.isHermitian hP hPH
  set v := hM.eigenvectorBasis i
  set w := toEucCLM P v
  have hvM : toEucCLM (P * (H + 1)) v = 0 := by
    rw [toEucCLM_eigenvector hM i, hμ, Complex.ofReal_zero, zero_smul]
  have hcomm : (H + 1) * P = P * (H + 1) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hPH]
  have hmat : P * (H + 1) = Pᴴ * ((H + 1) * P) := by
    rw [hP.eq, hcomm, ← Matrix.mul_assoc, hP2]
  have hinn : inner ℂ w (toEucCLM H w) + inner ℂ w w = 0 := by
    calc inner ℂ w (toEucCLM H w) + inner ℂ w w
        = inner ℂ w (toEucCLM H w + w) := (inner_add_right w (toEucCLM H w) w).symm
      _ = inner ℂ w (toEucCLM (H + 1) w) := by
            rw [toEucCLM_add, ContinuousLinearMap.add_apply, toEucCLM_one, ContinuousLinearMap.id_apply]
      _ = inner ℂ (toEucCLM P v) (toEucCLM ((H + 1) * P) v) := by
            rw [toEucCLM_mul, ContinuousLinearMap.comp_apply]
      _ = inner ℂ v (toEucCLM Pᴴ (toEucCLM ((H + 1) * P) v)) := by
            have hadj := inner_toEucCLM_adjoint Pᴴ v (toEucCLM ((H + 1) * P) v)
            rwa [Matrix.conjTranspose_conjTranspose] at hadj
      _ = inner ℂ v (toEucCLM (Pᴴ * ((H + 1) * P)) v) := by
            rw [← ContinuousLinearMap.comp_apply, ← toEucCLM_mul]
      _ = inner ℂ v (toEucCLM (P * (H + 1)) v) := by rw [← hmat]
      _ = 0 := by rw [hvM, inner_zero_right]
  have hre : (inner ℂ w (toEucCLM H w)).re + ‖w‖ ^ 2 = 0 := by
    have hr := congr_arg Complex.re hinn
    rw [Complex.add_re, Complex.zero_re] at hr
    have hww : (inner ℂ w w).re = ‖w‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      change ((‖w‖ : ℂ) ^ 2).re = ‖w‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rwa [hww] at hr
  have hHnn : 0 ≤ (inner ℂ w (toEucCLM H w)).re := by
    rw [inner_toEucCLM_eq]
    exact hHpsd.re_dotProduct_nonneg w.ofLp
  exact norm_eq_zero.mp (by nlinarith only [hre, hHnn, norm_nonneg w])

private lemma toEucCLM_proj_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {H Q : Matrix n n ℂ} (hHpsd : H.PosSemidef) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (hQH : Q * H = H * Q) (w : EuclideanSpace ℂ n) :
    let hM := proj_shift_isHermitian hHpsd.isHermitian hQ hQH
    toEucCLM Q w =
      ∑ j ∈ Finset.univ.filter (fun j : n => hM.eigenvalues j ≠ 0),
        inner ℂ (hM.eigenvectorBasis j) w • hM.eigenvectorBasis j := by
  intro hM
  conv_lhs => rw [(hM.eigenvectorBasis.sum_repr' w).symm]
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  by_cases hj : hM.eigenvalues j = 0
  · rw [if_neg (not_not.mpr hj), proj_shift_eig_zero hHpsd hQ hQ2 hQH j hj, smul_zero]
  · rw [if_pos hj, (proj_shift_eig_ne_zero hHpsd.isHermitian hQ hQ2 hQH 0 j hj).1]

private lemma toEucCLM_proj_mul_H_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {H Q : Matrix n n ℂ} (hHpsd : H.PosSemidef) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (hQH : Q * H = H * Q) (w : EuclideanSpace ℂ n) :
    let hM := proj_shift_isHermitian hHpsd.isHermitian hQ hQH
    toEucCLM (Q * H) w =
      ∑ j ∈ Finset.univ.filter (fun j : n => hM.eigenvalues j ≠ 0),
        (((hM.eigenvalues j - 1 : ℝ) : ℂ) * inner ℂ (hM.eigenvectorBasis j) w) •
          hM.eigenvectorBasis j := by
  intro hM
  conv_lhs => rw [(hM.eigenvectorBasis.sum_repr' w).symm]
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  by_cases hj : hM.eigenvalues j = 0
  · rw [if_neg (not_not.mpr hj), hQH, toEucCLM_mul, ContinuousLinearMap.comp_apply,
      proj_shift_eig_zero hHpsd hQ hQ2 hQH j hj, map_zero, smul_zero]
  · have he := proj_shift_eig_ne_zero hHpsd.isHermitian hQ hQ2 hQH 0 j hj
    rw [if_pos hj, toEucCLM_mul, ContinuousLinearMap.comp_apply, he.2.1, map_smul, he.1,
      smul_smul, mul_comm]

private lemma proj_gibbs_qExpR_sandwich {n : Type*} [Fintype n] [DecidableEq n]
    {H P Q A : Matrix n n ℂ} (hHpsd : H.PosSemidef)
    (hP : P.IsHermitian) (hP2 : P * P = P) (hPH : P * H = H * P)
    (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) (hQH : Q * H = H * Q)
    (hA : A.IsHermitian) (β : ℝ) :
    let hMp := proj_shift_isHermitian hHpsd.isHermitian hP hPH
    let hMq := proj_shift_isHermitian hHpsd.isHermitian hQ hQH
    let Ip := Finset.univ.filter (fun i : n => hMp.eigenvalues i ≠ 0)
    let Iq := Finset.univ.filter (fun j : n => hMq.eigenvalues j ≠ 0)
    qExpR (P * gibbsMat hHpsd.isHermitian β) (A * Q * A) =
      ∑ i ∈ Ip, ∑ j ∈ Iq,
        Real.exp (-β * (hMp.eigenvalues i - 1)) *
          ‖inner ℂ (hMq.eigenvectorBasis j) (toEucCLM A (hMp.eigenvectorBasis i))‖ ^ 2 := by
  intro hMp hMq Ip Iq
  unfold qExpR
  rw [Matrix.trace_mul_comm, trace_eq_sum_inner_basis _ hMp.eigenvectorBasis, Complex.re_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : hMp.eigenvalues i = 0
  · rw [if_neg (not_not.mpr hi)]
    have hPG0 : toEucCLM (P * gibbsMat hHpsd.isHermitian β) (hMp.eigenvectorBasis i) = 0 := by
      rw [(gibbsMat_commute_of_commute hHpsd.isHermitian β hPH.symm).symm,
        toEucCLM_mul, ContinuousLinearMap.comp_apply,
        proj_shift_eig_zero hHpsd hP hP2 hPH i hi, map_zero]
    rw [toEucCLM_mul, ContinuousLinearMap.comp_apply, hPG0, map_zero, inner_zero_right,
      Complex.zero_re]
  · rw [if_pos hi]
    have he := proj_shift_eig_ne_zero hHpsd.isHermitian hP hP2 hPH β i hi
    have hPGv : toEucCLM (P * gibbsMat hHpsd.isHermitian β) (hMp.eigenvectorBasis i) =
        (Real.exp (-β * (hMp.eigenvalues i - 1)) : ℂ) • hMp.eigenvectorBasis i := by
      rw [toEucCLM_mul, ContinuousLinearMap.comp_apply, he.2.2, map_smul, he.1]
    rw [toEucCLM_mul, ContinuousLinearMap.comp_apply, hPGv, map_smul, inner_smul_right,
      Complex.re_ofReal_mul, ← Finset.mul_sum]
    congr 1
    have hAQ : inner ℂ (hMp.eigenvectorBasis i) (toEucCLM (A * Q * A) (hMp.eigenvectorBasis i)) =
        inner ℂ (toEucCLM A (hMp.eigenvectorBasis i))
          (toEucCLM Q (toEucCLM A (hMp.eigenvectorBasis i))) := by
      rw [Matrix.mul_assoc, toEucCLM_mul, ContinuousLinearMap.comp_apply,
        ← inner_toEucCLM_adjoint, hA.eq, toEucCLM_mul, ContinuousLinearMap.comp_apply]
    rw [hAQ, toEucCLM_proj_eq_sum hHpsd hQ hQ2 hQH, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, inner_mul_inner_symm, Complex.ofReal_re]

private lemma proj_gibbs_qExpR_sandwich_swap {n : Type*} [Fintype n] [DecidableEq n]
    {H P Q A : Matrix n n ℂ} (hHpsd : H.PosSemidef)
    (hP : P.IsHermitian) (hP2 : P * P = P) (hPH : P * H = H * P)
    (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) (hQH : Q * H = H * Q)
    (hA : A.IsHermitian) (β : ℝ) :
    let hMp := proj_shift_isHermitian hHpsd.isHermitian hP hPH
    let hMq := proj_shift_isHermitian hHpsd.isHermitian hQ hQH
    let Ip := Finset.univ.filter (fun i : n => hMp.eigenvalues i ≠ 0)
    let Iq := Finset.univ.filter (fun j : n => hMq.eigenvalues j ≠ 0)
    qExpR (Q * gibbsMat hHpsd.isHermitian β) (A * P * A) =
      ∑ i ∈ Ip, ∑ j ∈ Iq,
        Real.exp (-β * (hMp.eigenvalues i - 1)) *
          ‖inner ℂ (hMq.eigenvectorBasis j) (toEucCLM A (hMp.eigenvectorBasis i))‖ ^ 2 *
          Real.exp (-β * ((hMq.eigenvalues j - 1) - (hMp.eigenvalues i - 1))) := by
  intro hMp hMq Ip Iq
  rw [proj_gibbs_qExpR_sandwich hHpsd hQ hQ2 hQH hP hP2 hPH hA β, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hnorm : ‖inner ℂ (hMp.eigenvectorBasis i) (toEucCLM A (hMq.eigenvectorBasis j))‖ =
      ‖inner ℂ (hMq.eigenvectorBasis j) (toEucCLM A (hMp.eigenvectorBasis i))‖ := by
    rw [← inner_toEucCLM_adjoint, hA.eq, norm_inner_symm]
  have hexp : Real.exp (-β * (hMq.eigenvalues j - 1)) =
      Real.exp (-β * (hMp.eigenvalues i - 1)) *
        Real.exp (-β * ((hMq.eigenvalues j - 1) - (hMp.eigenvalues i - 1))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hnorm, hexp]; ring

private lemma proj_gibbs_qExp_comm_re {n : Type*} [Fintype n] [DecidableEq n]
    {H P Q A : Matrix n n ℂ} (hHpsd : H.PosSemidef)
    (hP : P.IsHermitian) (hP2 : P * P = P) (hPH : P * H = H * P)
    (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) (hQH : Q * H = H * Q)
    (hA : A.IsHermitian) (β : ℝ) :
    let hMp := proj_shift_isHermitian hHpsd.isHermitian hP hPH
    let hMq := proj_shift_isHermitian hHpsd.isHermitian hQ hQH
    let Ip := Finset.univ.filter (fun i : n => hMp.eigenvalues i ≠ 0)
    let Iq := Finset.univ.filter (fun j : n => hMq.eigenvalues j ≠ 0)
    (qExp (P * gibbsMat hHpsd.isHermitian β) (A * Q * matComm H A)).re =
      ∑ i ∈ Ip, ∑ j ∈ Iq,
        Real.exp (-β * (hMp.eigenvalues i - 1)) *
          ‖inner ℂ (hMq.eigenvectorBasis j) (toEucCLM A (hMp.eigenvectorBasis i))‖ ^ 2 *
          ((hMq.eigenvalues j - 1) - (hMp.eigenvalues i - 1)) := by
  intro hMp hMq Ip Iq
  unfold qExp
  rw [Matrix.trace_mul_comm, trace_eq_sum_inner_basis _ hMp.eigenvectorBasis, Complex.re_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : hMp.eigenvalues i = 0
  · rw [if_neg (not_not.mpr hi)]
    have hPG0 : toEucCLM (P * gibbsMat hHpsd.isHermitian β) (hMp.eigenvectorBasis i) = 0 := by
      rw [(gibbsMat_commute_of_commute hHpsd.isHermitian β hPH.symm).symm,
        toEucCLM_mul, ContinuousLinearMap.comp_apply,
        proj_shift_eig_zero hHpsd hP hP2 hPH i hi, map_zero]
    rw [toEucCLM_mul, ContinuousLinearMap.comp_apply, hPG0, map_zero, inner_zero_right,
      Complex.zero_re]
  · rw [if_pos hi]
    have he := proj_shift_eig_ne_zero hHpsd.isHermitian hP hP2 hPH β i hi
    set ui := hMp.eigenvectorBasis i
    set Au := toEucCLM A ui
    set Ei : ℝ := hMp.eigenvalues i - 1
    have hPGv : toEucCLM (P * gibbsMat hHpsd.isHermitian β) ui =
        (Real.exp (-β * Ei) : ℂ) • ui := by
      rw [toEucCLM_mul, ContinuousLinearMap.comp_apply, he.2.2, map_smul, he.1]
    rw [toEucCLM_mul, ContinuousLinearMap.comp_apply, hPGv, map_smul, inner_smul_right,
      Complex.re_ofReal_mul]
    have hsplit : A * Q * matComm H A = A * ((Q * H) * A - Q * (A * H)) := by
      unfold matComm; rw [Matrix.mul_sub, Matrix.mul_sub]; simp only [Matrix.mul_assoc]
    have ht1 : toEucCLM ((Q * H) * A) ui = toEucCLM (Q * H) Au := by
      rw [toEucCLM_mul, ContinuousLinearMap.comp_apply]
    have ht2 : toEucCLM (Q * (A * H)) ui = (Ei : ℂ) • toEucCLM Q Au := by
      rw [toEucCLM_mul, ContinuousLinearMap.comp_apply, toEucCLM_mul,
        ContinuousLinearMap.comp_apply, he.2.1, map_smul, map_smul]
    have hinner : inner ℂ ui (toEucCLM (A * Q * matComm H A) ui) =
        inner ℂ Au (toEucCLM (Q * H) Au) - (Ei : ℂ) * inner ℂ Au (toEucCLM Q Au) := by
      rw [hsplit, toEucCLM_mul, ContinuousLinearMap.comp_apply, ← inner_toEucCLM_adjoint, hA.eq]
      change inner ℂ Au (toEucCLM ((Q * H) * A - Q * (A * H)) ui) = _
      rw [toEucCLM_sub, ContinuousLinearMap.sub_apply, ht1, ht2, inner_sub_right, inner_smul_right]
    have hinner_re : (inner ℂ ui (toEucCLM (A * Q * matComm H A) ui)).re =
        ∑ j ∈ Iq, ‖inner ℂ (hMq.eigenvectorBasis j) Au‖ ^ 2 *
          ((hMq.eigenvalues j - 1) - Ei) := by
      have hsub1 := toEucCLM_proj_mul_H_eq_sum hHpsd hQ hQ2 hQH Au
      have hsub2 := toEucCLM_proj_eq_sum hHpsd hQ hQ2 hQH Au
      dsimp only at hsub1 hsub2
      rw [hinner, hsub1, hsub2, inner_sum, inner_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      set Fj : ℝ := hMq.eigenvalues j - 1
      set vj := hMq.eigenvectorBasis j
      set r : ℝ := ‖inner ℂ vj Au‖ ^ 2
      have hterm : inner ℂ Au (((Fj : ℂ) * inner ℂ vj Au) • vj) -
          (Ei : ℂ) * inner ℂ Au (inner ℂ vj Au • vj) =
          (((r * (Fj - Ei) : ℝ) : ℂ)) := by
        rw [inner_smul_right, inner_smul_right, mul_assoc (Fj : ℂ),
          inner_mul_inner_symm vj Au, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_sub]
        congr 1; ring
      rw [hterm, Complex.ofReal_re]
    rw [hinner_re, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

private lemma exp_sum_le_sum_exp {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1) :
    Real.exp (∑ k ∈ s, w k * x k) ≤ ∑ k ∈ s, w k * Real.exp (x k) := by
  set m := ∑ k ∈ s, w k * x k
  have h1 : 1 ≤ ∑ k ∈ s, w k * Real.exp (x k - m) := by
    have hlhs : ∑ k ∈ s, w k * ((x k - m) + 1) = 1 := by
      have ht : ∀ k ∈ s, w k * ((x k - m) + 1) = w k * x k - m * w k + w k := fun k _ => by ring
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum]
      change m - m * 1 + 1 = 1; ring
    rw [← hlhs]
    exact Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x k - m)) (hw k hk)
  have hrhs : ∑ k ∈ s, w k * Real.exp (x k - m) =
      Real.exp (-m) * ∑ k ∈ s, w k * Real.exp (x k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show x k - m = -m + x k by ring, Real.exp_add]; ring
  rw [hrhs] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

private lemma proj_gibbs_jensen_poly {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    {H P Q : Matrix n n ℂ} {A : ι → Matrix n n ℂ}
    (hHpsd : H.PosSemidef)
    (hP : P.IsHermitian) (hP2 : P * P = P) (hPH : P * H = H * P)
    (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) (hQH : Q * H = H * Q)
    (hA : ∀ k, (A k).IsHermitian) {β Zp Zq : ℝ} (hZp : 0 < Zp) (hZq : 0 < Zq)
    (hWpos : 0 < ∑ k : ι, qExpR (((Zp : ℂ)⁻¹) • (P * gibbsMat hHpsd.isHermitian β)) (A k * Q * A k)) :
    let τp := ((Zp : ℂ)⁻¹) • (P * gibbsMat hHpsd.isHermitian β)
    let τq := ((Zq : ℂ)⁻¹) • (Q * gibbsMat hHpsd.isHermitian β)
    let Wpq := ∑ k : ι, qExpR τp (A k * Q * A k)
    let Wqp := ∑ k : ι, qExpR τq (A k * P * A k)
    let Δ := ∑ k : ι, (qExp τp (A k * Q * matComm H (A k))).re
    0 < Wqp ∧ Real.log (Zp / Zq) ≤ Real.log (Wqp / Wpq) + β * Δ / Wpq := by
  intro τp τq Wpq Wqp Δ
  set hMp := proj_shift_isHermitian hHpsd.isHermitian hP hPH
  set hMq := proj_shift_isHermitian hHpsd.isHermitian hQ hQH
  set Ip := Finset.univ.filter (fun i : n => hMp.eigenvalues i ≠ 0)
  set Iq := Finset.univ.filter (fun j : n => hMq.eigenvalues j ≠ 0)
  set S : Finset (ι × n × n) := Finset.univ ×ˢ (Ip ×ˢ Iq)
  let wt : ι × n × n → ℝ := fun t =>
    Zp⁻¹ * Real.exp (-β * (hMp.eigenvalues t.2.1 - 1)) *
      ‖inner ℂ (hMq.eigenvectorBasis t.2.2) (toEucCLM (A t.1) (hMp.eigenvectorBasis t.2.1))‖ ^ 2 / Wpq
  let x : ι × n × n → ℝ := fun t =>
    -β * ((hMq.eigenvalues t.2.2 - 1) - (hMp.eigenvalues t.2.1 - 1))
  have hwt_nn : ∀ t ∈ S, 0 ≤ wt t := fun t _ =>
    div_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hZp.le) (Real.exp_pos _).le) (sq_nonneg _))
      hWpos.le
  have hqExpR_scale : ∀ (c : ℝ) (M X : Matrix n n ℂ),
      qExpR (((c : ℂ)⁻¹) • M) X = c⁻¹ * qExpR M X := fun c M X => by
    unfold qExpR; rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul]
  have hqExp_re_scale : ∀ (c : ℝ) (M X : Matrix n n ℂ),
      (qExp (((c : ℂ)⁻¹) • M) X).re = c⁻¹ * (qExp M X).re := fun c M X => by
    unfold qExp; rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul]
  have hsum_wt : ∑ t ∈ S, wt t = 1 := by
    have h1 : ∑ t ∈ S, wt t = Wpq / Wpq := by
      simp only [S, wt, Finset.sum_product, ← Finset.sum_div]
      refine congrArg (· / Wpq) ?_
      dsimp only [Wpq, τp]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hqExpR_scale, proj_gibbs_qExpR_sandwich hHpsd hP hP2 hPH hQ hQ2 hQH (hA k) β,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, div_self hWpos.ne']
  have hsum_x : ∑ t ∈ S, wt t * x t = -β * Δ / Wpq := by
    have h1 : ∑ t ∈ S, wt t * x t =
        (-β * ∑ k : ι, Zp⁻¹ * (qExp (P * gibbsMat hHpsd.isHermitian β)
          (A k * Q * matComm H (A k))).re) / Wpq := by
      simp only [S, wt, x, Finset.sum_product]
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [proj_gibbs_qExp_comm_re hHpsd hP hP2 hPH hQ hQ2 hQH (hA k) β, Finset.mul_sum,
        Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    refine congrArg (fun u => (-β * u) / Wpq) ?_
    dsimp only [Δ, τp]
    exact Finset.sum_congr rfl fun k _ => (hqExp_re_scale _ _ _).symm
  have hsum_exp : ∑ t ∈ S, wt t * Real.exp (x t) = (Zq / Zp) * (Wqp / Wpq) := by
    have h1 : ∑ t ∈ S, wt t * Real.exp (x t) =
        (Zp⁻¹ * ∑ k : ι, qExpR (Q * gibbsMat hHpsd.isHermitian β) (A k * P * A k)) / Wpq := by
      simp only [S, wt, x, Finset.sum_product]
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [proj_gibbs_qExpR_sandwich_swap hHpsd hP hP2 hPH hQ hQ2 hQH (hA k) β,
        Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hWqp_eq : Wqp = Zq⁻¹ * ∑ k : ι, qExpR (Q * gibbsMat hHpsd.isHermitian β) (A k * P * A k) := by
      dsimp only [Wqp, τq]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => hqExpR_scale _ _ _
    rw [h1, hWqp_eq]
    field_simp [hZp.ne', hZq.ne', hWpos.ne']
  have hj := exp_sum_le_sum_exp S wt x hwt_nn hsum_wt
  rw [hsum_x, hsum_exp] at hj
  have hWqp_pos : 0 < Wqp := by
    by_contra hle
    have hnp : Wqp ≤ 0 := not_lt.mp hle
    have hprod : (Zq / Zp) * (Wqp / Wpq) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg hZq.le hZp.le) (div_nonpos_of_nonpos_of_nonneg hnp hWpos.le)
    linarith only [Real.exp_pos (-β * Δ / Wpq), hj, hprod]
  refine ⟨hWqp_pos, ?_⟩
  have hlog := Real.log_le_log (Real.exp_pos _) hj
  rw [Real.log_exp, Real.log_mul (div_pos hZq hZp).ne' (div_pos hWqp_pos hWpos).ne',
    Real.log_div hZq.ne' hZp.ne'] at hlog
  have hlog_div : Real.log (Zp / Zq) = Real.log Zp - Real.log Zq :=
    Real.log_div hZp.ne' hZq.ne'
  have hneg : -β * Δ / Wpq = -(β * Δ / Wpq) := by ring
  linarith only [hlog, hlog_div, hneg]

theorem adjacent_sector_jensen_bound (l : ℕ) {β C_D b : ℝ}
    (hβ : 1 ≤ β) (hCD : 0 ≤ C_D) (hb0 : 0 < b) (hb1 : b ≤ 1)
    {p q : ℕ} (hp : 2 * p ≤ V l) (hq : 2 * q ≤ V l)
    (hrel : relEntGibbs (tau_sec_dens l β (by linarith) hp).hermitian (H_R_herm l) β ≤ C_D * β * R l)
    (hWpos : 0 < W_sec l b (tau_sec l β p) q) :
    0 < W_sec l b (tau_sec l β q) p ∧
    Real.log (Z_sec l β p / Z_sec l β q) ≤
      Real.log (W_sec l b (tau_sec l β q) p / W_sec l b (tau_sec l β p) q) +
      β * (35100000000 * Real.sqrt (C_D + 10)) / (W_sec l b (tau_sec l β p) q * b ^ 4 * R l ^ 2) := by
  have hβpos : 0 < β := by linarith only [hβ]
  have hZp : 0 < Z_sec l β p := sector_Z_pos l β hβpos hp
  have hZq : 0 < Z_sec l β q := sector_Z_pos l β hβpos hq
  let A : Fin 9 × Fin 3 → Mat l := fun k => A_helix l b k.1 k.2
  have hWpq_eq : ∑ k : Fin 9 × Fin 3, qExpR (tau_sec l β p) (A k * P_sec l q * A k) =
      W_sec l b (tau_sec l β p) q := by
    unfold W_sec; rw [if_pos hq]; exact Fintype.sum_prod_type _
  have hWqp_eq : ∑ k : Fin 9 × Fin 3, qExpR (tau_sec l β q) (A k * P_sec l p * A k) =
      W_sec l b (tau_sec l β q) p := by
    unfold W_sec; rw [if_pos hp]; exact Fintype.sum_prod_type _
  have hWpos' : 0 < ∑ k : Fin 9 × Fin 3,
      qExpR (((Z_sec l β p : ℂ)⁻¹) • (P_sec l p * gibbsMat (H_R_psd l).isHermitian β))
        (A k * P_sec l q * A k) := by
    have h := hWpos
    rwa [← hWpq_eq] at h
  have hj := proj_gibbs_jensen_poly (H := H_R l) (P := P_sec l p) (Q := P_sec l q) (A := A)
    (H_R_psd l) (P_sec_herm l p) (P_sec_idemp l p) (P_sec_comm_H_R l p)
    (P_sec_herm l q) (P_sec_idemp l q) (P_sec_comm_H_R l q)
    (fun k => A_helix_herm l b k.1 k.2) hZp hZq hWpos'
  have hWqp_pos : 0 < W_sec l b (tau_sec l β q) p := by
    rw [← hWqp_eq]; exact hj.1
  refine ⟨hWqp_pos, ?_⟩
  have hlog_raw : Real.log (Z_sec l β p / Z_sec l β q) ≤
      Real.log (W_sec l b (tau_sec l β q) p / W_sec l b (tau_sec l β p) q) +
      β * (∑ k : Fin 9 × Fin 3, (qExp (tau_sec l β p) (A k * P_sec l q * matComm (H_R l) (A k))).re) /
        W_sec l b (tau_sec l β p) q := by
    rw [← hWpq_eq, ← hWqp_eq]; exact hj.2
  have hΔ_le : ∑ k : Fin 9 × Fin 3,
        (qExp (tau_sec l β p) (A k * P_sec l q * matComm (H_R l) (A k))).re ≤
      35100000000 * Real.sqrt (C_D + 10) / (b ^ 4 * R l ^ 2) := by
    rw [Fintype.sum_prod_type]
    calc ∑ idx : Fin 9, ∑ a : Fin 3,
            (qExp (tau_sec l β p) (A_helix l b idx a * P_sec l q * matComm (H_R l) (A_helix l b idx a))).re
        ≤ ∑ _idx : Fin 9, ∑ _a : Fin 3, (1300000000 * Real.sqrt (C_D + 10) / (b ^ 4 * R l ^ 2)) :=
          Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun a _ =>
            ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
              (A_helix_H_R_comm_bound l (tau_sec_dens l β hβpos hp) hβ hCD hb0 hb1 hrel q idx a)
      _ = 35100000000 * Real.sqrt (C_D + 10) / (b ^ 4 * R l ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have herr : β * (∑ k : Fin 9 × Fin 3, (qExp (tau_sec l β p) (A k * P_sec l q * matComm (H_R l) (A k))).re) /
        W_sec l b (tau_sec l β p) q ≤
      β * (35100000000 * Real.sqrt (C_D + 10)) / (W_sec l b (tau_sec l β p) q * b ^ 4 * R l ^ 2) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_le hβpos.le) hWpos.le).trans_eq
      (by ring)
  linarith only [hlog_raw, herr]

lemma W_tot_le_bound (l : ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {τ : Mat l} (hτ : IsDensity τ) : W_tot l b τ ≤ 1728 / b ^ 2 := by
  unfold W_tot
  calc ∑ idx : Fin 9, ∑ a : Fin 3, qExpR τ (A_helix l b idx a * A_helix l b idx a)
      ≤ ∑ _idx : Fin 9, ∑ _a : Fin 3, (64 / b ^ 2) :=
        Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun a _ =>
          ((le_abs_self _).trans (abs_qExpR_le_opNorm hτ _)).trans ((opNorm_mul_le _ _).trans
            ((mul_le_mul (A_helix_opNorm_le l hb0 hb1 idx a) (A_helix_opNorm_le l hb0 hb1 idx a)
              (opNorm_nonneg _) (by positivity)).trans_eq (by ring)))
    _ = 1728 / b ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma W_plus_le_bound (l : ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {τ : Mat l} (hτ : IsDensity τ) {q : ℕ} (hq : 2 * q ≤ V l) (hsupp : P_sec l q * τ = τ) :
    W_plus l b τ q ≤ 1728 / b ^ 2 := by
  have hsum := W_sum_eq_W_tot l b hτ hq hsupp
  have h0 : 0 ≤ W_stay l b τ q := W_sec_nonneg l b hτ q
  have hm : 0 ≤ W_minus l b τ q := W_sec_nonneg l b hτ (q + 1)
  linarith only [hsum, h0, hm, W_tot_le_bound l hb0 hb1 hτ]

private lemma W_minus_le_bound (l : ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {τ : Mat l} (hτ : IsDensity τ) {q : ℕ} (hq : 2 * q ≤ V l) (hsupp : P_sec l q * τ = τ) :
    W_minus l b τ q ≤ 1728 / b ^ 2 := by
  have hsum := W_sum_eq_W_tot l b hτ hq hsupp
  have hp : 0 ≤ W_plus l b τ q := by
    unfold W_plus; split_ifs; exact W_sec_nonneg l b hτ _; exact le_rfl
  have h0 : 0 ≤ W_stay l b τ q := W_sec_nonneg l b hτ q
  linarith only [hsum, hp, h0, W_tot_le_bound l hb0 hb1 hτ]

private lemma sum_inv_succ_le_one_add_log_succ (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 + Real.log ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
    rw [Real.log_div h1.ne' h2.ne'] at hlog
    have hdiff : ((N : ℝ) + 1) / ((N : ℝ) + 2) - 1 = -(1 / ((N : ℝ) + 2)) := by
      field_simp [h2.ne']; ring
    have hcast : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by push_cast; ring
    rw [hcast]; linarith only [ih, hlog, hdiff]

lemma sum_inv_succ_le_one_add_log (N : ℕ) :
    ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 + Real.log ((N : ℝ) + 1) := by
  cases N with
  | zero => simp
  | succ k =>
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    exact (sum_inv_succ_le_one_add_log_succ k).trans (by linarith only [Real.log_le_log h1 h2])

private lemma sum_inv_jVal_add_one_le (l a b : ℕ) (hb : b ≤ V l / 2 + 1) :
    ∑ k ∈ Finset.Ico a b, (1 : ℝ) / (jVal l k + 1) ≤ 1 + Real.log ((V l : ℝ) + 1) := by
  have hterm : ∀ k ∈ Finset.Ico a b,
      (1 : ℝ) / (jVal l k + 1) ≤ (1 : ℝ) / (((V l / 2 - k : ℕ) : ℝ) + 1) := by
    intro k hk
    have hk_le : k ≤ V l / 2 := by have := (Finset.mem_Ico.mp hk).2; omega
    have hpos : (0 : ℝ) < ((V l / 2 - k : ℕ) : ℝ) + 1 := by positivity
    have hle : ((V l / 2 - k : ℕ) : ℝ) + 1 ≤ jVal l k + 1 := by
      unfold jVal
      rw [Nat.cast_sub hk_le]
      have hdiv : (2 : ℝ) * ((V l / 2 : ℕ) : ℝ) ≤ (V l : ℝ) := by
        exact_mod_cast Nat.mul_div_le (V l) 2
      linarith only [hdiv]
    exact div_le_div_of_nonneg_left zero_le_one hpos hle
  let φ : ℕ → ℕ := fun k => V l / 2 - k
  have hφ_inj : Set.InjOn φ (Finset.Ico a b : Set ℕ) := by
    intro k1 h1 k2 h2 heq
    have hk1 : k1 ≤ V l / 2 := by have := (Finset.mem_Ico.mp (Finset.mem_coe.mp h1)).2; omega
    have hk2 : k2 ≤ V l / 2 := by have := (Finset.mem_Ico.mp (Finset.mem_coe.mp h2)).2; omega
    dsimp only [φ] at heq; omega
  have hφ_sub : (Finset.Ico a b).image φ ⊆ Finset.range (V l / 2 + 1) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩
    exact Finset.mem_range.mpr (by dsimp only [φ]; omega)
  calc ∑ k ∈ Finset.Ico a b, (1 : ℝ) / (jVal l k + 1)
      ≤ ∑ k ∈ Finset.Ico a b, (1 : ℝ) / (((φ k : ℕ) : ℝ) + 1) := Finset.sum_le_sum hterm
    _ = ∑ m ∈ (Finset.Ico a b).image φ, (1 : ℝ) / ((m : ℝ) + 1) :=
        (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) (fun x hx y hy h => hφ_inj hx hy h)).symm
    _ ≤ ∑ m ∈ Finset.range (V l / 2 + 1), (1 : ℝ) / ((m : ℝ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun _ _ _ => by positivity
    _ ≤ 1 + Real.log (((V l / 2 : ℕ) : ℝ) + 1) := sum_inv_succ_le_one_add_log_succ (V l / 2)
    _ ≤ 1 + Real.log ((V l : ℝ) + 1) := by
        have hle : ((V l / 2 : ℕ) : ℝ) + 1 ≤ (V l : ℝ) + 1 := by
          have : ((V l / 2 : ℕ) : ℝ) ≤ (V l : ℝ) := by exact_mod_cast Nat.div_le_self (V l) 2
          linarith only [this]
        linarith only [Real.log_le_log (by positivity : (0 : ℝ) < ((V l / 2 : ℕ) : ℝ) + 1) hle]

private lemma sectorF_le_of_log_bound (l : ℕ) {β b cW F_cap W_end W_start S_harm : ℝ}
    (hβ : 1 ≤ β) (hb0 : 0 < b) (hcW : 0 < cW)
    {q0 q p n : ℕ} (hq0 : 2 * q0 ≤ V l) (hq : 2 * q ≤ V l)
    (hn_le : (n : ℝ) ≤ (Int.natAbs ((p : ℤ) - (q0 : ℤ)) : ℝ))
    (hWend_pos : 0 < W_end) (hWend_le : W_end ≤ 1728 / b ^ 2)
    (hWstart_ge : cW ≤ W_start)
    (hS_le : S_harm ≤ 1 + Real.log ((V l : ℝ) + 1))
    (hlog : Real.log (Z_sec l β q0 / Z_sec l β q) ≤
      Real.log (W_end / W_start) +
      (15552 / (cW * b ^ 2)) * S_harm +
      (n : ℝ) * (β * (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4 * R l ^ 2))) :
    sectorF l β q ≤ sectorF l β q0 +
      Real.log (1728 / (b ^ 2 * cW)) / (β * R l) +
      15552 * (1 + Real.log ((V l : ℝ) + 1)) / (cW * b ^ 2 * β * R l) +
      ((Int.natAbs ((p : ℤ) - (q0 : ℤ)) : ℝ) / (V l : ℝ)) *
        (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4) := by
  have hβpos : 0 < β := by linarith only [hβ]
  have hRpos : 0 < R l := R_pos l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hβRpos : 0 < β * R l := mul_pos hβpos hRpos
  have hWstart_pos : 0 < W_start := lt_of_lt_of_le hcW hWstart_ge
  have hratio_le : W_end / W_start ≤ 1728 / (b ^ 2 * cW) := by
    calc W_end / W_start ≤ (1728 / b ^ 2) / W_start :=
          div_le_div_of_nonneg_right hWend_le hWstart_pos.le
      _ ≤ (1728 / b ^ 2) / cW :=
          div_le_div_of_nonneg_left (by positivity) hcW hWstart_ge
      _ = 1728 / (b ^ 2 * cW) := by rw [div_div]
  have hlogW : Real.log (W_end / W_start) ≤ Real.log (1728 / (b ^ 2 * cW)) :=
    Real.log_le_log (div_pos hWend_pos hWstart_pos) hratio_le
  have hharm : (15552 / (cW * b ^ 2)) * S_harm ≤
      15552 * (1 + Real.log ((V l : ℝ) + 1)) / (cW * b ^ 2) :=
    (mul_le_mul_of_nonneg_left hS_le (by positivity)).trans_eq (by ring)
  have hcomb : Real.log (Z_sec l β q0 / Z_sec l β q) ≤
      Real.log (1728 / (b ^ 2 * cW)) +
      15552 * (1 + Real.log ((V l : ℝ) + 1)) / (cW * b ^ 2) +
      (n : ℝ) * (β * (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4 * R l ^ 2)) := by
    linarith only [hlog, hlogW, hharm]
  have hdiv := div_le_div_of_nonneg_right hcomb hβRpos.le
  rw [← sectorF_sub_eq_log_ratio l hβpos hq0 hq] at hdiv
  have hstep3 : ((n : ℝ) * (β * (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4 * R l ^ 2))) /
        (β * R l) ≤
      ((Int.natAbs ((p : ℤ) - (q0 : ℤ)) : ℝ) / (V l : ℝ)) *
        (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4) := by
    have heq : ((n : ℝ) * (β * (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4 * R l ^ 2))) /
        (β * R l) =
        ((n : ℝ) / (V l : ℝ)) * (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4) := by
      rw [V_eq_R_pow l]; field_simp [hβpos.ne', hRpos.ne', hcW.ne', hb0.ne']
    rw [heq]
    have hcoeff : 0 ≤ (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4) := by positivity
    have h1 : ((n : ℝ) / (V l : ℝ)) * (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4) =
        ((n : ℝ) / (V l : ℝ)) * ((35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4)) := by ring
    have h2 : ((Int.natAbs ((p : ℤ) - (q0 : ℤ)) : ℝ) / (V l : ℝ)) *
          (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4) =
        ((Int.natAbs ((p : ℤ) - (q0 : ℤ)) : ℝ) / (V l : ℝ)) *
          ((35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hn_le hVpos.le) hcoeff
  have hsplit : (Real.log (1728 / (b ^ 2 * cW)) +
        15552 * (1 + Real.log ((V l : ℝ) + 1)) / (cW * b ^ 2) +
        (n : ℝ) * (β * (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4 * R l ^ 2))) /
        (β * R l) =
      Real.log (1728 / (b ^ 2 * cW)) / (β * R l) +
      15552 * (1 + Real.log ((V l : ℝ) + 1)) / (cW * b ^ 2 * β * R l) +
      ((n : ℝ) * (β * (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4 * R l ^ 2))) /
        (β * R l) := by
    field_simp [hβpos.ne', hRpos.ne', hcW.ne', hb0.ne']
  rw [hsplit] at hdiv
  linarith only [hdiv, hstep3]

private lemma log_W_balance_step (l : ℕ) {β b cW : ℝ}
    (hβpos : 0 < β) (hb0 : 0 < b) (hb1 : b ≤ 1) (hcW : 0 < cW)
    {k : ℕ} (hk : 2 * k ≤ V l)
    (hWp_ge : cW ≤ W_plus l b (tau_sec l β k) k)
    (hWm_ge : cW ≤ W_minus l b (tau_sec l β k) k) :
    Real.log (W_plus l b (tau_sec l β k) k / W_minus l b (tau_sec l β k) k) ≤
      (15552 / (cW * b ^ 2)) * ((1 : ℝ) / (jVal l k + 1)) ∧
    Real.log (W_minus l b (tau_sec l β k) k / W_plus l b (tau_sec l β k) k) ≤
      (15552 / (cW * b ^ 2)) * ((1 : ℝ) / (jVal l k + 1)) := by
  set Wp := W_plus l b (tau_sec l β k) k
  set Wm := W_minus l b (tau_sec l β k) k
  have hWp_pos : 0 < Wp := lt_of_lt_of_le hcW hWp_ge
  have hWm_pos : 0 < Wm := lt_of_lt_of_le hcW hWm_ge
  have hbal := (W_balance_bound l hb0 hb1 (tau_sec_dens l β hβpos hk) hk (tau_sec_supp l β k)).2
  have hj1_pos : 0 < jVal l k + 1 := by
    unfold jVal
    have : (2 * k : ℝ) ≤ V l := by exact_mod_cast hk
    linarith only [this]
  have hdiv_bd : |Wp - Wm| / cW ≤ (15552 / (cW * b ^ 2)) * ((1 : ℝ) / (jVal l k + 1)) :=
    (div_le_div_of_nonneg_right hbal hcW.le).trans_eq (by field_simp [hcW.ne', hb0.ne', hj1_pos.ne'])
  constructor
  · calc Real.log (Wp / Wm)
        ≤ Wp / Wm - 1 := Real.log_le_sub_one_of_pos (div_pos hWp_pos hWm_pos)
      _ = (Wp - Wm) / Wm := by field_simp [hWm_pos.ne']
      _ ≤ |Wp - Wm| / Wm := div_le_div_of_nonneg_right (le_abs_self _) hWm_pos.le
      _ ≤ |Wp - Wm| / cW := div_le_div_of_nonneg_left (abs_nonneg _) hcW hWm_ge
      _ ≤ (15552 / (cW * b ^ 2)) * ((1 : ℝ) / (jVal l k + 1)) := hdiv_bd
  · calc Real.log (Wm / Wp)
        ≤ Wm / Wp - 1 := Real.log_le_sub_one_of_pos (div_pos hWm_pos hWp_pos)
      _ = (Wm - Wp) / Wp := by field_simp [hWp_pos.ne']
      _ ≤ |Wp - Wm| / Wp := by
          refine div_le_div_of_nonneg_right ?_ hWp_pos.le
          rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ |Wp - Wm| / cW := div_le_div_of_nonneg_left (abs_nonneg _) hcW hWp_ge
      _ ≤ (15552 / (cW * b ^ 2)) * ((1 : ℝ) / (jVal l k + 1)) := hdiv_bd

private lemma relEnt_tau_sec_le_of_sectorF (l : ℕ) {β F_cap : ℝ}
    (hβpos : 0 < β) {k : ℕ} (hk : 2 * k ≤ V l) (hFk : sectorF l β k ≤ F_cap) :
    relEntGibbs (tau_sec_dens l β hβpos hk).hermitian (H_R_herm l) β ≤ F_cap * β * R l := by
  have hβR : 0 < β * R l := mul_pos hβpos (R_pos l)
  rw [tau_sec_relEnt l β hβpos hk]
  have hmul := mul_le_mul_of_nonneg_right hFk hβR.le
  unfold sectorF at hmul
  rw [div_mul_cancel₀ _ hβR.ne'] at hmul
  linarith only [hmul]

theorem sector_telescoping_upper_bound (l : ℕ) {β b cW F_cap : ℝ}
    (hβ : 1 ≤ β) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hcW : 0 < cW) (hcW_le : cW ≤ 1728 / b ^ 2) (hFcap : 0 ≤ F_cap)
    {q0 p : ℕ} (hq0 : 2 * q0 ≤ V l) (hp : 2 * p ≤ V l)
    (hF0 : sectorF l β q0 ≤ F_cap)
    (hbudget : sectorF l β q0 +
      Real.log (1728 / (b ^ 2 * cW)) / (β * R l) +
      15552 * (1 + Real.log ((V l : ℝ) + 1)) / (cW * b ^ 2 * β * R l) +
      ((Int.natAbs ((p : ℤ) - (q0 : ℤ)) : ℝ) / (V l : ℝ)) *
        (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4) ≤ F_cap)
    (hW_oracle : ∀ q : ℕ, min q0 p ≤ q → q ≤ max q0 p →
      sectorF l β q ≤ F_cap →
      ((1 ≤ q → cW ≤ W_plus l b (tau_sec l β q) q) ∧
       (2 * (q + 1) ≤ V l → cW ≤ W_minus l b (tau_sec l β q) q))) :
    sectorF l β p ≤ sectorF l β q0 +
      Real.log (1728 / (b ^ 2 * cW)) / (β * R l) +
      15552 * (1 + Real.log ((V l : ℝ) + 1)) / (cW * b ^ 2 * β * R l) +
      ((Int.natAbs ((p : ℤ) - (q0 : ℤ)) : ℝ) / (V l : ℝ)) *
        (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4) := by
  have hβpos : 0 < β := by linarith only [hβ]
  have hZ_pos : ∀ q, 2 * q ≤ V l → 0 < Z_sec l β q := fun q hq => sector_Z_pos l β hβpos hq
  have hRpos : 0 < R l := R_pos l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hb2pos : 0 < b ^ 2 := sq_pos_of_pos hb0
  rcases lt_trichotomy q0 p with hlt | rfl | hgt
  · have hnatAbs : Int.natAbs ((p : ℤ) - (q0 : ℤ)) = p - q0 := by
      have h : (p : ℤ) - (q0 : ℤ) = ((p - q0 : ℕ) : ℤ) := by omega
      rw [h]; simp
    have hWm0 : cW ≤ W_minus l b (tau_sec l β q0) q0 :=
      (hW_oracle q0 (min_le_left _ _) (le_max_left _ _) hF0).2 (by omega)
    have hWm0_pos : 0 < W_minus l b (tau_sec l β q0) q0 := lt_of_lt_of_le hcW hWm0
    have hind : ∀ n : ℕ, 1 ≤ n → n ≤ p - q0 →
        0 < W_plus l b (tau_sec l β (q0 + n)) (q0 + n) ∧
        Real.log (Z_sec l β q0 / Z_sec l β (q0 + n)) ≤
          Real.log (W_plus l b (tau_sec l β (q0 + n)) (q0 + n) / W_minus l b (tau_sec l β q0) q0) +
          (15552 / (cW * b ^ 2)) *
            (∑ k ∈ Finset.Ico (q0 + 1) (q0 + n), (1 : ℝ) / (jVal l k + 1)) +
          (n : ℝ) * (β * (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4 * R l ^ 2)) := by
      intro n
      induction n with
      | zero => intro h1; omega
      | succ n ih =>
        intro _ hle
        cases n with
        | zero =>
          simp only [zero_add]
          have hq1 : 2 * (q0 + 1) ≤ V l := by omega
          have hrel0 := relEnt_tau_sec_le_of_sectorF l hβpos hq0 hF0
          have hj := adjacent_sector_jensen_bound l hβ hFcap hb0 hb1 hq0 hq1 hrel0 hWm0_pos
          have hWp1_eq : W_plus l b (tau_sec l β (q0 + 1)) (q0 + 1) =
              W_sec l b (tau_sec l β (q0 + 1)) q0 := by
            unfold W_plus; rw [if_pos (by omega)]; simp
          rw [hWp1_eq]
          refine ⟨hj.1, ?_⟩
          have herr : β * (35100000000 * Real.sqrt (F_cap + 10)) /
                (W_sec l b (tau_sec l β q0) (q0 + 1) * b ^ 4 * R l ^ 2) ≤
              β * (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4 * R l ^ 2) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWm0 (by positivity))
              (by positivity)
          have hico0 : Finset.Ico (q0 + 1) (q0 + 1) = ∅ := by simp
          rw [hico0, Finset.sum_empty, mul_zero, add_zero, Nat.cast_one, one_mul]
          unfold W_minus
          linarith only [hj.2, herr]
        | succ m =>
          rcases ih (by omega) (by omega) with ⟨hWpk_pos, hlogk⟩
          set k := q0 + (m + 1) with hk_def
          have hk_le : 2 * k ≤ V l := by omega
          have hk1_le : 2 * (k + 1) ≤ V l := by omega
          have hFk_le : sectorF l β k ≤ F_cap := by
            have h1 := sectorF_le_of_log_bound l hβ hb0 hcW hq0 hk_le
              (by rw [hnatAbs]; exact_mod_cast (by omega : m + 1 ≤ p - q0))
              hWpk_pos
              (W_plus_le_bound l hb0 hb1 (tau_sec_dens l β hβpos hk_le) hk_le (tau_sec_supp l β k))
              hWm0 (sum_inv_jVal_add_one_le l (q0 + 1) k (by omega)) hlogk
            linarith only [h1, hbudget]
          have hor := hW_oracle k (by rw [min_eq_left hlt.le]; omega)
            (by rw [max_eq_right hlt.le]; omega) hFk_le
          have hWpk_ge : cW ≤ W_plus l b (tau_sec l β k) k := hor.1 (by omega)
          have hWmk_ge : cW ≤ W_minus l b (tau_sec l β k) k := hor.2 hk1_le
          have hWmk_pos : 0 < W_minus l b (tau_sec l β k) k := lt_of_lt_of_le hcW hWmk_ge
          have hrelk := relEnt_tau_sec_le_of_sectorF l hβpos hk_le hFk_le
          have hj := adjacent_sector_jensen_bound l hβ hFcap hb0 hb1 hk_le hk1_le hrelk hWmk_pos
          have hWpk1_eq : W_plus l b (tau_sec l β (k + 1)) (k + 1) =
              W_sec l b (tau_sec l β (k + 1)) k := by
            unfold W_plus; rw [if_pos (by omega)]; simp
          have hk1_id : q0 + (m + 1 + 1) = k + 1 := by omega
          rw [hk1_id]
          refine ⟨by rw [hWpk1_eq]; exact hj.1, ?_⟩
          have hWpk1_pos : 0 < W_plus l b (tau_sec l β (k + 1)) (k + 1) := by
            rw [hWpk1_eq]; exact hj.1
          have hZ_tel : Real.log (Z_sec l β q0 / Z_sec l β (k + 1)) =
              Real.log (Z_sec l β q0 / Z_sec l β k) + Real.log (Z_sec l β k / Z_sec l β (k + 1)) := by
            rw [Real.log_div (hZ_pos q0 hq0).ne' (hZ_pos (k + 1) hk1_le).ne',
              Real.log_div (hZ_pos q0 hq0).ne' (hZ_pos k hk_le).ne',
              Real.log_div (hZ_pos k hk_le).ne' (hZ_pos (k + 1) hk1_le).ne']
            ring
          have hW_tel : Real.log (W_plus l b (tau_sec l β k) k / W_minus l b (tau_sec l β q0) q0) +
                Real.log (W_plus l b (tau_sec l β (k + 1)) (k + 1) / W_minus l b (tau_sec l β k) k) =
              Real.log (W_plus l b (tau_sec l β (k + 1)) (k + 1) / W_minus l b (tau_sec l β q0) q0) +
                Real.log (W_plus l b (tau_sec l β k) k / W_minus l b (tau_sec l β k) k) := by
            rw [Real.log_div hWpk_pos.ne' hWm0_pos.ne', Real.log_div hWpk1_pos.ne' hWmk_pos.ne',
              Real.log_div hWpk1_pos.ne' hWm0_pos.ne', Real.log_div hWpk_pos.ne' hWmk_pos.ne']
            ring
          have hbal_k := (log_W_balance_step l hβpos hb0 hb1 hcW hk_le hWpk_ge hWmk_ge).1
          have herr_k : β * (35100000000 * Real.sqrt (F_cap + 10)) /
                (W_sec l b (tau_sec l β k) (k + 1) * b ^ 4 * R l ^ 2) ≤
              β * (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4 * R l ^ 2) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWmk_ge (by positivity))
              (by positivity)
          have hico_step : ∑ j ∈ Finset.Ico (q0 + 1) (k + 1), (1 : ℝ) / (jVal l j + 1) =
              (1 : ℝ) / (jVal l k + 1) +
                ∑ j ∈ Finset.Ico (q0 + 1) k, (1 : ℝ) / (jVal l j + 1) := by
            have hins : Finset.Ico (q0 + 1) (k + 1) = insert k (Finset.Ico (q0 + 1) k) := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hins, Finset.sum_insert (by simp)]
          have hstep_log : Real.log (Z_sec l β k / Z_sec l β (k + 1)) ≤
              Real.log (W_plus l b (tau_sec l β (k + 1)) (k + 1) / W_minus l b (tau_sec l β k) k) +
              β * (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4 * R l ^ 2) := by
            rw [hWpk1_eq]; unfold W_minus; linarith only [hj.2, herr_k]
          have hcast_n : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hZ_tel, hico_step, mul_add, hcast_n, add_mul, one_mul]
          linarith only [hlogk, hstep_log, hW_tel, hbal_k]
    rcases hind (p - q0) (by omega) le_rfl with ⟨hWpp_pos, hlogp⟩
    have hq0p : q0 + (p - q0) = p := by omega
    rw [hq0p] at hWpp_pos hlogp
    exact sectorF_le_of_log_bound l hβ hb0 hcW hq0 hp (by rw [hnatAbs])
      hWpp_pos (W_plus_le_bound l hb0 hb1 (tau_sec_dens l β hβpos hp) hp (tau_sec_supp l β p))
      hWm0 (sum_inv_jVal_add_one_le l (q0 + 1) p (by omega)) hlogp
  · have h1_le : 1 ≤ 1728 / (b ^ 2 * cW) :=
      (one_le_div (mul_pos hb2pos hcW)).mpr (by
        have h := (le_div_iff₀ hb2pos).mp hcW_le; linarith only [h])
    have ht1 : 0 ≤ Real.log (1728 / (b ^ 2 * cW)) / (β * R l) :=
      div_nonneg (Real.log_nonneg h1_le) (mul_pos hβpos hRpos).le
    have ht2 : 0 ≤ 15552 * (1 + Real.log ((V l : ℝ) + 1)) / (cW * b ^ 2 * β * R l) := by
      have hlogV : 0 ≤ Real.log ((V l : ℝ) + 1) := Real.log_nonneg (by linarith only [hVpos])
      positivity
    have ht3 : 0 ≤ ((Int.natAbs ((q0 : ℤ) - (q0 : ℤ)) : ℝ) / (V l : ℝ)) *
        (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4) := by positivity
    linarith only [ht1, ht2, ht3]
  · have hnatAbs : Int.natAbs ((p : ℤ) - (q0 : ℤ)) = q0 - p := by
      have h : (p : ℤ) - (q0 : ℤ) = -((q0 - p : ℕ) : ℤ) := by omega
      rw [h]; simp
    have hWp0 : cW ≤ W_plus l b (tau_sec l β q0) q0 :=
      (hW_oracle q0 (min_le_left _ _) (le_max_left _ _) hF0).1 (by omega)
    have hWp0_pos : 0 < W_plus l b (tau_sec l β q0) q0 := lt_of_lt_of_le hcW hWp0
    have hind : ∀ n : ℕ, 1 ≤ n → n ≤ q0 - p →
        0 < W_minus l b (tau_sec l β (q0 - n)) (q0 - n) ∧
        Real.log (Z_sec l β q0 / Z_sec l β (q0 - n)) ≤
          Real.log (W_minus l b (tau_sec l β (q0 - n)) (q0 - n) / W_plus l b (tau_sec l β q0) q0) +
          (15552 / (cW * b ^ 2)) *
            (∑ k ∈ Finset.Ico (q0 - n + 1) q0, (1 : ℝ) / (jVal l k + 1)) +
          (n : ℝ) * (β * (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4 * R l ^ 2)) := by
      intro n
      induction n with
      | zero => intro h1; omega
      | succ n ih =>
        intro _ hle
        cases n with
        | zero =>
          simp only [zero_add]
          have hq1 : 2 * (q0 - 1) ≤ V l := by omega
          have hrel0 := relEnt_tau_sec_le_of_sectorF l hβpos hq0 hF0
          have hWp0_eq : W_plus l b (tau_sec l β q0) q0 = W_sec l b (tau_sec l β q0) (q0 - 1) := by
            unfold W_plus; rw [if_pos (by omega)]
          have hW0_pos : 0 < W_sec l b (tau_sec l β q0) (q0 - 1) := by rwa [← hWp0_eq]
          have hj := adjacent_sector_jensen_bound l hβ hFcap hb0 hb1 hq0 hq1 hrel0 hW0_pos
          have hWm1_eq : W_minus l b (tau_sec l β (q0 - 1)) (q0 - 1) =
              W_sec l b (tau_sec l β (q0 - 1)) q0 := by
            unfold W_minus; rw [show q0 - 1 + 1 = q0 by omega]
          rw [hWm1_eq, hWp0_eq]
          refine ⟨hj.1, ?_⟩
          have herr : β * (35100000000 * Real.sqrt (F_cap + 10)) /
                (W_sec l b (tau_sec l β q0) (q0 - 1) * b ^ 4 * R l ^ 2) ≤
              β * (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4 * R l ^ 2) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by rwa [← hWp0_eq]) (by positivity)) (by positivity)
          have hico0 : Finset.Ico (q0 - 1 + 1) q0 = ∅ := by
            rw [show q0 - 1 + 1 = q0 by omega]; simp
          rw [hico0, Finset.sum_empty, mul_zero, add_zero, Nat.cast_one, one_mul]
          linarith only [hj.2, herr]
        | succ m =>
          rcases ih (by omega) (by omega) with ⟨hWmk_pos, hlogk⟩
          set k := q0 - (m + 1) with hk_def
          have hk_le : 2 * k ≤ V l := by omega
          have hk1_le : 2 * (k - 1) ≤ V l := by omega
          have hFk_le : sectorF l β k ≤ F_cap := by
            have h1 := sectorF_le_of_log_bound l hβ hb0 hcW hq0 hk_le
              (by rw [hnatAbs]; exact_mod_cast (by omega : m + 1 ≤ q0 - p))
              hWmk_pos
              (W_minus_le_bound l hb0 hb1 (tau_sec_dens l β hβpos hk_le) hk_le (tau_sec_supp l β k))
              hWp0 (sum_inv_jVal_add_one_le l (k + 1) q0 (by omega)) hlogk
            linarith only [h1, hbudget]
          have hor := hW_oracle k (by rw [min_eq_right hgt.le]; omega)
            (by rw [max_eq_left hgt.le]; omega) hFk_le
          have hWpk_ge : cW ≤ W_plus l b (tau_sec l β k) k := hor.1 (by omega)
          have hWmk_ge : cW ≤ W_minus l b (tau_sec l β k) k := hor.2 (by omega)
          have hWpk_pos : 0 < W_plus l b (tau_sec l β k) k := lt_of_lt_of_le hcW hWpk_ge
          have hWpk_eq : W_plus l b (tau_sec l β k) k = W_sec l b (tau_sec l β k) (k - 1) := by
            unfold W_plus; rw [if_pos (by omega)]
          have hWpk_pos' : 0 < W_sec l b (tau_sec l β k) (k - 1) := by rwa [← hWpk_eq]
          have hrelk := relEnt_tau_sec_le_of_sectorF l hβpos hk_le hFk_le
          have hj := adjacent_sector_jensen_bound l hβ hFcap hb0 hb1 hk_le hk1_le hrelk hWpk_pos'
          have hWmk1_eq : W_minus l b (tau_sec l β (k - 1)) (k - 1) =
              W_sec l b (tau_sec l β (k - 1)) k := by
            unfold W_minus; rw [show k - 1 + 1 = k by omega]
          have hk1_id : q0 - (m + 1 + 1) = k - 1 := by omega
          rw [hk1_id]
          refine ⟨by rw [hWmk1_eq]; exact hj.1, ?_⟩
          have hWmk1_pos : 0 < W_minus l b (tau_sec l β (k - 1)) (k - 1) := by
            rw [hWmk1_eq]; exact hj.1
          have hZ_tel : Real.log (Z_sec l β q0 / Z_sec l β (k - 1)) =
              Real.log (Z_sec l β q0 / Z_sec l β k) + Real.log (Z_sec l β k / Z_sec l β (k - 1)) := by
            rw [Real.log_div (hZ_pos q0 hq0).ne' (hZ_pos (k - 1) hk1_le).ne',
              Real.log_div (hZ_pos q0 hq0).ne' (hZ_pos k hk_le).ne',
              Real.log_div (hZ_pos k hk_le).ne' (hZ_pos (k - 1) hk1_le).ne']
            ring
          have hW_tel : Real.log (W_minus l b (tau_sec l β k) k / W_plus l b (tau_sec l β q0) q0) +
                Real.log (W_minus l b (tau_sec l β (k - 1)) (k - 1) / W_plus l b (tau_sec l β k) k) =
              Real.log (W_minus l b (tau_sec l β (k - 1)) (k - 1) / W_plus l b (tau_sec l β q0) q0) +
                Real.log (W_minus l b (tau_sec l β k) k / W_plus l b (tau_sec l β k) k) := by
            rw [Real.log_div hWmk_pos.ne' hWp0_pos.ne', Real.log_div hWmk1_pos.ne' hWpk_pos.ne',
              Real.log_div hWmk1_pos.ne' hWp0_pos.ne', Real.log_div hWmk_pos.ne' hWpk_pos.ne']
            ring
          have hbal_k := (log_W_balance_step l hβpos hb0 hb1 hcW hk_le hWpk_ge hWmk_ge).2
          have herr_k : β * (35100000000 * Real.sqrt (F_cap + 10)) /
                (W_sec l b (tau_sec l β k) (k - 1) * b ^ 4 * R l ^ 2) ≤
              β * (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4 * R l ^ 2) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by rwa [← hWpk_eq]) (by positivity)) (by positivity)
          have hico_step : ∑ j ∈ Finset.Ico (k - 1 + 1) q0, (1 : ℝ) / (jVal l j + 1) =
              (1 : ℝ) / (jVal l k + 1) +
                ∑ j ∈ Finset.Ico (k + 1) q0, (1 : ℝ) / (jVal l j + 1) := by
            have hins : Finset.Ico (k - 1 + 1) q0 = insert k (Finset.Ico (k + 1) q0) := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hins, Finset.sum_insert (by simp)]
          have hstep_log : Real.log (Z_sec l β k / Z_sec l β (k - 1)) ≤
              Real.log (W_minus l b (tau_sec l β (k - 1)) (k - 1) / W_plus l b (tau_sec l β k) k) +
              β * (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4 * R l ^ 2) := by
            rw [hWmk1_eq, hWpk_eq]; linarith only [hj.2, herr_k]
          have hcast_n : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hZ_tel, hico_step, mul_add, hcast_n, add_mul, one_mul]
          linarith only [hlogk, hstep_log, hW_tel, hbal_k]
    rcases hind (q0 - p) (by omega) le_rfl with ⟨hWmp_pos, hlogp⟩
    have hq0p : q0 - (q0 - p) = p := by omega
    rw [hq0p] at hWmp_pos hlogp
    exact sectorF_le_of_log_bound l hβ hb0 hcW hq0 hp (by rw [hnatAbs])
      hWmp_pos (W_minus_le_bound l hb0 hb1 (tau_sec_dens l β hβpos hp) hp (tau_sec_supp l β p))
      hWp0 (sum_inv_jVal_add_one_le l (p + 1) q0 (by omega)) hlogp

end SectorTelescoping

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallUniformity

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy hiding Amb Ed S

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless

/-! ## Section 1: Elementary Diagonal Squeeze, Swap Isometry, and Equal-Area Deformation -/


private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma exp_quarter_le_two : Real.exp (1 / 4 : ℝ) ≤ 2 :=
  (Real.exp_le_exp.mpr (by norm_num)).trans exp_half_lt_two.le

private lemma half_le_exp_neg_quarter : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
  rw [one_div]
  exact inv_anti₀ hpos exp_quarter_le_two

/-- Diagonal area-preserving squeeze `diag(e^t, e^{-t}, 1, ..., 1)` on `Ed d`. -/
noncomputable def diagExpEquiv (d : ℕ) (hd : 2 ≤ d) (t : ℝ) : Ed d ≃L[ℝ] Ed d :=
  let f : Ed d →ₗ[ℝ] Ed d :=
    { toFun := fun u => WithLp.toLp 2 (fun i : Fin d =>
        if i = ⟨0, by omega⟩ then Real.exp t * u i
        else if i = ⟨1, by omega⟩ then Real.exp (-t) * u i
        else u i)
      map_add' := fun u v => by
        ext i
        change (if i = ⟨0, by omega⟩ then Real.exp t * (u i + v i)
          else if i = ⟨1, by omega⟩ then Real.exp (-t) * (u i + v i)
          else u i + v i) =
          (if i = ⟨0, by omega⟩ then Real.exp t * u i
          else if i = ⟨1, by omega⟩ then Real.exp (-t) * u i
          else u i) +
          (if i = ⟨0, by omega⟩ then Real.exp t * v i
          else if i = ⟨1, by omega⟩ then Real.exp (-t) * v i
          else v i)
        split_ifs <;> ring
      map_smul' := fun c u => by
        ext i; simp only [RingHom.id_apply]
        change (if i = ⟨0, by omega⟩ then Real.exp t * (c * u i)
          else if i = ⟨1, by omega⟩ then Real.exp (-t) * (c * u i)
          else c * u i) = c * (if i = ⟨0, by omega⟩ then Real.exp t * u i
          else if i = ⟨1, by omega⟩ then Real.exp (-t) * u i
          else u i)
        split_ifs <;> ring }
  let g : Ed d →ₗ[ℝ] Ed d :=
    { toFun := fun u => WithLp.toLp 2 (fun i : Fin d =>
        if i = ⟨0, by omega⟩ then Real.exp (-t) * u i
        else if i = ⟨1, by omega⟩ then Real.exp t * u i
        else u i)
      map_add' := fun u v => by
        ext i
        change (if i = ⟨0, by omega⟩ then Real.exp (-t) * (u i + v i)
          else if i = ⟨1, by omega⟩ then Real.exp t * (u i + v i)
          else u i + v i) =
          (if i = ⟨0, by omega⟩ then Real.exp (-t) * u i
          else if i = ⟨1, by omega⟩ then Real.exp t * u i
          else u i) +
          (if i = ⟨0, by omega⟩ then Real.exp (-t) * v i
          else if i = ⟨1, by omega⟩ then Real.exp t * v i
          else v i)
        split_ifs <;> ring
      map_smul' := fun c u => by
        ext i; simp only [RingHom.id_apply]
        change (if i = ⟨0, by omega⟩ then Real.exp (-t) * (c * u i)
          else if i = ⟨1, by omega⟩ then Real.exp t * (c * u i)
          else c * u i) = c * (if i = ⟨0, by omega⟩ then Real.exp (-t) * u i
          else if i = ⟨1, by omega⟩ then Real.exp t * u i
          else u i)
        split_ifs <;> ring }
  have hfg : ∀ u : Ed d, g (f u) = u := fun u => by
    ext i
    change (if i = ⟨0, by omega⟩ then Real.exp (-t) * (if i = ⟨0, by omega⟩ then Real.exp t * u i
        else if i = ⟨1, by omega⟩ then Real.exp (-t) * u i else u i)
      else if i = ⟨1, by omega⟩ then Real.exp t * (if i = ⟨0, by omega⟩ then Real.exp t * u i
        else if i = ⟨1, by omega⟩ then Real.exp (-t) * u i else u i)
      else if i = ⟨0, by omega⟩ then Real.exp t * u i
        else if i = ⟨1, by omega⟩ then Real.exp (-t) * u i else u i) = u i
    split_ifs <;> simp [← mul_assoc, ← Real.exp_add]
  have hgf : ∀ u : Ed d, f (g u) = u := fun u => by
    ext i
    change (if i = ⟨0, by omega⟩ then Real.exp t * (if i = ⟨0, by omega⟩ then Real.exp (-t) * u i
        else if i = ⟨1, by omega⟩ then Real.exp t * u i else u i)
      else if i = ⟨1, by omega⟩ then Real.exp (-t) * (if i = ⟨0, by omega⟩ then Real.exp (-t) * u i
        else if i = ⟨1, by omega⟩ then Real.exp t * u i else u i)
      else if i = ⟨0, by omega⟩ then Real.exp (-t) * u i
        else if i = ⟨1, by omega⟩ then Real.exp t * u i else u i) = u i
    split_ifs <;> simp [← mul_assoc, ← Real.exp_add]
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofLinearMap f g (LinearMap.ext hgf) (LinearMap.ext hfg))

lemma diagExpEquiv_apply {d : ℕ} (hd : 2 ≤ d) (t : ℝ) (u : Ed d) (i : Fin d) :
    (diagExpEquiv d hd t u) i =
      if i = ⟨0, by omega⟩ then Real.exp t * u i
      else if i = ⟨1, by omega⟩ then Real.exp (-t) * u i
      else u i := rfl

lemma diagExpEquiv_zero {d : ℕ} (hd : 2 ≤ d) (u : Ed d) :
    diagExpEquiv d hd 0 u = u := by
  ext i; rw [diagExpEquiv_apply]; split_ifs <;> simp

lemma diagExpEquiv_symm {d : ℕ} (hd : 2 ≤ d) (t : ℝ) (u : Ed d) :
    (diagExpEquiv d hd t).symm u = diagExpEquiv d hd (-t) u := by
  ext i; change (if i = ⟨0, by omega⟩ then Real.exp (-t) * u i
    else if i = ⟨1, by omega⟩ then Real.exp t * u i else u i) = _
  rw [diagExpEquiv_apply, neg_neg]

lemma diagExpEquiv_add {d : ℕ} (hd : 2 ≤ d) (s t : ℝ) (u : Ed d) :
    diagExpEquiv d hd s (diagExpEquiv d hd t u) = diagExpEquiv d hd (s + t) u := by
  ext i; simp_rw [diagExpEquiv_apply]
  by_cases h0 : i = ⟨0, by omega⟩
  · subst h0; simp only [ite_true, ← mul_assoc, ← Real.exp_add]
  · by_cases h1 : i = ⟨1, by omega⟩
    · subst h1
      have h10 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
      simp only [h10, ite_false, ite_true, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    · simp only [h0, h1, ite_false]

lemma diagExpEquiv_det {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    |LinearMap.det (diagExpEquiv d hd t).toLinearMap| = 1 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let w : Fin d → ℝ := fun i =>
    if i = ⟨0, by omega⟩ then Real.exp t else if i = ⟨1, by omega⟩ then Real.exp (-t) else 1
  have hmat : LinearMap.toMatrix b b (diagExpEquiv d hd t).toLinearMap = Matrix.diagonal w := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    change (diagExpEquiv d hd t (EuclideanSpace.single j (1 : ℝ))) i = _
    rw [diagExpEquiv_apply]
    by_cases hij : i = j
    · subst hij
      simp only [EuclideanSpace.single, PiLp.single_apply, ite_true, mul_one, w]
    · simp only [EuclideanSpace.single, PiLp.single_apply, hij, ite_false, mul_zero, ite_self]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
  have hprod : ∏ i : Fin d, w i = 1 := by
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hmem0 : (⟨0, by omega⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
    have hmem1 : (⟨1, by omega⟩ : Fin d) ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin d)) :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hmem0, ← Finset.mul_prod_erase _ _ hmem1]
    have hrest : ∏ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, w i = 1 :=
      Finset.prod_eq_one fun i hi => by
        have h1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
        have h0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [w, h0, h1]
    rw [hrest, mul_one]
    simp [w, h01.symm, ← Real.exp_add]
  rw [hprod, abs_one]

lemma diagExpEquiv_norm_le_exp {d : ℕ} (hd : 2 ≤ d) (t : ℝ) (u : Ed d) :
    Real.exp (-|t|) * ‖u‖ ≤ ‖diagExpEquiv d hd t u‖ ∧ ‖diagExpEquiv d hd t u‖ ≤ Real.exp |t| * ‖u‖ := by
  have hup : ∀ (τ : ℝ) (v : Ed d), ‖diagExpEquiv d hd τ v‖ ≤ Real.exp |τ| * ‖v‖ := fun τ v => by
    have hsq : ‖diagExpEquiv d hd τ v‖ ^ 2 ≤ (Real.exp |τ| * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [diagExpEquiv_apply]
      have h1 : Real.exp τ ≤ Real.exp |τ| := Real.exp_le_exp.mpr (le_abs_self τ)
      have h2 : Real.exp (-τ) ≤ Real.exp |τ| := Real.exp_le_exp.mpr (neg_le_abs τ)
      have h3 : (1 : ℝ) ≤ Real.exp |τ| := Real.one_le_exp (abs_nonneg τ)
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [Real.exp_pos τ, Real.exp_pos |τ|]) h1) (sq_nonneg _)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [Real.exp_pos (-τ), Real.exp_pos |τ|]) h2) (sq_nonneg _)
      · exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h3)
    nlinarith [norm_nonneg (diagExpEquiv d hd τ v), mul_nonneg (Real.exp_pos |τ|).le (norm_nonneg v)]
  refine ⟨?_, hup t u⟩
  have hinv := hup (-t) (diagExpEquiv d hd t u)
  rw [diagExpEquiv_add, neg_add_cancel, diagExpEquiv_zero, abs_neg] at hinv
  rw [Real.exp_neg]
  have he : 0 < Real.exp |t| := Real.exp_pos |t|
  calc (Real.exp |t|)⁻¹ * ‖u‖ ≤ (Real.exp |t|)⁻¹ * (Real.exp |t| * ‖diagExpEquiv d hd t u‖) :=
        mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr he.le)
    _ = ‖diagExpEquiv d hd t u‖ := by field_simp [he.ne']

lemma diagExpEquiv_bilip {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : |t| ≤ 1 / 4) (u : Ed d) :
    (1 / 2) * ‖u‖ ≤ ‖diagExpEquiv d hd t u‖ ∧ ‖diagExpEquiv d hd t u‖ ≤ 2 * ‖u‖ := by
  obtain ⟨hlo, hhi⟩ := diagExpEquiv_norm_le_exp hd t u
  have h1 : Real.exp |t| ≤ 2 := (Real.exp_le_exp.mpr ht).trans exp_quarter_le_two
  have h2 : (1 / 2 : ℝ) ≤ Real.exp (-|t|) := half_le_exp_neg_quarter.trans (Real.exp_le_exp.mpr (by linarith))
  exact ⟨(mul_le_mul_of_nonneg_right h2 (norm_nonneg u)).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg u))⟩

/-- Rank-2 diagonal traceless operator `diag(1, -1, 0, ..., 0)` on `Ed d`. -/
noncomputable def rankTwoCLM (d : ℕ) (hd : 2 ≤ d) : Ed d →L[ℝ] Ed d :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 (fun i : Fin d =>
        if i = ⟨0, by omega⟩ then u i else if i = ⟨1, by omega⟩ then -u i else 0)
      map_add' := fun u v => by
        ext i
        change (if i = ⟨0, by omega⟩ then u i + v i
          else if i = ⟨1, by omega⟩ then -(u i + v i) else 0) =
          (if i = ⟨0, by omega⟩ then u i else if i = ⟨1, by omega⟩ then -u i else 0) +
          (if i = ⟨0, by omega⟩ then v i else if i = ⟨1, by omega⟩ then -v i else 0)
        split_ifs <;> ring
      map_smul' := fun c u => by
        ext i; simp only [RingHom.id_apply]
        change (if i = ⟨0, by omega⟩ then c * u i
          else if i = ⟨1, by omega⟩ then -(c * u i) else 0) =
          c * (if i = ⟨0, by omega⟩ then u i else if i = ⟨1, by omega⟩ then -u i else 0)
        split_ifs <;> ring }
    1 fun u => by
      rw [one_mul]
      change ‖(WithLp.toLp 2 (fun i : Fin d =>
          if i = ⟨0, by omega⟩ then u i else if i = ⟨1, by omega⟩ then -u i else 0) : Ed d)‖ ≤ ‖u‖
      have hsq : ‖(WithLp.toLp 2 (fun i : Fin d =>
          if i = ⟨0, by omega⟩ then u i else if i = ⟨1, by omega⟩ then -u i else 0) : Ed d)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ => ?_
        change ‖if i = ⟨0, by omega⟩ then u i else if i = ⟨1, by omega⟩ then -u i else 0‖ ^ 2 ≤ ‖u i‖ ^ 2
        split_ifs <;> simp [sq_nonneg]
      nlinarith [norm_nonneg u, norm_nonneg (WithLp.toLp 2 (fun i : Fin d =>
        if i = ⟨0, by omega⟩ then u i else if i = ⟨1, by omega⟩ then -u i else 0) : Ed d)]

lemma rankTwoCLM_apply {d : ℕ} (hd : 2 ≤ d) (u : Ed d) (i : Fin d) :
    (rankTwoCLM d hd u) i =
      if i = ⟨0, by omega⟩ then u i else if i = ⟨1, by omega⟩ then -u i else 0 := rfl

lemma rankTwoCLM_opNorm_le_one {d : ℕ} (hd : 2 ≤ d) : ‖rankTwoCLM d hd‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    have hsq : ‖rankTwoCLM d hd u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [rankTwoCLM_apply]; split_ifs <;> simp [sq_nonneg]
    nlinarith [norm_nonneg (rankTwoCLM d hd u), norm_nonneg u]

/-- Ambient lift of `rankTwoCLM` via a tangent frame `U : Ed d →ₗᵢ[ℝ] Amb d`. -/
noncomputable def rankTwoAmb (d : ℕ) (hd : 2 ≤ d) (U : Ed d →ₗᵢ[ℝ] Amb d) : Amb d →L[ℝ] Amb d :=
  U.toContinuousLinearMap.comp ((rankTwoCLM d hd).comp (ContinuousLinearMap.adjoint U.toContinuousLinearMap))

lemma rankTwoAmb_apply_U {d : ℕ} (hd : 2 ≤ d) (U : Ed d →ₗᵢ[ℝ] Amb d) (u : Ed d) :
    rankTwoAmb d hd U (U u) = U (rankTwoCLM d hd u) := by
  dsimp only [rankTwoAmb]; simp only [ContinuousLinearMap.comp_apply]
  change U (rankTwoCLM d hd (ContinuousLinearMap.adjoint U.toContinuousLinearMap (U u))) = _
  rw [Part4aEqualAreaAndDiv.adjoint_U_apply_U]

lemma rankTwoAmb_apply_z {d : ℕ} (hd : 2 ≤ d) {z : Amb d} {U : Ed d →ₗᵢ[ℝ] Amb d}
    (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) : rankTwoAmb d hd U z = 0 := by
  dsimp only [rankTwoAmb]; simp only [ContinuousLinearMap.comp_apply]
  rw [Part4aEqualAreaAndDiv.adjoint_U_apply_z z U hUz, map_zero, map_zero]

lemma rankTwoAmb_opNorm_le_one {d : ℕ} (hd : 2 ≤ d) (U : Ed d →ₗᵢ[ℝ] Amb d) :
    ‖rankTwoAmb d hd U‖ ≤ 1 := by
  have h1 : ‖U.toContinuousLinearMap‖ ≤ 1 := U.norm_toContinuousLinearMap_le
  have h2 : ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact h1
  have h3 : ‖rankTwoCLM d hd‖ ≤ 1 := rankTwoCLM_opNorm_le_one hd
  calc ‖rankTwoAmb d hd U‖
      ≤ ‖U.toContinuousLinearMap‖ * ‖(rankTwoCLM d hd).comp (ContinuousLinearMap.adjoint U.toContinuousLinearMap)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖rankTwoCLM d hd‖ * ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap‖) :=
        mul_le_mul h1 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (1 * 1) := mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (norm_nonneg _) zero_le_one) zero_le_one
    _ = 1 := by norm_num

lemma hasDerivAt_diagExpEquiv {d : ℕ} (hd : 2 ≤ d) (t : ℝ) (u : Ed d) :
    HasDerivAt (fun τ => diagExpEquiv d hd τ u) (rankTwoCLM d hd (diagExpEquiv d hd t u)) t := by
  let e : Ed d ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  have hcomp : (fun τ => diagExpEquiv d hd τ u) = e.symm ∘ (fun τ i => (diagExpEquiv d hd τ u) i) := rfl
  rw [hcomp]
  have hpi : HasDerivAt (fun τ i => (diagExpEquiv d hd τ u) i)
      (fun i => (rankTwoCLM d hd (diagExpEquiv d hd t u)) i) t := by
    rw [hasDerivAt_pi]
    intro i
    simp_rw [diagExpEquiv_apply, rankTwoCLM_apply, diagExpEquiv_apply]
    split_ifs with h0 h1
    · simpa using (Real.hasDerivAt_exp t).mul_const (u i)
    · simpa [neg_mul] using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul_const (u i)
    · exact hasDerivAt_const t (u i)
  exact e.symm.hasFDerivAt.comp_hasDerivAt t hpi

lemma contDiff_diagExpEquiv_uncurry {d : ℕ} (hd : 2 ≤ d) :
    ContDiff ℝ ∞ (fun p : ℝ × Ed d => diagExpEquiv d hd p.1 p.2) := by
  let e : Ed d ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  change ContDiff ℝ ∞ (e.symm ∘ fun (p : ℝ × Ed d) (i : Fin d) => (diagExpEquiv d hd p.1 p.2) i)
  refine e.symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  simp_rw [diagExpEquiv_apply]
  split_ifs
  · exact (Real.contDiff_exp.comp contDiff_fst).mul ((EuclideanSpace.proj i : Ed d →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  · exact (Real.contDiff_exp.comp contDiff_fst.neg).mul ((EuclideanSpace.proj i : Ed d →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  · exact (EuclideanSpace.proj i : Ed d →L[ℝ] ℝ).contDiff.comp contDiff_snd

/-- Coordinate swap isometry `(u 0, u 1, ...) ↦ (u 1, u 0, ...)` on `Ed d`. -/
noncomputable def swapEd (d : ℕ) (hd : 2 ≤ d) : Ed d ≃ₗᵢ[ℝ] Ed d :=
  let σ : Equiv.Perm (Fin d) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  { toLinearEquiv :=
      { toFun := fun u => WithLp.toLp 2 (fun i => u (σ i))
        invFun := fun u => WithLp.toLp 2 (fun i => u (σ i))
        left_inv := fun u => by ext i; change u (σ (σ i)) = u i; simp [σ]
        right_inv := fun u => by ext i; change u (σ (σ i)) = u i; simp [σ]
        map_add' := fun u v => by ext i; rfl
        map_smul' := fun c u => by ext i; rfl }
    norm_map' := fun u => by
      change ‖(WithLp.toLp 2 (fun i => u (σ i)) : Ed d)‖ = ‖u‖
      have hsq : ‖(WithLp.toLp 2 (fun i => u (σ i)) : Ed d)‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp σ (fun i => ‖u i‖ ^ 2)
      nlinarith [norm_nonneg u, norm_nonneg (WithLp.toLp 2 (fun i => u (σ i)) : Ed d)] }

lemma swapEd_apply {d : ℕ} (hd : 2 ≤ d) (u : Ed d) (i : Fin d) :
    (swapEd d hd u) i = u (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ i) := rfl

lemma swapEd_diagExpEquiv {d : ℕ} (hd : 2 ≤ d) (t : ℝ) (u : Ed d) :
    swapEd d hd (diagExpEquiv d hd t u) = diagExpEquiv d hd (-t) (swapEd d hd u) := by
  ext i
  rw [swapEd_apply, diagExpEquiv_apply, diagExpEquiv_apply, swapEd_apply, neg_neg]
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  by_cases hi0 : i = ⟨0, by omega⟩
  · subst hi0; simp [Equiv.swap_apply_left, h01.symm]
  · by_cases hi1 : i = ⟨1, by omega⟩
    · subst hi1; simp [Equiv.swap_apply_right]
    · simp [Equiv.swap_apply_of_ne_of_ne hi0 hi1, hi0, hi1]

/-- Standard ambient swap isometry swapping coordinates `0` and `1` of `Amb d` (fixing `Fin.last d`). -/
noncomputable def swapAmbStd (d : ℕ) (hd : 2 ≤ d) : Amb d ≃ₗᵢ[ℝ] Amb d :=
  let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  { toLinearEquiv :=
      { toFun := fun x => WithLp.toLp 2 (fun i => x (σ i))
        invFun := fun x => WithLp.toLp 2 (fun i => x (σ i))
        left_inv := fun x => by ext i; change x (σ (σ i)) = x i; simp [σ]
        right_inv := fun x => by ext i; change x (σ (σ i)) = x i; simp [σ]
        map_add' := fun x y => by ext i; rfl
        map_smul' := fun c x => by ext i; rfl }
    norm_map' := fun x => by
      change ‖(WithLp.toLp 2 (fun i => x (σ i)) : Amb d)‖ = ‖x‖
      have hsq : ‖(WithLp.toLp 2 (fun i => x (σ i)) : Amb d)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp σ (fun i => ‖x i‖ ^ 2)
      nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2 (fun i => x (σ i)) : Amb d)] }

lemma swapAmbStd_z0 {d : ℕ} (hd : 2 ≤ d) :
    swapAmbStd d hd (Part4aEqualAreaAndDiv.z0 d) = Part4aEqualAreaAndDiv.z0 d := by
  ext i
  change (Part4aEqualAreaAndDiv.z0 d) (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ i) = Part4aEqualAreaAndDiv.z0 d i
  have h0l : (⟨0, by omega⟩ : Fin (d + 1)) ≠ Fin.last d := by simp [Fin.ext_iff]; omega
  have h1l : (⟨1, by omega⟩ : Fin (d + 1)) ≠ Fin.last d := by simp [Fin.ext_iff]; omega
  have hσl : Equiv.swap (⟨0, by omega⟩ : Fin (d + 1)) ⟨1, by omega⟩ (Fin.last d) = Fin.last d :=
    Equiv.swap_apply_of_ne_of_ne h0l.symm h1l.symm
  have heq : Equiv.swap (⟨0, by omega⟩ : Fin (d + 1)) ⟨1, by omega⟩ i = Fin.last d ↔ i = Fin.last d := by
    constructor
    · intro h
      have h2 := congr_arg (Equiv.swap (⟨0, by omega⟩ : Fin (d + 1)) ⟨1, by omega⟩) h
      rw [Equiv.swap_apply_self, hσl] at h2; exact h2
    · intro h; rw [h, hσl]
  simp only [Part4aEqualAreaAndDiv.z0, EuclideanSpace.single, PiLp.single_apply, heq]

lemma swapAmbStd_U0 {d : ℕ} (hd : 2 ≤ d) (u : Ed d) :
    swapAmbStd d hd (Part4aEqualAreaAndDiv.U0 d u) = Part4aEqualAreaAndDiv.U0 d (swapEd d hd u) := by
  ext i
  change (Part4aEqualAreaAndDiv.U0 d u) (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ i) =
    (Part4aEqualAreaAndDiv.U0 d (swapEd d hd u)) i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have h0l : (⟨0, by omega⟩ : Fin (d + 1)) ≠ Fin.last d := by simp [Fin.ext_iff]; omega
    have h1l : (⟨1, by omega⟩ : Fin (d + 1)) ≠ Fin.last d := by simp [Fin.ext_iff]; omega
    rw [Equiv.swap_apply_of_ne_of_ne h0l.symm h1l.symm]
    simp [Part4aEqualAreaAndDiv.U0]
  · have hcast : Equiv.swap (⟨0, by omega⟩ : Fin (d + 1)) ⟨1, by omega⟩ j.castSucc =
        (Equiv.swap (⟨0, by omega⟩ : Fin d) ⟨1, by omega⟩ j).castSucc := by
      by_cases h0 : j = ⟨0, by omega⟩
      · subst h0; ext; simp [Equiv.swap_apply_left]
      · by_cases h1 : j = ⟨1, by omega⟩
        · subst h1; ext; simp [Equiv.swap_apply_right]
        · have h0' : j.castSucc ≠ ⟨0, by omega⟩ := fun h => h0 (Fin.ext (by simpa [Fin.ext_iff] using h))
          have h1' : j.castSucc ≠ ⟨1, by omega⟩ := fun h => h1 (Fin.ext (by simpa [Fin.ext_iff] using h))
          rw [Equiv.swap_apply_of_ne_of_ne h0' h1', Equiv.swap_apply_of_ne_of_ne h0 h1]
    rw [hcast]
    simp [Part4aEqualAreaAndDiv.U0, swapEd_apply]

/-- Frame-conjugated ambient swap isometry exchanging the first two tangent axes of `U`. -/
noncomputable def swapAmbIso {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) : Amb d ≃ₗᵢ[ℝ] Amb d :=
  let J := Part4aEqualAreaAndDiv.frameIso d z hz U hUz
  J.symm.trans ((swapAmbStd d hd).trans J)

lemma swapAmbIso_eaChart {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (_hR : 0 < R) (u : Ed d) :
    swapAmbIso hd hz hUz (Part4aEqualAreaAndDiv.eaChart d z U R u) =
      Part4aEqualAreaAndDiv.eaChart d z U R (swapEd d hd u) := by
  have hJz : swapAmbIso hd hz hUz z = z := by
    dsimp only [swapAmbIso]
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      show (Part4aEqualAreaAndDiv.frameIso d z hz U hUz).symm z = Part4aEqualAreaAndDiv.z0 d from
        (Part4aEqualAreaAndDiv.frameIso d z hz U hUz).symm_apply_eq.mpr
          (Part4aEqualAreaAndDiv.frameIso_apply_z0 d z hz U hUz).symm,
      swapAmbStd_z0 hd, Part4aEqualAreaAndDiv.frameIso_apply_z0 d z hz U hUz]
  have hJU : swapAmbIso hd hz hUz (U u) = U (swapEd d hd u) := by
    dsimp only [swapAmbIso]
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      show (Part4aEqualAreaAndDiv.frameIso d z hz U hUz).symm (U u) = Part4aEqualAreaAndDiv.U0 d u from
        (Part4aEqualAreaAndDiv.frameIso d z hz U hUz).symm_apply_eq.mpr
          (Part4aEqualAreaAndDiv.frameIso_apply_U0 d z hz U hUz u).symm,
      swapAmbStd_U0 hd, Part4aEqualAreaAndDiv.frameIso_apply_U0 d z hz U hUz]
  unfold Part4aEqualAreaAndDiv.eaChart
  rw [map_add, map_smul, map_smul, hJz, hJU, (swapEd d hd).norm_map]

/-- Distance to center for points in an equal-area ball `eaBall d z U R W`. -/
lemma eaBall_dist_le {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R W : ℝ}
    (hR : 0 < R) (hW : W ≤ Part4aEqualAreaAndDiv.c_ea d * R)
    {y : Amb d} (hy : y ∈ eaBall d z U R W) : ‖y - R • z‖ ≤ 2 * W := by
  obtain ⟨u, hu, rfl⟩ := hy
  have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hW0 : 0 ≤ W := (norm_nonneg u).trans huW
  have hc_pos : 0 < Part4aEqualAreaAndDiv.c_ea d := Part4aEqualAreaAndDiv.c_ea_pos d hd
  rw [← Part4aEqualAreaAndDiv.eaChart_zero d hd z U R]
  have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR
    (by simpa [Metric.mem_closedBall, dist_zero_right] using huW.trans hW)
    (Metric.mem_closedBall_self (by positivity))).2
  rw [sub_zero] at hbil; linarith

/-- The deformation piece `B_t = eaChart '' {u | ‖u‖ ≤ W ∧ ‖A_t u‖ ≤ W}`. -/
noncomputable def deformPiece (d : ℕ) (hd : 2 ≤ d) (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (R W t : ℝ) : Set (Amb d) :=
  ellipsoidCut d z U R W 1 (fun _ => diagExpEquiv d hd t)

lemma deformPiece_subset_eaBall {d : ℕ} (hd : 2 ≤ d) (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (R W t : ℝ) : deformPiece d hd z U R W t ⊆ eaBall d z U R W := by
  rintro y ⟨u, ⟨huW, _⟩, rfl⟩
  exact ⟨u, by simpa [Metric.mem_closedBall, dist_zero_right] using huW, rfl⟩

lemma mem_deformPiece_iff {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (_hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R W t : ℝ}
    (hR : 0 < R) (hW : W ≤ Part4aEqualAreaAndDiv.c_ea d * R) {u : Ed d} (hu : ‖u‖ ≤ W) :
    Part4aEqualAreaAndDiv.eaChart d z U R u ∈ deformPiece d hd z U R W t ↔
      ‖diagExpEquiv d hd t u‖ ≤ W := by
  constructor
  · rintro ⟨v, ⟨hvW, hvA⟩, hvu⟩
    have hv_eq : v = u := by
      have h1 := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR (u := v)
        (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
      have h2 := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR (u := u)
        (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
      rw [← h1, hvu, h2]
    rw [← hv_eq]; exact hvA ⟨0, Nat.zero_lt_one⟩
  · intro hA
    exact ⟨u, ⟨hu, fun _ => hA⟩, rfl⟩

lemma swapAmbIso_image_sdiff {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R W δ : ℝ}
    (hR : 0 < R) (hW : W ≤ Part4aEqualAreaAndDiv.c_ea d * R) :
    swapAmbIso hd hz hUz '' (eaBall d z U R W \ deformPiece d hd z U R W δ) =
      eaBall d z U R W \ deformPiece d hd z U R W (-δ) := by
  ext y; constructor
  · rintro ⟨x, ⟨⟨u, hu, rfl⟩, hx_not⟩, rfl⟩
    have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    rw [swapAmbIso_eaChart hd hz hUz hR u]
    have hluW : ‖swapEd d hd u‖ ≤ W := by rw [(swapEd d hd).norm_map]; exact huW
    refine ⟨⟨swapEd d hd u, by simpa [Metric.mem_closedBall, dist_zero_right] using hluW, rfl⟩, ?_⟩
    intro hmem
    apply hx_not
    rw [mem_deformPiece_iff hd hz hUz hR hW huW]
    rw [mem_deformPiece_iff hd hz hUz hR hW hluW] at hmem
    rw [← swapEd_diagExpEquiv hd δ u, (swapEd d hd).norm_map] at hmem
    exact hmem
  · rintro ⟨⟨v, hv, rfl⟩, hy_not⟩
    have hvW : ‖v‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    let u : Ed d := swapEd d hd v
    have huW : ‖u‖ ≤ W := by rw [(swapEd d hd).norm_map]; exact hvW
    have hlu : swapEd d hd u = v := by
      ext i; simp only [u, swapEd_apply, Equiv.swap_apply_self]
    refine ⟨Part4aEqualAreaAndDiv.eaChart d z U R u, ⟨⟨u, by simpa [Metric.mem_closedBall, dist_zero_right] using huW, rfl⟩, ?_⟩, ?_⟩
    · intro hmem
      apply hy_not
      rw [mem_deformPiece_iff hd hz hUz hR hW hvW]
      rw [mem_deformPiece_iff hd hz hUz hR hW huW] at hmem
      have h1 : ‖diagExpEquiv d hd (-δ) v‖ = ‖diagExpEquiv d hd δ u‖ := by
        rw [← hlu, ← swapEd_diagExpEquiv hd δ u, (swapEd d hd).norm_map]
      rw [h1]; exact hmem
    · rw [swapAmbIso_eaChart hd hz hUz hR u, hlu]

lemma eaBall_sdiff_deformPiece_thin {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R W δ : ℝ}
    (hR : 0 < R) (hW0 : 0 ≤ W) (hW : W ≤ Part4aEqualAreaAndDiv.c_ea d * R)
    {y : Amb d} (hy : y ∈ eaBall d z U R W \ deformPiece d hd z U R W δ) :
    y ∈ eaBall d z U R W ∧ (1 - |δ|) * W ≤ ‖Part4aEqualAreaAndDiv.eaChartInv d z U R y‖ := by
  refine ⟨hy.1, ?_⟩
  obtain ⟨u, hu, rfl⟩ := hy.1
  have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hinv := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR (u := u)
    (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
  rw [hinv]
  have hgt : W < ‖diagExpEquiv d hd δ u‖ := by
    by_contra hle; push Not at hle
    exact hy.2 ((mem_deformPiece_iff hd hz hUz hR hW huW).mpr hle)
  have hexp : ‖diagExpEquiv d hd δ u‖ ≤ Real.exp |δ| * ‖u‖ := (diagExpEquiv_norm_le_exp hd δ u).2
  have he_inv : 1 - |δ| ≤ Real.exp (-|δ|) := by
    have := Real.add_one_le_exp (-|δ|); linarith
  calc (1 - |δ|) * W ≤ Real.exp (-|δ|) * W := mul_le_mul_of_nonneg_right he_inv hW0
    _ ≤ Real.exp (-|δ|) * (Real.exp |δ| * ‖u‖) :=
        mul_le_mul_of_nonneg_left (hgt.le.trans hexp) (Real.exp_pos _).le
    _ = (Real.exp (-|δ|) * Real.exp |δ|) * ‖u‖ := by ring
    _ = ‖u‖ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-! ## Section 2: Extended Deformation, Measure Preservation, and Clipped Count Pushforward -/

/-- Model equal-area deformation on the unit sphere around `z0 d`, independent of `z, U, R, W`. -/
noncomputable def modelDeform (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (p : Amb d) : Amb d :=
  Part4aEqualAreaAndDiv.eaModel d
    (diagExpEquiv d hd t (Part4bGeomOps.modelInv d
      (ContinuousLinearMap.adjoint (Part4aEqualAreaAndDiv.U0 d).toContinuousLinearMap p)))

/-- Ambient diffeomorphism extension of `modelDeform` agreeing with `modelDeform` on `S^d`. -/
noncomputable def modelDeformExt (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (p : Amb d) : Amb d :=
  p + (modelDeform d hd t p - modelDeform d hd 0 p)

/-- Scaled and rotated extended equal-area deformation `Φ̃_t` around `R • z`. -/
noncomputable def eaDeformExt {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) (R t : ℝ) (x : Amb d) : Amb d :=
  let J := Part4aEqualAreaAndDiv.frameIso d z hz U hUz
  R • J (modelDeformExt d hd t (R⁻¹ • J.symm x))

lemma modelDeform_contDiffOn {d : ℕ} (hd : 2 ≤ d) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Amb d => modelDeform d hd q.1 q.2)
      (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) := by
  let adjU0 : Amb d →L[ℝ] Ed d := ContinuousLinearMap.adjoint (Part4aEqualAreaAndDiv.U0 d).toContinuousLinearMap
  have hadj_n : ‖adjU0‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact (Part4aEqualAreaAndDiv.U0 d).norm_toContinuousLinearMap_le
  have hmaps_adj : Set.MapsTo (fun q : ℝ × Amb d => adjU0 q.2)
      (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4))
      (Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea' d)) := fun q hq => by
    have hp : ‖q.2 - Part4aEqualAreaAndDiv.z0 d‖ < Part4aEqualAreaAndDiv.c_ea' d / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hq.2
    have hsub : adjU0 q.2 = adjU0 (q.2 - Part4aEqualAreaAndDiv.z0 d) := by
      rw [map_sub, Part4aEqualAreaAndDiv.adjoint_U_apply_z _ _ (Part4aEqualAreaAndDiv.U0_orth_z0 d), sub_zero]
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only
    rw [hsub]
    have h1 : ‖adjU0 (q.2 - Part4aEqualAreaAndDiv.z0 d)‖ ≤ ‖q.2 - Part4aEqualAreaAndDiv.z0 d‖ :=
      (adjU0.le_opNorm _).trans (by nlinarith [norm_nonneg (q.2 - Part4aEqualAreaAndDiv.z0 d)])
    linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hminv : ContDiffOn ℝ ∞ (fun q : ℝ × Amb d => Part4bGeomOps.modelInv d (adjU0 q.2))
      (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) := by
    change ContDiffOn ℝ ∞ (Part4bGeomOps.modelInv d ∘ fun q : ℝ × Amb d => adjU0 q.2) _
    exact (Part4bGeomOps.modelInv_contDiffOn hd).comp (adjU0.contDiff.comp contDiff_snd).contDiffOn hmaps_adj
  have hdiag : ContDiffOn ℝ ∞ (fun q : ℝ × Amb d => diagExpEquiv d hd q.1 (Part4bGeomOps.modelInv d (adjU0 q.2)))
      (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) := by
    change ContDiffOn ℝ ∞ ((fun p : ℝ × Ed d => diagExpEquiv d hd p.1 p.2) ∘
      fun q : ℝ × Amb d => (q.1, Part4bGeomOps.modelInv d (adjU0 q.2))) _
    exact (contDiff_diagExpEquiv_uncurry hd).comp_contDiffOn (contDiffOn_fst.prodMk hminv)
  have hmaps_ea : Set.MapsTo (fun q : ℝ × Amb d => diagExpEquiv d hd q.1 (Part4bGeomOps.modelInv d (adjU0 q.2)))
      (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4))
      (Metric.ball (0 : Ed d) (Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d))) := fun q hq => by
    have ht : |q.1| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hq.1
    have hu : ‖Part4bGeomOps.modelInv d (adjU0 q.2)‖ < Part4aEqualAreaAndDiv.c_ea d := by
      simpa [Metric.mem_ball, dist_zero_right] using Part4bGeomOps.modelInv_maps_ball hd (hmaps_adj hq)
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖diagExpEquiv d hd q.1 (Part4bGeomOps.modelInv d (adjU0 q.2))‖
        ≤ Real.exp |q.1| * ‖Part4bGeomOps.modelInv d (adjU0 q.2)‖ := (diagExpEquiv_norm_le_exp hd q.1 _).2
      _ ≤ 2 * ‖Part4bGeomOps.modelInv d (adjU0 q.2)‖ :=
          mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr ht.le).trans exp_half_lt_two.le) (norm_nonneg _)
      _ < 2 * Part4aEqualAreaAndDiv.c_ea d := by linarith
      _ = Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) := by unfold Part4aEqualAreaAndDiv.c_ea; ring
  change ContDiffOn ℝ ∞ (Part4aEqualAreaAndDiv.eaModel d ∘
    fun q : ℝ × Amb d => diagExpEquiv d hd q.1 (Part4bGeomOps.modelInv d (adjU0 q.2))) _
  exact (Part4aEqualAreaAndDiv.eaModel_contDiffOn d hd).comp hdiag hmaps_ea

lemma modelDeformExt_contDiffOn {d : ℕ} (hd : 2 ≤ d) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Amb d => modelDeformExt d hd q.1 q.2)
      (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) := by
  have h0 : ContDiffOn ℝ ∞ (fun q : ℝ × Amb d => modelDeform d hd 0 q.2)
      (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) := by
    change ContDiffOn ℝ ∞ ((fun q : ℝ × Amb d => modelDeform d hd q.1 q.2) ∘ fun q : ℝ × Amb d => ((0 : ℝ), q.2)) _
    exact (modelDeform_contDiffOn hd).comp ((contDiffOn_const (c := (0 : ℝ))).prodMk contDiffOn_snd) fun q hq =>
      ⟨Metric.mem_ball_self (by norm_num), hq.2⟩
  exact contDiffOn_snd.add ((modelDeform_contDiffOn hd).sub h0)

lemma modelDeformExt_eq_eaModel {d : ℕ} (hd : 2 ≤ d) (t : ℝ) {u : Ed d}
    (hu : ‖u‖ ≤ Part4aEqualAreaAndDiv.c_ea d) :
    modelDeformExt d hd t (Part4aEqualAreaAndDiv.eaModel d u) =
      Part4aEqualAreaAndDiv.eaModel d (diagExpEquiv d hd t u) := by
  have hinv : Part4bGeomOps.modelInv d
      (ContinuousLinearMap.adjoint (Part4aEqualAreaAndDiv.U0 d).toContinuousLinearMap
        (Part4aEqualAreaAndDiv.eaModel d u)) = u := by
    rw [← Part4bGeomOps.modelInv_eq_eaChartInv (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.U0 d)]
    have hea : Part4aEqualAreaAndDiv.eaModel d u =
        Part4aEqualAreaAndDiv.eaChart d (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.U0 d) 1 u := by
      rw [Part4aEqualAreaAndDiv.eaChart_eq_scale_frame d (Part4aEqualAreaAndDiv.z0 d)
        (Part4aEqualAreaAndDiv.z0_norm d) (Part4aEqualAreaAndDiv.U0 d) (Part4aEqualAreaAndDiv.U0_orth_z0 d) one_pos u]
      have hJ : Part4aEqualAreaAndDiv.frameIso d (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.z0_norm d)
          (Part4aEqualAreaAndDiv.U0 d) (Part4aEqualAreaAndDiv.U0_orth_z0 d) = LinearIsometryEquiv.refl ℝ (Amb d) := by
        ext v; have hdec := Part4aEqualAreaAndDiv.orth_decomp_amb (Part4aEqualAreaAndDiv.z0 d)
          (Part4aEqualAreaAndDiv.z0_norm d) (Part4aEqualAreaAndDiv.U0 d) (Part4aEqualAreaAndDiv.U0_orth_z0 d) v
        conv_lhs => rw [hdec]
        rw [map_add, map_smul, Part4aEqualAreaAndDiv.frameIso_apply_z0, Part4aEqualAreaAndDiv.frameIso_apply_U0, ← hdec]
        rfl
      rw [inv_one, one_smul, one_smul, hJ]; rfl
    rw [hea]
    exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd (Part4aEqualAreaAndDiv.z0 d)
      (Part4aEqualAreaAndDiv.U0_orth_z0 d) one_pos (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)
  dsimp only [modelDeformExt, modelDeform]
  rw [hinv, diagExpEquiv_zero]; abel

lemma eaDeformExt_eq_eaChart {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R) (t : ℝ)
    {u : Ed d} (hu : ‖u‖ ≤ Part4aEqualAreaAndDiv.c_ea d * R) :
    eaDeformExt hd hz hUz R t (Part4aEqualAreaAndDiv.eaChart d z U R u) =
      Part4aEqualAreaAndDiv.eaChart d z U R (diagExpEquiv d hd t u) := by
  rw [Part4aEqualAreaAndDiv.eaChart_eq_scale_frame d z hz U hUz hR u,
    Part4aEqualAreaAndDiv.eaChart_eq_scale_frame d z hz U hUz hR (diagExpEquiv d hd t u)]
  dsimp only [eaDeformExt]
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hu1 : ‖R⁻¹ • u‖ ≤ Part4aEqualAreaAndDiv.c_ea d := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_le_iff₀ hR]
    exact hu
  rw [modelDeformExt_eq_eaModel hd t hu1, map_smul]

lemma eaDeformExt_mem_piece {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R W δ : ℝ}
    (hR : 0 < R) (hW : W ≤ Part4aEqualAreaAndDiv.c_ea d * R)
    {x : Amb d} (hx : x ∈ deformPiece d hd z U R W δ) :
    eaDeformExt hd hz hUz R δ x ∈ deformPiece d hd z U R W (-δ) ∧
    ‖eaDeformExt hd hz hUz R δ x‖ = R ∧
    eaDeformExt hd hz hUz R (-δ) (eaDeformExt hd hz hUz R δ x) = x := by
  obtain ⟨u, ⟨huW, huA⟩, rfl⟩ := hx
  have huA0 : ‖diagExpEquiv d hd δ u‖ ≤ W := huA ⟨0, Nat.zero_lt_one⟩
  have h1 := eaDeformExt_eq_eaChart hd hz hUz hR δ (u := u) (huW.trans hW)
  have h2 := eaDeformExt_eq_eaChart hd hz hUz hR (-δ) (u := diagExpEquiv d hd δ u) (huA0.trans hW)
  rw [diagExpEquiv_add, neg_add_cancel, diagExpEquiv_zero] at h2
  have hmem : Part4aEqualAreaAndDiv.eaChart d z U R (diagExpEquiv d hd δ u) ∈ deformPiece d hd z U R W (-δ) := by
    refine ⟨diagExpEquiv d hd δ u, ⟨huA0, fun _ => ?_⟩, rfl⟩
    rw [diagExpEquiv_add, neg_add_cancel, diagExpEquiv_zero]; exact huW
  have hnorm : ‖Part4aEqualAreaAndDiv.eaChart d z U R (diagExpEquiv d hd δ u)‖ = R := by
    refine Part4aEqualAreaAndDiv.eaChart_norm d hd hz hUz hR ?_
    have hc_lt : Part4aEqualAreaAndDiv.c_ea d < Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) := by
      unfold Part4aEqualAreaAndDiv.c_ea; linarith [Real.sqrt_pos.mpr (Part4aEqualAreaAndDiv.delta_ea_pos d hd)]
    nlinarith
  rw [h1]
  exact ⟨hmem, hnorm, h2⟩

private lemma modelDeform_fderiv_t_bound {d : ℕ} (hd : 2 ≤ d)
    {M2 : ℝ} (hM2 : ∀ q ∈ Metric.closedBall (0 : ℝ) (1 / 4) ×ˢ
        Metric.closedBall (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 8),
      ‖iteratedFDeriv ℝ 2 (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2) q‖ ≤ M2)
    {w : Amb d} (hw : w ∈ Metric.closedBall (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 8))
    {τ : ℝ} (hτ : τ ∈ Metric.closedBall (0 : ℝ) (1 / 4)) :
    let g_t : ℝ → (Amb d →L[ℝ] Amb d) := fun s => fderiv ℝ (fun u => modelDeform d hd s u) w
    DifferentiableAt ℝ g_t τ ∧ ‖fderiv ℝ g_t τ‖ ≤ M2 := by
  intro g_t
  let S_open : Set (ℝ × Amb d) :=
    Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)
  have hS_open : IsOpen S_open := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hτ_ball : τ ∈ Metric.ball (0 : ℝ) (1 / 2) := by
    simp only [Metric.mem_closedBall, Metric.mem_ball, Real.dist_eq, sub_zero] at hτ ⊢; linarith
  have hw_ball : w ∈ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4) := by
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm] at hw ⊢
    linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hτw_o : (τ, w) ∈ S_open := ⟨hτ_ball, hw_ball⟩
  have hcd := modelDeform_contDiffOn hd
  let inr : Amb d →L[ℝ] ℝ × Amb d := ContinuousLinearMap.inr ℝ ℝ (Amb d)
  let inl : ℝ →L[ℝ] ℝ × Amb d := ContinuousLinearMap.inl ℝ ℝ (Amb d)
  have hinr_n : ‖inr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [inr, Prod.norm_def]
  have hinl_n : ‖inl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [inl, Prod.norm_def]
  let L_r : (ℝ × Amb d →L[ℝ] Amb d) →L[ℝ] (Amb d →L[ℝ] Amb d) :=
    (ContinuousLinearMap.compL ℝ (Amb d) (ℝ × Amb d) (Amb d)).flip inr
  have hLr_n : ‖L_r‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    rw [one_mul]; refine (ContinuousLinearMap.opNorm_comp_le T _).trans ?_
    exact (mul_le_mul_of_nonneg_left hinr_n (norm_nonneg T)).trans_eq (mul_one _)
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2)) S_open :=
    (hcd.fderivWithin hS_open.uniqueDiffOn (m := ∞) (by simp)).congr fun x hx => (fderivWithin_of_isOpen hS_open hx).symm
  have hev : g_t =ᶠ[𝓝 τ] fun τ' => L_r (fderiv ℝ (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2) (τ', w)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hτ_ball] with τ' hτ'
    have hda : DifferentiableAt ℝ (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2) (τ', w) :=
      (hcd.contDiffAt (hS_open.mem_nhds (show (τ', w) ∈ S_open from ⟨hτ', hw_ball⟩))).differentiableAt (by simp)
    have hf_inr : HasFDerivAt (fun u : Amb d => (τ', u)) inr w := by
      have h := (hasFDerivAt_const (𝕜 := ℝ) (τ', (0 : Amb d)) w).add (inr.hasFDerivAt (x := w))
      rw [zero_add] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun u => Prod.ext (add_zero τ').symm (zero_add u).symm)
    exact (hda.hasFDerivAt.comp w hf_inr).fderiv
  have hda_f : DifferentiableAt ℝ (fderiv ℝ (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2)) (τ, w) :=
    (hfd_cd.contDiffAt (hS_open.mem_nhds hτw_o)).differentiableAt (by simp)
  have hf_inl : HasFDerivAt (fun τ' : ℝ => (τ', w)) inl τ := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) ((0 : ℝ), w) τ).add (inl.hasFDerivAt (x := τ))
    rw [zero_add] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun u => Prod.ext (zero_add u).symm (add_zero w).symm)
  have hhas : HasFDerivAt (fun τ' => L_r (fderiv ℝ (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2) (τ', w)))
      ((L_r.comp (fderiv ℝ (fderiv ℝ (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2)) (τ, w))).comp inl) τ := by
    have h1 := L_r.hasFDerivAt.comp (τ, w) hda_f.hasFDerivAt
    exact h1.comp τ hf_inl
  refine ⟨hhas.differentiableAt.congr_of_eventuallyEq hev, ?_⟩
  rw [hev.fderiv_eq, hhas.fderiv]
  have hfd2 : ‖fderiv ℝ (fderiv ℝ (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2)) (τ, w)‖ =
      ‖iteratedFDeriv ℝ 2 (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2) (τ, w)‖ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2)),
      norm_iteratedFDeriv_fderiv]
  calc ‖(L_r.comp (fderiv ℝ (fderiv ℝ (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2)) (τ, w))).comp inl‖
      ≤ ‖L_r.comp (fderiv ℝ (fderiv ℝ (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2)) (τ, w))‖ * ‖inl‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖L_r‖ * ‖fderiv ℝ (fderiv ℝ (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2)) (τ, w)‖) * 1 :=
        mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) hinl_n (norm_nonneg _) (by positivity)
    _ ≤ (1 * ‖fderiv ℝ (fderiv ℝ (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2)) (τ, w)‖) * 1 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hLr_n
            (norm_nonneg (fderiv ℝ (fderiv ℝ (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2)) (τ, w))))
          zero_le_one
    _ = ‖iteratedFDeriv ℝ 2 (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2) (τ, w)‖ := by rw [one_mul, mul_one, hfd2]
    _ ≤ M2 := hM2 (τ, w) ⟨hτ, hw⟩

/-- Uniform small deformation threshold `δ₀(d) ∈ (0, 1/4]` on which `modelDeformExt` is `1/2`-bilipschitz
on the entire ambient ball `closedBall (z0 d) (c_ea' d / 8)`. -/
lemma exists_modelDeformExt_bilip {d : ℕ} (hd : 2 ≤ d) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
      ∀ (t : ℝ), |t| ≤ δ₀ →
        ∀ p ∈ Metric.closedBall (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 8),
        ∀ q ∈ Metric.closedBall (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 8),
          (1 / 2) * ‖p - q‖ ≤ ‖modelDeformExt d hd t p - modelDeformExt d hd t q‖ ∧
          ‖modelDeformExt d hd t p - modelDeformExt d hd t q‖ ≤ (3 / 2) * ‖p - q‖ := by
  set r1 : ℝ := Part4aEqualAreaAndDiv.c_ea' d / 8
  have hr1_pos : 0 < r1 := by dsimp only [r1]; linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  let S_open : Set (ℝ × Amb d) :=
    Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)
  let K_comp : Set (ℝ × Amb d) :=
    Metric.closedBall (0 : ℝ) (1 / 4) ×ˢ Metric.closedBall (Part4aEqualAreaAndDiv.z0 d) r1
  have hK_sub : K_comp ⊆ S_open := by
    rintro ⟨t, p⟩ ⟨ht, hp⟩
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_closedBall, Metric.mem_ball, Real.dist_eq, sub_zero] at ht ⊢; linarith
    · simp only [Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm, r1] at hp ⊢
      linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hS_open : IsOpen S_open := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hcd := modelDeform_contDiffOn hd
  have hcd2 : ContinuousOn (fun q : ℝ × Amb d => ‖iteratedFDeriv ℝ 2 (fun w : ℝ × Amb d => modelDeform d hd w.1 w.2) q‖)
      K_comp :=
    ((hcd.continuousOn_iteratedFDerivWithin (m := 2) (by simp) hS_open.uniqueDiffOn).mono hK_sub).norm.congr
      fun q hq => by dsimp only; rw [iteratedFDerivWithin_of_isOpen 2 hS_open (hK_sub hq)]
  have hK_ne : K_comp.Nonempty := ⟨(0, Part4aEqualAreaAndDiv.z0 d),
    Metric.mem_closedBall_self (by norm_num), Metric.mem_closedBall_self hr1_pos.le⟩
  obtain ⟨q0, _, hq0_max⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).exists_isMaxOn hK_ne hcd2
  set M2 : ℝ := ‖iteratedFDeriv ℝ 2 (fun w : ℝ × Amb d => modelDeform d hd w.1 w.2) q0‖ + 1
  have hM2_pos : 0 < M2 := by positivity
  have hM2_bd : ∀ q ∈ K_comp, ‖iteratedFDeriv ℝ 2 (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2) q‖ ≤ M2 :=
    fun q hq => by
      have hle : ‖iteratedFDeriv ℝ 2 (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2) q‖ ≤
          ‖iteratedFDeriv ℝ 2 (fun w' : ℝ × Amb d => modelDeform d hd w'.1 w'.2) q0‖ := hq0_max hq
      dsimp only [M2]; linarith
  refine ⟨min (1 / 4) (1 / (2 * M2)), lt_min (by norm_num) (by positivity), min_le_left _ _, fun t ht p hp q hq => ?_⟩
  have ht4 : |t| ≤ 1 / 4 := ht.trans (min_le_left _ _)
  have htM : |t| ≤ 1 / (2 * M2) := ht.trans (min_le_right _ _)
  let err : Amb d → Amb d := fun w => modelDeform d hd t w - modelDeform d hd 0 w
  have herr_diff : ∀ w ∈ Metric.closedBall (Part4aEqualAreaAndDiv.z0 d) r1,
      DifferentiableAt ℝ err w ∧ ‖fderiv ℝ err w‖ ≤ 1 / 2 := fun w hw => by
    have hD_t : DifferentiableAt ℝ (fun u => modelDeform d hd t u) w :=
      ((hcd.comp ((contDiffOn_const (c := t)).prodMk contDiffOn_id) fun u hu =>
        ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith, hu⟩).contDiffAt
        (Metric.isOpen_ball.mem_nhds (by
          simp only [Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm, r1] at hw ⊢
          linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]))).differentiableAt (by simp)
    have hD_0 : DifferentiableAt ℝ (fun u => modelDeform d hd 0 u) w :=
      ((hcd.comp ((contDiffOn_const (c := (0 : ℝ))).prodMk contDiffOn_id) fun u hu =>
        ⟨Metric.mem_ball_self (by norm_num), hu⟩).contDiffAt
        (Metric.isOpen_ball.mem_nhds (by
          simp only [Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm, r1] at hw ⊢
          linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]))).differentiableAt (by simp)
    refine ⟨hD_t.sub hD_0, ?_⟩
    change ‖fderiv ℝ ((fun u => modelDeform d hd t u) - (fun u => modelDeform d hd 0 u)) w‖ ≤ 1 / 2
    rw [(hD_t.hasFDerivAt.sub hD_0.hasFDerivAt).fderiv]
    let g_t : ℝ → (Amb d →L[ℝ] Amb d) := fun τ => fderiv ℝ (fun u => modelDeform d hd τ u) w
    have hmvt := (convex_closedBall (0 : ℝ) (1 / 4)).norm_image_sub_le_of_norm_fderiv_le
      (fun τ hτ => (modelDeform_fderiv_t_bound hd hM2_bd hw hτ).1)
      (fun τ hτ => (modelDeform_fderiv_t_bound hd hM2_bd hw hτ).2)
      (Metric.mem_closedBall_self (by norm_num)) (by simpa [Metric.mem_closedBall, Real.dist_eq] using ht4)
    simp only [sub_zero, Real.norm_eq_abs] at hmvt
    change ‖g_t t - g_t 0‖ ≤ 1 / 2
    calc ‖g_t t - g_t 0‖ ≤ M2 * |t| := hmvt
      _ ≤ M2 * (1 / (2 * M2)) := mul_le_mul_of_nonneg_left htM hM2_pos.le
      _ = 1 / 2 := by field_simp [hM2_pos.ne']
  have hmvt_err := (convex_closedBall (Part4aEqualAreaAndDiv.z0 d) r1).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (herr_diff w hw).1) (fun w hw => (herr_diff w hw).2) hq hp
  have hdiff_eq : modelDeformExt d hd t p - modelDeformExt d hd t q = (p - q) + (err p - err q) := by
    dsimp only [modelDeformExt, err]; abel
  rw [hdiff_eq]
  have hhi : ‖(p - q) + (err p - err q)‖ ≤ (3 / 2) * ‖p - q‖ := by
    calc ‖(p - q) + (err p - err q)‖ ≤ ‖p - q‖ + ‖err p - err q‖ := norm_add_le _ _
      _ ≤ ‖p - q‖ + (1 / 2) * ‖p - q‖ := by linarith
      _ = (3 / 2) * ‖p - q‖ := by ring
  have hlo : (1 / 2) * ‖p - q‖ ≤ ‖(p - q) + (err p - err q)‖ := by
    have h1 := norm_add_le ((p - q) + (err p - err q)) (-(err p - err q))
    rw [add_neg_cancel_right, norm_neg] at h1
    linarith
  exact ⟨hlo, hhi⟩

noncomputable def deformDelta0 (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  Classical.choose (exists_modelDeformExt_bilip hd)

lemma deformDelta0_spec {d : ℕ} (hd : 2 ≤ d) :
    0 < deformDelta0 d hd ∧ deformDelta0 d hd ≤ 1 / 4 ∧
      ∀ (t : ℝ), |t| ≤ deformDelta0 d hd →
        ∀ p ∈ Metric.closedBall (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 8),
        ∀ q ∈ Metric.closedBall (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 8),
          (1 / 2) * ‖p - q‖ ≤ ‖modelDeformExt d hd t p - modelDeformExt d hd t q‖ ∧
          ‖modelDeformExt d hd t p - modelDeformExt d hd t q‖ ≤ (3 / 2) * ‖p - q‖ :=
  Classical.choose_spec (exists_modelDeformExt_bilip hd)

lemma eaDeformExt_bilip {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R t : ℝ}
    (hR : 0 < R) (ht : |t| ≤ deformDelta0 d hd)
    {a b : Amb d} (ha : ‖a - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R)
    (hb : ‖b - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R) :
    (1 / 2) * ‖a - b‖ ≤ ‖eaDeformExt hd hz hUz R t a - eaDeformExt hd hz hUz R t b‖ ∧
    ‖eaDeformExt hd hz hUz R t a - eaDeformExt hd hz hUz R t b‖ ≤ (3 / 2) * ‖a - b‖ := by
  let J := Part4aEqualAreaAndDiv.frameIso d z hz U hUz
  have hJ_z0 : J (Part4aEqualAreaAndDiv.z0 d) = z := Part4aEqualAreaAndDiv.frameIso_apply_z0 d z hz U hUz
  have hconv : ∀ x : Amb d, ‖x - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R →
      R⁻¹ • J.symm x ∈ Metric.closedBall (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 8) := fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have heq : R⁻¹ • J.symm x - Part4aEqualAreaAndDiv.z0 d = R⁻¹ • J.symm (x - R • z) := by
      rw [map_sub, map_smul, show J.symm z = Part4aEqualAreaAndDiv.z0 d by rw [← hJ_z0, J.symm_apply_apply],
        smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), J.symm.norm_map, inv_mul_eq_div, div_le_iff₀ hR]
    exact hx
  obtain ⟨hlo, hhi⟩ := (deformDelta0_spec hd).2.2 t ht _ (hconv a ha) _ (hconv b hb)
  have hnorm_ab : ‖R⁻¹ • J.symm a - R⁻¹ • J.symm b‖ = R⁻¹ * ‖a - b‖ := by
    rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), J.symm.norm_map]
  have hnorm_im : ‖eaDeformExt hd hz hUz R t a - eaDeformExt hd hz hUz R t b‖ =
      R * ‖modelDeformExt d hd t (R⁻¹ • J.symm a) - modelDeformExt d hd t (R⁻¹ • J.symm b)‖ := by
    dsimp only [eaDeformExt]; rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, J.norm_map]
  rw [hnorm_ab] at hlo hhi
  rw [hnorm_im]
  constructor
  · calc (1 / 2) * ‖a - b‖ = R * ((1 / 2) * (R⁻¹ * ‖a - b‖)) := by field_simp [hR.ne']
      _ ≤ R * ‖modelDeformExt d hd t (R⁻¹ • J.symm a) - modelDeformExt d hd t (R⁻¹ • J.symm b)‖ :=
          mul_le_mul_of_nonneg_left hlo hR.le
  · calc R * ‖modelDeformExt d hd t (R⁻¹ • J.symm a) - modelDeformExt d hd t (R⁻¹ • J.symm b)‖
        ≤ R * ((3 / 2) * (R⁻¹ * ‖a - b‖)) := mul_le_mul_of_nonneg_left hhi hR.le
      _ = (3 / 2) * ‖a - b‖ := by field_simp [hR.ne']

private lemma integral_deformPiece_ed_pullback {d : ℕ} (hd : 2 ≤ d) (W δ : ℝ) (F : Ed d → ℝ) :
    ∫ v in {v : Ed d | ‖v‖ ≤ W ∧ ‖diagExpEquiv d hd (-δ) v‖ ≤ W}, F v =
      ∫ u in {u : Ed d | ‖u‖ ≤ W ∧ ‖diagExpEquiv d hd δ u‖ ≤ W}, F (diagExpEquiv d hd δ u) := by
  set Q₁ : Set (Ed d) := {u : Ed d | ‖u‖ ≤ W ∧ ‖diagExpEquiv d hd δ u‖ ≤ W}
  set Q₂ : Set (Ed d) := {v : Ed d | ‖v‖ ≤ W ∧ ‖diagExpEquiv d hd (-δ) v‖ ≤ W}
  have hQ₁_m : MeasurableSet Q₁ :=
    (isClosed_le continuous_norm continuous_const).measurableSet.inter
      (isClosed_le (continuous_norm.comp (diagExpEquiv d hd δ).continuous) continuous_const).measurableSet
  have hQ₂_m : MeasurableSet Q₂ :=
    (isClosed_le continuous_norm continuous_const).measurableSet.inter
      (isClosed_le (continuous_norm.comp (diagExpEquiv d hd (-δ)).continuous) continuous_const).measurableSet
  have hmp := measurePreserving_cle_of_det_one (diagExpEquiv d hd δ) (diagExpEquiv_det hd δ)
  let e_meas := (diagExpEquiv d hd δ).toHomeomorph.toMeasurableEquiv
  have hpre : e_meas ⁻¹' Q₂ = Q₁ := by
    ext u
    change (‖diagExpEquiv d hd δ u‖ ≤ W ∧ ‖diagExpEquiv d hd (-δ) (diagExpEquiv d hd δ u)‖ ≤ W) ↔
      (‖u‖ ≤ W ∧ ‖diagExpEquiv d hd δ u‖ ≤ W)
    rw [diagExpEquiv_add, neg_add_cancel, diagExpEquiv_zero, and_comm]
  rw [← integral_indicator hQ₂_m, ← integral_indicator hQ₁_m]
  have hind : (fun u : Ed d => Q₁.indicator (fun u => F (diagExpEquiv d hd δ u)) u) =
      fun u => Q₂.indicator F (e_meas u) := by
    ext u; rw [← hpre]
    by_cases hu : e_meas u ∈ Q₂
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hu), Set.indicator_of_mem hu]; rfl
    · rw [Set.indicator_of_notMem (fun h => hu (Set.mem_preimage.mp h)), Set.indicator_of_notMem hu]
  rw [hind]
  exact (hmp.integral_comp' (g := Q₂.indicator F)).symm

private lemma integral_eaChart_deformPiece_eq {d : ℕ} (hd : 2 ≤ d)
    {z : Amb d} {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {R W t : ℝ} (hR : 0 < R) (hW_lt : W < Part4aEqualAreaAndDiv.c_ea d * R) (f : Amb d → ℝ) :
    ∫ v in Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
        (deformPiece d hd z U R W t).indicator f (Part4aEqualAreaAndDiv.eaChart d z U R v) =
      ∫ v in {v : Ed d | ‖v‖ ≤ W ∧ ‖diagExpEquiv d hd t v‖ ≤ W},
        f (Part4aEqualAreaAndDiv.eaChart d z U R v) := by
  set Q : Set (Ed d) := {v : Ed d | ‖v‖ ≤ W ∧ ‖diagExpEquiv d hd t v‖ ≤ W}
  have hQ_sub : Q ⊆ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := fun v hv => by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hv.1]
  have hQ_m : MeasurableSet Q :=
    (isClosed_le continuous_norm continuous_const).measurableSet.inter
      (isClosed_le (continuous_norm.comp (diagExpEquiv d hd t).continuous) continuous_const).measurableSet
  have hmem_iff : ∀ v : Ed d, ‖v‖ ≤ Part4aEqualAreaAndDiv.c_ea d * R →
      (Part4aEqualAreaAndDiv.eaChart d z U R v ∈ deformPiece d hd z U R W t ↔ v ∈ Q) := fun v hv_le => by
    constructor
    · rintro ⟨u, ⟨huW, huA⟩, huv⟩
      have h1 := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR (u := u)
        (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
      have h2 := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR (u := v)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hv_le)
      have hueq : u = v := by rw [← h1, huv, h2]
      exact ⟨hueq ▸ huW, hueq ▸ huA ⟨0, Nat.zero_lt_one⟩⟩
    · rintro ⟨hvW, hvA⟩; exact ⟨v, ⟨hvW, fun _ => hvA⟩, rfl⟩
  rw [← integral_indicator hQ_m, ← integral_indicator Metric.isOpen_ball.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  by_cases hv : v ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R)
  · rw [Set.indicator_of_mem hv]
    have hv_le : ‖v‖ ≤ Part4aEqualAreaAndDiv.c_ea d * R :=
      (show ‖v‖ < Part4aEqualAreaAndDiv.c_ea d * R by simpa [Metric.mem_ball, dist_zero_right] using hv).le
    by_cases hvQ : v ∈ Q
    · rw [Set.indicator_of_mem hvQ, Set.indicator_of_mem ((hmem_iff v hv_le).mpr hvQ)]
    · rw [Set.indicator_of_notMem hvQ, Set.indicator_of_notMem (mt (hmem_iff v hv_le).mp hvQ)]
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (fun h => hv (hQ_sub h))]

/-- Exact measure-preservation pullback of integrals over `B'_δ = deformPiece (-δ)` back to `B_δ = deformPiece δ`. -/
lemma integral_sigma_deformPiece_pullback {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W δ : ℝ} (_hW : 0 ≤ W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (g : Amb d → ℝ) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    ∫ y : S d, (deformPiece d hd z U R W (-δ)).indicator g (R • (y : Amb d)) ∂(sigma d) =
      ∫ y : S d, (deformPiece d hd z U R W δ).indicator (g ∘ eaDeformExt hd hz hUz R δ)
        (R • (y : Amb d)) ∂(sigma d) := by
  intro R
  have hR : 0 < R := scaleR_pos hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * R := by
    unfold Part4aEqualAreaAndDiv.c_ea' at hWR; nlinarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hsub_ball : ∀ t : ℝ, deformPiece d hd z U R W t ⊆
      Part4aEqualAreaAndDiv.eaChart d z U R '' Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
    rintro t y ⟨u, ⟨huW, _⟩, rfl⟩
    exact ⟨u, by rw [Metric.mem_ball, dist_zero_right]; linarith, rfl⟩
  have hsupp_l : ∀ x : Amb d, x ∉ Part4aEqualAreaAndDiv.eaChart d z U R ''
      Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) →
      (deformPiece d hd z U R W (-δ)).indicator g x = 0 := fun x hx =>
    Set.indicator_of_notMem (fun h => hx (hsub_ball (-δ) h)) g
  have hsupp_r : ∀ x : Amb d, x ∉ Part4aEqualAreaAndDiv.eaChart d z U R ''
      Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) →
      (deformPiece d hd z U R W δ).indicator (g ∘ eaDeformExt hd hz hUz R δ) x = 0 := fun x hx =>
    Set.indicator_of_notMem (fun h => hx (hsub_ball δ h)) _
  have hl := eaChart_N_sigma_integral hd hN hz hUz hsupp_l
  have hr := eaChart_N_sigma_integral hd hN hz hUz hsupp_r
  dsimp only at hl hr
  suffices hN_eq : (N : ℝ) * ∫ y : S d, (deformPiece d hd z U R W (-δ)).indicator g (R • (y : Amb d)) ∂(sigma d) =
      (N : ℝ) * ∫ y : S d, (deformPiece d hd z U R W δ).indicator (g ∘ eaDeformExt hd hz hUz R δ)
        (R • (y : Amb d)) ∂(sigma d) from mul_left_cancel₀ hN_pos.ne' hN_eq
  rw [hl, hr]
  rw [integral_eaChart_deformPiece_eq hd hUz hR hW_lt_cea g,
    integral_eaChart_deformPiece_eq hd hUz hR hW_lt_cea (g ∘ eaDeformExt hd hz hUz R δ)]
  have hQ₁_m : MeasurableSet {u : Ed d | ‖u‖ ≤ W ∧ ‖diagExpEquiv d hd δ u‖ ≤ W} :=
    (isClosed_le continuous_norm continuous_const).measurableSet.inter
      (isClosed_le (continuous_norm.comp (diagExpEquiv d hd δ).continuous) continuous_const).measurableSet
  have hcongr : ∫ u in {u : Ed d | ‖u‖ ≤ W ∧ ‖diagExpEquiv d hd δ u‖ ≤ W},
        (g ∘ eaDeformExt hd hz hUz R δ) (Part4aEqualAreaAndDiv.eaChart d z U R u) =
      ∫ u in {u : Ed d | ‖u‖ ≤ W ∧ ‖diagExpEquiv d hd δ u‖ ≤ W},
        g (Part4aEqualAreaAndDiv.eaChart d z U R (diagExpEquiv d hd δ u)) :=
    setIntegral_congr_fun hQ₁_m fun u hu => by
      dsimp only [Function.comp_apply]
      rw [eaDeformExt_eq_eaChart hd hz hUz hR δ (hu.1.trans hW_lt_cea.le)]
  rw [hcongr]
  exact congr_arg ((sphereArea d)⁻¹ * ·)
    (integral_deformPiece_ed_pullback hd W δ (fun v => g (Part4aEqualAreaAndDiv.eaChart d z U R v)))

/-- Pushed-forward point configuration of `x` from `B_δ` onto `B'_δ` via `eaDeformExt`. -/
lemma deformPiece_pushforward_exists {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W δ : ℝ} (hW : 0 ≤ W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    {x : Fin N → S d} (hx_inj : Function.Injective x) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let B : Set (Amb d) := deformPiece d hd z U R W δ
    let B' : Set (Amb d) := deformPiece d hd z U R W (-δ)
    let I_B : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ B)
    ∃ pts₁ : Fin I_B.card → S d,
      Function.Injective pts₁ ∧
      (∀ k : Fin I_B.card, R • (pts₁ k : Amb d) ∈ B') ∧
      (∀ f : Amb d → ℝ,
        (∑ k : Fin I_B.card, f (R • (pts₁ k : Amb d))) =
        ∑ i : Fin N, B.indicator (f ∘ eaDeformExt hd hz hUz R δ) (R • (x i : Amb d))) ∧
      (∀ f : Amb d → ℝ,
        ptsEvalOn d N I_B.card pts₁ B' f =
        ptsEvalOn d N N x B (f ∘ eaDeformExt hd hz hUz R δ)) ∧
      (∀ K : Amb d → Amb d → ℝ,
        ptsDoubleOn d N I_B.card I_B.card pts₁ pts₁ B' B' K =
        ptsDoubleOn d N N N x x B B (fun a b => K (eaDeformExt hd hz hUz R δ a) (eaDeformExt hd hz hUz R δ b))) := by
  intro R B B' I_B
  have hR : 0 < R := scaleR_pos hN
  have hW_le : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by
    unfold Part4aEqualAreaAndDiv.c_ea' at hWR; nlinarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  let e : I_B ≃ Fin I_B.card := I_B.equivFin
  have hmap_norm : ∀ i : I_B, ‖R⁻¹ • eaDeformExt hd hz hUz R δ (R • (x i.1 : Amb d))‖ = 1 := fun i => by
    have hi : R • (x i.1 : Amb d) ∈ B := (Finset.mem_filter.mp i.2).2
    have hnorm := (eaDeformExt_mem_piece hd hz hUz hR hW_le hi).2.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hnorm, inv_mul_cancel₀ hR.ne']
  let pts₁ : Fin I_B.card → S d := fun k =>
    ⟨R⁻¹ • eaDeformExt hd hz hUz R δ (R • (x (e.symm k).1 : Amb d)),
      mem_sphere_zero_iff_norm.mpr (hmap_norm (e.symm k))⟩
  have hpts_R : ∀ k : Fin I_B.card,
      R • (pts₁ k : Amb d) = eaDeformExt hd hz hUz R δ (R • (x (e.symm k).1 : Amb d)) := fun k => by
    change R • (R⁻¹ • eaDeformExt hd hz hUz R δ (R • (x (e.symm k).1 : Amb d))) = _
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hmem₁ : ∀ k : Fin I_B.card, R • (pts₁ k : Amb d) ∈ B' := fun k => by
    rw [hpts_R k]
    exact (eaDeformExt_mem_piece hd hz hUz hR hW_le (Finset.mem_filter.mp (e.symm k).2).2).1
  have hinj₁ : Function.Injective pts₁ := fun k₁ k₂ heq => by
    have h1 : R • (pts₁ k₁ : Amb d) = R • (pts₁ k₂ : Amb d) := by rw [heq]
    rw [hpts_R k₁, hpts_R k₂] at h1
    have hinv₁ := (eaDeformExt_mem_piece hd hz hUz hR hW_le (Finset.mem_filter.mp (e.symm k₁).2).2).2.2
    have hinv₂ := (eaDeformExt_mem_piece hd hz hUz hR hW_le (Finset.mem_filter.mp (e.symm k₂).2).2).2.2
    have hx_eq : R • (x (e.symm k₁).1 : Amb d) = R • (x (e.symm k₂).1 : Amb d) := by
      rw [← hinv₁, h1, hinv₂]
    have hx_eq' : x (e.symm k₁).1 = x (e.symm k₂).1 :=
      Subtype.ext (smul_right_injective (Amb d) hR.ne' hx_eq)
    exact e.symm.injective (Subtype.ext (hx_inj hx_eq'))
  have hsum_eq : ∀ f : Amb d → ℝ,
      (∑ k : Fin I_B.card, f (R • (pts₁ k : Amb d))) =
      ∑ i : Fin N, B.indicator (f ∘ eaDeformExt hd hz hUz R δ) (R • (x i : Amb d)) := fun f => by
    trans ∑ i : I_B, f (eaDeformExt hd hz hUz R δ (R • (x i.1 : Amb d)))
    · exact Fintype.sum_equiv e.symm _ _ fun k => by rw [hpts_R k]
    · rw [Finset.sum_coe_sort I_B (fun i => f (eaDeformExt hd hz hUz R δ (R • (x i : Amb d))))]
      dsimp only [I_B]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : R • (x i : Amb d) ∈ B
      · simp only [hi, ite_true, Set.indicator_of_mem hi]; rfl
      · simp only [hi, ite_false, Set.indicator_of_notMem hi]
  have hpe_eq : ∀ f : Amb d → ℝ,
      ptsEvalOn d N I_B.card pts₁ B' f = ptsEvalOn d N N x B (f ∘ eaDeformExt hd hz hUz R δ) := fun f => by
    unfold ptsEvalOn; dsimp only
    change (∑ k : Fin I_B.card, B'.indicator f (R • (pts₁ k : Amb d))) -
        (N : ℝ) * ∫ y : S d, B'.indicator f (R • (y : Amb d)) ∂(sigma d) =
      (∑ i : Fin N, B.indicator (f ∘ eaDeformExt hd hz hUz R δ) (R • (x i : Amb d))) -
        (N : ℝ) * ∫ y : S d, B.indicator (f ∘ eaDeformExt hd hz hUz R δ) (R • (y : Amb d)) ∂(sigma d)
    have hs1 : (∑ k : Fin I_B.card, B'.indicator f (R • (pts₁ k : Amb d))) =
        ∑ i : Fin N, B.indicator (f ∘ eaDeformExt hd hz hUz R δ) (R • (x i : Amb d)) := by
      rw [← hsum_eq f]
      exact Finset.sum_congr rfl fun k _ => Set.indicator_of_mem (hmem₁ k) f
    have hint := integral_sigma_deformPiece_pullback hd hN hz hUz (δ := δ) hW hWR f
    dsimp only at hint
    rw [hs1, hint]
  refine ⟨pts₁, hinj₁, hmem₁, hsum_eq, hpe_eq, fun K => ?_⟩
  unfold ptsDoubleOn; dsimp only
  have h1 : (∑ k₁ : Fin I_B.card, ∑ k₂ : Fin I_B.card,
        if pts₁ k₁ ≠ pts₁ k₂ ∧ R • (pts₁ k₁ : Amb d) ∈ B' ∧ R • (pts₁ k₂ : Amb d) ∈ B'
        then K (R • (pts₁ k₁ : Amb d)) (R • (pts₁ k₂ : Amb d)) else 0) =
      ∑ i : Fin N, ∑ j : Fin N,
        if x i ≠ x j ∧ R • (x i : Amb d) ∈ B ∧ R • (x j : Amb d) ∈ B
        then K (eaDeformExt hd hz hUz R δ (R • (x i : Amb d)))
          (eaDeformExt hd hz hUz R δ (R • (x j : Amb d))) else 0 := by
    have hL : (∑ k₁ : Fin I_B.card, ∑ k₂ : Fin I_B.card,
          if pts₁ k₁ ≠ pts₁ k₂ ∧ R • (pts₁ k₁ : Amb d) ∈ B' ∧ R • (pts₁ k₂ : Amb d) ∈ B'
          then K (R • (pts₁ k₁ : Amb d)) (R • (pts₁ k₂ : Amb d)) else 0) =
        ∑ i : I_B, ∑ j : I_B, if i.1 ≠ j.1 then
          K (eaDeformExt hd hz hUz R δ (R • (x i.1 : Amb d)))
            (eaDeformExt hd hz hUz R δ (R • (x j.1 : Amb d))) else 0 := by
      refine Fintype.sum_equiv e.symm _ _ fun k₁ => Fintype.sum_equiv e.symm _ _ fun k₂ => ?_
      rw [hpts_R k₁, hpts_R k₂]
      have hne : pts₁ k₁ ≠ pts₁ k₂ ↔ (e.symm k₁).1 ≠ (e.symm k₂).1 :=
        ⟨fun h heq => h (congr_arg pts₁ (e.symm.injective (Subtype.ext heq))),
         fun h heq => h (congr_arg Subtype.val (congr_arg e.symm (hinj₁ heq)))⟩
      have hm1 : eaDeformExt hd hz hUz R δ (R • (x (e.symm k₁).1 : Amb d)) ∈ B' := by
        rw [← hpts_R k₁]; exact hmem₁ k₁
      have hm2 : eaDeformExt hd hz hUz R δ (R • (x (e.symm k₂).1 : Amb d)) ∈ B' := by
        rw [← hpts_R k₂]; exact hmem₁ k₂
      by_cases h12 : (e.symm k₁).1 = (e.symm k₂).1 <;> simp [h12, hne, hm1, hm2]
    rw [hL, Finset.sum_coe_sort I_B (fun i => ∑ j : I_B, if i ≠ j.1 then
        K (eaDeformExt hd hz hUz R δ (R • (x i : Amb d)))
          (eaDeformExt hd hz hUz R δ (R • (x j.1 : Amb d))) else 0)]
    have hR' : (∑ i ∈ I_B, ∑ j : I_B, if i ≠ j.1 then
          K (eaDeformExt hd hz hUz R δ (R • (x i : Amb d)))
            (eaDeformExt hd hz hUz R δ (R • (x j.1 : Amb d))) else 0) =
        ∑ i ∈ I_B, ∑ j ∈ I_B, if i ≠ j then
          K (eaDeformExt hd hz hUz R δ (R • (x i : Amb d)))
            (eaDeformExt hd hz hUz R δ (R • (x j : Amb d))) else 0 :=
      Finset.sum_congr rfl fun i _ =>
        Finset.sum_coe_sort I_B (fun j => if i ≠ j then
          K (eaDeformExt hd hz hUz R δ (R • (x i : Amb d)))
            (eaDeformExt hd hz hUz R δ (R • (x j : Amb d))) else 0)
    rw [hR']
    dsimp only [I_B]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : R • (x i : Amb d) ∈ B
    · simp only [hi, ite_true]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : R • (x j : Amb d) ∈ B
      · have hne : x i ≠ x j ↔ i ≠ j := ⟨fun h e => h (congr_arg x e), fun h e => h (hx_inj e)⟩
        by_cases hij : i = j <;> simp [hj, hij, hne]
      · simp [hj]
    · simp only [hi, ite_false, false_and, and_false, Finset.sum_const_zero]
  have h2 : (∑ k : Fin I_B.card, B'.indicator (fun a => ∫ y : S d, B'.indicator (K a) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₁ k : Amb d))) =
      ∑ i : Fin N, B.indicator (fun a => ∫ y : S d, B.indicator (fun b =>
        K (eaDeformExt hd hz hUz R δ a) (eaDeformExt hd hz hUz R δ b)) (R • (y : Amb d)) ∂(sigma d))
        (R • (x i : Amb d)) := by
    have hL : (∑ k : Fin I_B.card, B'.indicator (fun a => ∫ y : S d, B'.indicator (K a) (R • (y : Amb d)) ∂(sigma d))
          (R • (pts₁ k : Amb d))) =
        ∑ k : Fin I_B.card, (fun a => ∫ y : S d, B'.indicator (K a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ k : Amb d)) :=
      Finset.sum_congr rfl fun k _ => Set.indicator_of_mem (hmem₁ k) _
    rw [hL, hsum_eq (fun a => ∫ y : S d, B'.indicator (K a) (R • (y : Amb d)) ∂(sigma d))]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : R • (x i : Amb d) ∈ B
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi]; dsimp only [Function.comp_apply]
      exact integral_sigma_deformPiece_pullback hd hN hz hUz hW hWR (K (eaDeformExt hd hz hUz R δ (R • (x i : Amb d))))
    · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi]
  have h3 : (∑ k : Fin I_B.card, B'.indicator (fun b => ∫ y : S d, B'.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₁ k : Amb d))) =
      ∑ j : Fin N, B.indicator (fun b => ∫ y : S d, B.indicator (fun a =>
        K (eaDeformExt hd hz hUz R δ a) (eaDeformExt hd hz hUz R δ b)) (R • (y : Amb d)) ∂(sigma d))
        (R • (x j : Amb d)) := by
    have hL : (∑ k : Fin I_B.card, B'.indicator (fun b => ∫ y : S d, B'.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d))
          (R • (pts₁ k : Amb d))) =
        ∑ k : Fin I_B.card, (fun b => ∫ y : S d, B'.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ k : Amb d)) :=
      Finset.sum_congr rfl fun k _ => Set.indicator_of_mem (hmem₁ k) _
    rw [hL, hsum_eq (fun b => ∫ y : S d, B'.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d))]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : R • (x j : Amb d) ∈ B
    · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj]; dsimp only [Function.comp_apply]
      exact integral_sigma_deformPiece_pullback hd hN hz hUz hW hWR (fun a => K a (eaDeformExt hd hz hUz R δ (R • (x j : Amb d))))
    · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem hj]
  have h4 : (∫ y₁ : S d, ∫ y₂ : S d, B'.indicator (fun a => B'.indicator (K a) (R • (y₂ : Amb d)))
        (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) =
      ∫ y₁ : S d, ∫ y₂ : S d, B.indicator (fun a => B.indicator (fun b =>
        K (eaDeformExt hd hz hUz R δ a) (eaDeformExt hd hz hUz R δ b)) (R • (y₂ : Amb d)))
        (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) := by
    have hin : ∀ y₁ : S d, (∫ y₂ : S d, B'.indicator (fun a => B'.indicator (K a) (R • (y₂ : Amb d)))
          (R • (y₁ : Amb d)) ∂(sigma d)) =
        B'.indicator (fun a => ∫ y₂ : S d, B'.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d)) (R • (y₁ : Amb d)) := fun y₁ => by
      by_cases hy : R • (y₁ : Amb d) ∈ B'
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
    have hin2 : ∀ y₁ : S d, (∫ y₂ : S d, B.indicator (fun a => B.indicator (fun b =>
          K (eaDeformExt hd hz hUz R δ a) (eaDeformExt hd hz hUz R δ b)) (R • (y₂ : Amb d)))
          (R • (y₁ : Amb d)) ∂(sigma d)) =
        B.indicator (fun a => ∫ y₂ : S d, B.indicator (fun b =>
          K (eaDeformExt hd hz hUz R δ a) (eaDeformExt hd hz hUz R δ b)) (R • (y₂ : Amb d)) ∂(sigma d))
          (R • (y₁ : Amb d)) := fun y₁ => by
      by_cases hy : R • (y₁ : Amb d) ∈ B
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
    simp_rw [hin, hin2]
    rw [integral_sigma_deformPiece_pullback hd hN hz hUz hW hWR
      (fun a => ∫ y₂ : S d, B'.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d))]
    refine integral_congr_ae (Eventually.of_forall fun y₁ => ?_)
    dsimp only
    by_cases hy : R • (y₁ : Amb d) ∈ B
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; dsimp only [Function.comp_apply]
      exact integral_sigma_deformPiece_pullback hd hN hz hUz hW hWR (K (eaDeformExt hd hz hUz R δ (R • (y₁ : Amb d))))
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  rw [h1, h2, h3, h4]

/-- Uniform derivative bounds of `eaDeformExt` on `closedBall (R • z) ((c_ea' d / 8) * R)`. -/
lemma eaDeformExt_deriv_bounds {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∃ D_def : ℝ, 1 ≤ D_def ∧
      ∀ {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {R t : ℝ} (_ : 0 < R) (_ : |t| ≤ deformDelta0 d hd),
        ContDiffOn ℝ ∞ (eaDeformExt hd ‹‖z‖ = 1› ‹∀ u, ⟪U u, z⟫_ℝ = 0› R t)
          (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)) ∧
        ∀ j, 1 ≤ j → j ≤ m → ∀ x : Amb d, ‖x - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R →
          ‖iteratedFDeriv ℝ j (eaDeformExt hd ‹‖z‖ = 1› ‹∀ u, ⟪U u, z⟫_ℝ = 0› R t) x‖ ≤
            D_def * R ^ (1 - (j : ℝ)) := by
  let S_o : Set (ℝ × Amb d) :=
    Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)
  let K_c : Set (ℝ × Amb d) :=
    Metric.closedBall (0 : ℝ) (1 / 4) ×ˢ Metric.closedBall (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 8)
  have hS_o : IsOpen S_o := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hK_sub : K_c ⊆ S_o := by
    rintro ⟨t, p⟩ ⟨ht, hp⟩
    exact ⟨by simp only [Metric.mem_closedBall, Metric.mem_ball, Real.dist_eq, sub_zero] at ht ⊢; linarith,
      by simp only [Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm] at hp ⊢; linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]⟩
  have hcd := modelDeformExt_contDiffOn hd
  have hbdd : ∀ j : ℕ, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ q ∈ K_c,
      ‖iteratedFDeriv ℝ j (fun w : ℝ × Amb d => modelDeformExt d hd w.1 w.2) q‖ ≤ Mj := fun j => by
    have hcont : ContinuousOn (fun q : ℝ × Amb d =>
        ‖iteratedFDeriv ℝ j (fun w : ℝ × Amb d => modelDeformExt d hd w.1 w.2) q‖) K_c :=
      ((hcd.continuousOn_iteratedFDerivWithin (m := j) (by simp) hS_o.uniqueDiffOn).mono hK_sub).norm.congr
        fun q hq => by dsimp only; rw [iteratedFDerivWithin_of_isOpen j hS_o (hK_sub hq)]
    obtain ⟨q0, _, hq0⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).exists_isMaxOn
      ⟨(0, Part4aEqualAreaAndDiv.z0 d), Metric.mem_closedBall_self (by norm_num),
        Metric.mem_closedBall_self (by linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd])⟩ hcont
    exact ⟨_, norm_nonneg _, fun q hq => hq0 hq⟩
  choose Mj hMj_nn hMj using hbdd
  set D_def : ℝ := 1 + ∑ j ∈ Finset.range (m + 1), Mj j
  have hD_ge : 1 ≤ D_def := by
    dsimp only [D_def]; linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.range (m + 1)) => hMj_nn j)]
  refine ⟨D_def, hD_ge, fun {z} hz {U} hUz {R t} hR ht => ?_⟩
  let J := Part4aEqualAreaAndDiv.frameIso d z hz U hUz
  have hJ_z0 : J (Part4aEqualAreaAndDiv.z0 d) = z := Part4aEqualAreaAndDiv.frameIso_apply_z0 d z hz U hUz
  have ht_ball : t ∈ Metric.ball (0 : ℝ) (1 / 2) := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith [(deformDelta0_spec hd).2.1]
  have hslice_cd : ContDiffOn ℝ ∞ (modelDeformExt d hd t)
      (Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) := by
    change ContDiffOn ℝ ∞ ((fun q : ℝ × Amb d => modelDeformExt d hd q.1 q.2) ∘ fun p : Amb d => (t, p)) _
    exact hcd.comp ((contDiffOn_const (c := t)).prodMk contDiffOn_id) fun p hp => ⟨ht_ball, hp⟩
  let L_in : Amb d →L[ℝ] Amb d := R⁻¹ • J.symm.toContinuousLinearMap
  have hmaps_in : Set.MapsTo L_in (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R))
      (Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) := fun x hx => by
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    have heq : L_in x - Part4aEqualAreaAndDiv.z0 d = R⁻¹ • J.symm (x - R • z) := by
      dsimp only [L_in]; simp only [smul_apply]
      rw [map_sub, map_smul, show J.symm z = Part4aEqualAreaAndDiv.z0 d by rw [← hJ_z0, J.symm_apply_apply],
        smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]; rfl
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), J.symm.norm_map, inv_mul_eq_div, div_lt_iff₀ hR]
    exact hx
  have hea_cd : ContDiffOn ℝ ∞ (eaDeformExt hd hz hUz R t)
      (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)) :=
    (J.toContinuousLinearMap.contDiff.comp_contDiffOn (hslice_cd.comp L_in.contDiff.contDiffOn hmaps_in)).const_smul R
  refine ⟨hea_cd, fun j hj1 hjm x hx => ?_⟩
  let L_out : Amb d →L[ℝ] Amb d := R • J.toContinuousLinearMap
  have hcomp_eq : eaDeformExt hd hz hUz R t = fun y => L_out (modelDeformExt d hd t (L_in y)) := rfl
  have hx_in : x ∈ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) := by
    rw [Metric.mem_ball, dist_eq_norm]; nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hp_in : L_in x ∈ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4) :=
    hmaps_in hx_in
  have hp_cb : L_in x ∈ Metric.closedBall (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 8) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have heq : L_in x - Part4aEqualAreaAndDiv.z0 d = R⁻¹ • J.symm (x - R • z) := by
      dsimp only [L_in]; simp only [smul_apply]
      rw [map_sub, map_smul, show J.symm z = Part4aEqualAreaAndDiv.z0 d by rw [← hJ_z0, J.symm_apply_apply],
        smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]; rfl
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), J.symm.norm_map, inv_mul_eq_div, div_le_iff₀ hR]
    exact hx
  have hLout_n : ‖L_out‖ ≤ R := ContinuousLinearMap.opNorm_le_bound _ hR.le fun v => by
    dsimp only [L_out]; rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (J.norm_map v).le hR.le
  have hLin_n : ‖L_in‖ ≤ R⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hR.le) fun v => by
    dsimp only [L_in]; rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact mul_le_mul_of_nonneg_left (J.symm.norm_map v).le (inv_nonneg.mpr hR.le)
  have h1 : iteratedFDeriv ℝ j (fun y => L_out (modelDeformExt d hd t (L_in y))) x =
      L_out.compContinuousMultilinearMap (iteratedFDeriv ℝ j (fun y => modelDeformExt d hd t (L_in y)) x) :=
    L_out.iteratedFDeriv_comp_left ((hslice_cd.comp L_in.contDiff.contDiffOn hmaps_in).contDiffAt
      (Metric.isOpen_ball.mem_nhds hx_in)) (by simp)
  rw [hcomp_eq, h1]
  have h2 := Part4bGeomOps.norm_iteratedFDeriv_comp_clm_le_of_open Metric.isOpen_ball hslice_cd L_in hLin_n hp_in (k := j) (by simp)
  have h3 : ‖iteratedFDeriv ℝ j (modelDeformExt d hd t) (L_in x)‖ ≤
      ‖iteratedFDeriv ℝ j (fun w : ℝ × Amb d => modelDeformExt d hd w.1 w.2) (t, L_in x)‖ := by
    have hcomp_inr : (modelDeformExt d hd t) = fun p => (fun w : ℝ × Amb d => modelDeformExt d hd w.1 w.2)
        ((t, (0 : Amb d)) + ContinuousLinearMap.inr ℝ ℝ (Amb d) p) := by
      ext p; simp
    have hpt : (t, (0 : Amb d)) + ContinuousLinearMap.inr ℝ ℝ (Amb d) (L_in x) = (t, L_in x) := by simp
    have hadd := Part4bGeomOps.iteratedFDeriv_comp_add_clm_of_open hS_o hcd (t, (0 : Amb d))
      (ContinuousLinearMap.inr ℝ ℝ (Amb d)) (x := L_in x) (by rw [hpt]; exact ⟨ht_ball, hp_in⟩) (k := j) (by simp)
    rw [hcomp_inr, hadd, hpt]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hinr : ‖ContinuousLinearMap.inr ℝ ℝ (Amb d)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [Prod.norm_def]
    calc ‖iteratedFDeriv ℝ j (fun w : ℝ × Amb d => modelDeformExt d hd w.1 w.2) (t, L_in x)‖ *
            ∏ _i : Fin j, ‖ContinuousLinearMap.inr ℝ ℝ (Amb d)‖
        ≤ ‖iteratedFDeriv ℝ j (fun w : ℝ × Amb d => modelDeformExt d hd w.1 w.2) (t, L_in x)‖ * 1 :=
          mul_le_mul_of_nonneg_left (by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_one₀ (norm_nonneg _) hinr) (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ j (fun w : ℝ × Amb d => modelDeformExt d hd w.1 w.2) (t, L_in x)‖ := mul_one _
  have h4 : ‖iteratedFDeriv ℝ j (fun w : ℝ × Amb d => modelDeformExt d hd w.1 w.2) (t, L_in x)‖ ≤ D_def := by
    have ht4 : |t| ≤ 1 / 4 := ht.trans (deformDelta0_spec hd).2.1
    have hle := hMj j (t, L_in x) ⟨by simpa [Metric.mem_closedBall, Real.dist_eq] using ht4, hp_cb⟩
    have hsum_le : Mj j ≤ D_def := by
      have := Finset.single_le_sum (fun i _ => hMj_nn i) (Finset.mem_range.mpr (by omega) : j ∈ Finset.range (m + 1))
      dsimp only [D_def]; linarith
    exact hle.trans hsum_le
  have hpow : R * (R⁻¹) ^ j = R ^ (1 - (j : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast R j, Real.rpow_sub hR, Real.rpow_one, div_eq_mul_inv]
  calc ‖L_out.compContinuousMultilinearMap (iteratedFDeriv ℝ j (fun y => modelDeformExt d hd t (L_in y)) x)‖
      ≤ ‖L_out‖ * ‖iteratedFDeriv ℝ j (fun y => modelDeformExt d hd t (L_in y)) x‖ :=
        L_out.norm_compContinuousMultilinearMap_le _
    _ ≤ R * (‖iteratedFDeriv ℝ j (modelDeformExt d hd t) (L_in x)‖ * (R⁻¹) ^ j) :=
        mul_le_mul hLout_n h2 (norm_nonneg _) hR.le
    _ ≤ R * (D_def * (R⁻¹) ^ j) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (h3.trans h4) (by positivity)) hR.le
    _ = D_def * (R * (R⁻¹) ^ j) := by ring
    _ = D_def * R ^ (1 - (j : ℝ)) := by rw [hpow]

/-- Pushforward of `HasClippedCount` from `B_δ` to `B'_δ` under `eaDeformExt`. -/
lemma hasClippedCount_deformPiece_pushforward {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : p ≤ (d : ℝ)) (m : ℕ) :
    ∃ C_push : ℝ, 1 ≤ C_push ∧
      ∀ {N n₁ : ℕ} (_ : 2 ≤ N) {x : Fin N → S d} {pts₁ : Fin n₁ → S d}
        {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W δ C_B : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (_ : |δ| ≤ deformDelta0 d hd),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let B : Set (Amb d) := deformPiece d hd z U R W δ
        let B' : Set (Amb d) := deformPiece d hd z U R W (-δ)
        (∀ f : Amb d → ℝ, ptsEvalOn d N n₁ pts₁ B' f = ptsEvalOn d N N x B (f ∘ eaDeformExt hd hz hUz R δ)) →
        HasClippedCount d N N x p m C_B B →
        HasClippedCount d N n₁ pts₁ p m (C_push * C_B) B' := by
  obtain ⟨D_def, hD_ge, hdef_bd⟩ := eaDeformExt_deriv_bounds hd m
  obtain ⟨C_rad, hC_rad, hrad_bd⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) m
  have hdp_nn : 0 ≤ (d : ℝ) - p := by linarith
  set C_comp : ℝ := (m.factorial : ℝ) * D_def ^ m
  set C_push : ℝ := (2 ^ m : ℝ) * (C_rad * (2 ^ m : ℝ)) * (C_comp * (16 : ℝ) ^ m) * (16 : ℝ) ^ ((d : ℝ) - p)
  have hC_comp_ge : 1 ≤ C_comp := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos m) (one_le_pow₀ hD_ge)
  have hC_push_ge : 1 ≤ C_push := by
    have h1 : (1 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have h2 : (1 : ℝ) ≤ C_rad * (2 ^ m : ℝ) := one_le_mul_of_one_le_of_one_le hC_rad h1
    have h3 : (1 : ℝ) ≤ C_comp * (16 : ℝ) ^ m := one_le_mul_of_one_le_of_one_le hC_comp_ge (one_le_pow₀ (by norm_num))
    have h4 : (1 : ℝ) ≤ (16 : ℝ) ^ ((d : ℝ) - p) := Real.one_le_rpow (by norm_num) hdp_nn
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4
  refine ⟨C_push, hC_push_ge, fun {N n₁} hN {x pts₁ z} hz {U} hUz {W δ C_B} hW1 hWR hδ => ?_⟩
  intro R B B' hpull hB_cc
  have hR : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le1 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 := by
    unfold Part4aEqualAreaAndDiv.c_ea' Part4aEqualAreaAndDiv.c_ea
    have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [Part4aEqualAreaAndDiv.delta_ea_le d hd])
    linarith
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hB'_meas : MeasurableSet B' := measurableSet_ellipsoidCut hd hz hUz hR hW_le_cea 1 _
  obtain ⟨hdef_cd, hdef_d⟩ := hdef_bd hz hUz hR hδ
  have hWR' : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R := hWR
  have hCB_nn : 0 ≤ C_B := hB_cc.2.1
  have hC_rad_nn : 0 ≤ C_rad := by linarith only [hC_rad]
  have hC_comp_nn : 0 ≤ C_comp := by linarith only [hC_comp_ge]
  have h2m_ge : (1 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  refine ⟨hB'_meas, mul_nonneg (by linarith only [hC_push_ge]) hCB_nn, fun x₀ t B_amp ψ hx₀ ht1 ht3 hB_nn hψ_cd hψ_supp hψ_bd => ?_⟩
  have ht_pos : 0 < t := by linarith
  -- Global smooth cutoff `χ_B(y) = stressChi (‖y - R • z‖ / (2 * W))` (= 1 on B, = 0 outside 4 * W ≤ (c_ea'/8)*R)
  let χ_B : Amb d → ℝ := fun y => stressChi (‖y - R • z‖ / (2 * W))
  have hχ_cd : ContDiff ℝ ∞ χ_B := radial_cutoff_contDiff (R • z) (2 * W)
  have hχ_one : ∀ y ∈ B, χ_B y = 1 := fun y hy => by
    have hy_ball : y ∈ eaBall d z U R W := deformPiece_subset_eaBall hd z U R W δ hy
    have hdist : ‖y - R • z‖ ≤ 2 * W := eaBall_dist_le hd hz hUz hR hW_le_cea hy_ball
    exact stressChi_one_of_Icc (by positivity) (by rw [div_le_one (by positivity)]; exact hdist)
  have hχ_zero : ∀ y : Amb d, 4 * W ≤ ‖y - R • z‖ → χ_B y = 0 := fun y hy =>
    stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith)
  -- Auxiliary globally smooth pullback `ψ_ext(y) = χ_B(y) * ψ (eaDeformExt y)`
  let ψ_ext : Amb d → ℝ := fun y => χ_B y * ψ (eaDeformExt hd hz hUz R δ y)
  have hψ_ext_cd : ContDiff ℝ (m : ℕ) ψ_ext := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : ‖y - R • z‖ < (Part4aEqualAreaAndDiv.c_ea' d / 4) * R
    · have h1 : ContDiffAt ℝ (m : ℕ) (eaDeformExt hd hz hUz R δ) y :=
        (hdef_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hy))).of_le (by simp)
      exact (hχ_cd.contDiffAt.of_le (by simp)).mul (hψ_cd.contDiffAt.comp y h1)
    · push Not at hy
      have hev : ψ_ext =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {w : Amb d | 4 * W < ‖w - R • z‖} :=
          isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
        filter_upwards [hopen.mem_nhds (show 4 * W < ‖y - R • z‖ by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd])] with w hw
        dsimp only [ψ_ext]; rw [hχ_zero w hw.le, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hpull_eq : ptsEvalOn d N n₁ pts₁ B' ψ = ptsEvalOn d N N x B ψ_ext := by
    rw [hpull ψ]
    refine ptsEvalOn_congr fun y hy => ?_
    dsimp only [ψ_ext, Function.comp_apply]; rw [hχ_one _ hy, one_mul]
  rw [hpull_eq]
  -- Helper: bound `‖D^j (ψ ∘ eaDeformExt) y‖` at scale `s_sc ≤ min t R` on `‖y - R • z‖ ≤ 4 * W`
  have hcomp_bd : ∀ (s_sc : ℝ), 0 < s_sc → s_sc ≤ t → s_sc ≤ R →
      ∀ y : Amb d, ‖y - R • z‖ ≤ 4 * W → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (ψ ∘ eaDeformExt hd hz hUz R δ) y‖ ≤
          (C_comp * B_amp) * s_sc ^ (-(j : ℝ)) := fun s_sc hs_pos hs_t hs_R y hy j hj => by
    have hy_8 : ‖y - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by linarith
    have hy_o : y ∈ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
    have hψ_at : ∀ i ≤ j, ‖iteratedFDeriv ℝ i ψ (eaDeformExt hd hz hUz R δ y)‖ ≤ B_amp * s_sc ^ (-(i : ℝ)) := fun i hi =>
      (hψ_bd i (by omega) _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hs_pos hs_t (neg_nonpos.mpr (Nat.cast_nonneg i))) hB_nn)
    have hdef_at : ∀ i, 1 ≤ i → i ≤ j →
        ‖iteratedFDeriv ℝ i (eaDeformExt hd hz hUz R δ) y‖ ≤ D_def * s_sc ^ (1 - (i : ℝ)) := fun i hi1 hij => by
      have hi1' : (1 : ℝ) - (i : ℝ) ≤ 0 := by
        have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
        linarith
      exact (hdef_d i hi1 (by omega) y hy_8).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hs_pos hs_R hi1') (by linarith))
    have hcm := norm_iteratedFDeriv_comp_rescaled (E := Amb d) (F := Amb d) (G := ℝ)
      Metric.isOpen_ball isOpen_univ (Set.mapsTo_univ _ _) hy_o hψ_cd.contDiffOn
      (hdef_cd.of_le (by simp)) (by exact_mod_cast hj) hs_pos hB_nn hD_ge hψ_at hdef_at
    refine hcm.trans ?_
    have hfac : (j.factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
    have hDp : D_def ^ j ≤ D_def ^ m := pow_le_pow_right₀ hD_ge hj
    have h1 : (j.factorial : ℝ) * B_amp * D_def ^ j ≤ (m.factorial : ℝ) * D_def ^ m * B_amp := by
      have := mul_le_mul hfac hDp (by positivity) (by positivity)
      nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by dsimp only [C_comp])
  -- Helper: multiply by `χ_B` at scale `s_sc ≤ 2 * W` to get global bound on `ψ_ext`
  have hmul_bd : ∀ (s_sc : ℝ), 0 < s_sc → s_sc ≤ 2 * W → s_sc ≤ t → s_sc ≤ R →
      ∀ j ≤ m, ∀ y : Amb d,
        ‖iteratedFDeriv ℝ j ψ_ext y‖ ≤ ((2 ^ m : ℝ) * C_rad * C_comp * B_amp) * s_sc ^ (-(j : ℝ)) := fun s_sc hs_pos hs_2W hs_t hs_R j hj y => by
    by_cases hy : 4 * W < ‖y - R • z‖
    · have hev : ψ_ext =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {w : Amb d | 4 * W < ‖w - R • z‖} :=
          isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
        filter_upwards [hopen.mem_nhds hy] with w hw
        dsimp only [ψ_ext]; rw [hχ_zero w hw.le, zero_mul]
      have h0_nn : 0 ≤ ((2 ^ m : ℝ) * C_rad * C_comp * B_amp) * s_sc ^ (-(j : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [h2m_ge]) hC_rad_nn) hC_comp_nn) hB_nn)
          (Real.rpow_nonneg hs_pos.le _)
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => simpa using h0_nn
      | succ j' => rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]; exact h0_nn
    · push Not at hy
      have hy_o : y ∈ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) := by
        rw [Metric.mem_ball, dist_eq_norm]; nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
      have hψ_comp_cd : ContDiffOn ℝ ((m : ℕ) : ℕ∞) (ψ ∘ eaDeformExt hd hz hUz R δ)
          (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)) :=
        hψ_cd.contDiffOn.comp (hdef_cd.of_le (by simp)) (Set.mapsTo_univ _ _)
      have hχ_b : ∀ i ≤ m, ‖iteratedFDeriv ℝ i χ_B y‖ ≤ C_rad * s_sc ^ (-(i : ℝ)) := fun i hi =>
        (hrad_bd (R • z) (2 * W) (by positivity) i hi y).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs_pos hs_2W (neg_nonpos.mpr (Nat.cast_nonneg i))) (by linarith))
      have hbil := Part4bGeomOps.norm_iteratedFDerivWithin_bilin_rescaled (ContinuousLinearMap.mul ℝ ℝ)
        Metric.isOpen_ball hy_o hs_pos (by linarith) (by positivity)
        (hχ_cd.contDiffOn.of_le (by simp)) hψ_comp_cd hχ_b (fun i hi => hcomp_bd s_sc hs_pos hs_t hs_R y hy i hi) hj
      have hmul_n : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => by
            rw [one_mul]; simp [Real.norm_eq_abs]
      exact hbil.trans (mul_le_mul_of_nonneg_right
        (by nlinarith [show 0 ≤ (2 ^ m : ℝ) * C_rad * (C_comp * B_amp) by positivity]) (by positivity))
  -- Split into Case 1 (`t ≤ 2 * W`) and Case 2 (`2 * W < t`)
  by_cases htW : t ≤ 2 * W
  · -- Check whether `B' ∩ closedBall x₀ t` is empty
    by_cases hempty : ∀ y ∈ B, ψ_ext y = 0
    · have h0 : ptsEvalOn d N N x B ψ_ext = 0 := by
        rw [ptsEvalOn_congr (g := fun _ => 0) (fun y hy => hempty _ hy), ptsEvalOn_zero]
      rw [h0, abs_zero]; positivity
    · push Not at hempty
      obtain ⟨x_p, hxp_B, hxp_ne⟩ := hempty
      have hxp_norm : ‖x_p‖ = R := by
        obtain ⟨u, ⟨huW, _⟩, rfl⟩ := hxp_B
        exact Part4aEqualAreaAndDiv.eaChart_norm d hd hz hUz hR (by
          unfold Part4aEqualAreaAndDiv.c_ea at hW_le_cea
          linarith [Real.sqrt_pos.mpr (Part4aEqualAreaAndDiv.delta_ea_pos d hd)])
      have hxp_dist : ‖x_p - R • z‖ ≤ 2 * W :=
        eaBall_dist_le hd hz hUz hR hW_le_cea (deformPiece_subset_eaBall hd z U R W δ hxp_B)
      have hxp'_in : ‖eaDeformExt hd hz hUz R δ x_p - x₀‖ ≤ t := by
        by_contra hgt; push Not at hgt
        exact hxp_ne (by dsimp only [ψ_ext]; rw [hψ_supp _ hgt, mul_zero])
      -- `ψ_ext` vanishes outside `closedBall x_p (4 * t)`!
      have hsupp_p : ∀ y : Amb d, 4 * t < ‖y - x_p‖ → ψ_ext y = 0 := fun y hy => by
        by_cases hy4 : 4 * W ≤ ‖y - R • z‖
        · dsimp only [ψ_ext]; rw [hχ_zero y hy4, zero_mul]
        · push Not at hy4
          have h4W_8 : 4 * W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by
            have hring : 4 * ((Part4aEqualAreaAndDiv.c_ea' d / 32) * R) = (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by ring
            linarith only [hring, hWR']
          have hbil := (eaDeformExt_bilip hd hz hUz hR hδ (a := y) (b := x_p)
            (by linarith only [hy4, h4W_8]) (by linarith only [hxp_dist, h4W_8, hW_pos])).1
          have htri : ‖eaDeformExt hd hz hUz R δ y - eaDeformExt hd hz hUz R δ x_p‖ ≤
              ‖eaDeformExt hd hz hUz R δ y - x₀‖ + ‖eaDeformExt hd hz hUz R δ x_p - x₀‖ := by
            have := norm_add_le (eaDeformExt hd hz hUz R δ y - x₀) (x₀ - eaDeformExt hd hz hUz R δ x_p)
            rw [norm_sub_rev x₀] at this; simpa [sub_add_sub_cancel] using this
          dsimp only [ψ_ext]; rw [hψ_supp _ (by linarith only [hy, hbil, htri, hxp'_in]), mul_zero]
      have h4t_le : 4 * t ≤ 3 * R := by nlinarith only [htW, hWR', hc'_le1, hR]
      set B_sc : ℝ := (2 ^ m : ℝ) * C_rad * C_comp * (4 : ℝ) ^ m * B_amp
      have hB_sc_nn : 0 ≤ B_sc :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [h2m_ge]) hC_rad_nn) hC_comp_nn) (pow_nonneg (by norm_num) m)) hB_nn
      have hres_bd : ∀ j ≤ m, ∀ y : Amb d,
          ‖iteratedFDeriv ℝ j ψ_ext y‖ ≤ B_sc * (4 * t) ^ (-(j : ℝ)) := fun j hj y => by
        have h1 := hmul_bd t ht_pos htW le_rfl (by linarith only [h4t_le, ht_pos]) j hj y
        have hpow : t ^ (-(j : ℝ)) = (4 : ℝ) ^ j * (4 * t) ^ (-(j : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) ht_pos.le, ← Real.rpow_natCast (4 : ℝ) j,
            ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel, Real.rpow_zero, one_mul]
        have h4le : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj
        have hpre_nn : 0 ≤ (2 ^ m : ℝ) * C_rad * C_comp * B_amp :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [h2m_ge]) hC_rad_nn) hC_comp_nn) hB_nn
        calc ‖iteratedFDeriv ℝ j ψ_ext y‖
            ≤ ((2 ^ m : ℝ) * C_rad * C_comp * B_amp) * ((4 : ℝ) ^ j * (4 * t) ^ (-(j : ℝ))) := by rw [← hpow]; exact h1
          _ ≤ ((2 ^ m : ℝ) * C_rad * C_comp * B_amp) * ((4 : ℝ) ^ m * (4 * t) ^ (-(j : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4le (Real.rpow_nonneg (by linarith only [ht_pos]) _)) hpre_nn
          _ = B_sc * (4 * t) ^ (-(j : ℝ)) := by dsimp only [B_sc]; ring
      have hcc := hB_cc.2.2 x_p (4 * t) B_sc ψ_ext
        hxp_norm (by linarith only [ht1]) h4t_le hB_sc_nn hψ_ext_cd hsupp_p hres_bd
      refine hcc.trans ?_
      rw [Real.mul_rpow (by norm_num) ht_pos.le]
      have h4_16_m : (4 : ℝ) ^ m ≤ (16 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      have h4_16_dp : (4 : ℝ) ^ ((d : ℝ) - p) ≤ (16 : ℝ) ^ ((d : ℝ) - p) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) hdp_nn
      have hpre_nn : 0 ≤ (2 ^ m : ℝ) * C_rad * C_comp := mul_nonneg (mul_nonneg (by linarith only [h2m_ge]) hC_rad_nn) hC_comp_nn
      have hfac_nn : 0 ≤ C_B * B_amp * t ^ ((d : ℝ) - p) := mul_nonneg (mul_nonneg hCB_nn hB_nn) (Real.rpow_nonneg ht_pos.le _)
      have ha : (2 ^ m : ℝ) * C_rad * C_comp ≤ (2 ^ m : ℝ) * (C_rad * (2 ^ m : ℝ)) * C_comp := by
        calc (2 ^ m : ℝ) * C_rad * C_comp = ((2 ^ m : ℝ) * C_rad * C_comp) * 1 := (mul_one _).symm
          _ ≤ ((2 ^ m : ℝ) * C_rad * C_comp) * (2 ^ m : ℝ) := mul_le_mul_of_nonneg_left h2m_ge hpre_nn
          _ = (2 ^ m : ℝ) * (C_rad * (2 ^ m : ℝ)) * C_comp := by ring
      have hb : (4 : ℝ) ^ m * (4 : ℝ) ^ ((d : ℝ) - p) ≤ (16 : ℝ) ^ m * (16 : ℝ) ^ ((d : ℝ) - p) :=
        mul_le_mul h4_16_m h4_16_dp (Real.rpow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) m)
      have hab : (2 ^ m : ℝ) * C_rad * C_comp * (4 : ℝ) ^ m * (4 : ℝ) ^ ((d : ℝ) - p) ≤ C_push := by
        calc (2 ^ m : ℝ) * C_rad * C_comp * (4 : ℝ) ^ m * (4 : ℝ) ^ ((d : ℝ) - p)
            = ((2 ^ m : ℝ) * C_rad * C_comp) * ((4 : ℝ) ^ m * (4 : ℝ) ^ ((d : ℝ) - p)) := by ring
          _ ≤ ((2 ^ m : ℝ) * (C_rad * (2 ^ m : ℝ)) * C_comp) * ((16 : ℝ) ^ m * (16 : ℝ) ^ ((d : ℝ) - p)) :=
              mul_le_mul ha hb (mul_nonneg (pow_nonneg (by norm_num) m) (Real.rpow_nonneg (by norm_num) _))
                (mul_nonneg (mul_nonneg (by linarith only [h2m_ge]) (mul_nonneg hC_rad_nn (by linarith only [h2m_ge]))) hC_comp_nn)
          _ = C_push := by dsimp only [C_push]; ring
      calc C_B * B_sc * ((4 : ℝ) ^ ((d : ℝ) - p) * t ^ ((d : ℝ) - p))
          = (C_B * B_amp * t ^ ((d : ℝ) - p)) * ((2 ^ m : ℝ) * C_rad * C_comp * (4 : ℝ) ^ m * (4 : ℝ) ^ ((d : ℝ) - p)) := by dsimp only [B_sc]; ring
        _ ≤ (C_B * B_amp * t ^ ((d : ℝ) - p)) * C_push := mul_le_mul_of_nonneg_left hab hfac_nn
        _ = C_push * C_B * B_amp * t ^ ((d : ℝ) - p) := by ring
  · -- Case 2: `2 * W < t`, test at `(R • z, 4 * W)`
    push Not at htW
    have hRz_norm : ‖R • z‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hz, mul_one]
    have h4W_le : 4 * W ≤ 3 * R := by nlinarith only [hWR', hc'_le1, hR]
    have hsupp_z : ∀ y : Amb d, 4 * W < ‖y - R • z‖ → ψ_ext y = 0 := fun y hy => by
      dsimp only [ψ_ext]; rw [hχ_zero y hy.le, zero_mul]
    set B_sc : ℝ := (2 ^ m : ℝ) * C_rad * C_comp * (4 : ℝ) ^ m * B_amp
    have hB_sc_nn : 0 ≤ B_sc :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [h2m_ge]) hC_rad_nn) hC_comp_nn) (pow_nonneg (by norm_num) m)) hB_nn
    have hres_bd : ∀ j ≤ m, ∀ y : Amb d,
        ‖iteratedFDeriv ℝ j ψ_ext y‖ ≤ B_sc * (4 * W) ^ (-(j : ℝ)) := fun j hj y => by
      have h1 := hmul_bd W hW_pos (by linarith only [hW_pos]) (by linarith only [htW, hW_pos]) (by linarith only [h4W_le, hW_pos]) j hj y
      have hpow : W ^ (-(j : ℝ)) = (4 : ℝ) ^ j * (4 * W) ^ (-(j : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hW_pos.le, ← Real.rpow_natCast (4 : ℝ) j,
          ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel, Real.rpow_zero, one_mul]
      have h4le : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj
      have hpre_nn : 0 ≤ (2 ^ m : ℝ) * C_rad * C_comp * B_amp :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [h2m_ge]) hC_rad_nn) hC_comp_nn) hB_nn
      calc ‖iteratedFDeriv ℝ j ψ_ext y‖
          ≤ ((2 ^ m : ℝ) * C_rad * C_comp * B_amp) * ((4 : ℝ) ^ j * (4 * W) ^ (-(j : ℝ))) := by rw [← hpow]; exact h1
        _ ≤ ((2 ^ m : ℝ) * C_rad * C_comp * B_amp) * ((4 : ℝ) ^ m * (4 * W) ^ (-(j : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4le (Real.rpow_nonneg (by linarith only [hW_pos]) _)) hpre_nn
        _ = B_sc * (4 * W) ^ (-(j : ℝ)) := by dsimp only [B_sc]; ring
    have hcc := hB_cc.2.2 (R • z) (4 * W) B_sc ψ_ext
      hRz_norm (by linarith only [hW1]) h4W_le hB_sc_nn hψ_ext_cd hsupp_z hres_bd
    refine hcc.trans ?_
    have h4W_t : (4 * W) ^ ((d : ℝ) - p) ≤ (2 * t) ^ ((d : ℝ) - p) :=
      Real.rpow_le_rpow (by linarith only [hW_pos]) (by linarith only [htW]) hdp_nn
    rw [Real.mul_rpow (by norm_num) ht_pos.le] at h4W_t
    have h2_16_dp : (2 : ℝ) ^ ((d : ℝ) - p) ≤ (16 : ℝ) ^ ((d : ℝ) - p) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) hdp_nn
    have h4_16_m : (4 : ℝ) ^ m ≤ (16 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have hpre_nn : 0 ≤ (2 ^ m : ℝ) * C_rad * C_comp := mul_nonneg (mul_nonneg (by linarith only [h2m_ge]) hC_rad_nn) hC_comp_nn
    have hfac_nn : 0 ≤ C_B * B_amp * t ^ ((d : ℝ) - p) := mul_nonneg (mul_nonneg hCB_nn hB_nn) (Real.rpow_nonneg ht_pos.le _)
    have ha : (2 ^ m : ℝ) * C_rad * C_comp ≤ (2 ^ m : ℝ) * (C_rad * (2 ^ m : ℝ)) * C_comp := by
      calc (2 ^ m : ℝ) * C_rad * C_comp = ((2 ^ m : ℝ) * C_rad * C_comp) * 1 := (mul_one _).symm
        _ ≤ ((2 ^ m : ℝ) * C_rad * C_comp) * (2 ^ m : ℝ) := mul_le_mul_of_nonneg_left h2m_ge hpre_nn
        _ = (2 ^ m : ℝ) * (C_rad * (2 ^ m : ℝ)) * C_comp := by ring
    have hb : (4 : ℝ) ^ m * (2 : ℝ) ^ ((d : ℝ) - p) ≤ (16 : ℝ) ^ m * (16 : ℝ) ^ ((d : ℝ) - p) :=
      mul_le_mul h4_16_m h2_16_dp (Real.rpow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) m)
    have hab : (2 ^ m : ℝ) * C_rad * C_comp * (4 : ℝ) ^ m * (2 : ℝ) ^ ((d : ℝ) - p) ≤ C_push := by
      calc (2 ^ m : ℝ) * C_rad * C_comp * (4 : ℝ) ^ m * (2 : ℝ) ^ ((d : ℝ) - p)
          = ((2 ^ m : ℝ) * C_rad * C_comp) * ((4 : ℝ) ^ m * (2 : ℝ) ^ ((d : ℝ) - p)) := by ring
        _ ≤ ((2 ^ m : ℝ) * (C_rad * (2 ^ m : ℝ)) * C_comp) * ((16 : ℝ) ^ m * (16 : ℝ) ^ ((d : ℝ) - p)) :=
            mul_le_mul ha hb (mul_nonneg (pow_nonneg (by norm_num) m) (Real.rpow_nonneg (by norm_num) _))
              (mul_nonneg (mul_nonneg (by linarith only [h2m_ge]) (mul_nonneg hC_rad_nn (by linarith only [h2m_ge]))) hC_comp_nn)
        _ = C_push := by dsimp only [C_push]; ring
    calc C_B * B_sc * (4 * W) ^ ((d : ℝ) - p)
        ≤ C_B * B_sc * ((2 : ℝ) ^ ((d : ℝ) - p) * t ^ ((d : ℝ) - p)) :=
          mul_le_mul_of_nonneg_left h4W_t (mul_nonneg hCB_nn hB_sc_nn)
      _ = (C_B * B_amp * t ^ ((d : ℝ) - p)) * ((2 ^ m : ℝ) * C_rad * C_comp * (4 : ℝ) ^ m * (2 : ℝ) ^ ((d : ℝ) - p)) := by dsimp only [B_sc]; ring
      _ ≤ (C_B * B_amp * t ^ ((d : ℝ) - p)) * C_push := mul_le_mul_of_nonneg_left hab hfac_nn
      _ = C_push * C_B * B_amp * t ^ ((d : ℝ) - p) := by ring

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless

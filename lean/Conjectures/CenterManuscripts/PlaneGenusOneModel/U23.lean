import Conjectures.CenterManuscripts.PlaneGenusOneModel.U28

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.
-/
noncomputable section

namespace Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent

open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
open Conjectures.CenterManuscripts.PlaneHighAux
open scoped Polynomial.Bivariate nonZeroDivisors

section MainExports

lemma exists_rational_map_of_jacobian_data {l : Code} (h1 : one l) (data : JacobianData l) :
    ∃ (r₁ d₁ r₂ d₂ : Code),
      ¬ (q l ∣ q d₁) ∧ ¬ (q l ∣ q d₂) ∧
      (∀ x₀ : ℚ, ¬ (q l ∣ q r₁ - MvPolynomial.C x₀ * q d₁)) ∧
      q l ∣ q r₂ ^ 2 * q d₁ ^ 3 -
        (q r₁ ^ 3 + MvPolynomial.C data.A * q r₁ * q d₁ ^ 2 + MvPolynomial.C data.B * q d₁ ^ 3) * q d₂ ^ 2 := by
  let _ : Field data.M := data.instField
  let _ : Algebra K data.M := data.instAlgK
  let _ : Algebra ℚ data.M := data.instAlgQ
  have hcz : CharZero data.M := charZero_of_injective_algebraMap (algebraMap ℚ data.M).injective
  have hlz : MvPolynomial.aeval (R := ℚ) data.v (q l) = 0 :=
    (aeval_q_eq data.v l).trans data.aeval_zero
  obtain ⟨a₁, b₁, hphiX⟩ := (IntermediateField.mem_adjoin_range_iff ℚ data.v data.phiX).mp data.phiX_mem
  have hb₁_ne : MvPolynomial.aeval (R := ℚ) data.v b₁ ≠ 0 := by
    intro h0
    have hX0 : data.phiX = 0 := by rw [hphiX, h0, div_zero]
    exact data.phiX_trans (hX0 ▸ isAlgebraic_zero)
  obtain ⟨a₂', b₂', hphiY'⟩ := (IntermediateField.mem_adjoin_range_iff ℚ data.v data.phiY).mp data.phiY_mem
  have hex₂ : ∃ a₂ b₂ : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.aeval (R := ℚ) data.v b₂ ≠ 0 ∧
      data.phiY = MvPolynomial.aeval (R := ℚ) data.v a₂ / MvPolynomial.aeval (R := ℚ) data.v b₂ := by
    by_cases h0 : MvPolynomial.aeval (R := ℚ) data.v b₂' = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hphiY', h0, div_zero, map_zero, zero_div]
    · exact ⟨a₂', b₂', h0, hphiY'⟩
  obtain ⟨a₂, b₂, hb₂_ne, hphiY⟩ := hex₂
  obtain ⟨k₁, r₁, d₁, hk₁, hr₁, hd₁⟩ := PlaneG0.scale_pair a₁ b₁
  obtain ⟨k₂, r₂, d₂, hk₂, hr₂, hd₂⟩ := PlaneG0.scale_pair a₂ b₂
  have hk₁_ne : (k₁ : data.M) ≠ 0 := Nat.cast_ne_zero.mpr hk₁.ne'
  have hk₂_ne : (k₂ : data.M) ≠ 0 := Nat.cast_ne_zero.mpr hk₂.ne'
  have hqr₁ : MvPolynomial.aeval (R := ℚ) data.v (q r₁) = (k₁ : data.M) * MvPolynomial.aeval (R := ℚ) data.v a₁ := by
    change MvPolynomial.aeval (R := ℚ) data.v (PlaneG0.overQ r₁) = _
    rw [hr₁, map_mul, map_natCast]
  have hqd₁ : MvPolynomial.aeval (R := ℚ) data.v (q d₁) = (k₁ : data.M) * MvPolynomial.aeval (R := ℚ) data.v b₁ := by
    change MvPolynomial.aeval (R := ℚ) data.v (PlaneG0.overQ d₁) = _
    rw [hd₁, map_mul, map_natCast]
  have hqr₂ : MvPolynomial.aeval (R := ℚ) data.v (q r₂) = (k₂ : data.M) * MvPolynomial.aeval (R := ℚ) data.v a₂ := by
    change MvPolynomial.aeval (R := ℚ) data.v (PlaneG0.overQ r₂) = _
    rw [hr₂, map_mul, map_natCast]
  have hqd₂ : MvPolynomial.aeval (R := ℚ) data.v (q d₂) = (k₂ : data.M) * MvPolynomial.aeval (R := ℚ) data.v b₂ := by
    change MvPolynomial.aeval (R := ℚ) data.v (PlaneG0.overQ d₂) = _
    rw [hd₂, map_mul, map_natCast]
  have hd₁_ne : MvPolynomial.aeval (R := ℚ) data.v (q d₁) ≠ 0 := by
    rw [hqd₁]; exact mul_ne_zero hk₁_ne hb₁_ne
  have hd₂_ne : MvPolynomial.aeval (R := ℚ) data.v (q d₂) ≠ 0 := by
    rw [hqd₂]; exact mul_ne_zero hk₂_ne hb₂_ne
  have hphiX_q : data.phiX = MvPolynomial.aeval (R := ℚ) data.v (q r₁) / MvPolynomial.aeval (R := ℚ) data.v (q d₁) := by
    rw [hqr₁, hqd₁, mul_div_mul_left _ _ hk₁_ne, ← hphiX]
  have hphiY_q : data.phiY = MvPolynomial.aeval (R := ℚ) data.v (q r₂) / MvPolynomial.aeval (R := ℚ) data.v (q d₂) := by
    rw [hqr₂, hqd₂, mul_div_mul_left _ _ hk₂_ne, ← hphiY]
  refine ⟨r₁, d₁, r₂, d₂, ?_, ?_, ?_, ?_⟩
  · rintro ⟨w, hw⟩
    apply hd₁_ne
    have h1' := congrArg (MvPolynomial.aeval (R := ℚ) data.v) hw
    rw [map_mul, hlz, zero_mul] at h1'
    exact h1'
  · rintro ⟨w, hw⟩
    apply hd₂_ne
    have h1' := congrArg (MvPolynomial.aeval (R := ℚ) data.v) hw
    rw [map_mul, hlz, zero_mul] at h1'
    exact h1'
  · intro x₀ hdiv
    obtain ⟨w, hw⟩ := hdiv
    have h1' := congrArg (MvPolynomial.aeval (R := ℚ) data.v) hw
    rw [map_sub, map_mul, map_mul, MvPolynomial.aeval_C, hlz, zero_mul, sub_eq_zero] at h1'
    have hX_const : data.phiX = algebraMap K data.M (algebraMap ℚ K x₀) := by
      have hQK : algebraMap ℚ data.M x₀ = algebraMap K data.M (algebraMap ℚ K x₀) :=
        RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ data.M)
          ((algebraMap K data.M).comp (algebraMap ℚ K))) x₀
      rw [hphiX_q, h1', mul_div_cancel_right₀ _ hd₁_ne, hQK]
    exact data.phiX_trans (hX_const ▸ isAlgebraic_algebraMap (algebraMap ℚ K x₀))
  · apply dvd_q_of_aeval_zero h1.1 data.v hlz data.exists_trans
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C]
    have hQK (r : ℚ) : algebraMap ℚ data.M r = algebraMap K data.M (algebraMap ℚ K r) :=
      RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ data.M)
        ((algebraMap K data.M).comp (algebraMap ℚ K))) r
    rw [hQK data.A, hQK data.B]
    have heq := data.phi_eqn
    rw [hphiX_q, hphiY_q] at heq
    field_simp [hd₁_ne, hd₂_ne] at heq
    linear_combination heq

theorem exists_rational_map_to_elliptic {l : Code} (h1 : one l) :
    ∃ (A B : ℚ) (r₁ d₁ r₂ d₂ : Code),
      (shortCurve A B).IsElliptic ∧
      ¬ (q l ∣ q d₁) ∧ ¬ (q l ∣ q d₂) ∧
      (∀ x₀ : ℚ, ¬ (q l ∣ q r₁ - MvPolynomial.C x₀ * q d₁)) ∧
      q l ∣ q r₂ ^ 2 * q d₁ ^ 3 -
        (q r₁ ^ 3 + MvPolynomial.C A * q r₁ * q d₁ ^ 2 + MvPolynomial.C B * q d₁ ^ 3) * q d₂ ^ 2 := by
  obtain ⟨data⟩ := exists_jacobian_data h1
  obtain ⟨r₁, d₁, r₂, d₂, hd₁, hd₂, hnc, hwe⟩ := exists_rational_map_of_jacobian_data h1 data
  exact ⟨data.A, data.B, r₁, d₁, r₂, d₂, data.isElliptic, hd₁, hd₂, hnc, hwe⟩

theorem exists_birational_elliptic_of_smooth_full {l : Code} (h1 : one l)
    (hsmooth : ∃ u₀ ∈ Z l, ¬ bad l u₀) :
    ∃ (A B : ℚ), (shortCurve A B).IsElliptic ∧
      (∃ x y : (shortCurve A B).toAffine.FunctionField,
        MvPolynomial.aeval ![x, y] (poly l) = 0 ∧
        (Transcendental ℚ x ∨ Transcendental ℚ y)) ∧
      ((Z l).Infinite ↔ Infinite (shortCurve A B).toAffine.Point) := by
  obtain ⟨data⟩ := exists_jacobian_data h1
  obtain ⟨u₀, hu₀, hnbad⟩ := hsmooth
  let _ : Field data.M := data.instField
  let _ : Algebra K data.M := data.instAlgK
  let _ : Algebra ℚ data.M := data.instAlgQ
  have hEJ_ell : (shortCurve data.A data.B).IsElliptic := data.isElliptic
  obtain ⟨birat⟩ := exists_birational_elliptic_of_smooth h1 data hu₀ hnbad
  let v0 : (shortCurve data.A data.B).toAffine.FunctionField :=
    birat.symm ⟨data.v 0, IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩⟩
  let v1 : (shortCurve data.A data.B).toAffine.FunctionField :=
    birat.symm ⟨data.v 1, IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩⟩
  have hv_zero : MvPolynomial.aeval ![v0, v1] (poly l) = 0 := by
    apply birat.injective
    apply Subtype.ext
    rw [map_zero, IntermediateField.coe_zero]
    have hmap (p : MvPolynomial (Fin 2) ℤ) :
        ((birat (MvPolynomial.aeval ![v0, v1] p) : coords data.v) : data.M) =
          MvPolynomial.aeval data.v p := by
      induction p using MvPolynomial.induction_on with
      | C m =>
        simp only [MvPolynomial.aeval_C]
        have h1' : algebraMap ℤ (shortCurve data.A data.B).toAffine.FunctionField m = (m : _) :=
          RingHom.congr_fun (Subsingleton.elim _ (Int.castRingHom _)) m
        have h2' : algebraMap ℤ data.M m = (m : data.M) :=
          RingHom.congr_fun (Subsingleton.elim _ (Int.castRingHom _)) m
        rw [h1', map_intCast, h2']
        exact map_intCast (coords data.v).val m
      | add p₁ p₂ h₁ h₂ =>
        simp only [map_add, IntermediateField.coe_add, h₁, h₂]
      | mul_X p k h =>
        simp only [map_mul, MvPolynomial.aeval_X, IntermediateField.coe_mul, h]
        congr 1
        fin_cases k
        · change ((birat v0 : coords data.v) : data.M) = data.v 0
          rw [birat.apply_symm_apply]
        · change ((birat v1 : coords data.v) : data.M) = data.v 1
          rw [birat.apply_symm_apply]
    rw [hmap (poly l)]
    exact data.aeval_zero
  have hv_tr : Transcendental ℚ v0 ∨ Transcendental ℚ v1 := by
    obtain ⟨k, hk⟩ := data.exists_trans
    have htrQ (w : (shortCurve data.A data.B).toAffine.FunctionField)
        (hw : Transcendental K ((birat w : coords data.v) : data.M)) : Transcendental ℚ w := by
      intro ha
      have haM : IsAlgebraic ℚ ((birat w : coords data.v) : data.M) := by
        obtain ⟨p, hp0, hpe⟩ := ha
        refine ⟨p, hp0, ?_⟩
        have hval (r : ℚ[X]) : ((birat (aeval w r) : coords data.v) : data.M) =
            aeval ((birat w : coords data.v) : data.M) r := by
          induction r using Polynomial.induction_on' with
          | add r₁ r₂ h₁ h₂ => simp only [map_add, IntermediateField.coe_add, h₁, h₂]
          | monomial n c =>
            simp only [aeval_monomial, map_mul, map_pow, AlgEquiv.commutes,
              IntermediateField.coe_mul, IntermediateField.coe_pow]
            congr 1
            exact (IsScalarTower.algebraMap_apply ℚ (coords data.v) data.M c).symm
        rw [← hval, hpe, map_zero, IntermediateField.coe_zero]
      exact hw (haM.tower_top K)
    fin_cases k
    · left
      exact htrQ v0 (by rw [birat.apply_symm_apply]; exact hk)
    · right
      exact htrQ v1 (by rw [birat.apply_symm_apply]; exact hk)
  obtain ⟨r₁, d₁, r₂, d₂, hd₁, hd₂, hnc, hwe⟩ := exists_rational_map_of_jacobian_data h1 data
  refine ⟨data.A, data.B, hEJ_ell, ⟨v0, v1, hv_zero, hv_tr⟩, ?_, ?_⟩
  · intro hZinf
    by_contra hnotinf
    rw [not_infinite_iff_finite] at hnotinf
    exact hZinf (finite_zeros_of_finite_elliptic h1 data.A data.B r₁ d₁ r₂ d₂ hd₁ hd₂ hnc hwe hnotinf)
  · intro hEinf
    exact infinite_zeros_of_elliptic_func_map data.A data.B hEinf v0 v1 hv_zero hv_tr

end MainExports

end Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent

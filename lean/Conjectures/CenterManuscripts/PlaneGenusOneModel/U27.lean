import Conjectures.CenterManuscripts.PlaneGenusOneModel.U24

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent_Equiv.
-/
noncomputable section

namespace Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent

open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
open Conjectures.CenterManuscripts.PlaneHighAux
open scoped Polynomial.Bivariate nonZeroDivisors

section AlgEquivClassification

variable {L : Type*} [Field L] [CharZero L]

omit [CharZero L] in
lemma val_of_algebraMap_ne_zero {M : Type*} [Field M] [Algebra L M]
    (W : ValuationSubring M) (hL : ∀ c : L, algebraMap L M c ∈ W) {c : L} (hc : c ≠ 0) :
    W.valuation (algebraMap L M c) = 1 :=
  (Valuation.IsTrivialOn.of_le_one W.valuation
    (fun k => (W.valuation_le_one_iff _).mpr (hL k))).eq_one c hc

lemma shortCurve_val_V_sq {a b : L}
    (W : ValuationSubring (shortCurve a b).toAffine.FunctionField)
    (hW : (cubicModel (shortCurve a b).toAffine).overInfinity W) :
    W.valuation (V (shortCurve a b).toAffine) ^ 2 =
      W.valuation (U (shortCurve a b).toAffine) ^ 3 := by
  let E := (shortCurve a b).toAffine
  have h1 := (cubicModel E).w_value W hW
  have h2 : (cubicModel E).w = 2 * V E := by
    simp [cubicModel, completedY, E]
  have h3 : (cubicModel E).u = U E := rfl
  rw [h2, h3, map_mul] at h1
  have htwo : W.valuation (2 : E.FunctionField) = 1 := by
    have ht : (2 : E.FunctionField) = algebraMap L E.FunctionField (2 : L) :=
      (map_ofNat (algebraMap L E.FunctionField) 2).symm
    rw [ht]
    exact val_of_algebraMap_ne_zero W hW.1 (by norm_num)
  rw [htwo, one_mul] at h1
  exact h1

lemma translateAut_U_eq_of_some [DecidableEq L] {a b : L} [(shortCurve a b).IsElliptic]
    [DecidableEq (shortCurve a b).toAffine.FunctionField]
    {x₀ y₀ : L} (hp : (shortCurve a b).toAffine.Nonsingular x₀ y₀) :
    let E := (shortCurve a b).toAffine
    let M := E.FunctionField
    translateAut a b (.some x₀ y₀ hp) (U E) =
      ((V E - algebraMap L M y₀) / (U E - algebraMap L M x₀)) ^ 2 -
        U E - algebraMap L M x₀ := by
  let E := (shortCurve a b).toAffine
  let M := E.FunctionField
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap L M).injective
  have : (shortCurve (algebraMap L M a) (algebraMap L M b)).IsElliptic :=
    isElliptic_map_shortCurve (algebraMap L M)
  have hgen := translateAut_gen a b (.some x₀ y₀ hp)
  have hne : U E ≠ algebraMap L M x₀ := fun h =>
    trU E (h.symm ▸ isAlgebraic_algebraMap x₀)
  have hxy : ¬(U E = algebraMap L M x₀ ∧
      V E = (shortCurve (algebraMap L M a) (algebraMap L M b)).toAffine.negY
        (algebraMap L M x₀) (algebraMap L M y₀)) := fun h => hne h.1
  unfold genPoint constPoint at hgen
  rw [pointMapAlg_some, pointMap_some, WeierstrassCurve.Affine.Point.add_some hxy,
    WeierstrassCurve.Affine.Point.some.injEq] at hgen
  have hU := hgen.1
  rw [shortCurve_slope_of_X_ne _ _ hne, shortCurve_addX] at hU
  exact hU

lemma translateAut_U_not_mem_at_center [DecidableEq L] {a b : L} [(shortCurve a b).IsElliptic]
    [DecidableEq (shortCurve a b).toAffine.FunctionField]
    (W : ValuationSubring (shortCurve a b).toAffine.FunctionField)
    (hL : ∀ c : L, algebraMap L (shortCurve a b).toAffine.FunctionField c ∈ W)
    {x₀ y₀ : L} (hp : (shortCurve a b).toAffine.Nonsingular x₀ y₀)
    (hx : W.valuation (U (shortCurve a b).toAffine - algebraMap L _ x₀) < 1)
    (hy : W.valuation (V (shortCurve a b).toAffine - algebraMap L _ y₀) < 1) :
    translateAut a b (-(WeierstrassCurve.Affine.Point.some x₀ y₀ hp))
      (U (shortCurve a b).toAffine) ∉ W := by
  let E := (shortCurve a b).toAffine
  let M := E.FunctionField
  have heq_pt : y₀ ^ 2 = x₀ ^ 3 + a * x₀ + b := (shortCurve_nonsingular_iff x₀ y₀).mp hp
  have hneg : -(WeierstrassCurve.Affine.Point.some x₀ y₀ hp : (shortCurve a b).toAffine.Point) =
      .some x₀ (-y₀) ((shortCurve_nonsingular_iff x₀ (-y₀)).mpr (by rw [neg_sq]; exact heq_pt)) := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨rfl, shortCurve_negY a b x₀ y₀⟩
  rw [hneg, translateAut_U_eq_of_some]
  simp only [map_neg, sub_neg_eq_add]
  have hUle : W.valuation (U E) ≤ 1 := by
    have h1 : U E = (U E - algebraMap L M x₀) + algebraMap L M x₀ := by ring
    rw [h1]
    exact W.valuation.map_add_le hx.le ((W.valuation_le_one_iff _).mpr (hL x₀))
  have hUx : W.valuation (U E + algebraMap L M x₀) ≤ 1 :=
    W.valuation.map_add_le hUle ((W.valuation_le_one_iff _).mpr (hL x₀))
  have hdx_ne : U E - algebraMap L M x₀ ≠ 0 := fun h =>
    trU E ((sub_eq_zero.mp h).symm ▸ isAlgebraic_algebraMap x₀)
  have hdx_pos : 0 < W.valuation (U E - algebraMap L M x₀) :=
    zero_lt_iff.mpr (mt W.valuation.zero_iff.mp hdx_ne)
  suffices hlam : 1 < W.valuation (((V E + algebraMap L M y₀) / (U E - algebraMap L M x₀)) ^ 2) by
    intro hmem
    have hle := (W.valuation_le_one_iff _).mpr hmem
    have hlt : W.valuation (-(U E + algebraMap L M x₀)) <
        W.valuation (((V E + algebraMap L M y₀) / (U E - algebraMap L M x₀)) ^ 2) := by
      rw [Valuation.map_neg]
      exact hUx.trans_lt hlam
    have heq : ((V E + algebraMap L M y₀) / (U E - algebraMap L M x₀)) ^ 2 - U E -
        algebraMap L M x₀ =
        ((V E + algebraMap L M y₀) / (U E - algebraMap L M x₀)) ^ 2 +
          -(U E + algebraMap L M x₀) := by ring
    rw [heq, W.valuation.map_add_eq_of_lt_left hlt] at hle
    exact not_lt_of_ge hle hlam
  by_cases hy0 : y₀ = 0
  · subst hy0
    rw [map_zero, add_zero]
    have hgrad : 3 * x₀ ^ 2 + a ≠ 0 :=
      (shortCurve_grad_ne_zero hp).resolve_left (by simp)
    have hnum_eq : (V E / (U E - algebraMap L M x₀)) ^ 2 =
        ((U E - algebraMap L M x₀) * (U E + algebraMap L M (2 * x₀)) +
          algebraMap L M (3 * x₀ ^ 2 + a)) / (U E - algebraMap L M x₀) := by
      have hv := shortCurve_V_sq a b
      have h0 : (0 : M) = algebraMap L M x₀ ^ 3 + algebraMap L M a * algebraMap L M x₀ +
          algebraMap L M b := by
        have h1 := congrArg (algebraMap L M) heq_pt
        simp only [zero_pow (by decide : 2 ≠ 0), map_zero, map_add, map_mul, map_pow] at h1
        exact h1
      rw [div_pow, hv]
      field_simp [hdx_ne]
      simp only [map_add, map_mul, map_pow, map_ofNat]
      linear_combination -h0
    rw [hnum_eq, map_div₀]
    have hterm1 : W.valuation ((U E - algebraMap L M x₀) * (U E + algebraMap L M (2 * x₀))) < 1 := by
      rw [map_mul]
      have h2 : W.valuation (U E + algebraMap L M (2 * x₀)) ≤ 1 :=
        W.valuation.map_add_le hUle ((W.valuation_le_one_iff _).mpr (hL (2 * x₀)))
      exact (mul_le_mul_of_nonneg_left h2 zero_le).trans_lt (by simpa using hx)
    have hterm2 : W.valuation (algebraMap L M (3 * x₀ ^ 2 + a)) = 1 :=
      val_of_algebraMap_ne_zero W hL hgrad
    have hnum : W.valuation ((U E - algebraMap L M x₀) * (U E + algebraMap L M (2 * x₀)) +
        algebraMap L M (3 * x₀ ^ 2 + a)) = 1 := by
      rw [W.valuation.map_add_eq_of_lt_right (hterm2 ▸ hterm1), hterm2]
    rw [hnum, one_div]
    exact (one_lt_inv₀ hdx_pos).mpr hx
  · have h2y : 2 * y₀ ≠ 0 := mul_ne_zero two_ne_zero hy0
    have hval2y : W.valuation (algebraMap L M (2 * y₀)) = 1 :=
      val_of_algebraMap_ne_zero W hL h2y
    have hsum : V E + algebraMap L M y₀ = (V E - algebraMap L M y₀) + algebraMap L M (2 * y₀) := by
      rw [map_mul, map_ofNat]
      ring
    have hVy : W.valuation (V E + algebraMap L M y₀) = 1 := by
      rw [hsum, W.valuation.map_add_eq_of_lt_right (hval2y ▸ hy), hval2y]
    rw [map_pow, map_div₀, hVy, one_div]
    have hgt : 1 < (W.valuation (U E - algebraMap L M x₀))⁻¹ := (one_lt_inv₀ hdx_pos).mpr hx
    exact one_lt_pow₀ hgt (by decide : 2 ≠ 0)

lemma translateAut_U_mem_overInfinity [DecidableEq L] {a b : L} [(shortCurve a b).IsElliptic]
    [DecidableEq (shortCurve a b).toAffine.FunctionField]
    (W : ValuationSubring (shortCurve a b).toAffine.FunctionField)
    (hW : (cubicModel (shortCurve a b).toAffine).overInfinity W)
    {x₀ y₀ : L} (hp : (shortCurve a b).toAffine.Nonsingular x₀ y₀) :
    translateAut a b (.some x₀ y₀ hp) (U (shortCurve a b).toAffine) ∈ W := by
  let E := (shortCurve a b).toAffine
  let M := E.FunctionField
  rw [translateAut_U_eq_of_some]
  have hdx_ne : U E - algebraMap L M x₀ ≠ 0 := fun h =>
    trU E ((sub_eq_zero.mp h).symm ▸ isAlgebraic_algebraMap x₀)
  have hU_gt : 1 < W.valuation (U E) :=
    lt_of_not_ge fun h => hW.2 ((W.valuation_le_one_iff _).mp h)
  have hU_pos : 0 < W.valuation (U E) := zero_lt_one.trans hU_gt
  have hden : W.valuation ((U E - algebraMap L M x₀) ^ 2) = W.valuation (U E) ^ 2 := by
    rw [map_pow]
    congr 1
    have hlt : W.valuation (-algebraMap L M x₀) < W.valuation (U E) := by
      rw [Valuation.map_neg]
      exact ((W.valuation_le_one_iff _).mpr (hW.1 x₀)).trans_lt hU_gt
    rw [sub_eq_add_neg, W.valuation.map_add_eq_of_lt_left hlt]
  have hrew : ((V E - algebraMap L M y₀) / (U E - algebraMap L M x₀)) ^ 2 - U E -
      algebraMap L M x₀ =
      (algebraMap L M x₀ * U E ^ 2 + algebraMap L M (x₀ ^ 2 + a) * U E +
        algebraMap L M (b - x₀ ^ 3 + y₀ ^ 2) - algebraMap L M (2 * y₀) * V E) /
          (U E - algebraMap L M x₀) ^ 2 := by
    have hv := shortCurve_V_sq a b
    rw [div_pow]
    field_simp [hdx_ne]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination hv
  rw [hrew, ← W.valuation_le_one_iff, map_div₀, hden, div_le_one₀ (pow_pos hU_pos 2)]
  have hle1 : W.valuation (algebraMap L M x₀ * U E ^ 2) ≤ W.valuation (U E) ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul_of_nonneg_right ((W.valuation_le_one_iff _).mpr (hW.1 x₀)) zero_le).trans
      (by rw [one_mul])
  have hle2 : W.valuation (algebraMap L M (x₀ ^ 2 + a) * U E) ≤ W.valuation (U E) ^ 2 := by
    rw [map_mul]
    have h1 : W.valuation (algebraMap L M (x₀ ^ 2 + a)) * W.valuation (U E) ≤ W.valuation (U E) :=
      (mul_le_mul_of_nonneg_right ((W.valuation_le_one_iff _).mpr (hW.1 _)) zero_le).trans
        (by rw [one_mul])
    exact h1.trans (by rw [sq]; exact le_mul_of_one_le_left zero_le hU_gt.le)
  have hle3 : W.valuation (algebraMap L M (b - x₀ ^ 3 + y₀ ^ 2)) ≤ W.valuation (U E) ^ 2 :=
    ((W.valuation_le_one_iff _).mpr (hW.1 _)).trans (one_le_pow₀ hU_gt.le)
  have hle4 : W.valuation (-(algebraMap L M (2 * y₀) * V E)) ≤ W.valuation (U E) ^ 2 := by
    rw [Valuation.map_neg, map_mul]
    have hvle : W.valuation (V E) ≤ W.valuation (U E) ^ 2 := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le
      rw [shortCurve_val_V_sq W hW, ← pow_mul]
      exact pow_le_pow_right₀ hU_gt.le (by decide)
    exact (mul_le_mul ((W.valuation_le_one_iff _).mpr (hW.1 _)) hvle zero_le zero_le).trans
      (by rw [one_mul])
  rw [sub_eq_add_neg]
  exact W.valuation.map_add_le
    (W.valuation.map_add_le (W.valuation.map_add_le hle1 hle2) hle3) hle4

lemma overInfinity_comap_translateAut_iff [DecidableEq L] {a b : L} [(shortCurve a b).IsElliptic]
    [DecidableEq (shortCurve a b).toAffine.FunctionField]
    (W : ValuationSubring (shortCurve a b).toAffine.FunctionField)
    (hW : (cubicModel (shortCurve a b).toAffine).overInfinity W)
    (t : (shortCurve a b).toAffine.Point) :
    (cubicModel (shortCurve a b).toAffine).overInfinity
      (W.comap (translateAut a b t).toRingHom) ↔ t = 0 := by
  constructor
  · intro ht
    cases t with
    | zero => rfl
    | some x₀ y₀ hp =>
      exfalso
      exact ht.2 (translateAut_U_mem_overInfinity W hW hp)
  · rintro rfl
    refine ⟨fun c => ?_, fun h => hW.2 ?_⟩
    · change translateAut a b 0 (algebraMap L _ c) ∈ W
      rw [AlgEquiv.commutes]
      exact hW.1 c
    · change translateAut a b 0 (U (shortCurve a b).toAffine) ∈ W at h
      rw [translateAut_zero] at h
      exact h

theorem val_center_point [IsAlgClosed L] [DecidableEq L] {a b : L} [(shortCurve a b).IsElliptic]
    [DecidableEq (shortCurve a b).toAffine.FunctionField]
    (W : ValuationSubring (shortCurve a b).toAffine.FunctionField)
    (hL : ∀ c : L, algebraMap L (shortCurve a b).toAffine.FunctionField c ∈ W)
    (hnt : ∃ z, z ∉ W) :
    ∃! t : (shortCurve a b).toAffine.Point,
      (cubicModel (shortCurve a b).toAffine).overInfinity
        (W.comap (translateAut a b (-t)).toRingHom) := by
  let E := (shortCurve a b).toAffine
  let M := E.FunctionField
  have hex : ∃ t : E.Point,
      (cubicModel E).overInfinity (W.comap (translateAut a b (-t)).toRingHom) := by
    by_cases hU : U E ∈ W
    · have hV : V E ∈ W := by
        apply SimplePole.square_mem W
        rw [shortCurve_V_sq]
        exact W.add_mem _ _ (W.add_mem _ _ (W.toSubring.pow_mem hU 3)
          (W.mul_mem _ _ (hL a) hU)) (hL b)
      have hcoord : ∀ x : E.CoordinateRing, algebraMap E.CoordinateRing M x ∈ W := by
        intro x
        obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq x
        rw [eval_pair]
        exact W.add_mem _ _ (regular_eval (U E) p W hL hU)
          (W.mul_mem _ _ (regular_eval (U E) q W hL hU) hV)
      let f : E.CoordinateRing →+* W :=
        (algebraMap E.CoordinateRing M).codRestrict W.toSubring hcoord
      let I : Ideal E.CoordinateRing := (IsLocalRing.maximalIdeal W).comap f
      have hIp : I.IsPrime := Ideal.IsPrime.comap f
      have hI0 : I ≠ ⊥ := by
        intro hbot
        obtain ⟨z, hz⟩ := hnt
        apply hz
        obtain ⟨x, y, hy0, rfl⟩ := IsFractionRing.div_surjective E.CoordinateRing z
        have hyI : y ∉ I := by
          rw [hbot, Ideal.mem_bot]
          exact nonZeroDivisors.ne_zero hy0
        have hyu : IsUnit (f y) := by
          by_contra hnu
          exact hyI ((IsLocalRing.mem_maximalIdeal (f y)).mpr hnu)
        obtain ⟨u, hu⟩ := hyu
        have hinv : (algebraMap E.CoordinateRing M y)⁻¹ ∈ W := by
          have h1 : ((u⁻¹ : Wˣ) : M) * algebraMap E.CoordinateRing M y = 1 := by
            have h2 := congrArg (fun t : W => (t : M)) (show (u⁻¹ : Wˣ).1 * f y = 1 by
              rw [← hu]; exact Units.inv_mul u)
            simpa only [MulMemClass.coe_mul, OneMemClass.coe_one, f,
              RingHom.codRestrict_apply] using h2
          have hyne : algebraMap E.CoordinateRing M y ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hy0)
          have h3 : (algebraMap E.CoordinateRing M y)⁻¹ = ((u⁻¹ : Wˣ) : M) :=
            mul_right_cancel₀ hyne (by rw [inv_mul_cancel₀ hyne, h1])
          rw [h3]
          exact (u⁻¹ : Wˣ).1.2
        rw [div_eq_mul_inv]
        exact W.mul_mem _ _ (hcoord x) hinv
      have hded : IsDedekindDomain E.CoordinateRing := coordRing_isDedekindDomain
      have hImax : I.IsMaximal := hded.maximalOfPrime hI0 hIp
      have hfin : Module.Finite L[X] E.CoordinateRing :=
        Module.Finite.of_basis (CoordinateRing.basis E)
      have hft : Algebra.FiniteType L E.CoordinateRing :=
        Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType L L[X])
          (inferInstance : Algebra.FiniteType L[X] E.CoordinateRing)
      obtain ⟨x₀, hx₀⟩ := residue_exists L I (algebraMap L[X] E.CoordinateRing X)
      obtain ⟨y₀, hy₀⟩ := residue_exists L I (CoordinateRing.mk E Y)
      have hval_lt_one_of_max : ∀ z : W, z ∈ IsLocalRing.maximalIdeal W → W.valuation (z : M) < 1 := by
        intro z hz
        have hle : W.valuation (z : M) ≤ 1 := (W.valuation_le_one_iff _).mpr z.2
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hnu : ¬ IsUnit z := (IsLocalRing.mem_maximalIdeal z).mp hz
        apply hnu
        have hz0 : (z : M) ≠ 0 := by
          intro h0; rw [h0, map_zero] at heq; exact zero_ne_one heq
        have hinvW : (z : M)⁻¹ ∈ W := by
          rw [← W.valuation_le_one_iff, map_inv₀, heq, inv_one]
        exact isUnit_iff_exists_inv.mpr ⟨⟨(z : M)⁻¹, hinvW⟩, Subtype.ext (mul_inv_cancel₀ hz0)⟩
      have hfx : W.valuation (U E - algebraMap L M x₀) < 1 := by
        have h := hval_lt_one_of_max _ hx₀
        simp only [f, RingHom.codRestrict_apply, map_sub, AddSubgroupClass.coe_sub] at h
        rwa [← IsScalarTower.algebraMap_apply L E.CoordinateRing M] at h
      have hfy : W.valuation (V E - algebraMap L M y₀) < 1 := by
        have h := hval_lt_one_of_max _ hy₀
        simp only [f, RingHom.codRestrict_apply, map_sub, AddSubgroupClass.coe_sub] at h
        rwa [← IsScalarTower.algebraMap_apply L E.CoordinateRing M] at h
      have heq_pt : y₀ ^ 2 = x₀ ^ 3 + a * x₀ + b := by
        have hdiff : algebraMap L M (y₀ ^ 2 - (x₀ ^ 3 + a * x₀ + b)) =
            (algebraMap L M y₀ - V E) * (algebraMap L M y₀ + V E) -
              (algebraMap L M x₀ - U E) * (algebraMap L M x₀ ^ 2 + algebraMap L M x₀ * U E +
                U E ^ 2 + algebraMap L M a) := by
          have hv := shortCurve_V_sq a b
          simp only [map_sub, map_add, map_mul, map_pow]
          linear_combination hv
        have hlt1 : W.valuation ((algebraMap L M y₀ - V E) * (algebraMap L M y₀ + V E)) < 1 := by
          rw [map_mul, show algebraMap L M y₀ - V E = -(V E - algebraMap L M y₀) by ring,
            Valuation.map_neg]
          have hle : W.valuation (algebraMap L M y₀ + V E) ≤ 1 :=
            W.valuation.map_add_le ((W.valuation_le_one_iff _).mpr (hL y₀))
              ((W.valuation_le_one_iff _).mpr hV)
          exact (mul_le_mul_of_nonneg_left hle zero_le).trans_lt (by simpa using hfy)
        have hlt2 : W.valuation ((algebraMap L M x₀ - U E) *
            (algebraMap L M x₀ ^ 2 + algebraMap L M x₀ * U E + U E ^ 2 + algebraMap L M a)) < 1 := by
          rw [map_mul, show algebraMap L M x₀ - U E = -(U E - algebraMap L M x₀) by ring,
            Valuation.map_neg]
          have hle : W.valuation (algebraMap L M x₀ ^ 2 + algebraMap L M x₀ * U E +
              U E ^ 2 + algebraMap L M a) ≤ 1 :=
            (W.valuation_le_one_iff _).mpr (W.add_mem _ _ (W.add_mem _ _ (W.add_mem _ _
              (W.toSubring.pow_mem (hL x₀) 2) (W.mul_mem _ _ (hL x₀) hU))
              (W.toSubring.pow_mem hU 2)) (hL a))
          exact (mul_le_mul_of_nonneg_left hle zero_le).trans_lt (by simpa using hfx)
        have hlt : W.valuation (algebraMap L M (y₀ ^ 2 - (x₀ ^ 3 + a * x₀ + b))) < 1 := by
          rw [hdiff, sub_eq_add_neg]
          exact max_lt hlt1 (by rwa [Valuation.map_neg]) |>.trans_le' (W.valuation.map_add _ _)
        by_contra hne
        have h1 := val_of_algebraMap_ne_zero W hL (sub_ne_zero.mpr hne)
        exact hlt.ne h1
      have hp : E.Nonsingular x₀ y₀ := (shortCurve_nonsingular_iff x₀ y₀).mpr heq_pt
      refine ⟨.some x₀ y₀ hp, fun c => ?_, translateAut_U_not_mem_at_center W hL hp hfx hfy⟩
      change translateAut a b (-(WeierstrassCurve.Affine.Point.some x₀ y₀ hp)) (algebraMap L M c) ∈ W
      rw [AlgEquiv.commutes]
      exact hL c
    · refine ⟨0, fun c => ?_, fun h => hU ?_⟩
      · change translateAut a b (-0) (algebraMap L M c) ∈ W
        rw [AlgEquiv.commutes]
        exact hL c
      · change translateAut a b (-0) (U E) ∈ W at h
        rw [neg_zero, translateAut_zero] at h
        exact h
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, ht, fun t' ht' => ?_⟩
  have hWeq : W.comap (translateAut a b (-t')).toRingHom =
      W.comap (translateAut a b (-t)).toRingHom :=
    overInfinity_eq (cubicModel E) ht' ht
  have hcomp : (W.comap (translateAut a b (-t)).toRingHom).comap
      (translateAut a b (t - t')).toRingHom =
      W.comap (translateAut a b (-t')).toRingHom := by
    ext z
    change translateAut a b (-t) (translateAut a b (t - t') z) ∈ W ↔
      translateAut a b (-t') z ∈ W
    rw [translateAut_apply_apply, show (t - t') + (-t) = -t' by abel]
  have hinf2 : (cubicModel E).overInfinity
      ((W.comap (translateAut a b (-t)).toRingHom).comap
        (translateAut a b (t - t')).toRingHom) := by
    rw [hcomp]
    exact ht'
  have hzero := (overInfinity_comap_translateAut_iff _ ht (t - t')).mp hinf2
  exact (sub_eq_zero.mp hzero).symm

lemma val_sq_coord {a b : L}
    (W : ValuationSubring (shortCurve a b).toAffine.FunctionField)
    (hW : (cubicModel (shortCurve a b).toAffine).overInfinity W)
    (p q : L[X]) :
    let E := (shortCurve a b).toAffine
    (p = 0 ∧ q = 0) ∨
    (p ≠ 0 ∧ q = 0 ∧ W.valuation (aeval (U E) p + aeval (U E) q * V E) ^ 2 =
      W.valuation (U E) ^ (2 * p.natDegree)) ∨
    (p = 0 ∧ q ≠ 0 ∧ W.valuation (aeval (U E) p + aeval (U E) q * V E) ^ 2 =
      W.valuation (U E) ^ (2 * q.natDegree + 3)) ∨
    (p ≠ 0 ∧ q ≠ 0 ∧ W.valuation (aeval (U E) p + aeval (U E) q * V E) ^ 2 =
      W.valuation (U E) ^ max (2 * p.natDegree) (2 * q.natDegree + 3)) := by
  let E := (shortCurve a b).toAffine
  have hU : 1 < W.valuation (U E) :=
    lt_of_not_ge fun h => hW.2 ((W.valuation_le_one_iff _).mp h)
  have hpow (r : L[X]) (hr : r ≠ 0) :
      W.valuation (aeval (U E) r) = W.valuation (U E) ^ r.natDegree :=
    (cubicModel E).pow_value W hW hr
  have hV : W.valuation (V E) ^ 2 = W.valuation (U E) ^ 3 := shortCurve_val_V_sq W hW
  by_cases hp : p = 0 <;> by_cases hq : q = 0
  · exact Or.inl ⟨hp, hq⟩
  · refine Or.inr (Or.inr (Or.inl ⟨hp, hq, ?_⟩))
    rw [hp, map_zero, zero_add, map_mul, mul_pow, hpow q hq, hV, ← pow_mul, mul_comm q.natDegree 2,
      ← pow_add]
  · refine Or.inr (Or.inl ⟨hp, hq, ?_⟩)
    rw [hq, map_zero, zero_mul, add_zero, hpow p hp, ← pow_mul, mul_comm p.natDegree 2]
  · refine Or.inr (Or.inr (Or.inr ⟨hp, hq, ?_⟩))
    have hneq : W.valuation (aeval (U E) p) ≠ W.valuation (aeval (U E) q * V E) := by
      intro heq
      have hsq := congrArg (fun x => x ^ 2) heq
      rw [hpow p hp, map_mul, mul_pow, hpow q hq, hV, ← pow_mul, ← pow_mul, ← pow_add] at hsq
      have hdeg := (pow_right_strictMono₀ hU).injective hsq
      omega
    have hmax := Valuation.map_add_of_distinct_val W.valuation hneq
    rw [hmax]
    by_cases hle : 2 * p.natDegree ≤ 2 * q.natDegree + 3
    · rw [max_eq_right hle]
      have hle' : W.valuation (aeval (U E) p) ≤ W.valuation (aeval (U E) q * V E) := by
        apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le
        rw [hpow p hp, map_mul, mul_pow, hpow q hq, hV, ← pow_mul, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ hU.le (by omega)
      rw [max_eq_right hle', map_mul, mul_pow, hpow q hq, hV, ← pow_mul, mul_comm q.natDegree 2,
        ← pow_add]
    · rw [max_eq_left (by omega : 2 * q.natDegree + 3 ≤ 2 * p.natDegree)]
      have hle' : W.valuation (aeval (U E) q * V E) ≤ W.valuation (aeval (U E) p) := by
        apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le
        rw [hpow p hp, map_mul, mul_pow, hpow q hq, hV, ← pow_mul, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ hU.le (by omega)
      rw [max_eq_left hle', hpow p hp, ← pow_mul, mul_comm p.natDegree 2]

lemma val_sq_pole_ge_two {a b : L} [(shortCurve a b).IsElliptic]
    (W : ValuationSubring (shortCurve a b).toAffine.FunctionField)
    (hW : (cubicModel (shortCurve a b).toAffine).overInfinity W)
    {z : (shortCurve a b).toAffine.FunctionField}
    (hreg : regular L (U (shortCurve a b).toAffine) z) (hpole : z ∉ W) :
    ∃ m : ℕ, 2 ≤ m ∧ W.valuation z ^ 2 = W.valuation (U (shortCurve a b).toAffine) ^ m := by
  let E := (shortCurve a b).toAffine
  obtain ⟨p, q, rfl⟩ := (regular_iff_coord z).mp hreg
  have hgt : 1 < W.valuation (aeval (U E) p + aeval (U E) q * V E) :=
    lt_of_not_ge fun h => hpole ((W.valuation_le_one_iff _).mp h)
  have hU : 1 < W.valuation (U E) :=
    lt_of_not_ge fun h => hW.2 ((W.valuation_le_one_iff _).mp h)
  rcases val_sq_coord W hW p q with ⟨rfl, rfl⟩ | ⟨hp, rfl, he⟩ | ⟨rfl, hq, he⟩ | ⟨hp, hq, he⟩
  · exfalso; exact hpole (by simp)
  · refine ⟨2 * p.natDegree, ?_, he⟩
    have hpos : 0 < p.natDegree := by
      by_contra h0
      have hd0 : p.natDegree = 0 := by omega
      rw [hd0, mul_zero, pow_zero] at he
      exact (one_lt_pow₀ hgt (by decide : 2 ≠ 0)).ne' he
    omega
  · exact ⟨2 * q.natDegree + 3, by omega, he⟩
  · exact ⟨max (2 * p.natDegree) (2 * q.natDegree + 3), by omega, he⟩

lemma algEquiv_fixing_infinity {a₁ b₁ a₂ b₂ : L}
    [(shortCurve a₁ b₁).IsElliptic] [(shortCurve a₂ b₂).IsElliptic]
    (β : (shortCurve a₁ b₁).toAffine.FunctionField ≃ₐ[L]
      (shortCurve a₂ b₂).toAffine.FunctionField)
    (W : ValuationSubring (shortCurve a₂ b₂).toAffine.FunctionField)
    (hW : (cubicModel (shortCurve a₂ b₂).toAffine).overInfinity W)
    (hpole : β (U (shortCurve a₁ b₁).toAffine) ∉ W) :
    ∃ u : L, u ≠ 0 ∧ a₁ = u ^ 4 * a₂ ∧ b₁ = u ^ 6 * b₂ ∧
      β (U (shortCurve a₁ b₁).toAffine) = algebraMap L _ (u ^ 2) * U (shortCurve a₂ b₂).toAffine ∧
      β (V (shortCurve a₁ b₁).toAffine) = algebraMap L _ (u ^ 3) * V (shortCurve a₂ b₂).toAffine := by
  let E₁ := (shortCurve a₁ b₁).toAffine
  let E₂ := (shortCurve a₂ b₂).toAffine
  let W₁ : ValuationSubring E₁.FunctionField := W.comap β.toRingHom
  have hW₁ : (cubicModel E₁).overInfinity W₁ := ⟨fun c => by
    change β (algebraMap L E₁.FunctionField c) ∈ W
    rw [AlgEquiv.commutes]
    exact hW.1 c, hpole⟩
  have hreg_x : regular L (U E₂) (β (U E₁)) := by
    intro W' hL' hU'
    by_contra hnot
    have hW₁' : (cubicModel E₁).overInfinity (W'.comap β.toRingHom) := ⟨fun c => by
      change β (algebraMap L E₁.FunctionField c) ∈ W'
      rw [AlgEquiv.commutes]
      exact hL' c, hnot⟩
    have heq₁ : W'.comap β.toRingHom = W₁ := overInfinity_eq (cubicModel E₁) hW₁' hW₁
    have heq₂ : W' = W := by
      ext z
      have hz := SetLike.ext_iff.mp heq₁ (β.symm z)
      change β (β.symm z) ∈ W' ↔ β (β.symm z) ∈ W at hz
      rwa [β.apply_symm_apply] at hz
    exact hW.2 (heq₂ ▸ hU')
  have hreg_inv : regular L (U E₁) (β.symm (U E₂)) := by
    intro W' hL' hU'
    by_contra hnot
    have hW₂' : (cubicModel E₂).overInfinity (W'.comap β.symm.toRingHom) := ⟨fun c => by
      change β.symm (algebraMap L E₂.FunctionField c) ∈ W'
      rw [AlgEquiv.commutes]
      exact hL' c, hnot⟩
    have heq₂ : W'.comap β.symm.toRingHom = W := overInfinity_eq (cubicModel E₂) hW₂' hW
    have heq₁ : W' = W₁ := by
      ext z
      have hz := SetLike.ext_iff.mp heq₂ (β z)
      change β.symm (β z) ∈ W' ↔ β z ∈ W at hz
      rw [β.symm_apply_apply] at hz
      exact hz
    exact hW₁.2 (heq₁ ▸ hU')
  have hpole_inv : β.symm (U E₂) ∉ W₁ := by
    change β (β.symm (U E₂)) ∉ W
    rw [β.apply_symm_apply]
    exact hW.2
  obtain ⟨m, hm2, hm_val⟩ := val_sq_pole_ge_two W hW hreg_x hpole
  obtain ⟨n, hn2, hn_val⟩ := val_sq_pole_ge_two W₁ hW₁ hreg_inv hpole_inv
  have hU₂ : 1 < W.valuation (U E₂) :=
    lt_of_not_ge fun h => hW.2 ((W.valuation_le_one_iff _).mp h)
  have hmn : m * n = 4 := by
    have h1 : W.valuation (U E₂) ^ 2 = W.valuation (β (U E₁)) ^ n := by
      have hmap : ∀ z : E₁.FunctionField, W₁.valuation z ≤ 1 ↔ W.valuation (β z) ≤ 1 := by
        intro z
        rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff]
        rfl
      have hle_iff : ∀ x y : E₁.FunctionField, y ≠ 0 →
          (W₁.valuation x ≤ W₁.valuation y ↔ W.valuation (β x) ≤ W.valuation (β y)) := by
        intro x y hy
        have hby : β y ≠ 0 := (map_ne_zero β).mpr hy
        have hvy1 : 0 < W₁.valuation y := zero_lt_iff.mpr (mt W₁.valuation.zero_iff.mp hy)
        have hvy2 : 0 < W.valuation (β y) := zero_lt_iff.mpr (mt W.valuation.zero_iff.mp hby)
        rw [← div_le_one₀ hvy1, ← div_le_one₀ hvy2, ← map_div₀, ← map_div₀, ← map_div₀]
        exact hmap (x / y)
      have hneU : U E₁ ^ n ≠ 0 := pow_ne_zero n (trU E₁).ne_zero
      have hneU₂ : β.symm (U E₂) ^ 2 ≠ 0 := pow_ne_zero 2 ((map_ne_zero β.symm).mpr (trU E₂).ne_zero)
      have h1' : W₁.valuation (β.symm (U E₂) ^ 2) = W₁.valuation (U E₁ ^ n) := by
        rw [map_pow, map_pow]; exact hn_val
      have hleA := (hle_iff _ _ hneU).mp h1'.le
      have hleB := (hle_iff _ _ hneU₂).mp h1'.ge
      have h2 := le_antisymm hleA hleB
      simpa only [map_pow, β.apply_symm_apply] using h2
    have h2 : W.valuation (U E₂) ^ 4 = W.valuation (U E₂) ^ (m * n) := by
      calc
        W.valuation (U E₂) ^ 4 = (W.valuation (U E₂) ^ 2) ^ 2 := by rw [← pow_mul]
        _ = (W.valuation (β (U E₁)) ^ n) ^ 2 := by rw [h1]
        _ = (W.valuation (β (U E₁)) ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
        _ = (W.valuation (U E₂) ^ m) ^ n := by rw [hm_val]
        _ = W.valuation (U E₂) ^ (m * n) := by rw [← pow_mul]
    exact ((pow_right_strictMono₀ hU₂).injective h2).symm
  have hm_eq : m = 2 := by nlinarith
  rw [hm_eq] at hm_val
  obtain ⟨p₀, q₀, hx_eq⟩ := (regular_iff_coord (β (U E₁))).mp hreg_x
  have hq₀ : q₀ = 0 := by
    by_contra hqne
    rcases val_sq_coord W hW p₀ q₀ with ⟨_, hq0⟩ | ⟨_, hq0, _⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
    · exact hqne hq0
    · exact hqne hq0
    · rw [← hx_eq, hm_val] at he
      have := (pow_right_strictMono₀ hU₂).injective he
      omega
    · rw [← hx_eq, hm_val] at he
      have := (pow_right_strictMono₀ hU₂).injective he
      omega
  subst hq₀
  rw [map_zero, zero_mul, add_zero] at hx_eq
  have hp₀_ne : p₀ ≠ 0 := fun h => hpole (by rw [hx_eq, h, map_zero]; exact W.zero_mem)
  have hp₀_deg : p₀.natDegree = 1 := by
    have h1 : W.valuation (aeval (U E₂) p₀) = W.valuation (U E₂) ^ p₀.natDegree :=
      (cubicModel E₂).pow_value W hW hp₀_ne
    have h2 : W.valuation (U E₂) ^ (2 * p₀.natDegree) = W.valuation (U E₂) ^ 2 := by
      rw [mul_comm, pow_mul, ← h1, ← hx_eq, hm_val]
    have h3 := (pow_right_strictMono₀ hU₂).injective h2
    omega
  obtain ⟨c₁, c₀, hp₀_eq⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hp₀_deg.le
  have hc₁ : c₁ ≠ 0 := by
    intro h0
    rw [h0, C_0, zero_mul, zero_add] at hp₀_eq
    have := congrArg Polynomial.natDegree hp₀_eq
    rw [hp₀_deg, natDegree_C] at this
    omega
  have hx_lin : β (U E₁) = algebraMap L _ c₁ * U E₂ + algebraMap L _ c₀ := by
    rw [hx_eq, hp₀_eq, map_add, map_mul, aeval_C, aeval_C, aeval_X]
  have hrel : β (V E₁) ^ 2 = β (U E₁) ^ 3 + algebraMap L _ a₁ * β (U E₁) + algebraMap L _ b₁ := by
    have h := congrArg β (shortCurve_V_sq a₁ b₁)
    simpa only [map_pow, map_add, map_mul, AlgEquiv.commutes] using h
  have hreg_y : regular L (U E₂) (β (V E₁)) := by
    intro W' hL' hU'
    apply SimplePole.square_mem W'
    rw [hrel]
    have hxW' := hreg_x W' hL' hU'
    exact W'.add_mem _ _ (W'.add_mem _ _ (W'.toSubring.pow_mem hxW' 3)
      (W'.mul_mem _ _ (hL' a₁) hxW')) (hL' b₁)
  obtain ⟨r₀, s₀, hy_eq⟩ := (regular_iff_coord (β (V E₁))).mp hreg_y
  have hy_val : W.valuation (β (V E₁)) ^ 2 = W.valuation (U E₂) ^ 3 := by
    have hx_val : W.valuation (β (U E₁)) = W.valuation (U E₂) :=
      le_antisymm (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le hm_val.le)
        (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le hm_val.ge)
    have h1 : W.valuation (β (U E₁) ^ 3) = W.valuation (U E₂) ^ 3 := by
      rw [map_pow, hx_val]
    have h2 : W.valuation (algebraMap L _ a₁ * β (U E₁) + algebraMap L _ b₁) <
        W.valuation (U E₂) ^ 3 := by
      have ha : W.valuation (algebraMap L _ a₁ * β (U E₁)) ≤ W.valuation (U E₂) := by
        rw [map_mul, hx_val]
        exact (mul_le_mul_of_nonneg_right ((W.valuation_le_one_iff _).mpr (hW.1 a₁)) zero_le).trans
          (by rw [one_mul])
      have hb : W.valuation (algebraMap L _ b₁) ≤ W.valuation (U E₂) :=
        ((W.valuation_le_one_iff _).mpr (hW.1 b₁)).trans hU₂.le
      exact (W.valuation.map_add_le ha hb).trans_lt (by
        have hlt : W.valuation (U E₂) ^ 1 < W.valuation (U E₂) ^ 3 :=
          pow_lt_pow_right₀ hU₂ (by decide)
        simpa only [pow_one] using hlt)
    rw [← map_pow, hrel, add_assoc, W.valuation.map_add_eq_of_lt_left (h1.symm ▸ h2), h1]
  have hs₀_ne : s₀ ≠ 0 := by
    intro hs0
    subst hs0
    rcases val_sq_coord W hW r₀ 0 with ⟨rfl, _⟩ | ⟨hrne, _, he⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩
    · rw [map_zero, zero_mul, add_zero] at hy_eq
      rw [hy_eq, map_zero, zero_pow (by decide : 2 ≠ 0)] at hy_val
      exact (pow_pos (zero_lt_one.trans hU₂) 3).ne hy_val
    · rw [← hy_eq, hy_val] at he
      have := (pow_right_strictMono₀ hU₂).injective he
      omega
    · exact h0 rfl
    · exact h0 rfl
  have hs₀_deg : s₀.natDegree = 0 := by
    rcases val_sq_coord W hW r₀ s₀ with ⟨_, h0⟩ | ⟨_, h0, _⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
    · exact (hs₀_ne h0).elim
    · exact (hs₀_ne h0).elim
    · rw [← hy_eq, hy_val] at he
      have := (pow_right_strictMono₀ hU₂).injective he
      omega
    · rw [← hy_eq, hy_val] at he
      have := (pow_right_strictMono₀ hU₂).injective he
      omega
  have hr₀_deg : r₀.natDegree ≤ 1 := by
    by_cases hr0 : r₀ = 0
    · simp [hr0]
    · rcases val_sq_coord W hW r₀ s₀ with ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, he⟩
      · exact (hr0 h0).elim
      · exact (hs₀_ne h0).elim
      · exact (hr0 h0).elim
      · rw [← hy_eq, hy_val] at he
        have := (pow_right_strictMono₀ hU₂).injective he
        omega
  set d₁ := s₀.coeff 0
  have hs₀_eq : s₀ = C d₁ := eq_C_of_natDegree_eq_zero hs₀_deg
  have hd₁ : d₁ ≠ 0 := fun h => hs₀_ne (by rw [hs₀_eq, h, C_0])
  have hrel_coord :
      ((r₀ ^ 2 + C (d₁ ^ 2) * (X ^ 3 + C a₂ * X + C b₂) -
        ((C c₁ * X + C c₀) ^ 3 + C a₁ * (C c₁ * X + C c₀) + C b₁)) •
          (1 : E₂.CoordinateRing)) +
      (C (2 * d₁) * r₀) • CoordinateRing.mk E₂ Y = 0 := by
    apply IsFractionRing.injective E₂.CoordinateRing E₂.FunctionField
    rw [eval_pair, map_zero]
    have hy_eq' : β (V E₁) = aeval (U E₂) r₀ + algebraMap L _ d₁ * V E₂ := by
      rw [hy_eq, hs₀_eq, aeval_C]
    have hV₂ := shortCurve_V_sq a₂ b₂
    simp only [map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X, map_ofNat]
    rw [hy_eq', hx_lin] at hrel
    linear_combination hrel - algebraMap L _ d₁ ^ 2 * hV₂
  obtain ⟨hpoly1, hpolyV⟩ := CoordinateRing.smul_basis_eq_zero hrel_coord
  have hr₀_zero : r₀ = 0 := by
    have h2d : C (2 * d₁) ≠ (0 : L[X]) := by
      rw [ne_eq, C_eq_zero]
      exact mul_ne_zero two_ne_zero hd₁
    exact (mul_eq_zero.mp hpolyV).resolve_left h2d
  rw [hr₀_zero, zero_pow (by decide : 2 ≠ 0), zero_add, sub_eq_zero] at hpoly1
  have hnorm : C (d₁ ^ 2) * X ^ 3 + C (0 : L) * X ^ 2 + C (d₁ ^ 2 * a₂) * X + C (d₁ ^ 2 * b₂) =
      C (c₁ ^ 3) * X ^ 3 + C (3 * c₁ ^ 2 * c₀) * X ^ 2 +
        C (3 * c₁ * c₀ ^ 2 + a₁ * c₁) * X + C (c₀ ^ 3 + a₁ * c₀ + b₁) := by
    have hL : C (d₁ ^ 2) * X ^ 3 + C (0 : L) * X ^ 2 + C (d₁ ^ 2 * a₂) * X + C (d₁ ^ 2 * b₂) =
        C (d₁ ^ 2) * (X ^ 3 + C a₂ * X + C b₂) := by
      simp only [map_mul, C_0]; ring
    have hR : C (c₁ ^ 3) * X ^ 3 + C (3 * c₁ ^ 2 * c₀) * X ^ 2 +
        C (3 * c₁ * c₀ ^ 2 + a₁ * c₁) * X + C (c₀ ^ 3 + a₁ * c₀ + b₁) =
        (C c₁ * X + C c₀) ^ 3 + C a₁ * (C c₁ * X + C c₀) + C b₁ := by
      simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    rw [hL, hR]
    exact hpoly1
  have hcoeff3 : d₁ ^ 2 = c₁ ^ 3 := by
    have h := congrArg (fun p : L[X] => p.coeff 3) hnorm
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h
    exact h
  have hc₀ : c₀ = 0 := by
    have h := congrArg (fun p : L[X] => p.coeff 2) hnorm
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h
    exact h.resolve_left hc₁
  have hcoeff1 : d₁ ^ 2 * a₂ = a₁ * c₁ := by
    have h := congrArg (fun p : L[X] => p.coeff 1) hnorm
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, hc₀] at h
    norm_num at h
    exact h
  have hcoeff0 : d₁ ^ 2 * b₂ = b₁ := by
    have h := congrArg (fun p : L[X] => p.coeff 0) hnorm
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, hc₀] at h
    norm_num at h
    exact h
  let u := d₁ / c₁
  have hu : u ≠ 0 := div_ne_zero hd₁ hc₁
  have hu2 : u ^ 2 = c₁ := by
    dsimp only [u]
    field_simp [hc₁]
    exact hcoeff3
  have hu3 : u ^ 3 = d₁ := by
    rw [pow_succ, hu2]
    dsimp only [u]
    exact mul_div_cancel₀ d₁ hc₁
  refine ⟨u, hu, ?_, ?_, ?_, ?_⟩
  · have h1 : u ^ 6 * a₂ = a₁ * u ^ 2 := by
      rw [show u ^ 6 = (u ^ 3) ^ 2 by ring, hu3, hu2]
      exact hcoeff1
    exact mul_right_cancel₀ (pow_ne_zero 2 hu) (by linear_combination -h1)
  · rw [show u ^ 6 = (u ^ 3) ^ 2 by ring, hu3]
    exact hcoeff0.symm
  · rw [hx_lin, hc₀, map_zero, add_zero, hu2]
  · rw [hy_eq, hr₀_zero, map_zero, zero_add, hs₀_eq, aeval_C, hu3]

theorem algEquiv_classification [IsAlgClosed L] [DecidableEq L] {a₁ b₁ a₂ b₂ : L}
    [(shortCurve a₁ b₁).IsElliptic] [(shortCurve a₂ b₂).IsElliptic]
    [DecidableEq (shortCurve a₂ b₂).toAffine.FunctionField]
    (α : (shortCurve a₁ b₁).toAffine.FunctionField ≃ₐ[L]
      (shortCurve a₂ b₂).toAffine.FunctionField) :
    ∃ (u : L) (t : (shortCurve a₂ b₂).toAffine.Point),
      u ≠ 0 ∧ a₁ = u ^ 4 * a₂ ∧ b₁ = u ^ 6 * b₂ ∧
      α (U (shortCurve a₁ b₁).toAffine) =
        algebraMap L _ (u ^ 2) * translateAut a₂ b₂ t (U (shortCurve a₂ b₂).toAffine) ∧
      α (V (shortCurve a₁ b₁).toAffine) =
        algebraMap L _ (u ^ 3) * translateAut a₂ b₂ t (V (shortCurve a₂ b₂).toAffine) := by
  let E₁ := (shortCurve a₁ b₁).toAffine
  let E₂ := (shortCurve a₂ b₂).toAffine
  obtain ⟨W₁, hW₁⟩ := exists_overInfinity a₁ b₁
  let W : ValuationSubring E₂.FunctionField := W₁.comap α.symm.toRingHom
  have hWL : ∀ c : L, algebraMap L E₂.FunctionField c ∈ W := fun c => by
    change α.symm (algebraMap L E₂.FunctionField c) ∈ W₁
    rw [AlgEquiv.commutes]
    exact hW₁.1 c
  have hWnt : ∃ z, z ∉ W := ⟨α (U E₁), by
    change α.symm (α (U E₁)) ∉ W₁
    rw [α.symm_apply_apply]
    exact hW₁.2⟩
  obtain ⟨t₀, ht₀, _⟩ := val_center_point W hWL hWnt
  let W' : ValuationSubring E₂.FunctionField := W.comap (translateAut a₂ b₂ (-t₀)).toRingHom
  let β : E₁.FunctionField ≃ₐ[L] E₂.FunctionField := α.trans (translateAut a₂ b₂ t₀)
  have hpole : β (U E₁) ∉ W' := by
    change translateAut a₂ b₂ (-t₀) (translateAut a₂ b₂ t₀ (α (U E₁))) ∉ W
    rw [translateAut_apply_apply, add_neg_cancel, translateAut_zero]
    change α.symm (α (U E₁)) ∉ W₁
    rw [α.symm_apply_apply]
    exact hW₁.2
  obtain ⟨u, hu, ha, hb, hU, hV⟩ := algEquiv_fixing_infinity β W' ht₀ hpole
  refine ⟨u, -t₀, hu, ha, hb, ?_, ?_⟩
  · have h1 := congrArg (translateAut a₂ b₂ (-t₀)) hU
    change translateAut a₂ b₂ (-t₀) (translateAut a₂ b₂ t₀ (α (U E₁))) = _ at h1
    rw [translateAut_apply_apply, add_neg_cancel, translateAut_zero, AlgEquiv.coe_refl, id_eq,
      map_mul, AlgEquiv.commutes] at h1
    exact h1
  · have h1 := congrArg (translateAut a₂ b₂ (-t₀)) hV
    change translateAut a₂ b₂ (-t₀) (translateAut a₂ b₂ t₀ (α (V E₁))) = _ at h1
    rw [translateAut_apply_apply, add_neg_cancel, translateAut_zero, AlgEquiv.coe_refl, id_eq,
      map_mul, AlgEquiv.commutes] at h1
    exact h1

lemma shortCurve_j_eq {a b : L} [(shortCurve a b).IsElliptic] :
    (shortCurve a b).j = 1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2) := by
  have hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := (isElliptic_shortCurve_iff a b).mp inferInstance
  have hval : ((shortCurve a b).Δ' : L) = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    rw [WeierstrassCurve.coe_Δ', shortCurve_delta]
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, hval]
  have hc4 : (shortCurve a b).c₄ = -48 * a := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  rw [hc4]
  field_simp [hΔ]
  ring

theorem j_eq_of_algEquiv [IsAlgClosed L] {a₁ b₁ a₂ b₂ : L}
    [(shortCurve a₁ b₁).IsElliptic] [(shortCurve a₂ b₂).IsElliptic]
    (α : (shortCurve a₁ b₁).toAffine.FunctionField ≃ₐ[L]
      (shortCurve a₂ b₂).toAffine.FunctionField) :
    (shortCurve a₁ b₁).j = (shortCurve a₂ b₂).j := by
  classical
  obtain ⟨u, _, hu, ha, hb, _, _⟩ := algEquiv_classification α
  have hΔ₂ : 4 * a₂ ^ 3 + 27 * b₂ ^ 2 ≠ 0 := (isElliptic_shortCurve_iff a₂ b₂).mp inferInstance
  rw [shortCurve_j_eq, shortCurve_j_eq, ha, hb]
  field_simp [hu, hΔ₂]

end AlgEquivClassification

end Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent

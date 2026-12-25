import Conjectures.CenterManuscripts.PlaneGenusOneModel.U25

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent_Isogeny.
-/
noncomputable section

namespace Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent

open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
open Conjectures.CenterManuscripts.PlaneHighAux
open scoped Polynomial.Bivariate nonZeroDivisors

section IsogenyFiniteness

open Classical

lemma eval_poly_coordRing_K (a b : K) (r : K[X]) :
    algebraMap (shortCurve a b).toAffine.CoordinateRing (shortCurve a b).toAffine.FunctionField
      (algebraMap K[X] (shortCurve a b).toAffine.CoordinateRing r) =
      aeval (U (shortCurve a b).toAffine) r := by
  induction r using Polynomial.induction_on' with
  | add r₁ r₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, aeval_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow,
      map_mul, map_pow]
    rfl

def galCoordCurve (A B : ℚ) (σ : K ≃ₐ[ℚ] K) :
    (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.CoordinateRing ≃+*
      (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.CoordinateRing := by
  let a := algebraMap ℚ K A
  let b := algebraMap ℚ K B
  let E := (shortCurve a b).toAffine
  let mapP (τ : K ≃ₐ[ℚ] K) : K[X] →+* E.CoordinateRing :=
    (algebraMap K[X] E.CoordinateRing).comp (Polynomial.mapRingHom τ.toRingEquiv.toRingHom)
  have hev (τ : K ≃ₐ[ℚ] K) : E.polynomial.eval₂ (mapP τ) (AdjoinRoot.root E.polynomial) = 0 := by
    have hpoly : E.polynomial =
        Y ^ 2 - C (X ^ 3 + C a * X + C b) := by
      simp [Affine.polynomial, E]
    have h1 : E.polynomial.eval₂ (mapP τ) (AdjoinRoot.root E.polynomial) =
        (Y ^ 2 - C (X ^ 3 + C a * X + C b)).eval₂ (mapP τ) (AdjoinRoot.root E.polynomial) :=
      congrArg (eval₂ (mapP τ) (AdjoinRoot.root E.polynomial)) hpoly
    rw [h1, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    dsimp only [mapP]
    rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
    have ha : τ.toRingEquiv.toRingHom a = a := τ.commutes A
    have hb : τ.toRingEquiv.toRingHom b = b := τ.commutes B
    rw [ha, hb, sub_eq_zero]
    have h0 := AdjoinRoot.eval₂_root E.polynomial
    have h0' : E.polynomial.eval₂ (AdjoinRoot.of E.polynomial) (AdjoinRoot.root E.polynomial) =
        (Y ^ 2 - C (X ^ 3 + C a * X + C b)).eval₂ (AdjoinRoot.of E.polynomial) (AdjoinRoot.root E.polynomial) :=
      congrArg (eval₂ (AdjoinRoot.of E.polynomial) (AdjoinRoot.root E.polynomial)) hpoly
    rw [h0', eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h0
    exact h0
  let fwd : E.CoordinateRing →+* E.CoordinateRing :=
    AdjoinRoot.lift (mapP σ) (AdjoinRoot.root E.polynomial) (hev σ)
  let bwd : E.CoordinateRing →+* E.CoordinateRing :=
    AdjoinRoot.lift (mapP σ.symm) (AdjoinRoot.root E.polynomial) (hev σ.symm)
  have hcomp (τ₁ τ₂ : K ≃ₐ[ℚ] K) (h12 : ∀ c, τ₁ (τ₂ c) = c) :
      (AdjoinRoot.lift (mapP τ₁) (AdjoinRoot.root E.polynomial) (hev τ₁)).comp
        (AdjoinRoot.lift (mapP τ₂) (AdjoinRoot.root E.polynomial) (hev τ₂)) = RingHom.id _ := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro p
      simp only [RingHom.comp_apply, RingHom.id_apply, AdjoinRoot.lift_of]
      dsimp only [mapP]
      rw [RingHom.comp_apply, Polynomial.coe_mapRingHom]
      change AdjoinRoot.lift (mapP τ₁) _ (hev τ₁) (AdjoinRoot.of E.polynomial _) = _
      rw [AdjoinRoot.lift_of]
      dsimp only [mapP]
      rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_map]
      have hid : τ₁.toRingEquiv.toRingHom.comp τ₂.toRingEquiv.toRingHom = RingHom.id K := by
        apply RingHom.ext; intro c; exact h12 c
      rw [hid, Polynomial.map_id]
      rfl
    · simp only [RingHom.comp_apply, RingHom.id_apply, AdjoinRoot.lift_root]
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := RingHom.congr_fun (hcomp σ.symm σ (fun c => σ.symm_apply_apply c))
      right_inv := RingHom.congr_fun (hcomp σ σ.symm (fun c => σ.apply_symm_apply c))
      map_mul' := fwd.map_mul
      map_add' := fwd.map_add }

lemma galCoordCurve_of (A B : ℚ) (σ : K ≃ₐ[ℚ] K) (p : K[X]) :
    galCoordCurve A B σ (algebraMap K[X] _ p) =
      algebraMap K[X] _ (p.map σ.toRingEquiv.toRingHom) := by
  simp only [galCoordCurve, RingEquiv.coe_mk, Equiv.coe_fn_mk]
  exact AdjoinRoot.lift_of _

lemma galCoordCurve_root (A B : ℚ) (σ : K ≃ₐ[ℚ] K) :
    galCoordCurve A B σ (AdjoinRoot.root (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.polynomial) =
      AdjoinRoot.root (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.polynomial := by
  simp only [galCoordCurve, RingEquiv.coe_mk, Equiv.coe_fn_mk]
  exact AdjoinRoot.lift_root _

lemma galCoordCurve_XClass (A B : ℚ) (σ : K ≃ₐ[ℚ] K) (x : K) :
    galCoordCurve A B σ (CoordinateRing.XClass (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine x) =
      CoordinateRing.XClass (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine (σ x) := by
  have hdef (c : K) :
      CoordinateRing.XClass (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine c =
        algebraMap K[X] _ (X - C c) := rfl
  rw [hdef, hdef, galCoordCurve_of, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rfl

lemma galCoordCurve_YClass (A B : ℚ) (σ : K ≃ₐ[ℚ] K) (y : K) :
    galCoordCurve A B σ (CoordinateRing.YClass (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine (C y)) =
      CoordinateRing.YClass (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine (C (σ y)) := by
  have hdef (c : K) :
      CoordinateRing.YClass (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine (C c) =
        AdjoinRoot.root (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.polynomial -
          algebraMap K[X] _ (C c) := by
    change AdjoinRoot.mk _ (Y - C (C c)) = _
    rw [map_sub]
    rfl
  rw [hdef, hdef, map_sub, galCoordCurve_root, galCoordCurve_of, Polynomial.map_C]
  rfl

lemma galCoordCurve_XYIdeal (A B : ℚ) (σ : K ≃ₐ[ℚ] K) (x y : K) :
    (CoordinateRing.XYIdeal (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine x (C y)).map
      (galCoordCurve A B σ).toRingHom =
      CoordinateRing.XYIdeal (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine (σ x) (C (σ y)) := by
  unfold CoordinateRing.XYIdeal
  rw [Ideal.map_span, Set.image_pair]
  change Ideal.span {galCoordCurve A B σ _, galCoordCurve A B σ _} = _
  rw [galCoordCurve_XClass, galCoordCurve_YClass]

def galActCurve (A B : ℚ) (σ : K ≃ₐ[ℚ] K) :
    (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.FunctionField ≃+*
      (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.FunctionField :=
  IsFractionRing.ringEquivOfRingEquiv (galCoordCurve A B σ)

lemma galActCurve_algebraMap_coord (A B : ℚ) (σ : K ≃ₐ[ℚ] K)
    (z : (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.CoordinateRing) :
    galActCurve A B σ (algebraMap _ _ z) = algebraMap _ _ (galCoordCurve A B σ z) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (galCoordCurve A B σ) z

lemma galActCurve_K (A B : ℚ) (σ : K ≃ₐ[ℚ] K) (c : K) :
    galActCurve A B σ (algebraMap K _ c) = algebraMap K _ (σ c) := by
  let E := (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine
  have h1 : algebraMap K E.FunctionField c =
      algebraMap E.CoordinateRing E.FunctionField (algebraMap K[X] E.CoordinateRing (C c)) := rfl
  have h2 : algebraMap K E.FunctionField (σ c) =
      algebraMap E.CoordinateRing E.FunctionField (algebraMap K[X] E.CoordinateRing (C (σ c))) := rfl
  rw [h1, h2, galActCurve_algebraMap_coord, galCoordCurve_of, Polynomial.map_C]
  rfl

lemma galActCurve_U (A B : ℚ) (σ : K ≃ₐ[ℚ] K) :
    galActCurve A B σ (U (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine) =
      U (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine := by
  let E := (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine
  change galActCurve A B σ (algebraMap E.CoordinateRing E.FunctionField (algebraMap K[X] E.CoordinateRing X)) = _
  rw [galActCurve_algebraMap_coord, galCoordCurve_of, Polynomial.map_X]
  rfl

lemma galActCurve_V (A B : ℚ) (σ : K ≃ₐ[ℚ] K) :
    galActCurve A B σ (V (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine) =
      V (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine := by
  let E := (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine
  change galActCurve A B σ (algebraMap E.CoordinateRing E.FunctionField (AdjoinRoot.root E.polynomial)) = _
  rw [galActCurve_algebraMap_coord, galCoordCurve_root]
  rfl

private lemma embCurveQToK_eval₂ (A B : ℚ) :
    (shortCurve A B).toAffine.polynomial.eval₂
      (aeval (R := ℚ) (U (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine)).toRingHom
      (V (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine) = 0 := by
  let EQ := (shortCurve A B).toAffine
  let EK := (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine
  have heq : V EK ^ 2 = U EK ^ 3 + algebraMap ℚ EK.FunctionField A * U EK +
      algebraMap ℚ EK.FunctionField B := by
    have h1 := shortCurve_V_sq (algebraMap ℚ K A) (algebraMap ℚ K B)
    have hQK (r : ℚ) : algebraMap ℚ EK.FunctionField r = algebraMap K EK.FunctionField (algebraMap ℚ K r) :=
      RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ EK.FunctionField)
        ((algebraMap K EK.FunctionField).comp (algebraMap ℚ K))) r
    rw [hQK A, hQK B]
    exact h1
  have hpoly : EQ.polynomial = Y ^ 2 - C (X ^ 3 + C A * X + C B) := by
    simp [Affine.polynomial, EQ]
  change EQ.polynomial.eval₂ (aeval (R := ℚ) (U EK)).toRingHom (V EK) = 0
  rw [hpoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
  change V EK ^ 2 - aeval (R := ℚ) (U EK) (X ^ 3 + C A * X + C B) = 0
  simp only [map_add, map_pow, map_mul, aeval_X, aeval_C]
  exact sub_eq_zero.mpr heq

private def embCurveQToKCoord (A B : ℚ) :
    (shortCurve A B).toAffine.CoordinateRing →ₐ[ℚ]
      (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.FunctionField :=
  AdjoinRoot.liftAlgHom (shortCurve A B).toAffine.polynomial
    (aeval (R := ℚ) (U (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine))
    (V (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine)
    (embCurveQToK_eval₂ A B)

private lemma embCurveQToKCoord_inj (A B : ℚ) : Function.Injective (embCurveQToKCoord A B) := by
  let EQ := (shortCurve A B).toAffine
  let EK := (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine
  have htr : Transcendental ℚ (U EK) := fun ha => trU EK (ha.tower_top K)
  apply (injective_iff_map_eq_zero (embCurveQToKCoord A B)).mpr
  intro b hb
  by_contra hbn
  obtain ⟨d, hdn, r, hr⟩ := clear_denom EQ b hbn
  exact htr ⟨d, hdn, by
    rw [← AdjoinRoot.liftAlgHom_of EQ.polynomial (aeval (R := ℚ) (U EK)) (V EK) (embCurveQToK_eval₂ A B) d]
    change embCurveQToKCoord A B (algebraMap ℚ[X] EQ.CoordinateRing d) = 0
    rw [hr, map_mul, hb, zero_mul]⟩

def embCurveQToK (A B : ℚ) :
    (shortCurve A B).toAffine.FunctionField →ₐ[ℚ]
      (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.FunctionField :=
  IsFractionRing.liftAlgHom (embCurveQToKCoord_inj A B)

lemma embCurveQToK_U (A B : ℚ) :
    embCurveQToK A B (U (shortCurve A B).toAffine) =
      U (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine := by
  let EQ := (shortCurve A B).toAffine
  change IsFractionRing.lift (g := (embCurveQToKCoord A B).toRingHom) (embCurveQToKCoord_inj A B)
    (algebraMap EQ.CoordinateRing EQ.FunctionField (algebraMap ℚ[X] EQ.CoordinateRing X)) = _
  rw [IsFractionRing.lift_algebraMap (g := (embCurveQToKCoord A B).toRingHom) (embCurveQToKCoord_inj A B)]
  exact (AdjoinRoot.liftAlgHom_of _ _ _ _ X).trans (aeval_X _)

lemma embCurveQToK_V (A B : ℚ) :
    embCurveQToK A B (V (shortCurve A B).toAffine) =
      V (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine := by
  let EQ := (shortCurve A B).toAffine
  change IsFractionRing.lift (g := (embCurveQToKCoord A B).toRingHom) (embCurveQToKCoord_inj A B)
    (algebraMap EQ.CoordinateRing EQ.FunctionField (AdjoinRoot.root EQ.polynomial)) = _
  rw [IsFractionRing.lift_algebraMap (g := (embCurveQToKCoord A B).toRingHom) (embCurveQToKCoord_inj A B)]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

lemma galActCurve_embCurveQToK (A B : ℚ) (σ : K ≃ₐ[ℚ] K)
    (z : (shortCurve A B).toAffine.FunctionField) :
    galActCurve A B σ (embCurveQToK A B z) = embCurveQToK A B z := by
  have hring : (galActCurve A B σ).toRingHom.comp (embCurveQToK A B).toRingHom =
      (embCurveQToK A B).toRingHom := by
    apply ellFunc_ringHom_ext
    · intro r
      change galActCurve A B σ (embCurveQToK A B (algebraMap ℚ _ r)) =
        embCurveQToK A B (algebraMap ℚ _ r)
      rw [AlgHom.commutes]
      have hQK : algebraMap ℚ (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.FunctionField r =
          algebraMap K _ (algebraMap ℚ K r) :=
        RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ _)
          ((algebraMap K _).comp (algebraMap ℚ K))) r
      rw [hQK, galActCurve_K, AlgEquiv.commutes]
    · change galActCurve A B σ (embCurveQToK A B (U _)) = embCurveQToK A B (U _)
      rw [embCurveQToK_U, galActCurve_U]
    · change galActCurve A B σ (embCurveQToK A B (V _)) = embCurveQToK A B (V _)
      rw [embCurveQToK_V, galActCurve_V]
  exact RingHom.congr_fun hring z

lemma ideal_comap_map_eq_self {A S L : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing S] [IsDedekindDomain S] [Field L]
    [Algebra A L] [IsFractionRing A L] [Algebra S L] [IsFractionRing S L]
    (f : A →+* S) (hf_compat : (algebraMap S L).comp f = algebraMap A L)
    (P : Ideal S) (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    (P.comap f).map f = P := by
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ h
    apply IsFractionRing.injective A L
    rw [← hf_compat, RingHom.comp_apply, RingHom.comp_apply, h]
  let q : Ideal A := P.comap f
  have hq_prime : q.IsPrime := hP.comap f
  have hq0 : q ≠ ⊥ := by
    obtain ⟨s, hsP, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective A (algebraMap S L s)
    have hb0 : b ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b, hb⟩
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_div] at hab
      exact hs0 (IsFractionRing.injective S L (hab.symm.trans (map_zero _).symm))
    have hfa : f a = f b * s := by
      apply IsFractionRing.injective S L
      rw [map_mul, ← RingHom.comp_apply, hf_compat, ← RingHom.comp_apply, hf_compat]
      have hbL : algebraMap A L b ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb0
      exact (eq_div_iff hbL).mp hab.symm |>.symm.trans (mul_comm _ _)
    have haq : a ∈ q := by
      change f a ∈ P
      rw [hfa]
      exact P.mul_mem_left (f b) hsP
    intro hbot
    rw [hbot] at haq
    exact ha0 (Ideal.mem_bot.mp haq)
  have hq_max : q.IsMaximal := hq_prime.isMaximal hq0
  let I : Ideal S := q.map f
  have hI_le : I ≤ P := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hI0 : I ≠ ⊥ := by
    obtain ⟨a, haq, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq0
    intro hbot
    have hmem : f a ∈ I := Ideal.mem_map_of_mem f haq
    rw [hbot] at hmem
    exact ha0 (hf_inj ((Ideal.mem_bot.mp hmem).trans (map_zero f).symm))
  obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hI_le
  suffices hJ : J = ⊤ by
    rw [hJ, Ideal.mul_top] at hIJ
    exact hIJ
  by_contra hJtop
  obtain ⟨Q, hQmax, hJQ⟩ := Ideal.exists_le_maximal J hJtop
  have hQprime : Q.IsPrime := hQmax.isPrime
  have hQ0 : Q ≠ ⊥ := by
    intro hbot
    apply hI0
    rw [hIJ]
    exact le_antisymm (by rw [← hbot]; exact Ideal.mul_le_right.trans hJQ) bot_le
  have hQ_comap : Q.comap f = q := by
    have hle : q ≤ Q.comap f := by
      rw [← Ideal.map_le_iff_le_comap]
      exact hIJ.le.trans (Ideal.mul_le_right.trans hJQ)
    exact (hq_max.eq_of_le (Ideal.comap_ne_top f hQmax.ne_top) hle).symm
  have : q.IsPrime := hq_prime
  let A_q := Localization.AtPrime q
  have hAq_dvr : IsDiscreteValuationRing A_q :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hq0 A_q
  have hAq_val : ValuationRing A_q := inferInstance
  have hembA_unit : ∀ y : q.primeCompl, IsUnit (algebraMap A L y.1) := fun y =>
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr
      (nonZeroDivisors.coe_ne_zero ⟨y.1, q.primeCompl_le_nonZeroDivisors y.2⟩))
  let embA : A_q →+* L := IsLocalization.lift hembA_unit
  have hembA_eq (r : A) : embA (algebraMap A A_q r) = algebraMap A L r :=
    IsLocalization.lift_eq hembA_unit r
  have hembA_inj : Function.Injective embA := by
    intro z₁ z₂ hz
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z₁
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z₂
    have hmk (a : A) (b : q.primeCompl) : embA (IsLocalization.mk' A_q a b) * algebraMap A L b.1 =
        algebraMap A L a := by
      have hs := congrArg embA (IsLocalization.mk'_spec' A_q a b)
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq, mul_comm] at hs
      exact hs
    have hmul : algebraMap A L (a₁ * b₂.1) = algebraMap A L (a₂ * b₁.1) := by
      rw [map_mul, map_mul, ← hmk a₁ b₁, ← hmk a₂ b₂, hz]
      ring
    have heqA : a₁ * b₂.1 = a₂ * b₁.1 := IsFractionRing.injective A L hmul
    exact IsLocalization.mk'_eq_of_eq (by rw [mul_comm b₁.1, mul_comm b₂.1]; exact heqA.symm)
  have hloc_iso : ∀ (R : Ideal S) (hRp : R.IsPrime) (hR0 : R ≠ ⊥) (hRc : R.comap f = q),
      let S_R := Localization.AtPrime R
      ∃ (g : A_q ≃+* S_R) (embS : S_R →+* L),
        (∀ a : A, g (algebraMap A A_q a) = algebraMap S S_R (f a)) ∧
        (∀ s : S, embS (algebraMap S S_R s) = algebraMap S L s) ∧
        (∀ x : A_q, embS (g x) = embA x) := by
    intro R hRp hR0 hRc S_R
    have : R.IsPrime := hRp
    have hSR_unit : ∀ y : R.primeCompl, IsUnit (algebraMap S L y.1) := fun y =>
      isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr
        (nonZeroDivisors.coe_ne_zero ⟨y.1, R.primeCompl_le_nonZeroDivisors y.2⟩))
    let embS : S_R →+* L := IsLocalization.lift hSR_unit
    have hembS_inj : Function.Injective embS := by
      intro z₁ z₂ hz
      obtain ⟨⟨a₁, b₁⟩, rfl⟩ := IsLocalization.mk'_surjective R.primeCompl z₁
      obtain ⟨⟨a₂, b₂⟩, rfl⟩ := IsLocalization.mk'_surjective R.primeCompl z₂
      have hmk (a : S) (b : R.primeCompl) : embS (IsLocalization.mk' S_R a b) * algebraMap S L b.1 =
          algebraMap S L a := by
        have hs := congrArg embS (IsLocalization.mk'_spec' S_R a b)
        rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq, mul_comm] at hs
        exact hs
      have hmul : algebraMap S L (a₁ * b₂.1) = algebraMap S L (a₂ * b₁.1) := by
        rw [map_mul, map_mul, ← hmk a₁ b₁, ← hmk a₂ b₂, hz]
        ring
      have heqS : a₁ * b₂.1 = a₂ * b₁.1 := IsFractionRing.injective S L hmul
      exact IsLocalization.mk'_eq_of_eq (by rw [mul_comm b₁.1, mul_comm b₂.1]; exact heqS.symm)
    have hf_unit : ∀ y : q.primeCompl, IsUnit ((algebraMap S S_R).comp f y.1) := fun y => by
      have hyR : f y.1 ∈ R.primeCompl := fun hmem =>
        y.2 ((SetLike.ext_iff.mp hRc y.1).mp hmem)
      exact IsLocalization.map_units S_R ⟨f y.1, hyR⟩
    let g0 : A_q →+* S_R := IsLocalization.lift hf_unit
    have hg0_compat : ∀ x : A_q, embS (g0 x) = embA x := by
      intro x
      obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl x
      have hb_ne : algebraMap A L b.1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr
          (nonZeroDivisors.coe_ne_zero ⟨b.1, q.primeCompl_le_nonZeroDivisors b.2⟩)
      apply mul_right_cancel₀ hb_ne
      have h1' := congrArg (embS.comp g0) (IsLocalization.mk'_spec' A_q a b)
      have h2' := congrArg embA (IsLocalization.mk'_spec' A_q a b)
      simp only [RingHom.comp_apply, map_mul] at h1' h2'
      have hg0_eq (r : A) : embS (g0 (algebraMap A A_q r)) = algebraMap A L r := by
        rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq, ← RingHom.comp_apply,
          hf_compat]
      rw [hg0_eq, hg0_eq] at h1'
      rw [IsLocalization.lift_eq, IsLocalization.lift_eq] at h2'
      rw [mul_comm (embS (g0 _)), h1', ← h2', mul_comm]
    have hg0_inj : Function.Injective g0 := fun x₁ x₂ h =>
      hembA_inj ((hg0_compat x₁).symm.trans ((congrArg embS h).trans (hg0_compat x₂)))
    have hg0_local : ∀ r ∈ IsLocalRing.maximalIdeal A_q, g0 r ∈ IsLocalRing.maximalIdeal S_R := by
      intro r hr
      obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl r
      have haq : a ∈ q := by
        by_contra han
        have ha_mem : a ∈ q.primeCompl := han
        have hu : IsUnit (IsLocalization.mk' A_q a b) := by
          refine isUnit_iff_exists_inv.mpr ⟨IsLocalization.mk' A_q b.1 ⟨a, ha_mem⟩, ?_⟩
          apply hembA_inj
          rw [map_mul, map_one]
          have h1' := congrArg embA (IsLocalization.mk'_spec' A_q a b)
          have h2' := congrArg embA (IsLocalization.mk'_spec' A_q b.1 ⟨a, ha_mem⟩)
          simp only [map_mul] at h1' h2'
          dsimp only [embA] at h1' h2'
          rw [IsLocalization.lift_eq, IsLocalization.lift_eq] at h1' h2'
          have hab_ne : algebraMap A L b.1 * algebraMap A L a ≠ 0 := mul_ne_zero
            ((map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr
              (nonZeroDivisors.coe_ne_zero ⟨b.1, q.primeCompl_le_nonZeroDivisors b.2⟩))
            ((map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr
              (nonZeroDivisors.coe_ne_zero ⟨a, q.primeCompl_le_nonZeroDivisors ha_mem⟩))
          apply mul_left_cancel₀ hab_ne
          rw [mul_one]
          calc algebraMap A L b.1 * algebraMap A L a *
                (embA (IsLocalization.mk' A_q a b) * embA (IsLocalization.mk' A_q b.1 ⟨a, ha_mem⟩))
              = (algebraMap A L b.1 * embA (IsLocalization.mk' A_q a b)) *
                (algebraMap A L a * embA (IsLocalization.mk' A_q b.1 ⟨a, ha_mem⟩)) := by ring
            _ = algebraMap A L a * algebraMap A L b.1 := by rw [h1', h2']
            _ = algebraMap A L b.1 * algebraMap A L a := by ring
        exact (IsLocalRing.mem_maximalIdeal _).mp hr hu
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hgu
      obtain ⟨w, hw⟩ := hgu.exists_right_inv
      obtain ⟨⟨c, d⟩, hwd⟩ := IsLocalization.mk'_surjective R.primeCompl w
      have hwd' : IsLocalization.mk' S_R c d = w := hwd
      have hspec := congrArg g0 (IsLocalization.mk'_spec' A_q a b)
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq, RingHom.comp_apply,
        RingHom.comp_apply] at hspec
      have hspec2 := IsLocalization.mk'_spec' S_R c d
      have hmul : algebraMap S S_R (f a * c) = algebraMap S S_R (f b.1 * d.1) := by
        rw [map_mul, map_mul]
        calc algebraMap S S_R (f a) * algebraMap S S_R c
            = (algebraMap S S_R (f b.1) * g0 (IsLocalization.mk' A_q a b)) *
              (algebraMap S S_R d.1 * IsLocalization.mk' S_R c d) := by
                rw [hspec, hspec2]
          _ = algebraMap S S_R (f b.1) * algebraMap S S_R d.1 *
              (g0 (IsLocalization.mk' A_q a b) * w) := by rw [hwd']; ring
          _ = algebraMap S S_R (f b.1) * algebraMap S S_R d.1 := by rw [hw, mul_one]
      have hmulS : f a * c = f b.1 * d.1 :=
        IsLocalization.injective S_R R.primeCompl_le_nonZeroDivisors hmul
      have hfaR : f a ∈ R := by
        have h1' : a ∈ R.comap f := by rw [hRc]; exact haq
        exact h1'
      have hbdR : f b.1 * d.1 ∈ R := hmulS ▸ R.mul_mem_right c hfaR
      rcases hRp.mem_or_mem hbdR with hfbR | hdR
      · exact b.2 ((SetLike.ext_iff.mp hRc b.1).mp hfbR)
      · exact d.2 hdR
    have hg0_surj : Function.Surjective g0 := by
      intro z
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective A (embS z)
      have hb0 : b ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b, hb⟩
      let xA : A_q := algebraMap A A_q a
      let yA : A_q := algebraMap A A_q b
      have hyA0 : yA ≠ 0 := fun h => hb0 (IsLocalization.injective A_q q.primeCompl_le_nonZeroDivisors
        (h.trans (map_zero _).symm))
      rcases (ValuationRing.iff_dvd_total.mp hAq_val).total yA xA with ⟨w, hw⟩ | ⟨r, hr⟩
      · refine ⟨w, hembS_inj ?_⟩
        rw [hg0_compat w]
        have hbL : algebraMap A L b ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb0
        apply mul_right_cancel₀ hbL
        rw [← hab, div_mul_cancel₀ _ hbL]
        have h1' := congrArg embA hw
        simp only [xA, yA, map_mul, hembA_eq] at h1'
        rw [mul_comm, ← h1']
      · by_cases hru : IsUnit r
        · let w : A_q := ((hru.unit⁻¹ : A_qˣ) : A_q)
          refine ⟨w, hembS_inj ?_⟩
          rw [hg0_compat w]
          have hbL : algebraMap A L b ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb0
          apply mul_right_cancel₀ hbL
          rw [← hab, div_mul_cancel₀ _ hbL]
          have hyw : yA * w = xA := by
            have hmul_inv : r * w = 1 := by
              have h0 : (hru.unit : A_q) * ((hru.unit⁻¹ : A_qˣ) : A_q) = 1 := by
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
              rwa [hru.unit_spec] at h0
            rw [hr, mul_assoc, hmul_inv, mul_one]
          have h1' := congrArg embA hyw
          simp only [xA, yA, map_mul, hembA_eq] at h1'
          rw [mul_comm, ← h1']
        · exfalso
          have hrmax : r ∈ IsLocalRing.maximalIdeal A_q := (IsLocalRing.mem_maximalIdeal r).mpr hru
          have hgr_max : g0 r ∈ IsLocalRing.maximalIdeal S_R := hg0_local r hrmax
          have hzr : g0 r * z = 1 := by
            apply hembS_inj
            rw [map_mul, map_one, hg0_compat r]
            have hbL : algebraMap A L b ≠ 0 :=
              (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb0
            have hxL : algebraMap A L a ≠ 0 := by
              intro h0
              have hx0 : xA = 0 := hembA_inj (by dsimp only [xA]; rw [hembA_eq, h0, map_zero])
              rw [hx0, zero_mul] at hr
              exact hyA0 hr
            have h1' := congrArg embA hr
            simp only [xA, yA, map_mul, hembA_eq] at h1'
            rw [← hab]
            have h2' : embA r = algebraMap A L b / algebraMap A L a := by
              rw [eq_div_iff hxL, mul_comm]; exact h1'.symm
            rw [h2']
            field_simp [hxL, hbL]
          exact (IsLocalRing.mem_maximalIdeal (g0 r)).mp hgr_max (isUnit_iff_exists_inv.mpr ⟨z, hzr⟩)
    exact ⟨RingEquiv.ofBijective g0 ⟨hg0_inj, hg0_surj⟩, embS,
      fun a => IsLocalization.lift_eq hf_unit a,
      fun s => IsLocalization.lift_eq hSR_unit s,
      hg0_compat⟩
  obtain ⟨gP, embSP, hgP_a, hgP_s, hgP_c⟩ := hloc_iso P hP hP0 rfl
  obtain ⟨gQ, embSQ, hgQ_a, hgQ_s, hgQ_c⟩ := hloc_iso Q hQprime hQ0 hQ_comap
  have hPQ : P = Q := by
    have hPmax : P.IsMaximal := hP.isMaximal hP0
    apply hPmax.eq_of_le hQmax.ne_top
    intro s hsP
    by_contra hsQ
    have hsQ_mem : s ∈ Q.primeCompl := hsQ
    let sQ : Localization.AtPrime Q := IsLocalization.mk' (Localization.AtPrime Q) 1 ⟨s, hsQ_mem⟩
    let wP : Localization.AtPrime P := gP (gQ.symm sQ)
    have hsP_mul : algebraMap S (Localization.AtPrime P) s * wP = 1 := by
      have heq_emb : embSP wP = embSQ sQ := by
        dsimp only [wP]
        rw [hgP_c, ← hgQ_c, gQ.apply_symm_apply]
      have hsQ_spec := congrArg embSQ (IsLocalization.mk'_spec' (Localization.AtPrime Q) 1 ⟨s, hsQ_mem⟩)
      simp only [map_mul, map_one, hgQ_s] at hsQ_spec
      have hsL_ne : algebraMap S L s ≠ 0 := by
        intro h0
        have hs0 : s = 0 := IsFractionRing.injective S L (h0.trans (map_zero _).symm)
        exact hsQ (hs0 ▸ Q.zero_mem)
      have hwP_val : algebraMap S L s * embSP wP = 1 := by
        rw [heq_emb]; exact hsQ_spec
      obtain ⟨⟨c, d⟩, hwcd⟩ := IsLocalization.mk'_surjective P.primeCompl wP
      have hcd_spec := congrArg embSP (IsLocalization.mk'_spec' (Localization.AtPrime P) c d)
      simp only [map_mul, hgP_s, hwcd] at hcd_spec
      have hsc_eq : s * c = d.1 := by
        apply IsFractionRing.injective S L
        rw [map_mul]
        have hdL : algebraMap S L d.1 * (algebraMap S L s * embSP wP) = algebraMap S L d.1 := by
          rw [hwP_val, mul_one]
        calc algebraMap S L s * algebraMap S L c
            = algebraMap S L s * (algebraMap S L d.1 * embSP wP) := by rw [← hcd_spec]
          _ = algebraMap S L d.1 * (algebraMap S L s * embSP wP) := by ring
          _ = algebraMap S L d.1 := hdL
      exact absurd (hsc_eq ▸ P.mul_mem_right c hsP) d.2
    have hunitP : IsUnit (algebraMap S (Localization.AtPrime P) s) :=
      isUnit_iff_exists_inv.mpr ⟨wP, hsP_mul⟩
    have hmemP : algebraMap S (Localization.AtPrime P) s ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      obtain ⟨⟨c, d⟩, hwd⟩ := IsLocalization.mk'_surjective P.primeCompl w
      have hwd' : IsLocalization.mk' (Localization.AtPrime P) c d = w := hwd
      have hspec := IsLocalization.mk'_spec' (Localization.AtPrime P) c d
      have hmul : algebraMap S (Localization.AtPrime P) (s * c) = algebraMap S (Localization.AtPrime P) d.1 := by
        rw [map_mul]
        calc algebraMap S (Localization.AtPrime P) s * algebraMap S (Localization.AtPrime P) c
            = algebraMap S (Localization.AtPrime P) s * (algebraMap S (Localization.AtPrime P) d.1 * w) := by
                rw [← hwd', hspec]
          _ = algebraMap S (Localization.AtPrime P) d.1 * (algebraMap S (Localization.AtPrime P) s * w) := by ring
          _ = algebraMap S (Localization.AtPrime P) d.1 := by rw [hw, mul_one]
      have hsc : s * c = d.1 := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors hmul
      exact d.2 (hsc ▸ P.mul_mem_right c hsP)
    exact (IsLocalRing.mem_maximalIdeal _).mp hmemP hunitP
  subst hPQ
  have : P.IsPrime := hP
  let S_P := Localization.AtPrime P
  have hSP_dvr : IsDiscreteValuationRing S_P :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP0 S_P
  have hmap_q : (q.map (algebraMap A A_q)).map gP.toRingHom = IsLocalRing.maximalIdeal S_P := by
    have h1' : q.map (algebraMap A A_q) = IsLocalRing.maximalIdeal A_q :=
      (IsLocalization.AtPrime.map_eq_maximalIdeal q A_q)
    rw [h1']
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change gP x ∈ IsLocalRing.maximalIdeal S_P
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hxu : IsUnit x := by
        have h1'' := hu.map gP.symm.toRingHom
        rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, gP.symm_apply_apply] at h1''
      exact (IsLocalRing.mem_maximalIdeal x).mp hx hxu
    · intro y hy
      obtain ⟨x, rfl⟩ := gP.surjective y
      apply Ideal.mem_map_of_mem
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact (IsLocalRing.mem_maximalIdeal (gP x)).mp hy (hu.map gP.toRingHom)
  have hmap_I : I.map (algebraMap S S_P) = IsLocalRing.maximalIdeal S_P := by
    have hcomp : (algebraMap S S_P).comp f = gP.toRingHom.comp (algebraMap A A_q) := by
      apply RingHom.ext; intro a; exact (hgP_a a).symm
    dsimp only [I]
    rw [Ideal.map_map, hcomp, ← Ideal.map_map, hmap_q]
  have hle_sq : IsLocalRing.maximalIdeal S_P ≤ (IsLocalRing.maximalIdeal S_P) ^ 2 := by
    have hP_map : P.map (algebraMap S S_P) = IsLocalRing.maximalIdeal S_P :=
      IsLocalization.AtPrime.map_eq_maximalIdeal P S_P
    have hJ_le : J.map (algebraMap S S_P) ≤ IsLocalRing.maximalIdeal S_P := by
      rw [← hP_map]
      exact Ideal.map_mono hJQ
    calc IsLocalRing.maximalIdeal S_P
        = I.map (algebraMap S S_P) := hmap_I.symm
      _ = P.map (algebraMap S S_P) * J.map (algebraMap S S_P) := by rw [hIJ, Ideal.map_mul]
      _ ≤ IsLocalRing.maximalIdeal S_P * IsLocalRing.maximalIdeal S_P := by
          rw [hP_map]; exact Ideal.mul_mono le_rfl hJ_le
      _ = (IsLocalRing.maximalIdeal S_P) ^ 2 := (sq _).symm
  have hne_bot : IsLocalRing.maximalIdeal S_P ≠ ⊥ := by
    intro hbot
    apply hP0
    have h1' : P.map (algebraMap S S_P) = ⊥ :=
      (IsLocalization.AtPrime.map_eq_maximalIdeal P S_P).trans hbot
    exact (Ideal.map_eq_bot_iff_of_injective
      (IsLocalization.injective S_P P.primeCompl_le_nonZeroDivisors)).mp h1'
  have hlt := Ideal.pow_right_strictAnti (IsLocalRing.maximalIdeal S_P) hne_bot
    (Ideal.IsMaximal.ne_top inferInstance) (show 1 < 2 by decide)
  dsimp only at hlt
  rw [pow_one] at hlt
  exact not_le_of_gt hlt hle_sq

lemma xyIdeal_of_nonzero_prime (a b : K) [(shortCurve a b).IsElliptic]
    (q : Ideal (shortCurve a b).toAffine.CoordinateRing) (hq : q.IsPrime) (hq0 : q ≠ ⊥) :
    ∃! P : (shortCurve a b).toAffine.Point,
      ∃ (x y : K) (hns : (shortCurve a b).toAffine.Nonsingular x y),
        P = .some x y hns ∧ q = CoordinateRing.XYIdeal (shortCurve a b).toAffine x (C y) := by
  let E := (shortCurve a b).toAffine
  have : IsDedekindDomain E.CoordinateRing := coordRing_isDedekindDomain
  have hqmax : q.IsMaximal := hq.isMaximal hq0
  have hft : Algebra.FiniteType K E.CoordinateRing :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K (Ideal.span {E.polynomial}))
      Ideal.Quotient.mk_surjective
  obtain ⟨x, hx⟩ := residue_exists K q (algebraMap K[X] E.CoordinateRing X)
  obtain ⟨y, hy⟩ := residue_exists K q (AdjoinRoot.root E.polynomial)
  have hx_mem : CoordinateRing.XClass E x ∈ q := by
    have h1 : CoordinateRing.XClass E x = algebraMap K[X] E.CoordinateRing X -
        algebraMap K E.CoordinateRing x := by
      change AdjoinRoot.mk E.polynomial (C (X - C x)) = _
      rw [map_sub, map_sub]
      rfl
    rw [h1]; exact hx
  have hy_mem : CoordinateRing.YClass E (C y) ∈ q := by
    have h1 : CoordinateRing.YClass E (C y) = AdjoinRoot.root E.polynomial -
        algebraMap K E.CoordinateRing y := by
      change AdjoinRoot.mk E.polynomial (Y - C (C y)) = _
      rw [map_sub]
      rfl
    rw [h1]; exact hy
  have hle : CoordinateRing.XYIdeal E x (C y) ≤ q := by
    rw [CoordinateRing.XYIdeal, Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact hx_mem
    · exact hy_mem
  have heq : y ^ 2 = x ^ 3 + a * x + b := by
    let π := Ideal.Quotient.mk q
    have hπX : π (algebraMap K[X] E.CoordinateRing X) = π (algebraMap K E.CoordinateRing x) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    have hπY : π (AdjoinRoot.root E.polynomial) = π (algebraMap K E.CoordinateRing y) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hy)
    have hrel : (AdjoinRoot.root E.polynomial) ^ 2 =
        (algebraMap K[X] E.CoordinateRing X) ^ 3 +
          algebraMap K E.CoordinateRing a * (algebraMap K[X] E.CoordinateRing X) +
          algebraMap K E.CoordinateRing b := by
      have h0 := AdjoinRoot.eval₂_root E.polynomial
      have hpoly : E.polynomial = Y ^ 2 - C (X ^ 3 + C a * X + C b) := by
        simp [Affine.polynomial, E]
      have h0' : E.polynomial.eval₂ (AdjoinRoot.of E.polynomial) (AdjoinRoot.root E.polynomial) =
          (Y ^ 2 - C (X ^ 3 + C a * X + C b)).eval₂ (AdjoinRoot.of E.polynomial) (AdjoinRoot.root E.polynomial) :=
        congrArg (eval₂ (AdjoinRoot.of E.polynomial) (AdjoinRoot.root E.polynomial)) hpoly
      rw [h0', eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h0
      simp only [map_add, map_mul, map_pow] at h0
      exact h0
    have hπrel := congrArg π hrel
    simp only [map_pow, map_add, map_mul, hπX, hπY] at hπrel
    have hzero : algebraMap K E.CoordinateRing (y ^ 2 - (x ^ 3 + a * x + b)) ∈ q := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simp only [map_sub, map_add, map_mul, map_pow]
      exact sub_eq_zero.mpr hπrel
    by_contra hne
    have hu : IsUnit (algebraMap K E.CoordinateRing (y ^ 2 - (x ^ 3 + a * x + b))) :=
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map _
    exact hqmax.ne_top (Ideal.eq_top_of_isUnit_mem q hzero hu)
  have hns : E.Nonsingular x y := (shortCurve_nonsingular_iff x y).mpr heq
  have hXY_max : (CoordinateRing.XYIdeal E x (C y)).IsMaximal := by
    have hpoly_ev : (E.polynomial.eval (C y)).eval x = 0 := by
      simp [Affine.polynomial, E, heq]
    let e := CoordinateRing.quotientXYIdealEquiv hpoly_ev
    exact Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr
      (e.toRingEquiv.toMulEquiv.isField (Field.toIsField K))
  have hq_eq : q = CoordinateRing.XYIdeal E x (C y) :=
    (hXY_max.eq_of_le hqmax.ne_top hle).symm
  refine ⟨.some x y hns, ⟨x, y, hns, rfl, hq_eq⟩, ?_⟩
  rintro P ⟨x', y', hns', rfl, hq'⟩
  have heq_id : CoordinateRing.XYIdeal E x' (C y') = CoordinateRing.XYIdeal E x (C y) :=
    hq'.symm.trans hq_eq
  have hpoly_ev : (E.polynomial.eval (C y)).eval x = 0 := by
    simp [Affine.polynomial, E, heq]
  let e := CoordinateRing.quotientXYIdealEquiv hpoly_ev
  have hx' : x' = x := by
    have hm : CoordinateRing.XClass E x' ∈ CoordinateRing.XYIdeal E x (C y) :=
      heq_id ▸ Ideal.subset_span (Set.mem_insert _ _)
    have hm0 : Ideal.Quotient.mk (CoordinateRing.XYIdeal E x (C y)) (CoordinateRing.XClass E x') = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hm
    have he0 := congrArg e hm0
    have heX : e (Ideal.Quotient.mk _ (CoordinateRing.XClass E x')) = x - x' := by
      have h1 : CoordinateRing.XClass E x' = CoordinateRing.XClass E x +
          algebraMap K E.CoordinateRing (x - x') := by
        change AdjoinRoot.mk E.polynomial (C (X - C x')) =
          AdjoinRoot.mk E.polynomial (C (X - C x)) + AdjoinRoot.mk E.polynomial (C (C (x - x')))
        rw [← map_add, ← map_add]
        congr 2; simp only [map_sub]; ring
      have hx_in : CoordinateRing.XClass E x ∈ CoordinateRing.XYIdeal E x (C y) :=
        Ideal.subset_span (Set.mem_insert _ _)
      rw [h1, map_add, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hx_in, map_zero, zero_add]
      exact e.commutes (x - x')
    rw [heX, map_zero, sub_eq_zero] at he0
    exact he0.symm
  have hy' : y' = y := by
    have hm : CoordinateRing.YClass E (C y') ∈ CoordinateRing.XYIdeal E x (C y) :=
      heq_id ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hm0 : Ideal.Quotient.mk (CoordinateRing.XYIdeal E x (C y)) (CoordinateRing.YClass E (C y')) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hm
    have he0 := congrArg e hm0
    have heY : e (Ideal.Quotient.mk _ (CoordinateRing.YClass E (C y'))) = y - y' := by
      have h1 : CoordinateRing.YClass E (C y') = CoordinateRing.YClass E (C y) +
          algebraMap K E.CoordinateRing (y - y') := by
        change AdjoinRoot.mk E.polynomial (Y - C (C y')) =
          AdjoinRoot.mk E.polynomial (Y - C (C y)) + AdjoinRoot.mk E.polynomial (C (C (y - y')))
        rw [← map_add]
        congr 1; simp only [map_sub]; ring
      have hy_in : CoordinateRing.YClass E (C y) ∈ CoordinateRing.XYIdeal E x (C y) :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [h1, map_add, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hy_in, map_zero, zero_add]
      exact e.commutes (y - y')
    rw [heY, map_zero, sub_eq_zero] at he0
    exact he0.symm
  exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hx', hy'⟩

lemma finite_of_finite_subgroup_and_quotient {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    [Finite H] [Finite (G ⧸ H)] : Finite G := by
  have hsub (g : G) : g - (QuotientAddGroup.mk g : G ⧸ H).out ∈ H := by
    have h1 := QuotientAddGroup.leftRel_apply.mp
      (Quotient.exact (QuotientAddGroup.out_eq' (QuotientAddGroup.mk g : G ⧸ H)))
    simpa [sub_eq_add_neg, add_comm] using h1
  let f : G → (G ⧸ H) × H := fun g =>
    (QuotientAddGroup.mk g, ⟨g - (QuotientAddGroup.mk g : G ⧸ H).out, hsub g⟩)
  have hf : Function.Injective f := by
    intro g₁ g₂ h
    have hq : (QuotientAddGroup.mk g₁ : G ⧸ H) = QuotientAddGroup.mk g₂ := (Prod.mk.inj h).1
    have hd : g₁ - (QuotientAddGroup.mk g₁ : G ⧸ H).out =
        g₂ - (QuotientAddGroup.mk g₂ : G ⧸ H).out := congrArg Subtype.val (Prod.mk.inj h).2
    rw [hq] at hd
    exact sub_left_inj.mp hd
  exact Finite.of_injective f hf

set_option maxHeartbeats 1200000 in
theorem finite_of_algHom_elliptic {A₁ B₁ A₂ B₂ : ℚ}
    [(shortCurve A₁ B₁).IsElliptic] [(shortCurve A₂ B₂).IsElliptic]
    (φ : (shortCurve A₁ B₁).toAffine.FunctionField →ₐ[ℚ]
      (shortCurve A₂ B₂).toAffine.FunctionField)
    (hfin₂ : Finite (shortCurve A₂ B₂).toAffine.Point) :
    Finite (shortCurve A₁ B₁).toAffine.Point := by
  let E₁ := (shortCurve A₁ B₁).toAffine
  let E₂ := (shortCurve A₂ B₂).toAffine
  let a₁ := algebraMap ℚ K A₁
  let b₁ := algebraMap ℚ K B₁
  let a₂ := algebraMap ℚ K A₂
  let b₂ := algebraMap ℚ K B₂
  have hE₁K : (shortCurve a₁ b₁).IsElliptic := isElliptic_map_shortCurve (algebraMap ℚ K)
  have hE₂K : (shortCurve a₂ b₂).IsElliptic := isElliptic_map_shortCurve (algebraMap ℚ K)
  let E₁K := (shortCurve a₁ b₁).toAffine
  let E₂K := (shortCurve a₂ b₂).toAffine
  let M₁ := E₁K.FunctionField
  let M₂ := E₂K.FunctionField
  let x₀ : M₂ := embCurveQToK A₂ B₂ (φ (U E₁))
  let y₀ : M₂ := embCurveQToK A₂ B₂ (φ (V E₁))
  have hx₀_tr : Transcendental K x₀ := by
    intro ha
    have haQ : IsAlgebraic ℚ x₀ :=
      isAlgebraic_iff_isIntegral.mpr
        (isIntegral_trans (R := ℚ) (A := K) x₀ (isAlgebraic_iff_isIntegral.mp ha))
    have htrQ : Transcendental ℚ x₀ := fun h =>
      trU E₁ ((isAlgebraic_algHom_iff ((embCurveQToK A₂ B₂).comp φ)
        ((embCurveQToK A₂ B₂).injective.comp φ.injective)).mp h)
    exact htrQ haQ
  have hy₀_eq : y₀ ^ 2 = x₀ ^ 3 + algebraMap K M₂ a₁ * x₀ + algebraMap K M₂ b₁ := by
    have h1 := congrArg ((embCurveQToK A₂ B₂).comp φ) (shortCurve_V_sq A₁ B₁)
    simp only [AlgHom.comp_apply, map_pow, map_add, map_mul, AlgHom.commutes] at h1
    have hQK (r : ℚ) : algebraMap ℚ M₂ r = algebraMap K M₂ (algebraMap ℚ K r) :=
      RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ M₂)
        ((algebraMap K M₂).comp (algebraMap ℚ K))) r
    rw [hQK A₁, hQK B₁] at h1
    exact h1
  let φK₀ : M₁ →ₐ[K] M₂ :=
    shortCurveHom (E₁ := E₁K) (E₂ := E₂K) x₀ y₀ hx₀_tr (shortCurve_eval₂_eq_zero a₁ b₁ hy₀_eq)
  have hφK₀_U : φK₀ (U E₁K) = x₀ := shortCurveHom_U _ _ _ _
  have hφK₀_V : φK₀ (V E₁K) = y₀ := shortCurveHom_V _ _ _ _
  have hφK₀_gal (σ : K ≃ₐ[ℚ] K) (z : M₁) :
      galActCurve A₂ B₂ σ (φK₀ z) = φK₀ (galActCurve A₁ B₁ σ z) := by
    have hring : (galActCurve A₂ B₂ σ).toRingHom.comp φK₀.toRingHom =
        φK₀.toRingHom.comp (galActCurve A₁ B₁ σ).toRingHom := by
      apply ellFunc_ringHom_ext
      · intro c
        change galActCurve A₂ B₂ σ (φK₀ (algebraMap K M₁ c)) =
          φK₀ (galActCurve A₁ B₁ σ (algebraMap K M₁ c))
        rw [φK₀.commutes, galActCurve_K, galActCurve_K, φK₀.commutes]
      · change galActCurve A₂ B₂ σ (φK₀ (U E₁K)) = φK₀ (galActCurve A₁ B₁ σ (U E₁K))
        rw [hφK₀_U, galActCurve_U, hφK₀_U]
        exact galActCurve_embCurveQToK A₂ B₂ σ (φ (U E₁))
      · change galActCurve A₂ B₂ σ (φK₀ (V E₁K)) = φK₀ (galActCurve A₁ B₁ σ (V E₁K))
        rw [hφK₀_V, galActCurve_V, hφK₀_V]
        exact galActCurve_embCurveQToK A₂ B₂ σ (φ (V E₁))
    exact RingHom.congr_fun hring z
  have hdim₂ : dimensionOne K M₂ := by
    have hdep : ¬ AlgebraicIndependent K ![U E₂K, V E₂K] := by
      intro hind
      have hev : MvPolynomial.aeval ![U E₂K, V E₂K]
          (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 - MvPolynomial.C a₂ * MvPolynomial.X 0 -
            MvPolynomial.C b₂ : PlaneRing K) = 0 := by
        simp only [map_sub, map_pow, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination shortCurve_V_sq a₂ b₂
      have hp0 := (algebraicIndependent_iff_injective_aeval.mp hind) (hev.trans (map_zero _).symm)
      have h1' := congrArg (MvPolynomial.eval ![0, (1 : K)]) hp0
      have h0' := congrArg (MvPolynomial.eval ![0, (0 : K)]) hp0
      simp only [map_sub, map_pow, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1' h0'
      have hdiff : (1 : K) = 0 := by linear_combination h1' - h0'
      exact one_ne_zero hdiff
    have hgen : ∀ L : IntermediateField K M₂, (∀ i : Fin 2, (![U E₂K, V E₂K] i) ∈ L) → L = ⊤ := by
      intro L hL
      apply top_unique
      intro z _
      obtain ⟨p, q0, d, _, rfl⟩ := represent E₂K z
      have hpoly (r : K[X]) : aeval (U E₂K) r ∈ L := by
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ h₁ h₂ => simp only [map_add]; exact L.add_mem h₁ h₂
        | monomial n c =>
          simp only [aeval_monomial]
          exact L.mul_mem (L.algebraMap_mem c) (L.pow_mem (hL 0) n)
      exact L.div_mem (L.add_mem (hpoly p) (L.mul_mem (hpoly q0) (hL 1))) (hpoly d)
    have hfin : FiniteDimensional K⟮U E₂K⟯ M₂ :=
      finite_of_generators ![U E₂K, V E₂K] hdep hgen 0 (trU E₂K)
    exact dim_of_finite (trU E₂K)
  obtain ⟨W₂, hW₂_inf⟩ := exists_overInfinity a₂ b₂
  have hW₂_K : ∀ c : K, algebraMap K M₂ c ∈ W₂ := hW₂_inf.1
  have hW₂_U : U E₂K ∉ W₂ := hW₂_inf.2
  have hW₂_gal (σ : K ≃ₐ[ℚ] K) : W₂.comap (galActCurve A₂ B₂ σ).toRingHom = W₂ := by
    apply overInfinity_eq (cubicModel E₂K) _ hW₂_inf
    refine ⟨fun c => ?_, ?_⟩
    · change galActCurve A₂ B₂ σ (algebraMap K M₂ c) ∈ W₂
      rw [galActCurve_K]
      exact hW₂_K (σ c)
    · change galActCurve A₂ B₂ σ (U E₂K) ∉ W₂
      rw [galActCurve_U]
      exact hW₂_U
  let W₁ : ValuationSubring M₁ := W₂.comap φK₀.toRingHom
  have hW₁_K : ∀ c : K, algebraMap K M₁ c ∈ W₁ := fun c => by
    change φK₀ (algebraMap K M₁ c) ∈ W₂
    rw [φK₀.commutes]
    exact hW₂_K c
  have hW₁_ex : ∃ z : M₁, z ∉ W₁ := by
    by_contra hall
    push Not at hall
    have hU₂_alg : IsAlgebraic K⟮x₀⟯ (U E₂K) := hdim₂ x₀ hx₀_tr (U E₂K)
    obtain ⟨p, hp0, hpe⟩ := hU₂_alg
    have hp_monic : (p * C p.leadingCoeff⁻¹).Monic :=
      Polynomial.monic_mul_leadingCoeff_inv hp0
    have hcoeff_mem : ∀ n, ((p * C p.leadingCoeff⁻¹).coeff n : K⟮x₀⟯).1 ∈ W₂ := by
      intro n
      have hc : (((p * C p.leadingCoeff⁻¹).coeff n : K⟮x₀⟯) : M₂) ∈ φK₀.fieldRange := by
        have hle : K⟮x₀⟯ ≤ φK₀.fieldRange :=
          IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact ⟨U E₁K, hφK₀_U⟩)
        exact hle ((p * C p.leadingCoeff⁻¹).coeff n).property
      obtain ⟨w, hw⟩ := hc
      rw [← hw]
      exact hall w
    have hU₂_int : IsIntegral W₂ (U E₂K) := by
      let qW : W₂[X] := ∑ n ∈ (p * C p.leadingCoeff⁻¹).support,
        Polynomial.monomial n ⟨((p * C p.leadingCoeff⁻¹).coeff n : K⟮x₀⟯).1, hcoeff_mem n⟩
      have hq_map : qW.map (algebraMap W₂ M₂) = (p * C p.leadingCoeff⁻¹).map (algebraMap K⟮x₀⟯ M₂) := by
        ext n
        dsimp only [qW]
        rw [Polynomial.map_sum, Polynomial.coeff_map]
        have hsum := map_sum (Polynomial.lcoeff M₂ n)
          (fun m => (Polynomial.monomial m (⟨((p * C p.leadingCoeff⁻¹).coeff m : K⟮x₀⟯).1, hcoeff_mem m⟩ : W₂)).map
            (algebraMap W₂ M₂)) (p * C p.leadingCoeff⁻¹).support
        change Polynomial.lcoeff M₂ n _ = _
        rw [hsum]
        simp only [Polynomial.lcoeff_apply, Polynomial.map_monomial, Polynomial.coeff_monomial,
          Finsupp.single_apply]
        by_cases hn : n ∈ (p * C p.leadingCoeff⁻¹).support
        · rw [Finset.sum_eq_single n (fun b _ hbn => by simp [hbn]) (fun h => (h hn).elim)]
          simp only [↓reduceIte]
          rfl
        · rw [Finset.sum_eq_zero (fun b hb => by
            have hbn : b ≠ n := fun h => hn (h ▸ hb)
            simp [hbn]), Polynomial.notMem_support_iff.mp hn, map_zero]
      refine ⟨qW, ?_, ?_⟩
      · have hinj : Function.Injective (algebraMap W₂ M₂) := Subtype.val_injective
        rw [Polynomial.Monic, Polynomial.leadingCoeff, ← hinj.eq_iff, map_one,
          ← Polynomial.coeff_map, hq_map]
        have hdeg : qW.natDegree = (p * C p.leadingCoeff⁻¹).natDegree := by
          rw [← Polynomial.natDegree_map_eq_of_injective hinj, hq_map,
            Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
        rw [hdeg, Polynomial.coeff_map,
          show (p * C p.leadingCoeff⁻¹).coeff (p * C p.leadingCoeff⁻¹).natDegree = 1 from hp_monic.leadingCoeff,
          map_one]
      · rw [Polynomial.eval₂_eq_eval_map, hq_map, ← Polynomial.eval₂_eq_eval_map]
        change aeval (U E₂K) (p * C p.leadingCoeff⁻¹) = 0
        rw [map_mul, hpe, zero_mul]
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hU₂_int
    exact hW₂_U (show U E₂K ∈ W₂ by rw [← hw]; exact w.property)
  obtain ⟨t₀, ht₀_inf, ht₀_uniq⟩ := val_center_point W₁ hW₁_K hW₁_ex
  have hgal_trans (σ : K ≃ₐ[ℚ] K) (t : E₁K.Point) (z : M₁) :
      galActCurve A₁ B₁ σ (translateAut a₁ b₁ t z) =
        translateAut a₁ b₁ (pointMapAlg σ.toAlgHom A₁ B₁ t) (galActCurve A₁ B₁ σ z) := by
    have : CharZero M₁ := charZero_of_injective_algebraMap (algebraMap K M₁).injective
    have : (shortCurve (algebraMap K M₁ a₁) (algebraMap K M₁ b₁)).IsElliptic :=
      isElliptic_map_shortCurve (algebraMap K M₁)
    have hfixA : (galActCurve A₁ B₁ σ).toRingHom (algebraMap K M₁ a₁) = algebraMap K M₁ a₁ := by
      change galActCurve A₁ B₁ σ (algebraMap K M₁ (algebraMap ℚ K A₁)) = _
      rw [galActCurve_K, σ.commutes]
    have hfixB : (galActCurve A₁ B₁ σ).toRingHom (algebraMap K M₁ b₁) = algebraMap K M₁ b₁ := by
      change galActCurve A₁ B₁ σ (algebraMap K M₁ (algebraMap ℚ K B₁)) = _
      rw [galActCurve_K, σ.commutes]
    have hgen : pointMapFix (galActCurve A₁ B₁ σ).toRingHom hfixA hfixB
        (pointMapAlg (translateAut a₁ b₁ t).toAlgHom a₁ b₁ (genPoint a₁ b₁)) =
        pointMapAlg (translateAut a₁ b₁ (pointMapAlg σ.toAlgHom A₁ B₁ t)).toAlgHom a₁ b₁
          (genPoint a₁ b₁) := by
      have hg_gen : pointMapFix (galActCurve A₁ B₁ σ).toRingHom hfixA hfixB (genPoint a₁ b₁) =
          genPoint a₁ b₁ := by
        unfold genPoint
        rw [pointMapFix_some]
        exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
          ⟨galActCurve_U A₁ B₁ σ, galActCurve_V A₁ B₁ σ⟩
      have hg_const : pointMapFix (galActCurve A₁ B₁ σ).toRingHom hfixA hfixB
          (constPoint a₁ b₁ t) = constPoint a₁ b₁ (pointMapAlg σ.toAlgHom A₁ B₁ t) := by
        cases t with
        | zero => rfl
        | some x y h =>
          dsimp only [constPoint]
          rw [pointMap_some, pointMapFix_some, pointMapAlg_some, pointMap_some]
          exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
            ⟨galActCurve_K A₁ B₁ σ x, galActCurve_K A₁ B₁ σ y⟩
      rw [translateAut_gen, map_add, hg_gen, hg_const, translateAut_gen]
    unfold genPoint at hgen
    rw [pointMapAlg_some, pointMapFix_some, pointMapAlg_some,
      WeierstrassCurve.Affine.Point.some.injEq] at hgen
    have hring : (galActCurve A₁ B₁ σ).toRingHom.comp (translateAut a₁ b₁ t).toRingEquiv.toRingHom =
        (translateAut a₁ b₁ (pointMapAlg σ.toAlgHom A₁ B₁ t)).toRingEquiv.toRingHom.comp
          (galActCurve A₁ B₁ σ).toRingHom := by
      apply ellFunc_ringHom_ext
      · intro c
        change galActCurve A₁ B₁ σ (translateAut a₁ b₁ t (algebraMap K M₁ c)) =
          translateAut a₁ b₁ _ (galActCurve A₁ B₁ σ (algebraMap K M₁ c))
        rw [AlgEquiv.commutes, galActCurve_K, AlgEquiv.commutes]
      · change galActCurve A₁ B₁ σ (translateAut a₁ b₁ t (U E₁K)) =
          translateAut a₁ b₁ _ (galActCurve A₁ B₁ σ (U E₁K))
        rw [galActCurve_U]; exact hgen.1
      · change galActCurve A₁ B₁ σ (translateAut a₁ b₁ t (V E₁K)) =
          translateAut a₁ b₁ _ (galActCurve A₁ B₁ σ (V E₁K))
        rw [galActCurve_V]; exact hgen.2
    exact RingHom.congr_fun hring z
  have ht₀_gal (σ : K ≃ₐ[ℚ] K) : pointMapAlg σ.toAlgHom A₁ B₁ t₀ = t₀ := by
    apply ht₀_uniq
    refine ⟨fun c => ?_, ?_⟩
    · change translateAut a₁ b₁ (-(pointMapAlg σ.toAlgHom A₁ B₁ t₀)) (algebraMap K M₁ c) ∈ W₁
      rw [AlgEquiv.commutes]; exact hW₁_K c
    · change φK₀ (translateAut a₁ b₁ (-(pointMapAlg σ.toAlgHom A₁ B₁ t₀)) (U E₁K)) ∉ W₂
      rw [← map_neg]
      have h1' := hgal_trans σ (-t₀) (U E₁K)
      rw [galActCurve_U] at h1'
      rw [← h1', ← hφK₀_gal]
      have h2' : φK₀ (translateAut a₁ b₁ (-t₀) (U E₁K)) ∉ W₂ := ht₀_inf.2
      intro hmem
      have h3' : φK₀ (translateAut a₁ b₁ (-t₀) (U E₁K)) ∈ W₂.comap (galActCurve A₂ B₂ σ).toRingHom := hmem
      rw [hW₂_gal σ] at h3'
      exact h2' h3'
  let ψK : M₁ →ₐ[K] M₂ := φK₀.comp (translateAut a₁ b₁ (-t₀)).toAlgHom
  have hψK_U_not_W₂ : ψK (U E₁K) ∉ W₂ := ht₀_inf.2
  have hψK_gal (σ : K ≃ₐ[ℚ] K) (z : M₁) :
      galActCurve A₂ B₂ σ (ψK z) = ψK (galActCurve A₁ B₁ σ z) := by
    change galActCurve A₂ B₂ σ (φK₀ (translateAut a₁ b₁ (-t₀) z)) =
      φK₀ (translateAut a₁ b₁ (-t₀) (galActCurve A₁ B₁ σ z))
    rw [hφK₀_gal, hgal_trans, map_neg, ht₀_gal σ]
  let A₁R := E₁K.CoordinateRing
  let A₂R := E₂K.CoordinateRing
  have hA₁_ded : IsDedekindDomain A₁R := coordRing_isDedekindDomain
  have hA₂_ded : IsDedekindDomain A₂R := coordRing_isDedekindDomain
  let _ : Algebra M₁ M₂ := ψK.toRingHom.toAlgebra
  let _ : Algebra A₁R M₂ := (ψK.toRingHom.comp (algebraMap A₁R M₁)).toAlgebra
  have htower : IsScalarTower A₁R M₁ M₂ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have htowerK : IsScalarTower K M₁ M₂ :=
    IsScalarTower.of_algebraMap_eq (fun c => (ψK.commutes c).symm)
  have hψK_U_tr : Transcendental K (ψK (U E₁K)) := fun ha =>
    trU E₁K ((isAlgebraic_algHom_iff ψK ψK.injective).mp ha)
  have hfin_M : FiniteDimensional M₁ M₂ := by
    have hU₂_alg : IsAlgebraic M₁ (U E₂K) := by
      have h1 := hdim₂ (ψK (U E₁K)) hψK_U_tr (U E₂K)
      obtain ⟨p, hp0, hpe⟩ := h1
      have hmem_ran : ∀ w : K⟮ψK (U E₁K)⟯, (w : M₂) ∈ ψK.fieldRange := fun w => by
        have hle : K⟮ψK (U E₁K)⟯ ≤ ψK.fieldRange :=
          IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact ⟨U E₁K, rfl⟩)
        exact hle w.property
      let f_sub : K⟮ψK (U E₁K)⟯ →ₐ[K] M₁ :=
        { toFun := fun w => (hmem_ran w).choose
          map_one' := ψK.injective (by rw [(hmem_ran 1).choose_spec, map_one]; rfl)
          map_mul' := fun u v => ψK.injective (by
            rw [(hmem_ran (u * v)).choose_spec, map_mul, (hmem_ran u).choose_spec,
              (hmem_ran v).choose_spec]; rfl)
          map_zero' := ψK.injective (by rw [(hmem_ran 0).choose_spec, map_zero]; rfl)
          map_add' := fun u v => ψK.injective (by
            rw [(hmem_ran (u + v)).choose_spec, map_add, (hmem_ran u).choose_spec,
              (hmem_ran v).choose_spec]; rfl)
          commutes' := fun c => ψK.injective (by
            rw [(hmem_ran (algebraMap K _ c)).choose_spec]
            exact (ψK.commutes c).symm) }
      refine ⟨p.map f_sub.toRingHom, ?_, ?_⟩
      · intro h0
        exact hp0 (Polynomial.map_injective _ f_sub.injective (h0.trans (Polynomial.map_zero _).symm))
      · have hcomp : (algebraMap M₁ M₂).comp f_sub.toRingHom = algebraMap K⟮ψK (U E₁K)⟯ M₂ := by
          apply RingHom.ext
          intro w
          exact (hmem_ran w).choose_spec
        rw [aeval_def, Polynomial.eval₂_map, hcomp]
        exact hpe
    have hV₂_alg : IsAlgebraic M₁ (V E₂K) := by
      have hsq : IsAlgebraic M₁ (V E₂K ^ 2) := by
        rw [shortCurve_V_sq a₂ b₂]
        have ha₂_eq : algebraMap K M₂ a₂ = algebraMap M₁ M₂ (algebraMap K M₁ a₂) :=
          IsScalarTower.algebraMap_apply K M₁ M₂ a₂
        have hb₂_eq : algebraMap K M₂ b₂ = algebraMap M₁ M₂ (algebraMap K M₁ b₂) :=
          IsScalarTower.algebraMap_apply K M₁ M₂ b₂
        rw [ha₂_eq, hb₂_eq]
        exact ((hU₂_alg.pow 3).add ((isAlgebraic_algebraMap (algebraMap K M₁ a₂)).mul hU₂_alg)).add
          (isAlgebraic_algebraMap (algebraMap K M₁ b₂))
      obtain ⟨p, hp0, hpe⟩ := hsq
      refine ⟨p.comp (X ^ 2), ?_, ?_⟩
      · intro h0
        have hdeg := congrArg Polynomial.natDegree h0
        rw [natDegree_comp, natDegree_X_pow, natDegree_zero] at hdeg
        have hpdeg : p.natDegree = 0 := by omega
        have hpc := eq_C_of_natDegree_eq_zero hpdeg
        rw [hpc, C_comp] at h0
        exact hp0 (hpc.trans h0)
      · rw [aeval_comp, map_pow, aeval_X]; exact hpe
    let L : IntermediateField M₁ M₂ := IntermediateField.adjoin M₁ ({U E₂K, V E₂K} : Set M₂)
    have hLfin : FiniteDimensional M₁ L := IntermediateField.finiteDimensional_adjoin (by
      rintro _ (rfl | rfl)
      · exact hU₂_alg.isIntegral
      · exact hV₂_alg.isIntegral)
    have hLtop : L = ⊤ := by
      apply top_unique
      intro z _
      obtain ⟨p, q0, d, _, rfl⟩ := represent E₂K z
      have hpoly (r : K[X]) : aeval (U E₂K) r ∈ L := by
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ h₁ h₂ => simp only [map_add]; exact L.add_mem h₁ h₂
        | monomial n c =>
          simp only [aeval_monomial]
          have hc : algebraMap K M₂ c ∈ L := by
            rw [IsScalarTower.algebraMap_apply K M₁ M₂]
            exact L.algebraMap_mem _
          exact L.mul_mem hc (L.pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)) n)
      exact L.div_mem (L.add_mem (hpoly p)
        (L.mul_mem (hpoly q0) (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl))))
        (hpoly d)
    rw [hLtop] at hLfin
    exact FiniteDimensional.of_surjective IntermediateField.topEquiv.toLinearMap
      IntermediateField.topEquiv.surjective
  have hM₁_cz : CharZero M₁ := charZero_of_injective_algebraMap (algebraMap K M₁).injective
  have hsep : Algebra.IsSeparable M₁ M₂ := Algebra.IsSeparable.of_integral M₁ M₂
  let S := integralClosure A₁R M₂
  have hS_ded : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain A₁R M₁ M₂ S
  have hS_fin : Module.Finite A₁R S := IsIntegralClosure.finite A₁R M₁ M₂ S
  have hS_frac : IsFractionRing S M₂ := IsIntegralClosure.isFractionRing_of_finite_extension A₁R M₁ M₂ S
  have hM₂_tf : Module.IsTorsionFree A₁R M₂ :=
    { isSMulRegular := fun r hr x₁ x₂ h => by
        have hr0 : r ≠ 0 := hr.ne_zero
        have hinj : Function.Injective (algebraMap A₁R M₂) :=
          ψK.injective.comp (IsFractionRing.injective A₁R M₁)
        have halg0 : algebraMap A₁R M₂ r ≠ 0 := (map_ne_zero_iff (algebraMap A₁R M₂) hinj).mpr hr0
        exact mul_left_cancel₀ halg0 h }
  have hS_tf : Module.IsTorsionFree A₁R S :=
    Function.Injective.moduleIsTorsionFree (R := A₁R) Subtype.val Subtype.val_injective (fun _ _ => rfl)
  have hA₂_sub_S : ∀ a : A₂R, algebraMap A₂R M₂ a ∈ S := by
    intro a
    have hreg : regular K (U E₂K) (algebraMap A₂R M₂ a) :=
      (coordRing_range_iff_regular (a := a₂) (b := b₂) (algebraMap A₂R M₂ a)).mp ⟨a, rfl⟩
    have hreg1 : regular K (ψK (U E₁K)) (algebraMap A₂R M₂ a) := by
      intro W hWK hWψ
      apply hreg W hWK
      by_contra hU₂_not
      have hW_inf : (cubicModel E₂K).overInfinity W := ⟨hWK, hU₂_not⟩
      have hWeq : W = W₂ := overInfinity_eq (cubicModel E₂K) hW_inf hW₂_inf
      exact hψK_U_not_W₂ (hWeq ▸ hWψ)
    have hint_chart : IsIntegral (chart K (ψK (U E₁K))) (algebraMap A₂R M₂ a) :=
      (regular_iff K (ψK (U E₁K)) (algebraMap A₂R M₂ a)).mp hreg1
    obtain ⟨p, hp_mon, hpe⟩ := hint_chart
    have hchart_mem : ∀ w : chart K (ψK (U E₁K)), ∃ r : A₁R, algebraMap A₁R M₂ r = (w : M₂) := by
      rintro ⟨w, hw⟩
      unfold chart at hw
      induction hw using Subring.closure_induction with
      | mem y hy =>
        rcases Set.mem_insert_iff.mp hy with rfl | ⟨c, rfl⟩
        · exact ⟨algebraMap K[X] A₁R X, rfl⟩
        · refine ⟨algebraMap K A₁R c, ?_⟩
          change ψK (algebraMap A₁R M₁ (algebraMap K A₁R c)) = algebraMap K M₂ c
          rw [← IsScalarTower.algebraMap_apply K A₁R M₁, ψK.commutes]
      | zero => exact ⟨0, map_zero _⟩
      | one => exact ⟨1, map_one _⟩
      | add y₁ y₂ _ _ h₁ h₂ =>
        obtain ⟨r₁, hr₁⟩ := h₁
        obtain ⟨r₂, hr₂⟩ := h₂
        exact ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂]⟩
      | neg y _ h₁ =>
        obtain ⟨r₁, hr₁⟩ := h₁
        exact ⟨-r₁, by rw [map_neg, hr₁]⟩
      | mul y₁ y₂ _ _ h₁ h₂ =>
        obtain ⟨r₁, hr₁⟩ := h₁
        obtain ⟨r₂, hr₂⟩ := h₂
        exact ⟨r₁ * r₂, by rw [map_mul, hr₁, hr₂]⟩
    let qA : A₁R[X] := ∑ n ∈ p.support, Polynomial.monomial n (hchart_mem (p.coeff n)).choose
    have hq_map : qA.map (algebraMap A₁R M₂) = p.map (algebraMap (chart K (ψK (U E₁K))) M₂) := by
      ext n
      dsimp only [qA]
      rw [Polynomial.map_sum, Polynomial.coeff_map]
      have hsum := map_sum (Polynomial.lcoeff M₂ n)
        (fun m => (Polynomial.monomial m (hchart_mem (p.coeff m)).choose).map (algebraMap A₁R M₂))
        p.support
      change Polynomial.lcoeff M₂ n _ = _
      rw [hsum]
      simp only [Polynomial.lcoeff_apply, Polynomial.map_monomial, Polynomial.coeff_monomial,
        Finsupp.single_apply]
      by_cases hn : n ∈ p.support
      · rw [Finset.sum_eq_single n (fun b _ hbn => by simp [hbn]) (fun h => (h hn).elim)]
        simp only [↓reduceIte]
        exact (hchart_mem (p.coeff n)).choose_spec
      · rw [Finset.sum_eq_zero (fun b hb => by
          have hbn : b ≠ n := fun h => hn (h ▸ hb)
          simp [hbn]), Polynomial.notMem_support_iff.mp hn, map_zero]
    refine ⟨qA, ?_, ?_⟩
    · have hinj : Function.Injective (algebraMap A₁R M₂) := by
        change Function.Injective (ψK.toRingHom.comp (algebraMap A₁R M₁))
        exact ψK.injective.comp (IsFractionRing.injective A₁R M₁)
      rw [Polynomial.Monic, Polynomial.leadingCoeff, ← hinj.eq_iff, map_one,
        ← Polynomial.coeff_map, hq_map]
      have hdeg : qA.natDegree = p.natDegree := by
        rw [← Polynomial.natDegree_map_eq_of_injective hinj, hq_map,
          Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
      rw [hdeg, Polynomial.coeff_map,
        show p.coeff p.natDegree = 1 from hp_mon.leadingCoeff, map_one]
    · rw [Polynomial.eval₂_eq_eval_map, hq_map, ← Polynomial.eval₂_eq_eval_map]
      exact hpe
  let embA₂S : A₂R →+* S :=
    { toFun := fun a => ⟨algebraMap A₂R M₂ a, hA₂_sub_S a⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  have hembA₂S_compat : (algebraMap S M₂).comp embA₂S = algebraMap A₂R M₂ := rfl
  have hembA₂S_inj : Function.Injective embA₂S := fun x y h =>
    IsFractionRing.injective A₂R M₂ (congrArg Subtype.val h)
  have hgalS_mem (σ : K ≃ₐ[ℚ] K) (s : S) : galActCurve A₂ B₂ σ (s : M₂) ∈ S := by
    obtain ⟨p, hp_mon, hpe⟩ := s.property
    let qA : A₁R[X] := p.map (galCoordCurve A₁ B₁ σ).toRingHom
    refine ⟨qA, hp_mon.map _, ?_⟩
    have hcomp : (algebraMap A₁R M₂).comp (galCoordCurve A₁ B₁ σ).toRingHom =
        (galActCurve A₂ B₂ σ).toRingHom.comp (algebraMap A₁R M₂) := by
      apply RingHom.ext
      intro r
      change ψK (algebraMap A₁R M₁ (galCoordCurve A₁ B₁ σ r)) =
        galActCurve A₂ B₂ σ (ψK (algebraMap A₁R M₁ r))
      rw [← galActCurve_algebraMap_coord A₁ B₁ σ r, hψK_gal]
    rw [Polynomial.eval₂_map, hcomp]
    change eval₂ ((galActCurve A₂ B₂ σ).toRingHom.comp (algebraMap A₁R M₂))
      ((galActCurve A₂ B₂ σ).toRingHom (s : M₂)) p = 0
    rw [← Polynomial.hom_eval₂, hpe, map_zero]
  let galS (σ : K ≃ₐ[ℚ] K) : S ≃+* S :=
    { toFun := fun s => ⟨galActCurve A₂ B₂ σ s, hgalS_mem σ s⟩
      invFun := fun s => ⟨galActCurve A₂ B₂ σ.symm s, hgalS_mem σ.symm s⟩
      left_inv := fun s => Subtype.ext (by
        change galActCurve A₂ B₂ σ.symm (galActCurve A₂ B₂ σ s) = s
        have hcomp : (galActCurve A₂ B₂ σ.symm).toRingHom.comp (galActCurve A₂ B₂ σ).toRingHom =
            RingHom.id M₂ := by
          apply ellFunc_ringHom_ext
          · intro c
            change galActCurve A₂ B₂ σ.symm (galActCurve A₂ B₂ σ (algebraMap K M₂ c)) =
              algebraMap K M₂ c
            rw [galActCurve_K, galActCurve_K, σ.symm_apply_apply]
          · change galActCurve A₂ B₂ σ.symm (galActCurve A₂ B₂ σ (U E₂K)) = U E₂K
            rw [galActCurve_U, galActCurve_U]
          · change galActCurve A₂ B₂ σ.symm (galActCurve A₂ B₂ σ (V E₂K)) = V E₂K
            rw [galActCurve_V, galActCurve_V]
        exact RingHom.congr_fun hcomp s)
      right_inv := fun s => Subtype.ext (by
        change galActCurve A₂ B₂ σ (galActCurve A₂ B₂ σ.symm s) = s
        have hcomp : (galActCurve A₂ B₂ σ).toRingHom.comp (galActCurve A₂ B₂ σ.symm).toRingHom =
            RingHom.id M₂ := by
          apply ellFunc_ringHom_ext
          · intro c
            change galActCurve A₂ B₂ σ (galActCurve A₂ B₂ σ.symm (algebraMap K M₂ c)) =
              algebraMap K M₂ c
            rw [galActCurve_K, galActCurve_K, σ.apply_symm_apply]
          · change galActCurve A₂ B₂ σ (galActCurve A₂ B₂ σ.symm (U E₂K)) = U E₂K
            rw [galActCurve_U, galActCurve_U]
          · change galActCurve A₂ B₂ σ (galActCurve A₂ B₂ σ.symm (V E₂K)) = V E₂K
            rw [galActCurve_V, galActCurve_V]
        exact RingHom.congr_fun hcomp s)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  have hgalS_A₁ (σ : K ≃ₐ[ℚ] K) (a : A₁R) :
      galS σ (algebraMap A₁R S a) = algebraMap A₁R S (galCoordCurve A₁ B₁ σ a) := by
    apply Subtype.ext
    change galActCurve A₂ B₂ σ (ψK (algebraMap A₁R M₁ a)) =
      ψK (algebraMap A₁R M₁ (galCoordCurve A₁ B₁ σ a))
    rw [hψK_gal, galActCurve_algebraMap_coord]
  have hgalS_A₂ (σ : K ≃ₐ[ℚ] K) (a : A₂R) :
      galS σ (embA₂S a) = embA₂S (galCoordCurve A₂ B₂ σ a) := by
    apply Subtype.ext
    change galActCurve A₂ B₂ σ (algebraMap A₂R M₂ a) =
      algebraMap A₂R M₂ (galCoordCurve A₂ B₂ σ a)
    rw [galActCurve_algebraMap_coord]
  let ptOfPrime (P : Ideal S) : E₂K.Point :=
    if h : P.IsPrime ∧ P ≠ ⊥ then
      have hq : (P.comap embA₂S).IsPrime := h.1.comap embA₂S
      have hq0 : P.comap embA₂S ≠ ⊥ := by
        intro hbot
        have h1 := ideal_comap_map_eq_self embA₂S hembA₂S_compat P h.1 h.2
        rw [hbot, Ideal.map_bot] at h1
        exact h.2 h1.symm
      (xyIdeal_of_nonzero_prime a₂ b₂ (P.comap embA₂S) hq hq0).choose
    else 0
  have hptOfPrime_spec (P : Ideal S) (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
      ∃ (x y : K) (hns : E₂K.Nonsingular x y),
        ptOfPrime P = .some x y hns ∧ P.comap embA₂S = CoordinateRing.XYIdeal E₂K x (C y) := by
    have hq0 : P.comap embA₂S ≠ ⊥ := by
      intro hbot
      have h1 := ideal_comap_map_eq_self embA₂S hembA₂S_compat P hP hP0
      rw [hbot, Ideal.map_bot] at h1
      exact hP0 h1.symm
    dsimp only [ptOfPrime]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hP, hP0⟩)]
    exact (xyIdeal_of_nonzero_prime a₂ b₂ (P.comap embA₂S) (hP.comap embA₂S) hq0).choose_spec.1
  have hptOfPrime_gal (σ : K ≃ₐ[ℚ] K) (P : Ideal S) (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
      ptOfPrime (P.map (galS σ).toRingHom) = pointMapAlg σ.toAlgHom A₂ B₂ (ptOfPrime P) := by
    obtain ⟨x, y, hns, hpt, hcom⟩ := hptOfPrime_spec P hP hP0
    have : P.IsPrime := hP
    have hP' : (P.map (galS σ).toRingHom).IsPrime := Ideal.map_isPrime_of_equiv (galS σ)
    have hP0' : P.map (galS σ).toRingHom ≠ ⊥ := by
      intro hbot
      exact hP0 ((Ideal.map_eq_bot_iff_of_injective (galS σ).injective).mp hbot)
    have hcom' : (P.map (galS σ).toRingHom).comap embA₂S =
        CoordinateRing.XYIdeal E₂K (σ x) (C (σ y)) := by
      rw [← galCoordCurve_XYIdeal A₂ B₂ σ x y, ← hcom]
      have hsurjA : Function.Surjective (galCoordCurve A₂ B₂ σ).toRingHom :=
        (galCoordCurve A₂ B₂ σ).surjective
      have hsurjS : Function.Surjective (galS σ).toRingHom := (galS σ).surjective
      ext z
      rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ hsurjS,
        Ideal.mem_map_iff_of_surjective _ hsurjA]
      constructor
      · rintro ⟨w, hwP, hweq⟩
        refine ⟨(galCoordCurve A₂ B₂ σ).symm z, ?_, (galCoordCurve A₂ B₂ σ).apply_symm_apply z⟩
        change embA₂S ((galCoordCurve A₂ B₂ σ).symm z) ∈ P
        have h1' : galS σ (embA₂S ((galCoordCurve A₂ B₂ σ).symm z)) = galS σ w := by
          rw [hgalS_A₂, (galCoordCurve A₂ B₂ σ).apply_symm_apply, ← hweq]; rfl
        exact (galS σ).injective h1' ▸ hwP
      · rintro ⟨a, haP, rfl⟩
        exact ⟨embA₂S a, haP, hgalS_A₂ σ a⟩
    have hq0' : (P.map (galS σ).toRingHom).comap embA₂S ≠ ⊥ := by
      intro hbot
      have h1 := ideal_comap_map_eq_self embA₂S hembA₂S_compat _ hP' hP0'
      rw [hbot, Ideal.map_bot] at h1
      exact hP0' h1.symm
    have huniq := (xyIdeal_of_nonzero_prime a₂ b₂ ((P.map (galS σ).toRingHom).comap embA₂S)
      (hP'.comap embA₂S) hq0').choose_spec.2
    rw [hpt, pointMapAlg_some]
    have hpt1 : ptOfPrime (P.map (galS σ).toRingHom) =
        (xyIdeal_of_nonzero_prime a₂ b₂ ((P.map (galS σ).toRingHom).comap embA₂S)
          (hP'.comap embA₂S) hq0').choose := by
      dsimp only [ptOfPrime]
      rw [dite_eq_left_of_eq_true (eq_true ⟨hP', hP0'⟩)]
    rw [hpt1]
    exact (huniq _ ⟨σ x, σ y, _, rfl, hcom'⟩).symm
  let mIdeal (x y : ℚ) : Ideal A₁R :=
    CoordinateRing.XYIdeal E₁K (algebraMap ℚ K x) (C (algebraMap ℚ K y))
  have hmIdeal_ne_bot (x y : ℚ) (hns : E₁.Nonsingular x y) : mIdeal x y ≠ ⊥ := by
    intro hbot
    have hmem : CoordinateRing.XClass E₁K (algebraMap ℚ K x) ∈ mIdeal x y :=
      Ideal.subset_span (Set.mem_insert _ _)
    rw [hbot] at hmem
    exact CoordinateRing.XClass_ne_zero (W' := E₁K) (algebraMap ℚ K x) (Ideal.mem_bot.mp hmem)
  have hmIdeal_gal (σ : K ≃ₐ[ℚ] K) (x y : ℚ) :
      (mIdeal x y).map (galCoordCurve A₁ B₁ σ).toRingHom = mIdeal x y := by
    dsimp only [mIdeal]
    rw [galCoordCurve_XYIdeal, σ.commutes, σ.commutes]
  let facOf (x y : ℚ) : Multiset (Ideal S) :=
    UniqueFactorizationMonoid.normalizedFactors ((mIdeal x y).map (algebraMap A₁R S))
  have hfac_ne_bot (x y : ℚ) (hns : E₁.Nonsingular x y) :
      (mIdeal x y).map (algebraMap A₁R S) ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective (algebraMap A₁R S) := fun r₁ r₂ h =>
      IsFractionRing.injective A₁R M₁ (ψK.injective (congrArg Subtype.val h))
    exact hmIdeal_ne_bot x y hns ((Ideal.map_eq_bot_iff_of_injective hinj).mp hbot)
  have hfac_gal (σ : K ≃ₐ[ℚ] K) (x y : ℚ) (hns : E₁.Nonsingular x y) :
      (facOf x y).map (Ideal.map (galS σ).toRingHom) = facOf x y := by
    have hmap_eq : ((mIdeal x y).map (algebraMap A₁R S)).map (galS σ).toRingHom =
        (mIdeal x y).map (algebraMap A₁R S) := by
      rw [Ideal.map_map]
      have hcomp : (galS σ).toRingHom.comp (algebraMap A₁R S) =
          (algebraMap A₁R S).comp (galCoordCurve A₁ B₁ σ).toRingHom := by
        apply RingHom.ext; intro r; exact hgalS_A₁ σ r
      rw [hcomp, ← Ideal.map_map, hmIdeal_gal]
    have hrel : Multiset.Rel Associated ((facOf x y).map (Ideal.map (galS σ).toRingHom)) (facOf x y) := by
      apply UniqueFactorizationMonoid.factors_unique
      · intro P hP
        obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hP
        have hQmem := (Ideal.mem_normalizedFactors_iff (hfac_ne_bot x y hns)).mp hQ
        have : Q.IsPrime := hQmem.1
        have hQ0 : Q ≠ ⊥ := fun h0 => (UniqueFactorizationMonoid.zero_notMem_normalizedFactors _) (h0 ▸ hQ)
        have hP' : (Q.map (galS σ).toRingHom).IsPrime := Ideal.map_isPrime_of_equiv (galS σ)
        have hP0' : Q.map (galS σ).toRingHom ≠ ⊥ := fun h0 =>
          hQ0 ((Ideal.map_eq_bot_iff_of_injective (galS σ).injective).mp h0)
        exact Ideal.prime_of_isPrime hP0' hP' |>.irreducible
      · intro P hP
        exact UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
      · rw [associated_iff_eq]
        have hprod_map : ((facOf x y).map (Ideal.map (galS σ).toRingHom)).prod =
            (facOf x y).prod.map (galS σ).toRingHom := by
          clear hmap_eq
          induction facOf x y using Multiset.induction_on with
          | empty => simp [Ideal.one_eq_top, Ideal.map_top]
          | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih, Ideal.map_mul]
        rw [hprod_map, Ideal.prod_normalizedFactors_eq_self (hfac_ne_bot x y hns), hmap_eq]
    exact Multiset.rel_eq.mp (hrel.mono (fun _ _ _ _ h => associated_iff_eq.mp h))
  let sumK (x y : ℚ) : E₂K.Point := ((facOf x y).map ptOfPrime).sum
  have hsumK_gal (σ : K ≃ₐ[ℚ] K) (x y : ℚ) (hns : E₁.Nonsingular x y) :
      pointMapAlg σ.toAlgHom A₂ B₂ (sumK x y) = sumK x y := by
    dsimp only [sumK]
    rw [map_multiset_sum, Multiset.map_map]
    have hcongr : (facOf x y).map (⇑(pointMapAlg σ.toAlgHom A₂ B₂) ∘ ptOfPrime) =
        ((facOf x y).map (Ideal.map (galS σ).toRingHom)).map ptOfPrime := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro P hP
      have hP_pr := ((Ideal.mem_normalizedFactors_iff (hfac_ne_bot x y hns)).mp hP).1
      have hP0 : P ≠ ⊥ := fun h0 => (UniqueFactorizationMonoid.zero_notMem_normalizedFactors _) (h0 ▸ hP)
      exact (hptOfPrime_gal σ P hP_pr hP0).symm
    rw [hcongr, hfac_gal σ x y hns]
  have hsumK_rat (x y : ℚ) (hns : E₁.Nonsingular x y) :
      ∃ T : E₂.Point, pointMap (algebraMap ℚ K) A₂ B₂ T = sumK x y := by
    cases hS : sumK x y with
    | zero => exact ⟨0, rfl⟩
    | some u v hns' =>
      have hfix (σ : K ≃ₐ[ℚ] K) : σ u = u ∧ σ v = v := by
        have h1' := hsumK_gal σ x y hns
        rw [hS, pointMapAlg_some, WeierstrassCurve.Affine.Point.some.injEq] at h1'
        exact h1'
      obtain ⟨uQ, huQ⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed u).mpr (fun σ => (hfix σ).1)
      obtain ⟨vQ, hvQ⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed v).mpr (fun σ => (hfix σ).2)
      have heqQ : vQ ^ 2 = uQ ^ 3 + A₂ * uQ + B₂ := by
        apply (algebraMap ℚ K).injective
        simp only [map_pow, map_add, map_mul, huQ, hvQ]
        exact (shortCurve_nonsingular_iff u v).mp hns'
      refine ⟨.some uQ vQ ((shortCurve_nonsingular_iff uQ vQ).mpr heqQ), ?_⟩
      rw [pointMap_some]
      exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨huQ, hvQ⟩
  let d : ℕ := Module.finrank A₁R S
  have hd_pos : 0 < d := by
    dsimp only [d]
    rw [← IsFractionRing.finrank_eq A₁R M₁ S M₂]
    exact Module.finrank_pos
  have hsumK_eq_implies (x₁ y₁ x₂ y₂ : ℚ) (h₁ : E₁.Nonsingular x₁ y₁) (h₂ : E₁.Nonsingular x₂ y₂)
      (heq : sumK x₁ y₁ = sumK x₂ y₂) :
      d • (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ : E₁.Point) =
        d • (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ : E₁.Point) := by
    have hclass_sum (x y : ℚ) (hns : E₁.Nonsingular x y) :
        ∃ U : (FractionalIdeal A₂R⁰ M₂)ˣ,
          (U : FractionalIdeal A₂R⁰ M₂) = ↑((facOf x y).map (Ideal.comap embA₂S)).prod ∧
          Point.toClass (W := E₂K) (sumK x y) = Additive.ofMul (ClassGroup.mk M₂ U) := by
      have haux : ∀ (s : Multiset (Ideal S)), (∀ P ∈ s, P.IsPrime ∧ P ≠ ⊥) →
          ∃ U : (FractionalIdeal A₂R⁰ M₂)ˣ,
            (U : FractionalIdeal A₂R⁰ M₂) = ↑(s.map (Ideal.comap embA₂S)).prod ∧
            Point.toClass (W := E₂K) (s.map ptOfPrime).sum = Additive.ofMul (ClassGroup.mk M₂ U) := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty =>
          refine ⟨1, ?_, by simp⟩
          simp [Ideal.one_eq_top]
        | cons P s ih =>
          have hP := hs P (Multiset.mem_cons_self P s)
          obtain ⟨U₀, hU₀_val, hU₀_cl⟩ := ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))
          obtain ⟨px, py, hpns, hpt, hcom⟩ := hptOfPrime_spec P hP.1 hP.2
          let UP : (FractionalIdeal A₂R⁰ M₂)ˣ := CoordinateRing.XYIdeal' (W := E₂K) hpns
          refine ⟨UP * U₀, ?_, ?_⟩
          · rw [Units.val_mul, CoordinateRing.XYIdeal'_eq, hU₀_val, ← hcom,
              Multiset.map_cons, Multiset.prod_cons, FractionalIdeal.coeIdeal_mul]
          · rw [Multiset.map_cons, Multiset.sum_cons, map_add, hpt, Point.toClass_some, hU₀_cl,
              map_mul]
            rfl
      exact haux (facOf x y) (fun P hP =>
        ⟨((Ideal.mem_normalizedFactors_iff (hfac_ne_bot x y hns)).mp hP).1,
         fun h0 => (UniqueFactorizationMonoid.zero_notMem_normalizedFactors _) (h0 ▸ hP)⟩)
    obtain ⟨U₁, hU₁_val, hU₁_cl⟩ := hclass_sum x₁ y₁ h₁
    obtain ⟨U₂, hU₂_val, hU₂_cl⟩ := hclass_sum x₂ y₂ h₂
    have hcl_eq : ClassGroup.mk M₂ U₁ = ClassGroup.mk M₂ U₂ := by
      have h1' := congrArg (Point.toClass (W := E₂K)) heq
      rw [hU₁_cl, hU₂_cl] at h1'
      exact Additive.ofMul.injective h1'
    obtain ⟨rx, ry, hrx0, hry0, hI_eq⟩ := (ClassGroup.mk_eq_mk_of_coe_ideal hU₁_val hU₂_val).mp hcl_eq
    have hmap_fac (x y : ℚ) (hns : E₁.Nonsingular x y) :
        ((facOf x y).map (Ideal.comap embA₂S)).prod.map embA₂S =
          (mIdeal x y).map (algebraMap A₁R S) := by
      have h1' : ∀ (s : Multiset (Ideal S)), (∀ P ∈ s, P.IsPrime ∧ P ≠ ⊥) →
          (s.map (Ideal.comap embA₂S)).prod.map embA₂S = s.prod := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp [Ideal.one_eq_top, Ideal.map_top]
        | cons P s ih =>
          have hP := hs P (Multiset.mem_cons_self P s)
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, Ideal.map_mul,
            ideal_comap_map_eq_self embA₂S hembA₂S_compat P hP.1 hP.2,
            ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))]
      rw [h1' (facOf x y) (fun P hP =>
        ⟨((Ideal.mem_normalizedFactors_iff (hfac_ne_bot x y hns)).mp hP).1,
         fun h0 => (UniqueFactorizationMonoid.zero_notMem_normalizedFactors _) (h0 ▸ hP)⟩)]
      exact Ideal.prod_normalizedFactors_eq_self (hfac_ne_bot x y hns)
    have hS_eq := congrArg (Ideal.map embA₂S) hI_eq
    rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton, hmap_fac x₁ y₁ h₁, hmap_fac x₂ y₂ h₂] at hS_eq
    have hRN := congrArg (Ideal.relNorm A₁R) hS_eq
    rw [map_mul, map_mul, Ideal.relNorm_singleton, Ideal.relNorm_singleton,
      Ideal.relNorm_algebraMap S, Ideal.relNorm_algebraMap S] at hRN
    have hnx0 : Algebra.intNorm A₁R S (embA₂S rx) ≠ 0 := by
      intro h0
      have hbot : Ideal.relNorm A₁R (Ideal.span {embA₂S rx}) = ⊥ := by
        rw [Ideal.relNorm_singleton, h0, Ideal.span_singleton_eq_bot]
      have hsp0 : Ideal.span ({embA₂S rx} : Set S) = ⊥ := Ideal.relNorm_eq_bot_iff.mp hbot
      exact hrx0 (hembA₂S_inj ((Ideal.span_singleton_eq_bot.mp hsp0).trans (map_zero _).symm))
    have hny0 : Algebra.intNorm A₁R S (embA₂S ry) ≠ 0 := by
      intro h0
      have hbot : Ideal.relNorm A₁R (Ideal.span {embA₂S ry}) = ⊥ := by
        rw [Ideal.relNorm_singleton, h0, Ideal.span_singleton_eq_bot]
      have hsp0 : Ideal.span ({embA₂S ry} : Set S) = ⊥ := Ideal.relNorm_eq_bot_iff.mp hbot
      exact hry0 (hembA₂S_inj ((Ideal.span_singleton_eq_bot.mp hsp0).trans (map_zero _).symm))
    have hns₁K : E₁K.Nonsingular (algebraMap ℚ K x₁) (algebraMap ℚ K y₁) :=
      (shortCurve_nonsingular_iff _ _).mpr (by
        have h := (shortCurve_nonsingular_iff x₁ y₁).mp h₁
        simpa only [map_pow, map_add, map_mul] using congrArg (algebraMap ℚ K) h)
    have hns₂K : E₁K.Nonsingular (algebraMap ℚ K x₂) (algebraMap ℚ K y₂) :=
      (shortCurve_nonsingular_iff _ _).mpr (by
        have h := (shortCurve_nonsingular_iff x₂ y₂).mp h₂
        simpa only [map_pow, map_add, map_mul] using congrArg (algebraMap ℚ K) h)
    have hV₁ : (((CoordinateRing.XYIdeal' (W := E₁K) hns₁K) ^ d : (FractionalIdeal A₁R⁰ M₁)ˣ) :
        FractionalIdeal A₁R⁰ M₁) = ↑((mIdeal x₁ y₁) ^ d) := by
      rw [Units.val_pow_eq_pow_val, CoordinateRing.XYIdeal'_eq, FractionalIdeal.coeIdeal_pow]
    have hV₂ : (((CoordinateRing.XYIdeal' (W := E₁K) hns₂K) ^ d : (FractionalIdeal A₁R⁰ M₁)ˣ) :
        FractionalIdeal A₁R⁰ M₁) = ↑((mIdeal x₂ y₂) ^ d) := by
      rw [Units.val_pow_eq_pow_val, CoordinateRing.XYIdeal'_eq, FractionalIdeal.coeIdeal_pow]
    have hcl₁ : ClassGroup.mk M₁ ((CoordinateRing.XYIdeal' (W := E₁K) hns₁K) ^ d) =
        ClassGroup.mk M₁ ((CoordinateRing.XYIdeal' (W := E₁K) hns₂K) ^ d) :=
      (ClassGroup.mk_eq_mk_of_coe_ideal hV₁ hV₂).mpr ⟨_, _, hnx0, hny0, hRN⟩
    have hptK_eq : d • (WeierstrassCurve.Affine.Point.some (algebraMap ℚ K x₁) (algebraMap ℚ K y₁) hns₁K : E₁K.Point) =
        d • (WeierstrassCurve.Affine.Point.some (algebraMap ℚ K x₂) (algebraMap ℚ K y₂) hns₂K : E₁K.Point) := by
      apply Point.toClass_injective
      have h1' : Point.toClass (W := E₁K) (.some (algebraMap ℚ K x₁) (algebraMap ℚ K y₁) hns₁K) =
          Additive.ofMul (ClassGroup.mk M₁ (CoordinateRing.XYIdeal' (W := E₁K) hns₁K)) :=
        Point.toClass_some hns₁K
      have h2' : Point.toClass (W := E₁K) (.some (algebraMap ℚ K x₂) (algebraMap ℚ K y₂) hns₂K) =
          Additive.ofMul (ClassGroup.mk M₁ (CoordinateRing.XYIdeal' (W := E₁K) hns₂K)) :=
        Point.toClass_some hns₂K
      rw [map_nsmul, map_nsmul, h1', h2', ← ofMul_pow, ← ofMul_pow, ← map_pow, ← map_pow, hcl₁]
    apply pointMap_injective (algebraMap ℚ K) A₁ B₁
    rw [map_nsmul, map_nsmul, pointMap_some, pointMap_some]
    exact hptK_eq
  let ψhat : E₁.Point → Option E₂.Point
    | .zero => none
    | .some x y h => some (hsumK_rat x y h).choose
  have hrange_fin : Finite (nsmulAddMonoidHom (α := E₁.Point) d).range := by
    let g : (nsmulAddMonoidHom (α := E₁.Point) d).range → Option E₂.Point := fun y =>
      ψhat (AddMonoidHom.mem_range.mp y.property).choose
    have hg_inj : Function.Injective g := by
      rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ h
      apply Subtype.ext
      dsimp only
      let P₁ := (AddMonoidHom.mem_range.mp hy₁).choose
      let P₂ := (AddMonoidHom.mem_range.mp hy₂).choose
      have hP₁ : d • P₁ = y₁ := (AddMonoidHom.mem_range.mp hy₁).choose_spec
      have hP₂ : d • P₂ = y₂ := (AddMonoidHom.mem_range.mp hy₂).choose_spec
      rw [← hP₁, ← hP₂]
      change ψhat P₁ = ψhat P₂ at h
      cases h1 : P₁ with
      | zero =>
        cases h2 : P₂ with
        | zero => rfl
        | some x₂ y₂ h₂ => rw [h1, h2] at h; simp [ψhat] at h
      | some x₁ y₁ h₁ =>
        cases h2 : P₂ with
        | zero => rw [h1, h2] at h; simp [ψhat] at h
        | some x₂ y₂ h₂ =>
          rw [h1, h2] at h
          simp only [ψhat, Option.some.injEq] at h
          have hs_eq : sumK x₁ y₁ = sumK x₂ y₂ := by
            rw [← (hsumK_rat x₁ y₁ h₁).choose_spec, ← (hsumK_rat x₂ y₂ h₂).choose_spec, h]
          exact hsumK_eq_implies x₁ y₁ x₂ y₂ h₁ h₂ hs_eq
    exact Finite.of_injective g hg_inj
  have hfg : Module.Finite ℤ E₁.Point := by
    convert Conjectures.CenterManuscripts.FieldMordellWeil ℚ (shortCurve A₁ B₁)
  have hquot_fin : Finite (E₁.Point ⧸ (nsmulAddMonoidHom (α := E₁.Point) d).range) :=
    (Conjectures.CenterManuscripts.MordellWeilIndex E₁.Point d hd_pos).1
  exact finite_of_finite_subgroup_and_quotient (nsmulAddMonoidHom (α := E₁.Point) d).range

lemma dvd_q_of_aeval_zero {l : Code} (h1 : absq l) {M : Type*} [Field M] [Algebra K M] [Algebra ℚ M]
    (v : Fin 2 → M) (hlz : MvPolynomial.aeval (R := ℚ) v (q l) = 0)
    (htr : ∃ k : Fin 2, Transcendental K (v k))
    (P : MvPolynomial (Fin 2) ℚ) (h0 : MvPolynomial.aeval (R := ℚ) v P = 0) :
    q l ∣ P := by
  by_contra hnd
  have hq_irred : Irreducible (q l) := irred_q_of_absq h1
  have hfin := Conjectures.CenterManuscripts.EliminationQuotient (q l) P hq_irred hnd
  obtain ⟨f₀, a₀, b₀, hf₀, he₀⟩ :=
    Conjectures.CenterManuscripts.EliminationIntegralWitness (q l) P hfin 0
  obtain ⟨f₁, a₁, b₁, hf₁, he₁⟩ :=
    Conjectures.CenterManuscripts.EliminationIntegralWitness (q l) P hfin 1
  have halg_v (i : Fin 2) (f : ℤ[X]) (a b : MvPolynomial (Fin 2) ℚ) (hf : f ≠ 0)
      (he : Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) f = a * q l + b * P) :
      IsAlgebraic K (v i) := by
    have h1' := congrArg (MvPolynomial.aeval (R := ℚ) v) he
    rw [map_add, map_mul, map_mul, hlz, h0, mul_zero, mul_zero, add_zero] at h1'
    have hcomm (r : ℤ[X]) : MvPolynomial.aeval (R := ℚ) v
        (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) r) =
        Polynomial.aeval (v i) (r.map (Int.castRingHom K)) := by
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ hr₁ hr₂ => simp only [Polynomial.map_add, map_add, hr₁, hr₂]
      | monomial n m =>
        simp only [Polynomial.map_monomial, aeval_monomial, map_mul, map_pow, MvPolynomial.aeval_X]
        congr 1
        exact RingHom.congr_fun
          (Subsingleton.elim ((MvPolynomial.aeval (R := ℚ) v).toRingHom.comp (algebraMap ℤ _))
            ((algebraMap K M).comp (Int.castRingHom K))) m
    refine ⟨f.map (Int.castRingHom K), ?_, ?_⟩
    · intro hm0
      exact hf (Polynomial.map_injective _ Int.cast_injective (hm0.trans (Polynomial.map_zero _).symm))
    · exact (hcomm f).symm.trans h1'
  obtain ⟨k, hk⟩ := htr
  fin_cases k
  · exact hk (halg_v 0 f₀ a₀ b₀ hf₀ he₀)
  · exact hk (halg_v 1 f₁ a₁ b₁ hf₁ he₁)

theorem finite_elliptic_of_finite_zeros {l : Code} (h1 : one l) (A B : ℚ)
    [(shortCurve A B).IsElliptic] (r₁ d₁ r₂ d₂ : Code)
    (hd₁ : ¬ q l ∣ q d₁) (hd₂ : ¬ q l ∣ q d₂)
    (hnc : ∀ x₀ : ℚ, ¬ q l ∣ q r₁ - MvPolynomial.C x₀ * q d₁)
    (hwe : q l ∣ q r₂ ^ 2 * q d₁ ^ 3 -
      (q r₁ ^ 3 + MvPolynomial.C A * q r₁ * q d₁ ^ 2 + MvPolynomial.C B * q d₁ ^ 3) * q d₂ ^ 2)
    (hZfin : (Z l).Finite) (hsmooth : ∃ u₀ ∈ Z l, ¬ bad l u₀) :
    Finite (shortCurve A B).toAffine.Point := by
  obtain ⟨data⟩ := exists_jacobian_data h1
  obtain ⟨u₀, hu₀, hnbad⟩ := hsmooth
  let _ : Field data.M := data.instField
  let _ : Algebra K data.M := data.instAlgK
  let _ : Algebra ℚ data.M := data.instAlgQ
  have hEJ_ell : (shortCurve data.A data.B).IsElliptic := data.isElliptic
  obtain ⟨birat⟩ := exists_birational_elliptic_of_smooth h1 data hu₀ hnbad
  have hEJ_fin : Finite (shortCurve data.A data.B).toAffine.Point := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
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
    exact infinite_zeros_of_elliptic_func_map data.A data.B hinf v0 v1 hv_zero hv_tr hZfin
  have hlz : MvPolynomial.aeval (R := ℚ) data.v (q l) = 0 :=
    (aeval_q_eq data.v l).trans data.aeval_zero
  have hd₁_ne : MvPolynomial.aeval (R := ℚ) data.v (q d₁) ≠ 0 := fun h0 =>
    hd₁ (dvd_q_of_aeval_zero h1.1 data.v hlz data.exists_trans (q d₁) h0)
  have hd₂_ne : MvPolynomial.aeval (R := ℚ) data.v (q d₂) ≠ 0 := fun h0 =>
    hd₂ (dvd_q_of_aeval_zero h1.1 data.v hlz data.exists_trans (q d₂) h0)
  have hmem_coords (c : Code) : MvPolynomial.aeval (R := ℚ) data.v (q c) ∈ coords data.v := by
    induction q c using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.aeval_C]; exact IntermediateField.algebraMap_mem _ r
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | mul_X p k h =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact mul_mem h (IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩)
  let xM : data.M := MvPolynomial.aeval (R := ℚ) data.v (q r₁) / MvPolynomial.aeval (R := ℚ) data.v (q d₁)
  let yM : data.M := MvPolynomial.aeval (R := ℚ) data.v (q r₂) / MvPolynomial.aeval (R := ℚ) data.v (q d₂)
  have hxM_mem : xM ∈ coords data.v := div_mem (hmem_coords r₁) (hmem_coords d₁)
  have hyM_mem : yM ∈ coords data.v := div_mem (hmem_coords r₂) (hmem_coords d₂)
  let xF : (shortCurve data.A data.B).toAffine.FunctionField := birat.symm ⟨xM, hxM_mem⟩
  let yF : (shortCurve data.A data.B).toAffine.FunctionField := birat.symm ⟨yM, hyM_mem⟩
  have hxy_eq : yF ^ 2 = xF ^ 3 + algebraMap ℚ _ A * xF + algebraMap ℚ _ B := by
    apply birat.injective
    apply Subtype.ext
    have hcoe (r : ℚ) : ((algebraMap ℚ (coords data.v) r : coords data.v) : data.M) =
        algebraMap ℚ data.M r := (IsScalarTower.algebraMap_apply ℚ (coords data.v) data.M r).symm
    simp only [xF, yF, map_pow, map_add, map_mul, AlgEquiv.commutes, birat.apply_symm_apply,
      IntermediateField.coe_pow, IntermediateField.coe_add, IntermediateField.coe_mul, hcoe]
    obtain ⟨w, hw⟩ := hwe
    have hev := congrArg (MvPolynomial.aeval (R := ℚ) data.v) hw
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, hlz, zero_mul] at hev
    dsimp only [xM, yM]
    field_simp [hd₁_ne, hd₂_ne]
    linear_combination hev
  have hxF_tr : Transcendental ℚ xF := by
    intro ha
    have haM : IsAlgebraic ℚ xM := by
      obtain ⟨p, hp0, hpe⟩ := ha
      refine ⟨p, hp0, ?_⟩
      have hval (r : ℚ[X]) : ((birat (aeval xF r) : coords data.v) : data.M) = aeval xM r := by
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ h₁ h₂ => simp only [map_add, IntermediateField.coe_add, h₁, h₂]
        | monomial n c =>
          simp only [aeval_monomial, map_mul, map_pow, AlgEquiv.commutes,
            IntermediateField.coe_mul, IntermediateField.coe_pow, xF, birat.apply_symm_apply]
          congr 1
          exact (IsScalarTower.algebraMap_apply ℚ (coords data.v) data.M c).symm
      rw [← hval, hpe, map_zero, IntermediateField.coe_zero]
    have haK : IsAlgebraic K xM := haM.tower_top K
    have hm := mem_algebraicClosure_iff.mpr haK
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K data.M)] at hm
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
    obtain ⟨x₀, hx₀⟩ := data.constants c (hc ▸ hxM_mem)
    have h0 : MvPolynomial.aeval (R := ℚ) data.v (q r₁ - MvPolynomial.C x₀ * q d₁) = 0 := by
      rw [map_sub, map_mul, MvPolynomial.aeval_C]
      have hQK : algebraMap ℚ data.M x₀ = algebraMap K data.M c := by
        rw [← hx₀]
        exact RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ data.M)
          ((algebraMap K data.M).comp (algebraMap ℚ K))) x₀
      rw [hQK, hc, sub_eq_zero]
      exact ((eq_div_iff hd₁_ne).mp rfl).symm
    exact hnc x₀ (dvd_q_of_aeval_zero h1.1 data.v hlz data.exists_trans _ h0)
  let φ : (shortCurve A B).toAffine.FunctionField →ₐ[ℚ]
      (shortCurve data.A data.B).toAffine.FunctionField :=
    shortCurveHom (E₁ := (shortCurve A B).toAffine) (E₂ := (shortCurve data.A data.B).toAffine)
      xF yF hxF_tr (shortCurve_eval₂_eq_zero A B hxy_eq)
  exact finite_of_algHom_elliptic φ hEJ_fin

end IsogenyFiniteness

end Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent

import Mathlib
import Conjectures.CenterManuscripts.ModelProjectionEquation.GenericBirational

/- SPDX-License-Identifier: Apache-2.0 -/

noncomputable section

namespace Conjectures.CenterManuscripts.ModelProjectionEquation

open MvPolynomial IntermediateField

private def polyMapMulEquiv {A B : Type*} [Semiring A] [Semiring B] (e : A ≃+* B) :
    Polynomial A ≃* Polynomial B where
  toFun := Polynomial.map e.toRingHom
  invFun := Polynomial.map e.symm.toRingHom
  left_inv p := by
    rw [Polynomial.map_map]
    have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id A := by ext x; simp
    rw [hid, Polynomial.map_id]
  right_inv p := by
    rw [Polynomial.map_map]
    have hid : e.toRingHom.comp e.symm.toRingHom = RingHom.id B := by ext x; simp
    rw [hid, Polynomial.map_id]
  map_mul' := fun _ _ => Polynomial.map_mul e.toRingHom

lemma irreducible_of_isPrimitive_of_map_ratFunc {E : Type*} [Field E]
    {p : Polynomial (Polynomial E)} (hp_prim : p.IsPrimitive)
    (hp_irr : Irreducible (p.map (algebraMap (Polynomial E) (RatFunc E)))) :
    Irreducible p := by
  let ι := algebraMap (Polynomial E) (RatFunc E)
  have hinj : Function.Injective ι := IsFractionRing.injective (Polynomial E) (RatFunc E)
  refine ⟨fun hu => hp_irr.not_isUnit (hu.map (Polynomial.mapRingHom ι)), ?_⟩
  intro a b hab
  have haux (u v : Polynomial (Polynomial E)) (huv : p = u * v)
      (hu : IsUnit (u.map ι)) : IsUnit u := by
    have hdeg0 : (u.map ι).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hu_deg : u.natDegree = 0 := by
      rwa [Polynomial.natDegree_map_eq_of_injective hinj] at hdeg0
    have hu_eq : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
    have hdvd : Polynomial.C (u.coeff 0) ∣ p := ⟨v, by rwa [← hu_eq]⟩
    have hc_unit : IsUnit (u.coeff 0) := hp_prim (u.coeff 0) hdvd
    rw [hu_eq]
    exact hc_unit.map Polynomial.C
  rcases hp_irr.isUnit_or_isUnit (by rw [hab, Polynomial.map_mul]) with ha | hb
  · exact Or.inl (haux a b hab ha)
  · exact Or.inr (haux b a (hab.trans (mul_comm a b)) hb)

lemma dvd_of_isPrimitive_of_map_dvd {E : Type*} [Field E]
    {p q : Polynomial (Polynomial E)} (hp_prim : p.IsPrimitive)
    (hd : p.map (algebraMap (Polynomial E) (RatFunc E)) ∣
      q.map (algebraMap (Polynomial E) (RatFunc E))) :
    p ∣ q := by
  classical
  let ι := algebraMap (Polynomial E) (RatFunc E)
  have hinj : Function.Injective ι := IsFractionRing.injective (Polynomial E) (RatFunc E)
  obtain ⟨r, hr⟩ := hd
  let rInt : Polynomial (Polynomial E) :=
    IsLocalization.integerNormalization (nonZeroDivisors (Polynomial E)) r
  obtain ⟨d, hd0, hdeq⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial E)) r
  change rInt.map ι = d • r at hdeq
  have hd_ne : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd0
  have heq : Polynomial.C d * q = p * rInt := by
    apply Polynomial.map_injective ι hinj
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hdeq,
      Algebra.smul_def, Polynomial.algebraMap_apply, hr]
    ring
  have hp_cont : p.content = 1 := hp_prim.content_eq_one
  have hcont := congrArg Polynomial.content heq
  rw [Polynomial.content_C_mul, Polynomial.content_mul, hp_cont, one_mul] at hcont
  have hd_dvd_cont : d ∣ rInt.content := by
    rw [← hcont]
    exact dvd_mul_of_dvd_left (associated_normalize d).dvd _
  have hd_dvd_r : Polynomial.C d ∣ rInt := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    exact dvd_trans hd_dvd_cont (Polynomial.content_dvd_coeff i)
  obtain ⟨r', hr'⟩ := hd_dvd_r
  refine ⟨r', ?_⟩
  rw [hr', mul_left_comm] at heq
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hd_ne) heq

lemma isPrimitive_map_field {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {p : Polynomial (Polynomial E₁)} (hp : p.IsPrimitive) :
    (p.map (Polynomial.mapRingHom (algebraMap E₁ E₂))).IsPrimitive := by
  classical
  let φ : Polynomial E₁ →+* Polynomial E₂ := Polynomial.mapRingHom (algebraMap E₁ E₂)
  let I : Ideal (Polynomial E₁) := Ideal.span (Set.range (fun i : p.support => p.coeff i.1))
  have h1_mem : (1 : Polynomial E₁) ∈ I := by
    let d : Polynomial E₁ := Submodule.IsPrincipal.generator I
    have hI_eq : I = Ideal.span {d} := (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hd_dvd : Polynomial.C d ∣ p := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      by_cases hi : i ∈ p.support
      · have hmem : p.coeff i ∈ I := Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩
        rw [hI_eq, Ideal.mem_span_singleton] at hmem
        exact hmem
      · rw [Polynomial.notMem_support_iff.mp hi]
        exact dvd_zero d
    have hdu : IsUnit d := hp d hd_dvd
    rw [hI_eq]
    exact Ideal.mem_span_singleton.mpr hdu.dvd
  rw [Submodule.mem_span_range_iff_exists_fun] at h1_mem
  obtain ⟨h, hh⟩ := h1_mem
  have h1_E2 : ∑ i : p.support, φ (h i) * (p.map φ).coeff i.1 = 1 := by
    have hmap := congrArg φ hh
    rw [map_sum, map_one] at hmap
    rw [← hmap]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, map_mul, Polynomial.coeff_map]
  intro r hr
  have hr_coeff (i : ℕ) : r ∣ (p.map φ).coeff i := by
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    exact hr i
  have hr_dvd_1 : r ∣ 1 := by
    rw [← h1_E2]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hr_coeff i.1) _
  exact isUnit_of_dvd_one hr_dvd_1

lemma bv_map_comm {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (p : Polynomial (Polynomial E₁)) :
    MvPolynomial.map (algebraMap E₁ E₂) (Polynomial.Bivariate.equivMvPolynomial E₁ p) =
      Polynomial.Bivariate.equivMvPolynomial E₂
        (p.map (Polynomial.mapRingHom (algebraMap E₁ E₂))) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, map_add, Polynomial.map_add, map_add, ha, hb]
  | monomial k a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add (Polynomial.monomial k), map_add, map_add, Polynomial.map_add, map_add, ha, hb]
    | monomial j r =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        Polynomial.coe_mapRingHom,
        Polynomial.Bivariate.equivMvPolynomial_C_C,
        Polynomial.Bivariate.equivMvPolynomial_C_X,
        Polynomial.Bivariate.equivMvPolynomial_X,
        MvPolynomial.map_C, MvPolynomial.map_X]

lemma mem_adjoin_pair_iff_exists_div {E M : Type*} [Field E] [Field M] [Algebra E M]
    (y z a : M) :
    a ∈ E⟮y, z⟯ ↔ ∃ N Q : MvPolynomial (Fin 2) E,
      aeval ![y, z] Q ≠ 0 ∧ a = aeval ![y, z] N / aeval ![y, z] Q := by
  constructor
  · intro ha
    let carrierSet : Set M :=
      {x : M | ∃ N Q : MvPolynomial (Fin 2) E,
        aeval ![y, z] Q ≠ 0 ∧ x = aeval ![y, z] N / aeval ![y, z] Q}
    have hmul : ∀ {x₁ x₂ : M}, x₁ ∈ carrierSet → x₂ ∈ carrierSet → x₁ * x₂ ∈ carrierSet := by
      rintro _ _ ⟨N₁, Q₁, hQ₁, rfl⟩ ⟨N₂, Q₂, hQ₂, rfl⟩
      refine ⟨N₁ * N₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂, ?_⟩
      rw [map_mul, map_mul, div_mul_div_comm]
    have hone : (1 : M) ∈ carrierSet := ⟨1, 1, by simp, by simp⟩
    have hadd : ∀ {x₁ x₂ : M}, x₁ ∈ carrierSet → x₂ ∈ carrierSet → x₁ + x₂ ∈ carrierSet := by
      rintro _ _ ⟨N₁, Q₁, hQ₁, rfl⟩ ⟨N₂, Q₂, hQ₂, rfl⟩
      refine ⟨N₁ * Q₂ + N₂ * Q₁, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂, ?_⟩
      rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hQ₁ hQ₂]
      ring
    have hzero : (0 : M) ∈ carrierSet := ⟨0, 1, by simp, by simp⟩
    have hneg : ∀ {x : M}, x ∈ carrierSet → -x ∈ carrierSet := by
      rintro _ ⟨N, Q, hQ, rfl⟩
      refine ⟨-N, Q, hQ, ?_⟩
      rw [map_neg, neg_div]
    have hinv : ∀ x : M, x ∈ carrierSet → x⁻¹ ∈ carrierSet := by
      rintro x ⟨N, Q, hQ, rfl⟩
      by_cases hN : aeval ![y, z] N = 0
      · refine ⟨0, 1, by simp, ?_⟩
        simp [hN]
      · refine ⟨Q, N, hN, ?_⟩
        rw [inv_div]
    let S : Subfield M :=
      ⟨⟨⟨⟨⟨carrierSet, hmul⟩, hone⟩, hadd, hzero⟩, hneg⟩, hinv⟩
    let Ksub : IntermediateField E M :=
      { S with
        algebraMap_mem' := fun c => ⟨C c, 1, by simp, by simp⟩ }
    have hle : E⟮y, z⟯ ≤ Ksub := by
      rw [IntermediateField.adjoin_le_iff]
      intro t ht
      rcases ht with rfl | rfl
      · exact ⟨X 0, 1, by simp, by simp⟩
      · exact ⟨X 1, 1, by simp, by simp⟩
    exact hle ha
  · rintro ⟨N, Q, _, rfl⟩
    have hmem (P : MvPolynomial (Fin 2) E) : aeval ![y, z] P ∈ E⟮y, z⟯ := by
      induction P using MvPolynomial.induction_on with
      | C c =>
        rw [aeval_C]
        exact IntermediateField.algebraMap_mem _ c
      | add p q hp hq =>
        rw [map_add]
        exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, aeval_X]
        refine mul_mem hp ?_
        fin_cases i
        · exact subset_adjoin E ({y, z} : Set M) (by simp)
        · exact subset_adjoin E ({y, z} : Set M) (by simp)
    exact div_mem (hmem N) (hmem Q)

namespace CurveData

variable (cd : CurveData)

private lemma generic_eq_irred_L (pPrim : Polynomial (Polynomial cd.F))
    (hpPrim_prim : pPrim.IsPrimitive) (hpPrim_deg : pPrim.natDegree = cd.n)
    (hgF_eval : letI := planeCoord_isPrime cd.fF_irred
      aeval ![cd.genY, cd.genZ] (Polynomial.Bivariate.equivMvPolynomial cd.F pPrim) = 0) :
    Irreducible (MvPolynomial.map (algebraMap cd.F cd.L)
      (Polynomial.Bivariate.equivMvPolynomial cd.F pPrim)) := by
  have := planeCoord_isPrime cd.fF_irred
  have := planeCoord_isPrime cd.fL_irred
  obtain ⟨hZL_int, hmpL_deg⟩ := cd.genYZ_minpoly_deg_L
  let gF : MvPolynomial (Fin 2) cd.F := Polynomial.Bivariate.equivMvPolynomial cd.F pPrim
  let pPrimL : Polynomial (Polynomial cd.L) :=
    pPrim.map (Polynomial.mapRingHom (algebraMap cd.F cd.L))
  have hpPrimL_prim : pPrimL.IsPrimitive := isPrimitive_map_field hpPrim_prim
  have hgL_eq : MvPolynomial.map (algebraMap cd.F cd.L) gF =
      Polynomial.Bivariate.equivMvPolynomial cd.L pPrimL := bv_map_comm pPrim
  let LY := cd.L⟮cd.genYL⟯
  let eL : RatFunc cd.L ≃ₐ[cd.L] LY := RatFunc.algEquivOfTranscendental cd.genYL cd.genYL_transcendental
  let ιL := algebraMap (Polynomial cd.L) (RatFunc cd.L)
  have hcompL : (Polynomial.aeval cd.genYL : Polynomial cd.L →ₐ[cd.L] PlaneFunc cd.L (fE cd.L cd.l)).toRingHom =
      (algebraMap LY (PlaneFunc cd.L (fE cd.L cd.l))).comp (eL.toRingHom.comp ιL) :=
    ratFunc_aeval_comp cd.genYL cd.genYL_transcendental
  have hpPrimL_eval : aeval ![cd.genYL, cd.genZL] (Polynomial.Bivariate.equivMvPolynomial cd.L pPrimL) = 0 := by
    rw [← hgL_eq]
    let φ := planeFuncMapEq cd.fF_irred cd.fL_irred (fE_map cd.l)
    have h1 := congrArg φ hgF_eval
    rw [map_zero] at h1
    have hcomm := cd.planeFuncMapEq_algebraMap_scalar cd.fF_irred cd.fL_irred
    have hev_φ := algHom_aeval_map φ hcomm cd.genY cd.genZ cd.genYL cd.genZL rfl rfl gF
    rw [← hev_φ]
    exact h1
  let qL : Polynomial LY := (pPrimL.map ιL).map eL.toRingHom
  have hqL_eval : Polynomial.aeval cd.genZL qL = 0 := by
    rw [bv_aeval, hcompL, ← Polynomial.map_map, ← Polynomial.map_map,
      Polynomial.aeval_map_algebraMap] at hpPrimL_eval
    exact hpPrimL_eval
  have hqL_deg : qL.natDegree = cd.n := by
    have hinj1 : Function.Injective (Polynomial.mapRingHom (algebraMap cd.F cd.L)) :=
      Polynomial.map_injective _ (algebraMap cd.F cd.L).injective
    have hinj2 : Function.Injective ιL := IsFractionRing.injective (Polynomial cd.L) (RatFunc cd.L)
    have hinj3 : Function.Injective eL.toRingHom := eL.injective
    dsimp only [qL, pPrimL]
    rw [Polynomial.natDegree_map_eq_of_injective hinj3,
      Polynomial.natDegree_map_eq_of_injective hinj2,
      Polynomial.natDegree_map_eq_of_injective hinj1, hpPrim_deg]
  have hqL_ne : qL ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hqL_deg
    have := cd.n_pos
    omega
  have hmpL_dvd_qL : minpoly LY cd.genZL ∣ qL := minpoly.dvd LY cd.genZL hqL_eval
  have hqL_irr : Irreducible qL := by
    obtain ⟨s, hs⟩ := hmpL_dvd_qL
    have hs_ne : s ≠ 0 := fun h0 => hqL_ne (by rw [hs, h0, mul_zero])
    have hdeg := congrArg Polynomial.natDegree hs
    rw [Polynomial.natDegree_mul (minpoly.ne_zero hZL_int) hs_ne, hqL_deg, hmpL_deg] at hdeg
    have hs_deg0 : s.natDegree = 0 := by omega
    have hs_eq : s = Polynomial.C (s.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hs_deg0
    have hs_c_ne : s.coeff 0 ≠ 0 := fun h0 => hs_ne (by rw [hs_eq, h0, map_zero])
    have hs_unit : IsUnit s := by rw [hs_eq]; exact (isUnit_iff_ne_zero.mpr hs_c_ne).map Polynomial.C
    rw [hs, mul_comm]
    exact (irreducible_isUnit_mul hs_unit).mpr (minpoly.irreducible hZL_int)
  have hpPrimL_map_irr : Irreducible (pPrimL.map ιL) := by
    have hback : qL.map eL.symm.toRingHom = pPrimL.map ιL := by
      simp only [qL, Polynomial.map_map]
      have hid : eL.symm.toRingHom.comp eL.toRingHom = RingHom.id (RatFunc cd.L) := by ext x; simp
      rw [← RingHom.comp_assoc, hid, RingHom.id_comp]
    rw [← hback]
    exact hqL_irr.map (polyMapMulEquiv eL.symm.toRingEquiv)
  have hpPrimL_irr : Irreducible pPrimL :=
    irreducible_of_isPrimitive_of_map_ratFunc hpPrimL_prim hpPrimL_map_irr
  rw [hgL_eq]
  exact hpPrimL_irr.map (Polynomial.Bivariate.equivMvPolynomial cd.L).toMulEquiv

private lemma generic_eq_totalDegree (gF : MvPolynomial (Fin 2) cd.F) (hgF_irr : Irreducible gF)
    (hgF_eval : letI := planeCoord_isPrime cd.fF_irred; aeval ![cd.genY, cd.genZ] gF = 0)
    (hgF_ker : letI := planeCoord_isPrime cd.fF_irred
      ∀ q : MvPolynomial (Fin 2) cd.F, aeval ![cd.genY, cd.genZ] q = 0 → gF ∣ q) :
    gF.totalDegree = cd.n := by
  have := planeCoord_isPrime cd.fF_irred
  let ιF := algebraMap (Polynomial cd.F) (RatFunc cd.F)
  let bvF := Polynomial.Bivariate.equivMvPolynomial cd.F
  have hgF_deg_ge : cd.n ≤ gF.totalDegree := by
    obtain ⟨c, gR, hc_ne, hgR_eq⟩ := clear_denom_mvPoly_frac (R := cd.R) (F := cd.F) gF
    have hgR_ne : gR ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hgR_eq
      have hCc : (C (algebraMap cd.R cd.F c) : MvPolynomial (Fin 2) cd.F) ≠ 0 :=
        C_ne_zero.mpr (fun h0 => hc_ne (IsFractionRing.injective cd.R cd.F (h0.trans (map_zero _).symm)))
      exact hgF_irr.ne_zero ((mul_eq_zero.mp hgR_eq.symm).resolve_left hCc)
    have hgR_eval : aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) gR) = 0 := by
      rw [hgR_eq, map_mul, hgF_eval, mul_zero]
    have hge := (cd.deg_ge_n_of_aeval_genYZ_eq_zero gR hgR_ne hgR_eval).2
    have hdeg_eq : gR.totalDegree = gF.totalDegree := by
      have h1 : (MvPolynomial.map (algebraMap cd.R cd.F) gR).totalDegree = gR.totalDegree := by
        simp only [totalDegree, support_map_of_injective _ (IsFractionRing.injective cd.R cd.F)]
      rw [← h1, hgR_eq]
      have hcF : algebraMap cd.R cd.F c ≠ 0 := by
        intro h0
        exact hc_ne (IsFractionRing.injective cd.R cd.F (h0.trans (map_zero _).symm))
      rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr hcF) hgF_irr.ne_zero, totalDegree_C, zero_add]
    omega
  have hgF_deg_le : gF.totalDegree ≤ cd.n := by
    obtain ⟨lam, hlam_deg1, _⟩ := exists_shear_degreeOf_eq_totalDegree gF hgF_irr.ne_zero
    let lamF : cd.F := algebraMap ℚ cd.F lam
    let shFwd : MvPolynomial (Fin 2) cd.F →ₐ[cd.F] MvPolynomial (Fin 2) cd.F :=
      aeval ![X 0 - C lamF * X 1, X 1]
    let shBwd : MvPolynomial (Fin 2) cd.F →ₐ[cd.F] MvPolynomial (Fin 2) cd.F :=
      aeval ![X 0 + C lamF * X 1, X 1]
    have hsh_lr : shFwd.comp shBwd = AlgHom.id cd.F _ := by
      ext i; fin_cases i <;> simp [shFwd, shBwd]
    have hsh_rl : shBwd.comp shFwd = AlgHom.id cd.F _ := by
      ext i; fin_cases i <;> simp [shFwd, shBwd]
    let shEquiv : MvPolynomial (Fin 2) cd.F ≃ₐ[cd.F] MvPolynomial (Fin 2) cd.F :=
      AlgEquiv.ofAlgHom shFwd shBwd hsh_lr hsh_rl
    let G : MvPolynomial (Fin 2) cd.F := shFwd gF
    let Y' : PlaneFunc cd.F (fE cd.F cd.l) :=
      cd.genY + algebraMap cd.F (PlaneFunc cd.F (fE cd.F cd.l)) lamF * cd.genZ
    have hcomp_sh : (aeval ![Y', cd.genZ] : MvPolynomial (Fin 2) cd.F →ₐ[cd.F] _).comp shFwd =
        aeval ![cd.genY, cd.genZ] := by
      ext i; fin_cases i <;> simp [shFwd, Y']
    have hG_ker : ∀ q : MvPolynomial (Fin 2) cd.F, aeval ![Y', cd.genZ] q = 0 → G ∣ q := by
      intro q hq
      have hq' : aeval ![cd.genY, cd.genZ] (shBwd q) = 0 := by
        have h1 := AlgHom.congr_fun hcomp_sh (shBwd q)
        simp only [AlgHom.comp_apply] at h1
        have h2 : shFwd (shBwd q) = q := AlgHom.congr_fun hsh_lr q
        rw [h2] at h1
        exact h1.symm.trans hq
      obtain ⟨s, hs⟩ := hgF_ker (shBwd q) hq'
      refine ⟨shFwd s, ?_⟩
      have h1 := congrArg shFwd hs
      rw [map_mul] at h1
      have h2 : shFwd (shBwd q) = q := AlgHom.congr_fun hsh_lr q
      rw [h2] at h1
      exact h1
    have hY'_trans : Transcendental cd.F Y' := by
      intro halg
      obtain ⟨r, hr_ne, hr0⟩ := halg
      let rMv : MvPolynomial (Fin 2) cd.F := Polynomial.aeval (X 0 : MvPolynomial (Fin 2) cd.F) r
      have hrMv_ne : rMv ≠ 0 := by
        intro h0
        exact hr_ne (transcendental_iff_injective.mp
          ((algebraicIndependent_X (Fin 2) cd.F).transcendental 0) (h0.trans (map_zero _).symm))
      have hrMv_ev : aeval ![Y', cd.genZ] rMv = 0 := by
        unfold rMv
        rw [← Polynomial.aeval_algHom_apply]
        simpa using hr0
      obtain ⟨s, hs⟩ := hG_ker rMv hrMv_ev
      have hs_ne : s ≠ 0 := fun h0 => hrMv_ne (by rw [hs, h0, mul_zero])
      have hG_ne : G ≠ 0 := by
        intro h0
        exact hgF_irr.ne_zero (shEquiv.injective (h0.trans (map_zero _).symm))
      have hrMv_deg1 : rMv.degreeOf 1 = 0 := univariate_degreeOf_eq_zero 0 1 (by decide) r
      rw [hs, degreeOf_mul_eq hG_ne hs_ne, hlam_deg1] at hrMv_deg1
      have := cd.n_pos
      omega
    have hY'_W1 : Y' ∈ cd.W cd.F cd.fF_irred 1 := by
      refine Submodule.add_mem _ cd.genY_mem_W1 ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ lamF cd.genZ_mem_W1
    obtain ⟨hfd', hle'⟩ := cd.finrank_le_n cd.F cd.fF_irred hY'_W1 hY'_trans
    let FY' := cd.F⟮Y'⟯
    have : FiniteDimensional FY' (PlaneFunc cd.F (fE cd.F cd.l)) := hfd'
    have hZ'_int : IsIntegral FY' cd.genZ := (Algebra.IsIntegral.of_finite FY' _).isIntegral cd.genZ
    let mp' : Polynomial FY' := minpoly FY' cd.genZ
    have hmp'_le : mp'.natDegree ≤ cd.n := by
      let KZ' : IntermediateField FY' (PlaneFunc cd.F (fE cd.F cd.l)) :=
        IntermediateField.adjoin FY' ({cd.genZ} : Set (PlaneFunc cd.F (fE cd.F cd.l)))
      have h1 : Module.finrank FY' KZ' = mp'.natDegree := IntermediateField.adjoin.finrank hZ'_int
      have h2 : Module.finrank FY' KZ' ≤ Module.finrank FY' (PlaneFunc cd.F (fE cd.F cd.l)) :=
        LinearMap.finrank_le_finrank_of_injective (f := KZ'.val.toLinearMap) Subtype.val_injective
      change Module.finrank FY' (PlaneFunc cd.F (fE cd.F cd.l)) ≤ cd.n at hle'
      omega
    let e' : RatFunc cd.F ≃ₐ[cd.F] FY' := RatFunc.algEquivOfTranscendental Y' hY'_trans
    let mpR' : Polynomial (RatFunc cd.F) := mp'.map e'.symm.toRingHom
    let qInt' : Polynomial (Polynomial cd.F) :=
      IsLocalization.integerNormalization (nonZeroDivisors (Polynomial cd.F)) mpR'
    obtain ⟨aD', haD', haD'_eq⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial cd.F)) mpR'
    change qInt'.map (algebraMap (Polynomial cd.F) (RatFunc cd.F)) = aD' • mpR' at haD'_eq
    let Q' : MvPolynomial (Fin 2) cd.F := bvF qInt'
    have hQ'_ne : Q' ≠ 0 := by
      intro h0
      have hq0 : qInt' = 0 := bvF.injective (h0.trans (map_zero _).symm)
      rw [hq0, Polynomial.map_zero, Algebra.smul_def, Polynomial.algebraMap_apply] at haD'_eq
      have haD'_u : ιF aD' ≠ 0 := (IsLocalization.map_units (RatFunc cd.F) ⟨aD', haD'⟩).ne_zero
      have hmpR'_ne : mpR' ≠ 0 := fun hm0 => (minpoly.ne_zero hZ'_int)
        (Polynomial.map_injective e'.symm.toRingHom e'.symm.injective (hm0.trans (Polynomial.map_zero _).symm))
      exact hmpR'_ne ((mul_eq_zero.mp haD'_eq.symm).resolve_left (Polynomial.C_ne_zero.mpr haD'_u))
    have hQ'_deg1 : Q'.degreeOf 1 ≤ cd.n := by
      have hq_deg : qInt'.natDegree = mp'.natDegree := by
        have hinjF := IsFractionRing.injective (Polynomial cd.F) (RatFunc cd.F)
        have h1 := Polynomial.natDegree_map_eq_of_injective hinjF qInt'
        rw [haD'_eq, Algebra.smul_def, Polynomial.algebraMap_apply,
          Polynomial.natDegree_C_mul (IsLocalization.map_units (RatFunc cd.F) ⟨aD', haD'⟩).ne_zero] at h1
        dsimp only [mpR'] at h1
        rw [Polynomial.natDegree_map_eq_of_injective (show Function.Injective e'.symm.toRingHom from e'.symm.injective)] at h1
        exact h1.symm
      exact (bv_degreeOf_1_le qInt').trans (hq_deg.le.trans hmp'_le)
    have hQ'_eval : aeval ![Y', cd.genZ] Q' = 0 := by
      rw [bv_aeval]
      have hcomp' : (Polynomial.aeval Y' : Polynomial cd.F →ₐ[cd.F] PlaneFunc cd.F (fE cd.F cd.l)).toRingHom =
          (algebraMap FY' (PlaneFunc cd.F (fE cd.F cd.l))).comp (e'.toRingHom.comp ιF) :=
        ratFunc_aeval_comp Y' hY'_trans
      rw [hcomp', ← Polynomial.map_map, ← Polynomial.map_map, haD'_eq, Algebra.smul_def,
        Polynomial.algebraMap_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul,
        Polynomial.map_C]
      have hback : mpR'.map e'.toRingHom = mp' := by
        simp only [mpR', Polynomial.map_map]
        have hid : e'.toRingHom.comp e'.symm.toRingHom = RingHom.id FY' := by ext x; simp
        rw [hid, Polynomial.map_id]
      rw [hback, Polynomial.aeval_mul, Polynomial.aeval_map_algebraMap, minpoly.aeval, mul_zero]
    obtain ⟨s, hs⟩ := hG_ker Q' hQ'_eval
    have hs_ne : s ≠ 0 := fun h0 => hQ'_ne (by rw [hs, h0, mul_zero])
    have hG_ne : G ≠ 0 := fun h0 => hgF_irr.ne_zero (shEquiv.injective (h0.trans (map_zero _).symm))
    rw [hs, degreeOf_mul_eq hG_ne hs_ne, hlam_deg1] at hQ'_deg1
    omega
  exact le_antisymm hgF_deg_le hgF_deg_ge

lemma exists_generic_equation :
    letI := planeCoord_isPrime cd.fF_irred
    ∃ gF : MvPolynomial (Fin 2) cd.F,
      Irreducible gF ∧
      Irreducible (MvPolynomial.map (algebraMap cd.F cd.L) gF) ∧
      gF.totalDegree = cd.n ∧
      aeval ![cd.genY, cd.genZ] gF = 0 ∧
      ∀ q : MvPolynomial (Fin 2) cd.F, aeval ![cd.genY, cd.genZ] q = 0 → gF ∣ q := by
  have := planeCoord_isPrime cd.fF_irred
  have := planeCoord_isPrime cd.fL_irred
  obtain ⟨hfdF, hfinF, _⟩ := cd.genYZ_birational_F
  obtain ⟨hZL_int, hmpL_deg⟩ := cd.genYZ_minpoly_deg_L
  let FY := cd.F⟮cd.genY⟯
  have : FiniteDimensional FY (PlaneFunc cd.F (fE cd.F cd.l)) := hfdF
  have hZ_int : IsIntegral FY cd.genZ := (Algebra.IsIntegral.of_finite FY _).isIntegral cd.genZ
  let mp : Polynomial FY := minpoly FY cd.genZ
  have hmp_deg : mp.natDegree = cd.n := by
    have h1 : Module.finrank FY (IntermediateField.adjoin FY ({cd.genZ} : Set (PlaneFunc cd.F (fE cd.F cd.l)))) =
        mp.natDegree := IntermediateField.adjoin.finrank hZ_int
    have htop : cd.F⟮cd.genY, cd.genZ⟯ = ⊤ := cd.genYZ_birational_F.2.2
    have heq : Module.finrank FY (IntermediateField.adjoin FY ({cd.genZ} : Set (PlaneFunc cd.F (fE cd.F cd.l)))) =
        Module.finrank FY (PlaneFunc cd.F (fE cd.F cd.l)) :=
      finrank_adjoin_eq_of_adjoin_pair_top cd.genY cd.genZ htop
    change Module.finrank FY (PlaneFunc cd.F (fE cd.F cd.l)) = cd.n at hfinF
    omega
  let eF : RatFunc cd.F ≃ₐ[cd.F] FY := RatFunc.algEquivOfTranscendental cd.genY cd.genY_transcendental
  let mpR : Polynomial (RatFunc cd.F) := mp.map eF.symm.toRingHom
  have hmpR_irr : Irreducible mpR :=
    (minpoly.irreducible hZ_int).map (polyMapMulEquiv eF.symm.toRingEquiv)
  let pInt : Polynomial (Polynomial cd.F) :=
    IsLocalization.integerNormalization (nonZeroDivisors (Polynomial cd.F)) mpR
  obtain ⟨aD, haD, haD_eq⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial cd.F)) mpR
  change pInt.map (algebraMap (Polynomial cd.F) (RatFunc cd.F)) = aD • mpR at haD_eq
  have hpInt_ne : pInt ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero, Algebra.smul_def, Polynomial.algebraMap_apply] at haD_eq
    have haD_u : algebraMap (Polynomial cd.F) (RatFunc cd.F) aD ≠ 0 :=
      (IsLocalization.map_units (RatFunc cd.F) ⟨aD, haD⟩).ne_zero
    exact hmpR_irr.ne_zero ((mul_eq_zero.mp haD_eq.symm).resolve_left (Polynomial.C_ne_zero.mpr haD_u))
  let pPrim : Polynomial (Polynomial cd.F) := pInt.primPart
  have hpPrim_prim : pPrim.IsPrimitive := Polynomial.isPrimitive_primPart pInt
  have hpInt_fac : Polynomial.C pInt.content * pPrim = pInt :=
    (Polynomial.eq_C_content_mul_primPart pInt).symm
  have hcont_ne : pInt.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hpInt_ne
  let ιF := algebraMap (Polynomial cd.F) (RatFunc cd.F)
  have hcont_F_ne : ιF pInt.content ≠ 0 := by
    intro h0
    exact hcont_ne (IsFractionRing.injective (Polynomial cd.F) (RatFunc cd.F) (h0.trans (map_zero _).symm))
  have haD_F_ne : ιF aD ≠ 0 := (IsLocalization.map_units (RatFunc cd.F) ⟨aD, haD⟩).ne_zero
  let uF : RatFunc cd.F := ιF aD / ιF pInt.content
  have huF_ne : uF ≠ 0 := div_ne_zero haD_F_ne hcont_F_ne
  have hpPrim_map : pPrim.map ιF = Polynomial.C uF * mpR := by
    have h1 := congrArg (Polynomial.map ιF) hpInt_fac
    rw [Polynomial.map_mul, Polynomial.map_C, haD_eq, Algebra.smul_def,
      Polynomial.algebraMap_apply] at h1
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcont_F_ne)
    rw [h1, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    exact (mul_div_cancel₀ _ hcont_F_ne).symm
  have hpPrim_map_irr : Irreducible (pPrim.map ιF) := by
    rw [hpPrim_map]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr huF_ne).map Polynomial.C)).mpr hmpR_irr
  have hpPrim_irr : Irreducible pPrim :=
    irreducible_of_isPrimitive_of_map_ratFunc hpPrim_prim hpPrim_map_irr
  let bvF := Polynomial.Bivariate.equivMvPolynomial cd.F
  let gF : MvPolynomial (Fin 2) cd.F := bvF pPrim
  have hgF_irr : Irreducible gF := hpPrim_irr.map bvF.toMulEquiv
  have hcompF : (Polynomial.aeval cd.genY : Polynomial cd.F →ₐ[cd.F] PlaneFunc cd.F (fE cd.F cd.l)).toRingHom =
      (algebraMap FY (PlaneFunc cd.F (fE cd.F cd.l))).comp (eF.toRingHom.comp ιF) :=
    ratFunc_aeval_comp cd.genY cd.genY_transcendental
  have hmp_back : mpR.map eF.toRingHom = mp := by
    simp only [mpR, Polynomial.map_map]
    have hid : eF.toRingHom.comp eF.symm.toRingHom = RingHom.id FY := by ext x; simp
    rw [hid, Polynomial.map_id]
  have hgF_eval : aeval ![cd.genY, cd.genZ] gF = 0 := by
    unfold gF
    rw [bv_aeval, hcompF, ← Polynomial.map_map, ← Polynomial.map_map, hpPrim_map,
      Polynomial.map_mul, Polynomial.map_C, hmp_back, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.aeval_mul, Polynomial.aeval_map_algebraMap, minpoly.aeval, mul_zero]
  have hgF_ker : ∀ q : MvPolynomial (Fin 2) cd.F, aeval ![cd.genY, cd.genZ] q = 0 → gF ∣ q := by
    intro q hq
    let qp : Polynomial (Polynomial cd.F) := bvF.symm q
    have hqp_eq : bvF qp = q := bvF.apply_symm_apply q
    rw [← hqp_eq, bv_aeval, hcompF, ← Polynomial.map_map, ← Polynomial.map_map,
      Polynomial.aeval_map_algebraMap] at hq
    have hmp_dvd : mp ∣ (qp.map ιF).map eF.toRingHom := minpoly.dvd FY cd.genZ hq
    have hmpR_dvd : mpR ∣ qp.map ιF := by
      obtain ⟨s, hs⟩ := hmp_dvd
      refine ⟨s.map eF.symm.toRingHom, ?_⟩
      have h1 := congrArg (Polynomial.map eF.symm.toRingHom) hs
      simp only [Polynomial.map_mul, Polynomial.map_map] at h1
      have hid : eF.symm.toRingHom.comp eF.toRingHom = RingHom.id (RatFunc cd.F) := by ext x; simp
      rw [← RingHom.comp_assoc, hid, RingHom.id_comp] at h1
      exact h1
    have hpPrim_dvd_map : pPrim.map ιF ∣ qp.map ιF := by
      rw [hpPrim_map]
      obtain ⟨s, hs⟩ := hmpR_dvd
      refine ⟨Polynomial.C uF⁻¹ * s, ?_⟩
      rw [hs]
      calc
        mpR * s = (Polynomial.C uF * Polynomial.C uF⁻¹) * (mpR * s) := by
          rw [← Polynomial.C_mul, mul_inv_cancel₀ huF_ne, map_one, one_mul]
        _ = Polynomial.C uF * mpR * (Polynomial.C uF⁻¹ * s) := by ring
    have hpPrim_dvd : pPrim ∣ qp := dvd_of_isPrimitive_of_map_dvd hpPrim_prim hpPrim_dvd_map
    obtain ⟨s, hs⟩ := hpPrim_dvd
    refine ⟨bvF s, ?_⟩
    rw [← hqp_eq, hs, map_mul]
  have hpPrim_deg : pPrim.natDegree = cd.n := by
    have hinjF := IsFractionRing.injective (Polynomial cd.F) (RatFunc cd.F)
    have h1 := Polynomial.natDegree_map_eq_of_injective hinjF pPrim
    rw [hpPrim_map, Polynomial.natDegree_C_mul huF_ne] at h1
    dsimp only [mpR] at h1
    rw [Polynomial.natDegree_map_eq_of_injective (show Function.Injective eF.symm.toRingHom from eF.symm.injective),
      hmp_deg] at h1
    exact h1.symm
  have hgL_irr : Irreducible (MvPolynomial.map (algebraMap cd.F cd.L) gF) :=
    cd.generic_eq_irred_L pPrim hpPrim_prim hpPrim_deg hgF_eval
  have hgF_deg : gF.totalDegree = cd.n :=
    cd.generic_eq_totalDegree gF hgF_irr hgF_eval hgF_ker
  exact ⟨gF, hgF_irr, hgL_irr, hgF_deg, hgF_eval, hgF_ker⟩

structure IntegralModelData (cd : CurveData) where
  g : MvPolynomial (Fin 2) cd.R
  Q : MvPolynomial (Fin 2) cd.R
  N1 : MvPolynomial (Fin 2) cd.R
  N2 : MvPolynomial (Fin 2) cd.R
  Nq : ℕ
  Np : ℕ
  hNq_Q : Q.totalDegree ≤ Nq
  hNq_N1 : N1.totalDegree ≤ Nq
  hNq_N2 : N2.totalDegree ≤ Nq
  hNp_f : cd.fR.totalDegree ≤ Np
  hNp_D : cd.DR.totalDegree ≤ Np
  hNp_Y : cd.Ynum.totalDegree ≤ Np
  hNp_Z : cd.Znum.totalDegree ≤ Np
  hg_deg : (MvPolynomial.map (algebraMap cd.R cd.F) g).totalDegree = cd.n
  hg_degR : g.totalDegree = cd.n
  hg_irrL : Irreducible (MvPolynomial.map (algebraMap cd.R cd.L) g)
  hvanish : ∀ (x : Fin cd.m → ℚ) (u : cd.V),
    aeval ![∑ i : Fin cd.n, algebraMap ℚ KQ (x (Fin.castAdd cd.n i)) * cd.sec i u,
            ∑ i : Fin cd.n, algebraMap ℚ KQ (x (Fin.natAdd cd.n i)) * cd.sec i u]
      (MvPolynomial.map (MvPolynomial.eval x) g) = 0
  c1 : cd.R
  c2 : cd.R
  c3 : cd.R
  c4 : cd.R
  c5 : cd.R
  c6 : cd.R
  H1 : MvPolynomial (Fin 2) cd.R
  H2 : MvPolynomial (Fin 2) cd.R
  H3 : MvPolynomial (Fin 2) cd.R
  H4 : MvPolynomial (Fin 2) cd.R
  H5 : MvPolynomial (Fin 2) cd.R
  H6 : MvPolynomial (Fin 2) cd.R
  hc1 : c1 ≠ 0
  hc2 : c2 ≠ 0
  hc3 : c3 ≠ 0
  hc4 : c4 ≠ 0
  hc5 : c5 ≠ 0
  hc6 : c6 ≠ 0
  hdiv1 : C c1 * pullWith cd.n g cd.DR cd.Ynum cd.Znum = cd.fR * H1
  hdiv2 : C c2 * (pullWith Nq N1 cd.DR cd.Ynum cd.Znum - X 0 * pullWith Nq Q cd.DR cd.Ynum cd.Znum) = cd.fR * H2
  hdiv3 : C c3 * (pullWith Nq N2 cd.DR cd.Ynum cd.Znum - X 1 * pullWith Nq Q cd.DR cd.Ynum cd.Znum) = cd.fR * H3
  hdiv4 : C c4 * pullWith Np cd.fR Q N1 N2 = g * H4
  hdiv5 : C c5 * (pullWith Np cd.Ynum Q N1 N2 - X 0 * pullWith Np cd.DR Q N1 N2) = g * H5
  hdiv6 : C c6 * (pullWith Np cd.Znum Q N1 N2 - X 1 * pullWith Np cd.DR Q N1 N2) = g * H6
  uStar : cd.V
  bStar : cd.R
  hbStar : bStar ≠ 0
  huStar_ne : ∀ x : Fin cd.m → ℚ, MvPolynomial.eval x bStar ≠ 0 →
    aeval ![uStar.val.1, uStar.val.2]
      (MvPolynomial.map (algebraMap ℚ KQ)
        (MvPolynomial.map (MvPolynomial.eval x) (pullWith Nq Q cd.DR cd.Ynum cd.Znum))) ≠ 0

private lemma vanish_of_pullWith_dvd (g : MvPolynomial (Fin 2) cd.R)
    (hg_degR : g.totalDegree = cd.n) (c1 : cd.R) (H1 : MvPolynomial (Fin 2) cd.R)
    (hc1 : c1 ≠ 0) (hdiv1 : C c1 * pullWith cd.n g cd.DR cd.Ynum cd.Znum = cd.fR * H1)
    (x : Fin cd.m → ℚ) (u : cd.V) :
    aeval ![∑ i : Fin cd.n, algebraMap ℚ KQ (x (Fin.castAdd cd.n i)) * cd.sec i u,
            ∑ i : Fin cd.n, algebraMap ℚ KQ (x (Fin.natAdd cd.n i)) * cd.sec i u]
      (MvPolynomial.map (MvPolynomial.eval x) g) = 0 := by
  let evU : MvPolynomial (Fin 2) cd.R →+* MvPolynomial (Fin cd.m) KQ :=
    MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap ℚ KQ)) ![C u.val.1, C u.val.2]
  have hevU_fR : evU cd.fR = 0 := by
    have h1 : ∀ p : MvPolynomial (Fin 2) ℤ,
        evU (MvPolynomial.map (Int.castRingHom cd.R) p) = C (aeval ![u.val.1, u.val.2] p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C z => simp [evU]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_X, map_mul, map_mul, map_mul, ha]
        simp only [evU, eval₂Hom_X', aeval_X]
        fin_cases i <;> simp
    rw [fR, h1]
    change C (evK cd.l u.val) = 0
    rw [u.2.1, map_zero]
  have hdivU := congrArg evU hdiv1
  rw [map_mul, map_mul, hevU_fR, zero_mul] at hdivU
  have hc1K : evU (C c1) ≠ 0 := by
    simp only [evU, eval₂Hom_C]
    intro h0
    exact hc1 (MvPolynomial.map_injective (algebraMap ℚ KQ) (algebraMap ℚ KQ).injective
      (h0.trans (map_zero _).symm))
  have hpullU0 : evU (pullWith cd.n g cd.DR cd.Ynum cd.Znum) = 0 :=
    (mul_eq_zero.mp hdivU).resolve_left hc1K
  have hev_comm (p : MvPolynomial (Fin 2) cd.R) :
      MvPolynomial.eval (fun i => algebraMap ℚ KQ (x i)) (evU p) =
        aeval ![u.val.1, u.val.2] (MvPolynomial.map (MvPolynomial.eval x) p) := by
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [evU, eval₂Hom_C, map_C, aeval_C]
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact MvPolynomial.aeval_algebraMap_apply _ _ _
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, map_mul, map_X, ha]
      simp only [evU, eval₂Hom_X', aeval_X]
      fin_cases i <;> simp
  have h0 := congrArg (MvPolynomial.eval (fun i => algebraMap ℚ KQ (x i))) hpullU0
  rw [map_zero, hev_comm, map_pullWith] at h0
  have hDx : aeval ![u.val.1, u.val.2] (MvPolynomial.map (MvPolynomial.eval x) cd.DR) = evK cd.D u.val := by
    rw [DR, MvPolynomial.map_map]
    rw [show (MvPolynomial.eval x).comp (Int.castRingHom cd.R) = Int.castRingHom ℚ from
      Subsingleton.elim _ _]
    change aeval ![u.val.1, u.val.2] (MvPolynomial.map (algebraMap ℤ ℚ) (mpoly cd.D)) = _
    rw [aeval_map_algebraMap]
    rfl
  have hYx : aeval ![u.val.1, u.val.2] (MvPolynomial.map (MvPolynomial.eval x) cd.Ynum) =
      (∑ i : Fin cd.n, algebraMap ℚ KQ (x (Fin.castAdd cd.n i)) * cd.sec i u) * evK cd.D u.val := by
    simp only [Ynum, map_sum, map_mul, map_C, eval_X, aeval_C, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.map_map,
      show (MvPolynomial.eval x).comp (Int.castRingHom cd.R) = Int.castRingHom ℚ from Subsingleton.elim _ _]
    have hri : aeval ![u.val.1, u.val.2] (MvPolynomial.map (Int.castRingHom ℚ) (mpoly (cd.r i))) =
        evK (cd.r i) u.val := by
      change aeval ![u.val.1, u.val.2] (MvPolynomial.map (algebraMap ℤ ℚ) (mpoly (cd.r i))) = _
      rw [aeval_map_algebraMap]; rfl
    rw [hri, sec, mul_assoc, div_mul_cancel₀ _ u.2.2]
  have hZx : aeval ![u.val.1, u.val.2] (MvPolynomial.map (MvPolynomial.eval x) cd.Znum) =
      (∑ i : Fin cd.n, algebraMap ℚ KQ (x (Fin.natAdd cd.n i)) * cd.sec i u) * evK cd.D u.val := by
    simp only [Znum, map_sum, map_mul, map_C, eval_X, aeval_C, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.map_map,
      show (MvPolynomial.eval x).comp (Int.castRingHom cd.R) = Int.castRingHom ℚ from Subsingleton.elim _ _]
    have hri : aeval ![u.val.1, u.val.2] (MvPolynomial.map (Int.castRingHom ℚ) (mpoly (cd.r i))) =
        evK (cd.r i) u.val := by
      change aeval ![u.val.1, u.val.2] (MvPolynomial.map (algebraMap ℤ ℚ) (mpoly (cd.r i))) = _
      rw [aeval_map_algebraMap]; rfl
    rw [hri, sec, mul_assoc, div_mul_cancel₀ _ u.2.2]
  have hDx_ne : aeval ![u.val.1, u.val.2] (MvPolynomial.map (MvPolynomial.eval x) cd.DR) ≠ 0 := by
    rw [hDx]; exact u.2.2
  have hgx_deg : (MvPolynomial.map (MvPolynomial.eval x) g).totalDegree ≤ cd.n :=
    (totalDegree_map _ g).trans hg_degR.le
  rw [aeval_pullWith cd.n _ _ _ _ hgx_deg _ hDx_ne] at h0
  have hvec_u : ![aeval ![u.val.1, u.val.2] (MvPolynomial.map (MvPolynomial.eval x) cd.Ynum) /
        aeval ![u.val.1, u.val.2] (MvPolynomial.map (MvPolynomial.eval x) cd.DR),
      aeval ![u.val.1, u.val.2] (MvPolynomial.map (MvPolynomial.eval x) cd.Znum) /
        aeval ![u.val.1, u.val.2] (MvPolynomial.map (MvPolynomial.eval x) cd.DR)] =
      ![∑ i : Fin cd.n, algebraMap ℚ KQ (x (Fin.castAdd cd.n i)) * cd.sec i u,
        ∑ i : Fin cd.n, algebraMap ℚ KQ (x (Fin.natAdd cd.n i)) * cd.sec i u] := by
    funext i; fin_cases i
    · rw [hYx, hDx, mul_div_cancel_right₀ _ u.2.2]; rfl
    · rw [hZx, hDx, mul_div_cancel_right₀ _ u.2.2]; rfl
  rw [hvec_u] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero cd.n hDx_ne)

private lemma exists_uStar_bStar (Q : MvPolynomial (Fin 2) cd.R) (Nq : ℕ)
    (hNq_Q : Q.totalDegree ≤ Nq)
    (hQ_ev_ne : letI := planeCoord_isPrime cd.fF_irred
      aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) Q) ≠ 0) :
    ∃ (uStar : cd.V) (bStar : cd.R), bStar ≠ 0 ∧
      ∀ x : Fin cd.m → ℚ, MvPolynomial.eval x bStar ≠ 0 →
        aeval ![uStar.val.1, uStar.val.2]
          (MvPolynomial.map (algebraMap ℚ KQ)
            (MvPolynomial.map (MvPolynomial.eval x) (pullWith Nq Q cd.DR cd.Ynum cd.Znum))) ≠ 0 := by
  classical
  have := planeCoord_isPrime cd.fF_irred
  let hQ : MvPolynomial (Fin 2) cd.R := pullWith Nq Q cd.DR cd.Ynum cd.Znum
  have hDF_ne : cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR) ≠ 0 := by
    rw [cd.DR_map_F]; exact cd.evalC_D_ne_zero cd.F cd.fF_irred
  have hvecP : ![aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred]
        (MvPolynomial.map (algebraMap cd.R cd.F) cd.Ynum) /
        aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred]
          (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR),
      aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred]
        (MvPolynomial.map (algebraMap cd.R cd.F) cd.Znum) /
        aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred]
          (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR)] = ![cd.genY, cd.genZ] := by
    funext i; fin_cases i
    · exact cd.genY_eq_div.symm
    · exact cd.genZ_eq_div.symm
  have hhQ_not_dvd : ¬ fE cd.F cd.l ∣ MvPolynomial.map (algebraMap cd.R cd.F) hQ := by
    rw [← cd.evalPoly_eq_zero_iff cd.F cd.fF_irred]
    simp only [hQ, map_pullWith]
    change aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred] _ ≠ 0
    rw [aeval_pullWith Nq _ _ _ _ ((totalDegree_map _ Q).trans hNq_Q) _ hDF_ne, hvecP]
    exact mul_ne_zero (pow_ne_zero Nq hDF_ne) hQ_ev_ne
  let evAt (u : cd.V) : MvPolynomial (Fin 2) cd.R →+* MvPolynomial (Fin cd.m) KQ :=
    MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap ℚ KQ)) ![C u.val.1, C u.val.2]
  have hex_uStar : ∃ u : cd.V, evAt u hQ ≠ 0 := by
    by_contra! hall
    apply hhQ_not_dvd
    let B : Finset (Fin cd.m →₀ ℕ) := hQ.support.biUnion (fun α => (hQ.coeff α).support)
    let sliceQ (β : Fin cd.m →₀ ℕ) : MvPolynomial (Fin 2) ℚ :=
      ∑ α ∈ hQ.support, monomial α ((hQ.coeff α).coeff β)
    have hcoeff_ev (u : cd.V) (β : Fin cd.m →₀ ℕ) :
        (evAt u hQ).coeff β = MvPolynomial.eval ![u.val.1, u.val.2]
          (MvPolynomial.map (algebraMap ℚ KQ) (sliceQ β)) := by
      conv_lhs => rw [hQ.as_sum, map_sum, MvPolynomial.coeff_sum]
      simp only [sliceQ, map_sum, map_monomial, eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine Finset.sum_congr rfl fun α _ => ?_
      dsimp only [evAt]
      rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← map_pow, ← map_pow, ← map_mul, mul_comm, coeff_C_mul, coeff_map]
      ring
    have hslice_dvd (β : Fin cd.m →₀ ℕ) : fE ℚ cd.l ∣ sliceQ β := by
      have hK_dvd : fE KQ cd.l ∣ MvPolynomial.map (algebraMap ℚ KQ) (sliceQ β) := by
        refine Conjectures.CenterManuscripts.ModelPaddedExistenceCore.dvd_of_vanish_on_open
          cd.hl_absq cd.fK_not_dvd_D ?_
        intro a b hab hDab
        have hu : (a, b) ∈ cd.V :=
          ⟨by rw [evK_eq_eval_fE]; exact hab, by rw [evK_eq_eval_fE]; exact hDab⟩
        rw [← hcoeff_ev ⟨(a, b), hu⟩ β, hall ⟨(a, b), hu⟩, coeff_zero]
      obtain ⟨rK, hrK⟩ := hK_dvd
      obtain ⟨π, hπ⟩ := exists_linearMap_apply_eq_one (E₁ := ℚ) (E₂ := KQ) (one_ne_zero)
      have h1 := congrArg (mapLin π) hrK
      rw [← fE_map (E₁ := ℚ) (E₂ := KQ) cd.l,
        mul_comm (MvPolynomial.map (algebraMap ℚ KQ) (fE ℚ cd.l)) rK,
        mapLin_mul_map, mul_comm] at h1
      have h2 : mapLin π (MvPolynomial.map (algebraMap ℚ KQ) (sliceQ β)) = sliceQ β := by
        rw [← one_mul (MvPolynomial.map (algebraMap ℚ KQ) (sliceQ β)), mapLin_mul_map,
          mapLin_one π hπ, one_mul]
      rw [h2] at h1
      exact ⟨mapLin π rK, h1⟩
    choose qβ hqβ using hslice_dvd
    have hhQ_sum : hQ = ∑ β ∈ B, C (monomial β 1) * MvPolynomial.map C (sliceQ β) := by
      apply MvPolynomial.ext
      intro α
      rw [MvPolynomial.coeff_sum]
      simp only [coeff_C_mul, coeff_map]
      apply MvPolynomial.ext
      intro β
      rw [MvPolynomial.coeff_sum]
      have hterm (γ : Fin cd.m →₀ ℕ) :
          (monomial γ (1 : ℚ) * C ((sliceQ γ).coeff α)).coeff β =
            if γ = β then (sliceQ γ).coeff α else 0 := by
        rw [mul_comm, coeff_C_mul, coeff_monomial]
        split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      split_ifs with hβ
      · simp only [sliceQ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
        split_ifs with hα
        · rfl
        · rw [MvPolynomial.notMem_support_iff.mp hα, coeff_zero]
      · by_cases hα : α ∈ hQ.support
        · apply MvPolynomial.notMem_support_iff.mp
          intro hmem
          exact hβ (Finset.mem_biUnion.mpr ⟨α, hα, hmem⟩)
        · rw [MvPolynomial.notMem_support_iff.mp hα, coeff_zero]
    have hfR_dvd : cd.fR ∣ hQ := by
      rw [hhQ_sum]
      refine Finset.dvd_sum fun β _ => dvd_mul_of_dvd_right ?_ _
      rw [hqβ β, map_mul]
      have hfC : MvPolynomial.map C (fE ℚ cd.l) = cd.fR := by
        simp only [fE, fR, MvPolynomial.map_map]
        rw [show (MvPolynomial.C : ℚ →+* cd.R).comp (Int.castRingHom ℚ) = Int.castRingHom cd.R from
          Subsingleton.elim _ _]
      rw [hfC]
      exact dvd_mul_right _ _
    obtain ⟨rR, hrR⟩ := hfR_dvd
    refine ⟨MvPolynomial.map (algebraMap cd.R cd.F) rR, ?_⟩
    rw [hrR, map_mul, cd.fR_map_F]
  obtain ⟨uStar, huStar_P_ne⟩ := hex_uStar
  obtain ⟨bStar, hbStar, hbStar_spec⟩ := exists_nonzero_rat_of_mvPoly_K (evAt uStar hQ) huStar_P_ne
  refine ⟨uStar, bStar, hbStar, ?_⟩
  intro x hbx
  have hev_comm (p : MvPolynomial (Fin 2) cd.R) :
      MvPolynomial.eval (fun i => algebraMap ℚ KQ (x i)) (evAt uStar p) =
        aeval ![uStar.val.1, uStar.val.2]
          (MvPolynomial.map (algebraMap ℚ KQ) (MvPolynomial.map (MvPolynomial.eval x) p)) := by
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [evAt, eval₂Hom_C, map_C, aeval_C, Algebra.algebraMap_self_apply]
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact MvPolynomial.aeval_algebraMap_apply _ _ _
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_X, map_X, ha]
      simp only [evAt, eval₂Hom_X', aeval_X]
      fin_cases i <;> simp
  rw [← hev_comm hQ]
  exact hbStar_spec x hbx

lemma exists_integral_model_data : Nonempty (IntegralModelData cd) := by
  classical
  have := planeCoord_isPrime cd.fF_irred
  have := planeCoord_isPrime cd.fL_irred
  obtain ⟨gF, hgF_irr, hgL_irr, hgF_deg, hgF_eval, hgF_ker⟩ := cd.exists_generic_equation
  obtain ⟨cg, g, hcg_ne, hg_eq⟩ := clear_denom_mvPoly_frac (R := cd.R) (F := cd.F) gF
  have hcgF_ne : algebraMap cd.R cd.F cg ≠ 0 := fun h0 =>
    hcg_ne (IsFractionRing.injective cd.R cd.F (h0.trans (map_zero _).symm))
  have hg_deg : (MvPolynomial.map (algebraMap cd.R cd.F) g).totalDegree = cd.n := by
    rw [hg_eq, totalDegree_mul_of_isDomain (C_ne_zero.mpr hcgF_ne) hgF_irr.ne_zero,
      totalDegree_C, zero_add, hgF_deg]
  have hg_degR : g.totalDegree = cd.n := by
    have h1 : (MvPolynomial.map (algebraMap cd.R cd.F) g).totalDegree = g.totalDegree := by
      simp only [totalDegree, support_map_of_injective _ (IsFractionRing.injective cd.R cd.F)]
    exact h1.symm.trans hg_deg
  have hg_irrL : Irreducible (MvPolynomial.map (algebraMap cd.R cd.L) g) := by
    have hcomp : algebraMap cd.R cd.L = (algebraMap cd.F cd.L).comp (algebraMap cd.R cd.F) :=
      IsScalarTower.algebraMap_eq cd.R cd.F cd.L
    rw [hcomp, ← MvPolynomial.map_map, hg_eq, map_mul, map_C]
    have hcgL : algebraMap cd.F cd.L (algebraMap cd.R cd.F cg) ≠ 0 := fun h0 =>
      hcgF_ne ((algebraMap cd.F cd.L).injective (h0.trans (map_zero _).symm))
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr hcgL).map C)).mpr hgL_irr
  have htop := cd.genYZ_birational_F.2.2
  have hx_mem : cd.coordX cd.F cd.fF_irred ∈ cd.F⟮cd.genY, cd.genZ⟯ := by rw [htop]; trivial
  have hy_mem : cd.coordY cd.F cd.fF_irred ∈ cd.F⟮cd.genY, cd.genZ⟯ := by rw [htop]; trivial
  obtain ⟨N1a, Q1a, hQ1a, hx_eq⟩ := (mem_adjoin_pair_iff_exists_div cd.genY cd.genZ _).mp hx_mem
  obtain ⟨N2a, Q2a, hQ2a, hy_eq⟩ := (mem_adjoin_pair_iff_exists_div cd.genY cd.genZ _).mp hy_mem
  let QF : MvPolynomial (Fin 2) cd.F := Q1a * Q2a
  let N1F : MvPolynomial (Fin 2) cd.F := N1a * Q2a
  let N2F : MvPolynomial (Fin 2) cd.F := N2a * Q1a
  have hQF_ne : aeval ![cd.genY, cd.genZ] QF ≠ 0 := by
    simp only [QF, map_mul]; exact mul_ne_zero hQ1a hQ2a
  have hN1F_eq : aeval ![cd.genY, cd.genZ] N1F = cd.coordX cd.F cd.fF_irred * aeval ![cd.genY, cd.genZ] QF := by
    simp only [N1F, QF, map_mul, hx_eq]; field_simp [hQ1a]
  have hN2F_eq : aeval ![cd.genY, cd.genZ] N2F = cd.coordY cd.F cd.fF_irred * aeval ![cd.genY, cd.genZ] QF := by
    simp only [N2F, QF, map_mul, hy_eq]; field_simp [hQ2a]
  obtain ⟨cQ, fQ, hcQ_ne, hfQ⟩ := clear_denom_mvPoly_finset (R := cd.R) (F := cd.F)
    (Finset.univ : Finset (Fin 3)) ![QF, N1F, N2F]
  let Q : MvPolynomial (Fin 2) cd.R := fQ 0
  let N1 : MvPolynomial (Fin 2) cd.R := fQ 1
  let N2 : MvPolynomial (Fin 2) cd.R := fQ 2
  have hcQF_ne : algebraMap cd.R cd.F cQ ≠ 0 := fun h0 =>
    hcQ_ne (IsFractionRing.injective cd.R cd.F (h0.trans (map_zero _).symm))
  have hQ_map : MvPolynomial.map (algebraMap cd.R cd.F) Q = C (algebraMap cd.R cd.F cQ) * QF :=
    hfQ 0 (Finset.mem_univ 0)
  have hN1_map : MvPolynomial.map (algebraMap cd.R cd.F) N1 = C (algebraMap cd.R cd.F cQ) * N1F :=
    hfQ 1 (Finset.mem_univ 1)
  have hN2_map : MvPolynomial.map (algebraMap cd.R cd.F) N2 = C (algebraMap cd.R cd.F cQ) * N2F :=
    hfQ 2 (Finset.mem_univ 2)
  have hQ_ev_ne : aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) Q) ≠ 0 := by
    rw [hQ_map, map_mul, aeval_C]
    exact mul_ne_zero (fun h0 => hcQF_ne ((algebraMap cd.F _).injective (h0.trans (map_zero _).symm))) hQF_ne
  have hN1_ev : aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) N1) =
      cd.coordX cd.F cd.fF_irred * aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) Q) := by
    rw [hN1_map, hQ_map]
    conv_lhs => rw [map_mul, aeval_C, hN1F_eq]
    conv_rhs => rw [map_mul, aeval_C]
    ring
  have hN2_ev : aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) N2) =
      cd.coordY cd.F cd.fF_irred * aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) Q) := by
    rw [hN2_map, hQ_map]
    conv_lhs => rw [map_mul, aeval_C, hN2F_eq]
    conv_rhs => rw [map_mul, aeval_C]
    ring
  let Nq : ℕ := max Q.totalDegree (max N1.totalDegree N2.totalDegree)
  let Np : ℕ := max cd.fR.totalDegree (max cd.DR.totalDegree (max cd.Ynum.totalDegree cd.Znum.totalDegree))
  have hNq_Q : Q.totalDegree ≤ Nq := le_max_left _ _
  have hNq_N1 : N1.totalDegree ≤ Nq := le_trans (le_max_left _ _) (le_max_right _ _)
  have hNq_N2 : N2.totalDegree ≤ Nq := le_trans (le_max_right _ _) (le_max_right _ _)
  have hNp_f : cd.fR.totalDegree ≤ Np := le_max_left _ _
  have hNp_D : cd.DR.totalDegree ≤ Np := le_trans (le_max_left _ _) (le_max_right _ _)
  have hNp_Y : cd.Ynum.totalDegree ≤ Np :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hNp_Z : cd.Znum.totalDegree ≤ Np :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hDR_map : MvPolynomial.map (algebraMap cd.R cd.F) cd.DR = fE cd.F cd.D := cd.DR_map_F
  have hfR_map : MvPolynomial.map (algebraMap cd.R cd.F) cd.fR = fE cd.F cd.l := cd.fR_map_F
  have hDF_ne : cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR) ≠ 0 := by
    rw [hDR_map]; exact cd.evalC_D_ne_zero cd.F cd.fF_irred
  have hvecP : ![aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred]
        (MvPolynomial.map (algebraMap cd.R cd.F) cd.Ynum) /
        aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred]
          (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR),
      aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred]
        (MvPolynomial.map (algebraMap cd.R cd.F) cd.Znum) /
        aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred]
          (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR)] = ![cd.genY, cd.genZ] := by
    funext i; fin_cases i
    · exact cd.genY_eq_div.symm
    · exact cd.genZ_eq_div.symm
  have hvecQ : ![aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) N1) /
        aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) Q),
      aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) N2) /
        aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) Q)] =
      ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred] := by
    funext i; fin_cases i
    · rw [hN1_ev, mul_div_cancel_right₀ _ hQ_ev_ne]; rfl
    · rw [hN2_ev, mul_div_cancel_right₀ _ hQ_ev_ne]; rfl
  have clear_fR (T : MvPolynomial (Fin 2) cd.R)
      (hT : cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) T) = 0) :
      ∃ c H : _, c ≠ 0 ∧ C c * T = cd.fR * H := by
    obtain ⟨HF, hHF⟩ := (cd.evalPoly_eq_zero_iff cd.F cd.fF_irred _).mp hT
    obtain ⟨c, H, hc_ne, hH⟩ := clear_denom_mvPoly_frac (R := cd.R) (F := cd.F) HF
    refine ⟨c, H, hc_ne, ?_⟩
    apply MvPolynomial.map_injective (algebraMap cd.R cd.F) (IsFractionRing.injective cd.R cd.F)
    rw [map_mul, map_C, map_mul, hH, hfR_map, hHF]; ring
  have clear_g (T : MvPolynomial (Fin 2) cd.R)
      (hT : aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) T) = 0) :
      ∃ c H : _, c ≠ 0 ∧ C c * T = g * H := by
    obtain ⟨HF, hHF⟩ := hgF_ker _ hT
    obtain ⟨c, H, hc_ne, hH⟩ := clear_denom_mvPoly_frac (R := cd.R) (F := cd.F) HF
    refine ⟨c * cg, H, mul_ne_zero hc_ne hcg_ne, ?_⟩
    apply MvPolynomial.map_injective (algebraMap cd.R cd.F) (IsFractionRing.injective cd.R cd.F)
    simp only [map_mul, map_C]
    rw [hg_eq, hH, hHF]; ring
  -- 6 divisibility relations
  obtain ⟨c1, H1, hc1, hdiv1⟩ := clear_fR (pullWith cd.n g cd.DR cd.Ynum cd.Znum) (by
    rw [map_pullWith]
    change aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred] _ = 0
    rw [aeval_pullWith cd.n _ _ _ _ hg_deg.le _ hDF_ne, hvecP, hg_eq, map_mul, hgF_eval, mul_zero, mul_zero])
  obtain ⟨c2, H2, hc2, hdiv2⟩ := clear_fR
      (pullWith Nq N1 cd.DR cd.Ynum cd.Znum - X 0 * pullWith Nq Q cd.DR cd.Ynum cd.Znum) (by
    rw [map_sub, map_mul, map_X, map_pullWith, map_pullWith]
    change aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred] _ = 0
    rw [map_sub, map_mul, aeval_X, Matrix.cons_val_zero,
      aeval_pullWith Nq _ _ _ _ ((totalDegree_map _ N1).trans hNq_N1) _ hDF_ne,
      aeval_pullWith Nq _ _ _ _ ((totalDegree_map _ Q).trans hNq_Q) _ hDF_ne,
      hvecP, hN1_ev]
    ring)
  obtain ⟨c3, H3, hc3, hdiv3⟩ := clear_fR
      (pullWith Nq N2 cd.DR cd.Ynum cd.Znum - X 1 * pullWith Nq Q cd.DR cd.Ynum cd.Znum) (by
    rw [map_sub, map_mul, map_X, map_pullWith, map_pullWith]
    change aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred] _ = 0
    rw [map_sub, map_mul, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      aeval_pullWith Nq _ _ _ _ ((totalDegree_map _ N2).trans hNq_N2) _ hDF_ne,
      aeval_pullWith Nq _ _ _ _ ((totalDegree_map _ Q).trans hNq_Q) _ hDF_ne,
      hvecP, hN2_ev]
    ring)
  obtain ⟨c4, H4, hc4, hdiv4⟩ := clear_g (pullWith Np cd.fR Q N1 N2) (by
    rw [map_pullWith, aeval_pullWith Np _ _ _ _ ((totalDegree_map _ cd.fR).trans hNp_f) _ hQ_ev_ne,
      hvecQ, hfR_map]
    change _ * cd.evalPoly cd.F cd.fF_irred (fE cd.F cd.l) = 0
    rw [(cd.evalPoly_eq_zero_iff cd.F cd.fF_irred _).mpr dvd_rfl, mul_zero])
  obtain ⟨c5, H5, hc5, hdiv5⟩ := clear_g
      (pullWith Np cd.Ynum Q N1 N2 - X 0 * pullWith Np cd.DR Q N1 N2) (by
    rw [map_sub, map_mul, map_X, map_pullWith, map_pullWith, map_sub, map_mul, aeval_X,
      Matrix.cons_val_zero,
      aeval_pullWith Np _ _ _ _ ((totalDegree_map _ cd.Ynum).trans hNp_Y) _ hQ_ev_ne,
      aeval_pullWith Np _ _ _ _ ((totalDegree_map _ cd.DR).trans hNp_D) _ hQ_ev_ne,
      hvecQ]
    have hmul : aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred]
          (MvPolynomial.map (algebraMap cd.R cd.F) cd.Ynum) =
        cd.genY * aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred]
          (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR) :=
      (div_eq_iff hDF_ne).mp cd.genY_eq_div.symm
    rw [hmul]; ring)
  obtain ⟨c6, H6, hc6, hdiv6⟩ := clear_g
      (pullWith Np cd.Znum Q N1 N2 - X 1 * pullWith Np cd.DR Q N1 N2) (by
    rw [map_sub, map_mul, map_X, map_pullWith, map_pullWith, map_sub, map_mul, aeval_X,
      Matrix.cons_val_one, Matrix.cons_val_fin_one,
      aeval_pullWith Np _ _ _ _ ((totalDegree_map _ cd.Znum).trans hNp_Z) _ hQ_ev_ne,
      aeval_pullWith Np _ _ _ _ ((totalDegree_map _ cd.DR).trans hNp_D) _ hQ_ev_ne,
      hvecQ]
    have hmul : aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred]
          (MvPolynomial.map (algebraMap cd.R cd.F) cd.Znum) =
        cd.genZ * aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred]
          (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR) :=
      (div_eq_iff hDF_ne).mp cd.genZ_eq_div.symm
    rw [hmul]; ring)
  have hvanish := cd.vanish_of_pullWith_dvd g hg_degR c1 H1 hc1 hdiv1
  obtain ⟨uStar, bStar, hbStar, huStar_ne⟩ := cd.exists_uStar_bStar Q Nq hNq_Q hQ_ev_ne
  exact ⟨{
    g := g, Q := Q, N1 := N1, N2 := N2, Nq := Nq, Np := Np,
    hNq_Q := hNq_Q, hNq_N1 := hNq_N1, hNq_N2 := hNq_N2,
    hNp_f := hNp_f, hNp_D := hNp_D, hNp_Y := hNp_Y, hNp_Z := hNp_Z,
    hg_deg := hg_deg, hg_degR := hg_degR, hg_irrL := hg_irrL,
    hvanish := hvanish,
    c1 := c1, c2 := c2, c3 := c3, c4 := c4, c5 := c5, c6 := c6,
    H1 := H1, H2 := H2, H3 := H3, H4 := H4, H5 := H5, H6 := H6,
    hc1 := hc1, hc2 := hc2, hc3 := hc3, hc4 := hc4, hc5 := hc5, hc6 := hc6,
    hdiv1 := hdiv1, hdiv2 := hdiv2, hdiv3 := hdiv3,
    hdiv4 := hdiv4, hdiv5 := hdiv5, hdiv6 := hdiv6,
    uStar := uStar, bStar := bStar, hbStar := hbStar, huStar_ne := huStar_ne
  }⟩

end CurveData

end Conjectures.CenterManuscripts.ModelProjectionEquation

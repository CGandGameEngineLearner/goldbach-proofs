import Mathlib
import Conjectures.CenterManuscripts.FieldSmoothRationalInfinite
import Conjectures.CenterManuscripts.FieldSmoothReduction

/- SPDX-License-Identifier: Apache-2.0 -/
/-
Smooth base-field point search and anisotropic conic obstruction certification
for geometrically integral, geometrically rational affine plane curves over
number fields, assuming a diagonal conic solubility oracle.
Reuses verified modules FieldPlaceAffineModel, FieldSmoothRationalInfinite,
FieldSmoothReduction, FieldSystemWitness, and FieldAnisotropicMerge.
-/

namespace FieldSmoothConic

open MvPolynomial
open scoped nonZeroDivisors

noncomputable section

private lemma irred_of_map {K : Type} [Field K] (p : MvPolynomial (Fin 2) K)
    (hi : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p)) :
    Irreducible p := by
  let f := algebraMap K (AlgebraicClosure K)
  have reflect (q : MvPolynomial (Fin 2) K) (hq : IsUnit (MvPolynomial.map f q)) : IsUnit q := by
    obtain ⟨h₁, h₂⟩ := isUnit_iff_totalDegree_of_isReduced.mp hq
    rw [coeff_map, isUnit_iff_ne_zero, map_ne_zero_iff _ f.injective] at h₁
    rw [totalDegree_eq_zero_iff_eq_C, coeff_map, ← map_C] at h₂
    exact isUnit_iff_eq_C_of_isReduced.mpr
      ⟨_, isUnit_iff_ne_zero.mpr h₁, map_injective f f.injective h₂⟩
  refine ⟨fun hu => hi.not_isUnit (hu.map _), fun a b he => ?_⟩
  rw [he, map_mul] at hi
  exact (hi.isUnit_or_isUnit rfl).imp (reflect a) (reflect b)

private lemma plane_kernel {K L : Type} [Field K] [Field L] [Algebra K L]
    (p : MvPolynomial (Fin 2) K) (v : Fin 2 → L)
    (hi : Irreducible p) (hp : aeval v p = 0) (hv : ∃ i, Transcendental K (v i))
    (q : MvPolynomial (Fin 2) K) (hq : aeval v q = 0) : p ∣ q := by
  let R := MvPolynomial (Fin 2) K
  let I := Ideal.span ({p} : Set R)
  have : I.IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  let π := Ideal.Quotient.mk I
  let f : (R ⧸ I) →ₐ[K] L := Ideal.Quotient.liftₐ I (aeval v) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, hp, zero_mul])
  have eq (a : R) : f (π a) = aeval v a := rfl
  by_contra h
  have hq0 : π q ≠ 0 := fun hh => h (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hh))
  let J := Ideal.span ({π q} : Set (R ⧸ I))
  have small : Module.Finite K ((R ⧸ I) ⧸ J) := by
    apply (Module.finite_iff_krullDimLE_zero (R := K) (A := ((R ⧸ I) ⧸ J))).mpr
    rw [Ring.krullDimLE_iff, Nat.cast_zero]
    have a := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hi.ne_zero)
    have b := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hq0)
    have hd : ringKrullDim R = 2 := by
      unfold R
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDimZero_iff_ringKrullDim_eq_zero.mp (inferInstance : Ring.KrullDimLE 0 K)]
      norm_num [Nat.card_eq_fintype_card]
    have cancel : ∀ x y : WithBot ℕ∞, x + 1 ≤ y + 1 → x ≤ y :=
      fun _ _ => (WithBot.add_le_add_iff_right' (c := 1)
        (show (1 : WithBot ℕ∞) ≠ ⊥ from @WithBot.coe_ne_bot ℕ∞ 1)
        (fun e => ENat.one_ne_top (WithBot.coe_injective e))).mp
    apply cancel
    apply cancel
    exact (add_le_add b le_rfl).trans (a.trans (by rw [hd]; norm_num))
  let g : ((R ⧸ I) ⧸ J) →ₐ[K] L := Ideal.Quotient.liftₐ J f (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, eq, hq, zero_mul])
  obtain ⟨i, hi'⟩ := hv
  have halg : IsAlgebraic K (Ideal.Quotient.mk J (π (X i))) :=
    isAlgebraic_iff_isIntegral.mpr (Algebra.IsIntegral.isIntegral _)
  apply hi'
  rw [← aeval_X (R := K) v i]
  exact halg.algHom g

private lemma anisotropic_of_no_affine_sol {K : Type} [Field K] [CharZero K]
    {r s : K} (hr : r ≠ 0) (hno : ¬ ∃ x y : K, x ^ 2 - r * y ^ 2 = s) :
    ∀ x y z : K, -x ^ 2 + r * y ^ 2 + s * z ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  intro x y z h
  by_cases hz : z = 0
  · subst hz
    have hxy : x ^ 2 = r * y ^ 2 := by linear_combination -h
    by_cases hy : y = 0
    · subst hy
      have hx : x = 0 := by simpa using hxy
      exact ⟨hx, rfl, rfl⟩
    · exfalso
      apply hno
      let t : K := x / y
      have ht2 : t ^ 2 = r := by
        dsimp [t]
        field_simp [hy]
        linear_combination hxy
      have ht : t ≠ 0 := fun h0 => hr (by rw [← ht2, h0]; norm_num)
      refine ⟨(s + 1) / 2, (s - 1) / (2 * t), ?_⟩
      rw [← ht2]
      field_simp [ht]
      ring
  · exfalso
    apply hno
    refine ⟨x / z, y / z, ?_⟩
    field_simp [hz]
    linear_combination -h

private lemma degreeOf_eq_zero_iff_pderiv_eq_zero {K : Type} [Field K] [CharZero K]
    (i : Fin 2) (p : MvPolynomial (Fin 2) K) :
    p.degreeOf i = 0 ↔ pderiv i p = 0 := by
  classical
  constructor
  · intro hdeg
    ext n
    rw [coeff_pderiv]
    have hcoeff : p.coeff (n + Finsupp.single i 1) = 0 := by
      by_contra hc
      have hle := le_degreeOf_of_mem_support i (mem_support_iff.mpr hc)
      rw [hdeg] at hle
      simp at hle
    simp [hcoeff]
  · intro hpd
    rw [degreeOf_eq_sup]
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro m hm
    by_contra hne
    have hmi : m i ≠ 0 := by omega
    let n := m - Finsupp.single i 1
    have hsum : n + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hmi
    have hzero : (pderiv i p).coeff n = 0 := by simp [hpd]
    rw [coeff_pderiv, hsum] at hzero
    have hnz : p.coeff m ≠ 0 := mem_support_iff.mp hm
    have hsucc : ((n i : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n i)
    exact mul_ne_zero hnz hsucc hzero

private lemma not_dvd_of_bezout_pderiv {K : Type} [Field K] [CharZero K]
    {f D A_c B_c E : MvPolynomial (Fin 2) K} {j : Fin 2}
    (hE_ne : E ≠ 0) (hbez : A_c * D + B_c * f = E)
    (hE_pd : pderiv j E = 0) (hf_pd : pderiv j f ≠ 0) :
    ¬ f ∣ D := by
  rintro ⟨q, rfl⟩
  have hE_eq : E = f * (A_c * q + B_c) := by rw [← hbez]; ring
  have hf_ne : f ≠ 0 := fun h0 => hE_ne (by rw [hE_eq, h0, zero_mul])
  have hq_ne : A_c * q + B_c ≠ 0 := fun h0 => hE_ne (by rw [hE_eq, h0, mul_zero])
  have hdegE : E.degreeOf j = 0 := (degreeOf_eq_zero_iff_pderiv_eq_zero j E).mpr hE_pd
  have hdegf : f.degreeOf j ≠ 0 := fun h0 => hf_pd ((degreeOf_eq_zero_iff_pderiv_eq_zero j f).mp h0)
  rw [hE_eq, degreeOf_mul_eq hf_ne hq_ne] at hdegE
  omega

private def toPP (K : Type) [Field K] : MvPolynomial (Fin 2) K →+* Polynomial (Polynomial K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X, Polynomial.X]

private def fromPP (K : Type) [Field K] : Polynomial (Polynomial K) →+* MvPolynomial (Fin 2) K :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

private lemma toPP_eval₂_X0 {K : Type} [Field K] (r : Polynomial K) :
    toPP K (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) r) = Polynomial.C r := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    simp only [map_mul, map_pow, toPP, eval₂Hom_C, eval₂Hom_X', RingHom.comp_apply,
      Matrix.cons_val_zero]
    rw [← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]

private lemma toPP_fromPP {K : Type} [Field K] (q : Polynomial (Polynomial K)) :
    toPP K (fromPP K q) = q := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add, hp, hr]
  | monomial n r =>
    rw [fromPP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
      toPP_eval₂_X0]
    have hX1 : toPP K (X 1) = Polynomial.X := by simp [toPP]
    rw [hX1, Polynomial.C_mul_X_pow_eq_monomial]

private lemma fromPP_toPP {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) :
    fromPP K (toPP K p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [toPP, fromPP]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    fin_cases i <;> simp [toPP, fromPP]

private def mvEquivPolyPoly (K : Type) [Field K] :
    MvPolynomial (Fin 2) K ≃+* Polynomial (Polynomial K) where
  toFun := toPP K
  invFun := fromPP K
  left_inv := fromPP_toPP
  right_inv := toPP_fromPP
  map_mul' := (toPP K).map_mul
  map_add' := (toPP K).map_add

private lemma irred_map_ringEquiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) {a : R} (ha : Irreducible a) : Irreducible (e a) := by
  refine ⟨fun hu => ha.not_isUnit (by simpa using hu.map e.symm), fun x y hxy => ?_⟩
  have h : a = e.symm x * e.symm y := by
    have := congrArg e.symm hxy
    simpa using this
  exact (ha.isUnit_or_isUnit h).imp
    (fun hx => by simpa using hx.map e) (fun hy => by simpa using hy.map e)

private lemma pderiv_one_fromPP_C {K : Type} [Field K] (r : Polynomial K) :
    pderiv 1 (fromPP K (Polynomial.C r)) = 0 := by
  rw [fromPP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    simp only [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_pow,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero]

private lemma clear_denom_poly {K : Type} [Field K] (h : Polynomial (RatFunc K)) :
    ∃ (d : Polynomial K) (hR : Polynomial (Polynomial K)),
      d ≠ 0 ∧
      Polynomial.C (algebraMap (Polynomial K) (RatFunc K) d) * h =
        hR.map (algebraMap (Polynomial K) (RatFunc K)) := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, pR, hd₁, hpR⟩ := hp
    obtain ⟨d₂, qR, hd₂, hqR⟩ := hq
    refine ⟨d₁ * d₂, Polynomial.C d₂ * pR + Polynomial.C d₁ * qR, mul_ne_zero hd₁ hd₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul]
    linear_combination
      Polynomial.C (algebraMap (Polynomial K) (RatFunc K) d₂) * hpR +
      Polynomial.C (algebraMap (Polynomial K) (RatFunc K) d₁) * hqR
  | monomial n x =>
    refine ⟨x.denom, Polynomial.monomial n x.num, RatFunc.denom_ne_zero x, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
    congr 1
    have hd : algebraMap (Polynomial K) (RatFunc K) x.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr
        (RatFunc.denom_ne_zero x)
    calc
      algebraMap (Polynomial K) (RatFunc K) x.denom * x =
          algebraMap (Polynomial K) (RatFunc K) x.denom *
            (algebraMap (Polynomial K) (RatFunc K) x.num /
              algebraMap (Polynomial K) (RatFunc K) x.denom) := by
        rw [RatFunc.num_div_denom]
      _ = algebraMap (Polynomial K) (RatFunc K) x.num := mul_div_cancel₀ _ hd

private lemma exists_bezout_of_not_dvd_y {K : Type} [Field K] [CharZero K]
    {f D : MvPolynomial (Fin 2) K} (hf : Irreducible f) (hf1 : pderiv 1 f ≠ 0)
    (hndvd : ¬ f ∣ D) :
    ∃ A_c B_c E : MvPolynomial (Fin 2) K,
      E ≠ 0 ∧ pderiv 1 E = 0 ∧ A_c * D + B_c * f = E := by
  classical
  let e := mvEquivPolyPoly K
  let fR : Polynomial (Polynomial K) := e f
  let dR : Polynomial (Polynomial K) := e D
  have hfR : Irreducible fR := irred_map_ringEquiv e hf
  have hdeg_pos : fR.natDegree ≠ 0 := by
    intro h0
    have hC : fR = Polynomial.C (fR.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hf_eq : f = fromPP K (Polynomial.C (fR.coeff 0)) := by
      have := congrArg e.symm hC
      simpa [e, fR, mvEquivPolyPoly, fromPP_toPP] using this
    exact hf1 (hf_eq.symm ▸ pderiv_one_fromPP_C (fR.coeff 0))
  have hprim : fR.IsPrimitive := by
    intro r hr
    obtain ⟨q, hq⟩ := hr
    rcases hfR.isUnit_or_isUnit hq with hCr | hqu
    · exact Polynomial.isUnit_C.mp hCr
    · exfalso
      have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
      have hle : fR.natDegree ≤ (Polynomial.C r).natDegree + q.natDegree := by
        rw [hq]; exact Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_C, hq0, add_zero] at hle
      exact hdeg_pos (Nat.eq_zero_of_le_zero hle)
  let ι : Polynomial (Polynomial K) →+* Polynomial (RatFunc K) :=
    Polynomial.mapRingHom (algebraMap (Polynomial K) (RatFunc K))
  have hι_inj : Function.Injective ι :=
    Polynomial.map_injective _ (IsFractionRing.injective (Polynomial K) (RatFunc K))
  have hfL : Irreducible (ι fR) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp hfR
  have hndvdL : ¬ ι fR ∣ ι dR := by
    rintro ⟨h, hh⟩
    obtain ⟨c, hR, hc, hch⟩ := clear_denom_poly h
    have heq : ι (Polynomial.C c * dR) = ι (fR * hR) := by
      change (Polynomial.C c * dR).map (algebraMap (Polynomial K) (RatFunc K)) =
        (fR * hR).map (algebraMap (Polynomial K) (RatFunc K))
      simp only [Polynomial.map_mul, Polynomial.map_C]
      change Polynomial.C (algebraMap (Polynomial K) (RatFunc K) c) * ι dR =
        ι fR * hR.map (algebraMap (Polynomial K) (RatFunc K))
      rw [hh, ← hch]
      ring
    have hdvdR : fR ∣ Polynomial.C c * dR := ⟨hR, hι_inj heq⟩
    have hprime : Prime fR := UniqueFactorizationMonoid.irreducible_iff_prime.mp hfR
    rcases hprime.dvd_or_dvd hdvdR with hdvdC | hdvdD
    · obtain ⟨u, hu⟩ := hdvdC
      have hCc_ne : (Polynomial.C c : Polynomial (Polynomial K)) ≠ 0 :=
        Polynomial.C_ne_zero.mpr hc
      have hu_ne : u ≠ 0 := fun h0 => hCc_ne (by rw [hu, h0, mul_zero])
      have hdeg := congrArg Polynomial.natDegree hu
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hfR.ne_zero hu_ne] at hdeg
      omega
    · obtain ⟨u, hu⟩ := hdvdD
      apply hndvd
      refine ⟨e.symm u, ?_⟩
      have := congrArg e.symm hu
      simpa [dR, fR] using this
  have hcop : IsCoprime (ι fR) (ι dR) := by
    let g := EuclideanDomain.gcd (ι fR) (ι dR)
    have hgf : g ∣ ι fR := EuclideanDomain.gcd_dvd_left (ι fR) (ι dR)
    have hgd : g ∣ ι dR := EuclideanDomain.gcd_dvd_right (ι fR) (ι dR)
    obtain ⟨q, hq⟩ := hgf
    have hgu : IsUnit g := by
      rcases hfL.isUnit_or_isUnit hq with h1 | h2
      · exact h1
      · exfalso
        apply hndvdL
        obtain ⟨u, hu⟩ := h2.exists_right_inv
        have hfg : ι fR ∣ g := ⟨u, by rw [hq, mul_assoc, hu, mul_one]⟩
        exact dvd_trans hfg hgd
    obtain ⟨invg, hinvg⟩ := hgu.exists_right_inv
    refine ⟨EuclideanDomain.gcdA (ι fR) (ι dR) * invg,
      EuclideanDomain.gcdB (ι fR) (ι dR) * invg, ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab (ι fR) (ι dR)
    linear_combination -invg * hab + hinvg
  obtain ⟨vL, uL, huv⟩ := hcop
  obtain ⟨c₁, uR, hc₁, huR⟩ := clear_denom_poly uL
  obtain ⟨c₂, vR, hc₂, hvR⟩ := clear_denom_poly vL
  have hbezL : ι (Polynomial.C c₂ * uR * dR + Polynomial.C c₁ * vR * fR) =
      ι (Polynomial.C (c₁ * c₂)) := by
    have hmap (q : Polynomial (Polynomial K)) :
        ι q = q.map (algebraMap (Polynomial K) (RatFunc K)) := rfl
    rw [hmap, hmap]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul]
    rw [← hmap dR, ← hmap fR, ← huR, ← hvR]
    linear_combination
      Polynomial.C (algebraMap (Polynomial K) (RatFunc K) c₁) *
      Polynomial.C (algebraMap (Polynomial K) (RatFunc K) c₂) * huv
  have hbezR : (Polynomial.C c₂ * uR) * dR + (Polynomial.C c₁ * vR) * fR =
      Polynomial.C (c₁ * c₂) := hι_inj hbezL
  refine ⟨e.symm (Polynomial.C c₂ * uR), e.symm (Polynomial.C c₁ * vR),
    e.symm (Polynomial.C (c₁ * c₂)), ?_, ?_, ?_⟩
  · intro h0
    have hC0 : (Polynomial.C (c₁ * c₂) : Polynomial (Polynomial K)) = 0 := by
      have := congrArg e h0
      simpa using this
    exact mul_ne_zero hc₁ hc₂ (Polynomial.C_eq_zero.mp hC0)
  · exact pderiv_one_fromPP_C (c₁ * c₂)
  · have := congrArg e.symm hbezR
    simpa [dR, fR] using this

private lemma pderiv_rename_swap {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) :
    pderiv 1 (rename (Equiv.swap (0 : Fin 2) 1) p) =
      rename (Equiv.swap (0 : Fin 2) 1) (pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · simp [hp]
    · simp [pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), hp]

private lemma exists_bezout_of_not_dvd {K : Type} [Field K] [CharZero K]
    {f D : MvPolynomial (Fin 2) K} (hf : Irreducible f) (hndvd : ¬ f ∣ D) :
    ∃ (axis : Bool) (A_c B_c E : MvPolynomial (Fin 2) K),
      E ≠ 0 ∧ A_c * D + B_c * f = E ∧
      (if axis then pderiv 0 E = 0 ∧ pderiv 0 f ≠ 0
       else pderiv 1 E = 0 ∧ pderiv 1 f ≠ 0) := by
  by_cases hf1 : pderiv 1 f ≠ 0
  · obtain ⟨A_c, B_c, E, hE, hE1, hbez⟩ := exists_bezout_of_not_dvd_y hf hf1 hndvd
    exact ⟨false, A_c, B_c, E, hE, hbez, by simp [hE1, hf1]⟩
  · push Not at hf1
    have hf0 : pderiv 0 f ≠ 0 := by
      intro hf0
      have hd0 := (degreeOf_eq_zero_iff_pderiv_eq_zero 0 f).mpr hf0
      have hd1 := (degreeOf_eq_zero_iff_pderiv_eq_zero 1 f).mpr hf1
      have hvars : f.vars = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        apply mem_vars_iff_degreeOf_ne_zero.mp hi
        fin_cases i
        · exact hd0
        · exact hd1
      have hC := vars_eq_empty_iff_eq_C.mp hvars
      have hnz : f.coeff 0 ≠ 0 := fun h0 => hf.ne_zero (by rw [hC, h0, map_zero])
      exact hf.not_isUnit (isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_iff_ne_zero.mpr hnz, hC⟩)
    let sw := renameEquiv K (Equiv.swap (0 : Fin 2) 1)
    have hsw_inv : ∀ q : MvPolynomial (Fin 2) K, sw (sw q) = q := by
      intro q
      change rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) q) = q
      rw [rename_rename]
      have hcomp : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = id := by
        funext i; exact Equiv.swap_apply_self _ _ _
      rw [hcomp, rename_id]
      rfl
    have hswf : Irreducible (sw f) := irred_map_ringEquiv sw.toRingEquiv hf
    have hswf1 : pderiv 1 (sw f) ≠ 0 := by
      intro h0
      rw [show sw f = rename (Equiv.swap (0 : Fin 2) 1) f from rfl, pderiv_rename_swap] at h0
      exact hf0 (sw.injective (h0.trans (map_zero _).symm))
    have hswndvd : ¬ sw f ∣ sw D := by
      rintro ⟨q, hq⟩
      apply hndvd
      refine ⟨sw q, ?_⟩
      have := congrArg sw hq
      rw [map_mul, hsw_inv, hsw_inv] at this
      exact this
    obtain ⟨A_c, B_c, E, hE, hE1, hbez⟩ := exists_bezout_of_not_dvd_y hswf hswf1 hswndvd
    refine ⟨true, sw A_c, sw B_c, sw E, ?_, ?_, ?_⟩
    · intro h0
      exact hE (sw.injective (h0.trans (map_zero _).symm))
    · have := congrArg sw hbez
      rw [map_add, map_mul, map_mul, hsw_inv, hsw_inv] at this
      exact this
    · refine ⟨?_, hf0⟩
      apply sw.injective
      rw [map_zero]
      change rename (Equiv.swap (0 : Fin 2) 1) (pderiv 0 (sw E)) = 0
      rw [← pderiv_rename_swap]
      change pderiv 1 (sw (sw E)) = 0
      rw [hsw_inv, hE1]

private lemma smooth_nonempty_of_infinite {K : Type} [Field K] [NumberField K]
    (f : MvPolynomial (Fin 2) K)
    (hf : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f))
    (hinf : {u : K × K | aeval ![u.1, u.2] f = 0}.Infinite) :
    ∃ u : K × K, aeval ![u.1, u.2] f = 0 ∧ ∃ i : Fin 2, aeval ![u.1, u.2] (pderiv i f) ≠ 0 := by
  obtain ⟨h, c, u, v, w, b, d, hn, hfix, hsing, havoid⟩ := SmoothCertificate.certificate f hf
  have hsound := SmoothCertificate.sound f h c u v w b d hf hn hfix hsing havoid
  let q := aeval ![X 0, C c + h * X 1] f
  have hqinf : (SmoothCertificate.locus q).Infinite := hsound.2.2.mp hinf
  obtain ⟨⟨x, y⟩, hxy⟩ := hqinf.nonempty
  have hfeval (a b' : K) : aeval ![a, b'] h = aeval ![a, (0 : K)] h := by
    conv_lhs => rw [hfix]
    rw [comp_aeval_apply]
    have hc : (fun i => aeval ![a, b'] (![X 0, (0 : MvPolynomial (Fin 2) K)] i)) = ![a, (0 : K)] := by
      funext i; fin_cases i <;> simp
    rw [hc]
  let m : K := aeval ![x, (0 : K)] h
  let t : K := c + m * y
  have hqt : aeval ![x, y] q = aeval ![x, t] f := by
    dsimp only [q]
    rw [comp_aeval_apply]
    have hc : (fun i => aeval ![x, y] (![X 0, C c + h * X 1] i)) = ![x, t] := by
      funext i
      fin_cases i
      · simp
      · change aeval ![x, y] (C c + h * X 1) = t
        rw [map_add, map_mul, aeval_C, aeval_X, hfeval x y]
        rfl
    rw [hc]
  have hft : aeval ![x, t] f = 0 := hqt.symm.trans hxy
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hfc : aeval ![x, c] f = 0 := by
      have ht_eq : t = c := by simp [t, hm0]
      rwa [ht_eq] at hft
    have h1 := congrArg (aeval ![x, (0 : K)]) havoid
    have hc : (fun i => aeval ![x, (0 : K)] (![X 0, C c] i : MvPolynomial (Fin 2) K)) = ![x, c] := by
      funext i; fin_cases i <;> simp
    rw [map_one, map_add, map_mul, map_mul, comp_aeval_apply, hc, hfc, mul_zero, add_zero] at h1
    change (1 : K) = aeval ![x, (0 : K)] b * m at h1
    rw [hm0, mul_zero] at h1
    exact one_ne_zero h1
  refine ⟨(x, t), hft, ?_⟩
  by_contra hall
  push Not at hall
  have h0 := congrArg (aeval ![x, t]) hsing
  rw [hfeval x t, map_add, map_add, map_mul, map_mul, map_mul, hft, hall 0, hall 1,
    mul_zero, mul_zero, mul_zero, add_zero, add_zero] at h0
  exact hm_ne h0

private lemma no_smooth_point_of_obstructs {K : Type} [Field K] [CharZero K]
    (f : MvPolynomial (Fin 2) K)
    (hf : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f))
    (v : FieldSmoothRatInf.Chart K) (hv : aeval v f = 0)
    (ht : ∃ i, Transcendental (FieldSmoothRatInf.AC K) (v i))
    (hob : FieldSmoothRatInf.obstructs (FieldSmoothRatInf.coords v))
    (u : K × K) (hu : aeval ![u.1, u.2] f = 0)
    (hsm : ∃ i : Fin 2, aeval ![u.1, u.2] (pderiv i f) ≠ 0) : False := by
  have hfirr : Irreducible f := irred_of_map f hf
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {f}
  have : I.IsPrime := (Ideal.span_singleton_prime hfirr.ne_zero).mpr hfirr.prime
  let R := MvPolynomial (Fin 2) K ⧸ I
  let q : MvPolynomial (Fin 2) K →ₐ[K] R := Ideal.Quotient.mkₐ K I
  let x : Fin 2 → R := fun i => q (X i)
  have gen : Algebra.adjoin K (Set.range x) = ⊤ := by
    change Algebra.adjoin K (Set.range (q ∘ X)) = ⊤
    rw [Set.range_comp, ← AlgHom.map_adjoin, adjoin_range_X]
    apply top_unique
    intro a _
    obtain ⟨r, hr⟩ := Ideal.Quotient.mkₐ_surjective K I a
    exact ⟨r, Algebra.mem_top, hr⟩
  let fv : R →ₐ[K] FieldSmoothRatInf.Geo K := Ideal.Quotient.liftₐ I (aeval v) (fun r hr => by
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [map_mul, hv, zero_mul])
  have hfv (i : Fin 2) : fv (x i) = v i := by
    change aeval v (X i : MvPolynomial (Fin 2) K) = v i
    exact aeval_X _ _
  have tr : ¬ (IsAlgebraic K (x 0) ∧ IsAlgebraic K (x 1)) := by
    rintro ⟨h0, h1⟩
    obtain ⟨i, hti⟩ := ht
    have hxi : IsAlgebraic K (x i) := by fin_cases i <;> assumption
    have hviK : IsAlgebraic K (v i) := by
      rw [← hfv i]
      exact hxi.algHom fv
    exact hti (hviK.ringHom_of_comp_eq (algebraMap K (FieldSmoothRatInf.AC K))
      (RingHom.id (FieldSmoothRatInf.Geo K)) (algebraMap K (FieldSmoothRatInf.AC K)).injective
      (RingHom.ext fun c => by
        change algebraMap (FieldSmoothRatInf.AC K) (FieldSmoothRatInf.Geo K)
            (algebraMap K (FieldSmoothRatInf.AC K) c) =
          algebraMap K (FieldSmoothRatInf.Geo K) c
        rw [← IsScalarTower.algebraMap_apply K (FieldSmoothRatInf.AC K) (FieldSmoothRatInf.Geo K)]))
  have ep : aeval x f = 0 := by
    change aeval (fun i => q (X i)) f = 0
    rw [← comp_aeval_apply, aeval_X_left_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
  let F := FractionRing R
  let j := IsScalarTower.toAlgHom K R F
  let y : Fin 2 → F := fun i => j (x i)
  have yp : aeval ![y 0, y 1] f = 0 := by
    have eq : ![y 0, y 1] = fun i => j (x i) := by funext i; fin_cases i <;> rfl
    rw [eq, ← comp_aeval_apply, ep, map_zero]
  have down (i : Fin 2) (h : IsAlgebraic K (y i)) : IsAlgebraic K (x i) := by
    obtain ⟨r, hr, er⟩ := h
    refine ⟨r, hr, IsFractionRing.injective R F ?_⟩
    change j (Polynomial.aeval (x i) r) = j 0
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    exact er
  have yt : ¬ (IsAlgebraic K (y 0) ∧ IsAlgebraic K (y 1)) :=
    fun h => tr ⟨down 0 h.1, down 1 h.2⟩
  let z : Fin 2 → K := ![u.1, u.2]
  have van : ∀ r ∈ I, aeval z r = 0 := by
    intro r hr
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [map_mul, hu, zero_mul]
  let e : R →ₐ[K] K := Ideal.Quotient.liftₐ I (aeval z) van
  have ex : e ∘ x = z := by
    funext i
    change aeval z (X i : MvPolynomial (Fin 2) K) = _
    exact aeval_X _ _
  have reg : ∃ i : Fin 2, aeval (e ∘ x) (pderiv i f) ≠ 0 := by
    rw [ex]
    exact hsm
  obtain ⟨t, ht0, he0, hdiv⟩ := FAff.localParam x gen tr e f ep reg
  obtain ⟨w, hw, hval, ρ, _⟩ := FAff.liftPlace (F := F) e t ht0 he0 hdiv
  exact FieldSmoothRatInf.place_excludes_obstructs f hf v hv ht (y 0) (y 1) yp yt ⟨w, hw, hval⟩ ρ hob

section SearchEngine

open Computable

abbrev A := List ℚ
abbrev P := List (A × ℕ × ℕ)
abbrev TriA := A × A × A
abbrev ObsWitness := (A × A) × (List P × Bool × ℕ)
abbrev Trial := Bool × (A × A) × ObsWitness

def encTriA (x : TriA) : ℕ :=
  @Encodable.encode TriA (inferInstance : Primcodable TriA).toEncodable x

def encBool (b : Bool) : ℕ :=
  @Encodable.encode Bool (inferInstance : Primcodable Bool).toEncodable b

private lemma exists_conic_code {f : TriA →. Bool} (hf : Partrec f) :
    ∃ code : Nat.Partrec.Code,
      ∀ (x : TriA) (b : Bool),
        b ∈ f x ↔ ∃ k : ℕ, code.evaln k (encTriA x) = some (encBool b) := by
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp hf
  refine ⟨code, fun x b => ?_⟩
  have heval : code.eval (encTriA x) = (f x).map encBool := by
    rw [hcode]
    change Part.bind (@Encodable.decode TriA (inferInstance : Primcodable TriA).toEncodable
      (encTriA x)) (fun a => (f a).map encBool) = (f x).map encBool
    rw [encTriA, @Encodable.encodek TriA (inferInstance : Primcodable TriA).toEncodable x]
    simp
  constructor
  · intro hb
    have hm : encBool b ∈ code.eval (encTriA x) := by
      rw [heval]
      exact Part.mem_map encBool hb
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hm
    exact ⟨k, Option.mem_def.mp hk⟩
  · rintro ⟨k, hk⟩
    have hm : encBool b ∈ code.eval (encTriA x) :=
      Nat.Partrec.Code.evaln_complete.mpr ⟨k, Option.mem_def.mpr hk⟩
    rw [heval] at hm
    obtain ⟨b', hb', hbe⟩ := (Part.mem_map_iff encBool).mp hm
    have heq : b' = b :=
      @Encodable.encode_injective Bool (inferInstance : Primcodable Bool).toEncodable _ _ hbe
    exact heq ▸ hb'

def smoothTest (l : A) (p : P) (u : A × A) : Bool :=
  FieldSysCommon.evalZero l p u.1 u.2 &&
  !(FieldSysCommon.evalZero l (SmoothCertificate.dx p) u.1 u.2 &&
    FieldSysCommon.evalZero l (SmoothCertificate.dy p) u.1 u.2)

def obsTest (code : Nat.Partrec.Code) (z : A × P → Bool)
    (inp : A × P) (w : ObsWitness) : Bool :=
  let l := inp.1
  let p := inp.2
  let b := w.1.1
  let c := w.1.2
  let ps := w.2.1
  let D := ps.getD 0 []
  let Nx := ps.getD 1 []
  let Ny := ps.getD 2 []
  let Qdiv := ps.getD 3 []
  let Acof := ps.getD 4 []
  let Bcof := ps.getD 5 []
  let Epol := ps.getD 6 []
  let axis := w.2.2.1
  let steps := w.2.2.2
  let conicLHS :=
    FieldAnisotropicMergeAux.times Nx Nx ++
    FieldAnisotropicMergeAux.scale (-1)
      (FieldAnisotropicMergeAux.scaleA b (FieldAnisotropicMergeAux.times Ny Ny)) ++
    FieldAnisotropicMergeAux.scale (-1)
      (FieldAnisotropicMergeAux.scaleA c (FieldAnisotropicMergeAux.times D D))
  let conicRHS := FieldAnisotropicMergeAux.times Qdiv p
  let bezLHS :=
    FieldAnisotropicMergeAux.times Acof D ++ FieldAnisotropicMergeAux.times Bcof p
  (!FieldSysCommon.isZeroA l b) &&
  (!FieldSysCommon.isZeroA l c) &&
  z (l, SmoothCertificate.difference conicLHS conicRHS) &&
  (!z (l, Epol)) &&
  z (l, SmoothCertificate.difference bezLHS Epol) &&
  (cond axis
    (z (l, SmoothCertificate.dx Epol) && !z (l, SmoothCertificate.dx p))
    (z (l, SmoothCertificate.dy Epol) && !z (l, SmoothCertificate.dy p))) &&
  decide (code.evaln steps (encTriA (l, b, c)) = some (encBool false))

def trialTest (code : Nat.Partrec.Code) (z : A × P → Bool)
    (inp : A × P) (t : Trial) : Bool :=
  cond t.1 (smoothTest inp.1 inp.2 t.2.1) (obsTest code z inp t.2.2)

def extract (t : Trial) : Option (A × A) :=
  cond t.1 (some t.2.1) none

private lemma extractC : Computable extract :=
  Computable.cond fst (Primrec.option_some.to_comp.comp (fst.comp snd)) (const none)

private lemma smoothTestC : Computable (fun t : (A × P) × (A × A) => smoothTest t.1.1 t.1.2 t.2) := by
  let T := (A × P) × (A × A)
  have hl : Computable (fun t : T => t.1.1) := fst.comp fst
  have hp : Computable (fun t : T => t.1.2) := snd.comp fst
  have hu : Computable (fun t : T => t.2) := snd
  have hev0 := FieldSysCommon.evalZeroC.comp (hl.pair (hp.pair hu))
  have hevx := FieldSysCommon.evalZeroC.comp (hl.pair ((SmoothCertificate.dxC.comp hp).pair hu))
  have hevy := FieldSysCommon.evalZeroC.comp (hl.pair ((SmoothCertificate.dyC.comp hp).pair hu))
  have hcomb := Primrec.and.to_comp.comp hev0
    (Primrec.not.to_comp.comp (Primrec.and.to_comp.comp hevx hevy))
  exact hcomb.of_eq fun _ => rfl

private lemma obsTestC (code : Nat.Partrec.Code) {z : A × P → Bool} (cz : Computable z) :
    Computable (fun t : (A × P) × ObsWitness => obsTest code z t.1 t.2) := by
  let T := (A × P) × ObsWitness
  have hl : Computable (fun t : T => t.1.1) := fst.comp fst
  have hp : Computable (fun t : T => t.1.2) := snd.comp fst
  have hb : Computable (fun t : T => t.2.1.1) := fst.comp (fst.comp snd)
  have hc : Computable (fun t : T => t.2.1.2) := snd.comp (fst.comp snd)
  have hps : Computable (fun t : T => t.2.2.1) := fst.comp (snd.comp snd)
  have hpick (i : ℕ) : Computable (fun t : T => t.2.2.1.getD i []) :=
    (Primrec.list_getD ([] : P)).to_comp.comp hps (const i)
  have hD := hpick 0
  have hNx := hpick 1
  have hNy := hpick 2
  have hQdiv := hpick 3
  have hAcof := hpick 4
  have hBcof := hpick 5
  have hEpol := hpick 6
  have haxis : Computable (fun t : T => t.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hsteps : Computable (fun t : T => t.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hdiff {f g : T → P} (hf : Computable f) (hg : Computable g) :
      Computable (fun t : T => SmoothCertificate.difference (f t) (g t)) :=
    list_append.comp hf (FieldAnisotropicMergeAux.scaleC.comp (const (-1)) hg)
  have hconicLHS : Computable (fun t : T =>
      FieldAnisotropicMergeAux.times (t.2.2.1.getD 1 []) (t.2.2.1.getD 1 []) ++
      FieldAnisotropicMergeAux.scale (-1)
        (FieldAnisotropicMergeAux.scaleA t.2.1.1
          (FieldAnisotropicMergeAux.times (t.2.2.1.getD 2 []) (t.2.2.1.getD 2 []))) ++
      FieldAnisotropicMergeAux.scale (-1)
        (FieldAnisotropicMergeAux.scaleA t.2.1.2
          (FieldAnisotropicMergeAux.times (t.2.2.1.getD 0 []) (t.2.2.1.getD 0 [])))) :=
    list_append.comp
      (list_append.comp
        (FieldAnisotropicMergeAux.timesC.comp hNx hNx)
        (FieldAnisotropicMergeAux.scaleC.comp (const (-1))
          (FieldAnisotropicMergeAux.scaleAC.comp hb
            (FieldAnisotropicMergeAux.timesC.comp hNy hNy))))
      (FieldAnisotropicMergeAux.scaleC.comp (const (-1))
        (FieldAnisotropicMergeAux.scaleAC.comp hc
          (FieldAnisotropicMergeAux.timesC.comp hD hD)))
  have hconicRHS : Computable (fun t : T =>
      FieldAnisotropicMergeAux.times (t.2.2.1.getD 3 []) t.1.2) :=
    FieldAnisotropicMergeAux.timesC.comp hQdiv hp
  have hbezLHS : Computable (fun t : T =>
      FieldAnisotropicMergeAux.times (t.2.2.1.getD 4 []) (t.2.2.1.getD 0 []) ++
      FieldAnisotropicMergeAux.times (t.2.2.1.getD 5 []) t.1.2) :=
    list_append.comp
      (FieldAnisotropicMergeAux.timesC.comp hAcof hD)
      (FieldAnisotropicMergeAux.timesC.comp hBcof hp)
  have hb_nz := Primrec.not.to_comp.comp (FieldSysCommon.isZeroAC.comp hl hb)
  have hc_nz := Primrec.not.to_comp.comp (FieldSysCommon.isZeroAC.comp hl hc)
  have hconic_ok := cz.comp (hl.pair (hdiff hconicLHS hconicRHS))
  have hE_nz := Primrec.not.to_comp.comp (cz.comp (hl.pair hEpol))
  have hbez_ok := cz.comp (hl.pair (hdiff hbezLHS hEpol))
  have haxis_ok := Computable.cond haxis
    (Primrec.and.to_comp.comp
      (cz.comp (hl.pair (SmoothCertificate.dxC.comp hEpol)))
      (Primrec.not.to_comp.comp (cz.comp (hl.pair (SmoothCertificate.dxC.comp hp)))))
    (Primrec.and.to_comp.comp
      (cz.comp (hl.pair (SmoothCertificate.dyC.comp hEpol)))
      (Primrec.not.to_comp.comp (cz.comp (hl.pair (SmoothCertificate.dyC.comp hp)))))
  have henc : Computable (fun t : T => encTriA (t.1.1, t.2.1.1, t.2.1.2)) :=
    (Primrec.encode (α := TriA)).to_comp.comp (hl.pair (hb.pair hc))
  have hevaln_raw : Primrec (fun p : ℕ × ℕ => code.evaln p.1 p.2) :=
    Nat.Partrec.Code.primrec_evaln.comp ((Primrec.fst.pair (Primrec.const code)).pair Primrec.snd)
  have hevaln : Computable (fun t : T =>
      decide (code.evaln t.2.2.2.2 (encTriA (t.1.1, t.2.1.1, t.2.1.2)) = some (encBool false))) :=
    Primrec.eq.decide.to_comp.comp
      (hevaln_raw.to_comp.comp (hsteps.pair henc))
      (const (some (encBool false)))
  have hcomb :=
    Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp
        (Primrec.and.to_comp.comp
          (Primrec.and.to_comp.comp
            (Primrec.and.to_comp.comp
              (Primrec.and.to_comp.comp hb_nz hc_nz)
              hconic_ok)
            hE_nz)
          hbez_ok)
        haxis_ok)
      hevaln
  exact hcomb.of_eq fun _ => rfl

private lemma trialTestC (code : Nat.Partrec.Code) {z : A × P → Bool} (cz : Computable z) :
    Computable₂ (trialTest code z) :=
  ((Computable.cond (fst.comp snd)
    (smoothTestC.comp (fst.pair (fst.comp (snd.comp snd))))
    ((obsTestC code cz).comp (fst.pair (snd.comp (snd.comp snd))))).of_eq fun _ => rfl).to₂

private lemma smoothTest_iff {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (hmin : minpoly ℚ a = FieldSysCommon.pol l) (p : P) (u : A × A) :
    smoothTest l p u = true ↔
      aeval ![FieldSysCommon.val a u.1, FieldSysCommon.val a u.2] (SmoothCertificate.H a p) = 0 ∧
      ∃ i : Fin 2,
        aeval ![FieldSysCommon.val a u.1, FieldSysCommon.val a u.2]
          (pderiv i (SmoothCertificate.H a p)) ≠ 0 := by
  have hev (q : P) : FieldSysCommon.evalZero l q u.1 u.2 = true ↔
      aeval ![FieldSysCommon.val a u.1, FieldSysCommon.val a u.2] (SmoothCertificate.H a q) = 0 := by
    rw [FieldSysCommon.evalZero_iff a hmin q u.1 u.2,
      SmoothCertificate.Hval a q (FieldSysCommon.val a u.1, FieldSysCommon.val a u.2)]
    rfl
  simp only [smoothTest, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, hev, SmoothCertificate.H_dx, SmoothCertificate.H_dy]
  constructor
  · rintro ⟨h0, hna⟩
    refine ⟨h0, ?_⟩
    by_contra hall
    push Not at hall
    exact hna ⟨hall 0, hall 1⟩
  · rintro ⟨h0, ⟨i, hi⟩⟩
    refine ⟨h0, fun ⟨h1, h2⟩ => ?_⟩
    fin_cases i
    · exact hi h1
    · exact hi h2

private lemma obsTest_spec {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (hmin : minpoly ℚ a = FieldSysCommon.pol l)
    (code : Nat.Partrec.Code) (z : A × P → Bool)
    (hz : ∀ q : P, z (l, q) = true ↔ SmoothCertificate.H a q = 0)
    (p : P) (w : ObsWitness) :
    obsTest code z (l, p) w = true ↔
      let b := w.1.1
      let c := w.1.2
      let ps := w.2.1
      let D := ps.getD 0 []
      let Nx := ps.getD 1 []
      let Ny := ps.getD 2 []
      let Qdiv := ps.getD 3 []
      let Acof := ps.getD 4 []
      let Bcof := ps.getD 5 []
      let Epol := ps.getD 6 []
      let axis := w.2.2.1
      let steps := w.2.2.2
      FieldSysCommon.val a b ≠ 0 ∧
      FieldSysCommon.val a c ≠ 0 ∧
      SmoothCertificate.H a Nx ^ 2 -
        C (FieldSysCommon.val a b) * SmoothCertificate.H a Ny ^ 2 -
        C (FieldSysCommon.val a c) * SmoothCertificate.H a D ^ 2 =
        SmoothCertificate.H a Qdiv * SmoothCertificate.H a p ∧
      SmoothCertificate.H a Epol ≠ 0 ∧
      SmoothCertificate.H a Acof * SmoothCertificate.H a D +
        SmoothCertificate.H a Bcof * SmoothCertificate.H a p = SmoothCertificate.H a Epol ∧
      (if axis then
        pderiv 0 (SmoothCertificate.H a Epol) = 0 ∧ pderiv 0 (SmoothCertificate.H a p) ≠ 0
       else
        pderiv 1 (SmoothCertificate.H a Epol) = 0 ∧ pderiv 1 (SmoothCertificate.H a p) ≠ 0) ∧
      code.evaln steps (encTriA (l, b, c)) = some (encBool false) := by
  have hdiff (r s : P) :
      z (l, SmoothCertificate.difference r s) = true ↔
        SmoothCertificate.H a r = SmoothCertificate.H a s := by
    rw [hz, SmoothCertificate.difference, SmoothCertificate.H_append, SmoothCertificate.H_scale,
      ← sub_eq_add_neg, sub_eq_zero]
  have hnzP (q : P) : (!z (l, q)) = true ↔ SmoothCertificate.H a q ≠ 0 := by
    simpa using not_congr (hz q)
  have hnzA (v : A) : (!FieldSysCommon.isZeroA l v) = true ↔ FieldSysCommon.val a v ≠ 0 := by
    simpa using not_congr (FieldSysCommon.isZeroA_iff a hmin v)
  have hval_eq (v : A) : SmoothCertificate.val a v = FieldSysCommon.val a v := rfl
  have hcond : ∀ (axis : Bool) (Epol : P),
      (cond axis
        (z (l, SmoothCertificate.dx Epol) && !z (l, SmoothCertificate.dx p))
        (z (l, SmoothCertificate.dy Epol) && !z (l, SmoothCertificate.dy p))) = true ↔
      (if axis then
        pderiv 0 (SmoothCertificate.H a Epol) = 0 ∧ pderiv 0 (SmoothCertificate.H a p) ≠ 0
       else
        pderiv 1 (SmoothCertificate.H a Epol) = 0 ∧ pderiv 1 (SmoothCertificate.H a p) ≠ 0) := by
    intro axis Epol
    cases axis <;> simp [hz, hnzP, SmoothCertificate.H_dx, SmoothCertificate.H_dy]
  dsimp only [obsTest]
  simp only [Bool.and_eq_true, hnzA, hdiff, hnzP, hcond, decide_eq_true_eq,
    SmoothCertificate.H_append, SmoothCertificate.H_scale, SmoothCertificate.H_scaleA,
    SmoothCertificate.H_times, hval_eq, ← sq, ← sub_eq_add_neg]
  tauto

end SearchEngine

end

end FieldSmoothConic

set_option maxHeartbeats 800000 in
theorem Conjectures.CenterManuscripts.FieldSmoothPointFromConic : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H :=  fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); (∃ f : A × A × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ b c : A, val a b ≠ 0 → val a c ≠ 0 → ∃ r ∈ f (l,b,c), (r = true ↔ ∃ x y : K, x^2 - val a b * y^2 = val a c)) → (∃ f : A × P →. Option (A × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Par a p → ∃ r ∈ f (l,p), let Y := {u ∈ Z a p | ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0}; (r = none ↔ Y = ∅) ∧ ∀ t ∈ r, (val a t.1,val a t.2) ∈ Y)) := by
  classical
  intro A P pol valid val Z H Abs Par hConicEx
  obtain ⟨hConic, hConicRec, hConicSpec⟩ := hConicEx
  obtain ⟨code, hcode⟩ := FieldSmoothConic.exists_conic_code hConicRec
  obtain ⟨z, cz, sz⟩ := SmoothCertificate.identTest
  obtain ⟨seek, hseek_rec, hseek_spec⟩ :=
    FieldSysCommon.search (FieldSmoothConic.trialTestC code cz)
  refine ⟨fun inp => (seek inp).map FieldSmoothConic.extract,
    hseek_rec.map (FieldSmoothConic.extractC.comp Computable.snd).to₂, ?_⟩
  intro K _ _ a l hvalid p hAbs hPar
  let Y := {u ∈ Z a p | ∃ i : Fin 2, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0}
  have hZ_eq : ∀ u : K × K, u ∈ Z a p ↔ MvPolynomial.aeval ![u.1, u.2] (H a p) = 0 := by
    intro u
    change _ ↔ MvPolynomial.aeval ![u.1, u.2] (SmoothCertificate.H a p) = 0
    rw [SmoothCertificate.Hval]
    rfl
  have hY_eq : ∀ u : K × K, u ∈ Y ↔
      MvPolynomial.aeval ![u.1, u.2] (SmoothCertificate.H a p) = 0 ∧
      ∃ i : Fin 2, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i (SmoothCertificate.H a p)) ≠ 0 := by
    intro u
    exact and_congr (hZ_eq u) Iff.rfl
  have hobs_sound : ∀ w : FieldSmoothConic.ObsWitness,
      FieldSmoothConic.obsTest code z (l, p) w = true → Y = ∅ := by
    intro w hw
    have hsp := (FieldSmoothConic.obsTest_spec a hvalid.1 code z (sz K a l hvalid) p w).mp hw
    obtain ⟨hb_ne, hc_ne, hconic_id, hE_ne, hbez_id, haxis_pd, hevaln⟩ := hsp
    let r : K := val a w.1.1
    let s : K := val a w.1.2
    have hf_false : false ∈ hConic (l, w.1.1, w.1.2) :=
      (hcode (l, w.1.1, w.1.2) false).mpr ⟨w.2.2.2, hevaln⟩
    obtain ⟨res, hres_mem, hres_iff⟩ := hConicSpec K a l hvalid w.1.1 w.1.2 hb_ne hc_ne
    have hres_false : res = false := Part.mem_unique hres_mem hf_false
    have hno_sol : ¬ ∃ x y : K, x ^ 2 - r * y ^ 2 = s := by
      intro hex
      have htrue := hres_iff.mpr hex
      rw [hres_false] at htrue
      exact Bool.false_ne_true htrue
    have haniso := FieldSmoothConic.anisotropic_of_no_affine_sol hb_ne hno_sol
    have hndvd : ¬ SmoothCertificate.H a p ∣ SmoothCertificate.H a (w.2.1.getD 0 []) := by
      cases hax : w.2.2.1
      · rw [hax] at haxis_pd
        exact FieldSmoothConic.not_dvd_of_bezout_pderiv hE_ne hbez_id haxis_pd.1 haxis_pd.2
      · rw [hax] at haxis_pd
        exact FieldSmoothConic.not_dvd_of_bezout_pderiv hE_ne hbez_id haxis_pd.1 haxis_pd.2
    obtain ⟨v, hv, -, ht⟩ := FieldSmoothRatInf.normalize (H a p) hPar
    have hfirr : Irreducible (H a p) := FieldSmoothConic.irred_of_map (H a p) hAbs
    have htK : ∃ i, Transcendental K (v i) := by
      obtain ⟨i, hti⟩ := ht
      refine ⟨i, fun ha => hti (ha.ringHom_of_comp_eq (algebraMap K (FieldSmoothRatInf.AC K))
        (RingHom.id (FieldSmoothRatInf.Geo K)) (algebraMap K (FieldSmoothRatInf.AC K)).injective
        (RingHom.ext fun c => by
          change algebraMap (FieldSmoothRatInf.AC K) (FieldSmoothRatInf.Geo K)
              (algebraMap K (FieldSmoothRatInf.AC K) c) =
            algebraMap K (FieldSmoothRatInf.Geo K) c
          rw [← IsScalarTower.algebraMap_apply K (FieldSmoothRatInf.AC K) (FieldSmoothRatInf.Geo K)]))⟩
    have hD_ne : MvPolynomial.aeval v (SmoothCertificate.H a (w.2.1.getD 0 [])) ≠ 0 :=
      fun h0 => hndvd (FieldSmoothConic.plane_kernel (H a p) v hfirr hv htK _ h0)
    let Xg : FieldSmoothRatInf.Geo K :=
      MvPolynomial.aeval v (SmoothCertificate.H a (w.2.1.getD 1 [])) /
      MvPolynomial.aeval v (SmoothCertificate.H a (w.2.1.getD 0 []))
    let Yg : FieldSmoothRatInf.Geo K :=
      MvPolynomial.aeval v (SmoothCertificate.H a (w.2.1.getD 2 [])) /
      MvPolynomial.aeval v (SmoothCertificate.H a (w.2.1.getD 0 []))
    have hXg_mem : Xg ∈ FieldSmoothRatInf.coords v :=
      (IntermediateField.mem_adjoin_range_iff K v Xg).mpr
        ⟨SmoothCertificate.H a (w.2.1.getD 1 []), SmoothCertificate.H a (w.2.1.getD 0 []), rfl⟩
    have hYg_mem : Yg ∈ FieldSmoothRatInf.coords v :=
      (IntermediateField.mem_adjoin_range_iff K v Yg).mpr
        ⟨SmoothCertificate.H a (w.2.1.getD 2 []), SmoothCertificate.H a (w.2.1.getD 0 []), rfl⟩
    have hconic_geo :
        -Xg ^ 2 + algebraMap K (FieldSmoothRatInf.Geo K) r * Yg ^ 2 +
          algebraMap K (FieldSmoothRatInf.Geo K) s = 0 := by
      have hev := congrArg (MvPolynomial.aeval v) hconic_id
      simp only [map_sub, map_pow, map_mul, MvPolynomial.aeval_C] at hev
      change (MvPolynomial.aeval v (SmoothCertificate.H a (w.2.1.getD 1 []))) ^ 2 -
          algebraMap K (FieldSmoothRatInf.Geo K) r *
            (MvPolynomial.aeval v (SmoothCertificate.H a (w.2.1.getD 2 []))) ^ 2 -
          algebraMap K (FieldSmoothRatInf.Geo K) s *
            (MvPolynomial.aeval v (SmoothCertificate.H a (w.2.1.getD 0 []))) ^ 2 =
          MvPolynomial.aeval v (SmoothCertificate.H a (w.2.1.getD 3 [])) *
            MvPolynomial.aeval v (H a p) at hev
      rw [hv, mul_zero] at hev
      dsimp only [Xg, Yg]
      field_simp [hD_ne]
      linear_combination -hev
    have hob : FieldSmoothRatInf.obstructs (FieldSmoothRatInf.coords v) :=
      ⟨r, s, Xg, Yg, hXg_mem, hYg_mem, haniso, hconic_geo⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hu0, husm⟩ := (hY_eq u).mp hu
    exact FieldSmoothConic.no_smooth_point_of_obstructs (H a p) hAbs v hv ht hob u hu0 husm
  have hex_trial : ∃ t : FieldSmoothConic.Trial,
      FieldSmoothConic.trialTest code z (l, p) t = true := by
    by_cases hY : Y = ∅
    · obtain ⟨v, hv, hfull, ht⟩ := FieldSmoothRatInf.normalize (H a p) hPar
      have hconst := FieldSmoothRatInf.constants_eq (H a p) hAbs hv ht
      have hns : ¬ FieldSmoothRatInf.splits (FieldSmoothRatInf.coords v) := by
        intro hsp
        obtain ⟨w₀, w₁, hw, htr⟩ := FieldSmoothRatInf.split_to_ratFunc (H a p) hv ht hsp
        have hinf := FieldSmoothRatInf.ratFunc_to_infinite
          (p.map fun t => (val a t.1, t.2.1, t.2.2)) w₀ w₁
          (by
            have hmap : ((p.map fun t => (val a t.1, t.2.1, t.2.2)).map fun t : K × ℕ × ℕ =>
                MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2).sum =
                H a p := by
              simp [H, List.map_map, Function.comp_def]
            rw [hmap]
            exact hw) htr
        have hinf' : {u : K × K | MvPolynomial.aeval ![u.1, u.2] (H a p) = 0}.Infinite := by
          have heq : {u : K × K | MvPolynomial.aeval ![u.1, u.2] (H a p) = 0} =
              {u : K × K | ((p.map fun t => (val a t.1, t.2.1, t.2.2)).map fun t : K × ℕ × ℕ =>
                t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2).sum = 0} := by
            ext u
            simp only [Set.mem_ofPred_eq]
            rw [← hZ_eq u]
            simp [Z, List.map_map, Function.comp_def]
          rwa [heq]
        obtain ⟨u, hu0, husm⟩ := FieldSmoothConic.smooth_nonempty_of_infinite (H a p) hAbs hinf'
        have huY : u ∈ Y := (hY_eq u).mpr ⟨hu0, husm⟩
        rw [hY] at huY
        exact huY
      obtain ⟨r, s, Xg, Yg, hXg, hYg, haniso, hconic_geo⟩ :=
        FieldSmoothRatInf.obstruction hfull hconst hns
      have hr_ne : r ≠ 0 := fun hr0 =>
        one_ne_zero (haniso 0 1 0 (by simp [hr0])).2.1
      have hs_ne : s ≠ 0 := fun hs0 =>
        one_ne_zero (haniso 0 0 1 (by simp [hs0])).2.2
      have hno_sol : ¬ ∃ x y : K, x ^ 2 - r * y ^ 2 = s := by
        rintro ⟨x, y, hxy⟩
        exact one_ne_zero (haniso x y 1 (by linear_combination -hxy)).2.2
      obtain ⟨b, hb⟩ := FieldSysCommon.val_onto a hvalid.2 r
      obtain ⟨c, hc⟩ := FieldSysCommon.val_onto a hvalid.2 s
      have hb_ne : val a b ≠ 0 := by
        change FieldSysCommon.val a b ≠ 0
        rw [hb]
        exact hr_ne
      have hc_ne : val a c ≠ 0 := by
        change FieldSysCommon.val a c ≠ 0
        rw [hc]
        exact hs_ne
      obtain ⟨res, hres_mem, hres_iff⟩ := hConicSpec K a l hvalid b c hb_ne hc_ne
      have hres_false : res = false := by
        cases res with
        | false => rfl
        | true =>
          exfalso
          apply hno_sol
          have hex := hres_iff.mp rfl
          rwa [show val a b = r from hb, show val a c = s from hc] at hex
      have hf_false : false ∈ hConic (l, b, c) := hres_false ▸ hres_mem
      obtain ⟨steps, hsteps⟩ := (hcode (l, b, c) false).mp hf_false
      have rep (g : FieldSmoothRatInf.Geo K) (hg : g ∈ FieldSmoothRatInf.coords v) :
          ∃ n d : MvPolynomial (Fin 2) K,
            MvPolynomial.aeval v d ≠ 0 ∧ MvPolynomial.aeval v n / MvPolynomial.aeval v d = g := by
        obtain ⟨n, d, hnd⟩ := (IntermediateField.mem_adjoin_range_iff K v g).mp hg
        by_cases hd0 : MvPolynomial.aeval v d = 0
        · refine ⟨0, 1, by simp, ?_⟩
          rw [hnd, hd0, div_zero, map_zero, zero_div]
        · exact ⟨n, d, hd0, hnd.symm⟩
      obtain ⟨n₁, d₁, hd₁, hnd₁⟩ := rep Xg hXg
      obtain ⟨n₂, d₂, hd₂, hnd₂⟩ := rep Yg hYg
      let D_mv : MvPolynomial (Fin 2) K := d₁ * d₂
      let Nx_mv : MvPolynomial (Fin 2) K := n₁ * d₂
      let Ny_mv : MvPolynomial (Fin 2) K := n₂ * d₁
      have hD_mv_ne : MvPolynomial.aeval v D_mv ≠ 0 := by
        simp only [D_mv, map_mul]
        exact mul_ne_zero hd₁ hd₂
      have hdiff_zero :
          MvPolynomial.aeval v
            (Nx_mv ^ 2 - MvPolynomial.C r * Ny_mv ^ 2 - MvPolynomial.C s * D_mv ^ 2) = 0 := by
        simp only [Nx_mv, Ny_mv, D_mv, map_sub, map_pow, map_mul, MvPolynomial.aeval_C]
        have hn₁ : MvPolynomial.aeval v n₁ = Xg * MvPolynomial.aeval v d₁ :=
          ((eq_div_iff hd₁).mp hnd₁.symm).symm
        have hn₂ : MvPolynomial.aeval v n₂ = Yg * MvPolynomial.aeval v d₂ :=
          ((eq_div_iff hd₂).mp hnd₂.symm).symm
        rw [hn₁, hn₂]
        linear_combination
          -(MvPolynomial.aeval v d₁) ^ 2 * (MvPolynomial.aeval v d₂) ^ 2 * hconic_geo
      have hfirr : Irreducible (H a p) := FieldSmoothConic.irred_of_map (H a p) hAbs
      have htK : ∃ i, Transcendental K (v i) := by
        obtain ⟨i, hti⟩ := ht
        refine ⟨i, fun ha => hti (ha.ringHom_of_comp_eq (algebraMap K (FieldSmoothRatInf.AC K))
          (RingHom.id (FieldSmoothRatInf.Geo K)) (algebraMap K (FieldSmoothRatInf.AC K)).injective
          (RingHom.ext fun x => by
            change algebraMap (FieldSmoothRatInf.AC K) (FieldSmoothRatInf.Geo K)
                (algebraMap K (FieldSmoothRatInf.AC K) x) =
              algebraMap K (FieldSmoothRatInf.Geo K) x
            rw [← IsScalarTower.algebraMap_apply K (FieldSmoothRatInf.AC K) (FieldSmoothRatInf.Geo K)]))⟩
      obtain ⟨Q_mv, hQ_mv⟩ := FieldSmoothConic.plane_kernel (H a p) v hfirr hv htK _ hdiff_zero
      have hndvd : ¬ H a p ∣ D_mv := by
        rintro ⟨q, hq⟩
        apply hD_mv_ne
        rw [hq, map_mul, hv, zero_mul]
      obtain ⟨axis, A_mv, B_mv, E_mv, hE_mv, hbez_mv, haxis_mv⟩ :=
        FieldSmoothConic.exists_bezout_of_not_dvd hfirr hndvd
      have cover := SmoothCertificate.ontoH a hvalid.2
      obtain ⟨D_p, hD_p⟩ := cover D_mv
      obtain ⟨Nx_p, hNx_p⟩ := cover Nx_mv
      obtain ⟨Ny_p, hNy_p⟩ := cover Ny_mv
      obtain ⟨Q_p, hQ_p⟩ := cover Q_mv
      obtain ⟨A_p, hA_p⟩ := cover A_mv
      obtain ⟨B_p, hB_p⟩ := cover B_mv
      obtain ⟨E_p, hE_p⟩ := cover E_mv
      let w : FieldSmoothConic.ObsWitness :=
        ((b, c), ([D_p, Nx_p, Ny_p, Q_p, A_p, B_p, E_p], axis, steps))
      refine ⟨(false, ([], []), w), ?_⟩
      change FieldSmoothConic.obsTest code z (l, p) w = true
      rw [FieldSmoothConic.obsTest_spec a hvalid.1 code z (sz K a l hvalid) p w]
      simp only [w, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [hb, hc, hD_p, hNx_p, hNy_p, hQ_p, hA_p, hB_p, hE_p]
      refine ⟨hr_ne, hs_ne, ?_, hE_mv, hbez_mv, haxis_mv, hsteps⟩
      rw [hQ_mv, mul_comm]
      rfl
    · have hne : Y.Nonempty := Set.nonempty_iff_ne_empty.mpr hY
      obtain ⟨⟨x₀, y₀⟩, huY⟩ := hne
      obtain ⟨u₁, hu₁⟩ := FieldSysCommon.val_onto a hvalid.2 x₀
      obtain ⟨u₂, hu₂⟩ := FieldSysCommon.val_onto a hvalid.2 y₀
      refine ⟨(true, (u₁, u₂), default), ?_⟩
      change FieldSmoothConic.smoothTest l p (u₁, u₂) = true
      rw [FieldSmoothConic.smoothTest_iff a hvalid.1 p (u₁, u₂)]
      rw [hu₁, hu₂]
      exact (hY_eq (x₀, y₀)).mp huY
  obtain ⟨t, ht_mem, ht_ok⟩ := hseek_spec (l, p) hex_trial
  refine ⟨FieldSmoothConic.extract t, Part.mem_map FieldSmoothConic.extract ht_mem, ?_⟩
  rcases t with ⟨flag, u, w⟩
  cases flag with
  | true =>
    change (some u = none ↔ Y = ∅) ∧ ∀ s ∈ some u, (val a s.1, val a s.2) ∈ Y
    have hsm : FieldSmoothConic.smoothTest l p u = true := ht_ok
    have huY : (val a u.1, val a u.2) ∈ Y :=
      (hY_eq (val a u.1, val a u.2)).mpr
        ((FieldSmoothConic.smoothTest_iff a hvalid.1 p u).mp hsm)
    refine ⟨?_, fun s hs => ?_⟩
    · constructor
      · intro h; cases h
      · intro h0
        rw [h0] at huY
        exact huY.elim
    · cases hs
      exact huY
  | false =>
    change (none = none ↔ Y = ∅) ∧ ∀ s ∈ (none : Option (A × A)), (val a s.1, val a s.2) ∈ Y
    have hY0 : Y = ∅ := hobs_sound w ht_ok
    exact ⟨⟨fun _ => hY0, fun _ => rfl⟩, fun _ hs => by cases hs⟩

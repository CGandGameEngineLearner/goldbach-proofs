import Mathlib
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Ring

/-! A_Loc is a finitely generated ring (Artin-Tate): Loc is integral over A_Loc. -/

open Polynomial NumberField

namespace COF
noncomputable section

theorem inv_eq' {R : Type*} [CommRing R] {a b c : R} (hb : b * a = 1) (hc : c * a = 1) :
    b = c := by
  calc b = b * (c * a) := by rw [hc, mul_one]
    _ = c * (b * a) := by ring
    _ = c := by rw [hb, mul_one]

theorem TT_num : TT = (219 * X : ℤ[X]) := by simp [TT]

theorem JJ_num (m : ℕ) : JJ m = 149 + (219 * X : ℤ[X]) ^ dd m := by simp [JJ, TT]

/-- the integer polynomial lifting 1/219 modulo J^3 -/
def rhoZ (m : ℕ) : ℤ[X] :=
  1510479 + 100 * X * (219 * X) ^ (dd m - 1) * (66603 + 447 * (219 * X) ^ dd m + (219 * X) ^ (2 * dd m))

theorem rhoZ_spec (m : ℕ) : 219 * rhoZ m = 1 + 100 * JJ m ^ 3 := by
  obtain ⟨d, hd⟩ : ∃ d, dd m = d + 1 := ⟨dd m - 1, by have := dd_pos m; omega⟩
  rw [JJ_num, rhoZ, hd, Nat.add_sub_cancel]
  ring

variable (K : Type*) [Field K] [NumberField K] (m : ℕ)

def ofZ : ℤ[X] →+* Loc K m :=
  (algebraMap (𝓞 K)[X] (Loc K m)).comp (Polynomial.mapRingHom (Int.castRingHom (𝓞 K)))

theorem ofZ_apply (p : ℤ[X]) : ofZ K m p = algebraMap (𝓞 K)[X] (Loc K m) (p.map (Int.castRingHom (𝓞 K))) := rfl

theorem psi_ofZ (p : ℤ[X]) : psi K m (ofZ K m p) = pi3 K m (p.map (Int.castRingHom K)) := by
  rw [ofZ_apply, psi_alg, toKX_intPoly]

theorem psi_ofZ_JJ : psi K m (ofZ K m (JJ m)) = jj K m := by rw [psi_ofZ]; rfl

theorem psi_ofZ_C (a : ℤ) : psi K m (ofZ K m (C a)) = cst K m (a : K) := by
  rw [psi_ofZ, Polynomial.map_C]; rfl

def rhoL : Loc K m := ofZ K m (rhoZ m)

theorem psi_rho : psi K m (rhoL K m) * 219 = 1 := by
  have h := congrArg (fun p => psi K m (ofZ K m p)) (rhoZ_spec m)
  simp only [map_mul, map_add, map_pow, map_one, map_ofNat, psi_ofZ_JJ, jj_cube] at h
  rw [rhoL, mul_comm, h]; ring

/-- a lift of 1/2 -/
def betaL : Loc K m :=
  ((gU K m)⁻¹ : (Loc K m)ˣ) * (1 + ofZ K m (JJ m) * ((gU K m)⁻¹ : (Loc K m)ˣ) +
    (ofZ K m (JJ m) * ((gU K m)⁻¹ : (Loc K m)ˣ)) ^ 2)

theorem psi_beta : psi K m (betaL K m) * cst K m 2 = 1 := by
  have hG : psi K m (gU K m : Loc K m) = cst K m 2 + jj K m := by rw [gU_val, psi_alg, pi3_gO]
  have hGG : psi K m (gU K m : Loc K m) * psi K m (((gU K m)⁻¹ : (Loc K m)ˣ) : Loc K m) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [hG] at hGG
  simp only [betaL, map_mul, map_add, map_pow, map_one, psi_ofZ_JJ]
  set Gi := psi K m (((gU K m)⁻¹ : (Loc K m)ˣ) : Loc K m)
  have h3 := jj_cube (K := K) (m := m)
  linear_combination (1 + jj K m * Gi + (jj K m * Gi) ^ 2) * hGG - Gi ^ 3 * h3

theorem cst_nat (n : ℕ) : cst K m (n : K) = (n : Q3 K m) := by simp [cst]

theorem prod_eps : ∏ i : Fin (m + 1), (eps i.val : K) = 3 ^ 12 := by
  rw [Fin.prod_univ_succ]
  simp [eps]
  norm_num

/-- a lift of 1/(2 * 3^12) -/
def rho2 : Loc K m := betaL K m * 73 ^ 12 * rhoL K m ^ 12

theorem psi_rho2 : psi K m (rho2 K m) * cst K m (2 * ∏ i : Fin (m + 1), (eps i.val : K)) = 1 := by
  rw [prod_eps, cst_mul, show ((3 : K) ^ 12) = ((3 ^ 12 : ℕ) : K) by push_cast; ring, cst_nat]
  have h1 := psi_beta K m
  have h2 := psi_rho K m
  simp only [rho2, map_mul, map_pow]
  have e : psi K m (betaL K m) * psi K m 73 ^ 12 * psi K m (rhoL K m) ^ 12 *
      (cst K m 2 * ((3 ^ 12 : ℕ) : Q3 K m)) =
      (psi K m (betaL K m) * cst K m 2) * (psi K m (rhoL K m) * (3 * psi K m 73)) ^ 12 := by
    push_cast; ring
  rw [e, h1, map_ofNat, show (3 : Q3 K m) * 73 = 219 by norm_num, h2]; ring

/-- the jet of F -/
theorem jet_F : IsJet (psi K m (algebraMap _ _ (FO K m))) (2 * ∏ i : Fin (m + 1), (eps i.val : K))
    (cst K m (1 / 2) + ∑ i : Fin (m + 1), 2 * pi3 K m (TK K ^ (3 ^ i.val))) := by
  rw [psi_alg, FO_eq, map_mul, map_mul, map_prod, map_prod]
  exact jet_mul (jet_gO K m) (jet_prod _ _ _ _ fun i _ => jet_fO K m i)

variable (H : Finset (MvPolynomial (Fin (m + 1)) ℤ))

theorem integral_mem (z : Loc K m) (hz : z ∈ ALoc K m H) : IsIntegral (ALoc K m H) z := by
  have := isIntegral_algebraMap (R := ALoc K m H) (A := Loc K m) (x := ⟨z, hz⟩)
  simpa using this

theorem ofZ_C_mem (a : ℤ) : ofZ K m (C a) ∈ ALoc K m H := cst_mem H _ _ (psi_ofZ_C K m a)

theorem integral_T : IsIntegral (ALoc K m H) (ofZ K m TT) := by
  have hv3 : ofZ K m (JJ m) ^ 3 ∈ ALoc K m H := ker_mem H _ (by rw [map_pow, psi_ofZ_JJ, jj_cube])
  have hv : IsIntegral (ALoc K m H) (ofZ K m (JJ m)) := by
    refine ⟨X ^ 3 - C ⟨_, hv3⟩, monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp
  have hT : ofZ K m TT ^ dd m = ofZ K m (JJ m) - ofZ K m (C 149) := by
    rw [JJ, ← map_pow, ← map_sub]; ring_nf
  have hd : IsIntegral (ALoc K m H) (ofZ K m TT ^ dd m) := by
    rw [hT]; exact hv.sub (integral_mem K m H _ (ofZ_C_mem K m H 149))
  exact IsIntegral.of_pow (dd_pos m) hd

theorem integral_S : IsIntegral (ALoc K m H) (ofZ K m X) := by
  have hT : ofZ K m TT = ofZ K m (C 219) * ofZ K m X := by rw [TT, map_mul]
  have hr := psi_rho K m
  have hmem : (1 - ofZ K m (C 219) * rhoL K m) * ofZ K m X ∈ ALoc K m H := by
    apply ker_mem
    rw [map_mul, map_sub, map_one, map_mul, psi_ofZ_C, mul_comm (cst K m _), Int.cast_ofNat,
      show cst K m (219 : K) = 219 by simpa using cst_nat K m 219, hr]
    ring
  have e : ofZ K m X = rhoL K m * ofZ K m TT + (1 - ofZ K m (C 219) * rhoL K m) * ofZ K m X := by
    rw [hT]; ring
  have hrm : rhoL K m ∈ ALoc K m H := by
    apply cst_mem H _ (1 / 219)
    apply inv_eq' hr
    rw [show (219 : Q3 K m) = cst K m 219 by simpa using (cst_nat K m 219).symm, ← cst_mul]
    norm_num [cst_one]
  rw [e]
  exact ((integral_mem K m H _ hrm).mul (integral_T K m H)).add (integral_mem K m H _ hmem)

theorem integral_poly (p : (𝓞 K)[X]) : IsIntegral (ALoc K m H) (algebraMap (𝓞 K)[X] (Loc K m) p) := by
  have hS : IsIntegral (ALoc K m H) (algebraMap (𝓞 K)[X] (Loc K m) X) := by
    simpa [ofZ_apply] using integral_S K m H
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact (integral_mem K m H _ (const_mem H a)).mul (hS.pow n)

theorem rho2_mem : rho2 K m ∈ ALoc K m H := by
  have hc : (2 * ∏ i : Fin (m + 1), (eps i.val : K)) ≠ 0 := by
    rw [prod_eps]; norm_num
  apply cst_mem H _ (2 * ∏ i : Fin (m + 1), (eps i.val : K))⁻¹
  apply inv_eq' (psi_rho2 K m)
  rw [← cst_mul, inv_mul_cancel₀ hc, cst_one]

theorem integral_Finv : IsIntegral (ALoc K m H) (IsLocalization.Away.invSelf (S := Loc K m) (FO K m)) := by
  set F := algebraMap (𝓞 K)[X] (Loc K m) (FO K m)
  set Fi := IsLocalization.Away.invSelf (S := Loc K m) (FO K m)
  have hF : F * Fi = 1 := IsLocalization.Away.mul_invSelf (FO K m)
  set N := 1 - F * rho2 K m
  have hN : psi K m N ^ 3 = 0 := by
    obtain ⟨R, hR⟩ := jet_F K m
    have h := psi_rho2 K m
    set P := cst K m (1 / 2) + ∑ i : Fin (m + 1), 2 * pi3 K m (TK K ^ (3 ^ i.val))
    have e : psi K m N = -(jj K m * (P + jj K m * R)) := by
      simp only [N, map_sub, map_one, map_mul]
      rw [hR]
      linear_combination (-(1 + jj K m * P + jj K m ^ 2 * R)) * h
    rw [e, show (-(jj K m * (P + jj K m * R))) ^ 3 = -(jj K m ^ 3 * (P + jj K m * R) ^ 3) by ring,
      jj_cube]; ring
  have e : Fi = rho2 K m * (1 + N + N ^ 2) + Fi * N ^ 3 := by
    simp only [N]
    linear_combination (rho2 K m * (1 + (1 - F * rho2 K m) + (1 - F * rho2 K m) ^ 2)) * hF
  have hmem : Fi * N ^ 3 ∈ ALoc K m H := ker_mem H _ (by rw [map_mul, map_pow, hN, mul_zero])
  have hNi : IsIntegral (ALoc K m H) N :=
    isIntegral_one.sub ((integral_poly K m H _).mul (integral_mem K m H _ (rho2_mem K m H)))
  rw [e]
  exact ((integral_mem K m H _ (rho2_mem K m H)).mul ((isIntegral_one.add hNi).add (hNi.pow 2))).add
    (integral_mem K m H _ hmem)

theorem integral_all (z : Loc K m) : IsIntegral (ALoc K m H) z := by
  obtain ⟨⟨p, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (FO K m)) z
  obtain ⟨n, hn⟩ := t.prop
  set Fi := IsLocalization.Away.invSelf (S := Loc K m) (FO K m)
  have hF : algebraMap (𝓞 K)[X] (Loc K m) (FO K m) * Fi = 1 := IsLocalization.Away.mul_invSelf (FO K m)
  have e : IsLocalization.mk' (Loc K m) p t = algebraMap (𝓞 K)[X] (Loc K m) p * Fi ^ n := by
    rw [IsLocalization.mk'_eq_iff_eq_mul, ← hn, map_pow, mul_assoc, ← mul_pow, mul_comm Fi, hF,
      one_pow, mul_one]
  show IsIntegral _ (IsLocalization.mk' (Loc K m) p t)
  rw [e]
  exact (integral_poly K m H p).mul ((integral_Finv K m H).pow n)

theorem ALoc_fg : (ALoc K m H).FG := by
  haveI : Algebra.IsIntegral (ALoc K m H) (Loc K m) := ⟨integral_all K m H⟩
  haveI : Algebra.FiniteType ℤ (𝓞 K) := inferInstance
  haveI : Algebra.FiniteType (𝓞 K)[X] (Loc K m) :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (FO K m)) _
  haveI : Algebra.FiniteType ℤ (Loc K m) :=
    Algebra.FiniteType.trans (S := (𝓞 K)[X]) inferInstance inferInstance
  haveI : Algebra.FiniteType (ALoc K m H) (Loc K m) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  haveI : Module.Finite (ALoc K m H) (Loc K m) := Algebra.IsIntegral.finite
  have := fg_of_fg_of_fg (A := ℤ) (B := ALoc K m H) (C := Loc K m)
    Algebra.FiniteType.out Module.Finite.fg_top Subtype.val_injective
  exact (Subalgebra.fg_top _).mp this

end
end COF

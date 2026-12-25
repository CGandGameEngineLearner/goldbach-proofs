import Mathlib
import Conjectures.CenterManuscripts.QuinticFieldNormalization.Polys

namespace QFN

open Polynomial
noncomputable section

/-! ### Section 5: `T`-variable polynomials, three jet quotients (`JetJ`, `Jet1`, `Jet2`), and `jetMapJ/1/2` -/

def toT (K : Type) [Field K] : (OK K)[X] →+* K[X] :=
  Polynomial.eval₂RingHom (C.comp (algebraMap (OK K) K)) (C (qInt : K)⁻¹ * X)

def z_T (K : Type) [Field K] (m : ℕ) : K[X] := 1 + X ^ dDeg m

def g_T (K : Type) [Field K] (m : ℕ) : K[X] := C 2 + z_T K m ^ 2

def tau1_T (K : Type) [Field K] (m : ℕ) : K[X] := 1 + z_T K m ^ 2

def tau2_T (K : Type) [Field K] (m : ℕ) : K[X] := z_T K m

def J_T (K : Type) [Field K] (m : ℕ) : K[X] := tau1_T K m * tau2_T K m

def V_T (K : Type) [Field K] (m : ℕ) : K[X] := tau1_T K m * tau2_T K m ^ 2

lemma toT_C (K : Type) [Field K] (z : OK K) : toT K (C z) = C (z : K) := by simp [toT]

lemma toT_mapOK_C (K : Type) [Field K] (z : ℤ) : toT K (mapOK K (C z)) = C (z : K) := by
  unfold mapOK; rw [coe_mapRingHom, Polynomial.map_C, toT_C]; simp

lemma toT_TPoly (K : Type) [Field K] [CharZero K] : toT K (mapOK K TPoly) = X := by
  unfold TPoly mapOK
  rw [coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_mul, toT_C]
  unfold toT; rw [coe_eval₂RingHom, eval₂_X, ← mul_assoc]
  have h1 : C ((qInt : ℤ) : K) * C (qInt : K)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (by unfold qInt; norm_num), map_one]
  simpa using congrArg (· * X) h1

lemma toT_zPoly (K : Type) [Field K] [CharZero K] (m : ℕ) :
    toT K (mapOK K (zPoly m)) = z_T K m := by
  unfold zPoly z_T
  rw [map_add, map_add, map_one, map_one, map_pow, map_pow, toT_TPoly]

lemma toT_gPoly (K : Type) [Field K] [CharZero K] (m : ℕ) :
    toT K (mapOK K (gPoly m)) = g_T K m := by
  unfold gPoly g_T
  rw [map_add, map_add, toT_mapOK_C, map_pow, map_pow, toT_zPoly]
  simp only [Int.cast_ofNat]

lemma toT_tau1Poly (K : Type) [Field K] [CharZero K] (m : ℕ) :
    toT K (mapOK K (tau1Poly m)) = tau1_T K m := by
  unfold tau1Poly tau1_T
  rw [map_sub, map_sub, map_one, map_one, toT_gPoly]
  unfold g_T
  rw [show (C (2 : K) : K[X]) = 2 from map_ofNat C 2]; ring

lemma toT_tau2Poly (K : Type) [Field K] [CharZero K] (m : ℕ) :
    toT K (mapOK K (tau2Poly m)) = tau2_T K m := toT_zPoly K m

lemma toT_JPoly (K : Type) [Field K] [CharZero K] (m : ℕ) :
    toT K (mapOK K (JPoly m)) = J_T K m := by
  unfold JPoly J_T
  rw [map_mul, map_mul, toT_tau1Poly, toT_tau2Poly]

lemma toT_VPoly (K : Type) [Field K] [CharZero K] (m : ℕ) :
    toT K (mapOK K (VPoly m)) = V_T K m := by
  unfold VPoly V_T tau2_T
  rw [map_mul, map_mul, toT_tau1Poly, map_pow, map_pow, toT_zPoly]

lemma toT_f0Poly (K : Type) [Field K] [CharZero K] (m : ℕ) :
    toT K (mapOK K (f0Poly m)) =
      C 2 + C 3 * J_T K m ^ 3 * X ^ (degF0 m - 9 * dDeg m) := by
  unfold f0Poly
  simp only [map_add, map_mul, map_pow, toT_mapOK_C, toT_JPoly, toT_TPoly, Int.cast_ofNat]

lemma toT_fPoly (K : Type) [Field K] [CharZero K] {m : ℕ} (i : Fin (m + 1)) :
    toT K (mapOK K (fPoly i)) =
      1 + C 3 * V_T K m * X ^ sExp i + C 3 * J_T K m ^ 3 * X ^ (degF i - 9 * dDeg m) := by
  unfold fPoly
  simp only [map_add, map_mul, map_pow, map_one, toT_mapOK_C, toT_VPoly, toT_JPoly, toT_TPoly, Int.cast_ofNat]

lemma g_T_eq_one_add_tau1 (K : Type) [Field K] (m : ℕ) : g_T K m = 1 + tau1_T K m := by
  unfold g_T tau1_T
  rw [show (C (2 : K) : K[X]) = 2 from map_ofNat C 2]; ring

lemma g_T_eq_two_add_tau2_sq (K : Type) [Field K] (m : ℕ) : g_T K m = C 2 + tau2_T K m ^ 2 := rfl

lemma V_T_eq_tau1_sq_sub_tau1 (K : Type) [Field K] (m : ℕ) :
    V_T K m = tau1_T K m ^ 2 - tau1_T K m := by
  unfold V_T tau1_T tau2_T; ring

lemma V_T_eq_tau2_sq_add_tau2_pow4 (K : Type) [Field K] (m : ℕ) :
    V_T K m = tau2_T K m ^ 2 + tau2_T K m ^ 4 := by
  unfold V_T tau1_T tau2_T; ring

lemma V_T_eq_J_mul_tau2 (K : Type) [Field K] (m : ℕ) :
    V_T K m = J_T K m * tau2_T K m := by
  unfold V_T J_T; ring

lemma tau2_T_monic (K : Type) [Field K] (m : ℕ) : (tau2_T K m).Monic := by
  unfold tau2_T z_T; rw [add_comm]; exact monic_X_pow_add_C 1 (dDeg_pos m).ne'

lemma natDegree_tau2_T (K : Type) [Field K] (m : ℕ) : (tau2_T K m).natDegree = dDeg m := by
  unfold tau2_T z_T
  rw [add_comm, show (1 : K[X]) = C 1 from rfl, natDegree_add_C, natDegree_X_pow]

lemma tau1_T_monic (K : Type) [Field K] (m : ℕ) : (tau1_T K m).Monic := by
  have h1 : (tau2_T K m ^ 2).Monic := (tau2_T_monic K m).pow 2
  have hpos : 0 < (tau2_T K m ^ 2).natDegree := by
    rw [natDegree_pow, natDegree_tau2_T]; have := dDeg_pos m; omega
  have hlt : (1 : K[X]).degree < (tau2_T K m ^ 2).degree := by
    rw [degree_one, degree_eq_natDegree h1.ne_zero]
    exact WithBot.coe_lt_coe.mpr hpos
  unfold tau1_T
  change (1 + tau2_T K m ^ 2).Monic
  rw [add_comm]
  exact h1.add_of_left hlt

lemma natDegree_tau1_T (K : Type) [Field K] (m : ℕ) : (tau1_T K m).natDegree = 2 * dDeg m := by
  unfold tau1_T
  change (1 + tau2_T K m ^ 2).natDegree = 2 * dDeg m
  rw [add_comm, show (1 : K[X]) = C 1 from rfl, natDegree_add_C, natDegree_pow, natDegree_tau2_T]

lemma J_T_monic (K : Type) [Field K] (m : ℕ) : (J_T K m).Monic :=
  (tau1_T_monic K m).mul (tau2_T_monic K m)

lemma natDegree_J_T (K : Type) [Field K] (m : ℕ) : (J_T K m).natDegree = 3 * dDeg m := by
  unfold J_T
  rw [natDegree_mul (tau1_T_monic K m).ne_zero (tau2_T_monic K m).ne_zero,
    natDegree_tau1_T, natDegree_tau2_T]
  ring

abbrev JetJ (K : Type) [Field K] (m : ℕ) := K[X] ⧸ Ideal.span {J_T K m ^ 3}
abbrev Jet1 (K : Type) [Field K] (m : ℕ) := K[X] ⧸ Ideal.span {tau1_T K m ^ 3}
abbrev Jet2 (K : Type) [Field K] (m : ℕ) := K[X] ⧸ Ideal.span {tau2_T K m ^ 3}

def mkJetJ (K : Type) [Field K] (m : ℕ) : K[X] →+* JetJ K m :=
  Ideal.Quotient.mk (Ideal.span {J_T K m ^ 3})

def mkJet1 (K : Type) [Field K] (m : ℕ) : K[X] →+* Jet1 K m :=
  Ideal.Quotient.mk (Ideal.span {tau1_T K m ^ 3})

def mkJet2 (K : Type) [Field K] (m : ℕ) : K[X] →+* Jet2 K m :=
  Ideal.Quotient.mk (Ideal.span {tau2_T K m ^ 3})

lemma mkJetJ_eq_iff (K : Type) [Field K] (m : ℕ) (P Q : K[X]) :
    mkJetJ K m P = mkJetJ K m Q ↔ J_T K m ^ 3 ∣ P - Q := by
  rw [mkJetJ, Ideal.Quotient.eq, Ideal.mem_span_singleton]

lemma mkJet1_eq_iff (K : Type) [Field K] (m : ℕ) (P Q : K[X]) :
    mkJet1 K m P = mkJet1 K m Q ↔ tau1_T K m ^ 3 ∣ P - Q := by
  rw [mkJet1, Ideal.Quotient.eq, Ideal.mem_span_singleton]

lemma mkJet2_eq_iff (K : Type) [Field K] (m : ℕ) (P Q : K[X]) :
    mkJet2 K m P = mkJet2 K m Q ↔ tau2_T K m ^ 3 ∣ P - Q := by
  rw [mkJet2, Ideal.Quotient.eq, Ideal.mem_span_singleton]

lemma mkJetJ_J_pow_three (K : Type) [Field K] (m : ℕ) : mkJetJ K m (J_T K m) ^ 3 = 0 := by
  rw [← map_pow, mkJetJ, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl

lemma mkJet1_tau1_pow_three (K : Type) [Field K] (m : ℕ) : mkJet1 K m (tau1_T K m) ^ 3 = 0 := by
  rw [← map_pow, mkJet1, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl

lemma mkJet2_tau2_pow_three (K : Type) [Field K] (m : ℕ) : mkJet2 K m (tau2_T K m) ^ 3 = 0 := by
  rw [← map_pow, mkJet2, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl

def proj1 (K : Type) [Field K] (m : ℕ) : JetJ K m →+* Jet1 K m :=
  Ideal.Quotient.lift (Ideal.span {J_T K m ^ 3}) (mkJet1 K m) (by
    intro P hP
    rw [Ideal.mem_span_singleton] at hP
    rw [mkJet1, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hd : tau1_T K m ^ 3 ∣ J_T K m ^ 3 := ⟨tau2_T K m ^ 3, by unfold J_T; rw [mul_pow]⟩
    exact dvd_trans hd hP)

def proj2 (K : Type) [Field K] (m : ℕ) : JetJ K m →+* Jet2 K m :=
  Ideal.Quotient.lift (Ideal.span {J_T K m ^ 3}) (mkJet2 K m) (by
    intro P hP
    rw [Ideal.mem_span_singleton] at hP
    rw [mkJet2, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hd : tau2_T K m ^ 3 ∣ J_T K m ^ 3 := ⟨tau1_T K m ^ 3, by unfold J_T; rw [mul_pow, mul_comm]⟩
    exact dvd_trans hd hP)

lemma proj1_mkJetJ (K : Type) [Field K] (m : ℕ) (P : K[X]) :
    proj1 K m (mkJetJ K m P) = mkJet1 K m P := rfl

lemma proj2_mkJetJ (K : Type) [Field K] (m : ℕ) (P : K[X]) :
    proj2 K m (mkJetJ K m P) = mkJet2 K m P := rfl

lemma jet_unique_of_monic {K : Type} [Field K] {M : K[X]} (hM : M.Monic)
    {a₀ a₁ a₂ : K[X]} (h0 : a₀.natDegree < M.natDegree) (h1 : a₁.natDegree < M.natDegree)
    (h2 : a₂.natDegree < M.natDegree) (hdvd : M ^ 3 ∣ a₀ + a₁ * M + a₂ * M ^ 2) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  have hM_ne : M ≠ 0 := hM.ne_zero
  have hdvd_zero : ∀ P : K[X], P.natDegree < M.natDegree → M ∣ P → P = 0 := by
    intro P hP hd; by_contra hP0
    have hle := degree_le_of_dvd hd hP0
    rw [degree_eq_natDegree hM_ne, degree_eq_natDegree hP0] at hle
    exact not_lt.mpr (WithBot.coe_le_coe.mp hle) hP
  have ha0 : a₀ = 0 := by
    apply hdvd_zero a₀ h0
    have hd1 : M ∣ a₀ + a₁ * M + a₂ * M ^ 2 := dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0)) hdvd
    have hd2 : M ∣ a₁ * M + a₂ * M ^ 2 := ⟨a₁ + a₂ * M, by ring⟩
    exact (dvd_add_left hd2).mp (by rwa [add_assoc] at hd1)
  rw [ha0, zero_add] at hdvd
  have hred1 : M ^ 2 ∣ a₁ + a₂ * M := by
    obtain ⟨w, hw⟩ := hdvd; exact ⟨w, mul_left_cancel₀ hM_ne (by linear_combination hw)⟩
  have ha1 : a₁ = 0 := hdvd_zero a₁ h1 <| (dvd_add_left (dvd_mul_left _ _)).mp
    (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hred1)
  rw [ha1, zero_add] at hred1
  have ha2 : a₂ = 0 := hdvd_zero a₂ h2 (by
    obtain ⟨w, hw⟩ := hred1; exact ⟨w, mul_left_cancel₀ hM_ne (by linear_combination hw)⟩)
  exact ⟨ha0, ha1, ha2⟩

lemma jet1_unique (K : Type) [Field K] (m : ℕ) {a₀ a₁ a₂ : K[X]}
    (h0 : a₀.natDegree < 2 * dDeg m) (h1 : a₁.natDegree < 2 * dDeg m)
    (h2 : a₂.natDegree < 2 * dDeg m)
    (heq : mkJet1 K m (a₀ + a₁ * tau1_T K m + a₂ * tau1_T K m ^ 2) = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  rw [← map_zero (mkJet1 K m), mkJet1_eq_iff, sub_zero] at heq
  exact jet_unique_of_monic (tau1_T_monic K m)
    (by rwa [natDegree_tau1_T]) (by rwa [natDegree_tau1_T]) (by rwa [natDegree_tau1_T]) heq

lemma jet2_unique (K : Type) [Field K] (m : ℕ) {a₀ a₁ a₂ : K[X]}
    (h0 : a₀.natDegree < dDeg m) (h1 : a₁.natDegree < dDeg m)
    (h2 : a₂.natDegree < dDeg m)
    (heq : mkJet2 K m (a₀ + a₁ * tau2_T K m + a₂ * tau2_T K m ^ 2) = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  rw [← map_zero (mkJet2 K m), mkJet2_eq_iff, sub_zero] at heq
  exact jet_unique_of_monic (tau2_T_monic K m)
    (by rwa [natDegree_tau2_T]) (by rwa [natDegree_tau2_T]) (by rwa [natDegree_tau2_T]) heq

lemma jet1_mul_tau1_sq (K : Type) [Field K] (m : ℕ) (z : Jet1 K m) :
    ∃ r : K[X], r.natDegree < 2 * dDeg m ∧
      z * mkJet1 K m (tau1_T K m) ^ 2 = mkJet1 K m (r * tau1_T K m ^ 2) := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  let r := Polynomial.modByMonic P (tau1_T K m)
  refine ⟨r, ?_, ?_⟩
  · have hlt := Polynomial.degree_modByMonic_lt P (tau1_T_monic K m)
    by_cases hr0 : r = 0
    · rw [hr0, natDegree_zero]; have := dDeg_pos m; omega
    · rw [degree_eq_natDegree hr0, degree_eq_natDegree (tau1_T_monic K m).ne_zero, natDegree_tau1_T] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  · change mkJet1 K m P * mkJet1 K m (tau1_T K m) ^ 2 = mkJet1 K m (r * tau1_T K m ^ 2)
    rw [← map_pow, ← map_mul, mkJet1_eq_iff]
    exact ⟨Polynomial.divByMonic P (tau1_T K m),
      by linear_combination -tau1_T K m ^ 2 * Polynomial.modByMonic_add_div P (tau1_T K m)⟩

lemma jet2_mul_tau2_sq (K : Type) [Field K] (m : ℕ) (z : Jet2 K m) :
    ∃ r : K[X], r.natDegree < dDeg m ∧
      z * mkJet2 K m (tau2_T K m) ^ 2 = mkJet2 K m (r * tau2_T K m ^ 2) := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  let r := Polynomial.modByMonic P (tau2_T K m)
  refine ⟨r, ?_, ?_⟩
  · have hlt := Polynomial.degree_modByMonic_lt P (tau2_T_monic K m)
    by_cases hr0 : r = 0
    · rw [hr0, natDegree_zero]; exact dDeg_pos m
    · rw [degree_eq_natDegree hr0, degree_eq_natDegree (tau2_T_monic K m).ne_zero, natDegree_tau2_T] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  · change mkJet2 K m P * mkJet2 K m (tau2_T K m) ^ 2 = mkJet2 K m (r * tau2_T K m ^ 2)
    rw [← map_pow, ← map_mul, mkJet2_eq_iff]
    exact ⟨Polynomial.divByMonic P (tau2_T K m),
      by linear_combination -tau2_T K m ^ 2 * Polynomial.modByMonic_add_div P (tau2_T K m)⟩

def gInvPoly (K : Type) [Field K] (m : ℕ) : K[X] :=
  C (8 : K)⁻¹ * (C 3 - g_T K m) * (C 4 + C 2 * V_T K m + V_T K m ^ 2)

lemma g_T_mul_gInvPoly_mod (K : Type) [Field K] [CharZero K] (m : ℕ) :
    mkJetJ K m (g_T K m) * mkJetJ K m (gInvPoly K m) = 1 := by
  rw [← map_mul, ← map_one (mkJetJ K m), mkJetJ_eq_iff]
  refine ⟨-C (8 : K)⁻¹ * tau2_T K m ^ 3, ?_⟩
  have h1 : g_T K m * (C 3 - g_T K m) = C 2 - V_T K m := by
    unfold g_T V_T tau1_T tau2_T
    rw [show (C (2 : K) : K[X]) = 2 from map_ofNat C 2,
        show (C (3 : K) : K[X]) = 3 from map_ofNat C 3]
    ring
  have h2 : (C 2 - V_T K m) * (C 4 + C 2 * V_T K m + V_T K m ^ 2) = C 8 - V_T K m ^ 3 := by
    rw [show (C (2 : K) : K[X]) = 2 from map_ofNat C 2,
        show (C (4 : K) : K[X]) = 4 from map_ofNat C 4,
        show (C (8 : K) : K[X]) = 8 from map_ofNat C 8]
    ring
  have h8 : (C (8 : K)⁻¹ : K[X]) * C 8 = 1 := by rw [← map_mul]; norm_num
  have hV3 : V_T K m ^ 3 = J_T K m ^ 3 * tau2_T K m ^ 3 := by
    rw [V_T_eq_J_mul_tau2, mul_pow]
  unfold gInvPoly
  calc g_T K m * (C (8 : K)⁻¹ * (C 3 - g_T K m) * (C 4 + C 2 * V_T K m + V_T K m ^ 2)) - 1
      = C (8 : K)⁻¹ * ((g_T K m * (C 3 - g_T K m)) * (C 4 + C 2 * V_T K m + V_T K m ^ 2)) - 1 := by ring
    _ = C (8 : K)⁻¹ * (C 8 - V_T K m ^ 3) - 1 := by rw [h1, h2]
    _ = C (8 : K)⁻¹ * C 8 - C (8 : K)⁻¹ * V_T K m ^ 3 - 1 := by ring
    _ = -C (8 : K)⁻¹ * V_T K m ^ 3 := by rw [h8]; ring
    _ = J_T K m ^ 3 * (-C (8 : K)⁻¹ * tau2_T K m ^ 3) := by rw [hV3]; ring

lemma isUnit_mkJetJ_toT_gPoly (K : Type) [Field K] [CharZero K] (m : ℕ) :
    IsUnit (mkJetJ K m (toT K (mapOK K (gPoly m)))) := by
  rw [toT_gPoly]
  exact isUnit_iff_exists_inv.mpr ⟨mkJetJ K m (gInvPoly K m), g_T_mul_gInvPoly_mod K m⟩

lemma isUnit_mkJetJ_toT_f0Poly (K : Type) [Field K] [CharZero K] (m : ℕ) :
    IsUnit (mkJetJ K m (toT K (mapOK K (f0Poly m)))) := by
  rw [toT_f0Poly]
  refine isUnit_iff_exists_inv.mpr ⟨mkJetJ K m (C (2 : K)⁻¹), ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, mkJetJ_J_pow_three, mul_zero, zero_mul, add_zero,
    ← map_mul, ← map_mul]
  norm_num

lemma isUnit_mkJetJ_toT_fPoly (K : Type) [Field K] [CharZero K] {m : ℕ} (i : Fin (m + 1)) :
    IsUnit (mkJetJ K m (toT K (mapOK K (fPoly i)))) := by
  rw [toT_fPoly]
  let a : K[X] := C 3 * V_T K m * X ^ sExp i
  have ha3 : mkJetJ K m a ^ 3 = 0 := by
    rw [← map_pow, ← map_zero (mkJetJ K m), mkJetJ_eq_iff, sub_zero]
    refine ⟨(C 3 * tau2_T K m * X ^ sExp i) ^ 3, ?_⟩
    dsimp only [a]; rw [V_T_eq_J_mul_tau2]; ring
  have heq : mkJetJ K m (1 + a + C 3 * J_T K m ^ 3 * X ^ (degF i - 9 * dDeg m)) = 1 + mkJetJ K m a := by
    simp only [map_add, map_mul, map_pow, map_one, mkJetJ_J_pow_three, mul_zero, zero_mul, add_zero]
  change IsUnit (mkJetJ K m (1 + a + C 3 * J_T K m ^ 3 * X ^ (degF i - 9 * dDeg m)))
  rw [heq]
  exact isUnit_iff_exists_inv.mpr ⟨1 - mkJetJ K m a + mkJetJ K m a ^ 2, by linear_combination ha3⟩

lemma isUnit_mkJetJ_toT_FPoly (K : Type) [Field K] [CharZero K] (m : ℕ) :
    IsUnit (((mkJetJ K m).comp (toT K)) (mapOK K (FPoly m))) := by
  change IsUnit (mkJetJ K m (toT K (mapOK K (FPoly m))))
  unfold FPoly
  rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_prod, map_prod, map_prod]
  exact ((isUnit_mkJetJ_toT_gPoly K m).mul (isUnit_mkJetJ_toT_f0Poly K m)).mul
    (Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2) isUnit_one
      (fun i _ => isUnit_mkJetJ_toT_fPoly K i))

def jetMapJ (K : Type) [Field K] [CharZero K] (m : ℕ) : LocF K m →+* JetJ K m :=
  IsLocalization.Away.lift (g := (mkJetJ K m).comp (toT K)) (mapOK K (FPoly m))
    (isUnit_mkJetJ_toT_FPoly K m)

def jetMap1 (K : Type) [Field K] [CharZero K] (m : ℕ) : LocF K m →+* Jet1 K m :=
  (proj1 K m).comp (jetMapJ K m)

def jetMap2 (K : Type) [Field K] [CharZero K] (m : ℕ) : LocF K m →+* Jet2 K m :=
  (proj2 K m).comp (jetMapJ K m)

lemma jetMapJ_algebraMap (K : Type) [Field K] [CharZero K] (m : ℕ) (P : (OK K)[X]) :
    jetMapJ K m (algebraMap (OK K)[X] (LocF K m) P) = mkJetJ K m (toT K P) :=
  IsLocalization.Away.lift_eq (mapOK K (FPoly m)) _ P

lemma jetMap1_algebraMap (K : Type) [Field K] [CharZero K] (m : ℕ) (P : (OK K)[X]) :
    jetMap1 K m (algebraMap (OK K)[X] (LocF K m) P) = mkJet1 K m (toT K P) := by
  unfold jetMap1; rw [RingHom.comp_apply, jetMapJ_algebraMap, proj1_mkJetJ]

lemma jetMap2_algebraMap (K : Type) [Field K] [CharZero K] (m : ℕ) (P : (OK K)[X]) :
    jetMap2 K m (algebraMap (OK K)[X] (LocF K m) P) = mkJet2 K m (toT K P) := by
  unfold jetMap2; rw [RingHom.comp_apply, jetMapJ_algebraMap, proj2_mkJetJ]

/-! ### Section 6: Linear functionals `phiQ`, `L1Poly`, and the subalgebra `A_loc K H` -/

def L1Poly (K : Type) [Field K] {m : ℕ} (n : Fin (m + 1) → ℤ) : K[X] :=
  1 - ∑ i : Fin (m + 1), Polynomial.monomial (sExp i) (3 * (n i : K))

lemma natDegree_L1Poly_le (K : Type) [Field K] {m : ℕ} (n : Fin (m + 1) → ℤ) :
    (L1Poly K n).natDegree ≤ 3 ^ m := by
  unfold L1Poly
  refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_one]; positivity) ?_)
  exact (natDegree_sum_le _ _).trans (Finset.sup_le fun i _ =>
    (natDegree_monomial_le _).trans (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp i.isLt)))

lemma natDegree_L1Poly_lt (K : Type) [Field K] {m : ℕ} (n : Fin (m + 1) → ℤ) :
    (L1Poly K n).natDegree < dDeg m := by
  have h1 := natDegree_L1Poly_le K n
  have h2 := two_mul_sExp_lt_dDeg (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))
  simp only [sExp] at h2; omega

lemma natDegree_L1Poly_sq_lt (K : Type) [Field K] {m : ℕ} (n : Fin (m + 1) → ℤ) :
    (L1Poly K n ^ 2).natDegree < dDeg m := by
  have h1 := natDegree_L1Poly_le K n
  have h2 : (L1Poly K n ^ 2).natDegree ≤ 2 * (L1Poly K n).natDegree := natDegree_pow_le
  have h3 := two_mul_sExp_lt_dDeg (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))
  simp only [sExp] at h3; omega

lemma L1Poly_sq_coeffs (K : Type) [Field K] {m : ℕ} (n : Fin (m + 1) → ℤ) :
    (L1Poly K n ^ 2).coeff 0 = 1 ∧
    (∀ i : Fin (m + 1), (L1Poly K n ^ 2).coeff (sExp i) = -6 * (n i : K) ∧
      (L1Poly K n ^ 2).coeff (2 * sExp i) = 9 * (n i : K) ^ 2) ∧
    (∀ i j : Fin (m + 1), i < j →
      (L1Poly K n ^ 2).coeff (sExp i + sExp j) = 18 * (n i : K) * (n j : K)) := by
  classical
  have pos (i : Fin (m + 1)) : 0 < sExp i := sExp_pos i
  have gap {a b : Fin (m + 1)} (h : a < b) : sExp a * 3 ≤ sExp b := by
    change 3 ^ a.val * 3 ≤ 3 ^ b.val; rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) h
  have mono : StrictMono (sExp (m := m)) := fun a b h => by have := gap h; have := pos a; omega
  have single_ne (a b c : Fin (m + 1)) : sExp a + sExp b ≠ sExp c := by
    have := pos a; have := pos b
    by_cases ha : a < c
    · by_cases hb : b < c
      · have := gap ha; have := gap hb; omega
      · have := mono.monotone (le_of_not_gt hb); omega
    · have := mono.monotone (le_of_not_gt ha); omega
  have hits (i j : Fin (m + 1)) (hij : i ≤ j) (a b : Fin (m + 1)) :
      sExp a + sExp b = sExp i + sExp j ↔ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    constructor
    · intro h; have le := mono.monotone hij; have pj := pos j
      rcases lt_trichotomy a j with ha | ha | ha
      · have ga := gap ha
        rcases lt_trichotomy b j with hb | hb | hb
        · have := gap hb; omega
        · subst b; exact Or.inl ⟨mono.injective (Nat.add_right_cancel h), rfl⟩
        · have := gap hb; omega
      · subst a; exact Or.inr ⟨rfl, mono.injective (by omega)⟩
      · have := gap ha; omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); rfl; exact Nat.add_comm _ _
  let P : K[X] := ∑ i : Fin (m + 1), Polynomial.monomial (sExp i) (-(3 * (n i : K)))
  have hL_eq : L1Poly K n = 1 + P := by
    unfold L1Poly; dsimp only [P]
    rw [sub_eq_add_neg]; congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (Polynomial.monomial_neg (sExp i) (3 * (n i : K))).symm
  have expand (d : ℕ) : (L1Poly K n ^ 2).coeff d =
      (if d = 0 then (1 : K) else 0) + 2 * P.coeff d + (P * P).coeff d := by
    rw [hL_eq]
    have hsq : (1 + P) ^ 2 = 1 + C 2 * P + P * P := by
      rw [show (C (2 : K) : K[X]) = 2 from map_ofNat C 2]; ring
    rw [hsq, coeff_add, coeff_add, coeff_one, coeff_C_mul]
  have linear (d : ℕ) : P.coeff d = ∑ a : Fin (m + 1), if sExp a = d then -(3 * (n a : K)) else 0 := by
    simp only [P, finsetSum_coeff, coeff_monomial_apply]
  have square (d : ℕ) : (P * P).coeff d = ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
      if sExp a + sExp b = d then (-(3 * (n a : K))) * (-(3 * (n b : K))) else 0 := by
    unfold P; rw [Finset.sum_mul]
    simp only [Finset.mul_sum, finsetSum_coeff, monomial_mul_monomial, coeff_monomial_apply]
  have pair (i j : Fin (m + 1)) (hij : i ≤ j) : (L1Poly K n ^ 2).coeff (sExp i + sExp j) =
      (-(3 * (n i : K))) * (-(3 * (n j : K))) +
        (if i = j then 0 else (-(3 * (n j : K))) * (-(3 * (n i : K)))) := by
    have nz : sExp i + sExp j ≠ 0 := by have := pos i; omega
    have zero : P.coeff (sExp i + sExp j) = 0 := by
      rw [linear]; exact Finset.sum_eq_zero fun a _ => ite_eq_right (single_ne i j a).symm
    rw [expand, ite_eq_right nz, zero, mul_zero, add_zero, zero_add, square]
    trans ∑ a : Fin (m + 1), ((if a = i then (-(3 * (n a : K))) * (-(3 * (n j : K))) else 0) +
      (if a = j then (if i = j then 0 else (-(3 * (n a : K))) * (-(3 * (n i : K)))) else 0))
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hits i j hij]
      by_cases hai : a = i
      · subst a; by_cases he : i = j; subst j; simp [Finset.sum_ite_eq']; simp [he, Finset.sum_ite_eq']
      · by_cases haj : a = j; subst a; simp [hai, Ne.symm hai, Finset.sum_ite_eq']; simp [hai, haj]
    · rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']
  refine ⟨?_, fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · have nz (a : Fin (m + 1)) : sExp a ≠ 0 := (pos a).ne'
    rw [expand, linear, square]; simp [nz]
  · have lin : P.coeff (sExp i) = -(3 * (n i : K)) := by
      rw [linear]; simp only [mono.injective.eq_iff, Fintype.sum_ite_eq']
    have sq : (P * P).coeff (sExp i) = 0 := by
      rw [square]; exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ite_eq_right (single_ne a b i)
    rw [expand, ite_eq_right (pos i).ne', lin, sq]; ring
  · rw [two_mul, pair i i le_rfl, ite_eq_left rfl]; ring
  · rw [pair i j hij.le, ite_eq_right hij.ne]; ring

def monoDeg {m : ℕ} (a : Fin (m + 1) →₀ ℕ) : ℕ := a.sum (fun i e => e * sExp i)

def monoWeightQ (K : Type) [Field K] {m : ℕ} (a : Fin (m + 1) →₀ ℕ) : K :=
  if a = 0 then 1
  else if a.support.card = 1 then
    if a.sum (fun _ e => e) = 1 then (-6 : K)⁻¹ else (9 : K)⁻¹
  else (18 : K)⁻¹

def phiQ (K : Type) [Field K] {m : ℕ} (f : MvPolynomial (Fin (m + 1)) ℤ) : K[X] →ₗ[K] K :=
  ∑ a ∈ f.support, (f.coeff a : K) • (monoWeightQ K a • Polynomial.lcoeff K (monoDeg a))

lemma monoWeightQ_mul_coeff (K : Type) [Field K] [CharZero K] {m : ℕ} (n : Fin (m + 1) → ℤ)
    {a : Fin (m + 1) →₀ ℕ} (ha : a.sum (fun _ e => e) ≤ 2) :
    monoWeightQ K a * (L1Poly K n ^ 2).coeff (monoDeg a) = a.prod (fun i e => (n i : K) ^ e) := by
  classical
  have ⟨hc0, hc1, hc2⟩ := L1Poly_sq_coeffs K n
  by_cases ha0 : a = 0
  · subst ha0; simp [monoWeightQ, monoDeg, hc0]
  · have hpos_card : 0 < a.support.card := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr ha0)
    have hcard_le : a.support.card ≤ 2 :=
      (calc a.support.card = ∑ _i ∈ a.support, 1 := by simp
        _ ≤ ∑ i ∈ a.support, a i := Finset.sum_le_sum fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)).trans ha
    rcases (by omega : a.support.card = 1 ∨ a.support.card = 2) with hcard1 | hcard2
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
      have hsum : a.sum (fun _ e => e) = a i := by rw [Finsupp.sum, hi, Finset.sum_singleton]
      have hdeg : monoDeg a = a i * sExp i := by unfold monoDeg; rw [Finsupp.sum, hi, Finset.sum_singleton]
      have hprod : a.prod (fun j e => (n j : K) ^ e) = (n i : K) ^ a i := by rw [Finsupp.prod, hi, Finset.prod_singleton]
      have hai_pos : 0 < a i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [hi]; simp))
      rcases (by omega : a i = 1 ∨ a i = 2) with h1 | h2
      · have hwt : monoWeightQ K a = (-6 : K)⁻¹ := by
          unfold monoWeightQ; rw [ite_eq_right ha0, ite_eq_left hcard1, ite_eq_left (hsum.trans h1)]
        rw [hwt, hdeg, hprod, h1, one_mul, pow_one, (hc1 i).1]
        have h6 : (-6 : K)⁻¹ * (-6 : K) = 1 := inv_mul_cancel₀ (by norm_num)
        linear_combination (n i : K) * h6
      · have hwt : monoWeightQ K a = (9 : K)⁻¹ := by
          unfold monoWeightQ; rw [ite_eq_right ha0, ite_eq_left hcard1, ite_eq_right (by omega : a.sum (fun _ e => e) ≠ 1)]
        rw [hwt, hdeg, hprod, h2, (hc1 i).2]
        have h9 : (9 : K)⁻¹ * 9 = 1 := inv_mul_cancel₀ (by norm_num)
        linear_combination (n i : K) ^ 2 * h9
    · obtain ⟨i, j, hij, hsupp⟩ := Finset.card_eq_two.mp hcard2
      obtain ⟨r, s, hrs, hrs_supp⟩ : ∃ r s : Fin (m + 1), r < s ∧ a.support = {r, s} := by
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · exact ⟨i, j, hlt, hsupp⟩
        · exact ⟨j, i, hlt, hsupp.trans (Finset.pair_comm i j)⟩
      have hsum : a.sum (fun _ e => e) = a r + a s := by rw [Finsupp.sum, hrs_supp, Finset.sum_pair hrs.ne]
      have hr_pos : 0 < a r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [hrs_supp]; simp))
      have hs_pos : 0 < a s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [hrs_supp]; simp))
      have hr1 : a r = 1 := by omega
      have hs1 : a s = 1 := by omega
      have hdeg : monoDeg a = sExp r + sExp s := by
        unfold monoDeg; rw [Finsupp.sum, hrs_supp, Finset.sum_pair hrs.ne, hr1, hs1, one_mul, one_mul]
      have hprod : a.prod (fun j e => (n j : K) ^ e) = (n r : K) * (n s : K) := by
        rw [Finsupp.prod, hrs_supp, Finset.prod_pair hrs.ne, hr1, hs1, pow_one, pow_one]
      have hwt : monoWeightQ K a = (18 : K)⁻¹ := by
        unfold monoWeightQ; rw [ite_eq_right ha0, ite_eq_right (by omega : a.support.card ≠ 1)]
      rw [hwt, hdeg, hprod, hc2 r s hrs]
      have h18 : (18 : K)⁻¹ * 18 = 1 := inv_mul_cancel₀ (by norm_num)
      linear_combination (n r : K) * (n s : K) * h18

lemma phiQ_L1Poly_sq (K : Type) [Field K] [CharZero K] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) ℤ) (hf : f.totalDegree ≤ 2) (n : Fin (m + 1) → ℤ) :
    phiQ K f (L1Poly K n ^ 2) = ((MvPolynomial.eval n f : ℤ) : K) := by
  rw [MvPolynomial.eval_eq']; push_cast; unfold phiQ
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, lcoeff_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [monoWeightQ_mul_coeff K n ((MvPolynomial.le_totalDegree ha).trans hf)]
  congr 1; exact Finsupp.prod_fintype a (fun i e => (n i : K) ^ e) (fun _ => pow_zero _)

def InJetPair (K : Type) [Field K] {m : ℕ} (H : Finset (MvPolynomial (Fin (m + 1)) ℤ))
    (z₁ : Jet1 K m) (z₂ : Jet2 K m) : Prop :=
  ∃ (γ : K) (v₁ v₂ : K[X]),
    v₁.natDegree < 2 * dDeg m ∧ v₂.natDegree < dDeg m ∧
    (∀ q ∈ H, phiQ K q v₁ = 0) ∧
    17 * v₁.coeff 1 = 12 * v₂.coeff 0 + 6 * v₁.coeff 0 ∧
    z₁ = mkJet1 K m (C γ + v₁ * tau1_T K m ^ 2) ∧
    z₂ = mkJet2 K m (C γ + v₂ * tau2_T K m ^ 2)

def A_loc (K : Type) [Field K] [CharZero K] {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) : Subalgebra ℤ (LocF K m) :=
  Subalgebra.mk
    (Subsemiring.mk
      ⟨⟨{z | InJetPair K H (jetMap1 K m z) (jetMap2 K m z)}, by
          rintro x y ⟨γ₁, v₁, w₁, hd₁, hdw₁, hp₁, hpin₁, hx₁, hx₂⟩
            ⟨γ₂, v₂, w₂, hd₂, hdw₂, hp₂, hpin₂, hy₁, hy₂⟩
          refine ⟨γ₁ * γ₂, C γ₁ * v₂ + C γ₂ * v₁, C γ₁ * w₂ + C γ₂ * w₁,
            (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_C_mul_le _ _).trans_lt hd₂) ((natDegree_C_mul_le _ _).trans_lt hd₁)),
            (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_C_mul_le _ _).trans_lt hdw₂) ((natDegree_C_mul_le _ _).trans_lt hdw₁)),
            fun q hq => by rw [map_add, Polynomial.C_mul', Polynomial.C_mul', map_smul, map_smul, hp₁ q hq, hp₂ q hq]; simp,
            by simp only [coeff_add, coeff_C_mul]; linear_combination γ₁ * hpin₂ + γ₂ * hpin₁, ?_, ?_⟩
          · rw [map_mul, hx₁, hy₁, ← map_mul, mkJet1_eq_iff]
            exact ⟨v₁ * v₂ * tau1_T K m, by rw [map_mul]; ring⟩
          · rw [map_mul, hx₂, hy₂, ← map_mul, mkJet2_eq_iff]
            exact ⟨w₁ * w₂ * tau2_T K m, by rw [map_mul]; ring⟩⟩,
        ⟨1, 0, 0, by have := dDeg_pos m; simp; omega, by simp [dDeg_pos m],
          fun _ _ => by simp, by simp, by simp, by simp⟩⟩
      (by
        rintro x y ⟨γ₁, v₁, w₁, hd₁, hdw₁, hp₁, hpin₁, hx₁, hx₂⟩
          ⟨γ₂, v₂, w₂, hd₂, hdw₂, hp₂, hpin₂, hy₁, hy₂⟩
        refine ⟨γ₁ + γ₂, v₁ + v₂, w₁ + w₂,
          (natDegree_add_le _ _).trans_lt (max_lt hd₁ hd₂),
          (natDegree_add_le _ _).trans_lt (max_lt hdw₁ hdw₂),
          fun q hq => by rw [map_add, hp₁ q hq, hp₂ q hq, add_zero],
          by simp only [coeff_add]; linear_combination hpin₁ + hpin₂, ?_, ?_⟩
        · rw [map_add, hx₁, hy₁, ← map_add]; congr 1; rw [map_add]; ring
        · rw [map_add, hx₂, hy₂, ← map_add]; congr 1; rw [map_add]; ring)
      ⟨0, 0, 0, by have := dDeg_pos m; simp; omega, by simp [dDeg_pos m],
        fun _ _ => by simp, by simp, by simp, by simp⟩)
    (fun z => ⟨(z : K), 0, 0, by have := dDeg_pos m; simp; omega, by simp [dDeg_pos m],
      fun _ _ => by simp, by simp,
      by have h1 : algebraMap ℤ (LocF K m) z = (z : LocF K m) := eq_intCast _ z
         rw [h1, map_intCast]; simp [mkJet1],
      by have h1 : algebraMap ℤ (LocF K m) z = (z : LocF K m) := eq_intCast _ z
         rw [h1, map_intCast]; simp [mkJet2]⟩)

def A_sub (K : Type) [Field K] [CharZero K] {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) : Subalgebra ℤ (RatFunc K) :=
  (A_loc K H).map (locAlgHom K m)

lemma A_loc_of_jetJ_eq_C (K : Type) [Field K] [CharZero K] {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) {w : LocF K m} {γ : K}
    (hw : jetMapJ K m w = mkJetJ K m (C γ)) : w ∈ A_loc K H :=
  ⟨γ, 0, 0, by have := dDeg_pos m; simp; omega, by simp [dDeg_pos m], fun _ _ => by simp, by simp,
    by change proj1 K m (jetMapJ K m w) = _; rw [hw, proj1_mkJetJ, zero_mul, add_zero],
    by change proj2 K m (jetMapJ K m w) = _; rw [hw, proj2_mkJetJ, zero_mul, add_zero]⟩

lemma A_sub_inter_K (K : Type) [Field K] [CharZero K] {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (a : K) :
    algebraMap K (RatFunc K) a ∈ A_sub K H ↔ IsIntegral ℤ a := by
  constructor
  · rintro ⟨w, _, hw⟩; exact locMap_inter_K K m a w hw
  · intro ha
    let aok : OK K := ⟨a, ha⟩
    refine ⟨algebraMap (OK K)[X] (LocF K m) (C aok),
      A_loc_of_jetJ_eq_C K H (γ := a) (by rw [jetMapJ_algebraMap, toT_C]; rfl), ?_⟩
    change locMap K m (algebraMap (OK K)[X] (LocF K m) (C aok)) = _
    rw [locMap_algebraMap]
    simp only [embedOK, RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C, RatFunc.algebraMap_C]
    rfl

/-! ### Section 7: Artin--Tate finite generation, fraction field, and integral closure -/

lemma exists_lift_rat_inv_two_17 (K : Type) [Field K] [CharZero K] {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) :
    (∃ u₂ ∈ A_loc K H, jetMapJ K m u₂ = mkJetJ K m (C (2 : K)⁻¹)) ∧
    (∃ u17 ∈ A_loc K H, jetMapJ K m u17 = mkJetJ K m (C (qInt : K)⁻¹)) := by
  let u₂ : LocF K m :=
    IsLocalization.Away.invSelf (mapOK K (FPoly m)) *
      algebraMap (OK K)[X] (LocF K m) (mapOK K (gPoly m * ∏ i : Fin (m + 1), fPoly i))
  have hu₂_mul : u₂ * algebraMap (OK K)[X] (LocF K m) (mapOK K (f0Poly m)) = 1 := by
    dsimp only [u₂]
    rw [mul_assoc, ← map_mul, ← map_mul]
    have hfac : (gPoly m * ∏ i : Fin (m + 1), fPoly i) * f0Poly m = FPoly m := by
      unfold FPoly; ring
    rw [hfac, mul_comm]
    exact IsLocalization.Away.mul_invSelf (mapOK K (FPoly m))
  have hu₂_jet : jetMapJ K m u₂ = mkJetJ K m (C (2 : K)⁻¹) := by
    have hf0_jet : jetMapJ K m (algebraMap (OK K)[X] (LocF K m) (mapOK K (f0Poly m))) =
        mkJetJ K m (C 2) := by
      rw [jetMapJ_algebraMap, toT_f0Poly, map_add, map_mul, map_mul, map_pow,
        mkJetJ_J_pow_three, mul_zero, zero_mul, add_zero]
    have h1 := congrArg (jetMapJ K m) hu₂_mul
    rw [map_mul, hf0_jet, map_one] at h1
    have h2inv : mkJetJ K m (C 2) * mkJetJ K m (C (2 : K)⁻¹) = 1 := by
      rw [← map_mul, ← map_mul]; norm_num
    calc jetMapJ K m u₂ = jetMapJ K m u₂ * (mkJetJ K m (C 2) * mkJetJ K m (C (2 : K)⁻¹)) := by rw [h2inv, mul_one]
      _ = (jetMapJ K m u₂ * mkJetJ K m (C 2)) * mkJetJ K m (C (2 : K)⁻¹) := by rw [mul_assoc]
      _ = mkJetJ K m (C (2 : K)⁻¹) := by rw [h1, one_mul]
  have hu₂_mem : u₂ ∈ A_loc K H := A_loc_of_jetJ_eq_C K H hu₂_jet
  refine ⟨⟨u₂, hu₂_mem, hu₂_jet⟩, ?_⟩
  have hJ3_mod : ∃ R : ℤ[X], JPoly m ^ 3 = C 8 + C qInt * R := by
    have hT : ∃ Qz : ℤ[X], TPoly ^ dDeg m = C qInt * Qz :=
      ⟨C (qInt ^ (dDeg m - 1)) * X ^ dDeg m, by
        rw [TPoly_pow, ← mul_assoc, ← map_mul, ← pow_succ', Nat.sub_add_cancel (dDeg_pos m)]⟩
    obtain ⟨Qz, hQz⟩ := hT
    have hJ : ∃ QJ : ℤ[X], JPoly m = C 2 + C qInt * QJ := by
      refine ⟨C 4 * Qz + C (3 * qInt) * Qz ^ 2 + C (qInt ^ 2) * Qz ^ 3, ?_⟩
      unfold JPoly tau1Poly gPoly tau2Poly zPoly
      rw [hQz]
      simp only [map_mul, map_pow, map_ofNat]; ring
    obtain ⟨QJ, hQJ⟩ := hJ
    refine ⟨C 12 * QJ + C (6 * qInt) * QJ ^ 2 + C (qInt ^ 2) * QJ ^ 3, ?_⟩
    rw [hQJ]; simp only [map_mul, map_pow, map_ofNat]; ring
  obtain ⟨R, hR⟩ := hJ3_mod
  let u17 : LocF K m := algebraMap (OK K)[X] (LocF K m) (mapOK K (-R)) * u₂ ^ 3
  have hu17_jet : jetMapJ K m u17 = mkJetJ K m (C (qInt : K)⁻¹) := by
    have hR_id : C qInt * (-R) = C 8 - JPoly m ^ 3 := by linear_combination hR
    have hR_jet : mkJetJ K m (C (qInt : K)) * jetMapJ K m (algebraMap (OK K)[X] (LocF K m) (mapOK K (-R))) =
        mkJetJ K m (C 8) := by
      have h1 := congrArg (fun P => mkJetJ K m (toT K (mapOK K P))) hR_id
      rw [map_mul, map_mul, toT_mapOK_C, map_mul, ← jetMapJ_algebraMap] at h1
      simpa only [map_sub, map_pow, toT_mapOK_C, toT_JPoly, mkJetJ_J_pow_three, sub_zero,
        Int.cast_ofNat] using h1
    have h8_inv : mkJetJ K m (C 8) * mkJetJ K m (C (2 : K)⁻¹) ^ 3 = 1 := by
      rw [← map_pow, ← map_mul, ← map_pow, ← map_mul]; norm_num
    have hq_mul : mkJetJ K m (C (qInt : K)) * jetMapJ K m u17 = 1 := by
      dsimp only [u17]
      rw [map_mul, map_pow, hu₂_jet, ← mul_assoc, hR_jet, h8_inv]
    have hq_inv : mkJetJ K m (C (qInt : K)⁻¹) * mkJetJ K m (C (qInt : K)) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ (by unfold qInt; norm_num), map_one, map_one]
    calc jetMapJ K m u17 = (mkJetJ K m (C (qInt : K)⁻¹) * mkJetJ K m (C (qInt : K))) * jetMapJ K m u17 := by
          rw [hq_inv, one_mul]
      _ = mkJetJ K m (C (qInt : K)⁻¹) * (mkJetJ K m (C (qInt : K)) * jetMapJ K m u17) := by rw [mul_assoc]
      _ = mkJetJ K m (C (qInt : K)⁻¹) := by rw [hq_mul, mul_one]
  exact ⟨u17, A_loc_of_jetJ_eq_C K H hu17_jet, hu17_jet⟩

def R34 (K : Type) [Field K] : Subring K :=
  Subring.closure ({(2 : K)⁻¹, (qInt : K)⁻¹} ∪ Set.range (algebraMap (OK K) K))

lemma R34_mul_coeff (K : Type) [Field K] {P Q : K[X]}
    (hP : ∀ k, P.coeff k ∈ R34 K) (hQ : ∀ k, Q.coeff k ∈ R34 K) (k : ℕ) :
    (P * Q).coeff k ∈ R34 K := by
  rw [coeff_mul]; exact (R34 K).sum_mem fun x _ => (R34 K).mul_mem (hP x.1) (hQ x.2)

lemma R34_pow_coeff (K : Type) [Field K] {P : K[X]} (hP : ∀ k, P.coeff k ∈ R34 K) (n k : ℕ) :
    (P ^ n).coeff k ∈ R34 K := by
  induction n generalizing k with
  | zero => rw [pow_zero, coeff_one]; split_ifs; exact (R34 K).one_mem; exact (R34 K).zero_mem
  | succ n ih => rw [pow_succ]; exact R34_mul_coeff K ih hP k

lemma R34_z_T_coeff (K : Type) [Field K] (m k : ℕ) : (z_T K m).coeff k ∈ R34 K := by
  unfold z_T; rw [coeff_add, coeff_one, coeff_X_pow]
  refine (R34 K).add_mem ?_ ?_
  · split_ifs; exact (R34 K).one_mem; exact (R34 K).zero_mem
  · split_ifs; exact (R34 K).one_mem; exact (R34 K).zero_mem

lemma R34_tau1_T_coeff (K : Type) [Field K] (m k : ℕ) : (tau1_T K m).coeff k ∈ R34 K := by
  unfold tau1_T; rw [coeff_add, coeff_one]
  refine (R34 K).add_mem ?_ (R34_pow_coeff K (R34_z_T_coeff K m) 2 k)
  split_ifs; exact (R34 K).one_mem; exact (R34 K).zero_mem

lemma R34_g_T_coeff (K : Type) [Field K] (m k : ℕ) : (g_T K m).coeff k ∈ R34 K := by
  unfold g_T; rw [coeff_add, coeff_C]
  refine (R34 K).add_mem ?_ (R34_pow_coeff K (R34_z_T_coeff K m) 2 k)
  split_ifs; exact ofNat_mem (R34 K) 2; exact (R34 K).zero_mem

lemma R34_J_T_coeff (K : Type) [Field K] (m k : ℕ) : (J_T K m).coeff k ∈ R34 K :=
  R34_mul_coeff K (R34_tau1_T_coeff K m) (R34_z_T_coeff K m) k

lemma R34_V_T_coeff (K : Type) [Field K] (m k : ℕ) : (V_T K m).coeff k ∈ R34 K :=
  R34_mul_coeff K (R34_tau1_T_coeff K m) (R34_pow_coeff K (R34_z_T_coeff K m) 2) k

lemma exists_jetJ_in_R34 (K : Type) [Field K] [CharZero K] (m : ℕ) (z : LocF K m) :
    ∃ P : K[X], (∀ k, P.coeff k ∈ R34 K) ∧ jetMapJ K m z = mkJetJ K m P := by
  have h2inv : (2 : K)⁻¹ ∈ R34 K := Subring.subset_closure (by simp)
  have hqinv : (qInt : K)⁻¹ ∈ R34 K := Subring.subset_closure (by simp)
  have hOK_mem : ∀ a : OK K, (a : K) ∈ R34 K := fun a => Subring.subset_closure (Or.inr ⟨a, rfl⟩)
  have hC_mem : ∀ c ∈ R34 K, ∀ k, (C c : K[X]).coeff k ∈ R34 K := fun c hc k => by
    rw [coeff_C]; split_ifs; exact hc; exact (R34 K).zero_mem
  have hS : ∀ P : (OK K)[X], ∀ k, (toT K P).coeff k ∈ R34 K := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h1 h2 => intro k; rw [map_add, coeff_add]; exact (R34 K).add_mem (h1 k) (h2 k)
    | monomial n a =>
      intro k
      have hX : toT K (X : (OK K)[X]) = C (qInt : K)⁻¹ * X := by unfold toT; rw [coe_eval₂RingHom, eval₂_X]
      have hm : toT K (monomial n a) = C ((a : K) * ((qInt : K)⁻¹) ^ n) * X ^ n := by
        rw [← C_mul_X_pow_eq_monomial, map_mul, toT_C, map_pow, hX, mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
      rw [hm, coeff_C_mul, coeff_X_pow]
      split_ifs
      · rw [mul_one]; exact (R34 K).mul_mem (hOK_mem a) ((R34 K).pow_mem hqinv n)
      · rw [mul_zero]; exact (R34 K).zero_mem
  have hginv : ∃ Q : K[X], (∀ k, Q.coeff k ∈ R34 K) ∧
      mkJetJ K m (toT K (mapOK K (gPoly m))) * mkJetJ K m Q = 1 := by
    refine ⟨gInvPoly K m, ?_, by rw [toT_gPoly]; exact g_T_mul_gInvPoly_mod K m⟩
    have h8inv : (8 : K)⁻¹ ∈ R34 K := by
      have : (8 : K)⁻¹ = ((2 : K)⁻¹) ^ 3 := by norm_num
      rw [this]; exact (R34 K).pow_mem h2inv 3
    unfold gInvPoly
    refine R34_mul_coeff K (R34_mul_coeff K (hC_mem _ h8inv) fun k => ?_) fun k => ?_
    · rw [coeff_sub]; exact (R34 K).sub_mem (hC_mem 3 (ofNat_mem (R34 K) 3) k) (R34_g_T_coeff K m k)
    · rw [coeff_add, coeff_add]
      exact (R34 K).add_mem
        ((R34 K).add_mem (hC_mem 4 (ofNat_mem (R34 K) 4) k)
          (R34_mul_coeff K (hC_mem 2 (ofNat_mem (R34 K) 2)) (R34_V_T_coeff K m) k))
        (R34_pow_coeff K (R34_V_T_coeff K m) 2 k)
  have hf0inv : ∃ Q : K[X], (∀ k, Q.coeff k ∈ R34 K) ∧
      mkJetJ K m (toT K (mapOK K (f0Poly m))) * mkJetJ K m Q = 1 := by
    refine ⟨C (2 : K)⁻¹, hC_mem _ h2inv, ?_⟩
    rw [toT_f0Poly, map_add, map_mul, map_mul, map_pow, mkJetJ_J_pow_three, mul_zero, zero_mul, add_zero,
      ← map_mul, ← map_mul]; norm_num
  have hfinv : ∀ i : Fin (m + 1), ∃ Q : K[X], (∀ k, Q.coeff k ∈ R34 K) ∧
      mkJetJ K m (toT K (mapOK K (fPoly i))) * mkJetJ K m Q = 1 := by
    intro i
    let a : K[X] := C 3 * V_T K m * X ^ sExp i
    refine ⟨1 - a + a ^ 2, ?_, ?_⟩
    · have ha : ∀ k, a.coeff k ∈ R34 K :=
        R34_mul_coeff K (R34_mul_coeff K (hC_mem 3 (ofNat_mem (R34 K) 3)) (R34_V_T_coeff K m))
          fun k => by rw [coeff_X_pow]; split_ifs; exact (R34 K).one_mem; exact (R34 K).zero_mem
      intro k; rw [coeff_add, coeff_sub]
      refine (R34 K).add_mem ((R34 K).sub_mem ?_ (ha k)) (R34_pow_coeff K ha 2 k)
      rw [coeff_one]; split_ifs; exact (R34 K).one_mem; exact (R34 K).zero_mem
    · rw [toT_fPoly]
      have ha3 : mkJetJ K m a ^ 3 = 0 := by
        rw [← map_pow, ← map_zero (mkJetJ K m), mkJetJ_eq_iff, sub_zero]
        refine ⟨(C 3 * tau2_T K m * X ^ sExp i) ^ 3, ?_⟩
        dsimp only [a]; rw [V_T_eq_J_mul_tau2]; ring
      have h1 : mkJetJ K m (1 + a + C 3 * J_T K m ^ 3 * X ^ (degF i - 9 * dDeg m)) = 1 + mkJetJ K m a := by
        simp only [map_add, map_mul, map_pow, map_one, mkJetJ_J_pow_three, mul_zero, zero_mul, add_zero]
      change mkJetJ K m (1 + a + C 3 * J_T K m ^ 3 * X ^ (degF i - 9 * dDeg m)) * mkJetJ K m (1 - a + a ^ 2) = 1
      rw [h1, map_add, map_sub, map_one, map_pow]
      linear_combination ha3
  choose Qf hQf_mem hQf_inv using hfinv
  obtain ⟨Qg, hQg_mem, hQg_inv⟩ := hginv
  obtain ⟨Qf0, hQf0_mem, hQf0_inv⟩ := hf0inv
  have hFinv : ∃ Q : K[X], (∀ k, Q.coeff k ∈ R34 K) ∧
      mkJetJ K m (toT K (mapOK K (FPoly m))) * mkJetJ K m Q = 1 := by
    refine ⟨Qg * Qf0 * ∏ i, Qf i,
      R34_mul_coeff K (R34_mul_coeff K hQg_mem hQf0_mem)
        (Finset.prod_induction Qf (fun P => ∀ k, P.coeff k ∈ R34 K)
          (fun _ _ h1 h2 => R34_mul_coeff K h1 h2)
          (fun k => by rw [coeff_one]; split_ifs; exact (R34 K).one_mem; exact (R34 K).zero_mem)
          (fun i _ => hQf_mem i)), ?_⟩
    unfold FPoly
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_prod, map_prod, map_prod,
      map_mul, map_mul, map_prod]
    calc mkJetJ K m (toT K (mapOK K (gPoly m))) * mkJetJ K m (toT K (mapOK K (f0Poly m))) *
          (∏ i, mkJetJ K m (toT K (mapOK K (fPoly i)))) *
          (mkJetJ K m Qg * mkJetJ K m Qf0 * ∏ i, mkJetJ K m (Qf i))
        = (mkJetJ K m (toT K (mapOK K (gPoly m))) * mkJetJ K m Qg) *
          (mkJetJ K m (toT K (mapOK K (f0Poly m))) * mkJetJ K m Qf0) *
          ∏ i, (mkJetJ K m (toT K (mapOK K (fPoly i))) * mkJetJ K m (Qf i)) := by
            rw [Finset.prod_mul_distrib]; ring
      _ = 1 := by rw [hQg_inv, hQf0_inv, one_mul, one_mul]; exact Finset.prod_eq_one fun i _ => hQf_inv i
  obtain ⟨k, P, hP⟩ := IsLocalization.Away.surj (mapOK K (FPoly m)) z
  obtain ⟨Q, hQ_mem, hQ_inv⟩ := hFinv
  refine ⟨toT K P * Q ^ k, R34_mul_coeff K (hS P) (R34_pow_coeff K hQ_mem k), ?_⟩
  have h1 := congrArg (jetMapJ K m) hP
  rw [map_mul, map_pow, jetMapJ_algebraMap, jetMapJ_algebraMap] at h1
  have h2 : mkJetJ K m (toT K (mapOK K (FPoly m))) ^ k * mkJetJ K m Q ^ k = 1 := by
    rw [← mul_pow, hQ_inv, one_pow]
  rw [map_mul, map_pow, ← h1, mul_assoc, h2, mul_one]

lemma lift_poly_R34 (K : Type) [Field K] (P : K[X]) (hP : ∀ k, P.coeff k ∈ R34 K) :
    ∃ P_R : (R34 K)[X], P_R.map (R34 K).subtype = P := by
  classical
  refine ⟨∑ k ∈ P.support, Polynomial.monomial k ⟨P.coeff k, hP k⟩, ?_⟩
  ext k; simp only [coeff_map, finsetSum_coeff, coeff_monomial_apply]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k (fun b _ hbk => ite_eq_right hbk) (fun h => (h hk).elim), ite_eq_left rfl]; rfl
  · rw [Finset.sum_eq_zero (fun b hb => ite_eq_right (fun h : b = k => hk (h ▸ hb)))]
    rw [Polynomial.notMem_support_iff.mp hk]; rfl

lemma A_loc_module_fg (K : Type) [Field K] [CharZero K] {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) :
    (⊤ : Submodule (A_loc K H) (LocF K m)).FG := by
  classical
  let Tloc : LocF K m := algebraMap (OK K)[X] (LocF K m) (mapOK K TPoly)
  refine ⟨(Finset.range (9 * dDeg m)).image (fun j => Tloc ^ j), ?_⟩
  rw [eq_top_iff]; intro z _
  obtain ⟨u₂, hu₂, hu₂_jet⟩ := (exists_lift_rat_inv_two_17 K H).1
  obtain ⟨u17, hu17, hu17_jet⟩ := (exists_lift_rat_inv_two_17 K H).2
  have hlift_R34 : ∀ r ∈ R34 K, ∃ a : A_loc K H, jetMapJ K m (a : LocF K m) = mkJetJ K m (C r) := by
    intro r hr
    induction hr using Subring.closure_induction with
    | mem x hx =>
      rcases hx with (rfl | rfl) | ⟨a, rfl⟩
      · exact ⟨⟨u₂, hu₂⟩, hu₂_jet⟩
      · exact ⟨⟨u17, hu17⟩, hu17_jet⟩
      · exact ⟨⟨algebraMap (OK K)[X] (LocF K m) (C a),
          A_loc_of_jetJ_eq_C K H (γ := (a : K)) (by rw [jetMapJ_algebraMap, toT_C])⟩,
          by rw [jetMapJ_algebraMap, toT_C]⟩
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨1, by simp⟩
    | add x y _ _ hx hy => obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a + b, by simp [map_add, ha, hb]⟩
    | neg x _ hx => obtain ⟨a, ha⟩ := hx; exact ⟨-a, by simp [map_neg, ha]⟩
    | mul x y _ _ hx hy => obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a * b, by simp [map_mul, ha, hb]⟩
  obtain ⟨P, hP_mem, hP_jet⟩ := exists_jetJ_in_R34 K m z
  let Q := Polynomial.modByMonic P (J_T K m ^ 3)
  have hJ3_monic : (J_T K m ^ 3).Monic := (J_T_monic K m).pow 3
  have hQ_jet : mkJetJ K m P = mkJetJ K m Q := by
    rw [mkJetJ_eq_iff]
    exact ⟨Polynomial.divByMonic P (J_T K m ^ 3), by linear_combination (Polynomial.modByMonic_add_div P (J_T K m ^ 3)).symm⟩
  have hQ_deg : Q.natDegree < 9 * dDeg m := by
    have hlt := Polynomial.degree_modByMonic_lt P hJ3_monic
    by_cases hQ0 : Q = 0
    · rw [hQ0, natDegree_zero]; have := dDeg_pos m; omega
    · rw [degree_eq_natDegree hQ0, degree_eq_natDegree hJ3_monic.ne_zero, natDegree_pow, natDegree_J_T] at hlt
      have hlt' : Q.natDegree < 3 * (3 * dDeg m) := WithBot.coe_lt_coe.mp hlt
      omega
  have hQ_mem : ∀ k, Q.coeff k ∈ R34 K := by
    obtain ⟨P_R, hP_map⟩ := lift_poly_R34 K P hP_mem
    obtain ⟨J3_R, hJ3_map⟩ := lift_poly_R34 K (J_T K m ^ 3) (R34_pow_coeff K (R34_J_T_coeff K m) 3)
    have hJ3_R_monic : J3_R.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff]
      rw [show J3_R.natDegree = (J_T K m ^ 3).natDegree from by
        rw [← hJ3_map, natDegree_map_eq_of_injective Subtype.val_injective]]
      apply Subtype.ext
      have hc : (J3_R.coeff (J_T K m ^ 3).natDegree : K) = (J3_R.map (R34 K).subtype).coeff (J_T K m ^ 3).natDegree := by
        rw [coeff_map]; rfl
      rw [hc, hJ3_map]; exact hJ3_monic.leadingCoeff
    have hmod_map : (Polynomial.modByMonic P_R J3_R).map (R34 K).subtype = Q := by
      dsimp only [Q]; rw [← hP_map, ← hJ3_map]; exact Polynomial.map_modByMonic (R34 K).subtype hJ3_R_monic
    intro k; rw [← hmod_map, coeff_map]; exact ((Polynomial.modByMonic P_R J3_R).coeff k).2
  choose a ha using fun j : Fin (9 * dDeg m) => hlift_R34 (Q.coeff j.val) (hQ_mem j.val)
  let w : LocF K m := ∑ j : Fin (9 * dDeg m), (a j : LocF K m) * Tloc ^ j.val
  have hw_mem : w ∈ Submodule.span (A_loc K H) (↑((Finset.range (9 * dDeg m)).image (fun j => Tloc ^ j)) : Set _) := by
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (a j) (Submodule.subset_span ?_)
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range]; exact ⟨j.val, j.isLt, rfl⟩
  have hdiff_jet : jetMapJ K m (z - w) = 0 := by
    rw [map_sub, hP_jet, hQ_jet, sub_eq_zero]
    have hQ_sum : Q = ∑ j : Fin (9 * dDeg m), C (Q.coeff j.val) * X ^ j.val := by
      rw [Fin.sum_univ_eq_sum_range (fun k => C (Q.coeff k) * X ^ k) (9 * dDeg m)]
      exact Polynomial.as_sum_range_C_mul_X_pow' Q hQ_deg
    rw [hQ_sum, map_sum]; dsimp only [w]; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hTloc : jetMapJ K m Tloc = mkJetJ K m X := by dsimp [Tloc]; rw [jetMapJ_algebraMap, toT_TPoly]
    rw [map_mul, map_pow, map_mul, map_pow, ha j, hTloc]
  have hdiff_mem : z - w ∈ A_loc K H :=
    A_loc_of_jetJ_eq_C K H (γ := 0) (by simpa using hdiff_jet)
  have h1_mem : (1 : LocF K m) ∈
      Submodule.span (A_loc K H) (↑((Finset.range (9 * dDeg m)).image (fun j => Tloc ^ j)) : Set _) := by
    refine Submodule.subset_span ?_
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    exact ⟨0, by have := dDeg_pos m; omega, pow_zero _⟩
  have hzw : z = (⟨z - w, hdiff_mem⟩ : A_loc K H) • (1 : LocF K m) + w := by change z = (z - w) * 1 + w; ring
  rw [hzw]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1_mem) hw_mem

lemma A_loc_fg (K : Type) [Field K] [NumberField K] {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) : (A_loc K H).FG := by
  classical
  let bOK := NumberField.RingOfIntegers.basis K
  have hB_fg : (⊤ : Subalgebra ℤ (LocF K m)).FG := by
    let gens : Finset (LocF K m) :=
      insert (algebraMap (OK K)[X] (LocF K m) X)
        (insert (IsLocalization.Away.invSelf (mapOK K (FPoly m)))
          (Finset.univ.image fun i => algebraMap (OK K)[X] (LocF K m) (C (bOK i))))
    refine ⟨gens, ?_⟩
    rw [eq_top_iff]; intro z _
    obtain ⟨k, P, hP⟩ := IsLocalization.Away.surj (mapOK K (FPoly m)) z
    have hz : z = algebraMap (OK K)[X] (LocF K m) P *
        (IsLocalization.Away.invSelf (mapOK K (FPoly m))) ^ k := by
      rw [← hP, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    rw [hz]; clear hP hz
    have hC_mem : ∀ a : OK K, algebraMap (OK K)[X] (LocF K m) (C a) ∈ Algebra.adjoin ℤ (gens : Set _) := by
      intro a
      rw [← bOK.sum_repr a, map_sum, map_sum]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      rw [zsmul_eq_mul, map_mul, map_mul]
      refine Subalgebra.mul_mem _ ?_ (Algebra.subset_adjoin ?_)
      · have : algebraMap (OK K)[X] (LocF K m) (C ((bOK.repr a i : ℤ) : OK K)) =
            algebraMap ℤ (LocF K m) (bOK.repr a i) := by
          have hC : C ((bOK.repr a i : ℤ) : OK K) = ((bOK.repr a i : ℤ) : (OK K)[X]) := by simp
          rw [hC, map_intCast, eq_intCast]
        rw [this]; exact Subalgebra.algebraMap_mem _ _
      · simp only [gens, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.mem_insert_iff,
          Set.mem_image, Set.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨i, rfl⟩)
    apply Subalgebra.mul_mem
    · induction P using Polynomial.induction_on' with
      | add P₁ P₂ h1 h2 => rw [map_add]; exact Subalgebra.add_mem _ h1 h2
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
        exact Subalgebra.mul_mem _ (hC_mem a)
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp [gens])) n)
    · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp [gens])) k
  exact (Subalgebra.fg_top (A_loc K H)).mp
    (fg_of_fg_of_fg ℤ (A_loc K H) (LocF K m) hB_fg (A_loc_module_fg K H) Subtype.val_injective)

lemma A_sub_fg (K : Type) [Field K] [NumberField K] {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) : (A_sub K H).FG :=
  (A_loc_fg K H).map (locAlgHom K m)

lemma A_sub_isFractionRing (K : Type) [Field K] [NumberField K] {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) :
    IsFractionRing (A_sub K H) (RatFunc K) := by
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · intro y
    exact isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero y.2 (Subtype.ext h0)
  · intro z
    obtain ⟨⟨P, Q⟩, hPQ⟩ := IsLocalization.surj (nonZeroDivisors K[X]) z
    have hQ_ne : (Q : K[X]) ≠ 0 := nonZeroDivisors.ne_zero Q.2
    obtain ⟨d, P', Q', hd_ne, hP', hQ'⟩ := exists_clear_denom_OK K P Q
    have hQ'_ne : Q' ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hQ'
      exact mul_ne_zero (C_ne_zero.mpr (by exact_mod_cast hd_ne)) hQ_ne hQ'.symm
    let J3 : (OK K)[X] := mapOK K (JPoly m ^ 3)
    have hJ3_ne : JPoly m ^ 3 ≠ 0 := pow_ne_zero 3 fun h0 => by
      have := coeff_zero_JPoly m; rw [h0, coeff_zero] at this; omega
    have hjet_mul : ∀ R : (OK K)[X], jetMapJ K m (algebraMap (OK K)[X] (LocF K m) (J3 * R)) = 0 := fun R => by
      rw [jetMapJ_algebraMap, map_mul, map_mul]
      dsimp only [J3]
      rw [map_pow, map_pow, toT_JPoly, map_pow, mkJetJ_J_pow_three, zero_mul]
    let uP : LocF K m := algebraMap (OK K)[X] (LocF K m) (J3 * P')
    let uQ : LocF K m := algebraMap (OK K)[X] (LocF K m) (J3 * Q')
    have huP_mem : uP ∈ A_loc K H := A_loc_of_jetJ_eq_C K H (γ := 0) (by simpa [uP] using hjet_mul P')
    have huQ_mem : uQ ∈ A_loc K H := A_loc_of_jetJ_eq_C K H (γ := 0) (by simpa [uQ] using hjet_mul Q')
    let aP : A_sub K H := ⟨locMap K m uP, ⟨uP, huP_mem, rfl⟩⟩
    let aQ : A_sub K H := ⟨locMap K m uQ, ⟨uQ, huQ_mem, rfl⟩⟩
    have haQ_ne : aQ ≠ 0 := by
      intro h0
      have hval : locMap K m uQ = 0 := congrArg Subtype.val h0
      dsimp only [uQ] at hval
      rw [locMap_algebraMap, map_mul] at hval
      have hJ3_rf : embedOK K J3 ≠ 0 := fun h =>
        hJ3_ne (embedIntK_injective K (h.trans (map_zero _).symm))
      have hQ'_rf : embedOK K Q' ≠ 0 := fun h =>
        hQ'_ne (embedOK_injective K (h.trans (map_zero _).symm))
      exact mul_ne_zero hJ3_rf hQ'_rf hval
    refine ⟨(aP, ⟨aQ, mem_nonZeroDivisors_of_ne_zero haQ_ne⟩), ?_⟩
    change z * locMap K m uQ = locMap K m uP
    dsimp only [uP, uQ]
    rw [locMap_algebraMap, locMap_algebraMap, map_mul, map_mul]
    have hP'_rf : embedOK K P' = algebraMap K[X] (RatFunc K) (C (d : K)) * algebraMap K[X] (RatFunc K) P := by
      unfold embedOK; rw [RingHom.comp_apply, coe_mapRingHom, hP', map_mul]
    have hQ'_rf : embedOK K Q' = algebraMap K[X] (RatFunc K) (C (d : K)) * algebraMap K[X] (RatFunc K) Q := by
      unfold embedOK; rw [RingHom.comp_apply, coe_mapRingHom, hQ', map_mul]
    rw [hP'_rf, hQ'_rf]
    calc z * (embedOK K J3 * (algebraMap K[X] (RatFunc K) (C (d : K)) * algebraMap K[X] (RatFunc K) Q))
        = embedOK K J3 * algebraMap K[X] (RatFunc K) (C (d : K)) * (z * algebraMap K[X] (RatFunc K) Q) := by ring
      _ = embedOK K J3 * algebraMap K[X] (RatFunc K) (C (d : K)) * algebraMap K[X] (RatFunc K) P := by rw [hPQ]
      _ = embedOK K J3 * (algebraMap K[X] (RatFunc K) (C (d : K)) * algebraMap K[X] (RatFunc K) P) := by ring
  · intro x y hxy
    exact ⟨1, by simp [Subtype.ext hxy]⟩

lemma isIntegral_A_sub_iff_mem_range (K : Type) [Field K] [NumberField K] {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (z : RatFunc K) :
    IsIntegral (A_sub K H) z ↔ z ∈ (locAlgHom K m).range := by
  let B_sub : Subalgebra ℤ (RatFunc K) := (locAlgHom K m).range
  have hAB : A_sub K H ≤ B_sub := fun _ ⟨w, _, hw⟩ => ⟨w, hw⟩
  constructor
  · intro hz
    have : IsDomain (LocF K m) := locAway_isDomain K m
    have : IsIntegrallyClosed (LocF K m) := locAway_isIntegrallyClosed K m
    have : IsFractionRing B_sub (RatFunc K) := by
      have : IsFractionRing (A_sub K H) (RatFunc K) := A_sub_isFractionRing K H
      refine ⟨⟨?_, ?_, ?_⟩⟩
      · intro y; exact isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero y.2 (Subtype.ext h0)
      · intro r
        obtain ⟨⟨aP, aQ⟩, hPQ⟩ := IsLocalization.surj (nonZeroDivisors (A_sub K H)) r
        have hQ_ne : (⟨aQ.1.1, hAB aQ.1.2⟩ : B_sub) ≠ 0 := fun h0 =>
          nonZeroDivisors.ne_zero aQ.2 (Subtype.ext (show aQ.1.1 = 0 from Subtype.ext_iff.mp h0))
        exact ⟨(⟨aP.1, hAB aP.2⟩, ⟨⟨aQ.1.1, hAB aQ.1.2⟩, mem_nonZeroDivisors_of_ne_zero hQ_ne⟩), hPQ⟩
      · intro x y hxy; exact ⟨1, by simp [Subtype.ext hxy]⟩
    let eB : LocF K m ≃+* B_sub := RingEquiv.ofBijective (locAlgHom K m).rangeRestrict
      ⟨fun a b h => locMap_injective K m (congrArg Subtype.val h), fun ⟨_, w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩
    have hM : Submonoid.map eB.toMonoidHom (nonZeroDivisors (LocF K m)) = nonZeroDivisors B_sub := by
      ext y
      simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
      constructor
      · rintro ⟨x, hx, rfl⟩ h0; exact hx (eB.injective (h0.trans (map_zero eB).symm))
      · intro hy0
        refine ⟨eB.symm y, ?_, eB.apply_symm_apply y⟩
        intro h0; apply hy0; rw [← eB.apply_symm_apply y, h0, map_zero]
    let F := FractionRing (LocF K m)
    let eF : F ≃+* RatFunc K := IsLocalization.ringEquivOfRingEquiv F (RatFunc K) eB hM
    have heF_alg : ∀ w : LocF K m, eF (algebraMap (LocF K m) F w) = locMap K m w := fun w => by
      dsimp only [eF]
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      rfl
    obtain ⟨P, hP_monic, hP_eval⟩ := hz
    let ψ : A_sub K H →+* LocF K m := eB.symm.toRingHom.comp (Subalgebra.inclusion hAB).toRingHom
    have hψ_loc : ∀ a : A_sub K H, locMap K m (ψ a) = (a : RatFunc K) := fun a => by
      have h1 : eB (ψ a) = ⟨a.1, hAB a.2⟩ := eB.apply_symm_apply ⟨a.1, hAB a.2⟩
      exact congrArg Subtype.val h1
    let z' : F := eF.symm z
    have hP'_eval : Polynomial.eval₂ (algebraMap (LocF K m) F) z' (P.map ψ) = 0 := by
      apply eF.injective
      change eF.toRingHom (Polynomial.eval₂ (algebraMap (LocF K m) F) z' (P.map ψ)) = eF.toRingHom 0
      rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
      have hcomp : (eF.toRingHom.comp (algebraMap (LocF K m) F)).comp ψ =
          algebraMap (A_sub K H) (RatFunc K) := by
        ext a; simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, heF_alg, hψ_loc]; rfl
      rw [hcomp]
      change Polynomial.eval₂ (algebraMap (A_sub K H) (RatFunc K)) (eF z') P = 0
      rw [eF.apply_symm_apply]
      exact hP_eval
    have hz'_int : IsIntegral (LocF K m) z' := ⟨P.map ψ, hP_monic.map ψ, hP'_eval⟩
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz'_int
    refine ⟨w, ?_⟩
    change locMap K m w = z
    rw [← heF_alg w, hw, eF.apply_symm_apply]
  · rintro ⟨w, rfl⟩
    have : Module.Finite (A_loc K H) (LocF K m) := ⟨A_loc_module_fg K H⟩
    have : Algebra.IsIntegral (A_loc K H) (LocF K m) :=
      Algebra.IsIntegral.of_finite (A_loc K H) (LocF K m)
    obtain ⟨P, hP_monic, hP_eval⟩ := Algebra.IsIntegral.isIntegral (R := A_loc K H) w
    let φ : A_loc K H →+* A_sub K H :=
      { toFun := fun a => ⟨locMap K m a.1, ⟨a.1, a.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ _ _) }
    refine ⟨P.map φ, hP_monic.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (A_sub K H) (RatFunc K)).comp φ =
        (locMap K m).comp (algebraMap (A_loc K H) (LocF K m)) := by
      ext a; rfl
    rw [hcomp]
    change Polynomial.eval₂ ((locMap K m).comp (algebraMap (A_loc K H) (LocF K m))) (locMap K m w) P = 0
    rw [← Polynomial.hom_eval₂, hP_eval, map_zero]

end
end QFN

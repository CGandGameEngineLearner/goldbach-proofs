import Mathlib

namespace QFN

open Polynomial
noncomputable section

/-! ### Section 1: Polynomials of 2-power degrees and irreducibility over odd-degree number fields -/

def qInt : ℤ := 17

def sExp {m : ℕ} (i : Fin (m + 1)) : ℕ := 3 ^ i.val

def dDeg (m : ℕ) : ℕ := 2 ^ (2 * m + 3)

def degF0 (m : ℕ) : ℕ := 2 ^ (2 * m + 7)

def degF {m : ℕ} (i : Fin (m + 1)) : ℕ := 2 ^ (2 * m + 8 + i.val)

def TPoly : ℤ[X] := C qInt * X

def zPoly (m : ℕ) : ℤ[X] := 1 + TPoly ^ dDeg m

def gPoly (m : ℕ) : ℤ[X] := C 2 + zPoly m ^ 2

def tau1Poly (m : ℕ) : ℤ[X] := gPoly m - 1

def tau2Poly (m : ℕ) : ℤ[X] := zPoly m

def JPoly (m : ℕ) : ℤ[X] := tau1Poly m * tau2Poly m

def VPoly (m : ℕ) : ℤ[X] := tau1Poly m * zPoly m ^ 2

def f0Poly (m : ℕ) : ℤ[X] :=
  C 2 + C 3 * JPoly m ^ 3 * TPoly ^ (degF0 m - 9 * dDeg m)

def fPoly {m : ℕ} (i : Fin (m + 1)) : ℤ[X] :=
  1 + C 3 * VPoly m * TPoly ^ sExp i + C 3 * JPoly m ^ 3 * TPoly ^ (degF i - 9 * dDeg m)

def basePoly (m : ℕ) : Fin (m + 3) → ℤ[X] :=
  Fin.cons (gPoly m) (Fin.cons (f0Poly m) (fPoly (m := m)))

def FPoly (m : ℕ) : ℤ[X] :=
  gPoly m * f0Poly m * ∏ i : Fin (m + 1), fPoly i

lemma FPoly_eq_prod_base (m : ℕ) : FPoly m = ∏ j : Fin (m + 3), basePoly m j := by
  rw [Fin.prod_univ_succ (basePoly m)]
  simp only [basePoly, Fin.cons_zero, Fin.cons_succ]
  rw [Fin.prod_univ_succ (Fin.cons (f0Poly m) (fPoly (m := m)))]
  simp only [Fin.cons_zero, Fin.cons_succ]
  unfold FPoly; ring

lemma dDeg_pos (m : ℕ) : 0 < dDeg m := Nat.pow_pos (by decide)

lemma sExp_pos {m : ℕ} (i : Fin (m + 1)) : 0 < sExp i := Nat.pow_pos (by decide)

lemma two_mul_sExp_lt_dDeg {m : ℕ} (i : Fin (m + 1)) : 2 * sExp i < dDeg m := by
  unfold sExp dDeg
  have h1 : 3 ^ i.val ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp i.isLt)
  have h2 : 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
  have h3 : 4 ^ m = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  have h4 : 2 ^ (2 * m + 3) = 8 * 2 ^ (2 * m) := by rw [pow_add]; ring
  have hpos : 0 < 2 ^ (2 * m) := Nat.pow_pos (by decide)
  omega

lemma nine_mul_dDeg_lt_degF0 (m : ℕ) : 9 * dDeg m < degF0 m := by
  unfold dDeg degF0
  have h : 2 ^ (2 * m + 7) = 16 * 2 ^ (2 * m + 3) := by
    rw [show 2 * m + 7 = (2 * m + 3) + 4 by omega, pow_add]; ring
  have hpos : 0 < 2 ^ (2 * m + 3) := Nat.pow_pos (by decide)
  omega

lemma nine_mul_dDeg_lt_degF {m : ℕ} (i : Fin (m + 1)) : 9 * dDeg m < degF i := by
  unfold dDeg degF
  have h1 : 2 ^ (2 * m + 7) ≤ 2 ^ (2 * m + 8 + i.val) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 9 * 2 ^ (2 * m + 3) < 2 ^ (2 * m + 7) := nine_mul_dDeg_lt_degF0 m
  omega

lemma TPoly_pow (k : ℕ) : TPoly ^ k = C (qInt ^ k) * X ^ k := by
  unfold TPoly; rw [mul_pow, ← map_pow]

lemma coeff_TPoly_pow (k n : ℕ) : (TPoly ^ k).coeff n = if n = k then qInt ^ k else 0 := by
  rw [TPoly_pow, coeff_C_mul_X_pow]

lemma natDegree_TPoly_pow (k : ℕ) : (TPoly ^ k).natDegree = k := by
  rw [TPoly_pow, natDegree_C_mul_X_pow _ _ (pow_ne_zero k (by decide : qInt ≠ 0))]

lemma leadingCoeff_TPoly_pow (k : ℕ) : (TPoly ^ k).leadingCoeff = qInt ^ k := by
  rw [TPoly_pow, leadingCoeff_C_mul_X_pow]

lemma gPoly_expand (m : ℕ) : gPoly m = C 3 + C 2 * TPoly ^ dDeg m + TPoly ^ (2 * dDeg m) := by
  unfold gPoly zPoly
  rw [show (C (2 : ℤ) : ℤ[X]) = 2 from map_ofNat C 2,
      show (C (3 : ℤ) : ℤ[X]) = 3 from map_ofNat C 3,
      show 2 * dDeg m = dDeg m + dDeg m by ring, pow_add]
  ring

lemma natDegree_zPoly (m : ℕ) : (zPoly m).natDegree = dDeg m := by
  unfold zPoly
  rw [add_comm, show (1 : ℤ[X]) = C 1 from rfl, natDegree_add_C, natDegree_TPoly_pow]

lemma leadingCoeff_zPoly (m : ℕ) : (zPoly m).leadingCoeff = qInt ^ dDeg m := by
  unfold zPoly
  rw [leadingCoeff_add_of_degree_lt]
  · exact leadingCoeff_TPoly_pow (dDeg m)
  · rw [show (1 : ℤ[X]) = C 1 from rfl, degree_C (by decide),
      degree_eq_natDegree (by rw [TPoly_pow]; exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (by decide))) (pow_ne_zero _ X_ne_zero)),
      natDegree_TPoly_pow]
    exact WithBot.coe_lt_coe.mpr (dDeg_pos m)

lemma natDegree_gPoly (m : ℕ) : (gPoly m).natDegree = 2 * dDeg m := by
  unfold gPoly
  rw [add_comm, natDegree_add_C, natDegree_pow, natDegree_zPoly]

lemma leadingCoeff_gPoly (m : ℕ) : (gPoly m).leadingCoeff = qInt ^ (2 * dDeg m) := by
  unfold gPoly
  rw [leadingCoeff_add_of_degree_lt]
  · rw [leadingCoeff_pow, leadingCoeff_zPoly, ← pow_mul, mul_comm]
  · have hpos : 0 < (zPoly m ^ 2).natDegree := by rw [natDegree_pow, natDegree_zPoly]; have := dDeg_pos m; omega
    have hne : zPoly m ^ 2 ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hpos; omega
    rw [degree_C (by decide), degree_eq_natDegree hne]
    exact WithBot.coe_lt_coe.mpr hpos

lemma coeff_zero_zPoly (m : ℕ) : (zPoly m).coeff 0 = 1 := by
  unfold zPoly; rw [coeff_add, coeff_one, ite_eq_left rfl, coeff_TPoly_pow, ite_eq_right (dDeg_pos m).ne, add_zero]

lemma coeff_zero_gPoly (m : ℕ) : (gPoly m).coeff 0 = 3 := by
  unfold gPoly
  rw [coeff_add, coeff_C_zero, sq, mul_coeff_zero, coeff_zero_zPoly]
  norm_num

lemma coeff_zero_tau1Poly (m : ℕ) : (tau1Poly m).coeff 0 = 2 := by
  unfold tau1Poly; rw [coeff_sub, coeff_zero_gPoly, coeff_one, ite_eq_left rfl]; norm_num

lemma coeff_zero_JPoly (m : ℕ) : (JPoly m).coeff 0 = 2 := by
  unfold JPoly tau2Poly; rw [mul_coeff_zero, coeff_zero_tau1Poly, coeff_zero_zPoly, mul_one]

lemma natDegree_tau1Poly (m : ℕ) : (tau1Poly m).natDegree = 2 * dDeg m := by
  unfold tau1Poly
  rw [sub_eq_add_neg, show -(1 : ℤ[X]) = C (-1) by simp, natDegree_add_C, natDegree_gPoly]

lemma leadingCoeff_tau1Poly (m : ℕ) : (tau1Poly m).leadingCoeff = qInt ^ (2 * dDeg m) := by
  unfold tau1Poly
  rw [sub_eq_add_neg, show -(1 : ℤ[X]) = C (-1) by simp, leadingCoeff_add_of_degree_lt']
  · exact leadingCoeff_gPoly m
  · have hpos : 0 < (gPoly m).natDegree := by rw [natDegree_gPoly]; have := dDeg_pos m; omega
    have hne : gPoly m ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hpos; omega
    rw [degree_C (by decide), degree_eq_natDegree hne]
    exact WithBot.coe_lt_coe.mpr hpos

lemma natDegree_JPoly (m : ℕ) : (JPoly m).natDegree = 3 * dDeg m := by
  unfold JPoly tau2Poly
  have h1 : tau1Poly m ≠ 0 := fun h0 => by have := coeff_zero_tau1Poly m; rw [h0, coeff_zero] at this; omega
  have h2 : zPoly m ≠ 0 := fun h0 => by have := coeff_zero_zPoly m; rw [h0, coeff_zero] at this; omega
  rw [natDegree_mul h1 h2, natDegree_tau1Poly, natDegree_zPoly]; ring

lemma leadingCoeff_JPoly (m : ℕ) : (JPoly m).leadingCoeff = qInt ^ (3 * dDeg m) := by
  unfold JPoly tau2Poly
  rw [leadingCoeff_mul, leadingCoeff_tau1Poly, leadingCoeff_zPoly, ← pow_add]
  congr 1; ring

lemma natDegree_VPoly (m : ℕ) : (VPoly m).natDegree = 4 * dDeg m := by
  unfold VPoly
  have h1 : tau1Poly m ≠ 0 := fun h0 => by have := coeff_zero_tau1Poly m; rw [h0, coeff_zero] at this; omega
  have h2 : zPoly m ^ 2 ≠ 0 := pow_ne_zero 2 fun h0 => by have := coeff_zero_zPoly m; rw [h0, coeff_zero] at this; omega
  rw [natDegree_mul h1 h2, natDegree_tau1Poly, natDegree_pow, natDegree_zPoly]; ring

lemma natDegree_f0_rhs (m : ℕ) :
    (C 3 * JPoly m ^ 3 * TPoly ^ (degF0 m - 9 * dDeg m)).natDegree = degF0 m := by
  have hJ : JPoly m ^ 3 ≠ 0 := pow_ne_zero 3 fun h0 => by have := coeff_zero_JPoly m; rw [h0, coeff_zero] at this; omega
  have hT : TPoly ^ (degF0 m - 9 * dDeg m) ≠ 0 := by
    rw [TPoly_pow]; exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (by decide))) (pow_ne_zero _ X_ne_zero)
  rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr (by decide)) hJ) hT,
    natDegree_C_mul (by decide : (3 : ℤ) ≠ 0), natDegree_pow, natDegree_JPoly, natDegree_TPoly_pow]
  have := nine_mul_dDeg_lt_degF0 m; omega

lemma leadingCoeff_f0_rhs (m : ℕ) :
    (C 3 * JPoly m ^ 3 * TPoly ^ (degF0 m - 9 * dDeg m)).leadingCoeff = 3 * qInt ^ degF0 m := by
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, leadingCoeff_JPoly,
    leadingCoeff_TPoly_pow, mul_assoc, ← pow_mul, ← pow_add]
  congr 2; have := nine_mul_dDeg_lt_degF0 m; omega

lemma natDegree_f0Poly (m : ℕ) : (f0Poly m).natDegree = degF0 m := by
  unfold f0Poly; rw [add_comm, natDegree_add_C, natDegree_f0_rhs]

lemma leadingCoeff_f0Poly (m : ℕ) : (f0Poly m).leadingCoeff = 3 * qInt ^ degF0 m := by
  unfold f0Poly
  rw [add_comm, leadingCoeff_add_of_degree_lt']
  · exact leadingCoeff_f0_rhs m
  · have hpos : 0 < degF0 m := Nat.pow_pos (by decide)
    have hne : C 3 * JPoly m ^ 3 * TPoly ^ (degF0 m - 9 * dDeg m) ≠ 0 := fun h0 => by
      have := natDegree_f0_rhs m; rw [h0, natDegree_zero] at this; omega
    rw [degree_C (by decide), degree_eq_natDegree hne, natDegree_f0_rhs]
    exact WithBot.coe_lt_coe.mpr hpos

lemma coeff_zero_f0Poly (m : ℕ) : (f0Poly m).coeff 0 = 2 := by
  unfold f0Poly
  have hpos : 0 < degF0 m - 9 * dDeg m := by have := nine_mul_dDeg_lt_degF0 m; omega
  rw [coeff_add, coeff_C_zero, mul_coeff_zero, coeff_TPoly_pow, ite_eq_right (fun h => hpos.ne' h.symm),
    mul_zero, add_zero]

lemma natDegree_f_rhs {m : ℕ} (i : Fin (m + 1)) :
    (C 3 * JPoly m ^ 3 * TPoly ^ (degF i - 9 * dDeg m)).natDegree = degF i := by
  have hJ : JPoly m ^ 3 ≠ 0 := pow_ne_zero 3 fun h0 => by have := coeff_zero_JPoly m; rw [h0, coeff_zero] at this; omega
  have hT : TPoly ^ (degF i - 9 * dDeg m) ≠ 0 := by
    rw [TPoly_pow]; exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (by decide))) (pow_ne_zero _ X_ne_zero)
  rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr (by decide)) hJ) hT,
    natDegree_C_mul (by decide : (3 : ℤ) ≠ 0), natDegree_pow, natDegree_JPoly, natDegree_TPoly_pow]
  have := nine_mul_dDeg_lt_degF i; omega

lemma leadingCoeff_f_rhs {m : ℕ} (i : Fin (m + 1)) :
    (C 3 * JPoly m ^ 3 * TPoly ^ (degF i - 9 * dDeg m)).leadingCoeff = 3 * qInt ^ degF i := by
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, leadingCoeff_JPoly,
    leadingCoeff_TPoly_pow, mul_assoc, ← pow_mul, ← pow_add]
  congr 2; have := nine_mul_dDeg_lt_degF i; omega

lemma natDegree_f_lhs_lt {m : ℕ} (i : Fin (m + 1)) :
    (1 + C 3 * VPoly m * TPoly ^ sExp i).natDegree < degF i := by
  have h1 : (1 + C 3 * VPoly m * TPoly ^ sExp i).natDegree ≤ 4 * dDeg m + sExp i := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_TPoly_pow]
    exact Nat.add_le_add_right ((natDegree_C_mul_le _ _).trans (natDegree_VPoly m).le) _
  have h2 := two_mul_sExp_lt_dDeg i
  have h3 := nine_mul_dDeg_lt_degF i
  omega

lemma natDegree_fPoly {m : ℕ} (i : Fin (m + 1)) : (fPoly i).natDegree = degF i := by
  unfold fPoly
  rw [natDegree_add_eq_right_of_natDegree_lt]
  · exact natDegree_f_rhs i
  · rw [natDegree_f_rhs]; exact natDegree_f_lhs_lt i

lemma leadingCoeff_fPoly {m : ℕ} (i : Fin (m + 1)) : (fPoly i).leadingCoeff = 3 * qInt ^ degF i := by
  unfold fPoly
  rw [leadingCoeff_add_of_degree_lt]
  · exact leadingCoeff_f_rhs i
  · refine (degree_le_natDegree.trans_lt ?_)
    have hpos : 0 < degF i := Nat.pow_pos (by decide)
    have hne : C 3 * JPoly m ^ 3 * TPoly ^ (degF i - 9 * dDeg m) ≠ 0 := fun h0 => by
      have := natDegree_f_rhs i; rw [h0, natDegree_zero] at this; omega
    rw [degree_eq_natDegree hne, natDegree_f_rhs]
    exact WithBot.coe_lt_coe.mpr (natDegree_f_lhs_lt i)

lemma coeff_zero_fPoly {m : ℕ} (i : Fin (m + 1)) : (fPoly i).coeff 0 = 1 := by
  unfold fPoly
  have hpos1 : 0 < sExp i := sExp_pos i
  have hpos2 : 0 < degF i - 9 * dDeg m := by have := nine_mul_dDeg_lt_degF i; omega
  rw [coeff_add, coeff_add, coeff_one, ite_eq_left rfl, mul_coeff_zero, coeff_TPoly_pow,
    ite_eq_right (fun h => hpos1.ne' h.symm), mul_zero, add_zero, mul_coeff_zero, coeff_TPoly_pow,
    ite_eq_right (fun h => hpos2.ne' h.symm), mul_zero, add_zero]

lemma isPrimitive_pow {P : ℤ[X]} (hP : P.IsPrimitive) (n : ℕ) : (P ^ n).IsPrimitive := by
  induction n with
  | zero => exact isPrimitive_one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

lemma isUnit_int_of_dvd_coprime {r a b : ℤ} (ha : r ∣ a) (hb : r ∣ b) (hcop : IsCoprime a b) : IsUnit r := by
  obtain ⟨u, v, huv⟩ := hcop
  exact isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v))

lemma prim_of_coprime (P : ℤ[X]) (h : IsCoprime (P.coeff 0) P.leadingCoeff) : P.IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  exact isUnit_int_of_dvd_coprime (hr 0) (hr _) h

lemma gPoly_isPrimitive (m : ℕ) : (gPoly m).IsPrimitive := by
  apply prim_of_coprime
  rw [coeff_zero_gPoly, leadingCoeff_gPoly]
  exact (show IsCoprime (3 : ℤ) qInt from ⟨6, -1, by unfold qInt; norm_num⟩).pow_right

lemma f0Poly_isPrimitive (m : ℕ) : (f0Poly m).IsPrimitive := by
  apply prim_of_coprime
  rw [coeff_zero_f0Poly, leadingCoeff_f0Poly]
  exact (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).mul_right
    ((show IsCoprime (2 : ℤ) qInt from ⟨-8, 1, by unfold qInt; norm_num⟩).pow_right)

lemma fPoly_isPrimitive {m : ℕ} (i : Fin (m + 1)) : (fPoly i).IsPrimitive := by
  apply prim_of_coprime
  rw [coeff_zero_fPoly]
  exact isCoprime_one_left

lemma basePoly_isPrimitive (m : ℕ) (j : Fin (m + 3)) : (basePoly m j).IsPrimitive := by
  refine Fin.cases (gPoly_isPrimitive m) (Fin.cases (f0Poly_isPrimitive m) (fun i => fPoly_isPrimitive i)) j

lemma FPoly_isPrimitive (m : ℕ) : (FPoly m).IsPrimitive := by
  rw [FPoly_eq_prod_base]
  exact Finset.prod_induction (basePoly m) (fun P => P.IsPrimitive) (fun _ _ ha hb => ha.mul hb)
    isPrimitive_one (fun j _ => basePoly_isPrimitive m j)

lemma FPoly_ne_zero (m : ℕ) : FPoly m ≠ 0 := by
  have h := FPoly_isPrimitive m
  intro h0; rw [h0] at h; exact not_isUnit_zero (h 0 (by simp))

/-! ### Irreducibility of `f0Poly`, `fPoly`, and `gPoly` over `ℚ` -/

lemma irr_crit_mod3 (P : ℤ[X]) (hd : 0 < P.natDegree) (hprim : P.IsPrimitive)
    (hu : IsUnit (P.map (Int.castRingHom (ZMod 3))))
    (h9 : ¬ (9 : ℤ) ∣ P.leadingCoeff) : Irreducible P := by
  refine ⟨fun huP => by have := natDegree_eq_zero_of_isUnit huP; omega, ?_⟩
  intro a b hab
  have hmab : IsUnit (a.map (Int.castRingHom (ZMod 3)) * b.map (Int.castRingHom (ZMod 3))) := by
    rwa [← Polynomial.map_mul, ← hab]
  have ua : (a.map (Int.castRingHom (ZMod 3))).natDegree = 0 :=
    natDegree_eq_zero_of_isUnit (isUnit_of_mul_isUnit_left hmab)
  have ub : (b.map (Int.castRingHom (ZMod 3))).natDegree = 0 :=
    natDegree_eq_zero_of_isUnit (isUnit_of_mul_isUnit_right hmab)
  have hunit0 : ∀ c : ℤ[X], c ∣ P → c.natDegree = 0 → IsUnit c := fun c hc h0 => by
    rw [eq_C_of_natDegree_eq_zero h0] at hc ⊢; exact isUnit_C.mpr (hprim _ hc)
  have hlead3 : ∀ c : ℤ[X], 0 < c.natDegree → (c.map (Int.castRingHom (ZMod 3))).natDegree = 0 →
      (3 : ℤ) ∣ c.leadingCoeff := fun c hcd hc0 => by
    have hcoeff : (c.map (Int.castRingHom (ZMod 3))).coeff c.natDegree = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_map, eq_intCast] at hcoeff
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hcoeff
  by_cases ha : a.natDegree = 0
  · exact Or.inl (hunit0 a ⟨b, hab⟩ ha)
  · by_cases hb : b.natDegree = 0
    · exact Or.inr (hunit0 b ⟨a, by rw [hab, mul_comm]⟩ hb)
    · exfalso; apply h9
      obtain ⟨x, hx⟩ := hlead3 a (Nat.pos_of_ne_zero ha) ua
      obtain ⟨y, hy⟩ := hlead3 b (Nat.pos_of_ne_zero hb) ub
      exact ⟨x * y, by rw [hab, leadingCoeff_mul, hx, hy]; ring⟩

lemma not_nine_dvd_three_mul_qInt_pow (k : ℕ) : ¬ (9 : ℤ) ∣ 3 * qInt ^ k := by
  intro ⟨t, ht⟩
  have h3 : (3 : ℤ) ∣ qInt ^ k := ⟨t, by linarith⟩
  have h1 : IsCoprime (3 : ℤ) (qInt ^ k) :=
    (show IsCoprime (3 : ℤ) qInt from ⟨6, -1, by unfold qInt; norm_num⟩).pow_right
  have hu := isUnit_int_of_dvd_coprime (dvd_refl 3) h3 h1
  rw [Int.isUnit_iff] at hu; omega

lemma f0Poly_map_rat_irreducible (m : ℕ) :
    Irreducible ((f0Poly m).map (algebraMap ℤ ℚ)) := by
  rw [← (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (f0Poly_isPrimitive m))]
  refine irr_crit_mod3 (f0Poly m) (by rw [natDegree_f0Poly]; exact Nat.pow_pos (by decide))
    (f0Poly_isPrimitive m) ?_ (by rw [leadingCoeff_f0Poly]; exact not_nine_dvd_three_mul_qInt_pow _)
  have hmap : (f0Poly m).map (Int.castRingHom (ZMod 3)) = C (2 : ZMod 3) := by
    unfold f0Poly
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C]
    have h3 : (Int.castRingHom (ZMod 3)) 3 = 0 := by decide
    have h2 : (Int.castRingHom (ZMod 3)) 2 = 2 := by decide
    rw [h3, h2, map_zero, zero_mul, zero_mul, add_zero]
  rw [hmap]
  exact isUnit_C.mpr (by decide : IsUnit (2 : ZMod 3))

lemma fPoly_map_rat_irreducible {m : ℕ} (i : Fin (m + 1)) :
    Irreducible ((fPoly i).map (algebraMap ℤ ℚ)) := by
  rw [← (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (fPoly_isPrimitive i))]
  refine irr_crit_mod3 (fPoly i) (by rw [natDegree_fPoly]; exact Nat.pow_pos (by decide))
    (fPoly_isPrimitive i) ?_ (by rw [leadingCoeff_fPoly]; exact not_nine_dvd_three_mul_qInt_pow _)
  have hmap : (fPoly i).map (Int.castRingHom (ZMod 3)) = 1 := by
    unfold fPoly
    rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
    have h3 : (Int.castRingHom (ZMod 3)) 3 = 0 := by decide
    rw [h3, map_zero, zero_mul, zero_mul, add_zero, zero_mul, zero_mul, add_zero]
  rw [hmap]; exact isUnit_one

def gMonic (d : ℕ) : ℤ[X] := X ^ (2 * d) + C 2 * X ^ d + C 3

lemma gMonic_monic (d : ℕ) (hd : 0 < d) : (gMonic d).Monic := by
  unfold gMonic
  have hlt : (C 2 * X ^ d + C 3 : ℤ[X]).degree < (X ^ (2 * d) : ℤ[X]).degree := by
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ (degree_C_le.trans_lt (by exact_mod_cast (show 0 < 2 * d by omega))))
    refine (degree_mul_le _ _).trans_lt ?_
    rw [degree_C (by decide), zero_add, degree_X_pow]
    exact_mod_cast (show d < 2 * d by omega)
  rw [add_assoc]
  exact (monic_X_pow (2 * d)).add_of_left hlt

lemma gMonic_natDegree (d : ℕ) (hd : 0 < d) : (gMonic d).natDegree = 2 * d := by
  unfold gMonic
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow (2 * d)
  · rw [natDegree_X_pow]
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by rw [natDegree_C]; omega))
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X_pow]; omega)

lemma gMonic_coeff_zero (d : ℕ) (hd : 0 < d) : (gMonic d).coeff 0 = 3 := by
  unfold gMonic
  rw [coeff_add, coeff_add, coeff_X_pow, ite_eq_right (fun h => by omega), coeff_C_mul,
    coeff_X_pow, ite_eq_right (fun h => by omega), mul_zero, add_zero, zero_add, coeff_C_zero]

lemma complex_root_norm_pow_eq_three {d : ℕ} {z : ℂ} (hz : z ^ (2 * d) + 2 * z ^ d + 3 = 0) :
    ‖z‖ ^ (2 * d) = (3 : ℝ) := by
  let u : ℂ := z ^ d + 1
  have hu2 : u ^ 2 = -2 := by dsimp only [u]; rw [two_mul, pow_add] at hz; linear_combination hz
  have hre : u.re ^ 2 - u.im ^ 2 = -2 := by
    have h := congrArg Complex.re hu2
    simpa [sq, Complex.mul_re] using h
  have him : 2 * u.re * u.im = 0 := by
    have h := congrArg Complex.im hu2
    have h1 : u.re * u.im + u.im * u.re = 0 := by simpa [sq, Complex.mul_im] using h
    linarith
  have hu_im_ne : u.im ≠ 0 := by
    intro h0; rw [h0] at hre; nlinarith [sq_nonneg u.re]
  have hu_re : u.re = 0 := by
    rcases mul_eq_zero.mp him with h1 | h2
    · linarith
    · exact (hu_im_ne h2).elim
  have hu_im_sq : u.im ^ 2 = 2 := by rw [hu_re] at hre; linarith
  have hzd_re : (z ^ d).re = -1 := by
    have : (z ^ d + 1).re = 0 := hu_re
    simp only [Complex.add_re, Complex.one_re] at this; linarith
  have hzd_im : (z ^ d).im ^ 2 = 2 := by
    have : (z ^ d + 1).im = u.im := rfl
    simp only [Complex.add_im, Complex.one_im, add_zero] at this
    rwa [this]
  have hnsq : Complex.normSq (z ^ d) = 3 := by
    rw [Complex.normSq_apply, hzd_re]
    nlinarith [hzd_im]
  calc ‖z‖ ^ (2 * d) = (‖z‖ ^ d) ^ 2 := by rw [mul_comm, pow_mul]
    _ = ‖z ^ d‖ ^ 2 := by rw [norm_pow]
    _ = Complex.normSq (z ^ d) := Complex.sq_norm (z ^ d)
    _ = 3 := hnsq

lemma gMonic_irreducible (d : ℕ) (hd : 0 < d) : Irreducible (gMonic d) := by
  have hm := gMonic_monic d hd
  have hdeg := gMonic_natDegree d hd
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro A B hab
  have hAne : A ≠ 0 := fun h0 => hm.ne_zero (by rw [hab, h0, zero_mul])
  have hBne : B ≠ 0 := fun h0 => hm.ne_zero (by rw [hab, h0, mul_zero])
  have hlc_mul : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hab, hm.leadingCoeff]
  have hAlc_unit : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨B.leadingCoeff, hlc_mul⟩
  have hBlc_unit : IsUnit B.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨A.leadingCoeff, by linarith⟩
  by_cases hA0 : A.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hA0]
    exact Or.inl (isUnit_C.mpr (by rwa [leadingCoeff, hA0] at hAlc_unit))
  · by_cases hB0 : B.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hB0]
      exact Or.inr (isUnit_C.mpr (by rwa [leadingCoeff, hB0] at hBlc_unit))
    · exfalso
      let s : ℤ := A.leadingCoeff
      have hs_sq : s * s = 1 := by rcases Int.isUnit_iff.mp hAlc_unit with h | h <;> simp [s, h]
      let A' : ℤ[X] := C s * A
      let B' : ℤ[X] := C s * B
      have hA'B' : gMonic d = A' * B' := by
        dsimp only [A', B']
        calc gMonic d = A * B := hab
          _ = C (s * s) * (A * B) := by rw [hs_sq, map_one, one_mul]
          _ = (C s * A) * (C s * B) := by rw [map_mul]; ring
      have hA'_monic : A'.Monic := by
        rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C]; exact hs_sq
      have hA'_deg : A'.natDegree = A.natDegree := by
        dsimp only [A']; rw [natDegree_C_mul (fun h0 => by rw [h0] at hs_sq; norm_num at hs_sq)]
      have hdeg_sum : A.natDegree + B.natDegree = 2 * d := by
        rw [← natDegree_mul hAne hBne, ← hab, hdeg]
      have hk_pos : 0 < A'.natDegree := by omega
      have hk_lt : A'.natDegree < 2 * d := by omega
      let Ac : ℂ[X] := A'.map (algebraMap ℤ ℂ)
      have hAc_monic : Ac.Monic := hA'_monic.map (algebraMap ℤ ℂ)
      have hAc_deg : Ac.natDegree = A'.natDegree := natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ) _
      have hAc_splits : Ac.Splits := IsAlgClosed.splits Ac
      have hcard_Ac : Ac.roots.card = Ac.natDegree := (Polynomial.Splits.natDegree_eq_card_roots hAc_splits).symm
      have hAc_prod : (Ac.roots.map fun z => X - C z).prod = Ac :=
        Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hAc_monic hcard_Ac
      have hcard : Ac.roots.card = A'.natDegree := hcard_Ac.trans hAc_deg
      have hnorm_prod : ∀ S : Multiset ℂ, ‖(S.map fun z => -z).prod‖ = (S.map fun z => ‖z‖).prod := fun S => by
        induction S using Multiset.induction_on with
        | empty => simp
        | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
            norm_mul, norm_neg, ih]
      have hpow_prod : ∀ (S : Multiset ℝ) (n : ℕ), S.prod ^ n = (S.map fun x => x ^ n).prod := fun S n => by
        induction S using Multiset.induction_on with
        | empty => simp
        | cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, mul_pow, ih]
      have hcoeff0 : ((A'.coeff 0 : ℤ) : ℂ) = (Ac.roots.map fun z => -z).prod := by
        have h1 := congrArg (eval 0) hAc_prod.symm
        have hlhs : eval 0 Ac = ((A'.coeff 0 : ℤ) : ℂ) := by
          dsimp only [Ac]; rw [← coeff_zero_eq_eval_zero, coeff_map, eq_intCast]
        have hrhs : eval 0 (Ac.roots.map fun z => X - C z).prod = (Ac.roots.map fun z => -z).prod := by
          rw [eval_multiset_prod, Multiset.map_map]
          congr 1; ext z; simp
        rw [← hlhs, h1, hrhs]
      have hroots_norm : ∀ z ∈ Ac.roots, ‖z‖ ^ (2 * d) = (3 : ℝ) := fun z hz => by
        have hrtA : eval z Ac = 0 := Polynomial.isRoot_of_mem_roots hz
        have hrtG : eval z ((gMonic d).map (algebraMap ℤ ℂ)) = 0 := by
          rw [hA'B', Polynomial.map_mul, eval_mul, hrtA, zero_mul]
        apply complex_root_norm_pow_eq_three
        unfold gMonic at hrtG
        rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C,
          eval_add, eval_add, eval_mul, eval_pow, eval_pow, eval_X, eval_C, eval_C] at hrtG
        simpa only [map_ofNat] using hrtG
      have hnorm_eq : ‖((A'.coeff 0 : ℤ) : ℂ)‖ ^ (2 * d) = (3 : ℝ) ^ A'.natDegree := by
        rw [hcoeff0, hnorm_prod, hpow_prod, Multiset.map_map]
        have hmap3 : (Ac.roots.map (fun z => ‖z‖ ^ (2 * d))) = Multiset.replicate Ac.roots.card (3 : ℝ) := by
          rw [Multiset.eq_replicate]
          exact ⟨by simp, fun r hr => by obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr; exact hroots_norm z hz⟩
        change (Ac.roots.map (fun z => ‖z‖ ^ (2 * d))).prod = _
        rw [hmap3, Multiset.prod_replicate, hcard]
      have hnat_eq : (A'.coeff 0).natAbs ^ (2 * d) = 3 ^ A'.natDegree := by
        have h1 : ((A'.coeff 0).natAbs : ℝ) ^ (2 * d) = (3 : ℝ) ^ A'.natDegree := by
          rw [← hnorm_eq]; congr 1
          rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast h1
      have hdvd3 : (A'.coeff 0).natAbs ∣ 3 := by
        have hmul0 : A'.coeff 0 * B'.coeff 0 = 3 := by
          rw [← mul_coeff_zero, ← hA'B', gMonic_coeff_zero d hd]
        exact ⟨(B'.coeff 0).natAbs, by rw [← Int.natAbs_mul, hmul0]; rfl⟩
      have hcases : (A'.coeff 0).natAbs = 1 ∨ (A'.coeff 0).natAbs = 3 :=
        (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd3
      rcases hcases with h1 | h3
      · rw [h1, one_pow] at hnat_eq
        have hpow_gt : 1 < 3 ^ A'.natDegree := Nat.one_lt_pow hk_pos.ne' (by decide)
        linarith
      · rw [h3] at hnat_eq
        have hdeg_eq : 2 * d = A'.natDegree := Nat.pow_right_injective (by decide : 2 ≤ 3) hnat_eq
        omega

lemma gPoly_map_rat_irreducible (m : ℕ) :
    Irreducible ((gPoly m).map (algebraMap ℤ ℚ)) := by
  have hmon : Irreducible ((gMonic (dDeg m)).map (algebraMap ℤ ℚ)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      (gMonic_monic (dDeg m) (dDeg_pos m)).isPrimitive).mp (gMonic_irreducible (dDeg m) (dDeg_pos m))
  let f1 : ℚ[X] →+* ℚ[X] := Polynomial.eval₂RingHom C (C (17 : ℚ) * X)
  let f2 : ℚ[X] →+* ℚ[X] := Polynomial.eval₂RingHom C (C (17 : ℚ)⁻¹ * X)
  have hf1_C : ∀ a : ℚ, f1 (C a) = C a := fun a => by dsimp only [f1]; rw [coe_eval₂RingHom, eval₂_C]
  have hf1_X : f1 X = C (17 : ℚ) * X := by dsimp only [f1]; rw [coe_eval₂RingHom, eval₂_X]
  have hf2_C : ∀ a : ℚ, f2 (C a) = C a := fun a => by dsimp only [f2]; rw [coe_eval₂RingHom, eval₂_C]
  have hf2_X : f2 X = C (17 : ℚ)⁻¹ * X := by dsimp only [f2]; rw [coe_eval₂RingHom, eval₂_X]
  have h12 : ∀ P : ℚ[X], f1 (f2 P) = P := fun P => by
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h1 h2 => rw [map_add, map_add, h1, h2]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hf2_C, hf2_X, map_mul, map_pow, hf1_C,
        map_mul, hf1_C, hf1_X, ← mul_assoc, ← map_mul]
      have h17 : (17 : ℚ)⁻¹ * 17 = 1 := by norm_num
      rw [h17, map_one, one_mul]
  have h21 : ∀ P : ℚ[X], f2 (f1 P) = P := fun P => by
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h1 h2 => rw [map_add, map_add, h1, h2]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hf1_C, hf1_X, map_mul, map_pow, hf2_C,
        map_mul, hf2_C, hf2_X, ← mul_assoc, ← map_mul]
      have h17 : (17 : ℚ) * (17 : ℚ)⁻¹ = 1 := by norm_num
      rw [h17, map_one, one_mul]
  have heq : (gPoly m).map (algebraMap ℤ ℚ) = f1 ((gMonic (dDeg m)).map (algebraMap ℤ ℚ)) := by
    rw [gPoly_expand]
    unfold gMonic TPoly qInt
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, map_add, map_mul, map_pow, hf1_C, hf1_X]
    simp only [map_ofNat]
    ring
  rw [heq]
  refine ⟨fun hu => hmon.not_isUnit (by have := hu.map f2; rwa [h21] at this), ?_⟩
  intro a b hab
  have hfac : (gMonic (dDeg m)).map (algebraMap ℤ ℚ) = f2 a * f2 b := by
    have := congrArg f2 hab; rwa [h21, map_mul] at this
  rcases hmon.isUnit_or_isUnit hfac with ha | hb
  · exact Or.inl (by have := ha.map f1; rwa [h12] at this)
  · exact Or.inr (by have := hb.map f1; rwa [h12] at this)

lemma basePoly_map_rat_irreducible (m : ℕ) (j : Fin (m + 3)) :
    Irreducible ((basePoly m j).map (algebraMap ℤ ℚ)) := by
  refine Fin.cases (gPoly_map_rat_irreducible m)
    (Fin.cases (f0Poly_map_rat_irreducible m) (fun i => fPoly_map_rat_irreducible i)) j

lemma basePoly_natDegree_eq_two_pow (m : ℕ) (j : Fin (m + 3)) :
    ∃ r : ℕ, (basePoly m j).natDegree = 2 ^ r := by
  refine Fin.cases ⟨2 * m + 4, ?_⟩ (Fin.cases ⟨2 * m + 7, ?_⟩ (fun i => ⟨2 * m + 8 + i.val, ?_⟩)) j
  · change (gPoly m).natDegree = _; rw [natDegree_gPoly, dDeg]; ring
  · change (f0Poly m).natDegree = _; rw [natDegree_f0Poly, degF0]
  · change (fPoly i).natDegree = _; rw [natDegree_fPoly, degF]

lemma basePoly_natDegree_strictMono (m : ℕ) :
    StrictMono (fun j : Fin (m + 3) => (basePoly m j).natDegree) := by
  intro i j hij
  have hval : ∀ k : Fin (m + 3), (basePoly m k).natDegree =
      if k.val = 0 then 2 ^ (2 * m + 4)
      else if k.val = 1 then 2 ^ (2 * m + 7)
      else 2 ^ (2 * m + 6 + k.val) := fun k => by
    refine Fin.cases ?_ (Fin.cases ?_ (fun t => ?_)) k
    · change (gPoly m).natDegree = _; rw [natDegree_gPoly, dDeg]; simp; ring
    · change (f0Poly m).natDegree = _; rw [natDegree_f0Poly, degF0]; simp
    · change (fPoly t).natDegree = _; rw [natDegree_fPoly, degF]
      have h0 : t.succ.succ.val ≠ 0 := by simp
      have h1 : t.succ.succ.val ≠ 1 := by simp
      rw [ite_eq_right h0, ite_eq_right h1]; congr 1; simp; omega
  change (basePoly m i).natDegree < (basePoly m j).natDegree
  rw [hval i, hval j]
  have hijv : i.val < j.val := hij
  by_cases hi0 : i.val = 0
  · simp only [hi0, ite_true]
    have hj0 : j.val ≠ 0 := by omega
    rw [ite_eq_right hj0]
    split_ifs <;> exact Nat.pow_lt_pow_right (by decide) (by omega)
  · rw [ite_eq_right hi0]
    have hj0 : j.val ≠ 0 := by omega
    rw [ite_eq_right hj0]
    by_cases hi1 : i.val = 1
    · simp only [hi1, ite_true]
      have hj1 : j.val ≠ 1 := by omega
      rw [ite_eq_right hj1]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    · rw [ite_eq_right hi1]
      have hj1 : j.val ≠ 1 := by omega
      rw [ite_eq_right hj1]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

lemma irreducible_map_of_natDegree_eq_two_pow (K : Type) [Field K] [NumberField K]
    (hodd : Odd (Module.finrank ℚ K)) {P : ℤ[X]}
    (hP_irr : Irreducible (P.map (algebraMap ℤ ℚ)))
    {r : ℕ} (hP_deg : P.natDegree = 2 ^ r) :
    Irreducible (P.map (algebraMap ℤ K)) := by
  classical
  have hndiv : ¬ 2 ∣ Module.finrank ℚ K := by obtain ⟨t, ht⟩ := hodd; omega
  let Pℚ : ℚ[X] := P.map (algebraMap ℤ ℚ)
  let PK : K[X] := P.map (algebraMap ℤ K)
  have hPK_eq : PK = Pℚ.map (algebraMap ℚ K) := by
    dsimp only [PK, Pℚ]; rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  have hPℚ_deg : Pℚ.natDegree = 2 ^ r := by
    dsimp only [Pℚ]; rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ), hP_deg]
  have hPK_deg : PK.natDegree = 2 ^ r := by
    rw [hPK_eq, natDegree_map_eq_of_injective (algebraMap ℚ K).injective, hPℚ_deg]
  have hPK_ne : PK ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hPK_deg; exact (Nat.pow_pos (by decide : 0 < 2)).ne' hPK_deg.symm
  have hPK_not_unit : ¬ IsUnit PK := fun hu => by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hPK_deg] at h0; exact (Nat.pow_pos (by decide : 0 < 2)).ne' h0
  obtain ⟨Q, hQ_irr, hQ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hPK_not_unit hPK_ne
  have hQ_ne : Q ≠ 0 := hQ_irr.ne_zero
  have hQ_pos : 0 < Q.natDegree := by
    by_contra h0
    have hdeg0 : Q.natDegree = 0 := by omega
    exact hQ_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hQ_ne, hdeg0]; rfl))
  have hQ_le : Q.natDegree ≤ 2 ^ r := by
    rw [← hPK_deg]; exact Polynomial.natDegree_le_of_dvd hQ_dvd hPK_ne
  have hdiv_fin : 2 ^ r ∣ Q.natDegree * Module.finrank ℚ K := by
    have : Fact (Irreducible Q) := ⟨hQ_irr⟩
    let L := AdjoinRoot Q
    let pbQ := AdjoinRoot.powerBasis hQ_ne
    have hfin_KL : Module.finrank K L = Q.natDegree := by
      rw [Module.finrank_eq_card_basis pbQ.basis, Fintype.card_fin]; rfl
    have : FiniteDimensional K L := pbQ.finite
    have hfin_QL : Module.finrank ℚ L = Module.finrank ℚ K * Q.natDegree := by
      rw [← hfin_KL, Module.finrank_mul_finrank ℚ K L]
    have hroot : Polynomial.aeval (AdjoinRoot.root Q) Pℚ = 0 := by
      have h1 : Polynomial.aeval (AdjoinRoot.root Q) PK = 0 := by
        obtain ⟨R, hR⟩ := hQ_dvd
        rw [hR, map_mul]
        have hQ0 : Polynomial.eval₂ (AdjoinRoot.of Q) (AdjoinRoot.root Q) Q = 0 := AdjoinRoot.eval₂_root Q
        change Polynomial.eval₂ (AdjoinRoot.of Q) (AdjoinRoot.root Q) Q * _ = 0
        rw [hQ0, zero_mul]
      rw [hPK_eq] at h1
      simpa only [Polynomial.aeval_map_algebraMap] using h1
    have : Fact (Irreducible Pℚ) := ⟨hP_irr⟩
    let E := AdjoinRoot Pℚ
    let pbP := AdjoinRoot.powerBasis hP_irr.ne_zero
    have hfin_QE : Module.finrank ℚ E = 2 ^ r := by
      rw [Module.finrank_eq_card_basis pbP.basis, Fintype.card_fin]; exact hPℚ_deg
    let f : E →ₐ[ℚ] L := AdjoinRoot.liftAlgHom Pℚ (Algebra.ofId ℚ L) (AdjoinRoot.root Q) hroot
    let _ : Algebra E L := f.toRingHom.toAlgebra
    have : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
    have hmul := Module.finrank_mul_finrank ℚ E L
    rw [hfin_QE, hfin_QL] at hmul
    exact ⟨Module.finrank E L, by linarith⟩
  have hcop : Nat.Coprime (2 ^ r) (Module.finrank ℚ K) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hndiv).pow_left r
  have hpow_dvd_Q : 2 ^ r ∣ Q.natDegree := hcop.dvd_of_dvd_mul_right hdiv_fin
  have hQ_eq : Q.natDegree = 2 ^ r := le_antisymm hQ_le (Nat.le_of_dvd hQ_pos hpow_dvd_Q)
  obtain ⟨R, hR⟩ := hQ_dvd
  have hR_ne : R ≠ 0 := fun h0 => hPK_ne (by rw [hR, h0, mul_zero])
  have hR_deg : R.natDegree = 0 := by
    have hsum := Polynomial.natDegree_mul hQ_ne hR_ne
    rw [← hR, hPK_deg, hQ_eq] at hsum; omega
  have hR_unit : IsUnit R := Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hR_ne, hR_deg]; rfl)
  change Irreducible PK
  rw [hR]
  obtain ⟨u, rfl⟩ := hR_unit
  exact ⟨fun hu => hQ_irr.not_isUnit (isUnit_of_mul_isUnit_left hu), fun a b hab => by
    rcases hQ_irr.isUnit_or_isUnit (show Q = a * (b * (u⁻¹ : K[X]ˣ)) by
      rw [← mul_assoc, ← hab, mul_assoc, Units.mul_inv, mul_one]) with ha | hbu
    · exact Or.inl ha
    · exact Or.inr (isUnit_of_mul_isUnit_left hbu)⟩

lemma basePoly_map_K_irreducible (K : Type) [Field K] [NumberField K]
    (hodd : Odd (Module.finrank ℚ K)) (m : ℕ) (j : Fin (m + 3)) :
    Irreducible ((basePoly m j).map (algebraMap ℤ K)) := by
  obtain ⟨r, hr⟩ := basePoly_natDegree_eq_two_pow m j
  exact irreducible_map_of_natDegree_eq_two_pow K hodd (basePoly_map_rat_irreducible m j) hr

lemma basePoly_K_not_associated (K : Type) [Field K] [NumberField K]
    (m : ℕ) {i j : Fin (m + 3)} (hij : i ≠ j) :
    ¬ Associated ((basePoly m i).map (algebraMap ℤ K)) ((basePoly m j).map (algebraMap ℤ K)) := by
  rintro ⟨u, hu⟩
  have hdeg := congrArg Polynomial.natDegree hu
  have hu_ne : (u : K[X]) ≠ 0 := u.ne_zero
  have hi_ne : (basePoly m i).map (algebraMap ℤ K) ≠ 0 := fun h0 => by
    have := Polynomial.map_injective (algebraMap ℤ K) (FaithfulSMul.algebraMap_injective ℤ K) (h0.trans (Polynomial.map_zero _).symm)
    have hpr := basePoly_isPrimitive m i
    rw [this] at hpr; exact not_isUnit_zero (hpr 0 (by simp))
  rw [Polynomial.natDegree_mul hi_ne hu_ne, Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero,
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ K),
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ K)] at hdeg
  exact hij ((basePoly_natDegree_strictMono m).injective hdeg)

/-! ### Section 2: Localization `LocF K m = (𝓞 K)[X][1/F]`, constant ring, and factorization -/

abbrev OK (K : Type) [Field K] := NumberField.RingOfIntegers K

def mapOK (K : Type) [Field K] : ℤ[X] →+* (OK K)[X] :=
  Polynomial.mapRingHom (algebraMap ℤ (OK K))

abbrev LocF (K : Type) [Field K] (m : ℕ) := Localization.Away (mapOK K (FPoly m))

def embedOK (K : Type) [Field K] : (OK K)[X] →+* RatFunc K :=
  (algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom (algebraMap (OK K) K))

def embedIntK (K : Type) [Field K] : ℤ[X] →+* RatFunc K :=
  (embedOK K).comp (mapOK K)

lemma embedOK_injective (K : Type) [Field K] : Function.Injective (embedOK K) :=
  (RatFunc.algebraMap_injective K).comp
    (Polynomial.map_injective (algebraMap (OK K) K) Subtype.val_injective)

lemma embedIntK_apply (K : Type) [Field K] (P : ℤ[X]) :
    embedIntK K P = algebraMap K[X] (RatFunc K) (P.map (algebraMap ℤ K)) := by
  unfold embedIntK embedOK mapOK
  simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_map]
  congr 2

lemma embedIntK_injective (K : Type) [Field K] [CharZero K] : Function.Injective (embedIntK K) := by
  intro P Q h
  rw [embedIntK_apply, embedIntK_apply] at h
  exact Polynomial.map_injective (algebraMap ℤ K) (FaithfulSMul.algebraMap_injective ℤ K)
    (RatFunc.algebraMap_injective K h)

lemma mapOK_FPoly_ne_zero (K : Type) [Field K] [CharZero K] (m : ℕ) :
    mapOK K (FPoly m) ≠ 0 := by
  intro h0
  have : embedIntK K (FPoly m) = 0 := by unfold embedIntK; rw [RingHom.comp_apply, h0, map_zero]
  exact FPoly_ne_zero m (embedIntK_injective K (this.trans (map_zero _).symm))

lemma embedOK_FPoly_ne_zero (K : Type) [Field K] [CharZero K] (m : ℕ) :
    embedOK K (mapOK K (FPoly m)) ≠ 0 := fun h =>
  mapOK_FPoly_ne_zero K m (embedOK_injective K (h.trans (map_zero _).symm))

def locMap (K : Type) [Field K] [CharZero K] (m : ℕ) : LocF K m →+* RatFunc K :=
  IsLocalization.Away.lift (g := embedOK K) (mapOK K (FPoly m))
    (isUnit_iff_ne_zero.mpr (embedOK_FPoly_ne_zero K m))

lemma locMap_algebraMap (K : Type) [Field K] [CharZero K] (m : ℕ) (P : (OK K)[X]) :
    locMap K m (algebraMap (OK K)[X] (LocF K m) P) = embedOK K P :=
  IsLocalization.Away.lift_eq (mapOK K (FPoly m)) _ P

def locAlgHom (K : Type) [Field K] [CharZero K] (m : ℕ) : LocF K m →ₐ[ℤ] RatFunc K :=
  { locMap K m with
    commutes' := fun z => by
      have h1 : algebraMap ℤ (LocF K m) z = (z : LocF K m) := eq_intCast _ z
      have h2 : algebraMap ℤ (RatFunc K) z = (z : RatFunc K) := eq_intCast _ z
      rw [h1, h2]; exact map_intCast (locMap K m) z }

lemma locMap_injective (K : Type) [Field K] [CharZero K] (m : ℕ) : Function.Injective (locMap K m) := by
  rw [injective_iff_map_eq_zero]; intro z hz
  obtain ⟨n, P, hP⟩ := IsLocalization.Away.surj (mapOK K (FPoly m)) z
  have h1 := congrArg (locMap K m) hP
  rw [map_mul, hz, zero_mul, locMap_algebraMap] at h1
  have hP0 : P = 0 := embedOK_injective K (h1.symm.trans (map_zero _).symm)
  rw [hP0, map_zero] at hP
  exact ((IsLocalization.Away.algebraMap_isUnit (S := LocF K m) (mapOK K (FPoly m))).pow n).mul_left_eq_zero.mp hP

lemma rat_mul_primitive_mem_OK (K : Type) [Field K] {c : K} {Q : ℤ[X]} {R : (OK K)[X]}
    (hQ : Q.IsPrimitive) (hEq : C c * Q.map (algebraMap ℤ K) = R.map (algebraMap (OK K) K)) :
    IsIntegral ℤ c := by
  classical
  let I : Ideal ℤ := Ideal.span (Set.range Q.coeff)
  have hI_top : I = ⊤ := by
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I
    have hg_dvd : ∀ n, g ∣ Q.coeff n := fun n => by
      have hmem : Q.coeff n ∈ I := Ideal.subset_span ⟨n, rfl⟩
      rw [hg, Ideal.mem_span_singleton] at hmem; exact hmem
    have hg_unit : IsUnit g := hQ g ((Polynomial.C_dvd_iff_dvd_coeff g Q).mpr hg_dvd)
    rw [hg, Ideal.span_singleton_eq_top]; exact hg_unit
  have h1_mem : (1 : ℤ) ∈ I := hI_top ▸ Submodule.mem_top
  have hmul : ∀ z ∈ I, IsIntegral ℤ (algebraMap ℤ K z * c) := fun z hz => by
    refine Submodule.span_induction (p := fun z _ => IsIntegral ℤ (algebraMap ℤ K z * c))
      ?_ (by simp [isIntegral_zero]) (fun x y _ _ hx hy => by rw [map_add, add_mul]; exact hx.add hy)
      (fun a x _ hx => by rw [smul_eq_mul, map_mul, mul_assoc]; exact isIntegral_algebraMap.mul hx) hz
    rintro _ ⟨n, rfl⟩
    have hc := congrArg (fun P : K[X] => P.coeff n) hEq
    rw [coeff_C_mul, coeff_map, coeff_map, mul_comm] at hc
    rw [hc]; exact (R.coeff n).2
  simpa using hmul 1 h1_mem

lemma locMap_inter_K (K : Type) [Field K] [CharZero K] (m : ℕ) (a : K) (w : LocF K m)
    (hw : locMap K m w = algebraMap K (RatFunc K) a) : IsIntegral ℤ a := by
  obtain ⟨n, P, hP⟩ := IsLocalization.Away.surj (mapOK K (FPoly m)) w
  have h1 := congrArg (locMap K m) hP
  rw [map_mul, map_pow, hw, locMap_algebraMap, locMap_algebraMap] at h1
  have h2 : C a * (FPoly m ^ n).map (algebraMap ℤ K) = P.map (algebraMap (OK K) K) := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, Polynomial.map_pow, map_pow, ← embedIntK_apply]
    have hC : algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a :=
      (IsScalarTower.algebraMap_apply K K[X] (RatFunc K) a).symm
    rw [hC]; exact h1
  exact rat_mul_primitive_mem_OK K (isPrimitive_pow (FPoly_isPrimitive m) n) h2

lemma int_dvd_of_OK_dvd (K : Type) [Field K] [CharZero K] {n a : ℤ} (hn : n ≠ 0)
    (hdvd : (n : OK K) ∣ (a : OK K)) : n ∣ a := by
  obtain ⟨w, hw⟩ := hdvd
  have hK := congrArg (algebraMap (OK K) K) hw
  simp only [map_mul, map_intCast] at hK
  have hq : (w : K) = algebraMap ℚ K ((a : ℚ) / (n : ℚ)) := by
    have hnK : (n : K) ≠ 0 := Int.cast_ne_zero.mpr hn
    apply mul_left_cancel₀ hnK
    rw [← hK, map_div₀, map_intCast, map_intCast, mul_div_cancel₀ _ hnK]
  have hint_q : IsIntegral ℤ ((a : ℚ) / (n : ℚ)) := by
    have hint_K : IsIntegral ℤ (algebraMap ℚ K ((a : ℚ) / (n : ℚ))) := hq ▸ w.2
    exact isIntegral_algebraMap_iff.mp hint_K
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hint_q
  exact ⟨z, by
    have hq_eq : (a : ℚ) = (n : ℚ) * (z : ℚ) := by
      have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
      rw [← mul_div_cancel₀ (a : ℚ) hnQ, ← hz]; rfl
    exact_mod_cast hq_eq⟩

lemma locAway_not_isUnit_17 (K : Type) [Field K] [CharZero K] (m : ℕ) :
    ¬ IsUnit (17 : LocF K m) := by
  intro hu
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
  have h1 := congrArg (locMap K m) hw
  rw [map_mul, map_ofNat, map_one] at h1
  have h2 : locMap K m w = algebraMap K (RatFunc K) ((17 : K)⁻¹) := by
    have h17 : algebraMap K (RatFunc K) (17 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h17
    rw [← map_mul, mul_inv_cancel₀ (by norm_num : (17 : K) ≠ 0), map_one]
    simpa only [map_ofNat] using h1
  have hint : IsIntegral ℤ ((17 : K)⁻¹) := locMap_inter_K K m _ _ h2
  have hq_map : algebraMap ℚ K (17 : ℚ)⁻¹ = (17 : K)⁻¹ := by simp
  have hint_q : IsIntegral ℤ (17 : ℚ)⁻¹ := isIntegral_algebraMap_iff.mp (hq_map.symm ▸ hint)
  obtain ⟨n, hn⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hint_q
  have hn' : (n : ℚ) = (17 : ℚ)⁻¹ := by simpa using hn
  have h3 : (1 : ℚ) = (17 : ℚ) * (n : ℚ) := by rw [hn', mul_inv_cancel₀ (by norm_num)]
  have h4 : (1 : ℤ) = 17 * n := by exact_mod_cast h3
  omega

lemma locAway_isIntegrallyClosed (K : Type) [Field K] [NumberField K] (m : ℕ) :
    IsIntegrallyClosed (LocF K m) := by
  have hle : Submonoid.powers (mapOK K (FPoly m)) ≤ nonZeroDivisors (OK K)[X] := by
    rintro x ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (mapOK_FPoly_ne_zero K m))
  exact isIntegrallyClosed_of_isLocalization (R := (OK K)[X]) (S := LocF K m)
    (Submonoid.powers (mapOK K (FPoly m))) hle

lemma locAway_isDomain (K : Type) [Field K] [CharZero K] (m : ℕ) : IsDomain (LocF K m) :=
  (locMap_injective K m).isDomain (locMap K m)

lemma locAway_charZero (K : Type) [Field K] [CharZero K] (m : ℕ) : CharZero (LocF K m) :=
  charZero_of_injective_algebraMap (by
    intro a b h; have h1 := congrArg (locMap K m) h
    rw [eq_intCast, eq_intCast, map_intCast, map_intCast] at h1; exact Int.cast_injective h1)

/-! ### Section 3: Unique factorization of `u ∣ 4` in `LocF K m` -/

lemma prime_dvd_finset_prod_iff {R : Type*} [CommRing R] {ι : Type*}
    {q : R} (hq : Prime q) (s : Finset ι) (f : ι → R) :
    q ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact fun hd => hq.not_isUnit (isUnit_of_dvd_one hd)
  | insert a s ha ih => rw [Finset.prod_insert ha, hq.dvd_mul, ih]; simp

lemma ufd_dvd_prod_pow {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {k : ℕ} (q : Fin k → R) (hirr : ∀ i, Irreducible (q i)) :
    ∀ (N : ℕ) (x : R), x ∣ (∏ i, q i) ^ N →
      ∃ (u : Rˣ) (e : Fin k → ℕ), x = (u : R) * ∏ i, q i ^ e i := by
  classical
  have hstep : ∀ (x : R) (e : Fin k → ℕ), x ∣ ∏ i, q i ^ e i →
      ∃ (u : Rˣ) (f : Fin k → ℕ), x = (u : R) * ∏ i, q i ^ f i := by
    intro x e
    induction hsum : ∑ i, e i using Nat.strong_induction_on generalizing x e with
    | ind S ih =>
      intro hdiv
      by_cases hxu : IsUnit x
      · exact ⟨hxu.unit, fun _ => 0, by simp⟩
      · have hx0 : x ≠ 0 := fun h0 => by
          rw [h0, zero_dvd_iff] at hdiv
          exact (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hirr i).ne_zero) hdiv
        obtain ⟨r, hr_irr, hr_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hxu hx0
        have hr_prime : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.mp hr_irr
        have hr_prod : r ∣ ∏ i, q i ^ e i := dvd_trans hr_dvd hdiv
        obtain ⟨i₀, -, hr_pow⟩ := (prime_dvd_finset_prod_iff hr_prime Finset.univ _).mp hr_prod
        have hi0_pos : 0 < e i₀ := by
          by_contra h0; have : e i₀ = 0 := by omega
          rw [this, pow_zero] at hr_pow; exact hr_prime.not_isUnit (isUnit_of_dvd_one hr_pow)
        have hr_qi : r ∣ q i₀ := hr_prime.dvd_of_dvd_pow hr_pow
        have hassoc : Associated r (q i₀) := hr_irr.associated_of_dvd (hirr i₀) hr_qi
        have hqi_dvd_x : q i₀ ∣ x := hassoc.symm.dvd.trans hr_dvd
        obtain ⟨x', hx'⟩ := hqi_dvd_x
        let e' : Fin k → ℕ := Function.update e i₀ (e i₀ - 1)
        have hsum' : ∑ i, e' i < S := by
          rw [← hsum]
          have h1 : ∑ i, e i = e i₀ + ∑ i ∈ Finset.univ.erase i₀, e i :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
          have h2 : ∑ i, e' i = e' i₀ + ∑ i ∈ Finset.univ.erase i₀, e' i :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
          have h3 : ∑ i ∈ Finset.univ.erase i₀, e' i = ∑ i ∈ Finset.univ.erase i₀, e i :=
            Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ e
          rw [h1, h2, h3]; dsimp only [e']; rw [Function.update_self]; omega
        have hprod_eq : ∏ i, q i ^ e i = q i₀ * ∏ i, q i ^ e' i := by
          have h1 : ∏ i, q i ^ e i = q i₀ ^ e i₀ * ∏ i ∈ Finset.univ.erase i₀, q i ^ e i :=
            (Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)).symm
          have h2 : ∏ i, q i ^ e' i = q i₀ ^ e' i₀ * ∏ i ∈ Finset.univ.erase i₀, q i ^ e' i :=
            (Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)).symm
          have h3 : ∏ i ∈ Finset.univ.erase i₀, q i ^ e' i = ∏ i ∈ Finset.univ.erase i₀, q i ^ e i :=
            Finset.prod_congr rfl fun j hj => by dsimp only [e']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [h1, h2, h3, ← mul_assoc]; congr 1
          dsimp only [e']; rw [Function.update_self, ← pow_succ', Nat.sub_add_cancel hi0_pos]
        have hx'_div : x' ∣ ∏ i, q i ^ e' i := by
          rw [hx', hprod_eq] at hdiv
          exact (mul_dvd_mul_iff_left (hirr i₀).ne_zero).mp hdiv
        obtain ⟨u, f, hf⟩ := ih (∑ i, e' i) hsum' x' e' rfl hx'_div
        refine ⟨u, Function.update f i₀ (f i₀ + 1), ?_⟩
        rw [hx', hf]
        have hpf : ∏ i, q i ^ Function.update f i₀ (f i₀ + 1) i = q i₀ * ∏ i, q i ^ f i := by
          have h1 := (Finset.mul_prod_erase _ (fun i => q i ^ Function.update f i₀ (f i₀ + 1) i) (Finset.mem_univ i₀)).symm
          have h2 := (Finset.mul_prod_erase _ (fun i => q i ^ f i) (Finset.mem_univ i₀)).symm
          have h3 : ∏ i ∈ Finset.univ.erase i₀, q i ^ Function.update f i₀ (f i₀ + 1) i =
              ∏ i ∈ Finset.univ.erase i₀, q i ^ f i :=
            Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [h1, h2, h3, Function.update_self, pow_succ', mul_assoc]
        rw [hpf]; ring
  intro N x hx
  rw [← Finset.prod_pow] at hx
  exact hstep x (fun _ => N) hx

lemma embedIntK_basePoly_ne_zero (K : Type) [Field K] [NumberField K]
    (hodd : Odd (Module.finrank ℚ K)) (m : ℕ) (j : Fin (m + 3)) :
    embedIntK K (basePoly m j) ≠ 0 := by
  rw [embedIntK_apply]
  intro h0
  exact (basePoly_map_K_irreducible K hodd m j).ne_zero (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))

lemma factor_unit_of_dvd_four (K : Type) [Field K] [NumberField K]
    (hodd : Odd (Module.finrank ℚ K)) (m : ℕ) (u : LocF K m) (hu : u ∣ (4 : LocF K m)) :
    ∃ (c : OK K) (k l : ℤ) (n : Fin (m + 1) → ℤ),
      c ∣ (4 : OK K) ∧
      locMap K m u = algebraMap K (RatFunc K) (c : K) *
        embedIntK K (gPoly m) ^ k * embedIntK K (f0Poly m) ^ l *
        ∏ i : Fin (m + 1), embedIntK K (fPoly i) ^ n i := by
  obtain ⟨v, hv⟩ := hu
  obtain ⟨N₁, P₁, hP₁⟩ := IsLocalization.Away.surj (mapOK K (FPoly m)) u
  obtain ⟨N₂, P₂, hP₂⟩ := IsLocalization.Away.surj (mapOK K (FPoly m)) v
  let N := N₁ + N₂
  have hmul_B : algebraMap (OK K)[X] (LocF K m) (P₁ * P₂) =
      algebraMap (OK K)[X] (LocF K m) (C (4 : OK K) * mapOK K (FPoly m) ^ N) := by
    rw [map_mul, map_mul, map_pow, ← hP₁, ← hP₂]
    have h4 : algebraMap (OK K)[X] (LocF K m) (C (4 : OK K)) = (4 : LocF K m) := by
      have : (C (4 : OK K) : (OK K)[X]) = 4 := map_ofNat C 4
      rw [this, map_ofNat]
    rw [h4, show N = N₁ + N₂ from rfl, pow_add]
    calc u * algebraMap (OK K)[X] (LocF K m) (mapOK K (FPoly m)) ^ N₁ *
          (v * algebraMap (OK K)[X] (LocF K m) (mapOK K (FPoly m)) ^ N₂)
        = (u * v) * (algebraMap (OK K)[X] (LocF K m) (mapOK K (FPoly m)) ^ N₁ *
            algebraMap (OK K)[X] (LocF K m) (mapOK K (FPoly m)) ^ N₂) := by ring
      _ = 4 * (algebraMap (OK K)[X] (LocF K m) (mapOK K (FPoly m)) ^ N₁ *
            algebraMap (OK K)[X] (LocF K m) (mapOK K (FPoly m)) ^ N₂) := by rw [← hv]
  have hmul_OK : P₁ * P₂ = C (4 : OK K) * mapOK K (FPoly m) ^ N :=
    embedOK_injective K (by simpa only [locMap_algebraMap] using congrArg (locMap K m) hmul_B)
  have hmul_K : P₁.map (algebraMap (OK K) K) * P₂.map (algebraMap (OK K) K) =
      C (4 : K) * (∏ j : Fin (m + 3), (basePoly m j).map (algebraMap ℤ K)) ^ N := by
    have h := congrArg (Polynomial.map (algebraMap (OK K) K)) hmul_OK
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow] at h
    have hF : (mapOK K (FPoly m)).map (algebraMap (OK K) K) =
        ∏ j : Fin (m + 3), (basePoly m j).map (algebraMap ℤ K) := by
      unfold mapOK; rw [coe_mapRingHom, Polynomial.map_map, FPoly_eq_prod_base, Polynomial.map_prod]
      rfl
    have h4map : (algebraMap (OK K) K) (4 : OK K) = (4 : K) := map_ofNat _ 4
    rw [hF, h4map] at h; exact h
  have h4K : (4 : K) ≠ 0 := by norm_num
  have hP1_dvd : P₁.map (algebraMap (OK K) K) ∣ (∏ j : Fin (m + 3), (basePoly m j).map (algebraMap ℤ K)) ^ N :=
    ⟨C (4 : K)⁻¹ * P₂.map (algebraMap (OK K) K), by
      calc (∏ j, (basePoly m j).map (algebraMap ℤ K)) ^ N
          = C (4 : K)⁻¹ * (C (4 : K) * (∏ j, (basePoly m j).map (algebraMap ℤ K)) ^ N) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h4K, map_one, one_mul]
        _ = C (4 : K)⁻¹ * (P₁.map (algebraMap (OK K) K) * P₂.map (algebraMap (OK K) K)) := by rw [← hmul_K]
        _ = P₁.map (algebraMap (OK K) K) * (C (4 : K)⁻¹ * P₂.map (algebraMap (OK K) K)) := by ring⟩
  obtain ⟨uK, e, hP1_fac⟩ := ufd_dvd_prod_pow
    (fun j => (basePoly m j).map (algebraMap ℤ K))
    (fun j => basePoly_map_K_irreducible K hodd m j) N _ hP1_dvd
  have huK_deg : (uK : K[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit uK.isUnit
  let cK : K := (uK : K[X]).coeff 0
  have huK_C : (uK : K[X]) = C cK := Polynomial.eq_C_of_natDegree_eq_zero huK_deg
  have hcK_ne : cK ≠ 0 := fun h0 => uK.ne_zero (by rw [huK_C, h0, map_zero])
  have hQ_prim : (∏ j : Fin (m + 3), basePoly m j ^ e j).IsPrimitive :=
    Finset.prod_induction (fun j => basePoly m j ^ e j) (fun P => P.IsPrimitive)
      (fun _ _ ha hb => ha.mul hb) isPrimitive_one (fun j _ => isPrimitive_pow (basePoly_isPrimitive m j) (e j))
  have hcK_int : IsIntegral ℤ cK := by
    apply rat_mul_primitive_mem_OK K hQ_prim (R := P₁)
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_pow]
    rw [← huK_C, ← hP1_fac]
  have hP2_dvd : P₂.map (algebraMap (OK K) K) ∣ (∏ j : Fin (m + 3), (basePoly m j).map (algebraMap ℤ K)) ^ N :=
    ⟨C (4 : K)⁻¹ * P₁.map (algebraMap (OK K) K), by
      calc (∏ j, (basePoly m j).map (algebraMap ℤ K)) ^ N
          = C (4 : K)⁻¹ * (C (4 : K) * (∏ j, (basePoly m j).map (algebraMap ℤ K)) ^ N) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h4K, map_one, one_mul]
        _ = C (4 : K)⁻¹ * (P₁.map (algebraMap (OK K) K) * P₂.map (algebraMap (OK K) K)) := by rw [← hmul_K]
        _ = P₂.map (algebraMap (OK K) K) * (C (4 : K)⁻¹ * P₁.map (algebraMap (OK K) K)) := by ring⟩
  obtain ⟨uK2, e2, hP2_fac⟩ := ufd_dvd_prod_pow
    (fun j => (basePoly m j).map (algebraMap ℤ K))
    (fun j => basePoly_map_K_irreducible K hodd m j) N _ hP2_dvd
  have huK2_deg : (uK2 : K[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit uK2.isUnit
  let cK2 : K := (uK2 : K[X]).coeff 0
  have huK2_C : (uK2 : K[X]) = C cK2 := Polynomial.eq_C_of_natDegree_eq_zero huK2_deg
  have hQ2_prim : (∏ j : Fin (m + 3), basePoly m j ^ e2 j).IsPrimitive :=
    Finset.prod_induction (fun j => basePoly m j ^ e2 j) (fun P => P.IsPrimitive)
      (fun _ _ ha hb => ha.mul hb) isPrimitive_one (fun j _ => isPrimitive_pow (basePoly_isPrimitive m j) (e2 j))
  have hcK2_int : IsIntegral ℤ cK2 := by
    apply rat_mul_primitive_mem_OK K hQ2_prim (R := P₂)
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_pow]
    rw [← huK2_C, ← hP2_fac]
  have hc_mul : cK * cK2 = 4 := by
    have hprod_eq : C (cK * cK2) * ∏ j : Fin (m + 3), (basePoly m j).map (algebraMap ℤ K) ^ (e j + e2 j) =
        C (4 : K) * ∏ j : Fin (m + 3), (basePoly m j).map (algebraMap ℤ K) ^ N := by
      rw [map_mul, ← huK_C, ← huK2_C, Finset.prod_pow]
      have h1 : (∏ j : Fin (m + 3), (basePoly m j).map (algebraMap ℤ K) ^ (e j + e2 j)) =
          (∏ j, (basePoly m j).map (algebraMap ℤ K) ^ e j) * (∏ j, (basePoly m j).map (algebraMap ℤ K) ^ e2 j) := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => pow_add _ _ _
      rw [h1]
      calc (uK : K[X]) * (uK2 : K[X]) * ((∏ j, (basePoly m j).map (algebraMap ℤ K) ^ e j) *
            (∏ j, (basePoly m j).map (algebraMap ℤ K) ^ e2 j))
          = ((uK : K[X]) * ∏ j, (basePoly m j).map (algebraMap ℤ K) ^ e j) *
            ((uK2 : K[X]) * ∏ j, (basePoly m j).map (algebraMap ℤ K) ^ e2 j) := by ring
        _ = P₁.map (algebraMap (OK K) K) * P₂.map (algebraMap (OK K) K) := by rw [← hP1_fac, ← hP2_fac]
        _ = C (4 : K) * (∏ j, (basePoly m j).map (algebraMap ℤ K)) ^ N := hmul_K
    have hexp : ∀ j : Fin (m + 3), e j + e2 j = N := by
      intro j
      by_contra hne
      have hq_irr := basePoly_map_K_irreducible K hodd m j
      have hq_prime : Prime ((basePoly m j).map (algebraMap ℤ K)) :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
      have hcontr : ∀ (cL cR : K) (aL aR : Fin (m + 3) → ℕ), cL ≠ 0 → aL j < aR j →
          C cL * ∏ i : Fin (m + 3), (basePoly m i).map (algebraMap ℤ K) ^ aL i =
          C cR * ∏ i : Fin (m + 3), (basePoly m i).map (algebraMap ℤ K) ^ aR i → False := by
        intro cL cR aL aR hcL hlt heq
        have hsub : 0 < aR j - aL j := by omega
        have h1 : ∏ i : Fin (m + 3), (basePoly m i).map (algebraMap ℤ K) ^ aL i =
            (basePoly m j).map (algebraMap ℤ K) ^ aL j *
            ∏ i ∈ Finset.univ.erase j, (basePoly m i).map (algebraMap ℤ K) ^ aL i :=
          (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
        have h2 : ∏ i : Fin (m + 3), (basePoly m i).map (algebraMap ℤ K) ^ aR i =
            (basePoly m j).map (algebraMap ℤ K) ^ aL j *
            ((basePoly m j).map (algebraMap ℤ K) ^ (aR j - aL j) *
              ∏ i ∈ Finset.univ.erase j, (basePoly m i).map (algebraMap ℤ K) ^ aR i) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
        rw [h1, h2] at heq
        have hcancel : C cL * ∏ i ∈ Finset.univ.erase j, (basePoly m i).map (algebraMap ℤ K) ^ aL i =
            (basePoly m j).map (algebraMap ℤ K) * (C cR * (basePoly m j).map (algebraMap ℤ K) ^ (aR j - aL j - 1) *
              ∏ i ∈ Finset.univ.erase j, (basePoly m i).map (algebraMap ℤ K) ^ aR i) := by
          apply mul_left_cancel₀ (pow_ne_zero (aL j) hq_irr.ne_zero)
          have hba : (basePoly m j).map (algebraMap ℤ K) ^ (aR j - aL j) =
              (basePoly m j).map (algebraMap ℤ K) * (basePoly m j).map (algebraMap ℤ K) ^ (aR j - aL j - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hsub]
          linear_combination heq + C cR * (∏ i ∈ Finset.univ.erase j, (basePoly m i).map (algebraMap ℤ K) ^ aR i) *
            (basePoly m j).map (algebraMap ℤ K) ^ aL j * hba
        have hdvd : (basePoly m j).map (algebraMap ℤ K) ∣
            C cL * ∏ i ∈ Finset.univ.erase j, (basePoly m i).map (algebraMap ℤ K) ^ aL i := ⟨_, hcancel⟩
        rcases hq_prime.dvd_or_dvd hdvd with hd1 | hd2
        · exact hq_prime.not_isUnit (isUnit_of_dvd_unit hd1 (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcL)))
        · obtain ⟨i, hi, hdi⟩ := (prime_dvd_finset_prod_iff hq_prime _ _).mp hd2
          exact basePoly_K_not_associated K m (Finset.ne_of_mem_erase hi).symm
            (hq_irr.associated_of_dvd (basePoly_map_K_irreducible K hodd m i) (hq_prime.dvd_of_dvd_pow hdi))
      have hc2_ne : cK2 ≠ 0 := fun h0 => uK2.ne_zero (by rw [huK2_C, h0, map_zero])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hcontr (cK * cK2) 4 (fun i => e i + e2 i) (fun _ => N) (mul_ne_zero hcK_ne hc2_ne) hlt hprod_eq
      · exact hcontr 4 (cK * cK2) (fun _ => N) (fun i => e i + e2 i) h4K hgt hprod_eq.symm
    simp only [hexp] at hprod_eq
    have hprod_ne : (∏ j : Fin (m + 3), (basePoly m j).map (algebraMap ℤ K) ^ N) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (basePoly_map_K_irreducible K hodd m j).ne_zero
    exact C_injective (mul_right_cancel₀ hprod_ne hprod_eq)
  let cOK : OK K := ⟨cK, hcK_int⟩
  let cOK2 : OK K := ⟨cK2, hcK2_int⟩
  have hcOK_dvd : cOK ∣ (4 : OK K) := ⟨cOK2, Subtype.ext (by
    change (algebraMap (OK K) K) (4 : OK K) = cK * cK2
    rw [hc_mul]; exact map_ofNat (algebraMap (OK K) K) 4)⟩
  refine ⟨cOK, (e 0 : ℤ) - (N₁ : ℤ), (e 1 : ℤ) - (N₁ : ℤ), fun i => (e i.succ.succ : ℤ) - (N₁ : ℤ),
    hcOK_dvd, ?_⟩
  have h1 := congrArg (locMap K m) hP₁
  rw [map_mul, map_pow, locMap_algebraMap, locMap_algebraMap] at h1
  have hF_rf : embedOK K (mapOK K (FPoly m)) = ∏ j : Fin (m + 3), embedIntK K (basePoly m j) := by
    change embedIntK K (FPoly m) = _; rw [FPoly_eq_prod_base, map_prod]
  have hP1_rf : embedOK K P₁ = algebraMap K (RatFunc K) cK *
      ∏ j : Fin (m + 3), embedIntK K (basePoly m j) ^ (e j : ℤ) := by
    unfold embedOK; rw [RingHom.comp_apply, coe_mapRingHom, hP1_fac, huK_C, map_mul, map_prod]
    rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]; congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, ← embedIntK_apply, zpow_natCast]
  have hF_ne : embedOK K (mapOK K (FPoly m)) ^ N₁ ≠ 0 := pow_ne_zero N₁ (embedOK_FPoly_ne_zero K m)
  apply mul_right_cancel₀ hF_ne
  rw [h1, hP1_rf, hF_rf, ← Finset.prod_pow]
  have hprod_split : (embedIntK K (gPoly m) ^ ((e 0 : ℤ) - (N₁ : ℤ)) *
        embedIntK K (f0Poly m) ^ ((e 1 : ℤ) - (N₁ : ℤ)) *
        ∏ i : Fin (m + 1), embedIntK K (fPoly i) ^ ((e i.succ.succ : ℤ) - (N₁ : ℤ))) =
      ∏ j : Fin (m + 3), embedIntK K (basePoly m j) ^ ((e j : ℤ) - (N₁ : ℤ)) := by
    let F : Fin (m + 3) → RatFunc K := fun j => embedIntK K (basePoly m j) ^ ((e j : ℤ) - (N₁ : ℤ))
    have hsplit : ∏ j : Fin (m + 3), F j = F 0 * (F 1 * ∏ i : Fin (m + 1), F i.succ.succ) := by
      rw [Fin.prod_univ_succ F, Fin.prod_univ_succ (fun x : Fin (m + 2) => F x.succ)]
      rfl
    have hF0 : F 0 = embedIntK K (gPoly m) ^ ((e 0 : ℤ) - (N₁ : ℤ)) := rfl
    have hF1 : F 1 = embedIntK K (f0Poly m) ^ ((e 1 : ℤ) - (N₁ : ℤ)) := rfl
    have hFi : ∀ i : Fin (m + 1), F i.succ.succ = embedIntK K (fPoly i) ^ ((e i.succ.succ : ℤ) - (N₁ : ℤ)) :=
      fun _ => rfl
    rw [hsplit, hF0, hF1]
    simp_rw [hFi]
    ring
  have hprod_eq : (∏ j : Fin (m + 3), embedIntK K (basePoly m j) ^ (e j : ℤ)) =
      (∏ j : Fin (m + 3), embedIntK K (basePoly m j) ^ ((e j : ℤ) - (N₁ : ℤ))) *
        (∏ j : Fin (m + 3), embedIntK K (basePoly m j) ^ N₁) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast (embedIntK K (basePoly m j)) N₁,
      ← zpow_add₀ (embedIntK_basePoly_ne_zero K hodd m j), sub_add_cancel]
  rw [hprod_eq, ← hprod_split]
  change algebraMap K (RatFunc K) cK * _ = algebraMap K (RatFunc K) cK * _ * _ * _ * _
  ring

lemma basePoly_zpow_unique (K : Type) [Field K] [NumberField K]
    (hodd : Odd (Module.finrank ℚ K)) (m : ℕ) {c₁ c₂ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    {e₁ e₂ : Fin (m + 3) → ℤ}
    (hEq : algebraMap K (RatFunc K) c₁ * ∏ j : Fin (m + 3), embedIntK K (basePoly m j) ^ e₁ j =
           algebraMap K (RatFunc K) c₂ * ∏ j : Fin (m + 3), embedIntK K (basePoly m j) ^ e₂ j) :
    c₁ = c₂ ∧ e₁ = e₂ := by
  let shift : Fin (m + 3) → ℕ := fun j => max (Int.natAbs (e₁ j)) (Int.natAbs (e₂ j))
  let a₁ : Fin (m + 3) → ℕ := fun j => (e₁ j + (shift j : ℤ)).toNat
  let a₂ : Fin (m + 3) → ℕ := fun j => (e₂ j + (shift j : ℤ)).toNat
  have ha₁ : ∀ j, (a₁ j : ℤ) = e₁ j + (shift j : ℤ) := fun j =>
    Int.toNat_of_nonneg (by dsimp only [shift]; omega)
  have ha₂ : ∀ j, (a₂ j : ℤ) = e₂ j + (shift j : ℤ) := fun j =>
    Int.toNat_of_nonneg (by dsimp only [shift]; omega)
  have hpoly_eq : C c₁ * ∏ j : Fin (m + 3), (basePoly m j).map (algebraMap ℤ K) ^ a₁ j =
      C c₂ * ∏ j : Fin (m + 3), (basePoly m j).map (algebraMap ℤ K) ^ a₂ j := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_mul, map_prod, map_prod, RatFunc.algebraMap_C, RatFunc.algebraMap_C]
    have hmul := congrArg (· * ∏ j : Fin (m + 3), embedIntK K (basePoly m j) ^ (shift j : ℤ)) hEq
    have hstep : ∀ (e : Fin (m + 3) → ℤ) (a : Fin (m + 3) → ℕ), (∀ j, (a j : ℤ) = e j + (shift j : ℤ)) →
        (∏ j : Fin (m + 3), embedIntK K (basePoly m j) ^ e j) *
          (∏ j : Fin (m + 3), embedIntK K (basePoly m j) ^ (shift j : ℤ)) =
        ∏ j : Fin (m + 3), algebraMap K[X] (RatFunc K) ((basePoly m j).map (algebraMap ℤ K) ^ a j) := by
      intro e a ha
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← zpow_add₀ (embedIntK_basePoly_ne_zero K hodd m j), ← ha j, zpow_natCast, map_pow, embedIntK_apply]
    rw [mul_assoc, mul_assoc, hstep e₁ a₁ ha₁, hstep e₂ a₂ ha₂] at hmul
    exact hmul
  have ha_eq : ∀ j : Fin (m + 3), a₁ j = a₂ j := by
    intro j
    by_contra hne
    have hq_irr := basePoly_map_K_irreducible K hodd m j
    have hq_prime : Prime ((basePoly m j).map (algebraMap ℤ K)) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hcontr : ∀ (cL cR : K) (aL aR : Fin (m + 3) → ℕ), cL ≠ 0 → aL j < aR j →
        C cL * ∏ i : Fin (m + 3), (basePoly m i).map (algebraMap ℤ K) ^ aL i =
        C cR * ∏ i : Fin (m + 3), (basePoly m i).map (algebraMap ℤ K) ^ aR i → False := by
      intro cL cR aL aR hcL hlt heq
      have hsub : 0 < aR j - aL j := by omega
      have h1 : ∏ i : Fin (m + 3), (basePoly m i).map (algebraMap ℤ K) ^ aL i =
          (basePoly m j).map (algebraMap ℤ K) ^ aL j *
          ∏ i ∈ Finset.univ.erase j, (basePoly m i).map (algebraMap ℤ K) ^ aL i :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
      have h2 : ∏ i : Fin (m + 3), (basePoly m i).map (algebraMap ℤ K) ^ aR i =
          (basePoly m j).map (algebraMap ℤ K) ^ aL j *
          ((basePoly m j).map (algebraMap ℤ K) ^ (aR j - aL j) *
            ∏ i ∈ Finset.univ.erase j, (basePoly m i).map (algebraMap ℤ K) ^ aR i) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [h1, h2] at heq
      have hcancel : C cL * ∏ i ∈ Finset.univ.erase j, (basePoly m i).map (algebraMap ℤ K) ^ aL i =
          (basePoly m j).map (algebraMap ℤ K) * (C cR * (basePoly m j).map (algebraMap ℤ K) ^ (aR j - aL j - 1) *
            ∏ i ∈ Finset.univ.erase j, (basePoly m i).map (algebraMap ℤ K) ^ aR i) := by
        apply mul_left_cancel₀ (pow_ne_zero (aL j) hq_irr.ne_zero)
        have hba : (basePoly m j).map (algebraMap ℤ K) ^ (aR j - aL j) =
            (basePoly m j).map (algebraMap ℤ K) * (basePoly m j).map (algebraMap ℤ K) ^ (aR j - aL j - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hsub]
        linear_combination heq + C cR * (∏ i ∈ Finset.univ.erase j, (basePoly m i).map (algebraMap ℤ K) ^ aR i) *
          (basePoly m j).map (algebraMap ℤ K) ^ aL j * hba
      have hdvd : (basePoly m j).map (algebraMap ℤ K) ∣
          C cL * ∏ i ∈ Finset.univ.erase j, (basePoly m i).map (algebraMap ℤ K) ^ aL i := ⟨_, hcancel⟩
      rcases hq_prime.dvd_or_dvd hdvd with hd1 | hd2
      · exact hq_prime.not_isUnit (isUnit_of_dvd_unit hd1 (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcL)))
      · obtain ⟨i, hi, hdi⟩ := (prime_dvd_finset_prod_iff hq_prime _ _).mp hd2
        exact basePoly_K_not_associated K m (Finset.ne_of_mem_erase hi).symm
          (hq_irr.associated_of_dvd (basePoly_map_K_irreducible K hodd m i) (hq_prime.dvd_of_dvd_pow hdi))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontr c₁ c₂ a₁ a₂ hc₁ hlt hpoly_eq
    · exact hcontr c₂ c₁ a₂ a₁ hc₂ hgt hpoly_eq.symm
  have he_eq : e₁ = e₂ := funext fun j => by
    have h1 := ha₁ j; have h2 := ha₂ j; rw [ha_eq j] at h1; linarith
  have hc_eq : c₁ = c₂ := by
    simp only [ha_eq] at hpoly_eq
    have hprod_ne : (∏ j : Fin (m + 3), (basePoly m j).map (algebraMap ℤ K) ^ a₂ j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (basePoly_map_K_irreducible K hodd m j).ne_zero
    exact C_injective (mul_right_cancel₀ hprod_ne hpoly_eq)
  exact ⟨hc_eq, he_eq⟩

/-! ### Section 4: `B = (locAlgHom).range`, denominator clearing, and `IsRatPoly` -/

lemma aeval_X_eq_embedIntK (K : Type) [Field K] (P : ℤ[X]) :
    Polynomial.aeval (RatFunc.X : RatFunc K) P = embedIntK K P := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h1 h2 => rw [map_add, map_add, h1, h2]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      map_mul, map_pow]
    congr 1
    · rw [embedIntK_apply, Polynomial.map_C, eq_intCast]
      have h1 : (C ((algebraMap ℤ K) a) : K[X]) = (a : K[X]) := by simp
      rw [h1, map_intCast]
    · congr 1
      rw [embedIntK_apply, Polynomial.map_X, RatFunc.algebraMap_X]

lemma aeval_X_ne_zero (K : Type) [Field K] [CharZero K] {g : ℤ[X]} (hg : g ≠ 0) :
    Polynomial.aeval (RatFunc.X : RatFunc K) g ≠ 0 := by
  rw [aeval_X_eq_embedIntK]
  exact fun h => hg (embedIntK_injective K (h.trans (map_zero _).symm))

lemma B_eq_locMap_range (K : Type) [Field K] [CharZero K] (m : ℕ) :
    Algebra.adjoin ℤ (insert (RatFunc.X : RatFunc K)
      (insert (Polynomial.aeval (RatFunc.X : RatFunc K) (FPoly m))⁻¹
        {a : RatFunc K | ∃ k : K, IsIntegral ℤ k ∧ algebraMap K (RatFunc K) k = a})) =
    (locAlgHom K m).range := by
  let S : Set (RatFunc K) := insert (RatFunc.X : RatFunc K)
    (insert (Polynomial.aeval (RatFunc.X : RatFunc K) (FPoly m))⁻¹
      {a : RatFunc K | ∃ k : K, IsIntegral ℤ k ∧ algebraMap K (RatFunc K) k = a})
  have hinv_loc : locMap K m (IsLocalization.Away.invSelf (mapOK K (FPoly m))) =
      (Polynomial.aeval (RatFunc.X : RatFunc K) (FPoly m))⁻¹ := by
    have h1 : locMap K m (algebraMap (OK K)[X] (LocF K m) (mapOK K (FPoly m)) *
        IsLocalization.Away.invSelf (mapOK K (FPoly m))) = 1 := by
      rw [IsLocalization.Away.mul_invSelf, map_one]
    rw [map_mul, locMap_algebraMap] at h1
    change embedIntK K (FPoly m) * locMap K m (IsLocalization.Away.invSelf (mapOK K (FPoly m))) = 1 at h1
    rw [← aeval_X_eq_embedIntK] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hX_loc : locMap K m (algebraMap (OK K)[X] (LocF K m) X) = (RatFunc.X : RatFunc K) := by
    rw [locMap_algebraMap]; unfold embedOK
    simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_X, RatFunc.algebraMap_X]
  have hC_loc : ∀ a : OK K, locMap K m (algebraMap (OK K)[X] (LocF K m) (C a)) =
      algebraMap K (RatFunc K) (a : K) := fun a => by
    rw [locMap_algebraMap]; unfold embedOK
    simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C]
    exact (IsScalarTower.algebraMap_apply K K[X] (RatFunc K) (a : K)).symm
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro z (rfl | rfl | ⟨k, hk, rfl⟩)
    · exact ⟨algebraMap (OK K)[X] (LocF K m) X, hX_loc⟩
    · exact ⟨IsLocalization.Away.invSelf (mapOK K (FPoly m)), hinv_loc⟩
    · exact ⟨algebraMap (OK K)[X] (LocF K m) (C ⟨k, hk⟩), hC_loc ⟨k, hk⟩⟩
  · rintro z ⟨w, rfl⟩
    change locMap K m w ∈ Algebra.adjoin ℤ S
    obtain ⟨r, P, hP⟩ := IsLocalization.Away.surj (mapOK K (FPoly m)) w
    have hw : w = algebraMap (OK K)[X] (LocF K m) P *
        (IsLocalization.Away.invSelf (mapOK K (FPoly m))) ^ r := by
      rw [← hP, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    rw [hw, map_mul, map_pow, hinv_loc]
    clear hP hw
    refine Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Or.inr (Or.inl rfl))) r)
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h1 h2 => rw [map_add, map_add]; exact Subalgebra.add_mem _ h1 h2
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, hC_loc a, hX_loc]
      exact Subalgebra.mul_mem _
        (Algebra.subset_adjoin (Or.inr (Or.inr ⟨(a : K), a.2, rfl⟩)))
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Or.inl rfl)) n)

lemma exists_clear_denom_OK (K : Type) [Field K] [NumberField K] (P Q : K[X]) :
    ∃ (d : OK K) (P' Q' : (OK K)[X]), d ≠ 0 ∧
      P'.map (algebraMap (OK K) K) = C (d : K) * P ∧
      Q'.map (algebraMap (OK K) K) = C (d : K) * Q := by
  classical
  have hden : ∀ c : K, ∃ a d : OK K, d ≠ 0 ∧ (d : K) * c = (a : K) := fun c => by
    obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (OK K)) c
    exact ⟨a, d.1, nonZeroDivisors.ne_zero d.2, by rw [mul_comm]; exact h⟩
  choose aP dP hdP_ne hdP_eq using fun k : ℕ => hden (P.coeff k)
  choose aQ dQ hdQ_ne hdQ_eq using fun k : ℕ => hden (Q.coeff k)
  let d : OK K := (∏ k ∈ P.support, dP k) * (∏ k ∈ Q.support, dQ k)
  have hd_ne : d ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun k _ => hdP_ne k)
    (Finset.prod_ne_zero_iff.mpr fun k _ => hdQ_ne k)
  have hlift : ∀ (R : K[X]) (hR : ∀ k, ∃ c : OK K, (c : K) = (d : K) * R.coeff k),
      ∃ R' : (OK K)[X], R'.map (algebraMap (OK K) K) = C (d : K) * R := fun R hR => by
    choose c hc using hR
    refine ⟨∑ k ∈ R.support, Polynomial.monomial k (c k), ?_⟩
    ext k
    simp only [coeff_map, finsetSum_coeff, coeff_monomial_apply, coeff_C_mul]
    by_cases hk : k ∈ R.support
    · rw [Finset.sum_eq_single k (fun b _ hbk => ite_eq_right hbk) (fun h => (h hk).elim), ite_eq_left rfl]
      exact hc k
    · rw [Finset.sum_eq_zero (fun b hb => ite_eq_right (fun h : b = k => hk (h ▸ hb))),
        map_zero, Polynomial.notMem_support_iff.mp hk, mul_zero]
  have hP_lift : ∀ k, ∃ c : OK K, (c : K) = (d : K) * P.coeff k := fun k => by
    by_cases hk : k ∈ P.support
    · obtain ⟨t, ht⟩ := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem dP hk) (∏ j ∈ Q.support, dQ j)
      refine ⟨t * aP k, ?_⟩
      dsimp only [d]; rw [ht]; push_cast; linear_combination (t : K) * (hdP_eq k).symm
    · exact ⟨0, by rw [Polynomial.notMem_support_iff.mp hk, mul_zero]; rfl⟩
  have hQ_lift : ∀ k, ∃ c : OK K, (c : K) = (d : K) * Q.coeff k := fun k => by
    by_cases hk : k ∈ Q.support
    · obtain ⟨t, ht⟩ := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem dQ hk) (∏ j ∈ P.support, dP j)
      refine ⟨t * aQ k, ?_⟩
      dsimp only [d]; rw [ht]; push_cast; linear_combination (t : K) * (hdQ_eq k).symm
    · exact ⟨0, by rw [Polynomial.notMem_support_iff.mp hk, mul_zero]; rfl⟩
  obtain ⟨P', hP'⟩ := hlift P hP_lift
  obtain ⟨Q', hQ'⟩ := hlift Q hQ_lift
  exact ⟨d, P', Q', hd_ne, hP', hQ'⟩

def IsRatPoly (K : Type) [Field K] (a : RatFunc K) : Prop :=
  ∃ f g : ℤ[X], g ≠ 0 ∧ a = Polynomial.aeval (RatFunc.X : RatFunc K) f / Polynomial.aeval (RatFunc.X : RatFunc K) g

lemma IsRatPoly.of_int (K : Type) [Field K] (z : ℤ) : IsRatPoly K (z : RatFunc K) :=
  ⟨C z, 1, one_ne_zero, by simp⟩

lemma IsRatPoly.of_embedIntK (K : Type) [Field K] (P : ℤ[X]) : IsRatPoly K (embedIntK K P) :=
  ⟨P, 1, one_ne_zero, by simp [aeval_X_eq_embedIntK]⟩

lemma IsRatPoly.add {K : Type} [Field K] [CharZero K] {a b : RatFunc K}
    (ha : IsRatPoly K a) (hb : IsRatPoly K b) : IsRatPoly K (a + b) := by
  obtain ⟨f₁, g₁, hg₁, rfl⟩ := ha
  obtain ⟨f₂, g₂, hg₂, rfl⟩ := hb
  refine ⟨f₁ * g₂ + f₂ * g₁, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
  rw [map_add, map_mul, map_mul, map_mul]
  field_simp [aeval_X_ne_zero K hg₁, aeval_X_ne_zero K hg₂]

lemma IsRatPoly.sub {K : Type} [Field K] [CharZero K] {a b : RatFunc K}
    (ha : IsRatPoly K a) (hb : IsRatPoly K b) : IsRatPoly K (a - b) := by
  obtain ⟨f₁, g₁, hg₁, rfl⟩ := ha
  obtain ⟨f₂, g₂, hg₂, rfl⟩ := hb
  refine ⟨f₁ * g₂ - f₂ * g₁, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
  rw [map_sub, map_mul, map_mul, map_mul]
  field_simp [aeval_X_ne_zero K hg₁, aeval_X_ne_zero K hg₂]

lemma IsRatPoly.mul {K : Type} [Field K] {a b : RatFunc K}
    (ha : IsRatPoly K a) (hb : IsRatPoly K b) : IsRatPoly K (a * b) := by
  obtain ⟨f₁, g₁, hg₁, rfl⟩ := ha
  obtain ⟨f₂, g₂, hg₂, rfl⟩ := hb
  refine ⟨f₁ * f₂, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
  rw [map_mul, map_mul]; ring

lemma IsRatPoly.inv {K : Type} [Field K] {a : RatFunc K}
    (ha : IsRatPoly K a) (ha0 : a ≠ 0) : IsRatPoly K a⁻¹ := by
  obtain ⟨f, g, _, rfl⟩ := ha
  have hf0 : f ≠ 0 := fun h0 => ha0 (by rw [h0, map_zero, zero_div])
  exact ⟨g, f, hf0, by rw [inv_div]⟩

lemma IsRatPoly.div {K : Type} [Field K] {a b : RatFunc K}
    (ha : IsRatPoly K a) (hb : IsRatPoly K b) (hb0 : b ≠ 0) : IsRatPoly K (a / b) := by
  rw [div_eq_mul_inv]; exact ha.mul (hb.inv hb0)

lemma IsRatPoly.pow {K : Type} [Field K] {a : RatFunc K} (ha : IsRatPoly K a) (k : ℕ) :
    IsRatPoly K (a ^ k) := by
  induction k with
  | zero => rw [pow_zero]; simpa using IsRatPoly.of_int K 1
  | succ k ih => rw [pow_succ]; exact ih.mul ha

lemma IsRatPoly.zpow {K : Type} [Field K] {a : RatFunc K} (ha : IsRatPoly K a) (ha0 : a ≠ 0) (k : ℤ) :
    IsRatPoly K (a ^ k) := by
  cases k with
  | ofNat n => change IsRatPoly K (a ^ (n : ℤ)); rw [zpow_natCast]; exact ha.pow n
  | negSucc n => rw [zpow_negSucc]; exact (ha.pow (n + 1)).inv (pow_ne_zero _ ha0)

lemma IsRatPoly.finset_prod {K : Type} [Field K] {ι : Type*} (s : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i ∈ s, IsRatPoly K (f i)) : IsRatPoly K (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; simpa using IsRatPoly.of_int K 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end
end QFN

import Mathlib
import Conjectures.CenterManuscripts.CuspSubringPeriod
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Quad
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Fg
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Ev

/-! The forward map: exponents n give points (x, y) of A_Loc on the cusp. -/

open Polynomial NumberField

namespace COF
noncomputable section

theorem x_cong {R : Type*} [CommRing R] (X U D a t : R) (hU : U = 151 + 219 * a)
    (hD : D = 75 + 219 * t) (h : X * U = (U - D) ^ 2) :
    X = 31 + 219 * (20 * (X - 31) - 29 * (5 + 152 * (a - t) + 219 * (a - t) ^ 2 - a * X)) := by
  subst hU hD; linear_combination (-29) * h

theorem y_cong {R : Type*} [CommRing R] (X U D a t x : R) (hU : U = 151 + 219 * a)
    (hD : D = 75 + 219 * t) (hx : X = 31 + 219 * x) :
    X * (U - D) = 166 + 219 * (10 + 31 * (a - t) + 76 * x + 219 * x * (a - t)) := by
  subst hU hD hx; ring

theorem sq_jet {R : Type*} [CommRing R] (Cd Ci j P S S' : R) (hCi : Cd * Ci = 1) (hj : j ^ 3 = 0) :
    (Cd * (1 + j * P + j ^ 2 * S) - Cd) ^ 2 * (Ci * (1 + j * -P + j ^ 2 * S')) = Cd * j ^ 2 * P ^ 2 := by
  linear_combination (Cd * j ^ 2 * (P + j * S) ^ 2 * (1 - j * P + j ^ 2 * S')) * hCi +
    (Cd * ((2 * P * S + j * S ^ 2) * (1 - j * P + j ^ 2 * S') + P ^ 2 * (-P + j * S'))) * hj

theorem comp219 (P : ℤ[X]) : ∃ q : ℤ[X], P.comp (C 219 * X) = C (P.coeff 0) + C 219 * q := by
  have h : C (219 : ℤ) ∣ P.comp (C 219 * X) - C (P.coeff 0) := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    rw [coeff_sub, comp_C_mul_X_coeff, coeff_C]
    rcases j with _ | j
    · simp
    · rw [if_neg (by omega), sub_zero, pow_succ]
      exact Dvd.intro_left (P.coeff (j + 1) * 219 ^ j) (by ring)
  obtain ⟨q, hq⟩ := h
  exact ⟨q, by rw [← hq]; ring⟩

/-- f_i as a polynomial in T -/
def fY (m i : ℕ) : ℤ[X] :=
  C (eps i) * (1 + 2 * X ^ (3 ^ i) * (C 149 + X ^ dd m)) +
    (C 149 + X ^ dd m) ^ 3 * ((1 + X ^ dd m) ^ ee i + C (2 * cc i))

theorem ff_comp (m i : ℕ) : ff m i = (fY m i).comp (C 219 * X) := by
  simp [ff, fY, JJ, TT]

theorem gg_comp (m : ℕ) : gg m = (C (151 : ℤ) + X ^ dd m : ℤ[X]).comp (C 219 * X) := by
  simp [gg, TT]

theorem ff_cong (m i : ℕ) : ∃ q : ℤ[X], ff m i = 1 + C 219 * q := by
  obtain ⟨q, hq⟩ := comp219 (fY m i)
  obtain ⟨r, hr⟩ := ff_coeff0 m i
  have h0 : (fY m i).coeff 0 = (ff m i).coeff 0 := by
    rw [ff_comp, comp_C_mul_X_coeff, pow_zero, mul_one]
  refine ⟨C r + q, ?_⟩
  rw [ff_comp, hq, h0, hr]; simp only [C_add, C_mul, C_1]; ring

theorem gg_cong (m : ℕ) : ∃ q : ℤ[X], gg m = 151 + C 219 * q := by
  obtain ⟨q, hq⟩ := comp219 (C (151 : ℤ) + X ^ dd m : ℤ[X])
  refine ⟨q, ?_⟩
  rw [gg_comp, hq]
  simp [coeff_X_pow, (dd_pos m).ne]

theorem units_cong {R : Type*} [CommRing R] (z : Rˣ) (hz : ∃ a, (z : R) = 1 + 219 * a) (k : ℤ) :
    ∃ a, ((z ^ k : Rˣ) : R) = 1 + 219 * a := by
  obtain ⟨a, ha⟩ := hz
  have hinv : ∃ b, ((z⁻¹ : Rˣ) : R) = 1 + 219 * b := by
    refine ⟨-(a * ((z⁻¹ : Rˣ) : R)), ?_⟩
    have h1 : (z : R) * ((z⁻¹ : Rˣ) : R) = 1 := z.mul_inv
    rw [ha] at h1; linear_combination h1
  induction k using Int.induction_on with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b + a + 219 * a * b, ?_⟩
    rw [zpow_add_one, Units.val_mul, hb, ha]; ring
  | pred n ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := hinv
    refine ⟨b + c + 219 * b * c, ?_⟩
    rw [zpow_sub_one, Units.val_mul, hb, hc]; ring

variable (K : Type*) [Field K] [NumberField K] (m : ℕ)

theorem Un_cong (n : Fin (m + 1) → ℤ) : ∃ a, (UU K m 1 n : Loc K m) = 151 + 219 * a := by
  classical
  obtain ⟨q, hq⟩ := gg_cong m
  have hg : (gU K m : Loc K m) = 151 + 219 * ofZ K m q := by
    rw [gU_val, gO, ← ofZ_apply, hq]; simp [map_ofNat]
  have hf : ∀ i, ∃ a, ((fU K m i ^ n i : (Loc K m)ˣ) : Loc K m) = 1 + 219 * a := by
    intro i
    apply units_cong
    obtain ⟨q, hq⟩ := ff_cong m i.val
    exact ⟨ofZ K m q, by rw [fU_val, fO, ← ofZ_apply, hq]; simp [map_ofNat]⟩
  have hp : ∀ s : Finset (Fin (m + 1)), ∃ a,
      (∏ i ∈ s, ((fU K m i ^ n i : (Loc K m)ˣ) : Loc K m)) = 1 + 219 * a := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert b s hb ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨c, hc⟩ := hf b
      refine ⟨c + a + 219 * c * a, ?_⟩
      rw [Finset.prod_insert hb, ha, hc]; ring
  obtain ⟨a, ha⟩ := hp Finset.univ
  refine ⟨ofZ K m q + 151 * a + 219 * ofZ K m q * a, ?_⟩
  rw [UU, Units.val_mul, zpow_one, Units.coe_prod, ha, hg]; ring

/-- the constant D in Loc -/
def DL (e : ℕ) : Loc K m := 2 * 3 ^ (12 * (e + 1))

theorem DL_cong (e : ℕ) : ∃ t, DL K m e = 75 + 219 * t := by
  obtain ⟨s, hs⟩ := periodOne31 e
  refine ⟨4853 + 2 * (s : Loc K m), ?_⟩
  have h := congrArg (Int.cast : ℤ → Loc K m) hs
  push_cast at h
  rw [DL]; linear_combination 2 * h

theorem psi_DL (e : ℕ) : psi K m (DL K m e) = cst K m (2 * 3 ^ (12 * (e + 1))) := by
  have h1 : DL K m e = ((2 * 3 ^ (12 * (e + 1)) : ℕ) : Loc K m) := by rw [DL]; push_cast; rfl
  have h2 : (2 * 3 ^ (12 * (e + 1)) : K) = ((2 * 3 ^ (12 * (e + 1)) : ℕ) : K) := by push_cast; rfl
  rw [h1, map_natCast, h2, cst_nat]

theorem u0_val (k : ℤ) (n : Fin (m + 1) → ℤ) : u0 K m k n = 2 ^ k * (3 ^ 12) ^ (n 0) := by
  rw [u0, Fin.prod_univ_succ]
  simp [eps]
  norm_num

def Xn (e : ℕ) (n : Fin (m + 1) → ℤ) : Loc K m :=
  ((UU K m 1 n : Loc K m) - DL K m e) ^ 2 * (((UU K m 1 n)⁻¹ : (Loc K m)ˣ) : Loc K m)

def Yn (e : ℕ) (n : Fin (m + 1) → ℤ) : Loc K m := Xn K m e n * ((UU K m 1 n : Loc K m) - DL K m e)

theorem Xn_mul (e : ℕ) (n : Fin (m + 1) → ℤ) :
    Xn K m e n * (UU K m 1 n : Loc K m) = ((UU K m 1 n : Loc K m) - DL K m e) ^ 2 := by
  rw [Xn, mul_assoc, Units.inv_mul, mul_one]

theorem sol_n (e : ℕ) (n : Fin (m + 1) → ℤ) :
    Yn K m e n ^ 2 = Xn K m e n ^ 2 * Yn K m e n + DL K m e * Xn K m e n ^ 3 := by
  have h := Xn_mul K m e n
  rw [Yn]; linear_combination (-(Xn K m e n) ^ 2) * h

theorem Xn_exists (e : ℕ) (n : Fin (m + 1) → ℤ) : ∃ x, Xn K m e n = 31 + 219 * x := by
  obtain ⟨a, ha⟩ := Un_cong K m n
  obtain ⟨t, ht⟩ := DL_cong K m e
  exact ⟨_, x_cong _ _ _ a t ha ht (Xn_mul K m e n)⟩

def xn (e : ℕ) (n : Fin (m + 1) → ℤ) : Loc K m := Classical.choose (Xn_exists K m e n)

theorem xn_spec (e : ℕ) (n : Fin (m + 1) → ℤ) : Xn K m e n = 31 + 219 * xn K m e n :=
  Classical.choose_spec (Xn_exists K m e n)

theorem Yn_exists (e : ℕ) (n : Fin (m + 1) → ℤ) : ∃ y, Yn K m e n = 166 + 219 * y := by
  obtain ⟨a, ha⟩ := Un_cong K m n
  obtain ⟨t, ht⟩ := DL_cong K m e
  exact ⟨_, y_cong _ _ _ a t _ ha ht (xn_spec K m e n)⟩

def yn (e : ℕ) (n : Fin (m + 1) → ℤ) : Loc K m := Classical.choose (Yn_exists K m e n)

theorem yn_spec (e : ℕ) (n : Fin (m + 1) → ℤ) : Yn K m e n = 166 + 219 * yn K m e n :=
  Classical.choose_spec (Yn_exists K m e n)

/-- the jet of U when n 0 = e + 1 -/
theorem jet_Un (e : ℕ) (n : Fin (m + 1) → ℤ) (hn0 : n 0 = e + 1) :
    IsJet (psi K m (UU K m 1 n : Loc K m)) (2 * 3 ^ (12 * (e + 1)))
      (pi3 K m (C (1 / 2) * LL K m 1 n)) := by
  have h := jet_UU K m 1 n
  rwa [u0_val, hn0, zpow_one, ← zpow_natCast, ← zpow_mul, show ((12 : ℕ) : ℤ) * ((e : ℤ) + 1) =
    ((12 * (e + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at h

theorem psi_inv_jet (e : ℕ) (n : Fin (m + 1) → ℤ) (hn0 : n 0 = e + 1) :
    IsJet (psi K m (((UU K m 1 n)⁻¹ : (Loc K m)ˣ) : Loc K m)) (2 * 3 ^ (12 * (e + 1)))⁻¹
      (-pi3 K m (C (1 / 2) * LL K m 1 n)) := by
  have h := jet_inv (Units.map (psi K m : Loc K m →* Q3 K m) (UU K m 1 n)) (mul_ne_zero two_ne_zero (pow_ne_zero _ three_ne_zero))
    (by rw [Units.coe_map]; exact jet_Un K m e n hn0)
  rwa [← map_inv, Units.coe_map] at h

theorem psi_Xn (e : ℕ) (n : Fin (m + 1) → ℤ) (hn0 : n 0 = e + 1) :
    psi K m (Xn K m e n) = cst K m (2 * 3 ^ (12 * (e + 1))) * jj K m ^ 2 *
      pi3 K m (C (1 / 2) * LL K m 1 n) ^ 2 := by
  obtain ⟨R, hR⟩ := jet_Un K m e n hn0
  obtain ⟨R', hR'⟩ := psi_inv_jet K m e n hn0
  rw [Xn, map_mul, map_pow, map_sub, hR, hR', psi_DL]
  have hD : (2 * 3 ^ (12 * (e + 1)) : K) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ three_ne_zero)
  apply sq_jet _ _ _ _ _ _ (by rw [← cst_mul, mul_inv_cancel₀ hD, cst_one]) jj_cube

theorem psi_Yn (e : ℕ) (n : Fin (m + 1) → ℤ) (hn0 : n 0 = e + 1) : psi K m (Yn K m e n) = 0 := by
  obtain ⟨R, hR⟩ := jet_Un K m e n hn0
  rw [Yn, map_mul, map_sub, psi_Xn K m e n hn0, hR, psi_DL]
  linear_combination (cst K m (2 * 3 ^ (12 * (e + 1))) ^ 2 * pi3 K m (C (1 / 2) * LL K m 1 n) ^ 2 *
    (pi3 K m (C (1 / 2) * LL K m 1 n) + jj K m * R)) * jj_cube (K := K) (m := m)

theorem cst219 : cst K m (1 / 219) * 219 = 1 := by
  rw [show (219 : Q3 K m) = cst K m 219 by simpa using (cst_nat K m 219).symm, ← cst_mul]
  norm_num [cst_one]

theorem psi_of_219 (z w : Loc K m) (c : ℕ) (h : z = c + 219 * w) :
    psi K m w = cst K m (1 / 219) * (psi K m z - c) := by
  rw [h, map_add, map_mul, map_natCast, map_ofNat]
  linear_combination (-psi K m w) * cst219 K m

variable (H : Finset (MvPolynomial (Fin (m + 1)) ℤ))

theorem forward_mem (hH : ∀ h ∈ H, h.totalDegree ≤ 2) (e : ℕ) (n : Fin (m + 1) → ℤ)
    (hn0 : n 0 = e + 1) (hn : ∀ h ∈ H, MvPolynomial.eval n h = 0) :
    xn K m e n ∈ ALoc K m H ∧ yn K m e n ∈ ALoc K m H := by
  constructor
  · have h := psi_of_219 K m _ _ 31 (by exact_mod_cast xn_spec K m e n)
    rw [psi_Xn K m e n hn0] at h
    refine ⟨-31 / 219, C (2 * 3 ^ (12 * (e + 1)) / 876) * LL K m 1 n ^ 2, ⟨?_, ?_⟩, ?_⟩
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (LL_natDegree K m 1 n)
    · intro h hh
      rw [← smul_eq_C_mul, map_smul, lam_sq K m h (hH h hh) n, hn h hh]; simp
    · rw [h]
      have e1 : cst K m (1 / 219) * (31 : ℕ) = cst K m (31 / 219) := by
        rw [← cst_nat, ← cst_mul]; norm_num
      have e0 : C (1 / 219 : K) * C (2 * 3 ^ (12 * (e + 1))) * (C (1 / 2) * LL K m 1 n) ^ 2 =
          C (2 * 3 ^ (12 * (e + 1)) / 876) * LL K m 1 n ^ 2 := by
        rw [mul_pow, ← C_pow, show C (1 / 219 : K) * C (2 * 3 ^ (12 * (e + 1))) *
          (C ((1 / 2) ^ 2) * LL K m 1 n ^ 2) = (C (1 / 219 : K) * C (2 * 3 ^ (12 * (e + 1))) *
          C ((1 / 2) ^ 2)) * LL K m 1 n ^ 2 by ring, ← C_mul, ← C_mul]
        congr 2; ring
      have e2 : cst K m (1 / 219) * cst K m (2 * 3 ^ (12 * (e + 1))) *
          pi3 K m (C (1 / 2) * LL K m 1 n) ^ 2 =
          pi3 K m (C (2 * 3 ^ (12 * (e + 1)) / 876) * LL K m 1 n ^ 2) := by
        rw [cst, cst, ← map_pow, ← map_mul, ← map_mul, e0]
      have e3 : cst K m (-31 / 219) = -cst K m (31 / 219) := by
        simp only [cst, ← map_neg, ← C_neg]; congr 2; ring
      rw [e3]
      linear_combination (jj K m ^ 2) * e2 - e1
  · have h := psi_of_219 K m _ _ 166 (by exact_mod_cast yn_spec K m e n)
    rw [psi_Yn K m e n hn0] at h
    apply cst_mem H _ (-166 / 219)
    rw [h]
    have e1 : cst K m (1 / 219) * (166 : ℕ) = cst K m (166 / 219) := by
      rw [← cst_nat, ← cst_mul]; norm_num
    have e3 : cst K m (-166 / 219) = -cst K m (166 / 219) := by
      simp only [cst, ← map_neg, ← C_neg]; congr 2; ring
    rw [e3]; linear_combination -e1

end
end COF

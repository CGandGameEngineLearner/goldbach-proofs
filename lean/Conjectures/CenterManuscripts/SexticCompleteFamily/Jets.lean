import Mathlib
import Conjectures.CenterManuscripts.SexticCompleteFamily.Units
import Conjectures.CenterManuscripts.SexticCompleteFamily.Base3

/-! Jet homomorphisms at J1 (mod J1^2, J1^3) and J2 (mod J2^2, J2^3),
    critical point argument using the y-equation, and exact jets of x, y. -/

open Polynomial

namespace SCF
noncomputable section

def rho0 (P : Cfg) : ℤ[X] →+* ℚ[X] :=
  eval₂RingHom (Int.castRingHom ℚ[X]) (C (1 / (P.d : ℚ)) * X)

def Gq (P : Cfg) (k : ℕ) : ℚ[X] := C (P.c0 : ℚ) + X ^ dd k

def J1q (P : Cfg) (k : ℕ) : ℚ[X] := Gq P k - C 2

def J2q (P : Cfg) (k : ℕ) : ℚ[X] := Gq P k - 1

theorem rho0_C (P : Cfg) (z : ℤ) : rho0 P (C z) = C (z : ℚ) := by
  unfold rho0; simp

theorem rho0_X (P : Cfg) : rho0 P X = C (1 / (P.d : ℚ)) * X := by
  unfold rho0; simp

theorem rho0_TT (P : Cfg) : rho0 P (TT P) = X := by
  unfold TT
  rw [map_mul, rho0_C, rho0_X, ← mul_assoc, ← C_mul]
  have hd : (P.d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr P.d_ne_zero
  rw [mul_one_div_cancel hd, C_1, one_mul]

theorem rho0_GG (P : Cfg) (k : ℕ) : rho0 P (GG P k) = Gq P k := by
  rw [GG, map_add, map_pow, rho0_C, rho0_TT, Gq]

theorem rho0_J1 (P : Cfg) (k : ℕ) : rho0 P (J1 P k) = J1q P k := by
  rw [J1, map_sub, rho0_GG, rho0_C, J1q]; norm_num

theorem rho0_J2 (P : Cfg) (k : ℕ) : rho0 P (J2 P k) = J2q P k := by
  rw [J2, map_sub, rho0_GG, map_one, J2q]

theorem Gq_eq_J1q (P : Cfg) (k : ℕ) : Gq P k = C 2 + J1q P k := by unfold J1q; ring

theorem Gq_eq_J2q (P : Cfg) (k : ℕ) : Gq P k = 1 + J2q P k := by unfold J2q; ring

theorem J2q_eq_J1q (P : Cfg) (k : ℕ) : J2q P k = 1 + J1q P k := by
  unfold J1q J2q; rw [map_ofNat]; ring

theorem J1q_eq_J2q (P : Cfg) (k : ℕ) : J1q P k = J2q P k - 1 := by
  rw [J2q_eq_J1q]; ring

theorem rho0_FF (P : Cfg) (k i : ℕ) :
    rho0 P (FF P k i) = 1 + C 2 * X ^ (3 ^ i) * J1q P k * J2q P k := by
  rw [FF, map_add, map_one, map_mul, map_mul, map_mul, map_pow, rho0_C, rho0_TT, rho0_J1, rho0_J2]
  norm_num

theorem J1q_eq_add (P : Cfg) (k : ℕ) : J1q P k = C ((P.c0 : ℚ) - 2) + X ^ dd k := by
  unfold J1q Gq; rw [C_sub]; ring

theorem J2q_eq_add (P : Cfg) (k : ℕ) : J2q P k = C ((P.c0 : ℚ) - 1) + X ^ dd k := by
  unfold J2q Gq; rw [C_sub, C_1]; ring

theorem J1q_degree (P : Cfg) (k : ℕ) : (J1q P k).degree = dd k := by
  rw [J1q_eq_add, degree_add_eq_right_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact lt_of_le_of_lt degree_C_le (by exact_mod_cast dd_pos k)

theorem J2q_degree (P : Cfg) (k : ℕ) : (J2q P k).degree = dd k := by
  rw [J2q_eq_add, degree_add_eq_right_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact lt_of_le_of_lt degree_C_le (by exact_mod_cast dd_pos k)

theorem J1q_ne (P : Cfg) (k : ℕ) : J1q P k ≠ 0 := by
  intro h; have := J1q_degree P k; rw [h, degree_zero] at this
  exact absurd this (by simp)

theorem J2q_ne (P : Cfg) (k : ℕ) : J2q P k ≠ 0 := by
  intro h; have := J2q_degree P k; rw [h, degree_zero] at this
  exact absurd this (by simp)

theorem deg_lt_J1q (P : Cfg) (k : ℕ) (c : ℚ[X]) (h : c.natDegree < dd k) :
    c.degree < (J1q P k).degree := by
  rw [J1q_degree]
  exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)

theorem deg_lt_J2q (P : Cfg) (k : ℕ) (c : ℚ[X]) (h : c.natDegree < dd k) :
    c.degree < (J2q P k).degree := by
  rw [J2q_degree]
  exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)

/-! ## Place 1: quotients mod J1q^N -/

abbrev EN1 (P : Cfg) (k N : ℕ) := ℚ[X] ⧸ Ideal.span {J1q P k ^ N}

abbrev mk1 (P : Cfg) (k N : ℕ) : ℚ[X] →+* EN1 P k N := Ideal.Quotient.mk _

theorem mk1_eq_zero (P : Cfg) (k N : ℕ) (p : ℚ[X]) :
    mk1 P k N p = 0 ↔ J1q P k ^ N ∣ p := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem mk1_eq_iff (P : Cfg) (k N : ℕ) (p q : ℚ[X]) :
    mk1 P k N p = mk1 P k N q ↔ J1q P k ^ N ∣ p - q := by
  rw [← sub_eq_zero, ← map_sub, mk1_eq_zero]

theorem mk1_J_pow (P : Cfg) (k N : ℕ) : mk1 P k N (J1q P k) ^ N = 0 := by
  rw [← map_pow, mk1_eq_zero]

theorem coprime_unit1 (P : Cfg) (k N : ℕ) (a : ℚ[X]) (h : IsCoprime a (J1q P k)) :
    IsUnit (mk1 P k N a) := by
  obtain ⟨x, y, hxy⟩ := h.pow_right (n := N)
  refine IsUnit.of_mul_eq_one (mk1 P k N x) ?_
  rw [← map_mul, show a * x = 1 - y * J1q P k ^ N by linear_combination hxy, map_sub, map_one,
    map_mul, map_pow, mk1_J_pow, mul_zero, sub_zero]

theorem cop_G1 (P : Cfg) (k : ℕ) : IsCoprime (C 2 + J1q P k) (J1q P k) :=
  ⟨C (1 / 2), -C (1 / 2), by rw [← sub_eq_zero]; ring_nf; rw [← C_mul]; norm_num⟩

theorem cop_F1 (P : Cfg) (k i : ℕ) :
    IsCoprime (1 + C 2 * X ^ (3 ^ i) * J1q P k * J2q P k) (J1q P k) :=
  ⟨1, -(C 2 * X ^ (3 ^ i) * J2q P k), by ring⟩

theorem rho1_FA_unit (P : Cfg) (k N : ℕ) : IsUnit (mk1 P k N (rho0 P (FA P k))) := by
  rw [show FA P k = GG P k * ∏ i : Fin k, FF P k (i : ℕ) from rfl, map_mul, map_mul, map_prod,
    map_prod]
  refine (coprime_unit1 P k N _ (by rw [rho0_GG, Gq_eq_J1q]; exact cop_G1 P k)).mul ?_
  exact IsUnit.prod_univ_iff.mpr fun i =>
    coprime_unit1 P k N _ (by rw [rho0_FF]; exact cop_F1 P k i)

def rho1 (P : Cfg) (k N : ℕ) : BB P k →+* EN1 P k N :=
  IsLocalization.Away.lift (FA P k) (g := (mk1 P k N).comp (rho0 P)) (rho1_FA_unit P k N)

theorem rho1_alg (P : Cfg) (k N : ℕ) (a : ℤ[X]) :
    rho1 P k N (algebraMap ℤ[X] (BB P k) a) = mk1 P k N (rho0 P a) := by
  unfold rho1; rw [IsLocalization.Away.lift_eq]; rfl

theorem rho1_gU (P : Cfg) (k N : ℕ) : rho1 P k N (gU P k) = mk1 P k N (C 2 + J1q P k) := by
  rw [gU_val, rho1_alg, rho0_GG, Gq_eq_J1q]

theorem rho1_fU (P : Cfg) (k N : ℕ) (i : Fin k) :
    rho1 P k N (fU P k i) = mk1 P k N (1 + C 2 * X ^ (3 ^ (i : ℕ)) * J1q P k * J2q P k) := by
  rw [fU_val, rho1_alg, rho0_FF]

theorem rho1_X (P : Cfg) (k N : ℕ) :
    rho1 P k N (algebraMap ℤ[X] (BB P k) X) = mk1 P k N (C (1 / (P.d : ℚ)) * X) := by
  rw [rho1_alg, rho0_X]

theorem span1_le32 (P : Cfg) (k : ℕ) : Ideal.span {J1q P k ^ 3} ≤ Ideal.span {J1q P k ^ 2} :=
  Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (by norm_num))

def pr32 (P : Cfg) (k : ℕ) : EN1 P k 3 →+* EN1 P k 2 := Ideal.Quotient.factor (span1_le32 P k)

theorem pr32_mk (P : Cfg) (k : ℕ) (p : ℚ[X]) : pr32 P k (mk1 P k 3 p) = mk1 P k 2 p :=
  Ideal.Quotient.factor_mk _ _

theorem pr32_rho1 (P : Cfg) (k : ℕ) (b : BB P k) : pr32 P k (rho1 P k 3 b) = rho1 P k 2 b := by
  have : (pr32 P k).comp (rho1 P k 3) = rho1 P k 2 := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (FA P k))
    ext a
    · simp
    · simp only [RingHom.coe_comp, Function.comp_apply, rho1_alg, pr32_mk]
  exact congrArg (fun f => f b) this

theorem mk1_surj (P : Cfg) (k N : ℕ) (z : EN1 P k N) : ∃ p, z = mk1 P k N p := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨p, hp.symm⟩

theorem lift2_1 (P : Cfg) (k : ℕ) (z : EN1 P k 3) (L : ℚ[X])
    (h : pr32 P k z = mk1 P k 2 (1 + J1q P k * L)) :
    ∃ M, z = mk1 P k 3 (1 + J1q P k * L + J1q P k ^ 2 * M) := by
  obtain ⟨p, rfl⟩ := mk1_surj P k 3 z
  rw [pr32_mk, mk1_eq_iff] at h
  obtain ⟨M, hM⟩ := h
  exact ⟨M, by rw [← hM]; ring_nf⟩

theorem digit0_1 (P : Cfg) (k : ℕ) (c q : ℚ[X]) (hc : c.degree < (J1q P k).degree)
    (h : J1q P k ∣ c + J1q P k * q) : c = 0 :=
  eq_zero_of_dvd_of_degree_lt ((dvd_add_left (dvd_mul_right _ q)).mp h) hc

theorem digits2_1 (P : Cfg) (k : ℕ) (c0 c1 : ℚ[X]) (h0 : c0.degree < (J1q P k).degree)
    (h1 : c1.degree < (J1q P k).degree) (h : mk1 P k 2 (c0 + J1q P k * c1) = 0) :
    c0 = 0 ∧ c1 = 0 := by
  rw [mk1_eq_zero] at h
  have e0 : c0 = 0 := digit0_1 P k c0 c1 h0 (dvd_trans (dvd_pow_self _ two_ne_zero) h)
  subst e0
  rw [zero_add, pow_two] at h
  have h' := (mul_dvd_mul_iff_left (J1q_ne P k)).mp h
  exact ⟨rfl, eq_zero_of_dvd_of_degree_lt h' h1⟩

theorem digits3_1 (P : Cfg) (k : ℕ) (c0 c1 c2 : ℚ[X]) (h0 : c0.degree < (J1q P k).degree)
    (h1 : c1.degree < (J1q P k).degree) (h2 : c2.degree < (J1q P k).degree)
    (h : mk1 P k 3 (c0 + J1q P k * c1 + J1q P k ^ 2 * c2) = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  rw [mk1_eq_zero] at h
  have e' : c0 + J1q P k * (c1 + J1q P k * c2) = c0 + J1q P k * c1 + J1q P k ^ 2 * c2 := by ring
  have e0 : c0 = 0 := digit0_1 P k c0 (c1 + J1q P k * c2) h0
    (dvd_trans (dvd_pow_self _ three_ne_zero) (e' ▸ h))
  subst e0
  have h' : J1q P k ^ 2 ∣ c1 + J1q P k * c2 := by
    rw [show J1q P k ^ 3 = J1q P k * J1q P k ^ 2 by ring,
      show 0 + J1q P k * c1 + J1q P k ^ 2 * c2 = J1q P k * (c1 + J1q P k * c2) by ring] at h
    exact (mul_dvd_mul_iff_left (J1q_ne P k)).mp h
  have e1 : c1 = 0 := digit0_1 P k c1 c2 h1 (dvd_trans (dvd_pow_self _ two_ne_zero) h')
  subst e1
  rw [zero_add, pow_two] at h'
  exact ⟨rfl, rfl, eq_zero_of_dvd_of_degree_lt ((mul_dvd_mul_iff_left (J1q_ne P k)).mp h') h2⟩

/-! ## Expansion of units in EN1 P k 2 -/

def ev1 (P : Cfg) (k : ℕ) (w : ℚ) (L : ℚ[X]) : EN1 P k 2 :=
  mk1 P k 2 (C w * (1 + J1q P k * L))

theorem ev1_mul (P : Cfg) (k : ℕ) (w1 w2 : ℚ) (L1 L2 : ℚ[X]) :
    ev1 P k w1 L1 * ev1 P k w2 L2 = ev1 P k (w1 * w2) (L1 + L2) := by
  unfold ev1
  rw [← map_mul, mk1_eq_iff]
  refine ⟨C (w1 * w2) * L1 * L2, ?_⟩
  rw [C_mul]; ring

theorem ev1_one (P : Cfg) (k : ℕ) : ev1 P k 1 0 = 1 := by unfold ev1; simp

theorem ev1_pow (P : Cfg) (k : ℕ) (w : ℚ) (L : ℚ[X]) (m : ℕ) :
    ev1 P k w L ^ m = ev1 P k (w ^ m) (C (m : ℚ) * L) := by
  induction m with
  | zero => simp [ev1_one]
  | succ m ih =>
    rw [pow_succ, ih, ev1_mul, pow_succ, Nat.cast_succ, C_add, C_1]
    congr 1; ring

theorem ev1_unit_zpow (P : Cfg) (k : ℕ) (u : (BB P k)ˣ) (w : ℚ) (hw : w ≠ 0) (L : ℚ[X])
    (hu : rho1 P k 2 u = ev1 P k w L) (z : ℤ) :
    rho1 P k 2 ((u ^ z : (BB P k)ˣ) : BB P k) = ev1 P k (w ^ z) (C (z : ℚ) * L) := by
  have hinv : rho1 P k 2 ((u⁻¹ : (BB P k)ˣ) : BB P k) = ev1 P k w⁻¹ (-L) := by
    have hmul : rho1 P k 2 u * rho1 P k 2 ((u⁻¹ : (BB P k)ˣ) : BB P k) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h1 : ev1 P k w⁻¹ (-L) * ev1 P k w L = 1 := by
      rw [ev1_mul, inv_mul_cancel₀ hw, neg_add_cancel, ev1_one]
    calc rho1 P k 2 ((u⁻¹ : (BB P k)ˣ) : BB P k)
        = (ev1 P k w⁻¹ (-L) * ev1 P k w L) * rho1 P k 2 ((u⁻¹ : (BB P k)ˣ) : BB P k) := by
          rw [h1, one_mul]
      _ = ev1 P k w⁻¹ (-L) * (rho1 P k 2 u * rho1 P k 2 ((u⁻¹ : (BB P k)ˣ) : BB P k)) := by
          rw [hu, mul_assoc]
      _ = ev1 P k w⁻¹ (-L) := by rw [hmul, mul_one]
  cases z with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow, hu, ev1_pow,
      zpow_natCast, Int.cast_natCast]
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, map_pow, hinv, ev1_pow,
      zpow_negSucc, inv_pow, Int.cast_negSucc]
    congr 1
    rw [C_neg]; ring

theorem rho1_2_gU (P : Cfg) (k : ℕ) : rho1 P k 2 (gU P k) = ev1 P k 2 (C (1 / 2)) := by
  rw [rho1_gU, ev1]
  congr 1
  have h2 : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← C_mul]; norm_num
  calc C 2 + J1q P k = C 2 + (C 2 * C (1 / 2)) * J1q P k := by rw [h2, one_mul]
    _ = C 2 * (1 + J1q P k * C (1 / 2)) := by ring

theorem rho1_2_fU (P : Cfg) (k : ℕ) (i : Fin k) :
    rho1 P k 2 (fU P k i) = ev1 P k 1 (C 2 * X ^ (3 ^ (i : ℕ))) := by
  rw [rho1_fU, ev1, mk1_eq_iff, J2q_eq_J1q, C_1, one_mul]
  exact ⟨C 2 * X ^ (3 ^ (i : ℕ)), by ring⟩

theorem rho1_2_prod_fU (P : Cfg) (k : ℕ) (n : Fin k → ℤ) :
    rho1 P k 2 (((∏ i : Fin k, fU P k i ^ n i : (BB P k)ˣ) : BB P k)) =
      ev1 P k 1 (∑ i : Fin k, C (2 * (n i : ℚ)) * X ^ (3 ^ (i : ℕ))) := by
  rw [Units.coe_prod, map_prod]
  have hterm : ∀ i : Fin k,
      rho1 P k 2 ((fU P k i ^ n i : (BB P k)ˣ) : BB P k) =
        ev1 P k 1 (C (2 * (n i : ℚ)) * X ^ (3 ^ (i : ℕ))) := fun i => by
    rw [ev1_unit_zpow P k (fU P k i) 1 one_ne_zero _ (rho1_2_fU P k i) (n i), one_zpow]
    congr 1
    rw [show C (2 * (n i : ℚ)) = C (n i : ℚ) * C 2 by rw [← C_mul]; congr 1; ring]
    ring
  rw [Finset.prod_congr rfl fun i _ => hterm i]
  have hgen : ∀ (s : Finset (Fin k)) (g : Fin k → ℚ[X]),
      ∏ i ∈ s, ev1 P k 1 (g i) = ev1 P k 1 (∑ i ∈ s, g i) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [ev1_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ev1_mul, one_mul]
  exact hgen Finset.univ _

theorem rho1_2_unit (P : Cfg) (k : ℕ) (s : ℤ) (a : ℕ) (kk : ℤ) (n : Fin k → ℤ) :
    rho1 P k 2 ((s : BB P k) * 2 ^ a *
      ((gU P k ^ kk * ∏ i, fU P k i ^ n i : (BB P k)ˣ) : BB P k)) =
      ev1 P k ((s : ℚ) * 2 ^ a * 2 ^ kk) (Lp1 k kk n) := by
  rw [map_mul, map_mul, map_intCast, map_pow, map_ofNat, Units.val_mul, map_mul,
    ev1_unit_zpow P k (gU P k) 2 two_ne_zero (C (1 / 2)) (rho1_2_gU P k) kk,
    rho1_2_prod_fU P k n, ev1_mul, mul_one]
  have hsc : ((s : EN1 P k 2) * 2 ^ a) = ev1 P k ((s : ℚ) * 2 ^ a) 0 := by
    unfold ev1
    simp only [mul_zero, add_zero, mul_one, map_mul, map_intCast, map_pow, map_ofNat]
  rw [hsc, ev1_mul, zero_add]
  congr 1
  unfold Lp1
  rw [← C_mul]
  congr 2; ring

/-! ## Critical point argument using the y-equation (independent of e) -/

theorem prime19 : Prime (19 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

theorem no_rat_root_76 (w : ℚ) : 5 * w ^ 2 - 6 * w - 2 ≠ 0 := by
  intro h
  set q : ℚ := 5 * w - 3
  have hq : q ^ 2 = 19 := by linear_combination 5 * h
  have hnum : (q.num : ℤ) ^ 2 = 19 * (q.den : ℤ) ^ 2 := by
    have hmul : (q.den : ℚ) * q = q.num := Rat.den_mul_eq_num q
    have hq2 : ((q.num : ℤ) : ℚ) ^ 2 = ((19 * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      calc (q.num : ℚ) ^ 2 = ((q.den : ℚ) * q) ^ 2 := by rw [hmul]
        _ = (q.den : ℚ) ^ 2 * q ^ 2 := by ring
        _ = (q.den : ℚ) ^ 2 * 19 := by rw [hq]
        _ = 19 * (q.den : ℚ) ^ 2 := by ring
    exact_mod_cast hq2
  have h19n : (19 : ℤ) ∣ q.num := by
    have hd : (19 : ℤ) ∣ q.num ^ 2 := ⟨(q.den : ℤ) ^ 2, hnum⟩
    exact prime19.dvd_of_dvd_pow hd
  have h19n_nat : 19 ∣ q.num.natAbs := Int.natCast_dvd.mp h19n
  obtain ⟨m, hm⟩ := h19n
  have h19d : (19 : ℤ) ∣ (q.den : ℤ) := by
    have hd : (19 : ℤ) ∣ (q.den : ℤ) ^ 2 := ⟨m ^ 2, by rw [hm] at hnum; linarith⟩
    exact prime19.dvd_of_dvd_pow hd
  have h19d_nat : 19 ∣ q.den := Int.natCast_dvd_natCast.mp h19d
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have h19_dvd_1 : 19 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h19n_nat h19d_nat
  omega

theorem crit_y (P : Cfg) (k : ℕ) (u yb : BB P k) (w : ℚ) (L : ℚ[X]) (hL : L ≠ 0)
    (hLd : L.natDegree < dd k) (hu : rho1 P k 2 u = ev1 P k w L) (γ : ℚ)
    (hy : rho1 P k 2 yb = mk1 P k 2 (C γ))
    (heq : u * ((P.b : BB P k) + (P.d : BB P k) * yb) = ((u - 1) * (u - 2)) ^ 3) :
    w = 1 ∨ w = 2 := by
  have e := congrArg (rho1 P k 2) heq
  simp only [map_mul, map_add, map_sub, map_pow, map_intCast, map_ofNat, map_one, hu, hy, ev1] at e
  have e' : mk1 P k 2 (C w * (1 + J1q P k * L) * (C (P.b : ℚ) + C (P.d : ℚ) * C γ)) =
      mk1 P k 2 (((C w * (1 + J1q P k * L) - 1) * (C w * (1 + J1q P k * L) - 2)) ^ 3) := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_intCast]
    exact e
  rw [mk1_eq_iff] at e'
  set c0 : ℚ := w * ((P.b : ℚ) + (P.d : ℚ) * γ) - ((w - 1) * (w - 2)) ^ 3
  set c1 : ℚ := w * ((P.b : ℚ) + (P.d : ℚ) * γ) - 3 * w * (w - 1) ^ 2 * (w - 2) ^ 2 * (2 * w - 3)
  let A : ℚ[X] := (C w - 1) * (C w - 2)
  let B : ℚ[X] := C 2 * C w - 3
  let t : ℚ[X] := J1q P k * (C w * L)
  have hid : ∃ R : ℚ[X],
      C w * (1 + J1q P k * L) * (C (P.b : ℚ) + C (P.d : ℚ) * C γ) -
        ((C w * (1 + J1q P k * L) - 1) * (C w * (1 + J1q P k * L) - 2)) ^ 3 =
        (C c0 + J1q P k * (C c1 * L)) + J1q P k ^ 2 * R := by
    refine ⟨-((C w * L) ^ 2 * (3 * A ^ 2 + 3 * A * (B + t) ^ 2 + t * (B + t) ^ 3)), ?_⟩
    simp only [c0, c1, A, B, t, map_sub, map_mul, map_add, map_pow, map_ofNat, map_one]
    ring
  obtain ⟨R, hR⟩ := hid
  rw [hR] at e'
  have e2 := (dvd_add_left (dvd_mul_right _ _)).mp e'
  have hd0 : (C c0).degree < (J1q P k).degree :=
    deg_lt_J1q P k _ (by rw [natDegree_C]; exact dd_pos k)
  have hd1 : (C c1 * L).degree < (J1q P k).degree :=
    deg_lt_J1q P k _ (lt_of_le_of_lt (natDegree_C_mul_le _ _) hLd)
  obtain ⟨z0, z1⟩ := digits2_1 P k _ _ hd0 hd1 ((mk1_eq_zero P k 2 _).mpr e2)
  rw [C_eq_zero] at z0
  rcases mul_eq_zero.mp z1 with z1 | z1
  · rw [C_eq_zero] at z1
    have hfac : (w - 1) ^ 2 * (w - 2) ^ 2 * (5 * w ^ 2 - 6 * w - 2) = 0 := by
      have : c0 - c1 = 0 := by rw [z0, z1, sub_self]
      dsimp only [c0, c1] at this
      linear_combination this
    rcases mul_eq_zero.mp hfac with h12 | h76
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; have := eq_zero_of_pow_eq_zero h1; linarith
      · right; have := eq_zero_of_pow_eq_zero h2; linarith
    · exact absurd h76 (no_rat_root_76 w)
  · exact absurd z1 hL

/-! ## EN1 P k 3 jets of x and y (for any e : ℕ) -/

theorem cop_t1 (P : Cfg) (k : ℕ) (L M : ℚ[X]) :
    IsCoprime (1 + J1q P k * L + J1q P k ^ 2 * M) (J1q P k ^ 3) := by
  apply IsCoprime.pow_right
  exact ⟨1, -(L + J1q P k * M), by ring⟩

theorem jetx1 (P : Cfg) (k : ℕ) (e : ℕ) (u xb : BB P k) (L M : ℚ[X])
    (hu : rho1 P k 3 u = mk1 P k 3 (1 + J1q P k * L + J1q P k ^ 2 * M))
    (heq : u * ((P.a : BB P k) + (P.d : BB P k) * xb) =
      ((u - 1) * (u - 2)) ^ 2 * (u ^ 2 + ((P.d : BB P k) * (e : BB P k)) * u + 1)) :
    rho1 P k 3 ((P.a : BB P k) + (P.d : BB P k) * xb) =
      mk1 P k 3 (J1q P k ^ 2 * (C (2 + (P.d : ℚ) * (e : ℚ)) * L ^ 2)) := by
  obtain ⟨Q, hQ⟩ := mk1_surj P k 3 (rho1 P k 3 ((P.a : BB P k) + (P.d : BB P k) * xb))
  have hcon := congrArg (rho1 P k 3) heq
  rw [map_mul, hQ, hu] at hcon
  set uq : ℚ[X] := 1 + J1q P k * L + J1q P k ^ 2 * M
  have hcon' : mk1 P k 3 (uq * Q) =
      mk1 P k 3 (((uq - 1) * (uq - 2)) ^ 2 * (uq ^ 2 + C ((P.d : ℚ) * (e : ℚ)) * uq + 1)) := by
    rw [map_mul, hcon]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_natCast, map_intCast,
      hu, uq]
  rw [mk1_eq_iff] at hcon'
  rw [hQ, mk1_eq_iff]
  set s : ℚ[X] := L + J1q P k * M
  set c : ℚ[X] := C (2 + (P.d : ℚ) * (e : ℚ))
  set A : ℚ[X] := (2 * L * M + J1q P k * M ^ 2) + s ^ 2 * (-2 * s + J1q P k * s ^ 2)
  set B : ℚ[X] := s * (2 + C ((P.d : ℚ) * (e : ℚ)) + J1q P k * s)
  have hid : ∃ R : ℚ[X],
      uq * Q - ((uq - 1) * (uq - 2)) ^ 2 * (uq ^ 2 + C ((P.d : ℚ) * (e : ℚ)) * uq + 1) =
      uq * (Q - J1q P k ^ 2 * (c * L ^ 2)) + J1q P k ^ 3 * R := by
    refine ⟨s * c * L ^ 2 - (c * A + L ^ 2 * B + J1q P k * A * B), ?_⟩
    simp only [uq, s, c, A, B, map_add, map_mul, map_ofNat]
    ring
  obtain ⟨R, hR⟩ := hid
  rw [hR] at hcon'
  have h2 := (dvd_add_left (dvd_mul_right _ _)).mp hcon'
  exact (cop_t1 P k L M).symm.dvd_of_dvd_mul_left h2

theorem jety1 (P : Cfg) (k : ℕ) (u yb : BB P k) (L M : ℚ[X])
    (hu : rho1 P k 3 u = mk1 P k 3 (1 + J1q P k * L + J1q P k ^ 2 * M))
    (heq : u * ((P.b : BB P k) + (P.d : BB P k) * yb) = ((u - 1) * (u - 2)) ^ 3) :
    rho1 P k 3 ((P.b : BB P k) + (P.d : BB P k) * yb) = 0 := by
  obtain ⟨Q, hQ⟩ := mk1_surj P k 3 (rho1 P k 3 ((P.b : BB P k) + (P.d : BB P k) * yb))
  have hcon := congrArg (rho1 P k 3) heq
  rw [map_mul, hQ, hu] at hcon
  set uq : ℚ[X] := 1 + J1q P k * L + J1q P k ^ 2 * M
  have hcon' : mk1 P k 3 (uq * Q) = mk1 P k 3 (((uq - 1) * (uq - 2)) ^ 3) := by
    rw [map_mul, hcon]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, hu, uq]
  rw [mk1_eq_iff] at hcon'
  rw [hQ, mk1_eq_zero]
  have hid : uq * Q - ((uq - 1) * (uq - 2)) ^ 3 =
      uq * Q + J1q P k ^ 3 * (-((L + J1q P k * M) ^ 3 * (J1q P k * L + J1q P k ^ 2 * M - 1) ^ 3)) := by
    simp only [uq]; ring
  rw [hid] at hcon'
  have h2 := (dvd_add_left (dvd_mul_right _ _)).mp hcon'
  exact (cop_t1 P k L M).symm.dvd_of_dvd_mul_left h2

/-! ## Place 2: quotients mod J2q^N -/

abbrev EN2 (P : Cfg) (k N : ℕ) := ℚ[X] ⧸ Ideal.span {J2q P k ^ N}

abbrev mk2 (P : Cfg) (k N : ℕ) : ℚ[X] →+* EN2 P k N := Ideal.Quotient.mk _

theorem mk2_eq_zero (P : Cfg) (k N : ℕ) (p : ℚ[X]) :
    mk2 P k N p = 0 ↔ J2q P k ^ N ∣ p := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem mk2_eq_iff (P : Cfg) (k N : ℕ) (p q : ℚ[X]) :
    mk2 P k N p = mk2 P k N q ↔ J2q P k ^ N ∣ p - q := by
  rw [← sub_eq_zero, ← map_sub, mk2_eq_zero]

theorem mk2_J_pow (P : Cfg) (k N : ℕ) : mk2 P k N (J2q P k) ^ N = 0 := by
  rw [← map_pow, mk2_eq_zero]

theorem coprime_unit2 (P : Cfg) (k N : ℕ) (a : ℚ[X]) (h : IsCoprime a (J2q P k)) :
    IsUnit (mk2 P k N a) := by
  obtain ⟨x, y, hxy⟩ := h.pow_right (n := N)
  refine IsUnit.of_mul_eq_one (mk2 P k N x) ?_
  rw [← map_mul, show a * x = 1 - y * J2q P k ^ N by linear_combination hxy, map_sub, map_one,
    map_mul, map_pow, mk2_J_pow, mul_zero, sub_zero]

theorem cop_G2 (P : Cfg) (k : ℕ) : IsCoprime (1 + J2q P k) (J2q P k) :=
  ⟨1, -1, by ring⟩

theorem cop_F2 (P : Cfg) (k i : ℕ) :
    IsCoprime (1 + C 2 * X ^ (3 ^ i) * J1q P k * J2q P k) (J2q P k) :=
  ⟨1, -(C 2 * X ^ (3 ^ i) * J1q P k), by ring⟩

theorem rho2_FA_unit (P : Cfg) (k N : ℕ) : IsUnit (mk2 P k N (rho0 P (FA P k))) := by
  rw [show FA P k = GG P k * ∏ i : Fin k, FF P k (i : ℕ) from rfl, map_mul, map_mul, map_prod,
    map_prod]
  refine (coprime_unit2 P k N _ (by rw [rho0_GG, Gq_eq_J2q]; exact cop_G2 P k)).mul ?_
  exact IsUnit.prod_univ_iff.mpr fun i =>
    coprime_unit2 P k N _ (by rw [rho0_FF]; exact cop_F2 P k i)

def rho2 (P : Cfg) (k N : ℕ) : BB P k →+* EN2 P k N :=
  IsLocalization.Away.lift (FA P k) (g := (mk2 P k N).comp (rho0 P)) (rho2_FA_unit P k N)

theorem rho2_alg (P : Cfg) (k N : ℕ) (a : ℤ[X]) :
    rho2 P k N (algebraMap ℤ[X] (BB P k) a) = mk2 P k N (rho0 P a) := by
  unfold rho2; rw [IsLocalization.Away.lift_eq]; rfl

theorem rho2_gU (P : Cfg) (k N : ℕ) : rho2 P k N (gU P k) = mk2 P k N (1 + J2q P k) := by
  rw [gU_val, rho2_alg, rho0_GG, Gq_eq_J2q]

theorem rho2_fU (P : Cfg) (k N : ℕ) (i : Fin k) :
    rho2 P k N (fU P k i) = mk2 P k N (1 + C 2 * X ^ (3 ^ (i : ℕ)) * J1q P k * J2q P k) := by
  rw [fU_val, rho2_alg, rho0_FF]

theorem rho2_X (P : Cfg) (k N : ℕ) :
    rho2 P k N (algebraMap ℤ[X] (BB P k) X) = mk2 P k N (C (1 / (P.d : ℚ)) * X) := by
  rw [rho2_alg, rho0_X]

theorem span2_le32 (P : Cfg) (k : ℕ) : Ideal.span {J2q P k ^ 3} ≤ Ideal.span {J2q P k ^ 2} :=
  Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (by norm_num))

def pr32_2 (P : Cfg) (k : ℕ) : EN2 P k 3 →+* EN2 P k 2 := Ideal.Quotient.factor (span2_le32 P k)

theorem pr32_2_mk (P : Cfg) (k : ℕ) (p : ℚ[X]) : pr32_2 P k (mk2 P k 3 p) = mk2 P k 2 p :=
  Ideal.Quotient.factor_mk _ _

theorem pr32_2_rho2 (P : Cfg) (k : ℕ) (b : BB P k) : pr32_2 P k (rho2 P k 3 b) = rho2 P k 2 b := by
  have : (pr32_2 P k).comp (rho2 P k 3) = rho2 P k 2 := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (FA P k))
    ext a
    · simp
    · simp only [RingHom.coe_comp, Function.comp_apply, rho2_alg, pr32_2_mk]
  exact congrArg (fun f => f b) this

theorem mk2_surj (P : Cfg) (k N : ℕ) (z : EN2 P k N) : ∃ p, z = mk2 P k N p := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨p, hp.symm⟩

theorem lift2_2 (P : Cfg) (k : ℕ) (z : EN2 P k 3) (L : ℚ[X])
    (h : pr32_2 P k z = mk2 P k 2 (C 2 * (1 + J2q P k * L))) :
    ∃ M, z = mk2 P k 3 (C 2 + C 2 * J2q P k * L + J2q P k ^ 2 * M) := by
  obtain ⟨p, rfl⟩ := mk2_surj P k 3 z
  rw [pr32_2_mk, mk2_eq_iff] at h
  obtain ⟨M, hM⟩ := h
  exact ⟨M, by rw [← hM]; ring_nf⟩

theorem digit0_2 (P : Cfg) (k : ℕ) (c q : ℚ[X]) (hc : c.degree < (J2q P k).degree)
    (h : J2q P k ∣ c + J2q P k * q) : c = 0 :=
  eq_zero_of_dvd_of_degree_lt ((dvd_add_left (dvd_mul_right _ q)).mp h) hc

theorem digits3_2 (P : Cfg) (k : ℕ) (c0 c1 c2 : ℚ[X]) (h0 : c0.degree < (J2q P k).degree)
    (h1 : c1.degree < (J2q P k).degree) (h2 : c2.degree < (J2q P k).degree)
    (h : mk2 P k 3 (c0 + J2q P k * c1 + J2q P k ^ 2 * c2) = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  rw [mk2_eq_zero] at h
  have e' : c0 + J2q P k * (c1 + J2q P k * c2) = c0 + J2q P k * c1 + J2q P k ^ 2 * c2 := by ring
  have e0 : c0 = 0 := digit0_2 P k c0 (c1 + J2q P k * c2) h0
    (dvd_trans (dvd_pow_self _ three_ne_zero) (e' ▸ h))
  subst e0
  have h' : J2q P k ^ 2 ∣ c1 + J2q P k * c2 := by
    rw [show J2q P k ^ 3 = J2q P k * J2q P k ^ 2 by ring,
      show 0 + J2q P k * c1 + J2q P k ^ 2 * c2 = J2q P k * (c1 + J2q P k * c2) by ring] at h
    exact (mul_dvd_mul_iff_left (J2q_ne P k)).mp h
  have e1 : c1 = 0 := digit0_2 P k c1 c2 h1 (dvd_trans (dvd_pow_self _ two_ne_zero) h')
  subst e1
  rw [zero_add, pow_two] at h'
  exact ⟨rfl, rfl, eq_zero_of_dvd_of_degree_lt ((mul_dvd_mul_iff_left (J2q_ne P k)).mp h') h2⟩

/-! ## Expansion of units in EN2 P k 2 -/

def ev2 (P : Cfg) (k : ℕ) (w : ℚ) (L : ℚ[X]) : EN2 P k 2 :=
  mk2 P k 2 (C w * (1 + J2q P k * L))

theorem ev2_mul (P : Cfg) (k : ℕ) (w1 w2 : ℚ) (L1 L2 : ℚ[X]) :
    ev2 P k w1 L1 * ev2 P k w2 L2 = ev2 P k (w1 * w2) (L1 + L2) := by
  unfold ev2
  rw [← map_mul, mk2_eq_iff]
  refine ⟨C (w1 * w2) * L1 * L2, ?_⟩
  rw [C_mul]; ring

theorem ev2_one (P : Cfg) (k : ℕ) : ev2 P k 1 0 = 1 := by unfold ev2; simp

theorem ev2_pow (P : Cfg) (k : ℕ) (w : ℚ) (L : ℚ[X]) (m : ℕ) :
    ev2 P k w L ^ m = ev2 P k (w ^ m) (C (m : ℚ) * L) := by
  induction m with
  | zero => simp [ev2_one]
  | succ m ih =>
    rw [pow_succ, ih, ev2_mul, pow_succ, Nat.cast_succ, C_add, C_1]
    congr 1; ring

theorem ev2_unit_zpow (P : Cfg) (k : ℕ) (u : (BB P k)ˣ) (w : ℚ) (hw : w ≠ 0) (L : ℚ[X])
    (hu : rho2 P k 2 u = ev2 P k w L) (z : ℤ) :
    rho2 P k 2 ((u ^ z : (BB P k)ˣ) : BB P k) = ev2 P k (w ^ z) (C (z : ℚ) * L) := by
  have hinv : rho2 P k 2 ((u⁻¹ : (BB P k)ˣ) : BB P k) = ev2 P k w⁻¹ (-L) := by
    have hmul : rho2 P k 2 u * rho2 P k 2 ((u⁻¹ : (BB P k)ˣ) : BB P k) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h1 : ev2 P k w⁻¹ (-L) * ev2 P k w L = 1 := by
      rw [ev2_mul, inv_mul_cancel₀ hw, neg_add_cancel, ev2_one]
    calc rho2 P k 2 ((u⁻¹ : (BB P k)ˣ) : BB P k)
        = (ev2 P k w⁻¹ (-L) * ev2 P k w L) * rho2 P k 2 ((u⁻¹ : (BB P k)ˣ) : BB P k) := by
          rw [h1, one_mul]
      _ = ev2 P k w⁻¹ (-L) * (rho2 P k 2 u * rho2 P k 2 ((u⁻¹ : (BB P k)ˣ) : BB P k)) := by
          rw [hu, mul_assoc]
      _ = ev2 P k w⁻¹ (-L) := by rw [hmul, mul_one]
  cases z with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow, hu, ev2_pow,
      zpow_natCast, Int.cast_natCast]
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, map_pow, hinv, ev2_pow,
      zpow_negSucc, inv_pow, Int.cast_negSucc]
    congr 1
    rw [C_neg]; ring

theorem rho2_2_gU (P : Cfg) (k : ℕ) : rho2 P k 2 (gU P k) = ev2 P k 1 1 := by
  rw [rho2_gU, ev2, C_1, one_mul, mul_one]

theorem rho2_2_fU (P : Cfg) (k : ℕ) (i : Fin k) :
    rho2 P k 2 (fU P k i) = ev2 P k 1 (C (-2) * X ^ (3 ^ (i : ℕ))) := by
  rw [rho2_fU, ev2, mk2_eq_iff, J1q_eq_J2q, C_1, one_mul]
  refine ⟨C 2 * X ^ (3 ^ (i : ℕ)), ?_⟩
  rw [C_neg]; ring

theorem rho2_2_prod_fU (P : Cfg) (k : ℕ) (n : Fin k → ℤ) :
    rho2 P k 2 (((∏ i : Fin k, fU P k i ^ n i : (BB P k)ˣ) : BB P k)) =
      ev2 P k 1 (∑ i : Fin k, C (-2 * (n i : ℚ)) * X ^ (3 ^ (i : ℕ))) := by
  rw [Units.coe_prod, map_prod]
  have hterm : ∀ i : Fin k,
      rho2 P k 2 ((fU P k i ^ n i : (BB P k)ˣ) : BB P k) =
        ev2 P k 1 (C (-2 * (n i : ℚ)) * X ^ (3 ^ (i : ℕ))) := fun i => by
    rw [ev2_unit_zpow P k (fU P k i) 1 one_ne_zero _ (rho2_2_fU P k i) (n i), one_zpow]
    congr 1
    rw [show C (-2 * (n i : ℚ)) = C (n i : ℚ) * C (-2) by rw [← C_mul]; congr 1; ring]
    ring
  rw [Finset.prod_congr rfl fun i _ => hterm i]
  have hgen : ∀ (s : Finset (Fin k)) (g : Fin k → ℚ[X]),
      ∏ i ∈ s, ev2 P k 1 (g i) = ev2 P k 1 (∑ i ∈ s, g i) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [ev2_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ev2_mul, one_mul]
  exact hgen Finset.univ _

theorem rho2_2_unit_Un (P : Cfg) (k : ℕ) (n : Fin k → ℤ) :
    rho2 P k 2 (2 * (((gU P k)⁻¹ * ∏ i, fU P k i ^ n i : (BB P k)ˣ) : BB P k)) =
      mk2 P k 2 (C 2 * (1 + J2q P k * Lp2 k n)) := by
  have hg : rho2 P k 2 (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k) = ev2 P k 1 (C (-1 : ℚ)) := by
    have h := ev2_unit_zpow P k (gU P k) 1 one_ne_zero 1 (rho2_2_gU P k) (-1)
    rw [zpow_neg_one, one_zpow] at h
    rw [h]; congr 1; simp
  rw [map_mul, map_ofNat, Units.val_mul, map_mul, hg, rho2_2_prod_fU P k n, ev2_mul, one_mul]
  have h2 : (2 : EN2 P k 2) = ev2 P k 2 0 := by unfold ev2; simp [map_ofNat]
  rw [h2, ev2_mul, mul_one, zero_add]
  rfl

/-! ## EN2 P k 3 jets of x and y (for any e : ℕ) -/

theorem cop_t2 (P : Cfg) (k : ℕ) (L M : ℚ[X]) :
    IsCoprime (C 2 + C 2 * J2q P k * L + J2q P k ^ 2 * M) (J2q P k ^ 3) := by
  apply IsCoprime.pow_right
  refine ⟨C (1 / 2), -(L + C (1 / 2) * J2q P k * M), ?_⟩
  have h2 : C (1 / 2 : ℚ) * C (2 : ℚ) = 1 := by rw [← C_mul]; norm_num
  calc C (1 / 2) * (C 2 + C 2 * J2q P k * L + J2q P k ^ 2 * M) +
        -(L + C (1 / 2) * J2q P k * M) * J2q P k
      = (C (1 / 2) * C 2) * (1 + J2q P k * L) +
        C (1 / 2) * J2q P k ^ 2 * M - J2q P k * L - C (1 / 2) * J2q P k ^ 2 * M := by ring
    _ = 1 := by rw [h2]; ring

theorem jetx2 (P : Cfg) (k : ℕ) (e : ℕ) (u xb : BB P k) (L M : ℚ[X])
    (hu : rho2 P k 3 u = mk2 P k 3 (C 2 + C 2 * J2q P k * L + J2q P k ^ 2 * M))
    (heq : u * ((P.a : BB P k) + (P.d : BB P k) * xb) =
      ((u - 1) * (u - 2)) ^ 2 * (u ^ 2 + ((P.d : BB P k) * (e : BB P k)) * u + 1)) :
    rho2 P k 3 ((P.a : BB P k) + (P.d : BB P k) * xb) =
      mk2 P k 3 (J2q P k ^ 2 * (C (2 * (5 + 2 * (P.d : ℚ) * (e : ℚ))) * L ^ 2)) := by
  obtain ⟨Q, hQ⟩ := mk2_surj P k 3 (rho2 P k 3 ((P.a : BB P k) + (P.d : BB P k) * xb))
  have hcon := congrArg (rho2 P k 3) heq
  rw [map_mul, hQ, hu] at hcon
  set uq : ℚ[X] := C 2 + C 2 * J2q P k * L + J2q P k ^ 2 * M
  have hcon' : mk2 P k 3 (uq * Q) =
      mk2 P k 3 (((uq - 1) * (uq - 2)) ^ 2 * (uq ^ 2 + C ((P.d : ℚ) * (e : ℚ)) * uq + 1)) := by
    rw [map_mul, hcon]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_natCast, map_intCast,
      hu, uq]
  rw [mk2_eq_iff] at hcon'
  rw [hQ, mk2_eq_iff]
  set s : ℚ[X] := C 2 * L + J2q P k * M
  set c : ℚ[X] := C (5 + 2 * (P.d : ℚ) * (e : ℚ))
  set A : ℚ[X] := (C 4 * L * M + J2q P k * M ^ 2) + s ^ 2 * (C 2 * s + J2q P k * s ^ 2)
  set B : ℚ[X] := s * (C 4 + C ((P.d : ℚ) * (e : ℚ)) + J2q P k * s)
  have hid : ∃ R : ℚ[X],
      uq * Q - ((uq - 1) * (uq - 2)) ^ 2 * (uq ^ 2 + C ((P.d : ℚ) * (e : ℚ)) * uq + 1) =
      uq * (Q - J2q P k ^ 2 * (C (2 * (5 + 2 * (P.d : ℚ) * (e : ℚ))) * L ^ 2)) + J2q P k ^ 3 * R := by
    refine ⟨s * C 2 * c * L ^ 2 - (c * A + C 4 * L ^ 2 * B + J2q P k * A * B), ?_⟩
    simp only [uq, s, c, A, B, map_add, map_mul, map_ofNat]
    ring
  obtain ⟨R, hR⟩ := hid
  rw [hR] at hcon'
  have h2 := (dvd_add_left (dvd_mul_right _ _)).mp hcon'
  exact (cop_t2 P k L M).symm.dvd_of_dvd_mul_left h2

theorem jety2 (P : Cfg) (k : ℕ) (u yb : BB P k) (L M : ℚ[X])
    (hu : rho2 P k 3 u = mk2 P k 3 (C 2 + C 2 * J2q P k * L + J2q P k ^ 2 * M))
    (heq : u * ((P.b : BB P k) + (P.d : BB P k) * yb) = ((u - 1) * (u - 2)) ^ 3) :
    rho2 P k 3 ((P.b : BB P k) + (P.d : BB P k) * yb) = 0 := by
  obtain ⟨Q, hQ⟩ := mk2_surj P k 3 (rho2 P k 3 ((P.b : BB P k) + (P.d : BB P k) * yb))
  have hcon := congrArg (rho2 P k 3) heq
  rw [map_mul, hQ, hu] at hcon
  set uq : ℚ[X] := C 2 + C 2 * J2q P k * L + J2q P k ^ 2 * M
  have hcon' : mk2 P k 3 (uq * Q) = mk2 P k 3 (((uq - 1) * (uq - 2)) ^ 3) := by
    rw [map_mul, hcon]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, hu, uq]
  rw [mk2_eq_iff] at hcon'
  rw [hQ, mk2_eq_zero]
  set s : ℚ[X] := C 2 * L + J2q P k * M
  have hid : uq * Q - ((uq - 1) * (uq - 2)) ^ 3 =
      uq * Q + J2q P k ^ 3 * (-(s ^ 3 * (1 + J2q P k * s) ^ 3)) := by
    simp only [uq, s, map_ofNat]; ring
  rw [hid] at hcon'
  have h2 := (dvd_add_left (dvd_mul_right _ _)).mp hcon'
  exact (cop_t2 P k L M).symm.dvd_of_dvd_mul_left h2

end
end SCF

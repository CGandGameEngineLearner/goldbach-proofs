import Mathlib
import Conjectures.CenterManuscripts.QuinticFixedEquation.Units

/-! The jet maps rhoN : B -> Q[X]/(Jq^N) (P5/P6). Here X plays the role of T = 17 X. -/

open Polynomial

namespace QFE
noncomputable section

def Jq (k : ℕ) : ℚ[X] := C 10 + X ^ dd k

def rho0 : ℤ[X] →+* ℚ[X] := eval₂RingHom (Int.castRingHom ℚ[X]) (C (1 / 17) * X)

theorem rho0_TT : rho0 TT = X := by
  unfold rho0 TT
  rw [coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X, eq_intCast, Int.cast_ofNat, ← mul_assoc,
    ← map_ofNat C 17, ← C_mul]
  norm_num

theorem rho0_JJ (k : ℕ) : rho0 (JJ k) = Jq k := by
  rw [JJ, map_add, map_pow, rho0_TT, Jq]
  simp [rho0]
  exact (map_ofNat C 10).symm

theorem rho0_GG (k : ℕ) : rho0 (GG k) = C 2 + Jq k := by
  rw [GG_eq, map_add, rho0_JJ]
  simp [rho0]
  exact (map_ofNat C 2).symm

theorem rho0_FF (k i : ℕ) : rho0 (FF k i) = 1 + C 2 * X ^ (3 ^ i) * Jq k := by
  rw [FF, map_add, map_mul, map_mul, map_pow, rho0_TT, rho0_JJ]
  simp [rho0]
  left; exact (map_ofNat C 2).symm

theorem Jq_ne (k : ℕ) : Jq k ≠ 0 := by
  intro h
  have := congrArg (fun p : ℚ[X] => p.coeff 0) h
  have hd := dd_pos k
  simp [Jq, coeff_X_pow, hd.ne] at this

theorem Jq_degree (k : ℕ) : (Jq k).degree = dd k := by
  unfold Jq
  rw [degree_add_eq_right_of_degree_lt] <;> rw [degree_X_pow]
  rw [degree_C (by norm_num)]
  exact_mod_cast dd_pos k

abbrev EN (k N : ℕ) := ℚ[X] ⧸ Ideal.span {Jq k ^ N}

abbrev mkN (k N : ℕ) : ℚ[X] →+* EN k N := Ideal.Quotient.mk _

theorem mkN_eq_zero (k N : ℕ) (p : ℚ[X]) : mkN k N p = 0 ↔ Jq k ^ N ∣ p := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem mkN_J_pow (k N : ℕ) : mkN k N (Jq k) ^ N = 0 := by
  rw [← map_pow, mkN_eq_zero]

theorem coprime_unit (k N : ℕ) (a : ℚ[X]) (h : IsCoprime a (Jq k)) : IsUnit (mkN k N a) := by
  obtain ⟨x, y, hxy⟩ := h.pow_right (n := N)
  refine IsUnit.of_mul_eq_one (mkN k N x) ?_
  rw [← map_mul, show a * x = 1 - y * Jq k ^ N by linear_combination hxy, map_sub, map_one,
    map_mul, map_pow, mkN_J_pow, mul_zero, sub_zero]

theorem cop_G (k : ℕ) : IsCoprime (C 2 + Jq k) (Jq k) :=
  ⟨C (1 / 2), -C (1 / 2), by rw [← sub_eq_zero]; ring_nf; rw [← C_mul]; norm_num⟩

theorem cop_F (k i : ℕ) : IsCoprime (1 + C 2 * X ^ (3 ^ i) * Jq k) (Jq k) :=
  ⟨1, -(C 2 * X ^ (3 ^ i)), by ring⟩

theorem rho_FA_unit (k N : ℕ) : IsUnit (mkN k N (rho0 (FA k))) := by
  rw [show FA k = GG k * ∏ i : Fin k, FF k (i : ℕ) from rfl, map_mul, map_mul, map_prod, map_prod]
  refine (coprime_unit k N _ (by rw [rho0_GG]; exact cop_G k)).mul ?_
  exact IsUnit.prod_univ_iff.mpr (fun i => coprime_unit k N _ (by rw [rho0_FF]; exact cop_F k i))

def rhoN (k N : ℕ) : BB k →+* EN k N :=
  IsLocalization.Away.lift (FA k) (g := (mkN k N).comp rho0) (rho_FA_unit k N)

theorem rhoN_alg (k N : ℕ) (a : ℤ[X]) :
    rhoN k N (algebraMap ℤ[X] (BB k) a) = mkN k N (rho0 a) := by
  unfold rhoN; rw [IsLocalization.Away.lift_eq]; rfl

theorem rhoN_gU (k N : ℕ) : rhoN k N (gU k) = mkN k N (C 2 + Jq k) := by
  rw [gU_val, rhoN_alg, rho0_GG]

theorem rhoN_fU (k N : ℕ) (i : Fin k) :
    rhoN k N (fU k i) = mkN k N (1 + C 2 * X ^ (3 ^ (i : ℕ)) * Jq k) := by
  rw [fU_val, rhoN_alg, rho0_FF]

theorem rhoN_X (k N : ℕ) : rhoN k N (algebraMap ℤ[X] (BB k) X) = mkN k N (C (1 / 17) * X) := by
  rw [rhoN_alg]; simp [rho0]

/-! digit uniqueness -/

theorem digit0 (k : ℕ) (c q : ℚ[X]) (hc : c.degree < (Jq k).degree) (h : Jq k ∣ c + Jq k * q) :
    c = 0 :=
  eq_zero_of_dvd_of_degree_lt ((dvd_add_left (dvd_mul_right _ q)).mp h) hc

theorem digits2 (k : ℕ) (c0 c1 : ℚ[X]) (h0 : c0.degree < (Jq k).degree)
    (h1 : c1.degree < (Jq k).degree) (h : mkN k 2 (c0 + Jq k * c1) = 0) : c0 = 0 ∧ c1 = 0 := by
  rw [mkN_eq_zero] at h
  have e0 : c0 = 0 := digit0 k c0 c1 h0 (dvd_trans (dvd_pow_self _ two_ne_zero) h)
  subst e0
  rw [zero_add, pow_two] at h
  have h' := (mul_dvd_mul_iff_left (Jq_ne k)).mp h
  exact ⟨rfl, eq_zero_of_dvd_of_degree_lt h' h1⟩

theorem digits3 (k : ℕ) (c0 c1 c2 : ℚ[X]) (h0 : c0.degree < (Jq k).degree)
    (h1 : c1.degree < (Jq k).degree) (h2 : c2.degree < (Jq k).degree)
    (h : mkN k 3 (c0 + Jq k * c1 + Jq k ^ 2 * c2) = 0) : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  rw [mkN_eq_zero] at h
  have e' : c0 + Jq k * (c1 + Jq k * c2) = c0 + Jq k * c1 + Jq k ^ 2 * c2 := by ring
  have e0 : c0 = 0 := digit0 k c0 (c1 + Jq k * c2) h0
    (dvd_trans (dvd_pow_self _ three_ne_zero) (e' ▸ h))
  subst e0
  have h' : Jq k ^ 2 ∣ c1 + Jq k * c2 := by
    rw [show Jq k ^ 3 = Jq k * Jq k ^ 2 by ring, show 0 + Jq k * c1 + Jq k ^ 2 * c2 =
      Jq k * (c1 + Jq k * c2) by ring] at h
    exact (mul_dvd_mul_iff_left (Jq_ne k)).mp h
  have e1 : c1 = 0 := digit0 k c1 c2 h1 (dvd_trans (dvd_pow_self _ two_ne_zero) h')
  subst e1
  rw [zero_add, pow_two] at h'
  exact ⟨rfl, rfl, eq_zero_of_dvd_of_degree_lt ((mul_dvd_mul_iff_left (Jq_ne k)).mp h') h2⟩

theorem deg_lt_of_natDeg (k : ℕ) (c : ℚ[X]) (h : c.natDegree < dd k) :
    c.degree < (Jq k).degree := by
  rw [Jq_degree]
  exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)

end
end QFE

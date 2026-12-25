import Mathlib
import Conjectures.CenterManuscripts.QuinticCompleteFamily.Units

/-! Jet maps B -> Q[X]/(P^N) for the two branches P = Jl = 1 + 2 X^d and P = Jq = 1 + X^d.
Here X plays the role of T = 17 X. -/

open Polynomial

namespace QCF
noncomputable section

def Jq (k : ℕ) : ℚ[X] := 1 + X ^ dd k

def Jl (k : ℕ) : ℚ[X] := 1 + C 2 * X ^ dd k

def rho0 : ℤ[X] →+* ℚ[X] := eval₂RingHom (Int.castRingHom ℚ[X]) (C (1 / 17) * X)

theorem rho0_TT : rho0 TT = X := by
  unfold rho0 TT
  rw [coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X, eq_intCast, Int.cast_ofNat, ← mul_assoc,
    ← map_ofNat C 17, ← C_mul]
  norm_num

theorem rho0_C (a : ℤ) : rho0 (C a) = C (a : ℚ) := by simp [rho0]

theorem rho0_ZZ (k : ℕ) : rho0 (ZZ k) = X ^ dd k := by rw [ZZ, map_pow, rho0_TT]

theorem rho0_JJ (k : ℕ) : rho0 (JJ k) = Jq k := by rw [JJ, map_add, map_one, rho0_ZZ, Jq]

theorem rho0_JL (k : ℕ) : rho0 (JL k) = Jl k := by
  rw [JL, map_add, map_one, map_mul, rho0_ZZ, Jl, rho0_C]; simp

theorem rho0_GG (k : ℕ) : rho0 (GG k) = C 10 * Jq k ^ 3 - C 9 * Jq k ^ 2 + C 2 := by
  rw [GG_eq]; simp only [map_sub, map_add, map_mul, map_pow, rho0_JJ, rho0_C]; simp

theorem rho0_FF (k i : ℕ) : rho0 (FF k i) = 1 + C 3 * X ^ (3 ^ i) * Jl k * Jq k ^ 3 := by
  rw [FF]; simp only [map_add, map_one, map_mul, map_pow, rho0_TT, rho0_JL, rho0_JJ, rho0_C]; simp

theorem Jq_degree (k : ℕ) : (Jq k).degree = dd k := by
  unfold Jq
  rw [add_comm, degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  rw [degree_one]; exact_mod_cast dd_pos k

theorem Jl_degree (k : ℕ) : (Jl k).degree = dd k := by
  unfold Jl
  rw [add_comm, degree_add_eq_left_of_degree_lt] <;> rw [degree_C_mul_X_pow _ (by norm_num)]
  rw [degree_one]; exact_mod_cast dd_pos k

theorem Jq_ne (k : ℕ) : Jq k ≠ 0 := by
  intro h; have := Jq_degree k; rw [h, degree_zero] at this; exact WithBot.bot_ne_coe this

theorem Jl_ne (k : ℕ) : Jl k ≠ 0 := by
  intro h; have := Jl_degree k; rw [h, degree_zero] at this; exact WithBot.bot_ne_coe this

theorem Jl_eq (k : ℕ) : Jl k = C 2 * Jq k - 1 := by
  simp only [Jl, Jq, map_ofNat]; ring

/-! generic quotients -/

abbrev EN (P : ℚ[X]) (N : ℕ) := ℚ[X] ⧸ Ideal.span {P ^ N}

abbrev mkN (P : ℚ[X]) (N : ℕ) : ℚ[X] →+* EN P N := Ideal.Quotient.mk _

theorem mkN_eq_zero (P : ℚ[X]) (N : ℕ) (p : ℚ[X]) : mkN P N p = 0 ↔ P ^ N ∣ p := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem mkN_eq_iff (P : ℚ[X]) (N : ℕ) (a b : ℚ[X]) : mkN P N a = mkN P N b ↔ P ^ N ∣ a - b := by
  rw [← sub_eq_zero, ← map_sub, mkN_eq_zero]

theorem mkN_P_pow (P : ℚ[X]) (N : ℕ) : mkN P N P ^ N = 0 := by
  rw [← map_pow, mkN_eq_zero]

theorem mkN_surj (P : ℚ[X]) (N : ℕ) (z : EN P N) : ∃ p, z = mkN P N p := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨p, hp.symm⟩

theorem coprime_unit (P : ℚ[X]) (N : ℕ) (a : ℚ[X]) (h : IsCoprime a P) : IsUnit (mkN P N a) := by
  obtain ⟨x, y, hxy⟩ := h.pow_right (n := N)
  refine IsUnit.of_mul_eq_one (mkN P N x) ?_
  rw [← map_mul, show a * x = 1 - y * P ^ N by linear_combination hxy, map_sub, map_one,
    map_mul, (mkN_eq_zero P N (P ^ N)).mpr dvd_rfl, mul_zero, sub_zero]

theorem cop_G_q (k : ℕ) : IsCoprime (rho0 (GG k)) (Jq k) := by
  rw [rho0_GG]
  refine ⟨C (1 / 2), -(C (1 / 2) * Jq k * (C 10 * Jq k - C 9)), ?_⟩
  have : (C (1 / 2) * C 2 : ℚ[X]) = 1 := by rw [← C_mul]; norm_num
  linear_combination this

theorem cop_G_l (k : ℕ) : IsCoprime (rho0 (GG k)) (Jl k) := by
  rw [rho0_GG]
  refine ⟨1, -(C 5 * Jq k ^ 2 - C 2 * Jq k - 1), ?_⟩
  rw [Jl_eq]
  simp only [map_ofNat]; ring

theorem cop_F_l (k i : ℕ) : IsCoprime (rho0 (FF k i)) (Jl k) := by
  rw [rho0_FF]; exact ⟨1, -(C 3 * X ^ (3 ^ i) * Jq k ^ 3), by ring⟩

theorem cop_F_q (k i : ℕ) : IsCoprime (rho0 (FF k i)) (Jq k) := by
  rw [rho0_FF]; exact ⟨1, -(C 3 * X ^ (3 ^ i) * Jl k * Jq k ^ 2), by ring⟩

theorem cop_FA (k : ℕ) (P : ℚ[X]) (hG : IsCoprime (rho0 (GG k)) P)
    (hF : ∀ i : ℕ, IsCoprime (rho0 (FF k i)) P) : IsCoprime (rho0 (FA k)) P := by
  rw [show FA k = GG k * ∏ i : Fin k, FF k (i : ℕ) from rfl, map_mul, map_prod]
  exact hG.mul_left (IsCoprime.prod_left (fun i _ => hF i))

theorem cop_FA_l (k : ℕ) : IsCoprime (rho0 (FA k)) (Jl k) := cop_FA k _ (cop_G_l k) (cop_F_l k)

theorem cop_FA_q (k : ℕ) : IsCoprime (rho0 (FA k)) (Jq k) := cop_FA k _ (cop_G_q k) (cop_F_q k)

/-- the jet map at a branch P -/
def rhoP (k : ℕ) (P : ℚ[X]) (hP : IsCoprime (rho0 (FA k)) P) (N : ℕ) : BB k →+* EN P N :=
  IsLocalization.Away.lift (FA k) (g := (mkN P N).comp rho0) (coprime_unit P N _ hP)

theorem rhoP_alg (k : ℕ) (P : ℚ[X]) (hP : IsCoprime (rho0 (FA k)) P) (N : ℕ) (a : ℤ[X]) :
    rhoP k P hP N (algebraMap ℤ[X] (BB k) a) = mkN P N (rho0 a) := by
  unfold rhoP; rw [IsLocalization.Away.lift_eq]; rfl

abbrev rL (k N : ℕ) : BB k →+* EN (Jl k) N := rhoP k (Jl k) (cop_FA_l k) N

abbrev rJ (k N : ℕ) : BB k →+* EN (Jq k) N := rhoP k (Jq k) (cop_FA_q k) N

/-! digit uniqueness -/

theorem digit0 (P c q : ℚ[X]) (hc : c.degree < P.degree) (h : P ∣ c + P * q) : c = 0 :=
  eq_zero_of_dvd_of_degree_lt ((dvd_add_left (dvd_mul_right _ q)).mp h) hc

theorem digits2 (P c0 c1 : ℚ[X]) (hP : P ≠ 0) (h0 : c0.degree < P.degree)
    (h1 : c1.degree < P.degree) (h : mkN P 2 (c0 + P * c1) = 0) : c0 = 0 ∧ c1 = 0 := by
  rw [mkN_eq_zero] at h
  have e0 : c0 = 0 := digit0 P c0 c1 h0 (dvd_trans (dvd_pow_self _ two_ne_zero) h)
  subst e0
  rw [zero_add, pow_two] at h
  have h' := (mul_dvd_mul_iff_left hP).mp h
  exact ⟨rfl, eq_zero_of_dvd_of_degree_lt h' h1⟩

theorem digits3 (P c0 c1 c2 : ℚ[X]) (hP : P ≠ 0) (h0 : c0.degree < P.degree)
    (h1 : c1.degree < P.degree) (h2 : c2.degree < P.degree)
    (h : mkN P 3 (c0 + P * c1 + P ^ 2 * c2) = 0) : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  rw [mkN_eq_zero] at h
  have e' : c0 + P * (c1 + P * c2) = c0 + P * c1 + P ^ 2 * c2 := by ring
  have e0 : c0 = 0 := digit0 P c0 (c1 + P * c2) h0
    (dvd_trans (dvd_pow_self _ three_ne_zero) (e' ▸ h))
  subst e0
  have h' : P ^ 2 ∣ c1 + P * c2 := by
    rw [show P ^ 3 = P * P ^ 2 by ring, show 0 + P * c1 + P ^ 2 * c2 =
      P * (c1 + P * c2) by ring] at h
    exact (mul_dvd_mul_iff_left hP).mp h
  have e1 : c1 = 0 := digit0 P c1 c2 h1 (dvd_trans (dvd_pow_self _ two_ne_zero) h')
  subst e1
  rw [zero_add, pow_two] at h'
  exact ⟨rfl, rfl, eq_zero_of_dvd_of_degree_lt ((mul_dvd_mul_iff_left hP).mp h') h2⟩

theorem deg_lt (P c : ℚ[X]) (k : ℕ) (hP : P.degree = dd k) (h : c.natDegree < dd k) :
    c.degree < P.degree := by
  rw [hP]
  exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)

/-- unique representation c0 + P^2 c2 with constant c0 -/
theorem rep_unique (P : ℚ[X]) (k : ℕ) (hP : P.degree = dd k) (g g' : ℚ) (v v' : ℚ[X])
    (hv : v.natDegree < dd k) (hv' : v'.natDegree < dd k)
    (h : mkN P 3 (C g + P ^ 2 * v) = mkN P 3 (C g' + P ^ 2 * v')) : g = g' ∧ v = v' := by
  have hP0 : P ≠ 0 := by intro h0; rw [h0, degree_zero] at hP; exact WithBot.bot_ne_coe hP
  rw [mkN_eq_iff] at h
  have e : mkN P 3 (C (g - g') + P * 0 + P ^ 2 * (v - v')) = 0 := by
    rw [mkN_eq_zero]; convert h using 1; rw [C_sub]; ring
  have hd0 : (C (g - g')).degree < P.degree := deg_lt P _ k hP (by rw [natDegree_C]; exact dd_pos k)
  have hd1 : (0 : ℚ[X]).degree < P.degree := deg_lt P _ k hP (by rw [natDegree_zero]; exact dd_pos k)
  have hd2 : (v - v').degree < P.degree :=
    deg_lt P _ k hP (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hv hv'))
  obtain ⟨a, -, b⟩ := digits3 P _ _ _ hP0 hd0 hd1 hd2 e
  rw [C_eq_zero, sub_eq_zero] at a
  rw [sub_eq_zero] at b
  exact ⟨a, b⟩

end
end QCF

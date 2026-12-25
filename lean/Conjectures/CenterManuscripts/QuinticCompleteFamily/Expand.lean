import Mathlib
import Conjectures.CenterManuscripts.QuinticCompleteFamily.Jets

/-! First order expansions at the branch Jl, values at the branch Jq, reductions mod 17. -/

open Polynomial

namespace QCF
noncomputable section

/-- the E2 value c (1 + P Q) -/
def ev (P : ℚ[X]) (c : ℚ) (Q : ℚ[X]) : EN P 2 := mkN P 2 (C c * (1 + P * Q))

theorem ev_mul (P : ℚ[X]) (a b : ℚ) (Q R : ℚ[X]) : ev P a Q * ev P b R = ev P (a * b) (Q + R) := by
  unfold ev
  rw [← map_mul, mkN_eq_iff]
  exact ⟨C a * C b * Q * R, by simp only [C_mul]; ring⟩

theorem ev_prod (P : ℚ[X]) {ι : Type} (s : Finset ι) (a : ι → ℚ) (Q : ι → ℚ[X]) :
    ∏ i ∈ s, ev P (a i) (Q i) = ev P (∏ i ∈ s, a i) (∑ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, ih, ev_mul, Finset.prod_insert hj, Finset.sum_insert hj]

theorem ev_zpow (P : ℚ[X]) (e : (EN P 2)ˣ) (c : ℚ) (hc : c ≠ 0) (Q : ℚ[X])
    (he : (e : EN P 2) = ev P c Q) (n : ℤ) :
    ((e ^ n : (EN P 2)ˣ) : EN P 2) = ev P (c ^ n) (C (n : ℚ) * Q) := by
  induction n using Int.induction_on with
  | zero => simp [ev]
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih, he, ev_mul, zpow_add_one₀ hc]
    congr 1
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast, map_add, map_one]
    ring
  | pred i ih =>
    have h1 : ((e ^ (-(i:ℤ) - 1) : (EN P 2)ˣ) : EN P 2) * e =
        ((e ^ (-(i:ℤ)) : (EN P 2)ˣ) : EN P 2) := by
      rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel]
    have h2 : ev P (c ^ (-(i:ℤ) - 1)) (C (((-(i:ℤ) - 1 : ℤ)) : ℚ) * Q) * e =
        ((e ^ (-(i:ℤ)) : (EN P 2)ˣ) : EN P 2) := by
      rw [ih, he, ev_mul, ← zpow_add_one₀ hc, sub_add_cancel]
      congr 1
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_natCast, map_sub, map_neg,
        map_one]
      ring
    exact (Units.mul_left_inj e).mp (h1.trans h2.symm)

/-- the first order coefficient at Jl of s 2^a G^kk prod F_i^(n_i) -/
def Lq (k : ℕ) (kk : ℤ) (n : Fin k → ℤ) : ℚ[X] :=
  C (-(3 / 4) * (kk : ℚ)) + ∑ i : Fin k, C (3 / 8 * (n i : ℚ)) * X ^ (3 ^ (i : ℕ))

theorem unit_val (k : ℕ) {E : Type} [CommRing E] (f : BB k →+* E) (v : (BB k)ˣ) :
    f (v : BB k) = ((Units.map (f : BB k →* E) v : Eˣ) : E) := rfl

theorem rL_gU (k : ℕ) : rL k 2 (gU k) = ev (Jl k) 1 (C (-(3 / 4))) := by
  rw [gU_val, rhoP_alg, rho0_GG, ev, mkN_eq_iff]
  refine ⟨C (3 / 2) + C (5 / 4) * Jl k, ?_⟩
  apply Polynomial.funext; intro t
  simp [Jq, Jl]; ring

theorem rL_fU (k : ℕ) (i : Fin k) :
    rL k 2 (fU k i) = ev (Jl k) 1 (C (3 / 8) * X ^ (3 ^ (i : ℕ))) := by
  rw [fU_val, rhoP_alg, rho0_FF, ev, mkN_eq_iff]
  refine ⟨C (3 / 2) * X ^ (3 ^ (i : ℕ)) * (Jq k ^ 2 + C (1 / 2) * Jq k + C (1 / 4)), ?_⟩
  apply Polynomial.funext; intro t
  simp [Jq, Jl]; ring

theorem rL_unit (k : ℕ) (s : ℤ) (a : ℕ) (kk : ℤ) (n : Fin k → ℤ) :
    rL k 2 ((s : BB k) * 2 ^ a * ((gU k ^ kk * ∏ i, fU k i ^ n i : (BB k)ˣ) : BB k)) =
      ev (Jl k) ((s : ℚ) * 2 ^ a) (Lq k kk n) := by
  have hg : ((Units.map (rL k 2 : BB k →* EN (Jl k) 2) (gU k) : (EN (Jl k) 2)ˣ) : EN (Jl k) 2) =
      ev (Jl k) 1 (C (-(3 / 4))) := by rw [← unit_val, rL_gU]
  have hf : ∀ i : Fin k, ((Units.map (rL k 2 : BB k →* EN (Jl k) 2) (fU k i) :
      (EN (Jl k) 2)ˣ) : EN (Jl k) 2) = ev (Jl k) 1 (C (3 / 8) * X ^ (3 ^ (i : ℕ))) := by
    intro i; rw [← unit_val, rL_fU]
  have hs : rL k 2 ((s : BB k) * 2 ^ a) = ev (Jl k) ((s : ℚ) * 2 ^ a) 0 := by
    simp [ev]
    rw [map_ofNat (rL k 2) 2, map_ofNat C 2, map_ofNat (mkN (Jl k) 2) 2]
  rw [map_mul, hs, unit_val]
  simp only [map_mul, map_zpow, map_prod, Units.val_mul, Units.coe_prod]
  rw [ev_zpow _ _ 1 one_ne_zero _ hg,
    Finset.prod_congr rfl (fun i _ => ev_zpow _ _ 1 one_ne_zero _ (hf i) (n i)), ev_prod,
    ev_mul, ev_mul]
  congr 1
  · simp
  · rw [Lq, zero_add]
    congr 1
    · rw [← C_mul]; congr 1; ring
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← mul_assoc, ← C_mul, mul_comm ((n i : ℤ) : ℚ)]

theorem Lq_coeff0 (k : ℕ) (kk : ℤ) (n : Fin k → ℤ) :
    (Lq k kk n).coeff 0 = -(3 / 4) * (kk : ℚ) := by
  rw [Lq, coeff_add, coeff_C_zero, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_zero (fun i _ => by
    rw [ite_eq_right_iff.mpr (fun h => absurd h (pow_pos (by norm_num : (0:ℕ) < 3) _).ne), mul_zero])]
  ring

theorem pow3_lt (k : ℕ) (i : Fin k) : 2 * 3 ^ (i : ℕ) < dd k := by
  have h1 := Nat.pow_lt_pow_right (by norm_num : 1 < 3) i.isLt
  have h2 : 3 ^ (i : ℕ) * 3 ≤ 3 ^ k := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) i.isLt
  unfold dd; omega

theorem Lq_natDeg (k : ℕ) (kk : ℤ) (n : Fin k → ℤ) : (Lq k kk n).natDegree < dd k := by
  rw [Lq]
  refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
  · rw [natDegree_C]; exact dd_pos k
  · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := 3 ^ k) ?_) ?_
    · intro i _
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_X_pow]
      exact (Nat.pow_lt_pow_right (by norm_num : 1 < 3) i.isLt).le
    · unfold dd; omega

/-! values at the branch Jq -/

theorem rJ_fU (k N : ℕ) (hN : N ≤ 3) (i : Fin k) : rJ k N (fU k i) = 1 := by
  rw [fU_val, rhoP_alg, rho0_FF, ← map_one (mkN (Jq k) N), mkN_eq_iff]
  have e : Jq k ^ 3 = Jq k ^ N * Jq k ^ (3 - N) := by rw [← pow_add, Nat.add_sub_cancel' hN]
  exact ⟨C 3 * X ^ (3 ^ (i : ℕ)) * Jl k * Jq k ^ (3 - N), by rw [e]; ring⟩

theorem rJ_gU (k N : ℕ) (hN : N ≤ 3) : rJ k N (gU k) = mkN (Jq k) N (C 2 - C 9 * Jq k ^ 2) := by
  rw [gU_val, rhoP_alg, rho0_GG, mkN_eq_iff]
  have e : Jq k ^ 3 = Jq k ^ N * Jq k ^ (3 - N) := by rw [← pow_add, Nat.add_sub_cancel' hN]
  exact ⟨C 10 * Jq k ^ (3 - N), by rw [e]; ring⟩

theorem rJ_unit (k N : ℕ) (hN : N ≤ 3) (s : ℤ) (a : ℕ) (kk : ℤ) (n : Fin k → ℤ) :
    rJ k N ((s : BB k) * 2 ^ a * ((gU k ^ kk * ∏ i, fU k i ^ n i : (BB k)ˣ) : BB k)) =
      (s : EN (Jq k) N) * 2 ^ a *
        ((Units.map (rJ k N : BB k →* EN (Jq k) N) (gU k) ^ kk : (EN (Jq k) N)ˣ) : EN (Jq k) N) := by
  rw [map_mul, unit_val]
  simp only [map_mul, map_zpow, map_prod, Units.val_mul, Units.coe_prod, map_intCast, map_pow,
    map_ofNat]
  have h1 : ∀ i : Fin k, Units.map (rJ k N : BB k →* EN (Jq k) N) (fU k i) = 1 := by
    intro i; ext; rw [← unit_val, rJ_fU k N hN, Units.val_one]
  simp only [h1, one_zpow, Finset.prod_const_one, Units.val_one, mul_one]

/-! reductions mod 17 -/

instance fact17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩

def red (k : ℕ) : BB k →+* RatFunc (ZMod 17) := CuspReduction.reduce (FA k) 17 (FA_prim k)

theorem red_alg (k : ℕ) (p : ℤ[X]) :
    red k (algebraMap ℤ[X] (BB k) p) =
      algebraMap (ZMod 17)[X] (RatFunc (ZMod 17)) (p.map (algebraMap ℤ (ZMod 17))) := by
  unfold red CuspReduction.reduce
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem TT_map : TT.map (algebraMap ℤ (ZMod 17)) = 0 := by
  rw [TT, Polynomial.map_mul, map_C, map_X]
  have : (algebraMap ℤ (ZMod 17)) 17 = 0 := rfl
  rw [this, C_0, zero_mul]

theorem ZZ_map (k : ℕ) : (ZZ k).map (algebraMap ℤ (ZMod 17)) = 0 := by
  rw [ZZ, Polynomial.map_pow, TT_map, zero_pow (dd_pos k).ne']

theorem red_gU (k : ℕ) : red k (gU k) = 3 := by
  rw [gU_val, red_alg, GG]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, ZZ_map, map_C]
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [show (algebraMap ℤ (ZMod 17)) 3 = 3 from rfl, map_ofNat C 3]
  exact map_ofNat _ 3

theorem red_fU (k : ℕ) (i : Fin k) : red k (fU k i) = 1 := by
  rw [fU_val, red_alg, FF, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_pow, TT_map, zero_pow (by positivity), mul_zero, zero_mul,
    zero_mul, add_zero, Polynomial.map_one, map_one]

theorem red_unit (k : ℕ) (s : ℤ) (a : ℕ) (kk : ℤ) (n : Fin k → ℤ) :
    red k ((s : BB k) * 2 ^ a * ((gU k ^ kk * ∏ i, fU k i ^ n i : (BB k)ˣ) : BB k)) =
      algebraMap (ZMod 17) (RatFunc (ZMod 17)) ((s : ZMod 17) * 2 ^ a * 3 ^ kk) := by
  rw [map_mul, unit_val k (red k) (gU k ^ kk * ∏ i, fU k i ^ n i)]
  simp only [map_mul, map_zpow, map_prod, Units.val_mul, Units.coe_prod, Units.val_zpow_eq_zpow_val,
    Units.coe_map, MonoidHom.coe_ofClass]
  simp only [red_gU, red_fU, one_zpow, Finset.prod_const_one, mul_one, map_intCast, map_pow,
    map_ofNat, map_zpow₀]

theorem red_three (k : ℕ) (u : BB k) (h : (17 : BB k) ∣ u - 3) : red k u = 3 := by
  obtain ⟨w, hw⟩ := h
  have e := congrArg (red k) hw
  rw [map_sub, map_mul, map_ofNat, map_ofNat] at e
  have z : (17 : RatFunc (ZMod 17)) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 17) (RatFunc (ZMod 17))) 17]
    rw [show (OfNat.ofNat 17 : ZMod 17) = 0 from rfl, map_zero]
  rw [z, zero_mul, sub_eq_zero] at e
  exact e

theorem cong17 (k : ℕ) (s : ℤ) (a : ℕ) (kk : ℤ) (n : Fin k → ℤ)
    (h : (17 : BB k) ∣ (s : BB k) * 2 ^ a * ((gU k ^ kk * ∏ i, fU k i ^ n i : (BB k)ˣ) : BB k) - 3) :
    (s : ZMod 17) * 2 ^ a * 3 ^ kk = 3 := by
  have e := red_three k _ h
  rw [red_unit] at e
  apply (algebraMap (ZMod 17) (RatFunc (ZMod 17))).injective
  rw [e, map_ofNat]

end
end QCF

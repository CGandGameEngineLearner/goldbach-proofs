import Mathlib
import Conjectures.CenterManuscripts.QuinticFixedEquation.Jets

/-! First order expansions in E2 = Q[X]/(J^2) of the units of B, and their reductions mod 17. -/

open Polynomial

namespace QFE
noncomputable section

/-- the E2 value c (1 + J P) -/
def ev (k : ℕ) (c : ℚ) (P : ℚ[X]) : EN k 2 := mkN k 2 (C c * (1 + Jq k * P))

theorem mkN_eq_iff (k N : ℕ) (a b : ℚ[X]) : mkN k N a = mkN k N b ↔ Jq k ^ N ∣ a - b := by
  rw [← sub_eq_zero, ← map_sub, mkN_eq_zero]

theorem ev_mul (k : ℕ) (a b : ℚ) (P Q : ℚ[X]) : ev k a P * ev k b Q = ev k (a * b) (P + Q) := by
  unfold ev
  rw [← map_mul, mkN_eq_iff]
  exact ⟨C a * C b * P * Q, by simp only [C_mul]; ring⟩

theorem ev_prod (k : ℕ) {ι : Type} (s : Finset ι) (a : ι → ℚ) (P : ι → ℚ[X]) :
    ∏ i ∈ s, ev k (a i) (P i) = ev k (∏ i ∈ s, a i) (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, ih, ev_mul, Finset.prod_insert hj, Finset.sum_insert hj]

theorem ev_zpow (k : ℕ) (e : (EN k 2)ˣ) (c : ℚ) (hc : c ≠ 0) (P : ℚ[X])
    (he : (e : EN k 2) = ev k c P) (n : ℤ) :
    ((e ^ n : (EN k 2)ˣ) : EN k 2) = ev k (c ^ n) (C (n : ℚ) * P) := by
  induction n using Int.induction_on with
  | zero => simp [ev]
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih, he, ev_mul, zpow_add_one₀ hc]
    congr 1
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast, map_add, map_one]
    ring
  | pred i ih =>
    have h1 : ((e ^ (-(i:ℤ) - 1) : (EN k 2)ˣ) : EN k 2) * e =
        ((e ^ (-(i:ℤ)) : (EN k 2)ˣ) : EN k 2) := by
      rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel]
    have h2 : ev k (c ^ (-(i:ℤ) - 1)) (C (((-(i:ℤ) - 1 : ℤ)) : ℚ) * P) * e =
        ((e ^ (-(i:ℤ)) : (EN k 2)ˣ) : EN k 2) := by
      rw [ih, he, ev_mul, ← zpow_add_one₀ hc, sub_add_cancel]
      congr 1
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_natCast, map_sub, map_neg,
        map_one]
      ring
    exact (Units.mul_left_inj e).mp (h1.trans h2.symm)

/-- the first order coefficient of a unit -/
def Lp (k : ℕ) (kk : ℤ) (n : Fin k → ℤ) : ℚ[X] :=
  C ((kk : ℚ) / 2) + ∑ i : Fin k, C (2 * (n i : ℚ)) * X ^ (3 ^ (i : ℕ))

theorem rhoN_unit_val (k N : ℕ) (v : (BB k)ˣ) :
    rhoN k N (v : BB k) = ((Units.map (rhoN k N : BB k →* EN k N) v : (EN k N)ˣ) : EN k N) := rfl

theorem rho2_unit (k : ℕ) (s : ℤ) (a : ℕ) (kk : ℤ) (n : Fin k → ℤ) :
    rhoN k 2 ((s : BB k) * 2 ^ a * ((gU k ^ kk * ∏ i, fU k i ^ n i : (BB k)ˣ) : BB k)) =
      ev k ((s : ℚ) * 2 ^ a * 2 ^ kk) (Lp k kk n) := by
  have hg : ((Units.map (rhoN k 2 : BB k →* EN k 2) (gU k) : (EN k 2)ˣ) : EN k 2) =
      ev k 2 (C (1 / 2)) := by
    rw [← rhoN_unit_val, rhoN_gU, ev]
    congr 1
    rw [mul_add, mul_one, mul_left_comm, ← C_mul]
    norm_num
  have hf : ∀ i : Fin k, ((Units.map (rhoN k 2 : BB k →* EN k 2) (fU k i) : (EN k 2)ˣ) : EN k 2) =
      ev k 1 (C 2 * X ^ (3 ^ (i : ℕ))) := by
    intro i
    rw [← rhoN_unit_val, rhoN_fU, ev]
    congr 1
    rw [C_1]; ring
  have hs : rhoN k 2 ((s : BB k) * 2 ^ a) = ev k ((s : ℚ) * 2 ^ a) 0 := by
    simp [ev]
    rw [map_ofNat (rhoN k 2) 2, map_ofNat C 2, map_ofNat (mkN k 2) 2]
  rw [map_mul, hs, rhoN_unit_val]
  simp only [map_mul, map_zpow, map_prod, Units.val_mul, Units.coe_prod]
  rw [ev_zpow k _ 2 two_ne_zero _ hg,
    Finset.prod_congr rfl (fun i _ => ev_zpow k _ 1 one_ne_zero _ (hf i) (n i)), ev_prod,
    ev_mul, ev_mul]
  congr 1
  · simp
  · rw [Lp, zero_add]
    congr 1
    · rw [← C_mul]; congr 1; ring
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← mul_assoc, ← C_mul, mul_comm ((n i : ℤ) : ℚ) 2]

theorem Lp_coeff0 (k : ℕ) (kk : ℤ) (n : Fin k → ℤ) : (Lp k kk n).coeff 0 = (kk : ℚ) / 2 := by
  rw [Lp, coeff_add, coeff_C_zero, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_zero (fun i _ => by
    rw [ite_eq_right_iff.mpr (fun h => absurd h (pow_pos (by norm_num : (0:ℕ) < 3) _).ne), mul_zero])]
  ring

theorem Lp_natDeg (k : ℕ) (kk : ℤ) (n : Fin k → ℤ) : (Lp k kk n).natDegree < dd k := by
  rw [Lp]
  refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
  · rw [natDegree_C]; exact dd_pos k
  · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := 3 ^ k - 1) ?_) ?_
    · intro i _
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_X_pow]
      have h1 := Nat.pow_lt_pow_right (by norm_num : 1 < 3) i.isLt
      omega
    · unfold dd; have := Nat.one_le_pow k 3 (by norm_num); omega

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

theorem red_gU (k : ℕ) : red k (gU k) = 12 := by
  rw [gU_val, red_alg, GG, Polynomial.map_add, Polynomial.map_pow, TT_map,
    zero_pow (dd_pos k).ne', add_zero, map_C]
  rw [show (algebraMap ℤ (ZMod 17)) 12 = 12 from rfl, map_ofNat C 12]
  exact map_ofNat _ 12

theorem red_fU (k : ℕ) (i : Fin k) : red k (fU k i) = 1 := by
  rw [fU_val, red_alg, FF, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_pow, TT_map, zero_pow (by positivity), mul_zero, zero_mul, add_zero,
    Polynomial.map_one, map_one]

theorem red_unit_val (k : ℕ) (v : (BB k)ˣ) :
    red k (v : BB k) = ((Units.map (red k : BB k →* RatFunc (ZMod 17)) v : (RatFunc (ZMod 17))ˣ) :
      RatFunc (ZMod 17)) := rfl

theorem red_unit (k : ℕ) (s : ℤ) (a : ℕ) (kk : ℤ) (n : Fin k → ℤ) :
    red k ((s : BB k) * 2 ^ a * ((gU k ^ kk * ∏ i, fU k i ^ n i : (BB k)ˣ) : BB k)) =
      algebraMap (ZMod 17) (RatFunc (ZMod 17)) ((s : ZMod 17) * 2 ^ a * 12 ^ kk) := by
  rw [map_mul, red_unit_val k (gU k ^ kk * ∏ i, fU k i ^ n i)]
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
    (s : ZMod 17) * 2 ^ a * 12 ^ kk = 3 := by
  have e := red_three k _ h
  rw [red_unit] at e
  apply (algebraMap (ZMod 17) (RatFunc (ZMod 17))).injective
  rw [e, map_ofNat]

end
end QFE

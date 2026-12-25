import Mathlib
import Conjectures.CenterManuscripts.QuinticCompleteFamily.Expand

/-! Pinning the unit: the critical point at Jl, the value at Jq, and the congruence mod 17
force s = 1, a = 0, kk = 1. -/

open Polynomial

namespace QCF
noncomputable section

theorem no_rat_root57 (w : ℚ) : 4 * w ^ 2 - 5 * w - 2 ≠ 0 := by
  intro h
  have h5 : (8 * w - 5) ^ 2 = 57 := by linear_combination 16 * h
  have irr : Irrational (Real.sqrt 57) := by
    have : ¬ IsSquare (57 : ℕ) := by
      rintro ⟨r, hr⟩
      have : r ≤ 8 := by nlinarith
      interval_cases r <;> omega
    exact_mod_cast irrational_sqrt_natCast_iff.mpr this
  apply irr
  refine ⟨|8 * w - 5|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  rw [← Rat.cast_pow, h5]
  norm_num

theorem crit_y (k : ℕ) (u yb : BB k) (w : ℚ) (L : ℚ[X]) (hL : L ≠ 0)
    (hLd : L.natDegree < dd k) (hu : rL k 2 u = ev (Jl k) w L) (γ : ℚ)
    (hy : rL k 2 yb = mkN (Jl k) 2 (C γ))
    (heq : u * (14 + 17 * yb) = (u - 1) ^ 3 * (u - 2) ^ 2) :
    w * (14 + 17 * γ) = (w - 1) ^ 3 * (w - 2) ^ 2 ∧
      (w - 2) * (w - 1) ^ 2 * (4 * w ^ 2 - 5 * w - 2) = 0 := by
  have e := congrArg (rL k 2) heq
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, hu, hy, ev] at e
  have e' : mkN (Jl k) 2 (C w * (1 + Jl k * L) * (14 + 17 * C γ)) =
      mkN (Jl k) 2 ((C w * (1 + Jl k * L) - 1) ^ 3 * (C w * (1 + Jl k * L) - 2) ^ 2) := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one]
    exact e
  rw [mkN_eq_iff] at e'
  set J := Jl k
  have hid : C w * (1 + J * L) * (14 + 17 * C γ) -
      (C w * (1 + J * L) - 1) ^ 3 * (C w * (1 + J * L) - 2) ^ 2 =
      (C (w * (14 + 17 * γ) - (w - 1) ^ 3 * (w - 2) ^ 2) +
        J * (C (w * (14 + 17 * γ) - w * (3 * (w - 1) ^ 2 * (w - 2) ^ 2 +
          2 * (w - 1) ^ 3 * (w - 2))) * L)) +
      J ^ 2 * (-J ^ 3 * L ^ 5 * C w ^ 5 - 5 * J ^ 2 * L ^ 4 * C w ^ 5 + 7 * J ^ 2 * L ^ 4 * C w ^ 4 -
        10 * J * L ^ 3 * C w ^ 5 + 28 * J * L ^ 3 * C w ^ 4 - 19 * J * L ^ 3 * C w ^ 3 -
        10 * L ^ 2 * C w ^ 5 + 42 * L ^ 2 * C w ^ 4 - 57 * L ^ 2 * C w ^ 3 + 25 * L ^ 2 * C w ^ 2) := by
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_one]
    ring
  rw [hid] at e'
  have e2 := (dvd_add_left (dvd_mul_right _ _)).mp e'
  have hd0 : (C (w * (14 + 17 * γ) - (w - 1) ^ 3 * (w - 2) ^ 2)).degree < J.degree :=
    deg_lt _ _ k (Jl_degree k) (by rw [natDegree_C]; exact dd_pos k)
  have hd1 : (C (w * (14 + 17 * γ) - w * (3 * (w - 1) ^ 2 * (w - 2) ^ 2 +
          2 * (w - 1) ^ 3 * (w - 2))) * L).degree < J.degree :=
    deg_lt _ _ k (Jl_degree k) (lt_of_le_of_lt (natDegree_C_mul_le _ _) hLd)
  obtain ⟨z0, z1⟩ := digits2 J _ _ (Jl_ne k) hd0 hd1 ((mkN_eq_zero J 2 _).mpr e2)
  rw [C_eq_zero] at z0
  rcases mul_eq_zero.mp z1 with z1 | z1
  · rw [C_eq_zero] at z1
    refine ⟨by linear_combination z0, ?_⟩
    linear_combination z0 - z1
  · exact absurd z1 hL

theorem w_cases (w : ℚ) (h : (w - 2) * (w - 1) ^ 2 * (4 * w ^ 2 - 5 * w - 2) = 0) :
    w = 1 ∨ w = 2 := by
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · right; linarith
    · left; have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h; linarith
  · exact absurd h (no_rat_root57 w)

/-- the value of a unit at the branch Jq, modulo Jq -/
theorem rJ1_unit (k : ℕ) (s : ℤ) (a : ℕ) (kk : ℤ) (n : Fin k → ℤ) :
    rJ k 1 ((s : BB k) * 2 ^ a * ((gU k ^ kk * ∏ i, fU k i ^ n i : (BB k)ˣ) : BB k)) =
      mkN (Jq k) 1 (C ((s : ℚ) * 2 ^ a * 2 ^ kk)) := by
  rw [rJ_unit k 1 (by norm_num)]
  have hg : Units.map (rJ k 1 : BB k →* EN (Jq k) 1) (gU k) =
      Units.map (((mkN (Jq k) 1).comp C : ℚ →+* EN (Jq k) 1) : ℚ →* EN (Jq k) 1)
        (Units.mk0 (2 : ℚ) two_ne_zero) := by
    ext
    rw [← unit_val, rJ_gU k 1 (by norm_num)]
    simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
      Units.val_mk0]
    rw [mkN_eq_iff]
    exact ⟨-(C 9 * Jq k), by ring⟩
  rw [hg, ← map_zpow, Units.coe_map, MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
    Units.val_zpow_eq_zpow_val, Units.val_mk0]
  simp only [map_mul, map_intCast, map_pow, map_ofNat]

theorem const_mod (k : ℕ) (c : ℚ) (h : mkN (Jq k) 1 (C c) = 0) : c = 0 := by
  rw [mkN_eq_zero, pow_one] at h
  have := digit0 (Jq k) (C c) 0 (deg_lt _ _ k (Jq_degree k) (by rw [natDegree_C]; exact dd_pos k))
    (by rw [mul_zero, add_zero]; exact h)
  exact C_eq_zero.mp this

theorem two_zpow_eq (kk : ℤ) (c : ℤ) (h : (2 : ℚ) ^ kk = 2 ^ c) : kk = c :=
  zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) h

/-- pinning -/
theorem pin (k : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1) (a : ℕ) (ha : a ≤ 2) (kk : ℤ) (n : Fin k → ℤ)
    (yb : BB k) (γ : ℚ)
    (h17 : (17 : BB k) ∣ (s : BB k) * 2 ^ a * ((gU k ^ kk * ∏ i, fU k i ^ n i : (BB k)ˣ) : BB k) - 3)
    (heq : (s : BB k) * 2 ^ a * ((gU k ^ kk * ∏ i, fU k i ^ n i : (BB k)ˣ) : BB k) * (14 + 17 * yb) =
      ((s : BB k) * 2 ^ a * ((gU k ^ kk * ∏ i, fU k i ^ n i : (BB k)ˣ) : BB k) - 1) ^ 3 *
      ((s : BB k) * 2 ^ a * ((gU k ^ kk * ∏ i, fU k i ^ n i : (BB k)ˣ) : BB k) - 2) ^ 2)
    (hyL : rL k 2 yb = mkN (Jl k) 2 (C γ)) (hyJ : rJ k 1 yb = mkN (Jq k) 1 (C γ)) :
    s = 1 ∧ a = 0 ∧ kk = 1 := by
  set u := (s : BB k) * 2 ^ a * ((gU k ^ kk * ∏ i, fU k i ^ n i : (BB k)ˣ) : BB k) with hu
  have hc := cong17 k s a kk n h17
  -- kk is nonzero
  have hk0 : kk ≠ 0 := by
    rintro rfl
    rw [zpow_zero, mul_one] at hc
    rcases hs with rfl | rfl <;> interval_cases a <;> revert hc <;> decide
  have hL : Lq k kk n ≠ 0 := by
    intro h
    have := Lq_coeff0 k kk n
    rw [h, coeff_zero] at this
    have : (kk : ℚ) = 0 := by linarith
    exact hk0 (by exact_mod_cast this)
  have hw0 : ((s : ℚ) * 2 ^ a) ≠ 0 := by
    rcases hs with rfl | rfl <;> norm_num
  obtain ⟨c1, c2⟩ := crit_y k u yb _ _ hL (Lq_natDeg k kk n) (rL_unit k s a kk n) γ hyL heq
  have hw1 := w_cases _ c2
  have hγ : 14 + 17 * γ = 0 := by
    rcases hw1 with h | h <;> rw [h] at c1 <;> linarith
  -- value at Jq
  have hu1 : rJ k 1 u = mkN (Jq k) 1 (C ((s : ℚ) * 2 ^ a * 2 ^ kk)) := rJ1_unit k s a kk n
  have hw2 : (s : ℚ) * 2 ^ a * 2 ^ kk = 1 ∨ (s : ℚ) * 2 ^ a * 2 ^ kk = 2 := by
    generalize (s : ℚ) * 2 ^ a * 2 ^ kk = c at hu1
    have e := congrArg (rJ k 1) heq
    simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, map_one] at e
    rw [hu1, hyJ] at e
    have e2 : mkN (Jq k) 1 (C (c * (14 + 17 * γ) - (c - 1) ^ 3 * (c - 2) ^ 2)) = 0 := by
      simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_one]
      rw [e]; ring
    have e3 := const_mod k _ e2
    rw [hγ, mul_zero, zero_sub, neg_eq_zero] at e3
    rcases mul_eq_zero.mp e3 with h | h
    · left; have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h; linarith
    · right; have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h; linarith
  -- case analysis
  have h3inv : (3 : ZMod 17)⁻¹ = 6 := inv_eq_of_mul_eq_one_right (by decide)
  have hpa : (0 : ℚ) < 2 ^ a := by positivity
  rcases hs with rfl | rfl
  · interval_cases a
    · have hw : (2 : ℚ) ^ kk = 1 ∨ (2 : ℚ) ^ kk = 2 := by
        simpa using hw2
      rcases hw with h | h
      · exact absurd (two_zpow_eq kk 0 (by rw [h]; norm_num)) hk0
      · exact ⟨rfl, rfl, two_zpow_eq kk 1 (by rw [h]; norm_num)⟩
    · have hw : (2 : ℚ) ^ kk = 1 / 2 ∨ (2 : ℚ) ^ kk = 1 := by
        rcases hw2 with h | h
        · left; push_cast at h; linarith
        · right; push_cast at h; linarith
      rcases hw with h | h
      · have := two_zpow_eq kk (-1) (by rw [h]; norm_num)
        subst this
        rw [zpow_neg_one, h3inv] at hc
        revert hc; decide
      · exact absurd (two_zpow_eq kk 0 (by rw [h]; norm_num)) hk0
    · exfalso
      rcases hw1 with h | h <;> norm_num at h
  · exfalso
    rcases hw1 with h | h <;> push_cast at h <;> linarith

end
end QCF

import Mathlib
import Conjectures.CenterManuscripts.QuinticNormalParameter
import Conjectures.CenterManuscripts.QuinticFixedEquation.Good

/-! The backward direction (P11): every point of A' is one of the k standard points. -/

open Polynomial

namespace QFE
noncomputable section

theorem zmod_case0 (s : ℤ) (hs : s = 1 ∨ s = -1) (a : ℕ) (ha : a ≤ 2)
    (h : (s : ZMod 17) * 2 ^ a * 12 ^ (0 : ℤ) = 3) : False := by
  rw [zpow_zero, mul_one] at h
  rcases hs with rfl | rfl <;> interval_cases a <;> revert h <;> decide

theorem zmod_case1 (a : ℕ) (ha : a ≤ 2) (h : ((1 : ℤ) : ZMod 17) * 2 ^ a * 12 ^ (-(a : ℤ)) = 3) :
    a = 1 := by
  rw [zpow_neg, zpow_natCast, Int.cast_one, one_mul] at h
  have h12 : (12 : ZMod 17) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have h2 : (2 : ZMod 17) ^ a = 3 * 12 ^ a := by
    rw [← h, mul_assoc, inv_mul_cancel₀ h12, mul_one]
  interval_cases a <;> first | rfl | (revert h2; decide)

theorem w_one (s : ℤ) (hs : s = 1 ∨ s = -1) (a : ℕ) (kk : ℤ)
    (h : (s : ℚ) * 2 ^ a * 2 ^ kk = 1) : s = 1 ∧ kk = -(a : ℤ) := by
  have hp : (0 : ℚ) < 2 ^ a * 2 ^ kk := by positivity
  rcases hs with rfl | rfl
  · refine ⟨rfl, ?_⟩
    rw [Int.cast_one, one_mul, ← zpow_natCast, ← zpow_add₀ two_ne_zero,
      zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)] at h
    omega
  · exfalso
    rw [Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul] at h
    linarith

theorem back (k : ℕ) (xb yb : BB k) (hx : xb ∈ Ap k) (hy : yb ∈ Ap k)
    (hq : qq (io k xb) (io k yb)) :
    ∃ j : Fin k, xb = Xn k (Pi.single j 1) ∧ yb = Yn k (Pi.single j 1) := by
  haveI := isDomainAway (FA k) (FA_ne k)
  haveI := charZeroAway (FA k) (FA_ne k)
  haveI := intClosedAway (FA k) (FA_ne k)
  have hres := qq_res k xb yb hq
  obtain ⟨u, ⟨hf, hg, hdvd, h17⟩, -⟩ := Conjectures.CenterManuscripts.QuinticNormalParameter (BB k)
    (not_unit_17 (FA k) (FA_prim k)) 0 xb yb hres
  have hux : u * (7 + 17 * xb) = (u - 1) ^ 2 * (u - 2) := by
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_add, eval_ofNat,
      Nat.cast_zero, mul_zero, zero_mul, add_zero, mul_one] at hg
    linear_combination -hg
  have huy : u * (14 + 17 * yb) = (u - 1) ^ 3 * (u - 2) ^ 2 := by
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_add, eval_ofNat] at hf
    linear_combination -hf
  obtain ⟨v, hv⟩ := hdvd
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hv
    exact (show (4 : BB k) ≠ 0 by exact_mod_cast (by norm_num : (4 : ℕ) ≠ 0)) hv
  obtain ⟨s, hs, a, ha, kk, n, hu⟩ := divisor_four k u v hv.symm
  have hc := cong17 k s a kk n (hu ▸ h17)
  obtain ⟨γ, vv, hvd, hlin, hρ⟩ := hx
  have hx2 : rhoN k 2 xb = mkN k 2 (C γ) := by
    rw [← pr32_rho, hρ, pr32_mk, mkN_eq_iff]
    exact ⟨vv, by ring⟩
  have hu2 : rhoN k 2 u = ev k ((s : ℚ) * 2 ^ a * 2 ^ kk) (Lp k kk n) := by
    rw [hu, rho2_unit]
  by_cases hL : Lp k kk n = 0
  · exfalso
    have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) hL
    simp only [Lp_coeff0, coeff_zero] at h0
    have hk : kk = 0 := by
      have : (kk : ℚ) = 0 := by linarith
      exact_mod_cast this
    rw [hk] at hc
    exact zmod_case0 s hs a ha hc
  have hw := crit k u xb _ (Lp k kk n) hL (Lp_natDeg k kk n) hu2 γ hx2 hux
  obtain ⟨rfl, rfl⟩ := w_one s hs a kk hw
  have ha1 := zmod_case1 a ha hc
  subst ha1
  have hU : u = Un k n := by rw [hu, Un_form]; rfl
  subst hU
  have h17' : (17 : BB k) ≠ 0 := by exact_mod_cast (by norm_num : (17 : ℕ) ≠ 0)
  have ex : xb = Xn k n := by
    have := mul_left_cancel₀ hu0 (hux.trans (Un_x k n).symm)
    exact mul_left_cancel₀ h17' (add_left_cancel this)
  have ey : yb = Yn k n := by
    have := mul_left_cancel₀ hu0 (huy.trans (Un_y k n).symm)
    exact mul_left_cancel₀ h17' (add_left_cancel this)
  subst ex
  rw [rho3_Xn, mkN_eq_iff] at hρ
  have e' : mkN k 3 (C (-7 / 17 - γ) + Jq k * 0 + Jq k ^ 2 *
      (C (-1 / 17) * (Lp k (-1) n) ^ 2 - vv)) = 0 := by
    rw [mkN_eq_zero]
    convert hρ using 1
    rw [C_sub]; ring
  have hd2 : (C (-1 / 17) * (Lp k (-1) n) ^ 2 - vv).degree < (Jq k).degree := by
    apply deg_lt_of_natDeg
    exact lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) (Lsq_natDeg k (-1) n)) hvd)
  have hd0 : (C (-7 / 17 - γ)).degree < (Jq k).degree :=
    deg_lt_of_natDeg k _ (by rw [natDegree_C]; exact dd_pos k)
  have hd1 : (0 : ℚ[X]).degree < (Jq k).degree := by
    rw [degree_zero]; exact WithBot.bot_lt_iff_ne_bot.mpr (by rw [Jq_degree]; simp)
  obtain ⟨-, -, h2⟩ := digits3 k _ _ _ hd0 hd1 hd2 e'
  rw [sub_eq_zero] at h2
  rw [← h2] at hlin
  obtain ⟨j, rfl⟩ := (lin_iff k n).mp hlin
  exact ⟨j, rfl, ey⟩

end
end QFE

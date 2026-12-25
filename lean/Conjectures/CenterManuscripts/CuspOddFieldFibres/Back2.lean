import Mathlib
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Backward

/-! The backward direction, assembled. -/

open Polynomial NumberField

namespace COF
noncomputable section

variable (K : Type) [Field K] [NumberField K] (m : ℕ)

theorem UU_zero : (UU K m 0 (fun _ => 0) : Loc K m) = 1 := by simp [UU]

theorem backward (hK : Odd (Module.finrank ℚ K)) (H : Finset (MvPolynomial (Fin (m + 1)) ℤ))
    (hH : ∀ h ∈ H, h.totalDegree ≤ 2) (e : ℕ) (x y : Loc K m) (hx : x ∈ ALoc K m H)
    (hy : y ∈ ALoc K m H)
    (hs : (166 + 219 * y) ^ 2 = (31 + 219 * x) ^ 2 * (166 + 219 * y) +
      2 * 3 ^ (12 * (e + 1)) * (31 + 219 * x) ^ 3) :
    ∃ n : Fin (m + 1) → ℤ, n 0 = e + 1 ∧ (∀ h ∈ H, MvPolynomial.eval n h = 0) ∧
      x = xn K m e n ∧ y = yn K m e n := by
  obtain ⟨u, ⟨h1, h2, h3, h4⟩, -⟩ :=
    Conjectures.CenterManuscripts.CuspNormalParameter (Loc K m) (not_unit_219 K m) e x y hs
  obtain ⟨v, hv⟩ := h3
  have hN : ((2 * 3 ^ (12 * (e + 1))) ^ 2 : ℕ) ≠ 0 := by positivity
  have huv : u * v = (((2 * 3 ^ (12 * (e + 1))) ^ 2 : ℕ) : Loc K m) := by
    rw [← hv]; push_cast; ring
  obtain ⟨c, k, n, hu⟩ := unit_form K m hK u v _ hN huv
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, zero_mul] at hu
    rw [hu, zero_mul] at huv
    exact hN (by exact_mod_cast huv.symm)
  have hc0' : (c : K) ≠ 0 := by exact_mod_cast hc0
  obtain ⟨γx, wx, hwx, hpx⟩ := hx
  obtain ⟨γy, wy, hwy, hpy⟩ := hy
  have hX : psi K m (31 + 219 * x) = cst K m (31 + 219 * γx) + jj K m ^ 2 * pi3 K m (C 219 * wx) := by
    have := psi_lin K m x γx wx 31 hpx; push_cast at this; exact this
  have hY : psi K m (166 + 219 * y) = cst K m (166 + 219 * γy) + jj K m ^ 2 * pi3 K m (C 219 * wy) := by
    have := psi_lin K m y γy wy 166 hpy; push_cast at this; exact this
  have hju : IsJet (psi K m u) ((c : K) * u0 K m k n) (pi3 K m (C (1 / 2) * LL K m k n)) := by
    rw [hu, map_mul, psi_C]; exact jet_cst_mul _ (jet_UU K m k n)
  obtain ⟨R, hR⟩ := hju
  have hu0 : u0 K m k n ≠ 0 := by
    rw [u0_val]; exact mul_ne_zero (zpow_ne_zero _ two_ne_zero) (zpow_ne_zero _ (pow_ne_zero _ three_ne_zero))
  have hD : psi K m (2 * 3 ^ (12 * (e + 1))) = cst K m (2 * 3 ^ (12 * (e + 1))) := by
    have := psi_DL K m e; unfold DL at this; exact this
  have hDne : (2 * 3 ^ (12 * (e + 1)) : K) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ three_ne_zero)
  have e1 := congrArg (psi K m) h1
  rw [map_mul, map_sub, hX, hR, hD, hY] at e1
  have e2 := congrArg (psi K m) h2
  rw [map_mul, map_pow, map_sub, hX, hR, hD] at e2
  have hwX : (C 219 * wx).natDegree < dd m := lt_of_le_of_lt (natDegree_C_mul_le _ _) hwx.1
  rcases jet_core _ _ _ _ _ _ _ R (Pp_deg K m k n) (Pp2_deg K m k n) hwX (mul_ne_zero hc0' hu0) hDne
    e1 e2 with hP0 | ⟨hcD, -, hw⟩
  · -- the constant case is impossible
    exfalso
    have hL : LL K m k n = 0 := by
      rcases mul_eq_zero.mp hP0 with h | h
      · exact absurd (C_eq_zero.mp h) (by norm_num)
      · exact h
    obtain ⟨hk0, hn0⟩ := LL_eq_zero K m k n hL
    have hn' : n = fun _ => 0 := funext hn0
    rw [hk0, hn', UU_zero, mul_one] at hu
    have hv' : algebraMap (𝓞 K)[X] (Loc K m) (C c) * v =
        algebraMap (𝓞 K)[X] (Loc K m) (C (((2 * 3 ^ (12 * (e + 1))) ^ 2 : ℕ) : 𝓞 K)) := by
      rw [← hu, huv, map_natCast C, map_natCast]
    obtain ⟨c2, hc2⟩ := const_of_mul K m c _ hc0 v hv'
    obtain ⟨w, hw⟩ := h4
    have hw' : algebraMap (𝓞 K)[X] (Loc K m) (C 219) * w =
        algebraMap (𝓞 K)[X] (Loc K m) (C (c - 151)) := by
      rw [C_sub, map_sub, ← hu, map_ofNat C 219, map_ofNat C 151, map_ofNat, map_ofNat]
      exact hw.symm
    obtain ⟨z, hz⟩ := const_of_mul K m 219 (c - 151) (by norm_num) w hw'
    exact no_const_solution hK c c2 z e (by rw [hc2]; push_cast; ring) (by linear_combination -hz)
  · -- the main case
    have hv' : algebraMap (𝓞 K)[X] (Loc K m) (C c) * (v * (UU K m k n : Loc K m)) =
        algebraMap (𝓞 K)[X] (Loc K m) (C (((2 * 3 ^ (12 * (e + 1))) ^ 2 : ℕ) : 𝓞 K)) := by
      calc _ = u * v := by rw [hu]; ring
        _ = _ := by rw [huv, map_natCast C, map_natCast]
    obtain ⟨c2, hc2⟩ := const_of_mul K m c _ hc0 _ hv'
    obtain ⟨w, hw4⟩ := h4
    have hev : mk219 K c * ((u151 K ^ k : (QO K)ˣ) : QO K) = mk219 K 151 := by
      have := congrArg (ev K m) hw4
      rw [map_sub, map_mul, hu, map_mul, ev_C, ev_UU, map_ofNat, map_ofNat] at this
      have h219 : (219 : QO K) = 0 := by rw [← map_ofNat (mk219 K) 219]; exact mk219_219 K
      have h151 : (151 : QO K) = mk219 K 151 := (map_ofNat (mk219 K) 151).symm
      rw [h219, zero_mul, sub_eq_zero, h151] at this
      exact this
    obtain ⟨hk1, hc1, hn0⟩ := const_analysis K m hK e c c2 k n hcD (by rw [hc2]; push_cast; ring) hev
    subst hk1 hc1
    refine ⟨n, hn0, ?_, ?_⟩
    · -- the quadratic conditions
      have hL2 : LL K m 1 n ^ 2 = C (876 / (2 * 3 ^ (12 * (e + 1)))) * wx := by
        have := congrArg (fun p => C (4 / (2 * 3 ^ (12 * (e + 1)) : K)) * p) hw
        rw [show C (876 / (2 * 3 ^ (12 * (e + 1)) : K)) * wx =
          C (4 / (2 * 3 ^ (12 * (e + 1)) : K)) * (C 219 * wx) by rw [← mul_assoc, ← C_mul]; congr 2; ring,
          this, mul_pow, ← C_pow, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
        rw [show 4 / (2 * 3 ^ (12 * (e + 1)) : K) * (2 * 3 ^ (12 * (e + 1))) * (1 / 2) ^ 2 = 1 by
          field_simp; ring]
        simp
      have hmem : LL K m 1 n ^ 2 ∈ WK K m H := by
        rw [hL2, ← smul_eq_C_mul]; exact (WK K m H).smul_mem _ hwx
      intro h hh
      have := hmem.2 h hh
      rw [lam_sq K m h (hH h hh) n] at this
      exact_mod_cast this
    · -- the point is the forward point
      simp only [map_one, one_mul] at hu
      have hU : (31 + 219 * x) = Xn K m e n := by
        have hXn := Xn_mul K m e n
        rw [← hu] at hXn
        unfold DL at hXn
        have hunit : IsUnit u := by rw [hu]; exact Units.isUnit _
        apply hunit.mul_right_cancel
        rw [hXn]; exact h2
      have hx' : x = xn K m e n := by
        have := hU.trans (xn_spec K m e n)
        have h219 : (219 : Loc K m) ≠ 0 := by norm_num
        exact mul_left_cancel₀ h219 (add_left_cancel this)
      refine ⟨hx', ?_⟩
      have hV : (166 + 219 * y) = Yn K m e n := by
        rw [Yn, ← hU, ← hu]; unfold DL; exact h1.symm
      have := hV.trans (yn_spec K m e n)
      have h219 : (219 : Loc K m) ≠ 0 := by norm_num
      exact mul_left_cancel₀ h219 (add_left_cancel this)

end
end COF

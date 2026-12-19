import Conjectures.Goldbach.F8Direct.EMD2Actual

namespace F8Direct.EM10
open Set
noncomputable section

theorem second_derivative_taylor_lower {f f' f'' : ℝ → ℝ} {a b m x M : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y)
    (hm : m ∈ Icc a b) (hx : x ∈ Icc a b)
    (hbound : ∀ y ∈ Icc a b, -M ≤ f'' y) :
    f m + f' m*(x-m) - M/2*(x-m)^2 ≤ f x := by
  let g : ℝ → ℝ := fun y => f y + M/2*(y-m)^2
  let g' : ℝ → ℝ := fun y => f' y + M*(y-m)
  have hg1 (y : ℝ) : HasDerivAt g (g' y) y := by
    convert (hf y).add ((((hasDerivAt_id y).sub_const m).pow 2).const_mul (M/2)) using 1
    · rfl
    · dsimp only [g', id_eq]
      ring
  have hg2 (y : ℝ) : HasDerivAt g' (f'' y+M) y := by
    convert (hf' y).add (((hasDerivAt_id y).sub_const m).const_mul M) using 1
    · rfl
    · simp
  have hc : ConvexOn ℝ (Icc a b) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun y _ => (hg1 y).continuousAt.continuousWithinAt)
      (fun y _ => (hg1 y).hasDerivWithinAt)
      (fun y _ => (hg2 y).hasDerivWithinAt)
    intro y hy
    have h := hbound y (interior_subset hy)
    linarith
  rcases lt_trichotomy m x with hmx | heq | hxm
  · have hs := hc.le_slope_of_hasDerivAt hm hx hmx (hg1 m)
    rw [slope_def_field] at hs
    have h := (le_div_iff₀ (sub_pos.mpr hmx)).mp hs
    dsimp only [g,g'] at h
    nlinarith
  · subst x
    simp
  · have hs := hc.slope_le_of_hasDerivAt hx hm hxm (hg1 m)
    rw [slope_def_field] at hs
    have h := (div_le_iff₀ (sub_pos.mpr hxm)).mp hs
    dsimp only [g,g'] at h
    nlinarith

theorem second_derivative_cell_lower {f f' f'' : ℝ → ℝ} {a b m x M r c d : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y)
    (hm : m ∈ Icc a b) (hx : x ∈ Icc a b)
    (hbound : ∀ y ∈ Icc a b, -M ≤ f'' y) (hM : 0 ≤ M)
    (hr : 0 ≤ r) (hxmid : |x-m| ≤ r) (hc : c ≤ f m) (hd : |f' m| ≤ d) :
    c - d*r - M/2*r^2 ≤ f x := by
  have ht := second_derivative_taylor_lower hf hf' hm hx hbound
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  have hprod : |f' m*(x-m)| ≤ d*r := by
    rw [abs_mul]
    exact mul_le_mul hd hxmid (abs_nonneg _) hd0
  have hlow : -(d*r) ≤ f' m*(x-m) := (abs_le.mp hprod).1
  have hs : (x-m)^2 ≤ r^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x-m)) hxmid 2
  have hmterm := mul_le_mul_of_nonneg_left hs (show 0 ≤ M/2 by positivity)
  linarith

theorem complex_error_transfers_real_lower {z w : ℂ} {ε c : ℝ}
    (herr : ‖z-w‖ ≤ ε) (hc : c ≤ w.re) : c-ε ≤ z.re := by
  have ha := (Complex.abs_re_le_norm (z-w)).trans herr
  have hl := (abs_le.mp ha).1
  simp only [Complex.sub_re] at hl
  linarith

end
end F8Direct.EM10

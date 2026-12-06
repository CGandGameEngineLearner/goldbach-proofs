import Mathlib

open Finset MeasureTheory
open scoped BigOperators Interval Topology

namespace FarZeroWindowIntegral

private theorem continuous_sum_finite {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self ..)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem continuousOn_sum_finite {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Set.Icc a b)) :
    ContinuousOn (fun t => ∑ i ∈ s, f i t) (Set.Icc a b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Set.Icc a b))
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self ..)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- A right-endpoint Riemann sum over an integer window differs from the
corresponding interval integral by at most the window length times a uniform
one-cell oscillation bound.  The statement is designed for a finite Dirichlet
polynomial window after its zero sum has been expanded. -/
theorem right_window_sum_integral_error
    {a b : ℕ} (hab : a ≤ b) (f : ℝ → ℂ) (C : ℝ)
    (hf : Continuous f)
    (hcell : ∀ k ∈ Ico a b, ∀ t ∈ Ι (k : ℝ) ((k : ℝ) + 1),
      ‖f ((k : ℝ) + 1) - f t‖ ≤ C) :
    ‖(∑ k ∈ Ico a b, f ((k : ℝ) + 1)) -
      ∫ t in (a : ℝ)..(b : ℝ), f t‖ ≤ ((b - a : ℕ) : ℝ) * C := by
  let grid : ℕ → ℝ := fun k => (k : ℝ)
  have hwhole :
      (∑ k ∈ Ico a b, ∫ t in grid k..grid (k + 1), f t) =
        ∫ t in grid a..grid b, f t := by
    apply intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume)
      (a := grid) hab
    intro k hk
    exact hf.intervalIntegrable _ _
  have hconst (k : ℕ) :
      (∫ t in grid k..grid (k + 1), (fun _ : ℝ => f (grid (k + 1))) t) =
        f (grid (k + 1)) := by
    simp [grid, intervalIntegral.integral_const]
  have hterm (k : ℕ) (hk : k ∈ Ico a b) :
      ‖f (grid (k + 1)) - ∫ t in grid k..grid (k + 1), f t‖ ≤ C := by
    have hcint :
        IntervalIntegrable (fun _ : ℝ => f (grid (k + 1))) volume
          (grid k) (grid (k + 1)) := intervalIntegrable_const
    have hfint : IntervalIntegrable f volume (grid k) (grid (k + 1)) :=
      hf.intervalIntegrable _ _
    have hsubInt :
        (∫ t in grid k..grid (k + 1), f (grid (k + 1)) - f t) =
          (∫ t in grid k..grid (k + 1), (fun _ : ℝ => f (grid (k + 1))) t) -
            ∫ t in grid k..grid (k + 1), f t :=
      intervalIntegral.integral_sub hcint hfint
    have hsub :
        f (grid (k + 1)) - ∫ t in grid k..grid (k + 1), f t =
          ∫ t in grid k..grid (k + 1), f (grid (k + 1)) - f t := by
      calc
        _ = (∫ t in grid k..grid (k + 1), (fun _ : ℝ => f (grid (k + 1))) t) -
            ∫ t in grid k..grid (k + 1), f t := by rw [hconst k]
        _ = _ := hsubInt.symm
    rw [hsub]
    calc
      _ ≤ C * |grid (k + 1) - grid k| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
          have ht' : t ∈ Ι (k : ℝ) ((k : ℝ) + 1) := by simpa [grid] using ht
          simpa [grid] using hcell k hk t ht')
      _ = C := by simp [grid]
  have hsumEq :
      (∑ k ∈ Ico a b, f (grid (k + 1))) - ∫ t in grid a..grid b, f t =
        ∑ k ∈ Ico a b,
          (f (grid (k + 1)) - ∫ t in grid k..grid (k + 1), f t) := by
    calc
      _ = (∑ k ∈ Ico a b, f (grid (k + 1))) -
          (∑ k ∈ Ico a b, ∫ t in grid k..grid (k + 1), f t) := by rw [hwhole]
      _ = _ := by rw [Finset.sum_sub_distrib]
  calc
    _ = ‖∑ k ∈ Ico a b,
        (f (grid (k + 1)) - ∫ t in grid k..grid (k + 1), f t)‖ := by
      rw [← hsumEq]
      simp [grid, Nat.cast_add]
    _ ≤ ∑ k ∈ Ico a b,
        ‖f (grid (k + 1)) - ∫ t in grid k..grid (k + 1), f t‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Ico a b, C := Finset.sum_le_sum fun k hk => hterm k hk
    _ = ((b - a : ℕ) : ℝ) * C := by simp [Nat.cast_sub hab, mul_comm]

/-- The endpoint-sum estimate using continuity only on the actual window. -/
theorem right_window_sum_integral_error_on
    {a b : ℕ} (hab : a ≤ b) (f : ℝ → ℂ) (C : ℝ)
    (hf : ContinuousOn f (Set.Icc (a : ℝ) (b : ℝ)))
    (hcell : ∀ k ∈ Ico a b, ∀ t ∈ Ι (k : ℝ) ((k : ℝ) + 1),
      ‖f ((k : ℝ) + 1) - f t‖ ≤ C) :
    ‖(∑ k ∈ Ico a b, f ((k : ℝ) + 1)) -
      ∫ t in (a : ℝ)..(b : ℝ), f t‖ ≤ ((b - a : ℕ) : ℝ) * C := by
  let grid : ℕ → ℝ := fun k => (k : ℝ)
  have hcellInt (k : ℕ) (hk : k ∈ Ico a b) :
      IntervalIntegrable f volume (grid k) (grid (k + 1)) := by
    have hk0 : a ≤ k := (Finset.mem_Ico.mp hk).1
    have hklt : k < b := (Finset.mem_Ico.mp hk).2
    have hk1 : k + 1 ≤ b := Nat.succ_le_of_lt hklt
    have hleft : (a : ℝ) ≤ grid k := by
      change (a : ℝ) ≤ (k : ℝ)
      exact_mod_cast hk0
    have hright : grid (k + 1) ≤ (b : ℝ) := by
      change ((k + 1 : ℕ) : ℝ) ≤ (b : ℝ)
      exact_mod_cast hk1
    have hcont : ContinuousOn f (Set.Icc (grid k) (grid (k + 1))) :=
      hf.mono (Set.Icc_subset_Icc hleft hright)
    have hgrid : grid k ≤ grid (k + 1) := by simp [grid]
    exact hcont.intervalIntegrable_of_Icc hgrid
  have hwhole :
      (∑ k ∈ Ico a b, ∫ t in grid k..grid (k + 1), f t) =
        ∫ t in grid a..grid b, f t := by
    apply intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume)
      (a := grid) hab
    intro k hk
    exact hcellInt k (by simpa using hk)
  have hconst (k : ℕ) :
      (∫ t in grid k..grid (k + 1), (fun _ : ℝ => f (grid (k + 1))) t) =
        f (grid (k + 1)) := by
    simp [grid, intervalIntegral.integral_const]
  have hterm (k : ℕ) (hk : k ∈ Ico a b) :
      ‖f (grid (k + 1)) - ∫ t in grid k..grid (k + 1), f t‖ ≤ C := by
    have hcint : IntervalIntegrable (fun _ : ℝ => f (grid (k + 1))) volume
      (grid k) (grid (k + 1)) := intervalIntegrable_const
    have hfint := hcellInt k hk
    have hsubInt :
        (∫ t in grid k..grid (k + 1), f (grid (k + 1)) - f t) =
          (∫ t in grid k..grid (k + 1), (fun _ : ℝ => f (grid (k + 1))) t) -
            ∫ t in grid k..grid (k + 1), f t :=
      intervalIntegral.integral_sub hcint hfint
    have hsub : f (grid (k + 1)) - ∫ t in grid k..grid (k + 1), f t =
        ∫ t in grid k..grid (k + 1), f (grid (k + 1)) - f t := by
      calc
        _ = (∫ t in grid k..grid (k + 1), (fun _ : ℝ => f (grid (k + 1))) t) -
            ∫ t in grid k..grid (k + 1), f t := by rw [hconst k]
        _ = _ := hsubInt.symm
    rw [hsub]
    calc
      _ ≤ C * |grid (k + 1) - grid k| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
          have ht' : t ∈ Ι (k : ℝ) ((k : ℝ) + 1) := by simpa [grid] using ht
          simpa [grid] using hcell k hk t ht')
      _ = C := by simp [grid]
  have hsumEq :
      (∑ k ∈ Ico a b, f (grid (k + 1))) - ∫ t in grid a..grid b, f t =
        ∑ k ∈ Ico a b,
          (f (grid (k + 1)) - ∫ t in grid k..grid (k + 1), f t) := by
    calc
      _ = (∑ k ∈ Ico a b, f (grid (k + 1))) -
          (∑ k ∈ Ico a b, ∫ t in grid k..grid (k + 1), f t) := by rw [hwhole]
      _ = _ := by rw [Finset.sum_sub_distrib]
  calc
    _ = ‖∑ k ∈ Ico a b,
        (f (grid (k + 1)) - ∫ t in grid k..grid (k + 1), f t)‖ := by
      rw [← hsumEq]
      simp [grid, Nat.cast_add]
    _ ≤ ∑ k ∈ Ico a b,
        ‖f (grid (k + 1)) - ∫ t in grid k..grid (k + 1), f t‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Ico a b, C := Finset.sum_le_sum fun k hk => hterm k hk
    _ = ((b - a : ℕ) : ℝ) * C := by simp [Nat.cast_sub hab, mul_comm]

/-- The same error bound for a finite sum of zero modes.  The per-mode
oscillation estimates add, so this is directly reusable for a truncated
far-zero polynomial. -/
theorem finite_zero_sum_right_window_error
    {ι : Type*} [DecidableEq ι] (Z : Finset ι) {a b : ℕ} (hab : a ≤ b)
    (w : ι → ℂ) (g : ι → ℝ → ℂ) (C : ι → ℝ)
    (hg : ∀ z ∈ Z, ContinuousOn (g z) (Set.Icc (a : ℝ) (b : ℝ)))
    (hC : ∀ z ∈ Z, 0 ≤ C z)
    (hcell : ∀ z ∈ Z, ∀ k ∈ Ico a b, ∀ t ∈ Ι (k : ℝ) ((k : ℝ) + 1),
      ‖w z * (g z ((k : ℝ) + 1) - g z t)‖ ≤ C z) :
    ‖(∑ k ∈ Ico a b, ∑ z ∈ Z, w z * g z ((k : ℝ) + 1)) -
      ∫ t in (a : ℝ)..(b : ℝ), ∑ z ∈ Z, w z * g z t‖ ≤
        ((b - a : ℕ) : ℝ) * ∑ z ∈ Z, C z := by
  let F : ℝ → ℂ := fun t => ∑ z ∈ Z, w z * g z t
  have hF : ContinuousOn F (Set.Icc (a : ℝ) (b : ℝ)) := by
    apply continuousOn_sum_finite Z (fun z t => w z * g z t) (a : ℝ) (b : ℝ)
    intro z hz
    exact continuousOn_const.mul (hg z hz)
  have hCsum : 0 ≤ ∑ z ∈ Z, C z := Finset.sum_nonneg hC
  have hosc (k : ℕ) (hk : k ∈ Ico a b) (t : ℝ)
      (ht : t ∈ Ι (k : ℝ) ((k : ℝ) + 1)) :
      ‖F ((k : ℝ) + 1) - F t‖ ≤ ∑ z ∈ Z, C z := by
    have hsplit : F ((k : ℝ) + 1) - F t =
        ∑ z ∈ Z, w z * (g z ((k : ℝ) + 1) - g z t) := by
      dsimp [F]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      ring
    rw [hsplit]
    calc
      _ ≤ ∑ z ∈ Z, ‖w z * (g z ((k : ℝ) + 1) - g z t)‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ Z, C z := Finset.sum_le_sum fun z hz => hcell z hz k hk t ht
  have hmain := right_window_sum_integral_error_on hab F (∑ z ∈ Z, C z) hF hosc
  simpa [F] using hmain

/-- A derivative bound on a unit cell supplies the oscillation input required by
`right_window_sum_integral_error`.  This form is useful for finite zero sums,
where each mode is a real-variable power `t^(ρ-1)`. -/
theorem cell_oscillation_of_derivative_bound
    {f : ℝ → ℂ} {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hDiff : ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), DifferentiableAt ℝ f x)
    (hDeriv : ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖deriv f x‖ ≤ C)
    {t : ℝ} (ht : t ∈ Ι (k : ℝ) ((k : ℝ) + 1)) :
    ‖f ((k : ℝ) + 1) - f t‖ ≤ C := by
  have hkorder : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have htIoc : t ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := by
    simpa [Set.uIoc_of_le hkorder] using ht
  have ht' : t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
    ⟨le_of_lt htIoc.1, htIoc.2⟩
  have hk' : (k : ℝ) + 1 ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
    constructor <;> linarith
  have hmean := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Set.Icc (k : ℝ) ((k : ℝ) + 1))
    (f := f) (C := C) hDiff hDeriv (convex_Icc _ _) hk' ht'
  have hdist : ‖t - ((k : ℝ) + 1)‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith [ht'.1, ht'.2]
  calc
    ‖f ((k : ℝ) + 1) - f t‖ = ‖f t - f ((k : ℝ) + 1)‖ := by
      rw [norm_sub_rev]
    _ ≤ C * ‖t - ((k : ℝ) + 1)‖ := hmean
    _ ≤ C := by nlinarith

/-- Derivative-bounded finite zero modes give an explicit Riemann error without
an opaque pointwise oscillation hypothesis. -/
theorem finite_zero_sum_right_window_error_of_weighted_derivative_bound
    {ι : Type*} [DecidableEq ι] (Z : Finset ι) {a b : ℕ} (hab : a ≤ b)
    (w : ι → ℂ) (g : ι → ℝ → ℂ) (C : ι → ℝ)
    (hg : ∀ z ∈ Z, ContinuousOn (g z) (Set.Icc (a : ℝ) (b : ℝ)))
    (hC : ∀ z ∈ Z, 0 ≤ C z)
    (hDiff : ∀ z ∈ Z, ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ),
      DifferentiableAt ℝ (fun t => w z * g z t) x)
    (hDeriv : ∀ z ∈ Z, ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ),
      ‖deriv (fun t => w z * g z t) x‖ ≤ C z) :
    ‖(∑ k ∈ Ico a b, ∑ z ∈ Z, w z * g z ((k : ℝ) + 1)) -
      ∫ t in (a : ℝ)..(b : ℝ), ∑ z ∈ Z, w z * g z t‖ ≤
        ((b - a : ℕ) : ℝ) * ∑ z ∈ Z, C z := by
  apply finite_zero_sum_right_window_error Z hab w g C hg hC
  intro z hz k hk t ht
  have hdiffCell : ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1),
      DifferentiableAt ℝ (fun u => w z * g z u) x := by
    intro x hx
    apply hDiff z hz x
    constructor
    · have hk0 : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      linarith [hx.1]
    · have hk1 : (k : ℝ) + 1 ≤ b := by
        have hklt : k < b := (Finset.mem_Ico.mp hk).2
        exact_mod_cast Nat.succ_le_of_lt hklt
      linarith [hx.2]
  have hderivCell : ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1),
      ‖deriv (fun u => w z * g z u) x‖ ≤ C z := by
    intro x hx
    have hx' : x ∈ Set.Icc (a : ℝ) (b : ℝ) := by
      have hk0 : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      have hk1 : (k : ℝ) + 1 ≤ b := by
        have hklt : k < b := (Finset.mem_Ico.mp hk).2
        exact_mod_cast Nat.succ_le_of_lt hklt
      constructor <;> linarith [hx.1, hx.2]
    exact hDeriv z hz x hx'
  have hosc := cell_oscillation_of_derivative_bound
    (C := C z) (hC z hz) hdiffCell hderivCell ht
  simpa only [mul_sub] using hosc

/-! For the actual zero modes `t^(ρ-1)`, only continuity on the positive
window beginning above the low-frequency cutoff is needed. -/

private noncomputable def realCpowMode (z : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (z - 1)

/-- Real-input complex powers are continuous on a window bounded away from
zero. -/
theorem continuousOn_realCpowMode {z : ℂ} {X a b : ℝ}
    (hX : 1 < X) (hXa : X ≤ a) :
    ContinuousOn (realCpowMode z) (Set.Icc a b) := by
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le (lt_trans zero_lt_one hX) (hXa.trans hx.1)
  exact (Complex.continuousAt_ofReal_cpow_const x (z - 1) (Or.inr hxpos.ne')).continuousWithinAt

/-- The weighted mode is differentiable at every point of a high-frequency
window. -/
theorem differentiableAt_weighted_realCpowMode {z w : ℂ} {x : ℝ}
    (hx : 0 < x) :
    DifferentiableAt ℝ (fun t : ℝ => w * realCpowMode z t) x := by
  have hpow : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ) ^ (z - 1)) x := by
    exact DifferentiableAt.ofReal_cpow_const (c := z - 1)
      differentiableAt_id (by exact_mod_cast hx.ne')
  exact (HasDerivAt.const_mul w hpow.hasDerivAt).differentiableAt

/-- On `x ≥ X > 1`, a zero mode with `z.re ≤ 13/14` has derivative at most
`C_z = ‖w‖ ‖z-1‖ X^(z.re-2)`. This is the explicit unit-cell input for the
finite-window Riemann-sum lemma above. -/
theorem weighted_realCpowMode_derivative_le
    {z w : ℂ} {X x : ℝ} (hX : 1 < X) (hXx : X ≤ x)
    (hzhi : z.re ≤ (13 / 14 : ℝ)) :
    ‖deriv (fun t : ℝ => w * realCpowMode z t) x‖ ≤
      ‖w‖ * ‖z - 1‖ * X ^ (z.re - 2) := by
  have hx : 0 < x := lt_of_lt_of_le (lt_trans zero_lt_one hX) hXx
  have hXpos : 0 < X := lt_trans zero_lt_one hX
  have hderiv : deriv (fun t : ℝ => w * realCpowMode z t) x =
      w * ((z - 1) * (x : ℂ) ^ (z - 2)) := by
    change deriv (fun t : ℝ => w * (t : ℂ) ^ (z - 1)) x = _
    rw [deriv_const_mul_field,
      Complex.deriv_ofReal_cpow_const (c := z - 1) hx.ne']
    congr 2 <;> ring
  have hexp : z.re - 2 ≤ 0 := by linarith
  have hpow : x ^ (z.re - 2) ≤ X ^ (z.re - 2) :=
    Real.rpow_le_rpow_of_nonpos hXpos hXx hexp
  rw [hderiv]
  calc
    ‖w * ((z - 1) * (x : ℂ) ^ (z - 2))‖ =
        ‖w‖ * ‖z - 1‖ * x ^ (z.re - 2) := by
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp [Complex.sub_re]
      ring
    _ ≤ ‖w‖ * ‖z - 1‖ * X ^ (z.re - 2) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)

/-- All analytic hypotheses required by the finite-window transfer, collected
on one interval. -/
theorem weighted_realCpowMode_window_bounds
    {z w : ℂ} {X a b : ℝ} (hX : 1 < X) (hXa : X ≤ a)
    (hzhi : z.re ≤ (13 / 14 : ℝ)) :
    ContinuousOn (realCpowMode z) (Set.Icc a b) ∧
      (∀ x ∈ Set.Icc a b,
        DifferentiableAt ℝ (fun t : ℝ => w * realCpowMode z t) x) ∧
      (∀ x ∈ Set.Icc a b,
        ‖deriv (fun t : ℝ => w * realCpowMode z t) x‖ ≤
          ‖w‖ * ‖z - 1‖ * X ^ (z.re - 2)) := by
  refine ⟨continuousOn_realCpowMode hX hXa, ?_, ?_⟩
  · intro x hx
    apply differentiableAt_weighted_realCpowMode
    exact lt_of_lt_of_le (lt_trans zero_lt_one hX) (hXa.trans hx.1)
  · intro x hx
    exact weighted_realCpowMode_derivative_le hX (hXa.trans hx.1) hzhi

theorem weighted_realCpowMode_derivative_constant_nonneg
    {z w : ℂ} {X : ℝ} (hX : 1 < X) :
    0 ≤ ‖w‖ * ‖z - 1‖ * X ^ (z.re - 2) := by
  positivity

end FarZeroWindowIntegral

#print axioms FarZeroWindowIntegral.right_window_sum_integral_error
#print axioms FarZeroWindowIntegral.finite_zero_sum_right_window_error

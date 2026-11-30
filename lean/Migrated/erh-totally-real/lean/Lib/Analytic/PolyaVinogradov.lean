import Lib.Analytic.ZeroSymmetry

/-!
# Gauss sums of primitive characters and the Pólya–Vinogradov bound

The Gauss sum of a primitive Dirichlet character mod `q` has absolute value `√q`. For a
non-principal character mod `q`, every partial sum of its values is at most
`(5 / 3) √q ((2 / π) log q + 1 / 8)` in absolute value (and `√q ((2 / π) log q + 1 / 8)` when `χ`
is primitive).

* `New.norm_gaussSum_of_isPrimitive`: the modulus of the Gauss sum.
* `New.norm_sum_le_of_isPrimitive`: the sharp Landau–Pólya–Vinogradov bound for primitive characters.
* `New.polya_vinogradov`: the Pólya–Vinogradov inequality.

## Relation to the literature

Known result: the Pólya–Vinogradov inequality for sums of a non-principal Dirichlet character,
proved for arbitrary intervals `[M, M + N)` via convexity of `1 / sin` on `(0, π)` (yielding the
additive constant `1 / 8` vs the asymptotic `(2 / π)(γ - log (π / 2)) ≈ 0.080`) and a Möbius sieve
over squarefree divisors (`2 ^ ω(r) ≤ (5 / 3) √r`). Source: Pólya 1918, Vinogradov 1918; Davenport,
Multiplicative Number Theory; Montgomery–Vaughan Thm 9.18.
-/

open Complex Finset DirichletCharacter Real ZMod ArithmeticFunction Moebius NeZero Nat

namespace New

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The Gauss sum of a primitive Dirichlet character mod `q`, taken with the standard additive
character `x ↦ exp (2 π i x / q)` of `ZMod q`, has absolute value `√q`. -/
lemma norm_gaussSum_of_isPrimitive (hχ : χ.IsPrimitive) : ‖gaussSum χ stdAddChar‖ = √q := by
  -- Fourier inversion at `-1`: the Gauss sum times its complex conjugate is `q`.
  have h_dft : dft (χ : ZMod q → ℂ) = fun k : ZMod q ↦ χ⁻¹ (-k) * gaussSum χ stdAddChar :=
    funext hχ.fourierTransform_eq_inv_mul_gaussSum
  have h_inversion : dft (dft (χ : ZMod q → ℂ)) (-1) = q := by simp [dft_dft]
  have h_conj : star (gaussSum χ stdAddChar) * gaussSum χ stdAddChar = q := by
    rw [← h_inversion, h_dft, dft_mul_const, dft_comp_neg, star_gaussSum_eq]
    simp [fourierTransform_eq_gaussSum_mulShift, ← AddChar.inv_mulShift]
  have h_sq : ‖gaussSum χ stdAddChar‖ * ‖gaussSum χ stdAddChar‖ = q := by
    simpa using congrArg norm h_conj
  rw [← h_sq, Real.sqrt_mul_self (norm_nonneg _)]

/-- For `0 ≤ t`, `1 - t ^ 2 / 2 ≤ cos t`. -/
private lemma one_sub_sq_div_two_le_cos {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ ↦ Real.cos y - (1 - y ^ 2 / 2)) (-Real.sin x + x) x := by
    have := (Real.hasDerivAt_cos x).sub ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))
    exact this.congr_deriv (by ring)
  have h_mono : MonotoneOn (fun x : ℝ ↦ Real.cos x - (1 - x ^ 2 / 2)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [(hd x).deriv]; linarith [Real.sin_le (le_of_lt (by simpa using hx))]
  simpa using h_mono (Set.mem_Ici.2 le_rfl) ht ht

/-- For `0 ≤ u`, `u - u ^ 3 / 6 ≤ sin u`. -/
private lemma sub_cube_div_six_le_sin {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 6 ≤ Real.sin u := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ ↦ Real.sin y - (y - y ^ 3 / 6))
      (Real.cos x - (1 - x ^ 2 / 2)) x := by
    have := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))
    exact this.congr_deriv (by ring)
  have h_mono : MonotoneOn (fun x : ℝ ↦ Real.sin x - (x - x ^ 3 / 6)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [(hd x).deriv]; linarith [one_sub_sq_div_two_le_cos (le_of_lt (by simpa using hx))]
  simpa using h_mono (Set.mem_Ici.2 le_rfl) hu hu

/-- For `0 ≤ x < π / 2`, `x ≤ tan x`. -/
private lemma le_tan_of_nonneg_of_lt {x : ℝ} (hx0 : 0 ≤ x) (hx : x < π / 2) : x ≤ Real.tan x := by
  have hd (t : ℝ) (ht : t ∈ Set.Ico 0 (π / 2)) :
      HasDerivAt (fun y : ℝ ↦ Real.tan y - y) (1 / Real.cos t ^ 2 - 1) t :=
    (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩).ne').sub
      (hasDerivAt_id t)
  have h_mono : MonotoneOn (fun t : ℝ ↦ Real.tan t - t) (Set.Ico 0 (π / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 (π / 2))
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ico] at ht
        have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
        rw [(hd t ⟨ht.1.le, ht.2⟩).deriv, sub_nonneg, one_le_div (sq_pos_of_pos hcos),
          sq_le_one_iff_abs_le_one]
        exact abs_cos_le_one t
  simpa using h_mono ⟨le_rfl, pi_div_two_pos⟩ ⟨hx0, hx⟩ hx0

/-- Exact derivative of `t ↦ log (tan (t / 2))` on `(0, π)`: `(log (tan (t / 2)))' = 1 / sin t`. -/
private lemma hasDerivAt_log_tan_half {t : ℝ} (ht0 : 0 < t) (htπ : t < π) :
    HasDerivAt (fun y : ℝ ↦ Real.log (Real.tan (y / 2))) (1 / Real.sin t) t := by
  have ht2_pos : 0 < t / 2 := half_pos ht0
  have ht2_lt : t / 2 < π / 2 := div_lt_div_of_pos_right htπ two_pos
  have hcos : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht2_lt⟩
  have hsin : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi ht2_pos (by linarith)
  have h_half : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) t := (hasDerivAt_id' t).div_const 2
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.tan (y / 2))
      ((Real.cos (t / 2) * (1 / 2) * Real.cos (t / 2) -
        Real.sin (t / 2) * (-(Real.sin (t / 2)) * (1 / 2))) / Real.cos (t / 2) ^ 2) t := by
    rw [show (fun y : ℝ ↦ Real.tan (y / 2)) = (fun x ↦ Real.sin (x / 2)) / (fun x ↦ Real.cos (x / 2))
      from funext fun y ↦ Real.tan_eq_sin_div_cos (y / 2)]
    exact h_half.sin.div h_half.cos hcos.ne'
  have htan : Real.tan (t / 2) ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hsin.ne' hcos.ne'
  refine (h1.log htan).congr_deriv ?_
  have h_double : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have := Real.sin_two_mul (t / 2); rwa [mul_div_cancel₀ _ two_ne_zero] at this
  have h_pyth : Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (t / 2)
  rw [h_double, Real.tan_eq_sin_div_cos, div_div_div_eq, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (Real.cos (t / 2) ^ 2 * Real.sin (t / 2)) * h_pyth

/-- For `k ≠ 0` in `ZMod q` and any interval `[M, M + N)`, the exponential sum of `stdAddChar k`
has norm at most `1 / sin (π * k.val / q)`. -/
lemma norm_sum_stdAddChar_pow_Ico_le {k : ZMod q} (hk : k ≠ 0) (M N : ℕ) :
    ‖∑ v ∈ Ico M (M + N), stdAddChar k ^ v‖ ≤ 1 / Real.sin (π * k.val / q) := by
  have hq_pos : (0 : ℝ) < q := mod_cast NeZero.pos q
  have hk_pos : (0 : ℝ) < k.val := mod_cast val_pos.mpr hk
  have hk_lt : (k.val : ℝ) < q := mod_cast k.val_lt
  have h_angle_pos : 0 < π * k.val / q := by positivity
  have h_angle_lt : π * k.val / q < π :=
    (div_lt_iff₀ hq_pos).2 (mul_lt_mul_of_pos_left hk_lt pi_pos)
  have hsin_pos : 0 < Real.sin (π * k.val / q) :=
    Real.sin_pos_of_pos_of_lt_pi h_angle_pos h_angle_lt
  have h_ne : stdAddChar k ≠ 1 := by simpa using injective_stdAddChar.ne hk
  have h_chord : ‖stdAddChar k - 1‖ = 2 * Real.sin (π * k.val / q) := by
    have h_ang : 2 * π * ((k.val : ℝ) / q) / 2 = π * k.val / q := by ring
    rw [stdAddChar_apply, toCircle_eq_circleExp, Circle.coe_exp, mul_comm _ I,
      norm_exp_I_mul_ofReal_sub_one, h_ang, Real.norm_of_nonneg (by positivity)]
  calc ‖∑ v ∈ Ico M (M + N), stdAddChar k ^ v‖
      = ‖stdAddChar k ^ (M + N) - stdAddChar k ^ M‖ / ‖stdAddChar k - 1‖ := by
        rw [geom_sum_Ico h_ne (Nat.le_add_right M N), norm_div]
    _ ≤ (1 + 1) / (2 * Real.sin (π * k.val / q)) := by
        rw [h_chord]
        gcongr
        calc ‖stdAddChar k ^ (M + N) - stdAddChar k ^ M‖
            ≤ ‖stdAddChar k ^ (M + N)‖ + ‖stdAddChar k ^ M‖ := norm_sub_le _ _
          _ = 1 + 1 := by simp [norm_pow, AddChar.norm_apply]
    _ = 1 / Real.sin (π * k.val / q) := by ring

/-- Midpoint convexity bound for `1 / sin` on `(0, π)`: if `0 < h`, `0 < x - h`, and `x + h < π`,
then `2 * h / sin x ≤ log (tan ((x + h) / 2)) - log (tan ((x - h) / 2))`. -/
private lemma two_mul_div_sin_le_diff_log_tan {x h : ℝ} (hh : 0 < h) (hlo : 0 < x - h)
    (hhi : x + h < π) :
    2 * h / Real.sin x ≤
      Real.log (Real.tan ((x + h) / 2)) - Real.log (Real.tan ((x - h) / 2)) := by
  let f (t : ℝ) : ℝ := 1 / Real.sin t
  let df (t : ℝ) : ℝ := -Real.cos t / Real.sin t ^ 2
  have hsin_pos (t : ℝ) (ht : t ∈ Set.Ioo 0 π) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hf_deriv (t : ℝ) (ht : t ∈ Set.Ioo 0 π) : HasDerivAt f (df t) t := by
    have hf_eq : f = fun y : ℝ ↦ (Real.sin y)⁻¹ := funext fun y ↦ one_div _
    rw [hf_eq]
    exact (Real.hasDerivAt_sin t).fun_inv (hsin_pos t ht).ne'
  have hdf_deriv (t : ℝ) (ht : t ∈ Set.Ioo 0 π) :
      HasDerivAt df ((1 + Real.cos t ^ 2) / Real.sin t ^ 3) t := by
    have hsin_ne : Real.sin t ≠ 0 := (hsin_pos t ht).ne'
    have hnum : HasDerivAt (fun y : ℝ ↦ -Real.cos y) (Real.sin t) t := by
      simpa using (Real.hasDerivAt_cos t).fun_neg
    have hden : HasDerivAt (fun y : ℝ ↦ Real.sin y ^ 2) (2 * Real.sin t * Real.cos t) t := by
      simpa [mul_comm, mul_left_comm] using (Real.hasDerivAt_sin t).fun_pow 2
    refine (hnum.fun_div hden (pow_ne_zero 2 hsin_ne)).congr_deriv ?_
    have hpyth := Real.cos_sq_add_sin_sq t
    field_simp [hsin_ne]
    linear_combination hpyth
  have hdf_mono : MonotoneOn df (Set.Ioo 0 π) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo 0 π)
      (fun t ht ↦ (hdf_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' : t ∈ Set.Ioo 0 π := interior_subset ht
        rw [(hdf_deriv t ht').deriv]
        have hsp := hsin_pos t ht'
        positivity
  have hx_mem : x ∈ Set.Ioo 0 π := ⟨by linarith, by linarith⟩
  have h_tangent (t : ℝ) (ht : t ∈ Set.Icc (x - h) (x + h)) :
      f x + df x * (t - x) ≤ f t := by
    have ht_mem : t ∈ Set.Ioo 0 π := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rcases lt_trichotomy t x with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f df hlt
        (fun u hu ↦ (hf_deriv u ⟨by linarith [hu.1, ht_mem.1], by linarith [hu.2, hx_mem.2]⟩).continuousAt.continuousWithinAt)
        (fun u hu ↦ hf_deriv u ⟨by linarith [hu.1, ht_mem.1], by linarith [hu.2, hx_mem.2]⟩)
      have hc_mem : c ∈ Set.Ioo 0 π := ⟨by linarith [hc.1, ht_mem.1], by linarith [hc.2, hx_mem.2]⟩
      have hle : df c ≤ df x := hdf_mono hc_mem hx_mem hc.2.le
      have hdiff : f x - f t = df c * (x - t) := by
        rw [hslope, div_mul_cancel₀ _ (sub_pos.2 hlt).ne']
      nlinarith only [hle, hdiff, hlt]
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f df hgt
        (fun u hu ↦ (hf_deriv u ⟨by linarith [hu.1, hx_mem.1], by linarith [hu.2, ht_mem.2]⟩).continuousAt.continuousWithinAt)
        (fun u hu ↦ hf_deriv u ⟨by linarith [hu.1, hx_mem.1], by linarith [hu.2, ht_mem.2]⟩)
      have hc_mem : c ∈ Set.Ioo 0 π := ⟨by linarith [hc.1, hx_mem.1], by linarith [hc.2, ht_mem.2]⟩
      have hle : df x ≤ df c := hdf_mono hx_mem hc_mem hc.1.le
      have hdiff : f t - f x = df c * (t - x) := by
        rw [hslope, div_mul_cancel₀ _ (sub_pos.2 hgt).ne']
      nlinarith only [hle, hdiff, hgt]
  let F (t : ℝ) : ℝ :=
    Real.log (Real.tan (t / 2)) - (f x * (t - (x - h)) + df x / 2 * ((t - x) ^ 2 - h ^ 2))
  have hF_deriv (t : ℝ) (ht : t ∈ Set.Icc (x - h) (x + h)) :
      HasDerivAt F (f t - (f x + df x * (t - x))) t := by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (Real.tan (y / 2))) (f t) t :=
      hasDerivAt_log_tan_half (t := t) (by linarith [ht.1]) (by linarith [ht.2])
    have h2 : HasDerivAt (fun y : ℝ ↦ f x * (y - (x - h))) (f x) t := by
      simpa using ((hasDerivAt_id' t).sub_const (x - h)).const_mul (f x)
    have h3 : HasDerivAt (fun y : ℝ ↦ df x / 2 * ((y - x) ^ 2 - h ^ 2)) (df x * (t - x)) t := by
      have ha : HasDerivAt (fun y : ℝ ↦ (y - x) ^ 2 - h ^ 2) (2 * (t - x)) t := by
        simpa using (((hasDerivAt_id' t).sub_const x).fun_pow 2).sub_const (h ^ 2)
      exact (ha.const_mul (df x / 2)).congr_deriv (by ring)
    exact h1.fun_sub (h2.fun_add h3)
  have hF_mono : MonotoneOn F (Set.Icc (x - h) (x + h)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' : t ∈ Set.Icc (x - h) (x + h) := interior_subset ht
        rw [(hF_deriv t ht').deriv]
        linarith [h_tangent t ht']
  have hle := hF_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hleft : F (x - h) = Real.log (Real.tan ((x - h) / 2)) := by simp [F]
  have hright : F (x + h) = Real.log (Real.tan ((x + h) / 2)) - 2 * h / Real.sin x := by
    simp only [F, f]; ring
  linarith

/-- Numerical bound `(2 / π) * log (4 / (3 * π)) ≤ -0.538`. -/
private lemma two_div_pi_mul_log_four_div_three_pi_le :
    (2 / π) * Real.log (4 / (3 * π)) ≤ -0.538 := by
  have hpi_gt : (3.1415 : ℝ) < π := by linarith only [Real.pi_gt_d4]
  have hpi_lt : π < (3.142 : ℝ) := by linarith only [Real.pi_lt_d4]
  have he_lt : rexp 1 < (68 / 25 : ℝ) := by linarith only [Real.exp_one_lt_d9]
  have hlog_ge : (11 / 13 : ℝ) ≤ Real.log (3 * π / 4) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have hpow : (rexp (11 / 13 : ℝ)) ^ 13 ≤ (3 * π / 4) ^ 13 := by
      rw [← Real.exp_nat_mul, show (13 : ℕ) * (11 / 13 : ℝ) = (11 : ℕ) * (1 : ℝ) by norm_num,
        Real.exp_nat_mul]
      calc (rexp 1) ^ 11 ≤ (68 / 25 : ℝ) ^ 11 := pow_le_pow_left₀ (exp_nonneg 1) he_lt.le 11
        _ ≤ (40 / 17 : ℝ) ^ 13 := by norm_num
        _ ≤ (3 * π / 4) ^ 13 := pow_le_pow_left₀ (by norm_num) (by linarith only [hpi_gt]) 13
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  rw [show Real.log (4 / (3 * π)) = -Real.log (3 * π / 4) by
    rw [← Real.log_inv, inv_div], mul_neg]
  have h2pi : (2 : ℝ) / 3.142 ≤ 2 / π := div_le_div_of_nonneg_left (by norm_num) pi_pos hpi_lt.le
  have h_mul := mul_le_mul h2pi hlog_ge (by norm_num) (by positivity)
  linarith only [h_mul]

/-- Sharp cosecant sum bound: for `q ≥ 2`,
`q⁻¹ * ∑_{k ∈ (ZMod q) \ {0}} 1 / sin (π * k.val / q) ≤ (2 / π) * log q + 1 / 8`. -/
private lemma inv_mul_sum_inv_sin_le (hq : 2 ≤ q) :
    (q : ℝ)⁻¹ * ∑ k ∈ (univ : Finset (ZMod q)).erase 0, 1 / Real.sin (π * k.val / q) ≤
      (2 / π) * Real.log q + 1 / 8 := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have h_sum_nat : ∑ k ∈ (univ : Finset (ZMod q)).erase 0, 1 / Real.sin (π * k.val / q) =
      ∑ n ∈ Ico 1 q, 1 / Real.sin (π * n / q) :=
    Finset.sum_bij (fun (k : ZMod q) _ ↦ k.val)
      (fun k hk ↦ mem_Ico.2 ⟨val_pos.2 (ne_of_mem_erase hk), k.val_lt⟩)
      (fun _ _ _ _ h ↦ val_injective q h)
      (fun n hn ↦ ⟨(n : ZMod q), mem_erase.2 ⟨fun h0 ↦ by
        have := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (mem_Ico.1 hn).2, ZMod.val_zero] at this
        have := (mem_Ico.1 hn).1; omega, mem_univ _⟩, ZMod.val_natCast_of_lt (mem_Ico.1 hn).2⟩)
      (fun _ _ ↦ rfl)
  rw [h_sum_nat]
  have hpi_gt : (3.1415 : ℝ) < π := by linarith only [Real.pi_gt_d4]
  have hpi_lt : π < (3.142 : ℝ) := by linarith only [Real.pi_lt_d4]
  have he_lt : rexp 1 < (68 / 25 : ℝ) := by linarith only [Real.exp_one_lt_d9]
  have h2pi_ge : (2 : ℝ) / 3.142 ≤ 2 / π := div_le_div_of_nonneg_left (by norm_num) pi_pos hpi_lt.le
  have hlog3_ge : (13 / 12 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have hpow : (rexp (13 / 12 : ℝ)) ^ 12 ≤ (3 : ℝ) ^ 12 := by
      rw [← Real.exp_nat_mul, show (12 : ℕ) * (13 / 12 : ℝ) = (13 : ℕ) * (1 : ℝ) by norm_num,
        Real.exp_nat_mul]
      calc (rexp 1) ^ 13 ≤ (68 / 25 : ℝ) ^ 13 := pow_le_pow_left₀ (exp_nonneg 1) he_lt.le 13
        _ ≤ (3 : ℝ) ^ 12 := by norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
  by_cases hq7 : q < 7
  · interval_cases q
    · have h_eval : ∑ n ∈ Ico (1 : ℕ) 2, 1 / Real.sin (π * (n : ℝ) / (2 : ℕ)) = 1 := by
        rw [show Ico (1 : ℕ) 2 = {1} by decide, Finset.sum_singleton]; norm_num
      rw [h_eval]
      have hlog2 : (0.693 : ℝ) ≤ Real.log ((2 : ℕ) : ℝ) := by
        rw [Nat.cast_ofNat]; linarith only [Real.log_two_gt_d9]
      have h_rhs := mul_le_mul h2pi_ge hlog2 (by norm_num) (by positivity)
      norm_num; linarith only [h_rhs]
    · have h_eval : ∑ n ∈ Ico (1 : ℕ) 3, 1 / Real.sin (π * (n : ℝ) / (3 : ℕ)) = 4 / √3 := by
        rw [show Ico (1 : ℕ) 3 = {1, 2} by decide, Finset.sum_pair (by decide),
          show π * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = π / 3 by norm_num,
          show π * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = π - π / 3 by norm_num; ring,
          Real.sin_pi_sub, Real.sin_pi_div_three]; ring
      rw [h_eval]
      have hsqrt3 : (1.732 : ℝ) < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
      have h_lhs : ((3 : ℕ) : ℝ)⁻¹ * (4 / √3) < 0.77 := by
        rw [Nat.cast_ofNat]
        have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 4) (by norm_num) hsqrt3
        linarith only [this]
      have h_rhs := mul_le_mul h2pi_ge (by simpa using hlog3_ge : (13 / 12 : ℝ) ≤ Real.log ((3 : ℕ) : ℝ))
        (by norm_num) (by positivity)
      linarith only [h_lhs, h_rhs]
    · have h_eval : ∑ n ∈ Ico (1 : ℕ) 4, 1 / Real.sin (π * (n : ℝ) / (4 : ℕ)) = 2 * √2 + 1 := by
        rw [show Ico (1 : ℕ) 4 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
          Finset.sum_pair (by decide),
          show π * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = π / 4 by norm_num,
          show π * ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = π / 2 by norm_num; ring,
          show π * ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = π - π / 4 by norm_num; ring,
          Real.sin_pi_sub, Real.sin_pi_div_four, Real.sin_pi_div_two]
        have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        field_simp [(Real.sqrt_pos.2 two_pos).ne']
        nlinarith only [hsq2]
      rw [h_eval]
      have hsqrt2 : √2 < (1.415 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
      have hlog4 : (1.386 : ℝ) ≤ Real.log ((4 : ℕ) : ℝ) := by
        rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        linarith only [Real.log_two_gt_d9]
      have h_rhs := mul_le_mul h2pi_ge hlog4 (by norm_num) (by positivity)
      rw [Nat.cast_ofNat]
      linarith only [hsqrt2, h_rhs]
    · have h_eval : ∑ n ∈ Ico (1 : ℕ) 5, 1 / Real.sin (π * (n : ℝ) / (5 : ℕ)) =
          2 / Real.sin (π / 5) + 2 / Real.cos (π / 10) := by
        rw [show Ico (1 : ℕ) 5 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_pair (by decide),
          show π * ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = π / 5 by norm_num,
          show π * ((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = π - π / 5 by norm_num; ring,
          show π * ((2 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = π / 2 - π / 10 by norm_num; ring,
          show π * ((3 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = π - (π / 2 - π / 10) by norm_num; ring,
          Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_pi_div_two_sub]; ring
      rw [h_eval]
      have hsin5 : (0.586 : ℝ) ≤ Real.sin (π / 5) := by
        have h1 := sub_cube_div_six_le_sin (by positivity : (0 : ℝ) ≤ π / 5)
        have hlo : (0.6283 : ℝ) ≤ π / 5 := by linarith only [hpi_gt]
        have hhi : π / 5 ≤ (0.6284 : ℝ) := by linarith only [hpi_lt]
        have hcube : (π / 5) ^ 3 ≤ (0.6284 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hhi 3
        linarith only [h1, hlo, hcube]
      have hcos10 : (0.95 : ℝ) ≤ Real.cos (π / 10) := by
        have h1 := one_sub_sq_div_two_le_cos (by positivity : (0 : ℝ) ≤ π / 10)
        have hhi : π / 10 ≤ (0.3142 : ℝ) := by linarith only [hpi_lt]
        have hsq : (π / 10) ^ 2 ≤ (0.3142 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hhi 2
        linarith only [h1, hsq]
      have hd1 : 2 / Real.sin (π / 5) ≤ 2 / 0.586 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsin5
      have hd2 : 2 / Real.cos (π / 10) ≤ 2 / 0.95 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hcos10
      have hlog5 : (8 / 5 : ℝ) ≤ Real.log ((5 : ℕ) : ℝ) := by
        rw [Nat.cast_ofNat, Real.le_log_iff_exp_le (by norm_num)]
        have hpow : (rexp (8 / 5 : ℝ)) ^ 5 ≤ (5 : ℝ) ^ 5 := by
          rw [← Real.exp_nat_mul, show (5 : ℕ) * (8 / 5 : ℝ) = (8 : ℕ) * (1 : ℝ) by norm_num,
            Real.exp_nat_mul]
          calc (rexp 1) ^ 8 ≤ (68 / 25 : ℝ) ^ 8 := pow_le_pow_left₀ (exp_nonneg 1) he_lt.le 8
            _ ≤ (5 : ℝ) ^ 5 := by norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
      have h_rhs := mul_le_mul h2pi_ge hlog5 (by norm_num) (by positivity)
      rw [Nat.cast_ofNat]
      linarith only [hd1, hd2, h_rhs]
    · have h_eval : ∑ n ∈ Ico (1 : ℕ) 6, 1 / Real.sin (π * (n : ℝ) / (6 : ℕ)) = 5 + 4 / √3 := by
        rw [show Ico (1 : ℕ) 6 = {1, 2, 3, 4, 5} by decide, Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
          show π * ((1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = π / 6 by norm_num,
          show π * ((2 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = π / 3 by norm_num; ring,
          show π * ((3 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = π / 2 by norm_num; ring,
          show π * ((4 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = π - π / 3 by norm_num; ring,
          show π * ((5 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = π - π / 6 by norm_num; ring,
          Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_pi_div_six, Real.sin_pi_div_three,
          Real.sin_pi_div_two]; ring
      rw [h_eval]
      have hsqrt3 : (1.732 : ℝ) < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
      have hdiv3 : 4 / √3 < 4 / 1.732 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hsqrt3
      have hlog6 : (1.776 : ℝ) ≤ Real.log ((6 : ℕ) : ℝ) := by
        have hlog2 : (0.693 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
        rw [show ((6 : ℕ) : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
        linarith only [hlog2, hlog3_ge]
      have h_rhs := mul_le_mul h2pi_ge hlog6 (by norm_num) (by positivity)
      rw [Nat.cast_ofNat]
      linarith only [hdiv3, h_rhs]
  · have hq_ge : 7 ≤ q := not_lt.1 hq7
    have hq7r : (7 : ℝ) ≤ q := mod_cast hq_ge
    -- Split off the two symmetric boundary terms `n = 1` and `n = q - 1`.
    have h_split : ∑ n ∈ Ico 1 q, 1 / Real.sin (π * n / q) =
        2 / Real.sin (π / q) + ∑ n ∈ Ico 2 (q - 1), 1 / Real.sin (π * n / q) := by
      have hset : Ico 1 q = insert 1 (insert (q - 1) (Ico 2 (q - 1))) := by
        ext n; simp only [mem_Ico, mem_insert]; omega
      have h1 : 1 ∉ insert (q - 1) (Ico 2 (q - 1)) := by simp only [mem_insert, mem_Ico]; omega
      have h2 : q - 1 ∉ Ico 2 (q - 1) := by simp only [mem_Ico]; omega
      rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, Nat.cast_one, mul_one]
      have hsym : π * ((q - 1 : ℕ) : ℝ) / q = π - π / q := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, mul_sub, sub_div, mul_one,
          mul_div_cancel_right₀ _ hq_pos.ne']
      rw [hsym, Real.sin_pi_sub]; ring
    -- Telescope the middle sum `2 ≤ n ≤ q - 2` by midpoint convexity of `1 / sin` on `(0, π)`.
    let G (k : ℕ) : ℝ := Real.log (Real.tan (π * (2 * (k : ℝ) - 1) / (4 * q)))
    have h_mid_term (n : ℕ) (hn : n ∈ Ico 2 (q - 1)) :
        1 / Real.sin (π * n / q) ≤ (q / π) * (G (n + 1) - G n) := by
      obtain ⟨hn2, hnq⟩ := mem_Ico.1 hn
      have hh : 0 < π / (2 * q) := by positivity
      have hn_ge2 : (2 : ℝ) ≤ n := mod_cast hn2
      have hn_le : (n : ℝ) ≤ q - 2 := by exact_mod_cast (by omega : n ≤ q - 2)
      have hlo : 0 < π * n / q - π / (2 * q) := by
        have : π * n / q - π / (2 * q) = π * (2 * n - 1) / (2 * q) := by field_simp
        rw [this]; exact div_pos (mul_pos pi_pos (by linarith)) (by positivity)
      have hhi : π * n / q + π / (2 * q) < π := by
        have : π - (π * n / q + π / (2 * q)) = π * (2 * q - 2 * n - 1) / (2 * q) := by
          field_simp; ring
        linarith [div_pos (mul_pos pi_pos (by linarith : (0 : ℝ) < 2 * q - 2 * n - 1))
          (by positivity : (0 : ℝ) < 2 * q)]
      have hconv := two_mul_div_sin_le_diff_log_tan hh hlo hhi
      have h_plus : (π * n / q + π / (2 * q)) / 2 = π * (2 * ((n + 1 : ℕ) : ℝ) - 1) / (4 * q) := by
        push_cast; field_simp; ring
      have h_minus : (π * n / q - π / (2 * q)) / 2 = π * (2 * (n : ℝ) - 1) / (4 * q) := by
        field_simp; ring
      rw [h_plus, h_minus] at hconv
      have h_lhs : 2 * (π / (2 * q)) / Real.sin (π * n / q) = (π / q) * (1 / Real.sin (π * n / q)) := by
        field_simp
      rw [h_lhs] at hconv
      have hpiq_pos : 0 < π / q := by positivity
      calc 1 / Real.sin (π * n / q)
          = (q / π) * ((π / q) * (1 / Real.sin (π * n / q))) := by field_simp
        _ ≤ (q / π) * (G (n + 1) - G n) := mul_le_mul_of_nonneg_left hconv (by positivity)
    have h_tele : ∀ k : ℕ, 2 ≤ k → ∑ n ∈ Ico 2 k, (G (n + 1) - G n) = G k - G 2 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
    have h_sym_G : G (q - 1) = -G 2 := by
      dsimp only [G]
      have h_ang : π * (2 * ((q - 1 : ℕ) : ℝ) - 1) / (4 * q) = π / 2 - π * (2 * (2 : ℕ) - 1) / (4 * q) := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Nat.cast_ofNat]
        field_simp [hq_pos.ne']; ring
      rw [h_ang, Real.tan_pi_div_two_sub, Real.log_inv]
    have h_G2_ge : -Real.log (4 * q / (3 * π)) ≤ G 2 := by
      dsimp only [G]
      have h_arg : π * (2 * ((2 : ℕ) : ℝ) - 1) / (4 * q) = 3 * π / (4 * q) := by norm_num; ring
      rw [h_arg, ← Real.log_inv, inv_div]
      have htan_ge : 3 * π / (4 * q) ≤ Real.tan (3 * π / (4 * q)) :=
        le_tan_of_nonneg_of_lt (by positivity)
          ((div_lt_div_iff₀ (by positivity) two_pos).2 (by nlinarith only [pi_pos, hq7r]))
      exact Real.log_le_log (by positivity) htan_ge
    have h_mid : ∑ n ∈ Ico 2 (q - 1), 1 / Real.sin (π * n / q) ≤
        (2 * q / π) * Real.log (4 * q / (3 * π)) := by
      calc ∑ n ∈ Ico 2 (q - 1), 1 / Real.sin (π * n / q)
          ≤ ∑ n ∈ Ico 2 (q - 1), (q / π) * (G (n + 1) - G n) := Finset.sum_le_sum h_mid_term
        _ = (q / π) * (G (q - 1) - G 2) := by rw [← Finset.mul_sum, h_tele (q - 1) (by omega)]
        _ = (2 * q / π) * (-G 2) := by rw [h_sym_G]; ring
        _ ≤ (2 * q / π) * Real.log (4 * q / (3 * π)) :=
            mul_le_mul_of_nonneg_left (by linarith only [h_G2_ge]) (by positivity)
    have h_first : 2 / ((q : ℝ) * Real.sin (π / q)) ≤ 0.661 := by
      have hu_nonneg : 0 ≤ π / q := by positivity
      have hu_le : π / q ≤ 0.449 := (div_le_iff₀ hq_pos).2 (by linarith only [hpi_lt, hq7r])
      have hsin_ge : 0.966 * (π / q) ≤ Real.sin (π / q) := by
        have h1 := sub_cube_div_six_le_sin hu_nonneg
        have h2 : (π / q) ^ 2 ≤ 0.202 :=
          (sq_le_sq' (by linarith only [hu_nonneg]) hu_le).trans (by norm_num)
        have h3 : (π / q) ^ 3 ≤ 0.202 * (π / q) := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right h2 hu_nonneg
        linarith only [h1, h3, hu_nonneg]
      have hqsin_ge : (3.03 : ℝ) ≤ (q : ℝ) * Real.sin (π / q) := by
        have h_mul := mul_le_mul_of_nonneg_left hsin_ge hq_pos.le
        rw [← mul_assoc, mul_comm (q : ℝ), mul_assoc, mul_div_cancel₀ _ hq_pos.ne'] at h_mul
        linarith only [h_mul, hpi_gt]
      exact (div_le_iff₀ (by linarith only [hqsin_ge])).2 (by linarith only [hqsin_ge])
    have h_log_split : Real.log (4 * q / (3 * π)) = Real.log q + Real.log (4 / (3 * π)) := by
      rw [show 4 * (q : ℝ) / (3 * π) = (q : ℝ) * (4 / (3 * π)) by ring,
        Real.log_mul hq_pos.ne' (by positivity)]
    calc (q : ℝ)⁻¹ * ∑ n ∈ Ico 1 q, 1 / Real.sin (π * n / q)
        ≤ (q : ℝ)⁻¹ * (2 / Real.sin (π / q) + (2 * q / π) * Real.log (4 * q / (3 * π))) :=
          mul_le_mul_of_nonneg_left (by linarith only [h_split, h_mid]) (by positivity)
      _ = 2 / ((q : ℝ) * Real.sin (π / q)) + (2 / π) * Real.log (4 * q / (3 * π)) := by
          have hsin_ne : Real.sin (π / q) ≠ 0 :=
            (Real.sin_pos_of_pos_of_lt_pi (by positivity)
              (div_lt_self pi_pos (by linarith only [hq7r]))).ne'
          field_simp [hq_pos.ne', pi_pos.ne', hsin_ne]
      _ = 2 / ((q : ℝ) * Real.sin (π / q)) + (2 / π) * Real.log q +
            (2 / π) * Real.log (4 / (3 * π)) := by rw [h_log_split]; ring
      _ ≤ (2 / π) * Real.log q + 1 / 8 := by
          linarith only [h_first, two_div_pi_mul_log_four_div_three_pi_le]

/-- The sharp Landau–Pólya–Vinogradov inequality for a primitive Dirichlet character `χ` of modulus
`q ≠ 1` on any interval `[M, M + N)`:
`|∑_{v ∈ [M, M + N)} χ v| ≤ √q ((2 / π) log q + 1 / 8)`. -/
lemma norm_sum_le_of_isPrimitive (hχ : χ.IsPrimitive) (hq : q ≠ 1) (M N : ℕ) :
    ‖∑ v ∈ Ico M (M + N), χ v‖ ≤ √q * ((2 / π) * Real.log q + 1 / 8) := by
  have hq2 : 2 ≤ q := by have := NeZero.pos q; omega
  -- Fourier inversion; the Fourier coefficients of `χ` are `χ⁻¹ (-k)` times the Gauss sum.
  have h_expand : ∑ v ∈ Ico M (M + N), χ v = (q : ℂ)⁻¹ * ∑ k : ZMod q,
      (∑ v ∈ Ico M (M + N), stdAddChar k ^ v) * (χ⁻¹ (-k) * gaussSum χ stdAddChar) := by
    conv_lhs => rw [← dft.symm_apply_apply χ]
    simp_rw [invDFT_apply, ← nsmul_eq_mul', AddChar.map_nsmul_eq_pow, ← smul_sum,
      sum_comm (s := Ico M (M + N)), ← sum_smul, hχ.fourierTransform_eq_inv_mul_gaussSum, smul_eq_mul]
  have h_term (k : ZMod q) (hk : k ∈ univ.erase 0) :
      ‖(∑ v ∈ Ico M (M + N), stdAddChar k ^ v) * (χ⁻¹ (-k) * gaussSum χ stdAddChar)‖ ≤
        √q * (1 / Real.sin (π * k.val / q)) := by
    have h_s := norm_sum_stdAddChar_pow_Ico_le (ne_of_mem_erase hk) M N
    rw [norm_mul, norm_mul, norm_gaussSum_of_isPrimitive hχ]
    calc _ ≤ (1 / Real.sin (π * k.val / q)) * (1 * √q) :=
          mul_le_mul h_s (mul_le_mul_of_nonneg_right (χ⁻¹.norm_le_one _) (sqrt_nonneg _))
            (by positivity) ((norm_nonneg _).trans h_s)
      _ = √q * (1 / Real.sin (π * k.val / q)) := by ring
  calc ‖∑ v ∈ Ico M (M + N), χ v‖
      = (q : ℝ)⁻¹ * ‖∑ k ∈ (univ : Finset (ZMod q)).erase 0,
          (∑ v ∈ Ico M (M + N), stdAddChar k ^ v) * (χ⁻¹ (-k) * gaussSum χ stdAddChar)‖ := by
        rw [h_expand, ← sum_erase _ (a := 0) (by simp [map_zero' χ⁻¹ hq]), norm_mul, norm_inv,
          Complex.norm_natCast]
    _ ≤ (q : ℝ)⁻¹ * ∑ k ∈ (univ : Finset (ZMod q)).erase 0,
          (√q * (1 / Real.sin (π * k.val / q))) :=
        mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ h_term) (by positivity)
    _ = √q * ((q : ℝ)⁻¹ * ∑ k ∈ (univ : Finset (ZMod q)).erase 0,
          1 / Real.sin (π * k.val / q)) := by rw [← mul_sum]; ring
    _ ≤ √q * ((2 / π) * Real.log q + 1 / 8) :=
        mul_le_mul_of_nonneg_left (inv_mul_sum_inv_sin_le hq2) (sqrt_nonneg _)

/-- A natural number `r` has at most `2 √r` divisors. -/
lemma card_divisors_le_two_mul_sqrt (r : ℕ) : (#r.divisors : ℝ) ≤ 2 * √r := by
  -- Of two complementary divisors one is at most `√r`.
  have h_sub : r.divisors ⊆ Ioc 0 r.sqrt ∪ (Ioc 0 r.sqrt).image fun d : ℕ ↦ r / d := by
    intro d hd
    obtain ⟨⟨e, rfl⟩, hr⟩ : d ∣ r ∧ r ≠ 0 := mem_divisors.mp hd
    obtain ⟨hd_pos, he_pos⟩ : 0 < d ∧ 0 < e := by simpa [Nat.pos_iff_ne_zero] using hr
    rcases le_sqrt_of_eq_mul (rfl : d * e = d * e) with hd_le | he_le
    · simp [hd_pos, hd_le]
    · exact mem_union_right _
        (mem_image.mpr ⟨e, mem_Ioc.mpr ⟨he_pos, he_le⟩, Nat.mul_div_cancel d he_pos⟩)
  grw [card_le_card h_sub, card_union_le, Finset.card_image_le, ← nat_sqrt_le_real_sqrt]
  simp [two_mul]

omit [NeZero q] in
/-- Möbius sieve: if `χ` mod `q = M * r` is induced by `ψ` mod `M`, then `χ v` is the sum of
`μ d • ψ v` over the common divisors `d` of `v` and `r`. -/
lemma apply_eq_sum_moebius_smul_of_changeLevel_eq {M r : ℕ} {ψ : DirichletCharacter ℂ M}
    (hr : q = M * r) (h_ind : changeLevel ⟨r, hr⟩ ψ = χ) (v : ℕ) :
    χ v = ∑ d ∈ (v.gcd r).divisors, μ d • ψ v := by
  -- The sum of `μ` over the divisors of `n` is `1` for `n = 1` and `0` otherwise.
  rw [← sum_smul, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  show χ v = (if v.gcd r = 1 then 1 else 0 : ℤ) • ψ v
  have h_coprime : IsCoprime (v : ℤ) q ↔ IsCoprime (v : ℤ) M ∧ v.gcd r = 1 := by
    simp only [isCoprime_iff_coprime, hr, coprime_mul_iff_right, ← coprime_iff_gcd_eq_one]
  by_cases hv : IsCoprime (v : ℤ) q
  · have h_eq : χ v = ψ v := by simpa [h_ind] using ψ.changeLevel_eq_cast_of_dvd' ⟨r, hr⟩ hv
    simp [h_eq, (h_coprime.mp hv).2]
  · have hχ_zero : χ v = 0 := by simpa using (χ.apply_eq_zero_iff v).mpr hv
    split_ifs with h_gcd
    · simpa [hχ_zero] using
        ((ψ.apply_eq_zero_iff v).mpr fun h ↦ hv (h_coprime.mpr ⟨h, h_gcd⟩)).symm
    · rw [hχ_zero, zero_smul]

/-- The multiples of `d > 0` in `[a, b)` are the numbers `d * e` with
`(a + d - 1) / d ≤ e < (b + d - 1) / d`. -/
lemma filter_dvd_Ico_eq_image_mul {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    {v ∈ Ico a b | d ∣ v} =
      (Ico ((a + d - 1) / d) ((b + d - 1) / d)).image fun e : ℕ ↦ d * e := by
  ext v
  simp only [mem_filter, mem_image, mem_Ico, dvd_def]
  constructor
  · rintro ⟨⟨hav, hvb⟩, e, rfl⟩
    refine ⟨e, ⟨?_, ?_⟩, rfl⟩
    · rw [Nat.div_le_iff_le_mul_add_pred hd]; omega
    · rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hd, mul_comm (e + 1) d, Nat.mul_add, mul_one]
      omega
  · rintro ⟨e, ⟨he1, he2⟩, rfl⟩
    rw [Nat.div_le_iff_le_mul_add_pred hd] at he1
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hd, mul_comm (e + 1) d, Nat.mul_add, mul_one] at he2
    exact ⟨⟨by omega, by omega⟩, e, rfl⟩

/-- If `χ` mod `q = M * r` is induced by `ψ` mod `M`, then a block sum of `χ` over `[a, b)` is a
combination of block sums of `ψ`, indexed by the divisors `d` of `r`, with coefficients
`μ d * ψ d`. -/
lemma sum_Ico_eq_sum_divisors_of_changeLevel_eq {M r : ℕ} {ψ : DirichletCharacter ℂ M}
    (hr : q = M * r) (h_ind : changeLevel ⟨r, hr⟩ ψ = χ) (a b : ℕ) :
    ∑ v ∈ Ico a b, χ v =
      ∑ d ∈ r.divisors, μ d * ψ d * ∑ e ∈ Ico ((a + d - 1) / d) ((b + d - 1) / d), ψ e := by
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr.symm.trans_ne (NeZero.ne q))
  have h_gcd (v : ℕ) : (v.gcd r).divisors = {d ∈ r.divisors | d ∣ v} := by
    grind [Nat.dvd_gcd_iff]
  calc ∑ v ∈ Ico a b, χ v
      = ∑ v ∈ Ico a b, ∑ d ∈ r.divisors with d ∣ v, μ d • ψ v := by
        simp only [apply_eq_sum_moebius_smul_of_changeLevel_eq hr h_ind, h_gcd]
    _ = ∑ d ∈ r.divisors, ∑ v ∈ Ico a b with d ∣ v, μ d • ψ v := by
        simp only [sum_filter, sum_comm (s := Ico a b)]
    _ = ∑ d ∈ r.divisors, μ d * ψ d * ∑ e ∈ Ico ((a + d - 1) / d) ((b + d - 1) / d), ψ e := by
        refine sum_congr rfl fun d hd ↦ ?_
        rw [filter_dvd_Ico_eq_image_mul (pos_of_mem_divisors hd)]
        simp [mul_sum, mul_assoc, (pos_of_mem_divisors hd).ne']

/-- For every finite set `P` of primes, `3 * 4 ^ #P ≤ 8 * ∏ p ∈ P, p`. -/
private lemma three_mul_four_pow_le_eight_mul_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    3 * 4 ^ P.card ≤ 8 * ∏ p ∈ P, p := by
  classical
  let Q := P.filter (fun p ↦ p = 2 ∨ p = 3)
  let R := P.filter (fun p ↦ ¬(p = 2 ∨ p = 3))
  have h_disj : Disjoint Q R :=
    Finset.disjoint_left.2 fun _ h1 h2 ↦ (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
  have h_union : Q ∪ R = P := by
    ext p; simp only [Q, R, mem_union, mem_filter]; tauto
  have hR_le : 4 ^ R.card ≤ ∏ p ∈ R, p := by
    calc 4 ^ R.card = ∏ _p ∈ R, (4 : ℕ) := (Finset.prod_const 4).symm
      _ ≤ ∏ p ∈ R, p := by
          gcongr with p hp
          have hp_pr : p.Prime := hP p (Finset.mem_filter.1 hp).1
          have hp_ne : ¬(p = 2 ∨ p = 3) := (Finset.mem_filter.1 hp).2
          have hp2 := hp_pr.two_le
          have hp4 : p ≠ 4 := fun h4 ↦ by subst h4; exact (by decide : ¬Nat.Prime 4) hp_pr
          omega
  have hQ_le : 3 * 4 ^ Q.card ≤ 8 * ∏ p ∈ Q, p := by
    have hQ_sub : Q ⊆ {2, 3} := fun p hp ↦ by
      rcases (Finset.mem_filter.1 hp).2 with rfl | rfl <;> simp
    by_cases h2 : 2 ∈ Q <;> by_cases h3 : 3 ∈ Q
    · have hQ_eq : Q = {2, 3} := subset_antisymm hQ_sub (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      rw [hQ_eq]; simp
    · have hQ_eq : Q = {2} := subset_antisymm (fun x hx ↦ by
        have := hQ_sub hx; simp at this ⊢; rcases this with rfl | rfl
        · rfl
        · exact absurd hx h3) (Finset.singleton_subset_iff.2 h2)
      rw [hQ_eq]; simp
    · have hQ_eq : Q = {3} := subset_antisymm (fun x hx ↦ by
        have := hQ_sub hx; simp at this ⊢; rcases this with rfl | rfl
        · exact absurd hx h2
        · rfl) (Finset.singleton_subset_iff.2 h3)
      rw [hQ_eq]; simp
    · have hQ_eq : Q = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun x hx ↦ by
        have := hQ_sub hx; simp at this; rcases this with rfl | rfl <;> contradiction
      rw [hQ_eq]; simp
  rw [← h_union, Finset.card_union_of_disjoint h_disj, pow_add,
    Finset.prod_union h_disj, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul hQ_le hR_le

/-- For every nonzero natural number `r`, `2 ^ (ω(r) - 1) ≤ √r`. -/
lemma two_pow_card_primeFactors_sub_one_le_sqrt {r : ℕ} (hr : r ≠ 0) :
    (2 : ℝ) ^ (r.primeFactors.card - 1) ≤ √r := by
  by_cases h0 : r.primeFactors.card = 0
  · rw [h0, Nat.zero_sub, pow_zero]
    exact (Real.sqrt_one.symm).trans_le (Real.sqrt_le_sqrt (mod_cast Nat.pos_of_ne_zero hr))
  · have h1 := three_mul_four_pow_le_eight_mul_prod_primes r.primeFactors
      fun p hp ↦ Nat.prime_of_mem_primeFactors hp
    have h_prod_le : ∏ p ∈ r.primeFactors, p ≤ r :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hr) (Nat.prod_primeFactors_dvd r)
    have h4 : 4 ^ r.primeFactors.card = 4 * 4 ^ (r.primeFactors.card - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), pow_succ']
    have h_nat : 4 ^ (r.primeFactors.card - 1) ≤ r := by omega
    have h_sq : ((2 : ℝ) ^ (r.primeFactors.card - 1)) ^ 2 ≤ (√r) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg r), ← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact_mod_cast h_nat
    exact le_of_sq_le_sq h_sq (Real.sqrt_nonneg _)

/-- A natural number `r` has at most `(5 / 3) √r` squarefree divisors (`2 ^ ω(r) ≤ √(8 / 3) √r`). -/
private lemma card_squarefree_divisors_le (r : ℕ) :
    (#(r.divisors.filter Squarefree) : ℝ) ≤ (5 / 3 : ℝ) * √r := by
  classical
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have h_card_le : #(r.divisors.filter Squarefree) ≤ 2 ^ r.primeFactors.card := by
    rw [← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn (fun d : ℕ ↦ d.primeFactors) (fun d hd ↦ ?_) ?_
    · rw [Finset.mem_coe, Finset.mem_powerset]
      exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (Finset.mem_filter.1 hd).1) hr0
    · intro d₁ hd₁ d₂ hd₂ h
      dsimp only at h
      have hsq₁ : Squarefree d₁ := (Finset.mem_filter.1 hd₁).2
      have hsq₂ : Squarefree d₂ := (Finset.mem_filter.1 hd₂).2
      rw [← Nat.prod_primeFactors_of_squarefree hsq₁, ← Nat.prod_primeFactors_of_squarefree hsq₂, h]
  have h_prod_le : ∏ p ∈ r.primeFactors, p ≤ r :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) (Nat.prod_primeFactors_dvd r)
  have h_nat : 9 * (#(r.divisors.filter Squarefree)) ^ 2 ≤ 25 * r := by
    have h1 := three_mul_four_pow_le_eight_mul_prod_primes r.primeFactors
      fun p hp ↦ Nat.prime_of_mem_primeFactors hp
    have h2 : (#(r.divisors.filter Squarefree)) ^ 2 ≤ 4 ^ r.primeFactors.card := by
      calc (#(r.divisors.filter Squarefree)) ^ 2 ≤ (2 ^ r.primeFactors.card) ^ 2 :=
            Nat.pow_le_pow_left h_card_le 2
        _ = 4 ^ r.primeFactors.card := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc 9 * (#(r.divisors.filter Squarefree)) ^ 2
        ≤ 3 * (3 * 4 ^ r.primeFactors.card) := by omega
      _ ≤ 3 * (8 * ∏ p ∈ r.primeFactors, p) := Nat.mul_le_mul_left 3 h1
      _ ≤ 24 * r := by omega
      _ ≤ 25 * r := by omega
  have h_sq : ((#(r.divisors.filter Squarefree) : ℝ)) ^ 2 ≤ ((5 / 3 : ℝ) * √r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    have h_natR : (9 : ℝ) * (#(r.divisors.filter Squarefree) : ℝ) ^ 2 ≤ 25 * (r : ℝ) := by
      exact_mod_cast h_nat
    linarith only [h_natR]
  exact le_of_sq_le_sq h_sq (by positivity)

/-- The sharp **Pólya–Vinogradov inequality** on arbitrary intervals `[M, M + N)`: for a
non-principal Dirichlet character `χ` mod `q` one has
`|∑_{v ∈ [M, M + N)} χ v| ≤ (5 / 3) √q ((2 / π) log q + 1 / 8)`. -/
theorem polya_vinogradov (hχ : χ ≠ 1) (M N : ℕ) :
    ‖∑ v ∈ Ico M (M + N), χ v‖ ≤ (5 / 3 : ℝ) * √q * ((2 / π) * Real.log q + 1 / 8) := by
  classical
  obtain ⟨m, hmq, ψ, _, hψ, h_ind⟩ := exists_isPrimitive_changeLevel_eq χ
  obtain ⟨r, hr⟩ := exists_eq_mul_right_of_dvd hmq
  have hm : m ≠ 1 := fun h ↦ hχ (by rw [← h_ind, ψ.level_one' h, map_one])
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_le : (m : ℝ) ≤ q := mod_cast le_of_dvd (NeZero.pos q) hmq
  have h_term (d : ℕ) :
      ‖μ d * ψ d * ∑ e ∈ Ico ((M + d - 1) / d) ((M + N + d - 1) / d), ψ e‖ ≤
        √m * ((2 / π) * Real.log q + 1 / 8) := by
    have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by simpa using mod_cast abs_moebius_le_one (n := d)
    have h_le : (M + d - 1) / d ≤ (M + N + d - 1) / d := Nat.div_le_div_right (by omega)
    have h_sum : ‖∑ e ∈ Ico ((M + d - 1) / d) ((M + N + d - 1) / d), ψ e‖ ≤
        √m * ((2 / π) * Real.log m + 1 / 8) := by
      have h_eq : (M + N + d - 1) / d = (M + d - 1) / d + ((M + N + d - 1) / d - (M + d - 1) / d) :=
        (Nat.add_sub_of_le h_le).symm
      rw [h_eq]
      exact norm_sum_le_of_isPrimitive hψ hm _ _
    have h_log : (2 / π) * Real.log m + 1 / 8 ≤ (2 / π) * Real.log q + 1 / 8 := by
      gcongr
    rw [norm_mul, norm_mul]
    exact (mul_le_mul (mul_le_mul hμ (ψ.norm_le_one d) (norm_nonneg _) zero_le_one) h_sum
      (norm_nonneg _) (by norm_num)).trans
      (by rw [one_mul, one_mul]; exact mul_le_mul_of_nonneg_left h_log (sqrt_nonneg _))
  have h_sf_sum :
      ∑ d ∈ r.divisors, μ d * ψ d * ∑ e ∈ Ico ((M + d - 1) / d) ((M + N + d - 1) / d), ψ e =
        ∑ d ∈ r.divisors.filter Squarefree,
          μ d * ψ d * ∑ e ∈ Ico ((M + d - 1) / d) ((M + N + d - 1) / d), ψ e := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd ↦ ?_).symm
    have hnsq : ¬Squarefree d := fun hsq ↦ hnd (Finset.mem_filter.2 ⟨hd, hsq⟩)
    simp [moebius_eq_zero_of_not_squarefree hnsq]
  calc ‖∑ v ∈ Ico M (M + N), χ v‖
      ≤ #(r.divisors.filter Squarefree) • (√m * ((2 / π) * Real.log q + 1 / 8)) := by
        rw [sum_Ico_eq_sum_divisors_of_changeLevel_eq hr h_ind, h_sf_sum]
        exact (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun d _ ↦ h_term d)
    _ ≤ (5 / 3 : ℝ) * √r * (√m * ((2 / π) * Real.log q + 1 / 8)) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_squarefree_divisors_le r)
          (mul_nonneg (sqrt_nonneg _) (by have := Real.log_nonneg (show (1 : ℝ) ≤ q from mod_cast NeZero.one_le); positivity))
    _ = (5 / 3 : ℝ) * √q * ((2 / π) * Real.log q + 1 / 8) := by
        rw [hr, Nat.cast_mul, Real.sqrt_mul hm_pos.le]; ring

end New

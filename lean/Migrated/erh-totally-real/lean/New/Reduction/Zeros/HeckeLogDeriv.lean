import Lib.Analytic.HalfPlane
import New.Reduction.Zeros.PrimeError

/-!
# Borel–Carathéodory logarithmic-derivative and Gamma-ratio bounds for norm-composed Hecke L-functions

This file provides the analytic half-plane logarithmic-derivative machinery for every number field
`k`, supporting arbitrary zero-free half-planes `Re s > σ_zf` (`0 ≤ σ_zf < 2`):

* `New.norm_entireRayHeckeL_ge_of_one_lt_re`, `New.norm_entireRayHeckeL_ge_of_re_eq_two`: sharp
  unconditional lower bounds on `1 < σ ≤ Re c` (with exact exponent `-∑_v v.q^(-σ)`, eliminating the
  `3/2` factor) for every `IsEntireRayHeckeL k χ L`, derived from the Euler product on `Re s > 1`.
* `New.norm_logDeriv_entireRayHeckeL_le_of_two_le_re`: unconditional bound
  `‖logDeriv L s‖ ≤ 3 / 4 * [k : ℚ] + 1` for `2 ≤ s.re`.
* `New.norm_gamma_div_gamma_le_of_im_eq_neg`, `New.norm_gammaℝ_div_gammaℝ_le_on_line`,
  `New.norm_gammaℂ_div_gammaℂ_le_on_line`: polynomial upper bounds in `1 + |s.im|` for the
  reflected real and complex Gamma factors on arbitrary negative vertical lines `s.re = -δ`
  (`0 < δ`), proved via the Beta integral and ascending Pochhammer shift (for Phragmén–Lindelöf
  convexity).
* `New.norm_logDeriv_entireRayHeckeL_le_of_re_ge`: from half-plane nonvanishing
  (`σ_zf < s.re → L s ≠ 0`, `0 ≤ σ_zf < 2`) and polynomial vertical-strip growth on
  `σ_zf ≤ s.re ≤ 4`, deduce `‖logDeriv L s‖ ≤ C * log (2 + |s.im|)` on `σ₀ ≤ s.re` for every
  `σ_zf < σ₀`.

## Superseded transitional declarations

The former norm-twist-only bounds `norm_entireNormHeckeL_ge_of_re_eq_two`,
`norm_logDeriv_entireNormHeckeL_le_of_re_ge`, `eventually_norm_logDeriv_entireNormHeckeL_le`, and
`eventually_norm_logDeriv_entireNormHeckeL_le_uncond` are strictly superseded by the arbitrary
`RayClassCharacter k m` theorems `New.norm_entireRayHeckeL_ge_of_re_eq_two` and
`New.norm_logDeriv_entireRayHeckeL_le_of_re_ge` (together with
unconditional `New.norm_entireRayHeckeL_le_poly_uniform` in `HeckeConvexity.lean` and
`New.exists_entire_rayHeckeL_ne_zero_of_re_gt` in `HeckeHalfPlane.lean`) and the explicit-constant
disc bound `New.norm_logDeriv_entireNormHeckeL_le_near_one_of_strip_poly` (`‖s - 1‖ ≤ 1 / 64`,
`SplitPrimeWindows.lean`).
-/

noncomputable section

open Complex Real Set Filter Topology MeasureTheory Metric DirichletCharacter ArithmeticFunction
  vonMangoldt LSeries NumberField
open scoped Classical ComplexConjugate

namespace New

/-! ### Unconditional right-half-plane bounds for `IsEntireRayHeckeL` over any number field -/

/-- Sharp unconditional lower bound on any right half-plane `1 < σ ≤ Re c` for every
`IsEntireRayHeckeL k χ L` with `∀ I, ‖χ I‖ ≤ 1`, uniform in `m`, `χ`, and `c`:
`min (σ - 1) 1 * exp (-∑' v, v.q ^ (-σ)) ≤ ‖L c‖` (using `Re (log (1 + w)) = log ‖1 + w‖ ≤ ‖w‖`). -/
lemma norm_entireRayHeckeL_ge_of_one_lt_re {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    {χ : DedekindZetaZeroFree.RayClassCharacter k m} (hχ : ∀ I : Ideal (𝓞 k), ‖χ I‖ ≤ 1)
    {L : ℂ → ℂ} (hL : IsEntireRayHeckeL k χ L) {σ : ℝ} (hσ : 1 < σ) {c : ℂ} (hc : σ ≤ c.re) :
    min (σ - 1) 1 * rexp (-∑' v : FinPlace k, (v.q : ℝ) ^ (-σ)) ≤ ‖L c‖ := by
  rw [hL.eq_exp_neg_tsum_log hχ (hσ.trans_le hc), norm_mul, Complex.norm_exp]
  have h_pref : min (σ - 1) 1 ≤ ‖if χ.IsPrincipal then c - 1 else 1‖ := by
    split_ifs
    · exact (min_le_left _ _).trans <|
        (by simp; linarith : σ - 1 ≤ (c - 1).re).trans (re_le_norm _)
    · simp
  have h_sum_q : Summable fun v : FinPlace k ↦ (v.q : ℝ) ^ (-σ) :=
    (summable_absNorm_rpow (K := k) hσ).comp_injective
      IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
  have h_w (v : FinPlace k) :
      ‖-(χ v.asIdeal * (v.q : ℂ) ^ (-c))‖ ≤ (v.q : ℝ) ^ (-σ) := by
    have hq_pos : 0 < v.q := zero_lt_one.trans v.one_lt_q
    rw [norm_neg, norm_mul, Complex.norm_natCast_cpow_of_pos hq_pos, neg_re]
    calc ‖χ v.asIdeal‖ * (v.q : ℝ) ^ (-c.re)
        ≤ 1 * (v.q : ℝ) ^ (-σ) :=
          mul_le_mul (hχ v.asIdeal)
            (Real.rpow_le_rpow_of_exponent_le (mod_cast v.one_lt_q.le) (by linarith))
            (by positivity) zero_le_one
      _ = (v.q : ℝ) ^ (-σ) := one_mul _
  have h_half (v : FinPlace k) : ‖-(χ v.asIdeal * (v.q : ℂ) ^ (-c))‖ ≤ 1 / 2 :=
    (h_w v).trans <| (Real.rpow_le_rpow_of_exponent_le (mod_cast v.one_lt_q.le)
      (by linarith : -σ ≤ -1)).trans <| by
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ two_pos (mod_cast v.one_lt_q)
  have h_log_summ : Summable fun v : FinPlace k ↦
      Complex.log (1 + -(χ v.asIdeal * (v.q : ℂ) ^ (-c))) :=
    (h_sum_q.mul_left (3 / 2)).of_norm_bounded fun v ↦
      (Complex.norm_log_one_add_half_le_self (h_half v)).trans
        (mul_le_mul_of_nonneg_left (h_w v) (by norm_num))
  have h_re_term (v : FinPlace k) :
      (Complex.log (1 + -(χ v.asIdeal * (v.q : ℂ) ^ (-c)))).re ≤ (v.q : ℝ) ^ (-σ) := by
    set w : ℂ := -(χ v.asIdeal * (v.q : ℂ) ^ (-c))
    have h1w_pos : 0 < ‖(1 : ℂ) + w‖ := by
      have h1 : 1 - ‖w‖ ≤ ‖(1 : ℂ) - (-w)‖ := by simpa using norm_sub_norm_le (1 : ℂ) (-w)
      rw [sub_neg_eq_add] at h1
      linarith [h_half v]
    rw [Complex.log_re]
    calc Real.log ‖(1 : ℂ) + w‖
        ≤ Real.log (1 + ‖w‖) :=
          Real.log_le_log h1w_pos ((norm_add_le (1 : ℂ) w).trans_eq (by rw [norm_one]))
      _ ≤ ‖w‖ := by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + ‖w‖)]
      _ ≤ (v.q : ℝ) ^ (-σ) := h_w v
  have h_re_tsum :
      (∑' v : FinPlace k, Complex.log (1 + -(χ v.asIdeal * (v.q : ℂ) ^ (-c)))).re ≤
        ∑' v : FinPlace k, (v.q : ℝ) ^ (-σ) := by
    rw [Complex.re_tsum h_log_summ]
    exact (Complex.reCLM.summable h_log_summ).tsum_le_tsum h_re_term h_sum_q
  have h_re_ge : -∑' v : FinPlace k, (v.q : ℝ) ^ (-σ) ≤
      (-∑' v : FinPlace k, Complex.log (1 + -(χ v.asIdeal * (v.q : ℂ) ^ (-c)))).re := by
    rw [neg_re]; linarith
  exact mul_le_mul h_pref (Real.exp_le_exp.2 h_re_ge) (Real.exp_pos _).le (norm_nonneg _)

/-- Sharp unconditional lower bound on the half-plane `2 ≤ Re c` for every
`IsEntireRayHeckeL k χ L` with `∀ I, ‖χ I‖ ≤ 1`, uniform in `m`, `χ`, and `c`:
`exp (-∑' v, v.q ^ (-2)) ≤ ‖L c‖`. -/
lemma norm_entireRayHeckeL_ge_of_re_eq_two {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    {χ : DedekindZetaZeroFree.RayClassCharacter k m} (hχ : ∀ I : Ideal (𝓞 k), ‖χ I‖ ≤ 1)
    {L : ℂ → ℂ} (hL : IsEntireRayHeckeL k χ L) {c : ℂ} (hc : 2 ≤ c.re) :
    rexp (-∑' v : FinPlace k, (v.q : ℝ) ^ (-2 : ℝ)) ≤ ‖L c‖ := by
  simpa [show min ((2 : ℝ) - 1) 1 = 1 by norm_num] using
    norm_entireRayHeckeL_ge_of_one_lt_re hχ hL (σ := 2) (by norm_num) hc

/-- Unconditional right-half-plane logarithmic-derivative bound for any narrow ray-class character
`χ` with `∀ I, ‖χ I‖ ≤ 1`: `‖logDeriv L s‖ ≤ 3 / 4 * [k : ℚ] + 1` for `2 ≤ s.re`. -/
lemma norm_logDeriv_entireRayHeckeL_le_of_two_le_re {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} {χ : DedekindZetaZeroFree.RayClassCharacter k m}
    (hχ : ∀ I : Ideal (𝓞 k), ‖χ I‖ ≤ 1) {L : ℂ → ℂ} (hL : IsEntireRayHeckeL k χ L)
    {s : ℂ} (hs : 2 ≤ s.re) :
    ‖logDeriv L s‖ ≤ 3 / 4 * (Module.finrank ℚ k : ℝ) + 1 := by
  have hs_one : 1 < s.re := by linarith
  have h_hasSum := hL.LSeriesHasSum_vonMangoldtRay hχ hs_one
  set d : ℝ := (Module.finrank ℚ k : ℝ)
  have hd_nonneg : 0 ≤ d := Nat.cast_nonneg _
  obtain ⟨h_summ, h_tsum⟩ := tsum_vonMangoldt_div_sq_le
  have h_term (n : ℕ) :
      ‖LSeries.term (vonMangoldtRay k χ) s n‖ ≤ d * (vonMangoldt n / (n : ℝ) ^ 2) := by
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · simp [hn]
    · have hpow : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hn)) hs
      rw [← Real.rpow_natCast (n : ℝ) 2, Nat.cast_ofNat]
      calc ‖vonMangoldtRay k χ n‖ / (n : ℝ) ^ s.re
          ≤ vonMangoldtK k n / (n : ℝ) ^ s.re :=
            div_le_div_of_nonneg_right (norm_vonMangoldtRay_le k (fun v ↦ hχ v.asIdeal) n) (by positivity)
        _ ≤ (d * vonMangoldt n) / (n : ℝ) ^ (2 : ℝ) := by
            gcongr
            exact vonMangoldtK_le_finrank_mul_vonMangoldt k n
        _ = d * (vonMangoldt n / (n : ℝ) ^ (2 : ℝ)) := by ring
  have h_series_le :
      ‖(if χ.IsPrincipal then (1 : ℂ) else 0) / (s - 1) - logDeriv L s‖ ≤ 3 / 4 * d := by
    have h_eq_L : LSeries (vonMangoldtRay k χ) s =
        (if χ.IsPrincipal then (1 : ℂ) else 0) / (s - 1) - logDeriv L s :=
      h_hasSum.LSeries_eq
    rw [← h_eq_L, LSeries]
    calc ‖∑' n : ℕ, LSeries.term (vonMangoldtRay k χ) s n‖
        ≤ ∑' n : ℕ, d * (vonMangoldt n / (n : ℝ) ^ 2) :=
          tsum_of_norm_bounded (h_summ.mul_left d).hasSum h_term
      _ = d * ∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ 2 := tsum_mul_left
      _ ≤ d * (3 / 4) := mul_le_mul_of_nonneg_left h_tsum hd_nonneg
      _ = 3 / 4 * d := mul_comm _ _
  have h_pole_le : ‖(if χ.IsPrincipal then (1 : ℂ) else 0) / (s - 1)‖ ≤ 1 := by
    split_ifs
    · rw [one_div, norm_inv]
      exact inv_le_one_of_one_le₀ ((by rw [sub_re, one_re]; linarith : (1 : ℝ) ≤ (s - 1).re).trans
        (re_le_norm _))
    · simp
  have h_eq : logDeriv L s =
      (if χ.IsPrincipal then (1 : ℂ) else 0) / (s - 1) -
        ((if χ.IsPrincipal then (1 : ℂ) else 0) / (s - 1) - logDeriv L s) := by ring
  rw [h_eq]
  exact (norm_sub_le _ _).trans (by linarith)

/-! ### Polynomial bounds for reflected real and complex Gamma ratios on vertical lines -/

private lemma norm_betaIntegral_le_of_re {u : ℂ} {d a : ℝ} (ha : 0 < a) (hau : a ≤ u.re)
    (hd : 1 ≤ d) : ‖Complex.betaIntegral u (d : ℂ)‖ ≤ 1 / a := by
  rw [Complex.betaIntegral]
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hg : IntervalIntegrable (fun x : ℝ ↦ x ^ (a - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine (intervalIntegral.norm_integral_le_of_norm_le h01 ?_ hg).trans ?_
  · refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [norm_mul]
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have h1 : ‖(x : ℂ) ^ (u - 1)‖ ≤ x ^ (a - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by simp only [sub_re, one_re]; linarith)
    have h2 : ‖(1 - (x : ℂ)) ^ ((d : ℂ) - 1)‖ ≤ 1 := by
      rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring]
      rcases eq_or_lt_of_le (sub_nonneg.2 hx1) with h0 | hpos
      · rw [← h0, Complex.ofReal_zero]
        by_cases hd1 : (d : ℂ) - 1 = 0
        · simp [hd1]
        · rw [Complex.zero_cpow hd1]; simp
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        exact Real.rpow_le_one hpos.le (by linarith)
          (by simp only [sub_re, ofReal_re, one_re]; linarith)
    exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  · rw [integral_rpow (Or.inl (by linarith : -1 < a - 1)), sub_add_cancel, Real.one_rpow,
      Real.zero_rpow ha.ne', sub_zero]

private lemma ascPochhammer_eval_prod (N : ℕ) (z : ℂ) :
    (ascPochhammer ℂ N).eval z = ∏ j ∈ Finset.range N, (z + (j : ℂ)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, Finset.prod_range_succ]
    congr 1; simp

/-- **General Beta-integral reflected Gamma ratio bound.** For any `u, v : ℂ` with `u.im = -v.im`,
`a ≤ u.re ≤ b` (`0 < a`), and `|v.re| ≤ B`, there exist `C > 0` and `N : ℕ` depending only on
`(a, b, B)` such that `‖Gamma u / Gamma v‖ ≤ C * (1 + |v.im|) ^ N`. This handles both
`Gamma (1 - s) / Gamma s` (complex places) and `Gamma ((1 - s + e)/2) / Gamma ((s + e)/2)`
(real places, `e ∈ {0, 1}`). -/
lemma norm_gamma_div_gamma_le_of_im_eq_neg {a b B : ℝ} (ha : 0 < a) (hab : a ≤ b) (hB : 0 ≤ B) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ u v : ℂ,
      u.im = -v.im → a ≤ u.re → u.re ≤ b → |v.re| ≤ B →
        ‖Complex.Gamma u / Complex.Gamma v‖ ≤ C * (1 + |v.im|) ^ N := by
  set N : ℕ := Nat.ceil (b + B + 2) with hN_def
  have hN : b + B + 2 ≤ (N : ℝ) := Nat.le_ceil _
  set K : ℝ := B + (N : ℝ) + 1
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith [Nat.cast_nonneg (α := ℝ) N]
  refine ⟨(1 / a) * K ^ N + 1, N, by positivity, fun u v him hua hub hvB ↦ ?_⟩
  by_cases hpole : ∃ k : ℕ, v = -(k : ℂ)
  · obtain ⟨k, rfl⟩ := hpole
    rw [Complex.Gamma_neg_nat_eq_zero, div_zero, norm_zero]
    positivity
  · push Not at hpole
    have hPne : (ascPochhammer ℂ N).eval v ≠ 0 := by
      rw [ascPochhammer_eval_prod]
      exact Finset.prod_ne_zero_iff.2 fun j _ h ↦ hpole j (eq_neg_iff_add_eq_zero.2 h)
    have hGne : Complex.Gamma v ≠ 0 := Complex.Gamma_ne_zero hpole
    have hv_lo : -B ≤ v.re := (abs_le.1 hvB).1
    have hv_hi : v.re ≤ B := (abs_le.1 hvB).2
    set d : ℝ := v.re + (N : ℝ) - u.re with hd_def
    have hd2 : 2 ≤ d := by rw [hd_def]; linarith
    have hd0 : 0 < d := by linarith
    have hu0 : 0 < u.re := ha.trans_le hua
    have hGvN : Complex.Gamma (v + (N : ℂ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp only [add_re, natCast_re]; linarith)
    have hG1 : Complex.Gamma v = Complex.Gamma (v + (N : ℂ)) / (ascPochhammer ℂ N).eval v := by
      rw [eq_div_iff hPne, mul_comm, ← Complex.Gamma_add_nat_div_Gamma_eq v hpole,
        div_mul_cancel₀ _ hGne]
    have hratio : Complex.Gamma u / Complex.Gamma v =
        Complex.Gamma u / Complex.Gamma (v + (N : ℂ)) * (ascPochhammer ℂ N).eval v := by
      rw [hG1]; field_simp
    have hconj : conj (v + (N : ℂ)) = u + (d : ℂ) := by
      rw [hd_def]
      apply Complex.ext <;> simp [him]
    have hnormG : ‖Complex.Gamma (v + (N : ℂ))‖ = ‖Complex.Gamma (u + (d : ℂ))‖ := by
      rw [← Complex.norm_conj (Complex.Gamma (v + (N : ℂ))),
        ← Complex.Gamma_conj (v + (N : ℂ)), hconj]
    have hGud : Complex.Gamma (u + (d : ℂ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp only [add_re, ofReal_re]; linarith)
    have hGd : Complex.Gamma (d : ℂ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simpa using hd0)
    have hkey : Complex.Gamma u / Complex.Gamma (u + (d : ℂ)) =
        Complex.betaIntegral u (d : ℂ) / Complex.Gamma (d : ℂ) := by
      rw [eq_div_iff hGd, div_mul_eq_mul_div, Complex.Gamma_mul_Gamma_eq_betaIntegral hu0 hd0,
        mul_div_cancel_left₀ _ hGud]
    have hratio2 : ‖Complex.Gamma u / Complex.Gamma (v + (N : ℂ))‖ ≤ 1 / a := by
      rw [norm_div, hnormG, ← norm_div, hkey, norm_div]
      have hB_le : ‖Complex.betaIntegral u (d : ℂ)‖ ≤ 1 / a :=
        norm_betaIntegral_le_of_re ha hua (by linarith)
      have hGd1 : 1 ≤ ‖Complex.Gamma (d : ℂ)‖ := by
        rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg
          (Real.Gamma_pos_of_pos hd0).le]
        exact Real.Gamma_two.symm.trans_le
          (Real.Gamma_strictMonoOn_Ici.monotoneOn (by norm_num : (2 : ℝ) ∈ Set.Ici 2) hd2 hd2)
      exact (div_le_self (norm_nonneg _) hGd1).trans hB_le
    have hP_le : ‖(ascPochhammer ℂ N).eval v‖ ≤ K ^ N * (1 + |v.im|) ^ N := by
      rw [ascPochhammer_eval_prod, norm_prod, ← mul_pow]
      calc ∏ j ∈ Finset.range N, ‖v + (j : ℂ)‖
          ≤ ∏ _j ∈ Finset.range N, (K * (1 + |v.im|)) := by
            gcongr with j hj
            have hjN : (j : ℝ) ≤ N := Nat.cast_le.2 (Finset.mem_range.1 hj).le
            have hre : |v.re + (j : ℝ)| ≤ B + N := by
              calc |v.re + (j : ℝ)| ≤ |v.re| + |(j : ℝ)| := abs_add_le _ _
                _ = |v.re| + (j : ℝ) := by simp only [Nat.abs_cast]
                _ ≤ B + N := add_le_add hvB hjN
            calc ‖v + (j : ℂ)‖ ≤ |(v + (j : ℂ)).re| + |(v + (j : ℂ)).im| :=
                  Complex.norm_le_abs_re_add_abs_im _
              _ = |v.re + (j : ℝ)| + |v.im| := by simp
              _ ≤ K + |v.im| := by dsimp only [K]; linarith
              _ ≤ K * (1 + |v.im|) := by nlinarith only [hK1, abs_nonneg v.im]
        _ = (K * (1 + |v.im|)) ^ N := by rw [Finset.prod_const, Finset.card_range]
    calc ‖Complex.Gamma u / Complex.Gamma v‖
        = ‖Complex.Gamma u / Complex.Gamma (v + (N : ℂ))‖ * ‖(ascPochhammer ℂ N).eval v‖ := by
          rw [hratio, norm_mul]
      _ ≤ (1 / a) * (K ^ N * (1 + |v.im|) ^ N) :=
          mul_le_mul hratio2 hP_le (norm_nonneg _) (by positivity)
      _ = ((1 / a) * K ^ N) * (1 + |v.im|) ^ N := by ring
      _ ≤ ((1 / a) * K ^ N + 1) * (1 + |v.im|) ^ N := by gcongr; linarith

/-- Reflected real Gamma ratio bound on any negative vertical line `s.re = -δ` (`0 < δ`,
`0 ≤ e ≤ 1`): `‖Gammaℝ (1 - s + e) / Gammaℝ (s + e)‖ ≤ C * (1 + |s.im|) ^ N`. -/
lemma norm_gammaℝ_div_gammaℝ_le_on_line {δ : ℝ} (hδ : 0 < δ) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ s : ℂ, s.re = -δ →
      ‖Complex.Gammaℝ (1 - s + (e : ℂ)) / Complex.Gammaℝ (s + (e : ℂ))‖ ≤
        C * (1 + |s.im|) ^ N := by
  obtain ⟨C₀, N, hC₀, hG⟩ :=
    norm_gamma_div_gamma_le_of_im_eq_neg (a := 1 / 2) (b := 1 + δ / 2) (B := (δ + 1) / 2)
      (by norm_num) (by linarith) (by linarith)
  refine ⟨C₀ * Real.pi ^ (-(1 / 2 : ℝ) - δ), N, by positivity, fun s hs ↦ ?_⟩
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hcpow : (Real.pi : ℂ) ^ (-(1 - s + (e : ℂ)) / 2) /
      (Real.pi : ℂ) ^ (-(s + (e : ℂ)) / 2) = (Real.pi : ℂ) ^ (s - 1 / 2) := by
    rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hpi_ne]
    congr 1; ring
  have hdecomp : Complex.Gammaℝ (1 - s + (e : ℂ)) / Complex.Gammaℝ (s + (e : ℂ)) =
      (Real.pi : ℂ) ^ (s - 1 / 2) *
        (Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)) := by
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, ← div_mul_div_comm, hcpow]
  rw [hdecomp, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hre_pi : (s - 1 / 2).re = -(1 / 2 : ℝ) - δ := by simp [hs]; ring
  rw [hre_pi]
  have h_gam := hG ((1 - s + (e : ℂ)) / 2) ((s + (e : ℂ)) / 2)
    (by simp; ring) (by simp [hs]; linarith) (by simp [hs]; linarith)
    (by simp [hs, abs_le]; constructor <;> linarith)
  have h_im : |((s + (e : ℂ)) / 2).im| ≤ |s.im| := by
    simp only [div_ofNat_im, add_im, ofReal_im, add_zero, abs_div, Nat.abs_ofNat]
    linarith [abs_nonneg s.im]
  calc Real.pi ^ (-(1 / 2 : ℝ) - δ) *
        ‖Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)‖
      ≤ Real.pi ^ (-(1 / 2 : ℝ) - δ) * (C₀ * (1 + |((s + (e : ℂ)) / 2).im|) ^ N) :=
        mul_le_mul_of_nonneg_left h_gam (by positivity)
    _ ≤ Real.pi ^ (-(1 / 2 : ℝ) - δ) * (C₀ * (1 + |s.im|) ^ N) := by gcongr
    _ = C₀ * Real.pi ^ (-(1 / 2 : ℝ) - δ) * (1 + |s.im|) ^ N := by ring

/-- Reflected complex Gamma ratio bound on any negative vertical line `s.re = -δ` (`0 < δ`):
`‖Gammaℂ (1 - s) / Gammaℂ s‖ ≤ C * (1 + |s.im|) ^ N`. -/
lemma norm_gammaℂ_div_gammaℂ_le_on_line {δ : ℝ} (hδ : 0 < δ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ s : ℂ, s.re = -δ →
      ‖Complex.Gammaℂ (1 - s) / Complex.Gammaℂ s‖ ≤ C * (1 + |s.im|) ^ N := by
  obtain ⟨C₀, N, hC₀, hG⟩ :=
    norm_gamma_div_gamma_le_of_im_eq_neg (a := 1) (b := 1 + δ) (B := δ)
      one_pos (by linarith) hδ.le
  refine ⟨C₀ * (2 * Real.pi) ^ (-(1 : ℝ) - 2 * δ), N, by positivity, fun s hs ↦ ?_⟩
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) / (2 * (Real.pi : ℂ)) ^ (-s) =
      (2 * (Real.pi : ℂ)) ^ (2 * s - 1) := by
    rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_add _ _ h2pi_ne]
    congr 1; ring
  have hdecomp : Complex.Gammaℂ (1 - s) / Complex.Gammaℂ s =
      (2 * (Real.pi : ℂ)) ^ (2 * s - 1) * (Complex.Gamma (1 - s) / Complex.Gamma s) := by
    rw [Complex.Gammaℂ_def, Complex.Gammaℂ_def, ← div_mul_div_comm,
      mul_div_mul_left _ _ two_ne_zero, hcpow]
  rw [hdecomp, norm_mul, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hre : (2 * s - 1).re = -(1 : ℝ) - 2 * δ := by simp [hs]; ring
  rw [hre]
  have h_gam := hG (1 - s) s (by simp) (by simp [hs]; linarith) (by simp [hs])
    (by simp [hs, abs_of_pos hδ])
  calc (2 * Real.pi) ^ (-(1 : ℝ) - 2 * δ) * ‖Complex.Gamma (1 - s) / Complex.Gamma s‖
      ≤ (2 * Real.pi) ^ (-(1 : ℝ) - 2 * δ) * (C₀ * (1 + |s.im|) ^ N) :=
        mul_le_mul_of_nonneg_left h_gam (by positivity)
    _ = C₀ * (2 * Real.pi) ^ (-(1 : ℝ) - 2 * δ) * (1 + |s.im|) ^ N := by ring

/-! ### Logarithmic-derivative bound on `Re s ≥ σ₀ > σ_zf` (`0 ≤ σ_zf < 2`) -/

/-- **Borel–Carathéodory logarithmic-derivative bound over any number field `k` for ANY
narrow ray-class character `χ` (`∀ I, ‖χ I‖ ≤ 1`) and ANY zero-free half-plane
`Re s > σ_zf` (`0 ≤ σ_zf < 2`).** -/
theorem norm_logDeriv_entireRayHeckeL_le_of_re_ge {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} {χ : DedekindZetaZeroFree.RayClassCharacter k m}
    (hχ : ∀ I : Ideal (𝓞 k), ‖χ I‖ ≤ 1) {L : ℂ → ℂ} (hL : IsEntireRayHeckeL k χ L)
    {σ_zf : ℝ} (hσ_zf : 0 ≤ σ_zf) (hσ_zf_lt : σ_zf < 2)
    (h_nz : ∀ s : ℂ, σ_zf < s.re → L s ≠ 0)
    (h_poly : ∃ (C₀ : ℝ) (A : ℕ), 0 < C₀ ∧
      ∀ w : ℂ, σ_zf ≤ w.re → w.re ≤ 4 → ‖L w‖ ≤ C₀ * (2 + |w.im|) ^ A)
    {σ₀ : ℝ} (hσ₀ : σ_zf < σ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, σ₀ ≤ s.re →
      L s ≠ 0 ∧ ‖logDeriv L s‖ ≤ C * Real.log (2 + |s.im|) := by
  obtain ⟨C₀, A, hC₀, hC₀_bound⟩ := h_poly
  set σ₁ : ℝ := min σ₀ 2
  have hσ₁ : σ_zf < σ₁ := lt_min hσ₀ hσ_zf_lt
  set R' : ℝ := 2 - σ_zf with hR'_def
  set R : ℝ := 2 - (σ₁ + σ_zf) / 2 with hR_def
  have hR_pos : 0 < R := by rw [hR_def]; linarith [min_le_right σ₀ 2]
  have hRR' : R < R' := by rw [hR_def, hR'_def]; linarith
  set δ : ℝ := (σ₁ - σ_zf) / 2 with hδ_def
  have hδ_pos : 0 < δ := by rw [hδ_def]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c_low : ℝ := rexp (-∑' v : FinPlace k, (v.q : ℝ) ^ (-2 : ℝ))
  have hc_low_pos : 0 < c_low := Real.exp_pos _
  set B_ratio : ℝ := max 2 (C₀ * (2 : ℝ) ^ A / c_low)
  have hB_ge : 2 ≤ B_ratio := le_max_left _ _
  set K : ℕ := Nat.ceil (Real.log B_ratio / Real.log 2) + 1
  have h2K : B_ratio ≤ (2 : ℝ) ^ K := by
    have hlogB : Real.log B_ratio ≤ (K : ℝ) * Real.log 2 := by
      have hceil : Real.log B_ratio / Real.log 2 ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      exact (div_le_iff₀ hlog2).1 hceil
    rw [← Real.exp_log (by linarith : (0 : ℝ) < B_ratio), ← Real.rpow_natCast,
      Real.rpow_def_of_pos two_pos, mul_comm]
    exact Real.exp_le_exp.2 hlogB
  set D : ℝ := 3 / 4 * (Module.finrank ℚ k : ℝ) + 1
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  set C : ℝ := max (D / Real.log 2) (2 * ((A + K : ℕ) : ℝ) * R / δ ^ 2)
  refine ⟨C, lt_of_lt_of_le (div_pos hD_pos hlog2) (le_max_left _ _), fun s hs ↦ ?_⟩
  have h_ne : L s ≠ 0 := h_nz s (hσ₀.trans_le hs)
  refine ⟨h_ne, ?_⟩
  have h_arg_ge : (2 : ℝ) ≤ 2 + |s.im| := by linarith [abs_nonneg s.im]
  have h_log_ge : Real.log 2 ≤ Real.log (2 + |s.im|) := Real.log_le_log two_pos h_arg_ge
  by_cases hs2 : 2 ≤ s.re
  · exact (norm_logDeriv_entireRayHeckeL_le_of_two_le_re hχ hL hs2).trans <|
      (div_mul_cancel₀ D hlog2.ne').symm.trans_le <|
      mul_le_mul (le_max_left _ _) h_log_ge hlog2.le (by positivity)
  push Not at hs2
  let c : ℂ := ⟨2, s.im⟩
  have hc_re : c.re = 2 := rfl
  have h_ball_re (w : ℂ) (hw : w ∈ ball c R') : σ_zf < w.re := by
    have h1 := (abs_re_le_norm (w - c)).trans_lt (mem_ball_iff_norm.1 hw)
    rw [sub_re, hc_re, hR'_def] at h1
    linarith [(abs_lt.1 h1).1]
  have h_closed_re_hi (w : ℂ) (hw : w ∈ closedBall c R) : w.re ≤ 4 := by
    have h1 := (abs_re_le_norm (w - c)).trans (mem_closedBall_iff_norm.1 hw)
    rw [sub_re, hc_re] at h1
    have hR_le : R ≤ 2 := by rw [hR_def]; linarith
    linarith [(abs_le.1 h1).2]
  have h_closed_im (w : ℂ) (hw : w ∈ closedBall c R) : 2 + |w.im| ≤ 2 * (2 + |s.im|) := by
    have h1 := (abs_im_le_norm (w - c)).trans (mem_closedBall_iff_norm.1 hw)
    rw [sub_im] at h1
    have hR_le : R ≤ 2 := by rw [hR_def]; linarith
    have hw_im : |w.im| ≤ |s.im| + R := by
      have htri : |w.im| - |s.im| ≤ |w.im - s.im| := abs_sub_abs_le_abs_sub w.im s.im
      linarith
    linarith [abs_nonneg s.im]
  set M : ℝ := (2 + |s.im|) ^ (A + K)
  have hM_gt : 1 < M := one_lt_pow₀ (by linarith : (1 : ℝ) < 2 + |s.im|) (by omega)
  have hg_bound (w : ℂ) (hw : w ∈ closedBall c R) : ‖L w / L c‖ ≤ M := by
    have hw_lo : σ_zf ≤ w.re := (h_ball_re w (closedBall_subset_ball hRR' hw)).le
    have hw_hi : w.re ≤ 4 := h_closed_re_hi w hw
    have h_num : ‖L w‖ ≤ C₀ * (2 : ℝ) ^ A * (2 + |s.im|) ^ A := by
      calc ‖L w‖ ≤ C₀ * (2 + |w.im|) ^ A := hC₀_bound w hw_lo hw_hi
        _ ≤ C₀ * (2 * (2 + |s.im|)) ^ A :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (h_closed_im w hw) A) hC₀.le
        _ = C₀ * (2 : ℝ) ^ A * (2 + |s.im|) ^ A := by rw [mul_pow]; ring
    have h_den : c_low ≤ ‖L c‖ := norm_entireRayHeckeL_ge_of_re_eq_two hχ hL hc_re.ge
    rw [norm_div]
    calc ‖L w‖ / ‖L c‖ ≤ (C₀ * (2 : ℝ) ^ A * (2 + |s.im|) ^ A) / c_low :=
          div_le_div₀ (by positivity) h_num hc_low_pos h_den
      _ = (C₀ * (2 : ℝ) ^ A / c_low) * (2 + |s.im|) ^ A := by ring
      _ ≤ B_ratio * (2 + |s.im|) ^ A :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ (2 : ℝ) ^ K * (2 + |s.im|) ^ A :=
          mul_le_mul_of_nonneg_right h2K (by positivity)
      _ ≤ (2 + |s.im|) ^ K * (2 + |s.im|) ^ A :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two h_arg_ge K) (by positivity)
      _ = M := by rw [← pow_add, add_comm K A]
  have hs_dist : ‖s - c‖ = 2 - s.re := by
    rw [show s - c = ((s.re - 2 : ℝ) : ℂ) from Complex.ext (by simp [c]) (by simp [c]),
      Complex.norm_real, Real.norm_of_nonpos (by linarith)]; ring
  have hs_σ₁ : σ₁ ≤ s.re := (min_le_left _ _).trans hs
  have hs_mem : s ∈ ball c R := by rw [mem_ball_iff_norm, hs_dist]; linarith
  have h_gap : δ ≤ R - ‖s - c‖ := by rw [hs_dist]; linarith
  have h_bc : ‖logDeriv L s‖ ≤
      (2 * ((A + K : ℕ) : ℝ) * R / δ ^ 2) * Real.log (2 + |s.im|) := by
    have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM_gt.le
    calc ‖logDeriv L s‖ ≤ 2 * Real.log M * R / (R - ‖s - c‖) ^ 2 :=
          borel_caratheodory_norm_logDeriv_le hR_pos hRR' hM_gt
            hL.1.differentiableOn (fun w hw ↦ h_nz w (h_ball_re w hw)) hg_bound hs_mem
      _ ≤ 2 * Real.log M * R / δ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ_pos)
            (pow_le_pow_left₀ hδ_pos.le h_gap 2)
      _ = (2 * ((A + K : ℕ) : ℝ) * R / δ ^ 2) * Real.log (2 + |s.im|) := by
          simp only [M, Real.log_pow]; ring
  exact h_bc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hlog2.trans_le h_log_ge).le)

end New

end

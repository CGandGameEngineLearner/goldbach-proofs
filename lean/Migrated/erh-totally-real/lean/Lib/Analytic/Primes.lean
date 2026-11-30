import Lib.Analytic.HalfPlane

/-!
# Primes congruent to `1` modulo `q` with logarithm in a prescribed window

Using the Cureton–Thorner half-plane nonvanishing `Re s > 31 / 32` (`Lib.Analytic.HalfPlane`),
there is a universal constant `C₀ > 0` such that for EVERY modulus `q ≥ 1` and all `1 ≤ U` with
`C₀ * (Real.log (q * U) + 1) ^ 2 ≤ W` and `W ≤ U`, there is a prime `p ≡ 1` modulo `q` with
`log p ∈ [U, U + W]` (`New.exists_prime_modEq_one_log_mem`).

No `4 ∣ M` hypothesis, no `M ^ k` Hensel lift, no `k > 1`, and no upper bound `U ≤ W ^ A` are
needed: Borel–Carathéodory on `Re s > 31 / 32` gives a uniform disc `‖s - 1‖ ≤ 1 / 64` free of
zeros with `‖logDeriv χ.LFunction s‖ ≤ C * (log q + 1)` (and `LFunctionTrivChar₁ q` for `χ = 1`) for every modulus `q`, and Newman's
contour method yields the prime directly.

(The elementary totient bound `New.le_totient_mul_log` has been split out to
`Lib.Analytic.TotientBound`.)
-/

section AuxiliaryPrimes

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory LSeries Finset Real
  Topology vonMangoldt Chebyshev Polynomial ZMod MulChar
open scoped Classical

/-- Uniform disc bound around `s = 1` for arbitrary modulus `q ≥ 1` from Cureton–Thorner, stated
directly on Mathlib's `DirichletCharacter.LFunctionTrivChar₁` and `DirichletCharacter.LFunction`. -/
lemma New.norm_logDeriv_LFunction_le_near_one :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {s : ℂ},
      ‖s - 1‖ ≤ 1 / 64 →
        (LFunctionTrivChar₁ q s ≠ 0 ∧
          ‖logDeriv (LFunctionTrivChar₁ q) s‖ ≤ C * (Real.log q + 1)) ∧
        ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
          χ.LFunction s ≠ 0 ∧ ‖logDeriv χ.LFunction s‖ ≤ C * (Real.log q + 1) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := norm_logDeriv_LFunction_le_of_re_ge (σ₀ := 63 / 64) (by norm_num)
  refine ⟨2 * C₁, by positivity, fun {q} _ {s} hs ↦ ?_⟩
  have hs_re : 63 / 64 ≤ s.re := by
    have h1 := (abs_re_le_norm (s - 1)).trans hs
    rw [sub_re, one_re] at h1
    linarith [(abs_le.1 h1).1]
  have hs_im : |s.im| ≤ 1 / 64 := by
    have h1 := (abs_im_le_norm (s - 1)).trans hs
    simpa only [sub_im, one_im, sub_zero] using h1
  have hq_one : (1 : ℝ) ≤ q := Nat.one_le_cast.2 NeZero.one_le
  have h_log_le : Real.log ((q : ℝ) * (|s.im| + 2) + 2) ≤ 2 * (Real.log q + 1) := by
    have h_arg : (q : ℝ) * (|s.im| + 2) + 2 ≤ (q : ℝ) * rexp 2 := by
      have he2 : (5 : ℝ) ≤ rexp 2 := by
        have h1 : (5 / 2 : ℝ) ≤ rexp 1 := by linarith [Real.exp_one_gt_d9]
        calc (5 : ℝ) ≤ (5 / 2 : ℝ) ^ 2 := by norm_num
          _ ≤ (rexp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
          _ = rexp 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [abs_nonneg s.im]
    calc Real.log ((q : ℝ) * (|s.im| + 2) + 2) ≤ Real.log ((q : ℝ) * rexp 2) :=
          Real.log_le_log (by positivity) h_arg
      _ = Real.log q + 2 := by rw [Real.log_mul (by positivity) (exp_pos 2).ne', Real.log_exp]
      _ ≤ 2 * (Real.log q + 1) := by linarith [Real.log_nonneg hq_one]
  have h_scale {x : ℝ} (hx : x ≤ C₁ * Real.log ((q : ℝ) * (|s.im| + 2) + 2)) :
      x ≤ 2 * C₁ * (Real.log q + 1) := by
    calc x ≤ C₁ * Real.log ((q : ℝ) * (|s.im| + 2) + 2) := hx
      _ ≤ C₁ * (2 * (Real.log q + 1)) := by gcongr
      _ = 2 * C₁ * (Real.log q + 1) := by ring
  obtain ⟨⟨h1_ne, h1_le⟩, h_non⟩ := hC₁ (N := q) hs_re
  exact ⟨⟨h1_ne, h_scale h1_le⟩, fun χ hχ ↦ (h_non χ hχ).imp_right h_scale⟩

/-- If `log n * (σ - re z) ≤ E`, then moving the `n`-th term of the Dirichlet series of `a` from
`1 + z` to the real point `1 + σ` costs at most the factor `exp E`. -/
lemma New.norm_term_le_exp_mul (a : ℕ → ℂ) {z : ℂ} (σ E : ℝ) {n : ℕ}
    (h_le : Real.log n * (σ - z.re) ≤ E) :
    ‖term a (1 + z) n‖ ≤ Real.exp E * ‖term a (1 + σ) n‖ := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  -- `↓cpow_add` must fire before simp rewrites the exponent.
  have h_eq : ‖term a (1 + z) n‖ = Real.exp (Real.log n * (σ - z.re)) * ‖term a (1 + σ) n‖ := by
    simp [hn, ↓cpow_add, cpow_def, norm_exp, field, mul_sub, Real.exp_sub, ← natCast_log]
  grw [h_eq, h_le]

/-- The Dirichlet series of the function that is `Λ n` at the numbers `n` that are not prime and
`0` at the primes converges absolutely in `re s > 1 / 2`, because Chebyshev's functions satisfy
`ψ - θ = O(√x)`. -/
lemma New.summable_vonMangoldt_not_prime {s : ℂ} (hs : 1 / 2 < s.re) : Summable fun n : ℕ ↦
    ‖term (fun m : ℕ ↦ ((if m.Prime then 0 else vonMangoldt m : ℝ) : ℂ)) s n‖ := by
  have h_bigO : (fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 n, if m.Prime then 0 else vonMangoldt m) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (2⁻¹ : ℝ) := by
    simpa [Function.comp_def, psi_sub_theta_eq_sum_not_prime, sum_filter, sqrt_eq_rpow,
      ← Finset.Icc_add_one_left_eq_Ioc] using isBigO_psi_sub_theta_sqrt.natCast_atTop
  exact (LSeriesSummable_of_sum_norm_bigO_and_nonneg h_bigO
    (fun m ↦ by split_ifs <;> simp [vonMangoldt_nonneg]) (by simp) (by simpa using hs)).norm

/-- For `0 < re z` the Dirichlet series of `Λ` on the class `1` mod `q` has at `1 + z` the sum
`(1 - z * (logDeriv (LFunctionTrivChar₁ q) (1 + z) + ∑_{χ ≠ 1} logDeriv χ.LFunction (1 + z))) / φ(q) / z`. -/
lemma New.hasSum_residueClass_one (q : ℕ) [NeZero q] {z : ℂ} (hz : 0 < z.re) :
    LSeriesHasSum (fun n : ℕ ↦ residueClass (1 : ZMod q) n) (1 + z)
      ((1 - z * (logDeriv (LFunctionTrivChar₁ q) (1 + z) +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, logDeriv χ.LFunction (1 + z))) /
          q.totient / z) := by
  have h_re : 1 < (1 + z).re := by simpa using hz
  have h_coeff : (fun n : ℕ ↦ (residueClass (1 : ZMod q) n : ℂ)) =
      (q.totient : ℂ)⁻¹ • ∑ χ : DirichletCharacter ℂ q, fun n : ℕ ↦ χ n * vonMangoldt n := by
    ext n
    simp [residueClass_apply]
  have h_ld1 : -logDeriv (1 : DirichletCharacter ℂ q).LFunction (1 + z) =
      1 / z - logDeriv (LFunctionTrivChar₁ q) (1 + z) := by
    have h := logDeriv_LFunctionTrivChar₁_eq q h_re
    rw [add_sub_cancel_left] at h
    linear_combination h
  have h_value :
      (1 - z * (logDeriv (LFunctionTrivChar₁ q) (1 + z) +
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, logDeriv χ.LFunction (1 + z))) /
        q.totient / z =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, -logDeriv χ.LFunction (1 + z) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)), h_ld1,
      Finset.sum_neg_distrib]
    field_simp [ne_zero_of_re_pos hz]
    ring
  rw [h_coeff, h_value]
  exact (LSeriesHasSum.sum fun χ _ ↦ LSeriesHasSum_mul_vonMangoldt χ h_re).smul _

/-- There are `φ(q) ≥ 1` characters mod `q`, so `‖1 - ∑ χ, z * c χ‖ ≤ 2 φ(q)` if each term of the
sum has norm at most `1`. -/
lemma New.norm_one_sub_mul_sum_div_totient_le {q : ℕ} [NeZero q] {z : ℂ}
    {c : DirichletCharacter ℂ q → ℂ} (hc : ∀ χ : DirichletCharacter ℂ q, ‖z * c χ‖ ≤ 1) :
    ‖(1 - z * ∑ χ : DirichletCharacter ℂ q, c χ) / q.totient‖ ≤ 2 := by
  have h_pos : 1 ≤ (q.totient : ℝ) := mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have h_sum : ∑ χ : DirichletCharacter ℂ q, ‖z * c χ‖ ≤ q.totient := by
    grw [sum_le_card_nsmul _ _ 1 fun χ _ ↦ hc χ]
    simp [← card_eq_totient_of_hasEnoughRootsOfUnity ℂ]
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith), mul_sum]
  grw [norm_sub_le, norm_sum_le, norm_one]
  linarith

/-- On the circle `‖z‖ = 1 / X` the real part of `2 - U z - X (1 + X z)² / 4`, the exponent in
Newman's method, is at least (in fact equal to) that of `2 - (U + t) z` for some `t ∈ [0, X ^ 2]`,
namely `t = X ^ 2 / 2 * (1 + X * re z)`: the quadratic term acts as a shift of `U` by `t`. -/
lemma New.exists_shift_le_re_exponent (U : ℝ) {X : ℝ} (hX : 0 < X) {z : ℂ} (hz : ‖z‖ = X⁻¹) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ X ^ 2 ∧
      2 - (U + t) * z.re ≤ (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2 : ℂ).re := by
  refine ⟨X ^ 2 / 2 * (1 + X * z.re), ?_⟩
  obtain ⟨h_lower, h_upper⟩ : -1 ≤ X * z.re ∧ X * z.re ≤ 1 := by
    rw [← abs_le, abs_mul, abs_of_pos hX]
    grw [z.abs_re_le_norm, hz, mul_inv_cancel₀ hX.ne']
  have h_im : X ^ 2 * z.im ^ 2 = 1 - (X * z.re) ^ 2 := by
    rw [← z.sq_norm_sub_sq_re, hz]
    field_simp
  have h_exponent : (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2 : ℂ).re =
      2 - U * z.re - X / 4 * ((1 + X * z.re) ^ 2 - X ^ 2 * z.im ^ 2) := by simp [sq]; ring
  refine ⟨mul_nonneg (by positivity) (by linarith), by nlinarith, le_of_eq ?_⟩
  linear_combination -h_exponent - X / 4 * h_im

section Circle

variable {a : ℕ → ℝ} {b : ℕ → ℂ} {F : ℂ → ℂ} {X U C : ℝ}

/-- Let `a ≥ 0` have the Dirichlet series `F z / z` at `1 + z` for `0 < re z`, with `‖F‖ ≤ 2` on
`‖z‖ ≤ 1 / X`, and let the series of `b` at `3 / 4` have absolute sum `C ≤ X`, where `1 ≤ X` and
`X² ≤ U`. If on a set of `n` the terms of the series of `a` at `1 + z` are at most `e ^ E` times
the sum of those of `a` at `1 + 1 / U` and those of `b` at `3 / 4`, then this part of the series is
at most `3 U e ^ E`. -/
lemma New.norm_le_of_term_le_majorant (ha : ∀ n : ℕ, 0 ≤ a n)
    (h_series : ∀ z : ℂ, 0 < z.re → LSeriesHasSum (fun n : ℕ ↦ (a n : ℂ)) (1 + z) (F z / z))
    (hF : ∀ z : ℂ, ‖z‖ ≤ X⁻¹ → ‖F z‖ ≤ 2) (hC : HasSum (fun n : ℕ ↦ ‖term b (1 + -4⁻¹) n‖) C)
    (hCX : C ≤ X) (hX : 1 ≤ X) (hU : X ^ 2 ≤ U) {z S : ℂ} {E : ℝ} {s : Set ℕ}
    (hS : HasSum (fun n : s ↦ term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n) S)
    (h_le : ∀ n ∈ s, ‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤
      rexp E * (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ + ‖term b (1 + -4⁻¹) n‖)) :
    ‖S‖ ≤ rexp E * (3 * U) := by
  -- The whole series of `a` at `1 + 1 / U` is `U F (1 / U) ≤ 2 U`.
  have hXU : X ≤ U := by nlinarith
  have hU_pos : 0 < U := by linarith
  have hX_pos' : 0 < X := by linarith
  have h_norm : HasSum (fun n : ℕ ↦ (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ : ℂ))
      (F (U⁻¹ : ℝ) / (U⁻¹ : ℝ)) := by
    refine (h_series _ (by simpa using hU_pos)).congr_fun fun n ↦ ?_
    -- The order on `ℂ` is not in scope, so the two facts `0 ≤ _` in `ℂ` are left to `mod_cast`.
    exact norm_of_nonneg' (mod_cast term_nonneg (mod_cast ha n) (1 + U⁻¹))
  have h_total : (F (U⁻¹ : ℝ) / (U⁻¹ : ℝ)).re ≤ 2 * U := by
    have h_abs : ‖((U⁻¹ : ℝ) : ℂ)‖ = U⁻¹ := by simp [hU_pos.le]
    grw [re_le_norm, norm_div, hF _ (h_abs.trans_le (inv_anti₀ hX_pos' hXU)), h_abs, div_inv_eq_mul]
  have h_part : HasSum (s.indicator (term (fun n : ℕ ↦ (a n : ℂ)) (1 + z))) S :=
    hasSum_subtype_iff_indicator.1 hS
  have h_bound (n : ℕ) : ‖s.indicator (term (fun n : ℕ ↦ (a n : ℂ)) (1 + z)) n‖ ≤
      rexp E * (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ + ‖term b (1 + -4⁻¹) n‖) := by
    rw [norm_indicator_eq_indicator_norm]
    exact indicator_le' h_le (fun _ _ ↦ by positivity) n
  calc
    ‖S‖ ≤ rexp E * ((F (U⁻¹ : ℝ) / (U⁻¹ : ℝ)).re + C) :=
      h_part.norm_le_of_bounded (((hasSum_re h_norm).add hC).mul_left _) h_bound
    _ ≤ rexp E * (3 * U) := by
      gcongr
      linarith

/-- The bound on the circle in Newman's method. Let `a ≥ 0` have the Dirichlet series `F z / z` at
`1 + z` for `0 < re z` (here `term a s n` is the summand `a n / n ^ s`), with `‖F‖ ≤ 2` on
`‖z‖ ≤ 1 / X`. Let the series of `b` at `3 / 4` have absolute sum `C ≤ X`, let `4 ≤ X` and
`X² ≤ U`, and let `|a n| ≤ |b n|` whenever `log n` lies in `[U, U + X²]`. Then on `‖z‖ = 1 / X` we
have `‖F z - z P z‖ ≤ U e ^ E`, where `P z` is the part with `n < e ^ U` of the series of `a`
and `E` is the real part of `2 - U z - X (1 + X z)² / 4`. -/
lemma New.norm_sub_mul_sum_term_le (ha : ∀ n : ℕ, 0 ≤ a n)
    (h_series : ∀ z : ℂ, 0 < z.re → LSeriesHasSum (fun n : ℕ ↦ (a n : ℂ)) (1 + z) (F z / z))
    (hF : ∀ z : ℂ, ‖z‖ ≤ X⁻¹ → ‖F z‖ ≤ 2) (hC : HasSum (fun n : ℕ ↦ ‖term b (1 + -4⁻¹) n‖) C)
    (hCX : C ≤ X) (hX : 4 ≤ X) (hU : X ^ 2 ≤ U)
    (h_window : ∀ n : ℕ, Real.log n ∈ Set.Icc U (U + X ^ 2) → ‖(a n : ℂ)‖ ≤ ‖b n‖) {z : ℂ}
    (hz : ‖z‖ = X⁻¹) :
    ‖F z - z * ∑ n ∈ .range ⌈rexp U⌉₊, term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤
      rexp (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2 : ℂ).re * U := by
  have hX1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hU_pos : 0 < U := (pow_pos hX_pos 2).trans_le hU
  have hz_small : ‖z‖ ≤ 4⁻¹ := hz.trans_le (inv_anti₀ (by norm_num) hX)
  set E : ℝ := (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2 : ℂ).re
  set P : ℂ := ∑ n ∈ .range ⌈rexp U⌉₊, term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n
  -- On the circle the Gaussian factor shifts the cut from `U` to a point `U + t` of the window.
  obtain ⟨t, ht_nonneg, ht_le, hE⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ X ^ 2 ∧ 2 - (U + t) * z.re ≤ E :=
    exists_shift_le_re_exponent U hX_pos hz
  have h_unit : U * U⁻¹ = 1 := mul_inv_cancel₀ hU_pos.ne'
  have h_shift : t * U⁻¹ ≤ 1 := (div_le_one hU_pos).2 (ht_le.trans hU)
  have h_term_le_sum {n : ℕ} (h : Real.log n * (U⁻¹ - z.re) ≤ E) :
      ‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤ rexp E *
        (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ + ‖term b (1 + -4⁻¹) n‖) :=
    (norm_term_le_exp_mul _ U⁻¹ E h).trans (by gcongr; simp)
  rcases le_total z.re U⁻¹ with h_left | h_right
  · -- If `re z ≤ 1 / U`, then `E ≥ 0`, and we bound `F` and the finite sum `P` separately.
    have hU_re : U * z.re ≤ 1 := (mul_le_mul_of_nonneg_left h_left hU_pos.le).trans_eq h_unit
    have ht_re : t * z.re ≤ 1 := (mul_le_mul_of_nonneg_left h_left ht_nonneg).trans h_shift
    have hE_nonneg : 0 ≤ E := by linarith
    have hP : ‖P‖ ≤ rexp E * (3 * U) := by
      refine norm_le_of_term_le_majorant ha h_series hF hC hCX hX1 hU (Finset.hasSum ..) fun n hn ↦
        h_term_le_sum ?_
      have hn_lt : n < rexp U := Nat.lt_ceil.1 (mem_range.1 hn)
      have h_log : Real.log n ≤ U := by
        obtain rfl | hn_pos := n.eq_zero_or_pos
        · simpa using hU_pos.le
        · exact ((log_lt_iff_lt_exp (mod_cast hn_pos)).2 hn_lt).le
      have h_exponent : Real.log n * (U⁻¹ - z.re) ≤ U * (U⁻¹ - z.re) :=
        mul_le_mul_of_nonneg_right h_log (sub_nonneg.2 h_left)
      linarith
    calc
      ‖F z - z * P‖ ≤ ‖F z‖ + ‖z‖ * ‖P‖ := by grw [norm_sub_le, norm_mul]
      _ ≤ 2 + 4⁻¹ * (rexp E * (3 * U)) := by grw [hF z hz.le, hz_small, hP]
      _ ≤ rexp E * U := by nlinarith only [E.one_le_exp hE_nonneg, hU, hX]
  · -- If `re z ≥ 1 / U`, then `F z - z P` is `z` times the tail `n ≥ e ^ U` of the series.
    have h_pos : 0 < z.re := (inv_pos.2 hU_pos).trans_le h_right
    have h_tail : ‖F z / z - P‖ ≤ rexp E * (3 * U) := by
      refine norm_le_of_term_le_majorant (s := (↑(Finset.range ⌈rexp U⌉₊) : Set ℕ)ᶜ)
        ha h_series hF hC hCX hX1 hU
        ((Equiv.subtypeEquivRight (by simp)).hasSum_iff.2
          ((Finset.hasSum_iff_compl _).1 (h_series z h_pos))) fun n hn ↦ ?_
      have hn_ge : rexp U ≤ n := Nat.ceil_le.1 (not_lt.1 (mt Finset.mem_range.2 (by simpa using hn)))
      have h_log : U ≤ Real.log n := (le_log_iff_exp_le (U.exp_pos.trans_le hn_ge)).2 hn_ge
      rcases le_total (Real.log n) (U + X ^ 2) with h_in | h_out
      · -- In the window compare with the series of `b`.
        have ht_re : t * z.re ≤ U * 4⁻¹ :=
          mul_le_mul (ht_le.trans hU) (z.re_le_norm.trans hz_small) h_pos.le hU_pos.le
        have h_exponent_le : Real.log n * (-4⁻¹ - z.re) ≤ E := by
          have h_move : Real.log n * (-4⁻¹ - z.re) ≤ U * (-4⁻¹ - z.re) :=
            mul_le_mul_of_nonpos_right h_log (by linarith)
          linarith
        grw [← norm_term_le (f := fun n : ℕ ↦ (a n : ℂ)) (g := b) _ (h_window n ⟨h_log, h_in⟩),
          norm_term_le_exp_mul _ _ E h_exponent_le]
        simp [exp_pos]
      · -- Beyond the window we have `log n ≥ U + X² ≥ U + t`.
        refine h_term_le_sum ?_
        have h_move : Real.log n * (U⁻¹ - z.re) ≤ (U + t) * (U⁻¹ - z.re) :=
          mul_le_mul_of_nonpos_right (by linarith) (sub_nonpos.2 h_right)
        linarith
    calc
      ‖F z - z * P‖ = ‖z * (F z / z - P)‖ := by
        rw [mul_sub, mul_div_cancel₀ _ (ne_zero_of_re_pos h_pos)]
      _ ≤ 4⁻¹ * (rexp E * (3 * U)) := by grw [norm_mul, h_tail, hz_small]
      _ ≤ rexp E * U := by nlinarith only [Real.exp_pos E, hU_pos]

end Circle

/-- The function `F z - z P z` of Newman's method is analytic on a disc on which neither
`LFunctionTrivChar₁ q (1 + z)` nor any nonprincipal `χ.LFunction (1 + z)` vanishes. -/
lemma New.analyticOnNhd_sub_mul_sum_term (q : ℕ) [NeZero q] (N : ℕ) {r : ℝ}
    (h1_ne : ∀ z : ℂ, ‖z‖ ≤ r → LFunctionTrivChar₁ q (1 + z) ≠ 0)
    (h_ne : ∀ z : ℂ, ‖z‖ ≤ r → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → χ.LFunction (1 + z) ≠ 0) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦
      (1 - z * (logDeriv (LFunctionTrivChar₁ q) (1 + z) +
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, logDeriv χ.LFunction (1 + z))) /
        q.totient -
        z * ∑ n ∈ .range N, term (fun n : ℕ ↦ (residueClass (1 : ZMod q) n : ℂ)) (1 + z) n)
      (Metric.closedBall 0 r) := by
  intro z hz
  have hz_le : ‖z‖ ≤ r := by simpa using hz
  have hz1_ne : LFunctionTrivChar₁ q (1 + z) ≠ 0 := h1_ne z hz_le
  have hz1_an : AnalyticAt ℂ (fun w : ℂ ↦ logDeriv (LFunctionTrivChar₁ q) (1 + w)) z := by
    have hd : AnalyticAt ℂ (LFunctionTrivChar₁ q) (1 + z) :=
      (differentiable_LFunctionTrivChar₁ q).analyticAt _
    exact (hd.deriv.div hd hz1_ne).comp (analyticAt_const.add analyticAt_id)
  have hz_non_an : AnalyticAt ℂ (fun w : ℂ ↦
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, logDeriv χ.LFunction (1 + w)) z := by
    refine Finset.analyticAt_fun_sum _ fun χ hχ ↦ ?_
    have hχ1 : χ ≠ 1 := (Finset.mem_erase.1 hχ).1
    have hd : AnalyticAt ℂ χ.LFunction (1 + z) := (differentiable_LFunction hχ1).analyticAt _
    exact (hd.deriv.div hd (h_ne z hz_le χ hχ1)).comp (analyticAt_const.add analyticAt_id)
  have h_term (i : ℕ) : AnalyticAt ℂ
      (fun w : ℂ ↦ term (fun n : ℕ ↦ (residueClass (1 : ZMod q) n : ℂ)) (1 + w) i) z :=
    (Differentiable.analyticAt
      (fun s ↦ (hasDerivAt_term (fun n : ℕ ↦ (residueClass (1 : ZMod q) n : ℂ)) i s).differentiableAt)
      (1 + z)).comp (analyticAt_const.add analyticAt_id)
  have h_sum_term : AnalyticAt ℂ (fun w : ℂ ↦
      ∑ n ∈ Finset.range N, term (fun n : ℕ ↦ (residueClass (1 : ZMod q) n : ℂ)) (1 + w) n) z :=
    Finset.analyticAt_fun_sum _ fun i _ ↦ h_term i
  exact (((analyticAt_const.sub (analyticAt_id.mul (hz1_an.add hz_non_an))).div
    analyticAt_const (Nat.cast_ne_zero.2 (Nat.totient_pos.2 (NeZero.pos q)).ne')).sub
    (analyticAt_id.mul h_sum_term))

/-- **Uniform prime existence in progressions from Cureton–Thorner.** There is a universal
constant `C₀ > 0` such that for EVERY modulus `q ≥ 1` and all `1 ≤ U` with
`C₀ * (Real.log (q * U) + 1) ^ 2 ≤ W` and `W ≤ U`, there is a prime `p ≡ 1 [MOD q]` with
`Real.log p ∈ [U, U + W]`. No `4 ∣ M`, `M ^ k`, `k > 1`, or `U ≤ W ^ A` hypotheses are needed. -/
theorem New.exists_prime_modEq_one_log_mem :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {q : ℕ} [NeZero q] {W U : ℝ},
      1 ≤ U → C₀ * (Real.log (q * U) + 1) ^ 2 ≤ W → W ≤ U →
        ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ Real.log p ∈ Set.Icc U (U + W) := by
  let b (n : ℕ) : ℂ := ↑(if n.Prime then 0 else vonMangoldt n : ℝ)
  obtain ⟨C, hC⟩ : Summable fun n ↦ ‖term b (1 + -4⁻¹) n‖ :=
    summable_vonMangoldt_not_prime (by norm_num)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := norm_logDeriv_LFunction_le_near_one
  let K : ℝ := max (max 64 C) (max C₁ 12)
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 64)
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨K ^ 2, sq_pos_of_pos hK_pos, fun {q} _ {W U} hU1 hW_ge hWU ↦ ?_⟩
  have hq_one : (1 : ℝ) ≤ q := Nat.one_le_cast.2 NeZero.one_le
  have hqU_one : (1 : ℝ) ≤ q * U := one_le_mul_of_one_le_of_one_le hq_one hU1
  have hlog_nonneg : 0 ≤ Real.log (q * U) := Real.log_nonneg hqU_one
  have hlog_ge_one : 1 ≤ Real.log (q * U) + 1 := by linarith
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_ge
  set X : ℝ := √W
  have hX : 0 < X := sqrt_pos.2 hW_pos
  have hW_eq : W = X ^ 2 := (sq_sqrt hW_pos.le).symm
  have hX_ge : K * (Real.log (q * U) + 1) ≤ X := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow]
    exact hW_ge
  have hX64 : 64 ≤ X := by
    calc (64 : ℝ) ≤ K := (le_max_left _ _).trans (le_max_left _ _)
      _ ≤ K * (Real.log (q * U) + 1) := le_mul_of_one_le_right hK_pos.le hlog_ge_one
      _ ≤ X := hX_ge
  have hX4 : 4 ≤ X := by linarith
  have hXC : C ≤ X := by
    calc C ≤ K := (le_max_right _ _).trans (le_max_left _ _)
      _ ≤ K * (Real.log (q * U) + 1) := le_mul_of_one_le_right hK_pos.le hlog_ge_one
      _ ≤ X := hX_ge
  have hX_inv_le : X⁻¹ ≤ 1 / 64 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hX64
  have hC₁_le_X : C₁ * (Real.log q + 1) ≤ X := by
    have hlog_q_le : Real.log q ≤ Real.log (q * U) :=
      Real.log_le_log (by positivity) (le_mul_of_one_le_right (by positivity) hU1)
    calc C₁ * (Real.log q + 1) ≤ K * (Real.log (q * U) + 1) := by
          gcongr
          exact (le_max_left _ _).trans (le_max_right _ _)
      _ ≤ X := hX_ge
  let a (n : ℕ) : ℂ := residueClass (1 : ZMod q) n
  let F (z : ℂ) : ℂ :=
    (1 - z * (logDeriv (LFunctionTrivChar₁ q) (1 + z) +
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, logDeriv χ.LFunction (1 + z))) /
        q.totient
  have h_series (z : ℂ) (hz : 0 < z.re) : LSeriesHasSum a (1 + z) (F z / z) :=
    hasSum_residueClass_one q hz
  have h_disc {z : ℂ} (hz : ‖z‖ ≤ X⁻¹) :
      (LFunctionTrivChar₁ q (1 + z) ≠ 0 ∧ ‖logDeriv (LFunctionTrivChar₁ q) (1 + z)‖ ≤ X) ∧
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        χ.LFunction (1 + z) ≠ 0 ∧ ‖logDeriv χ.LFunction (1 + z)‖ ≤ X := by
    have hz64 : ‖(1 + z) - 1‖ ≤ 1 / 64 := by simpa using hz.trans hX_inv_le
    obtain ⟨⟨h1_ne, h1_le⟩, h_non⟩ := hC₁ (q := q) hz64
    exact ⟨⟨h1_ne, h1_le.trans hC₁_le_X⟩, fun χ hχ ↦ (h_non χ hχ).imp_right fun h ↦ h.trans hC₁_le_X⟩
  have hF (z : ℂ) (hz : ‖z‖ ≤ X⁻¹) : ‖F z‖ ≤ 2 := by
    let c (χ : DirichletCharacter ℂ q) : ℂ :=
      if χ = 1 then logDeriv (LFunctionTrivChar₁ q) (1 + z) else logDeriv χ.LFunction (1 + z)
    have hF_eq : F z = (1 - z * ∑ χ : DirichletCharacter ℂ q, c χ) / q.totient := by
      dsimp only [F]
      congr 2
      congr 1
      rw [← Finset.add_sum_erase _ c (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
      congr 1
      · simp [c]
      · refine Finset.sum_congr rfl fun χ hχ ↦ by simp [c, (Finset.mem_erase.1 hχ).1]
    rw [hF_eq]
    refine norm_one_sub_mul_sum_div_totient_le fun χ ↦ ?_
    by_cases hχ : χ = 1
    · simp only [c, ite_eq_left hχ]
      grw [norm_mul, hz, (h_disc hz).1.2, inv_mul_cancel₀ hX.ne']
    · simp only [c, ite_eq_right hχ]
      grw [norm_mul, hz, ((h_disc hz).2 χ hχ).2, inv_mul_cancel₀ hX.ne']
  by_contra h_none
  let P (z : ℂ) : ℂ := ∑ n ∈ .range ⌈U.exp⌉₊, term a (1 + z) n
  let G (z : ℂ) : ℂ := (F z - z * P z) / (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2).exp
  suffices h_circle : ∀ z : ℂ, ‖z‖ = X⁻¹ → ‖G z‖ ≤ U by
    have hG : AnalyticOnNhd ℂ G (Metric.closedBall 0 X⁻¹) := fun s hs ↦
      (analyticOnNhd_sub_mul_sum_term q ⌈U.exp⌉₊ (fun z hz ↦ (h_disc hz).1.1)
        (fun z hz χ hχ ↦ ((h_disc hz).2 χ hχ).1) s hs).div
        (by fun_prop) (Complex.exp_ne_zero _)
    have h_zero : ‖G 0‖ ≤ U := by
      simpa using norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0 (inv_pos.2 hX)
        (hG.differentiableOn.diffContOnCl_ball le_rfl) (by simpa using h_circle)
    have h_value : ‖G 0‖ = rexp (4⁻¹ * X) / rexp 2 / q.totient := by
      simp [G, F, norm_exp, Real.exp_sub, field]
    have h_large : U < rexp (4⁻¹ * X) / rexp 2 / q.totient := by
      rw [lt_div_iff₀ (mod_cast Nat.totient_pos.2 (NeZero.pos q)), lt_div_iff₀ (exp_pos 2)]
      have h_exp_lt : Real.log (U * q * rexp 2) < 4⁻¹ * X := by
        rw [Real.log_mul (by positivity) (exp_pos 2).ne', Real.log_exp, mul_comm U (q : ℝ)]
        have h12 : 12 * (Real.log (q * U) + 1) ≤ X :=
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
            (by positivity)).trans hX_ge
        linarith
      calc U * q.totient * rexp 2 ≤ U * q * rexp 2 := by gcongr; exact Nat.totient_le q
        _ = rexp (Real.log (U * q * rexp 2)) := (Real.exp_log (by positivity)).symm
        _ < rexp (4⁻¹ * X) := Real.exp_lt_exp.2 h_exp_lt
    linarith
  intro z hz
  rw [norm_div, norm_exp, div_le_iff₀' (by bound)]
  refine norm_sub_mul_sum_term_le (residueClass_nonneg _) h_series hF hC hXC hX4
    (hW_eq ▸ hWU) (fun n hn ↦ ?_) hz
  by_cases h_prime : n.Prime
  · have h_class : (n : ZMod q) ≠ 1 := fun h ↦ by
      refine h_none ⟨n, h_prime, ?_, ?_⟩
      · exact (ZMod.natCast_eq_natCast_iff n 1 q).1 (by simpa using h)
      · exact hW_eq ▸ hn
    simp [residueClass, h_class]
  · simpa [b, h_prime, abs_of_nonneg, residueClass_nonneg] using residueClass_le (1 : ZMod q) n

end AuxiliaryPrimes

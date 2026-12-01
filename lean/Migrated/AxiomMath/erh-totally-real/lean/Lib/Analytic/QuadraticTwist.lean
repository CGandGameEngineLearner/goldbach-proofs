import Lib.Analytic.DirichletTheta
import Lib.Analytic.HalfPlane

/-!
# A prime `d` in a class whose quadratic twists have no zero in a box

Fix a class modulo `N` whose primes are `≡ 7` modulo `8` and prime to `N`, and a box
`re s ≥ β > 1/2`, `|im s| ≤ H`. A prime `d` of the class is bad (`IsBadPrime`) if some
`L(s, ξ (·/d))`, with `ξ` modulo `N`, has a zero in the box. The main estimate is the count
`zero_density_mul_quadraticChar`: for every `θ < (β - 1/2) / 2`, there are `O(X ^ (1 - θ))` bad
primes up to `X`. Such a count also
follows from the large sieve inequality for real characters; the proof here needs only the
Pólya–Vinogradov inequality, because theta series keep all sums short.

1. For a primitive character `χ ≠ 1` of conductor `q ≤ T²` let `J(χ, T)` be the integral over
   `u ≥ 1 / T` of `|θ_χ(u)| + |θ_{μχ}(u)|` against `du / u` (`thetaTailIntegral`). If `χ` has parity
   `j`, the Mellin transform of `θ_χ` at `s - 1/2` is `Γ_j L`, and by the functional equation the
   integral of `|θ_χ(u)| du / u` over `u < q ^ (-1/2)` equals that over `u > q ^ (-1/2)`. The
   truncated transform `𝓜` of `θ_{μχ}` (`mollifier`) approximates `Γ_j / L` on `re s = 2`.
2. For large `T` a zero in the box forces `J(χ, T) > T ^ (2 δ)`
   (`eventually_rpow_lt_thetaTailIntegral`). Otherwise `Γ_j L 𝓜 - Γ_j²` is `≪ T ^ (4 δ)` on
   `re s = 1/2` and `≪ 1 / T` on `re s = 2`, so it is small at the zero by the three-lines theorem,
   while it equals `-Γ_j²` there.
3. In the mean over `v ≤ T²` the theta series with coefficients `αₙ (-v/n°)`, where `n°` is the odd
   part of `n`, are small (`sum_sq_thetaSeries_jacobiSym_le`): expand the square, bound the pairs
   with `(n n')°` a square trivially and the others by Pólya–Vinogradov. So the sum of the `J` is
   `≪ T ^ (2 + δ)`.
4. By reciprocity `(n/d) = (-d/n°)`, so 2 and 3 give the count, with `T² = N X`, after passing from
   `ξ` to the primitive character that induces it.
5. If all primes of an invertible class were bad, the sum of `log p / p` over the class would
   converge; it diverges, so some prime of the class is not bad
   (`exists_entireL_quadTwist_ne_zero`).

Notions from other files:
* `gaussianMonomial j` is the weight `w(z) = z ^ j e^(-π z²)` of parity `j`, and `gaussianMellin j`
  is its Mellin transform `Γ_j(s) = ∫_0^∞ w(z) z ^ s dz / z`.
* `thetaSeries j c u` is `θ_c(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)`.
* `DirichletCharacter.mul χ ((quadraticChar (ZMod d)).ringHomComp (algebraMap ℤ ℂ))` is the
  character `χ (·/d)` modulo `N.lcm d`, for `χ` modulo `N` and a prime `d`.

## Relation to the literature

Known result: zero density for quadratic twists by mean values over real characters. Sources:
Jutila, On mean values of Dirichlet polynomials with real characters, Acta Arith. 27 (1975);
Heath-Brown, A mean value estimate for real character sums, Acta Arith. 72 (1995). Form here: a weak
density bound for the twists of the characters of a fixed modulus, by a smoothed mean square of
Jacobi symbol sums.
-/

open ArithmeticFunction DirichletCharacter Complex Moebius Finset Real ZMod vonMangoldt LSeries
  Filter jacobiSym legendreSym MeasureTheory Nat NumberTheorySymbols

namespace New

variable {N : ℕ} [NeZero N] (j : Fin 2) {δ : ℝ}

section ThreeLines

open Set HadamardThreeLines

/-- The measure of cancellation `J(c, T) = ∫_{1/T}^∞ (|θ_c(u)| + |θ_{μc}(u)|) du / u` of a sequence
`c`, where `θ_c` is its theta series of parity `j`. -/
noncomputable def thetaTailIntegral (c : ℕ → ℂ) (T : ℝ) : ℝ :=
  ∫ u : ℝ in Ioi T⁻¹, (‖thetaSeries j c u‖ + ‖thetaSeries j (fun n : ℕ ↦ c n * μ n) u‖) / u

/-- The mollifier `𝓜(s) = ∫_{1/T}^∞ θ_{μc}(u) u ^ (s - 1/2) du / u`, where `θ_{μc}` is the theta
series with the coefficients `c(n) μ(n)`. For a character `c = χ` it is the truncated integral for
`Γ_j / L`. -/
noncomputable def mollifier (c : ℕ → ℂ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ u : ℝ in Ioi T⁻¹, (u : ℂ) ^ (s - 2⁻¹ - 1) • thetaSeries j (fun n : ℕ ↦ c n * μ n) u

variable {j} {c : ℕ → ℂ} {T : ℝ} {z : ℂ}

/-- For `|c(n)| ≤ 1` and `T > 0` the tail integral `J(c, T)` (`thetaTailIntegral`) is the sum of
the tail integrals of `|θ_c(u)| / u` and `|θ_{μc}(u)| / u`. -/
lemma thetaTailIntegral_eq_add (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hT : 0 < T) :
    thetaTailIntegral j c T = (∫ u : ℝ in Ioi T⁻¹, ‖thetaSeries j c u‖ / u) +
      ∫ u : ℝ in Ioi T⁻¹, ‖thetaSeries j (fun n : ℕ ↦ c n * μ n) u‖ / u := by
  simp_rw [thetaTailIntegral, add_div]
  exact integral_add (integrableOn_norm_thetaSeries_div hc (inv_pos.2 hT))
    (integrableOn_norm_thetaSeries_div (norm_mul_moebius_le_one hc) (inv_pos.2 hT))

lemma integral_norm_thetaSeries_div_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ∫ u : ℝ in Ioi r, ‖thetaSeries j c u‖ / u :=
  setIntegral_nonneg measurableSet_Ioi fun _ hu ↦ div_nonneg (norm_nonneg _) (hr.trans hu.out.le)

/-- For `|c(n)| ≤ 1` and `T > 0` the mollifier `𝓜` of `c`, the transform of the theta series of
`c μ` cut to `u > 1 / T`, is holomorphic in `re s > 0` and bounded on every vertical strip
`a ≤ re s ≤ b` with `0 < a`. -/
lemma mollifier_differentiableOn_and_bounded (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hT : 0 < T) :
    DifferentiableOn ℂ (mollifier j c T) {z : ℂ | 0 < z.re} ∧
    ∀ a b : ℝ, 0 < a → ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc a b → ‖mollifier j c T z‖ ≤ G := by
  -- It is the Mellin transform of the series cut to `u > 1 / T`, which is `≪ e^(-u)`.
  let f : ℝ → ℂ := (Ioi T⁻¹).indicator (gaussianTheta j fun n : ℕ ↦ c n * μ n)
  have h_sub : Ioi T⁻¹ ⊆ Ioi 0 := Ioi_subset_Ioi (inv_pos.2 hT).le
  have h_mellin : mollifier j c T = mellin f := by
    ext s
    rw [mellin, ← indicator_smul, setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 h_sub]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ cpow_smul_thetaSeries s (h_sub hu)
  have hf (u : ℝ) (hu : 0 < u) : ‖f u‖ ≤ 7 / 5 * T * rexp (-u) := by
    by_cases h_cut : u ∈ Ioi T⁻¹
    · calc ‖f u‖ ≤ 7 / 5 * rexp (-u) / u := by
            simpa only [f, indicator_of_mem h_cut] using
              (summable_and_norm_gaussianTheta_le (norm_mul_moebius_le_one hc) hu).2
        _ ≤ 7 / 5 * rexp (-u) / T⁻¹ := by gcongr; exact h_cut.out.le
        _ = 7 / 5 * T * rexp (-u) := by field
    · simpa [f, h_cut] using by positivity
  simpa only [h_mellin] using mellin_differentiableOn_and_bounded hf
    (measurable_gaussianTheta.indicator measurableSet_Ioi)

/-- On `re z = 1/2` we have `|∫_r^∞ θ(u) u ^ (z - 1/2) du / u| ≤ ∫_r^∞ |θ(u)| du / u` for `r ≥ 0`,
as `u ^ (z - 1/2)` has modulus `1`; here `θ` is the theta series of `c`. -/
lemma norm_integral_cpow_smul_thetaSeries_le (hz : z.re = 2⁻¹) {r : ℝ} (hr : 0 ≤ r) :
    ‖∫ u : ℝ in Ioi r, (u : ℂ) ^ (z - 2⁻¹ - 1) • thetaSeries j c u‖ ≤
      ∫ u : ℝ in Ioi r, ‖thetaSeries j c u‖ / u := by
  refine (norm_integral_le_integral_norm _).trans_eq
    (setIntegral_congr_fun measurableSet_Ioi fun u (hu : r < u) ↦ ?_)
  simp [norm_cpow_eq_rpow_re_of_pos (hr.trans_lt hu), hz, rpow_neg_one, div_eq_inv_mul]

/-- For `|c(n)| ≤ 1` and `T > 0`, on `re z = 1/2` the mollifier `𝓜` is at most the tail integral
`J(c, T)` in absolute value. -/
lemma norm_mollifier_le (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hT : 0 < T) (hz : z.re = 2⁻¹) :
    ‖mollifier j c T z‖ ≤ thetaTailIntegral j c T := by
  rw [thetaTailIntegral_eq_add hc hT]
  exact le_add_of_nonneg_of_le (integral_norm_thetaSeries_div_nonneg (inv_pos.2 hT).le)
    (norm_integral_cpow_smul_thetaSeries_le hz (inv_pos.2 hT).le)

/-- For `|c(n)| ≤ 1`, `re z = m + 2` (`m : ℕ`) and `u > 0`, the trivial bound on the theta series
`θ` of `c` gives `|u ^ (z - 1/2) θ(u) / u| ≤ (7 / 5) u ^ m e^(-u)`. -/
lemma norm_cpow_smul_thetaSeries_le (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) {m : ℕ} (hz : z.re = m + 2)
    {u : ℝ} (hu : 0 < u) :
    ‖(u : ℂ) ^ (z - 2⁻¹ - 1) • thetaSeries j c u‖ ≤ 7 / 5 * u ^ m * rexp (-u) := by
  have h_pow : ‖(u : ℂ) ^ (z - 2⁻¹ - 1)‖ = u ^ m * √u := by
    rw [norm_cpow_eq_rpow_re_of_pos hu, sub_re, sub_re, hz, one_re, sqrt_eq_rpow,
      show (m : ℝ) + 2 - (2⁻¹ : ℂ).re - 1 = (m : ℝ) + (1 / 2 : ℝ) by norm_num; ring,
      rpow_add hu, rpow_natCast]
  calc ‖(u : ℂ) ^ (z - 2⁻¹ - 1) • thetaSeries j c u‖
      = (u ^ m * √u) * ‖thetaSeries j c u‖ := by rw [norm_smul, h_pow]
    _ ≤ (u ^ m * √u) * (7 / 5 * rexp (-u) / √u) := by gcongr; exact norm_thetaSeries_le hc hu
    _ = 7 / 5 * u ^ m * rexp (-u) := by field_simp [(sqrt_pos.2 hu).ne']

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- For a Dirichlet character `χ`, `T > 0`, `m : ℕ`, and `re z = m + 2` we have
`|Γ_j(z) L(z, χ) 𝓜(z) - Γ_j(z)²| ≤ (49 / 25) * (m! / (m + 1)) / T ^ (m + 1)`. -/
lemma norm_mul_mollifier_sub_le (hT : 0 < T) {m : ℕ} (hz : z.re = m + 2) :
    ‖gaussianMellin j z * χ.LFunction z * mollifier j (χ ·) T z - gaussianMellin j z ^ 2‖ ≤
      49 / 25 * ((m.factorial : ℝ) / (m + 1 : ℝ)) / T ^ (m + 1) := by
  -- The difference `Γ_j / L - 𝓜` is the integral over `u ≤ 1 / T`.
  have hz_one : 1 < z.re := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hχ (n : ℕ) : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  have h_laplace : ∫ u : ℝ in Ioi 0, u ^ m * rexp (-u) = (m.factorial : ℝ) := by
    have h1 := laplace_pow (s := (1 : ℂ)) (by norm_num) m
    have h2 : ∫ u : ℝ in Ioi (0 : ℝ), ((u ^ m * rexp (-u) : ℝ) : ℂ) = (m.factorial : ℂ) := by
      simpa using h1
    rw [integral_complex_ofReal] at h2
    exact_mod_cast h2
  have h_um_int : IntegrableOn (fun u : ℝ ↦ u ^ m * rexp (-u)) (Ioi 0) :=
    .of_integral_ne_zero (h_laplace.trans_ne (by positivity))
  have h_exp : IntegrableOn (fun u : ℝ ↦ 7 / 5 * u ^ m * rexp (-u)) (Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ (7 / 5 : ℝ) * (u ^ m * rexp (-u))) (Ioi 0) :=
      h_um_int.const_mul (7 / 5 : ℝ)
    exact h1.congr_fun (fun u _ ↦ by ring) measurableSet_Ioi
  let F (u : ℝ) : ℂ := (u : ℂ) ^ (z - 2⁻¹ - 1) • thetaSeries j (fun n : ℕ ↦ χ n * μ n) u
  have hF (u : ℝ) (hu : 0 < u) : ‖F u‖ ≤ 7 / 5 * u ^ m * rexp (-u) :=
    norm_cpow_smul_thetaSeries_le (norm_mul_moebius_le_one hχ) hz hu
  have hF_int : IntegrableOn F (Ioi 0) := h_exp.mono'
    ((measurable_ofReal.pow_const _).smul measurable_thetaSeries).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi hF)
  have h_head : gaussianMellin j z / χ.LFunction z - mollifier j (χ ·) T z =
      ∫ u : ℝ in Ioc 0 T⁻¹, F u := by
    rw [← mellin_thetaSeries_moebius χ hz_one, mellin, mollifier, ← Ioi_sdiff_Ioi,
      setIntegral_sdiff measurableSet_Ioi hF_int (Ioi_subset_Ioi (inv_pos.2 hT).le)]
  have h_pow_int : IntegrableOn (fun u : ℝ ↦ 7 / 5 * u ^ m) (Ioc 0 T⁻¹) :=
    (ContinuousOn.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  have h_head_le : ‖∫ u : ℝ in Ioc 0 T⁻¹, F u‖ ≤ 7 / 5 / (m + 1 : ℝ) / T ^ (m + 1) := by
    calc ‖∫ u : ℝ in Ioc 0 T⁻¹, F u‖
        ≤ ∫ u : ℝ in Ioc 0 T⁻¹, 7 / 5 * u ^ m := by
          refine norm_integral_le_of_norm_le h_pow_int
            (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
          have hu_pos : 0 < u := hu.1
          exact (hF u hu_pos).trans <|
            (mul_le_mul_of_nonneg_left (exp_le_one_iff.2 (neg_nonpos.2 hu_pos.le)) (by positivity)).trans_eq
              (mul_one _)
      _ = 7 / 5 * ∫ u in (0 : ℝ)..T⁻¹, u ^ m := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le (inv_pos.2 hT).le]
      _ = 7 / 5 * ((T⁻¹ ^ (m + 1) - (0 : ℝ) ^ (m + 1)) / (m + 1 : ℝ)) := by
          rw [integral_pow]
      _ = 7 / 5 / (m + 1 : ℝ) / T ^ (m + 1) := by
          rw [zero_pow (Nat.succ_ne_zero m), sub_zero, inv_pow]
          field_simp [hT.ne']
  -- By Riemann's formula and the trivial bound, `|Γ_j L| ≤ ∫_0^∞ (7 / 5) u^m e^(-u) du = (7 / 5) m!`.
  have h_prod : ‖gaussianMellin j z * χ.LFunction z‖ ≤ 7 / 5 * (m.factorial : ℝ) :=
    calc _ = ‖mellin (thetaSeries j (χ ·)) (z - 2⁻¹)‖ := by
          rw [χ.LFunction_eq_LSeries hz_one, mellin_thetaSeries hχ hz_one]
      _ ≤ ∫ u : ℝ in Ioi 0, 7 / 5 * u ^ m * rexp (-u) := norm_integral_le_of_norm_le h_exp
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ↦ norm_cpow_smul_thetaSeries_le hχ hz)
      _ = 7 / 5 * (m.factorial : ℝ) := by
          simp_rw [mul_assoc]
          rw [integral_const_mul, h_laplace]
  have hL : χ.LFunction z ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inr (ne_of_apply_ne re hz_one.ne')) hz_one.le
  calc _ = ‖gaussianMellin j z * χ.LFunction z *
        (mollifier j (χ ·) T z - gaussianMellin j z / χ.LFunction z)‖ :=
        congrArg norm (by field_simp [hL])
    _ = ‖gaussianMellin j z * χ.LFunction z‖ *
        ‖gaussianMellin j z / χ.LFunction z - mollifier j (χ ·) T z‖ := by
        rw [norm_mul, norm_sub_rev]
    _ ≤ (7 / 5 * (m.factorial : ℝ)) * (7 / 5 / (m + 1 : ℝ) / T ^ (m + 1)) :=
        mul_le_mul h_prod (h_head ▸ h_head_le) (norm_nonneg _) (by positivity)
    _ = 49 / 25 * ((m.factorial : ℝ) / (m + 1 : ℝ)) / T ^ (m + 1) := by ring

/-- Let `χ ≠ 1` be primitive of parity `j` and conductor `q ≤ T²`. On `re z = 1/2` we have
`|Γ_j L| ≤ 2 J` for `T > 0`, where `Γ_j` is `gaussianMellin` and `J` is `thetaTailIntegral`: the
integral of `|θ_χ(u)| / u` over `u > 0` folds at `q ^ (-1/2) ≥ 1 / T`. -/
lemma norm_gaussianMellin_mul_LFunction_le (hχ : χ.IsPrimitive) (hχ_ne : χ ≠ 1)
    (h_parity : χ (-1) = (-1) ^ j.val) (hT : 0 < T) (hq : q ≤ T ^ 2) (hz : z.re = 2⁻¹) :
    ‖gaussianMellin j z * χ.LFunction z‖ ≤ 2 * thetaTailIntegral j (χ ·) T := by
  have hχ_le (n : ℕ) : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  have h_fix : T⁻¹ ≤ (√q)⁻¹ := inv_anti₀ (by simp [NeZero.pos]) (sqrt_le_iff.2 ⟨hT.le, hq⟩)
  calc ‖gaussianMellin j z * χ.LFunction z‖ ≤ ∫ u : ℝ in Ioi 0, ‖thetaSeries j (χ ·) u‖ / u := by
        rw [← (hasMellin_thetaSeries_char hχ_ne h_parity (by norm_num [hz])).2]
        exact norm_integral_cpow_smul_thetaSeries_le hz le_rfl
    _ = 2 * ∫ u : ℝ in Ioi (√q)⁻¹, ‖thetaSeries j (χ ·) u‖ / u :=
      integral_norm_thetaSeries_div hχ_ne h_parity hχ
    _ ≤ 2 * ∫ u : ℝ in Ioi T⁻¹, ‖thetaSeries j (χ ·) u‖ / u := by
      gcongr
      exacts [ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ div_nonneg (norm_nonneg _)
        ((inv_pos.2 hT).trans hu).le, integrableOn_norm_thetaSeries_div hχ_le (inv_pos.2 hT)]
    _ ≤ 2 * thetaTailIntegral j (χ ·) T := by
      grw [thetaTailIntegral_eq_add hχ_le hT,
        ← le_add_of_nonneg_right (integral_norm_thetaSeries_div_nonneg (inv_pos.2 hT).le)]

variable (j) in
/-- For each parity `j`, `α > 0`, and `σ > 1 / 2 + 2 * α`, there is a constant `C > 0` such that
for every `T > 0` and every primitive character `χ ≠ 1` of conductor `q ≤ T²` with
`χ(-1) = (-1)^j` and `J(χ, T) ≤ T ^ α`, every zero `s` of `L(s, χ)` with `σ ≤ re s ≤ 1` satisfies
`|Γ_j(s)|² ≤ C T ^ (-((σ - 1/2 - 2 * α) / 2))` (applying Hadamard's three-lines theorem on an
adapted right vertical line `re z = m + 2`). -/
theorem three_lines_bound_of_LFunction_eq_zero {α σ : ℝ} (hα : 0 < α) (hσ : 1 / 2 + 2 * α < σ) :
    ∃ C > (0 : ℝ), ∀ {T : ℝ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ},
      χ.IsPrimitive → χ ≠ 1 → χ (-1) = (-1) ^ j.val → 0 < T → q ≤ T ^ 2 →
      thetaTailIntegral j (χ ·) T ≤ T ^ α →
      χ.LFunction s = 0 → σ ≤ s.re → s.re ≤ 1 →
      ‖gaussianMellin j s‖ ^ 2 ≤ C * T ^ (-((σ - 1 / 2 - 2 * α) / 2)) := by
  set t : ℝ := σ - 1 / 2
  set gap : ℝ := σ - 1 / 2 - 2 * α
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  set m : ℕ := ⌈t / gap⌉₊
  have hm_ge : t / gap ≤ m := Nat.le_ceil _
  set σ_R : ℝ := (m : ℝ) + 2
  have hσR_gt : (2⁻¹ : ℝ) < σ_R := by dsimp only [σ_R]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h_den_pos : 0 < σ_R - 2⁻¹ := sub_pos.2 hσR_gt
  obtain ⟨hΓ_diff, hΓ_bdd⟩ := gaussianMellin_differentiableOn_and_bdd (j := j)
  obtain ⟨G, hG⟩ := hΓ_bdd 2⁻¹ σ_R (by norm_num)
  set C : ℝ := max (2 + G ^ 2) (49 / 25 * ((m.factorial : ℝ) / (m + 1 : ℝ)))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {T q} _ {χ s} hχ hχ_ne h_parity hT hq hJ h_zero h_re h_re_le ↦ ?_⟩
  have hT_one : 1 ≤ T := (one_le_sq_iff₀ hT.le).1 (hq.trans' (Nat.one_le_cast.2 NeZero.one_le))
  have hχ_le (n : ℕ) : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  let Ψ (z : ℂ) : ℂ :=
    gaussianMellin j z * χ.LFunction z * mollifier j (χ ·) T z - gaussianMellin j z ^ 2
  have h_left (z : ℂ) (hz : z.re = 2⁻¹) : ‖Ψ z‖ ≤ C * T ^ (2 * α) := by
    have h_sq : T ^ α * T ^ α = T ^ (2 * α) := by rw [← rpow_add hT]; ring_nf
    have h_prod : ‖gaussianMellin j z * χ.LFunction z‖ ≤ 2 * T ^ α :=
      (norm_gaussianMellin_mul_LFunction_le hχ hχ_ne h_parity hT hq hz).trans
        (mul_le_mul_of_nonneg_left hJ zero_le_two)
    have h𝓜 : ‖mollifier j (χ ·) T z‖ ≤ T ^ α := (norm_mollifier_le hχ_le hT hz).trans hJ
    have hG_le : ‖gaussianMellin j z‖ ≤ G := hG z ⟨by rw [hz], by linarith⟩
    have h1 : 1 ≤ T ^ (2 * α) := one_le_rpow hT_one (by positivity)
    have hGsq : G ^ 2 ≤ G ^ 2 * T ^ (2 * α) := le_mul_of_one_le_right (sq_nonneg G) h1
    have hC_ge : 2 + G ^ 2 ≤ C := le_max_left _ _
    calc ‖Ψ z‖
      _ ≤ ‖gaussianMellin j z * χ.LFunction z‖ * ‖mollifier j (χ ·) T z‖ +
          ‖gaussianMellin j z‖ ^ 2 :=
        (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_pow])
      _ ≤ 2 * T ^ α * T ^ α + G ^ 2 :=
        add_le_add (mul_le_mul h_prod h𝓜 (norm_nonneg _) (by positivity))
          (pow_le_pow_left₀ (norm_nonneg _) hG_le 2)
      _ = 2 * T ^ (2 * α) + G ^ 2 := by rw [mul_assoc, h_sq]
      _ ≤ (2 + G ^ 2) * T ^ (2 * α) := by linarith
      _ ≤ C * T ^ (2 * α) := mul_le_mul_of_nonneg_right hC_ge (rpow_nonneg hT.le _)
  have h_right (z : ℂ) (hz : z.re = σ_R) : ‖Ψ z‖ ≤ C * T ^ (-((m : ℝ) + 1)) := by
    have h_rpow : (T ^ (m + 1))⁻¹ = T ^ (-((m : ℝ) + 1)) := by
      rw [rpow_neg hT.le, ← Nat.cast_succ, rpow_natCast]
    calc ‖Ψ z‖ ≤ 49 / 25 * ((m.factorial : ℝ) / (m + 1 : ℝ)) / T ^ (m + 1) :=
          norm_mul_mollifier_sub_le hT hz
      _ = 49 / 25 * ((m.factorial : ℝ) / (m + 1 : ℝ)) * T ^ (-((m : ℝ) + 1)) := by
          rw [div_eq_mul_inv, h_rpow]
      _ ≤ C * T ^ (-((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hT.le _)
  -- `Γ_j`, `Γ_j L` and `𝓜` are holomorphic and bounded in the strip.
  obtain ⟨h𝓜_diff, h𝓜_bdd⟩ := mollifier_differentiableOn_and_bounded (j := j) hχ_le hT
  obtain ⟨G₂, hG₂⟩ := h𝓜_bdd 2⁻¹ σ_R (by norm_num)
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : ℝ, ∀ z : ℂ,
      z.re ∈ Set.Icc 2⁻¹ σ_R → ‖mellin (gaussianTheta j (χ ·)) z‖ ≤ G₁ :=
    (mellin_differentiableOn_and_bounded (fun _ ↦ norm_gaussianTheta_char_le hχ_ne h_parity)
      measurable_gaussianTheta).2 2⁻¹ σ_R (by norm_num)
  have h_pos {x : ℝ} (hx : x ∈ Set.Icc 2⁻¹ σ_R) : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have h_diff : DifferentiableOn ℂ Ψ (closure (verticalStrip 2⁻¹ σ_R)) := by
    have hΨ : DifferentiableOn ℂ Ψ {z : ℂ | 0 < z.re} :=
      ((hΓ_diff.mul (differentiable_LFunction hχ_ne).differentiableOn).mul h𝓜_diff).sub
        (hΓ_diff.pow 2)
    rw [verticalStrip, closure_preimage_re, closure_Ioo hσR_gt.ne]
    exact hΨ.mono fun z hz ↦ h_pos hz
  have h_bdd : BddAbove (norm ∘ Ψ '' verticalClosedStrip 2⁻¹ σ_R) := by
    refine ⟨G₁ * G₂ + G ^ 2, forall_mem_image.2 fun z hz ↦ ?_⟩
    change ‖Ψ z‖ ≤ G₁ * G₂ + G ^ 2
    have h1 : ‖gaussianMellin j z * χ.LFunction z‖ ≤ G₁ := by
      rw [← mellin_gaussianTheta_char hχ_ne h_parity (h_pos hz)]; exact hG₁ z hz
    have hG₁_nonneg : 0 ≤ G₁ := (norm_nonneg _).trans h1
    calc ‖Ψ z‖
      _ ≤ ‖gaussianMellin j z * χ.LFunction z‖ * ‖mollifier j (χ ·) T z‖ +
          ‖gaussianMellin j z‖ ^ 2 :=
        (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_pow])
      _ ≤ G₁ * G₂ + G ^ 2 :=
        add_le_add (mul_le_mul h1 (hG₂ z hz) (norm_nonneg _) hG₁_nonneg)
          (pow_le_pow_left₀ (norm_nonneg _) (hG z hz) 2)
  let weight : ℝ := (s.re - 2⁻¹) / (σ_R - 2⁻¹)
  have h_weight : t / (σ_R - 2⁻¹) ≤ weight :=
    div_le_div_of_nonneg_right (by dsimp only [t]; linarith) h_den_pos.le
  have h_exp : 2 * α * (1 - weight) + -((m : ℝ) + 1) * weight ≤ -(gap / 2) := by
    have hw_nn : 0 ≤ weight := div_nonneg (by linarith) h_den_pos.le
    have h_t_div : t / (σ_R - 2⁻¹) ≤ gap := by
      rw [div_le_iff₀ h_den_pos]
      have h1 : t ≤ (m : ℝ) * gap := (div_le_iff₀ hgap_pos).1 hm_ge
      have h2 : (m : ℝ) ≤ σ_R - 2⁻¹ := by dsimp only [σ_R]; linarith
      nlinarith
    have h_step1 : 2 * α * (1 - weight) + -((m : ℝ) + 1) * weight ≤
        2 * α - ((m : ℝ) + 1) * (t / (σ_R - 2⁻¹)) := by
      have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      nlinarith [h_weight, hα]
    have h_step2 : ((m : ℝ) + 1) * (t / (σ_R - 2⁻¹)) = t - 2⁻¹ * (t / (σ_R - 2⁻¹)) := by
      have h_split : (m : ℝ) + 1 = (σ_R - 2⁻¹) - 2⁻¹ := by dsimp only [σ_R]; ring
      rw [h_split, sub_mul, mul_div_cancel₀ _ h_den_pos.ne']
    dsimp only [t, gap] at h_t_div h_step2 ⊢
    linarith
  calc ‖gaussianMellin j s‖ ^ 2 = ‖Ψ s‖ := by simp [Ψ, h_zero]
    _ ≤ (C * T ^ (2 * α)) ^ (1 - weight) * (C * T ^ (-((m : ℝ) + 1))) ^ weight :=
      norm_le_interp_of_mem_verticalClosedStrip' hσR_gt
        ⟨by linarith, by dsimp only [σ_R]; linarith [Nat.cast_nonneg (α := ℝ) m]⟩
        h_diff.diffContOnCl h_bdd h_left h_right
    _ = C ^ (1 - weight + weight) * T ^ (2 * α * (1 - weight) + -((m : ℝ) + 1) * weight) := by
      rw [mul_rpow hC_pos.le (rpow_nonneg hT.le _), mul_rpow hC_pos.le (rpow_nonneg hT.le _),
        ← rpow_mul hT.le, ← rpow_mul hT.le, mul_mul_mul_comm, ← rpow_add hC_pos, ← rpow_add hT]
    _ ≤ C * T ^ (-(gap / 2)) := by
      rw [sub_add_cancel, rpow_one]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hT_one h_exp) hC_pos.le

variable (j) in
/-- **Three lines.** Let `α > 0`, `σ > 1/2 + 2 α`, let `T` be large in terms of `α`, `σ`, and the
height `H`, and let `χ ≠ 1` be primitive of conductor `q ≤ T²`, with `χ(-1) = (-1) ^ j`. If
`L(s, χ)` has a zero in the box `re s ≥ σ`, `|im s| ≤ H`, then the integral `J(χ, T)` of
`(|θ_χ(u)| + |θ_{μχ}(u)|) / u` over `u > 1 / T` (`thetaTailIntegral`) exceeds `T ^ α`. -/
theorem eventually_rpow_lt_thetaTailIntegral {α σ : ℝ} (hα : 0 < α) (hσ : 1 / 2 + 2 * α < σ)
    (H : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ},
      χ.IsPrimitive → χ ≠ 1 → χ (-1) = (-1) ^ j.val → q ≤ T ^ 2 →
      σ ≤ s.re → |s.im| ≤ H → χ.LFunction s = 0 →
      T ^ α < thetaTailIntegral j (χ ·) T := by
  obtain ⟨C, hC_pos, hC⟩ := three_lines_bound_of_LFunction_eq_zero j hα hσ
  -- `|Γ_j|` has a positive lower bound on the rectangle `1/2 ≤ re s ≤ 31/32`, `|im s| ≤ H`.
  obtain ⟨c, hc_pos, hc⟩ :
      ∃ c > 0, ∀ s ∈ Set.Icc 2⁻¹ (31 / 32) ×ℂ Set.Icc (-H) H, c ≤ ‖gaussianMellin j s‖ :=
    exists_pos_le_norm_gaussianMellin (isCompact_Icc.reProdIm isCompact_Icc)
      fun s hs ↦ lt_of_lt_of_le (by norm_num) (mem_reProdIm.1 hs).1.1
  have h_gap_pos : 0 < (σ - 1 / 2 - 2 * α) / 2 := by linarith
  have h_lim : Tendsto (fun T : ℝ ↦ C * T ^ (-((σ - 1 / 2 - 2 * α) / 2))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop h_gap_pos).const_mul C
  filter_upwards [h_lim.eventually_lt_const (pow_pos hc_pos 2), eventually_gt_atTop 0]
    with T h_small hT q _ χ s hχ hχ_ne h_parity hq h_re h_im h_zero
  have h_re_le : s.re ≤ 31 / 32 := le_of_not_gt fun hs ↦
    LFunction_ne_zero_of_re_gt χ (.inl hχ_ne) hs h_zero
  by_contra! hJ
  refine h_small.not_ge ?_
  calc c ^ 2
    _ ≤ ‖gaussianMellin j s‖ ^ 2 := by grw [hc s ⟨⟨by linarith, h_re_le⟩, abs_le.1 h_im⟩]
    _ ≤ C * T ^ (-((σ - 1 / 2 - 2 * α) / 2)) :=
      hC hχ hχ_ne h_parity hT hq hJ h_zero h_re (h_re_le.trans (by norm_num))

end ThreeLines

lemma norm_jacobiSym_le_one (v : ℤ) (m : ℕ) : ‖(J(v | m) : ℂ)‖ ≤ 1 := by
  obtain h | h | h := trichotomy v m <;> simp [h]

lemma norm_mul_jacobiSym_le_one {α : ℕ → ℂ} (hα : ∀ n : ℕ, ‖α n‖ ≤ 1) (v n : ℕ) :
    ‖α n * J(-v | ordCompl[2] n)‖ ≤ 1 := by
  grw [norm_mul, hα, norm_jacobiSym_le_one, mul_one]

/-- For `b ≠ 0` the Jacobi symbol `(·/b)` is a Dirichlet character modulo `b`: it is built by
twisting with one Legendre symbol at a time. -/
lemma exists_dirichletCharacter_eq_jacobiSym (b : ℕ) :
    ∃ ψ : DirichletCharacter ℂ b, b ≠ 0 → ∀ v : ℤ, ψ v = J(v | b) := by
  induction b using induction_on_primes with
  | zero => simp
  | one => exact ⟨1, fun _ v ↦ by simp [Subsingleton.elim (v : ZMod 1) 1]⟩
  | prime_mul p b hp ih =>
    obtain ⟨ψ, hψ⟩ := ih
    have : Fact p.Prime := ⟨hp⟩
    rw [mul_comm p]
    let ε : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (algebraMap ℤ ℂ)
    refine ⟨(ψ.mul ε).changeLevel (Nat.lcm_dvd (dvd_mul_right b p) (dvd_mul_left p b)), fun hbp v ↦ ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul hbp
    have h_iff : IsCoprime v (b * p : ℕ) ↔ IsCoprime v (b.lcm p : ℕ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.isCoprime_iff_nat_coprime,
        Int.natAbs_natCast, Int.natAbs_natCast, Nat.coprime_mul_iff_right]
      exact ⟨fun ⟨h1, h2⟩ ↦ (h1.mul_right h2).coprime_dvd_right (Nat.lcm_dvd_mul b p),
        fun h ↦ ⟨h.coprime_dvd_right (Nat.dvd_lcm_left b p), h.coprime_dvd_right (Nat.dvd_lcm_right b p)⟩⟩
    by_cases hcop : IsCoprime v (b * p : ℕ)
    · rw [changeLevel_eq_cast_of_dvd' _ _ hcop, mul_apply_int, hψ hb,
        show ε v = (legendreSym p v : ℂ) from rfl, to_jacobiSym,
        mul_right' _ hb hp.ne_zero, Int.cast_mul]
    · rw [(apply_eq_zero_iff _ v).2 hcop]
      have hcop_l : ¬IsCoprime v (b.lcm p : ℕ) := mt h_iff.2 hcop
      have h0 : (ψ.mul ε) v = 0 := (apply_eq_zero_iff (ψ.mul ε) v).2 hcop_l
      rw [mul_apply_int, hψ hb, show ε v = (legendreSym p v : ℂ) from rfl, to_jacobiSym,
        ← Int.cast_mul, ← mul_right' _ hb hp.ne_zero] at h0
      exact h0.symm

/-- If the odd number `m` is not a square, a character modulo `m` whose values are the Jacobi
symbols `(·/m)` is not principal. -/
lemma dirichletCharacter_jacobiSym_ne_one {m : ℕ} (h_odd : Odd m) (h_not_sq : ¬IsSquare m)
    {ψ : DirichletCharacter ℂ m} (hψ : ∀ v : ℤ, ψ v = J(v | m)) : ψ ≠ 1 := by
  have hm : m ≠ 0 := h_odd.pos.ne'
  have : NeZero m := ⟨hm⟩
  rintro rfl
  -- Write `m = c² a` with `a` squarefree. As `a ≠ 1`, it has a prime factor `p`, which is odd.
  obtain ⟨a, c, -, -, rfl, ha⟩ := Nat.sq_mul_squarefree_of_pos h_odd.pos
  have ha_ne : a ≠ 1 := fun h_eq ↦ h_not_sq ⟨c, by rw [h_eq, mul_one, sq]⟩
  obtain ⟨p, hp, b, rfl⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ a := exists_prime_and_dvd ha_ne
  have : Fact p.Prime := ⟨hp⟩
  have hp_two : p ≠ 2 := h_odd.of_mul_right.of_mul_left.ne_two_of_dvd_nat dvd_rfl
  have h_coprime : b.Coprime p := (coprime_of_squarefree_mul ha).symm
  obtain ⟨hc, -, hb⟩ : c ≠ 0 ∧ p ≠ 0 ∧ b ≠ 0 := by simpa using hm
  obtain ⟨ψb, hψb⟩ := exists_dirichletCharacter_eq_jacobiSym b
  -- On units mod `m` we have `(u/c)² = 1`, so the twist of `(·/b)` by `p` would be principal.
  let ε : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (algebraMap ℤ ℂ)
  have h_dvd : b.lcm p ∣ c ^ 2 * (p * b) := by
    rw [h_coprime.lcm_eq_mul]; simp [mul_comm]
  refine mul_ne_one_of_coprime ψb (quadraticChar_ringHomComp_ne_one p hp_two) h_coprime ?_
  refine (changeLevel_eq_one_iff h_dvd).1 (MulChar.ext fun u ↦ ?_)
  let v : ℤ := u.1.cast
  have h_symbol : J(v | c) ^ 2 * (J(v | p) * J(v | b)) = 1 := by
    have h_unit : (J(v | c ^ 2 * (p * b)) : ℂ) = 1 := by simp [← hψ, v]
    rw [mul_right' _ (by simpa) (by simp [hb, hp.ne_zero]), mul_right' _ hp.ne_zero hb,
      jacobiSym.pow_right] at h_unit
    exact_mod_cast h_unit
  have h_sq : J(v | c) ^ 2 = 1 := by
    obtain h_c | h_c | h_c := trichotomy v c <;> simp [h_c] at h_symbol ⊢
  have h_twist : (ψb.mul ε) v = 1 := by
    rw [h_sq, one_mul, mul_comm] at h_symbol
    rw [mul_apply_int, hψb hb, show ε v = (legendreSym p v : ℂ) from rfl, to_jacobiSym]
    exact_mod_cast h_symbol
  rwa [changeLevel_eq_cast_of_dvd, ← intCast_cast, MulChar.one_apply_coe]

/-- If the odd number `m` is not a square, the symbol `(·/m)` is a non-principal character, so the
sharp Pólya–Vinogradov inequality gives
`|∑_{v ∈ [M, M + N)} (-v/m)| ≤ (5 / 3) √m ((2/π) log m + 1/8)`. -/
lemma norm_sum_jacobiSym_le {m : ℕ} (h_odd : Odd m) (h_not_sq : ¬IsSquare m) (M N : ℕ) :
    ‖∑ v ∈ Ico M (M + N), (J(-v | m) : ℂ)‖ ≤ (5 / 3 : ℝ) * √m * ((2 / π) * Real.log m + 1 / 8) := by
  have hm : m ≠ 0 := h_odd.pos.ne'
  have : NeZero m := ⟨hm⟩
  obtain ⟨ψ, hψ⟩ := exists_dirichletCharacter_eq_jacobiSym m
  -- We have `(-v/m) = (-1/m) (v/m)`, so a sign comes out of the sum.
  have h_neg (v : ℕ) : (J(-v | m) : ℂ) = ψ (-1) * ψ v := by simp [← hψ hm, ← map_mul]
  calc _ = ‖ψ (-1)‖ * ‖∑ v ∈ Ico M (M + N), ψ v‖ := by simp_rw [h_neg, ← mul_sum, norm_mul]
    _ ≤ (5 / 3 : ℝ) * √m * ((2 / π) * Real.log m + 1 / 8) := by
      grw [ψ.norm_le_one, one_mul,
        polya_vinogradov (dirichletCharacter_jacobiSym_ne_one h_odd h_not_sq (hψ hm)) M N]

/-- If the odd part `n°` of `n ≠ 0` is not a square, then, for `δ > 0`, the sums of `(-v/n°)` over
`v ≤ X` are at most `(5 / 24 + 20 / (3 * π * δ)) n ^ (1/2 + δ/2)` in absolute value (carrying the
sharp `(5 / 3) √m ((2 / π) log m + 1 / 8)` Pólya–Vinogradov constant directly through). -/
lemma norm_sum_jacobiSym_ordCompl_le (hδ : 0 < δ) {n : ℕ} (hn : n ≠ 0)
    (h_not_sq : ¬IsSquare (ordCompl[2] n)) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, (J(-v | ordCompl[2] n) : ℂ)‖ ≤
      (5 / 24 + 20 / (3 * π * δ)) * (n : ℝ) ^ (1 / 2 + δ / 2) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h_odd : _root_.Odd (ordCompl[2] n) := coprime_two_left.1 (coprime_ordCompl prime_two hn)
  have h_log : (2 / π) * Real.log n + 1 / 8 ≤ (1 / 8 + 4 / (π * δ)) * (n : ℝ) ^ (δ / 2) := by
    have h_one : 1 ≤ (n : ℝ) ^ (δ / 2) := one_le_rpow (mod_cast hn.bot_lt) (half_pos hδ).le
    have h_le : Real.log n ≤ (n : ℝ) ^ (δ / 2) / (δ / 2) := log_le_rpow_div hn_pos.le (half_pos hδ)
    have h_mul : (2 / π) * Real.log n ≤ (4 / (π * δ)) * (n : ℝ) ^ (δ / 2) := by
      calc (2 / π) * Real.log n ≤ (2 / π) * ((n : ℝ) ^ (δ / 2) / (δ / 2)) :=
            mul_le_mul_of_nonneg_left h_le (by positivity)
        _ = (4 / (π * δ)) * (n : ℝ) ^ (δ / 2) := by field
    nlinarith
  set m : ℕ := ordCompl[2] n
  have h_pos : 0 < m := h_odd.pos
  have h_le : m ≤ n := ordCompl_le n 2
  have h_log_le : Real.log (m : ℝ) ≤ Real.log n :=
    Real.log_le_log (mod_cast h_pos) (mod_cast h_le)
  have h_pv_nonneg : 0 ≤ (2 / π) * Real.log (m : ℝ) + 1 / 8 := by
    have h_log_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (mod_cast h_pos)
    positivity
  have h_ico : Ioc 0 X = Ico 1 (1 + X) := by
    rw [← Ico_add_one_add_one_eq_Ioc, zero_add, add_comm]
  calc _ = ‖∑ v ∈ Ico 1 (1 + X), (J(-v | m) : ℂ)‖ := by rw [h_ico]
    _ ≤ (5 / 3 : ℝ) * √(m : ℝ) * ((2 / π) * Real.log (m : ℝ) + 1 / 8) :=
      norm_sum_jacobiSym_le h_odd h_not_sq 1 X
    _ ≤ (5 / 3 : ℝ) * √n * ((2 / π) * Real.log n + 1 / 8) := by gcongr
    _ ≤ (5 / 3 : ℝ) * √n * ((1 / 8 + 4 / (π * δ)) * (n : ℝ) ^ (δ / 2)) := by grw [h_log]
    _ = _ := by rw [rpow_add hn_pos, sqrt_eq_rpow]; ring

/-- For every `A > 0` the weight `w(x) = x ^ j e^(-π x²)` (`gaussianMonomial`) is `≪_A x ^ (-A)`
for `x > 0`. -/
lemma exists_abs_gaussianMonomial_le_rpow {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), |gaussianMonomial j x| ≤ C * x ^ (-A) := by
  refine ⟨7 / 5 * A ^ A, by positivity, fun x hx ↦ (norm_gaussianMonomial_le hx.le).trans ?_⟩
  -- From `x / A ≤ e^(x / A)` we get `(x / A) ^ A ≤ e^x`.
  have h_pow : (x / A) ^ A ≤ rexp x := by
    grw [le_exp_of_log_le (log_le_self (div_pos hx hA).le), ← Real.exp_mul,
      div_mul_cancel₀ x hA.ne']
  calc 7 / 5 * rexp (-x) ^ 2 ≤ 7 / 5 * ((x / A) ^ A)⁻¹ := by
        grw [pow_le_of_le_one (exp_nonneg _) (by simp [hx.le]) two_ne_zero, Real.exp_neg, ← h_pow]
    _ = 7 / 5 * A ^ A * x ^ (-A) := by
      rw [div_rpow hx.le hA.le, inv_div, rpow_neg hx.le, div_eq_mul_inv]; ring

/-- For `A > 0`, `u > 0` and positive integers `n`, `m` we have
`u |w(n u)| |w(m u)| ≪_A u ^ (1 - 2 A) (n m) ^ (-A)`, with `w = gaussianMonomial j` the weight
`x ^ j e^(-π x²)`. -/
lemma exists_mul_abs_gaussianMonomial_mul_le {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ u > (0 : ℝ), ∀ n m : ℕ+,
      u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)| ≤
        C * u ^ (1 - 2 * A) * (n * m : ℝ) ^ (-A) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_gaussianMonomial_le_rpow j hA
  refine ⟨C ^ 2, by positivity, fun u hu n m ↦ ?_⟩
  calc u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)|
    _ ≤ u * (C * (n * u) ^ (-A)) * (C * (m * u) ^ (-A)) := by
      grw [hC _ (by positivity), hC _ (by positivity)]
    _ = C ^ 2 * u ^ (1 - 2 * A) * (n * m : ℝ) ^ (-A) := by
      simp (disch := positivity) only [show 1 - 2 * A = 1 + -A + -A by ring, rpow_add, rpow_one,
        mul_rpow]
      ring

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- For `σ > 1/2` and a positive integer `k`, the terms `(k n m) ^ (-σ)` of the pairs `(n, m)` of
positive integers with `k n m` a square have a nonnegative summable majorant. -/
lemma exists_summable_ge_of_isSquare {σ : ℝ} (hσ : 1 / 2 < σ) (k : ℕ+) :
    ∃ W : ℕ+ × ℕ+ → ℝ, Summable W ∧ (∀ p : ℕ+ × ℕ+, 0 ≤ W p) ∧
      ∀ n m : ℕ+, IsSquare (k * (n * m) : ℕ) → (k * (n * m) : ℝ) ^ (-σ) ≤ W (n, m) := by
  -- Such a pair has `k n = a b²`, `m = a c²`, so `k n m = (a b c)²`. Picking one triple `(a, b, c)`
  -- per square pair gives an injection into `ℕ × ℕ × ℕ`, where `(a b c) ^ (-2 σ)` is summable.
  classical
  have h_zeta : Summable fun a : ℕ ↦ (a : ℝ) ^ (2 * -σ) :=
    summable_nat_rpow.mpr (by linarith)
  let f (x : ℕ × ℕ × ℕ) : ℝ := x.1 ^ (2 * -σ) * (x.2.1 ^ (2 * -σ) * x.2.2 ^ (2 * -σ))
  have hf : Summable f :=
    h_zeta.mul_of_nonneg (h_zeta.mul_of_nonneg h_zeta (fun _ ↦ by positivity) (fun _ ↦ by positivity))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  let S : Set (ℕ+ × ℕ+) := {p | IsSquare (k * (p.1 * p.2) : ℕ)}
  have h_decomp (p : S) : ∃ x : ℕ × ℕ × ℕ,
      (k : ℕ) * p.1.1 = x.1 * x.2.1 ^ 2 ∧ (p.1.2 : ℕ) = x.1 * x.2.2 ^ 2 := by
    obtain ⟨r, hr⟩ := p.2
    obtain ⟨g, b, c, hg, h_cop, hn, rfl⟩ :
        ∃ g b c : ℕ, 0 < g ∧ b.Coprime c ∧ (k : ℕ) * p.1.1 = b * g ∧ r = c * g :=
      exists_coprime' (Nat.gcd_pos_of_pos_left r (mul_pos k.pos p.1.1.pos))
    have h_bm : b * p.1.2 = c ^ 2 * g := Nat.mul_left_cancel hg (by
      calc g * (b * p.1.2) = (b * g) * p.1.2 := by ring
        _ = (k * p.1.1) * p.1.2 := by rw [← hn]
        _ = (c * g) * (c * g) := by rw [mul_assoc, hr]
        _ = g * (c ^ 2 * g) := by ring)
    obtain ⟨a, rfl⟩ : b ∣ g := (h_cop.pow_right 2).dvd_mul_left.mp ⟨p.1.2, h_bm.symm⟩
    refine ⟨(a, b, c), by rw [hn]; ring, Nat.mul_left_cancel (Nat.pos_of_mul_pos_right hg) ?_⟩
    calc b * (p.1.2 : ℕ) = c ^ 2 * (b * a) := h_bm
      _ = b * (a * c ^ 2) := by ring
  choose g hg1 hg2 using h_decomp
  have hg_inj : Function.Injective g := fun p₁ p₂ h ↦ Subtype.ext <| Prod.ext
    (PNat.coe_injective (Nat.mul_left_cancel k.pos (by rw [hg1 p₁, hg1 p₂, h])))
    (PNat.coe_injective (by rw [hg2 p₁, hg2 p₂, h]))
  have h_sub : Summable fun p : S ↦ (k * (p.1.1 * p.1.2) : ℝ) ^ (-σ) :=
    (hf.comp_injective hg_inj).congr fun p ↦ by
      have h_sq_nat : ((k : ℕ) * (p.1.1 * p.1.2)) = ((g p).1 * ((g p).2.1 * (g p).2.2)) ^ 2 := by
        calc (k : ℕ) * (p.1.1 * p.1.2) = (k * p.1.1) * p.1.2 := by ring
          _ = ((g p).1 * (g p).2.1 ^ 2) * ((g p).1 * (g p).2.2 ^ 2) := by rw [hg1 p, hg2 p]
          _ = ((g p).1 * ((g p).2.1 * (g p).2.2)) ^ 2 := by ring
      have h_sq : (k * (p.1.1 * p.1.2) : ℝ) = (((g p).1 : ℝ) * ((g p).2.1 * (g p).2.2)) ^ 2 := by
        exact_mod_cast h_sq_nat
      dsimp only [Function.comp_apply, f]
      rw [h_sq, ← rpow_two, ← rpow_mul (by positivity),
        mul_rpow (Nat.cast_nonneg _) (by positivity),
        mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  refine ⟨S.indicator fun p ↦ (k * (p.1 * p.2) : ℝ) ^ (-σ),
    (summable_subtype_iff_indicator (s := S)).1 h_sub,
    fun p ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) p,
    fun n m h ↦ (Set.indicator_of_mem (show (n, m) ∈ S from h)
      (fun p ↦ (k * (p.1 * p.2) : ℝ) ^ (-σ))).ge⟩

/-- For `σ > 1/2`, the terms `(n m) ^ (-σ)` of the pairs `(n, m)` of positive integers for which
the odd part `ordCompl[2] (n m)` is a square, that is `n m = l²` or `2 l²`, have a nonnegative
summable majorant. -/
lemma exists_summable_ge_of_isSquare_ordCompl {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ W : ℕ+ × ℕ+ → ℝ, Summable W ∧ (∀ p : ℕ+ × ℕ+, 0 ≤ W p) ∧
      ∀ n m : ℕ+, IsSquare (ordCompl[2] (n * m : ℕ)) → (n * m : ℝ) ^ (-σ) ≤ W (n, m) := by
  choose W hW hW_nonneg hW_ge using exists_summable_ge_of_isSquare hσ
  refine ⟨fun p ↦ W 1 p + 2 ^ σ * W 2 p, (hW 1).add ((hW 2).mul_left _),
    fun p ↦ add_nonneg (hW_nonneg 1 p) (mul_nonneg (by positivity) (hW_nonneg 2 p)),
    fun n m ⟨l, hl⟩ ↦ ?_⟩
  have h_eq : 2 ^ (n * m : ℕ).factorization 2 * (l * l) = n * m := by
    simp only [← hl, ordProj_mul_ordCompl_eq_self]
  -- According to the parity of the exponent of `2`, `n m` or `2 n m` is a square.
  obtain ⟨e, he | he⟩ := ((n * m : ℕ).factorization 2).even_or_odd'
  · rw [he, pow_mul'] at h_eq
    have h_sq : IsSquare ((1 : ℕ+) * (n * m) : ℕ) :=
      ⟨2 ^ e * l, by simp [← h_eq, sq, mul_mul_mul_comm]⟩
    exact le_add_of_le_of_nonneg (by simpa using hW_ge 1 n m h_sq)
      (mul_nonneg (by positivity) (hW_nonneg 2 _))
  · rw [he, pow_succ, pow_mul'] at h_eq
    have h_sq : IsSquare ((2 : ℕ+) * (n * m) : ℕ) :=
      ⟨2 ^ (e + 1) * l, by simp [← h_eq, pow_succ, mul_assoc, mul_left_comm]⟩
    have h_two : (2 ^ (-σ) * (n * m : ℝ) ^ (-σ)) ≤ W 2 (n, m) := by
      simpa [mul_rpow] using hW_ge 2 n m h_sq
    rw [rpow_neg zero_le_two, inv_mul_le_iff₀ (by positivity)] at h_two
    exact le_add_of_nonneg_of_le (hW_nonneg 1 _) h_two

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `w = gaussianMonomial j` be the weight `z ^ j e^(-π z²)` and `n°` the odd part of `n`. For
`δ > 0` there is a summable `M`, depending only on `δ` and `j`, such that for `T > 0` and
`u ≥ 1 / T` we have `u |w(n u)| |w(m u)| |∑_{v ≤ T²} (-v/(n m)°)| ≤ M (n, m) T² u ^ (-2 δ)`. This
bounds the term of the pair `(n, m)` in the expanded mean square. -/
lemma exists_summable_mul_norm_sum_jacobiSym_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ+ × ℕ+ → ℝ, Summable M ∧ ∀ T > (0 : ℝ), ∀ u ≥ T⁻¹, ∀ n m : ℕ+,
      u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)| *
          ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, (J(-v | ordCompl[2] (n * m : ℕ)) : ℂ)‖ ≤
        M (n, m) * (T ^ 2 * u ^ (-2 * δ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_mul_abs_gaussianMonomial_mul_le j (A := 1 / 2 + δ) (by positivity)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_mul_abs_gaussianMonomial_mul_le j (A := 3 / 2 + δ) (by positivity)
  obtain ⟨W, hW, hW_nonneg, hW_ge⟩ :=
    exists_summable_ge_of_isSquare_ordCompl (σ := 1 / 2 + δ) (by linarith)
  have h_zeta : Summable fun n : ℕ+ ↦ (n : ℝ) ^ (-1 - δ / 2) :=
    summable_pnat_iff_summable_nat.2 (summable_nat_rpow.2 (by linarith))
  let C₃ : ℝ := C₂ * (5 / 24 + 20 / (3 * π * δ))
  refine ⟨fun p ↦ C₁ * W p + C₃ * ((p.1 : ℝ) ^ (-1 - δ / 2) * (p.2 : ℝ) ^ (-1 - δ / 2)),
    (hW.mul_left C₁).add ((h_zeta.mul_of_nonneg h_zeta (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).mul_left C₃),
    fun T hT u hu n m ↦ ?_⟩
  have hu_pos : 0 < u := (inv_pos.2 hT).trans_le hu
  have hW_pair : 0 ≤ W (n, m) := hW_nonneg _
  by_cases h_sq : IsSquare (ordCompl[2] (n * m : ℕ))
  · -- The sum over `v` is at most `T²`.
    have h_triv : ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, (J(-v | ordCompl[2] (n * m : ℕ)) : ℂ)‖ ≤ T ^ 2 :=
      (norm_sum_le_of_le _ fun _ _ ↦ norm_jacobiSym_le_one _ _).trans
        (by simpa only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one] using
          floor_le (sq_nonneg T))
    calc _
      _ ≤ C₁ * u ^ (1 - 2 * (1 / 2 + δ)) * W (n, m) * T ^ 2 :=
        mul_le_mul ((hC₁ u hu_pos n m).trans
          (mul_le_mul_of_nonneg_left (hW_ge n m h_sq) (by positivity)))
          h_triv (norm_nonneg _) (by positivity)
      _ = C₁ * W (n, m) * (T ^ 2 * u ^ (-2 * δ)) := by
        rw [show 1 - 2 * (1 / 2 + δ) = -2 * δ by ring]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · -- Pólya–Vinogradov bounds the sum over `v`, and the spare factor `u⁻²` is at most `T²`.
    have hu_sq : u ^ (-2 : ℝ) ≤ T ^ 2 := by
      rw [rpow_neg hu_pos.le, rpow_two, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (inv_le_of_inv_le₀ hT hu) 2
    have h_pv : ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, (J(-v | ordCompl[2] (n * m : ℕ)) : ℂ)‖ ≤
        (5 / 24 + 20 / (3 * π * δ)) * (n * m : ℝ) ^ (1 / 2 + δ / 2) := by
      simpa only [Nat.cast_mul] using
        norm_sum_jacobiSym_ordCompl_le hδ (mul_ne_zero n.ne_zero m.ne_zero) h_sq ⌊T ^ 2⌋₊
    calc _
      _ ≤ C₂ * u ^ (1 - 2 * (3 / 2 + δ)) * (n * m : ℝ) ^ (-(3 / 2 + δ)) *
          ((5 / 24 + 20 / (3 * π * δ)) * (n * m : ℝ) ^ (1 / 2 + δ / 2)) :=
        mul_le_mul (hC₂ u hu_pos n m) h_pv (norm_nonneg _) (by positivity)
      _ = C₃ * ((n * m : ℝ) ^ (-(3 / 2 + δ)) * (n * m : ℝ) ^ (1 / 2 + δ / 2)) *
          (u ^ (-2 : ℝ) * u ^ (-2 * δ)) := by
        rw [← rpow_add hu_pos, show -2 + -2 * δ = 1 - 2 * (3 / 2 + δ) by ring]
        ring
      _ ≤ C₃ * ((n : ℝ) ^ (-1 - δ / 2) * (m : ℝ) ^ (-1 - δ / 2)) * (T ^ 2 * u ^ (-2 * δ)) := by
        rw [← rpow_add (by positivity), show -(3 / 2 + δ) + (1 / 2 + δ / 2) = -1 - δ / 2 by ring,
          mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hu_sq (rpow_nonneg hu_pos.le _)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- **Mean value.** Let `n°` be the odd part of `n`, `w(z) = z ^ j e^(-π z²)` and `δ > 0`. For
`T > 0`, `u ≥ 1 / T` and `|αₙ| ≤ 1`, the theta series `θ_v(u) = u ^ (1/2) ∑ₙ αₙ (-v/n°) w(n u)`
(`thetaSeries`) satisfy `∑_{1 ≤ v ≤ T²} |θ_v(u)|² ≪_δ T² u ^ (-2 δ)`. This is a form of an estimate
of Elliott.

It replaces Heath-Brown's quadratic large sieve: here the coefficients are bounded by `1`, the
weight is fixed, and the effective length `1 / u` of the sums is at most `T`, the square root of the
range of `v`. -/
theorem sum_sq_thetaSeries_jacobiSym_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ u ≥ T⁻¹, ∀ α : ℕ → ℂ, (∀ n : ℕ, ‖α n‖ ≤ 1) →
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖thetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u‖ ^ 2 ≤
        C * (T ^ 2 * u ^ (-2 * δ)) := by
  -- Expand the square into a sum over pairs `(n, m)` with the inner sum `∑_v (-v / (n m)°)`.
  obtain ⟨M, hM, hM_ge⟩ := exists_summable_mul_norm_sum_jacobiSym_le j hδ
  refine ⟨∑' p, M p, fun T hT u hu α hα ↦ ?_⟩
  have hu_pos : 0 < u := (inv_pos.2 hT).trans_le hu
  let a (v : ℕ) (n : ℕ+) : ℂ := √u * (α n * J(-v | ordCompl[2] n) * gaussianMonomial j (n * u))
  let θ (v : ℕ) : ℂ := thetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u
  have ha (v : ℕ) : HasSum (a v) (θ v) := (summable_and_norm_gaussianTheta_le (j := j)
    (norm_mul_jacobiSym_le_one hα v) hu_pos).1.hasSum.mul_left (√u : ℂ)
  have h_expand : HasSum (fun p : ℕ+ × ℕ+ ↦ ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, a v p.1 * star (a v p.2))
      (∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, θ v * star (θ v)) :=
    hasSum_sum fun v _ ↦ (ha v).mul (g := star (a v)) (ha v).star
      (summable_mul_of_summable_norm (ha v).summable.norm (ha v).summable.star.norm)
  have h_pair (n m : ℕ+) (v : ℕ) : a v n * star (a v m) =
      α n * star (α m) * (u * gaussianMonomial j (n * u) * gaussianMonomial j (m * u) : ℝ) *
        J(-v | ordCompl[2] (n * m : ℕ)) := by
    have h_sqrt : (√u : ℂ) * √u = u := mod_cast mul_self_sqrt hu_pos.le
    rw [ordCompl_mul, mul_right' _ (ordCompl_pos 2 n.ne_zero).ne' (ordCompl_pos 2 m.ne_zero).ne']
    simp only [a, star_mul', star_intCast, star_def, conj_ofReal, ofReal_mul, Int.cast_mul]
    linear_combination α n * (starRingEnd ℂ) (α m) * gaussianMonomial j (n * u) *
      gaussianMonomial j (m * u) * J(-v | ordCompl[2] n) * J(-v | ordCompl[2] m) * h_sqrt
  calc ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v‖ ^ 2
    _ ≤ ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, θ v * star (θ v)‖ := by
      simp_rw [star_def, mul_conj']
      exact mod_cast le_norm_self _
    _ ≤ _ := h_expand.norm_le_of_bounded (hM.hasSum.mul_right _) fun (n, m) ↦ by
      calc ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, a v n * star (a v m)‖
        _ = ‖α n‖ * ‖α m‖ * (u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)|) *
            ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, (J(-v | ordCompl[2] (n * m : ℕ)) : ℂ)‖ := by
          rw [sum_congr rfl fun v _ ↦ h_pair n m v, ← mul_sum, norm_mul, norm_mul, norm_mul,
            norm_star, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hu_pos]
        _ ≤ M (n, m) * (T ^ 2 * u ^ (-2 * δ)) := by
          have h1 : ‖α n‖ * ‖α m‖ ≤ 1 := by
            simpa only [one_mul] using mul_le_mul (hα n) (hα m) (norm_nonneg _) zero_le_one
          have h2 : ‖α n‖ * ‖α m‖ *
              (u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)|) ≤
              u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)| :=
            mul_le_of_le_one_left (by positivity) h1
          exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (hM_ge T hT u hu n m)

/-- Weighted Cauchy–Schwarz on `(T⁻¹, ∞)` against `u ^ (-δ - 1)`:
`(∫_{1/T}^∞ f(u) / u du)² ≤ (T ^ δ / δ) * ∫_{1/T}^∞ f(u)² u ^ (δ - 1) du` for every `T, δ > 0`. -/
lemma sq_integral_div_le_mul_integral_sq {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf_int : IntegrableOn (fun u : ℝ ↦ f u / u) (Set.Ioi T⁻¹))
    (hf_sq : IntegrableOn (fun u : ℝ ↦ f u ^ 2 * u ^ (δ - 1)) (Set.Ioi T⁻¹)) :
    (∫ u : ℝ in Set.Ioi T⁻¹, f u / u) ^ 2 ≤
      (T ^ δ / δ) * ∫ u : ℝ in Set.Ioi T⁻¹, f u ^ 2 * u ^ (δ - 1) := by
  have hA_int : IntegrableOn (fun u : ℝ ↦ u ^ (-δ - 1)) (Set.Ioi T⁻¹) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (inv_pos.2 hT)
  have hA_val : ∫ u : ℝ in Set.Ioi T⁻¹, u ^ (-δ - 1) = T ^ δ / δ := by
    rw [integral_Ioi_rpow_of_lt (by linarith) (inv_pos.2 hT),
      show (-δ - 1 + 1 : ℝ) = -δ by ring, inv_rpow hT.le, rpow_neg hT.le, inv_inv,
      neg_div_neg_eq]
  set A : ℝ := T ^ δ / δ
  set I : ℝ := ∫ u : ℝ in Set.Ioi T⁻¹, f u / u
  set B : ℝ := ∫ u : ℝ in Set.Ioi T⁻¹, f u ^ 2 * u ^ (δ - 1)
  have hA_pos : 0 < A := by positivity
  set c : ℝ := I / A
  have h_pt (u : ℝ) (hu : u ∈ Set.Ioi T⁻¹) :
      0 ≤ c ^ 2 * u ^ (-δ - 1) - 2 * c * (f u / u) + f u ^ 2 * u ^ (δ - 1) := by
    have hu_pos : 0 < u := (inv_pos.2 hT).trans hu
    have h1 : (u ^ (-δ / 2 - 1 / 2)) ^ 2 = u ^ (-δ - 1) := by
      rw [← rpow_natCast, ← rpow_mul hu_pos.le]; congr 1; norm_num; ring
    have h2 : u ^ (-δ / 2 - 1 / 2) * u ^ (δ / 2 - 1 / 2) = u⁻¹ := by
      rw [← rpow_add hu_pos, show -δ / 2 - 1 / 2 + (δ / 2 - 1 / 2) = -1 by ring, rpow_neg_one]
    have h3 : (u ^ (δ / 2 - 1 / 2)) ^ 2 = u ^ (δ - 1) := by
      rw [← rpow_natCast, ← rpow_mul hu_pos.le]; congr 1; norm_num; ring
    have hsq : (c * u ^ (-δ / 2 - 1 / 2) - f u * u ^ (δ / 2 - 1 / 2)) ^ 2 =
        c ^ 2 * u ^ (-δ - 1) - 2 * c * (f u / u) + f u ^ 2 * u ^ (δ - 1) := by
      calc (c * u ^ (-δ / 2 - 1 / 2) - f u * u ^ (δ / 2 - 1 / 2)) ^ 2
          = c ^ 2 * (u ^ (-δ / 2 - 1 / 2)) ^ 2 -
              2 * c * (f u * (u ^ (-δ / 2 - 1 / 2) * u ^ (δ / 2 - 1 / 2))) +
              f u ^ 2 * (u ^ (δ / 2 - 1 / 2)) ^ 2 := by ring
        _ = c ^ 2 * u ^ (-δ - 1) - 2 * c * (f u / u) + f u ^ 2 * u ^ (δ - 1) := by
              rw [h1, h2, h3, div_eq_mul_inv]
    rw [← hsq]
    exact sq_nonneg _
  have h_nn : 0 ≤ ∫ u : ℝ in Set.Ioi T⁻¹,
      (c ^ 2 * u ^ (-δ - 1) - 2 * c * (f u / u) + f u ^ 2 * u ^ (δ - 1)) :=
    setIntegral_nonneg measurableSet_Ioi h_pt
  have h_eval : ∫ u : ℝ in Set.Ioi T⁻¹,
      (c ^ 2 * u ^ (-δ - 1) - 2 * c * (f u / u) + f u ^ 2 * u ^ (δ - 1)) =
      c ^ 2 * A - 2 * c * I + B := by
    have h_sub_int : IntegrableOn (fun u : ℝ ↦ c ^ 2 * u ^ (-δ - 1) - 2 * c * (f u / u)) (Set.Ioi T⁻¹) :=
      (hA_int.const_mul (c ^ 2)).sub (hf_int.const_mul (2 * c))
    rw [integral_add h_sub_int hf_sq,
      integral_sub (hA_int.const_mul (c ^ 2)) (hf_int.const_mul (2 * c)),
      integral_const_mul, integral_const_mul, hA_val]
  rw [h_eval] at h_nn
  have h_ident : c ^ 2 * A - 2 * c * I + B = B - I ^ 2 / A := by
    dsimp only [c]; field_simp [hA_pos.ne']; ring
  rw [h_ident] at h_nn
  exact (div_le_iff₀ hA_pos).1 (by linarith) |>.trans_eq (mul_comm B A)

/-- For `|c(n)| ≤ 1`, `r > 0`, and `δ > 0`, `‖θ_c(u)‖² u ^ (δ - 1)` is integrable on `(r, ∞)`. -/
private lemma integrableOn_sq_norm_thetaSeries_mul_rpow {j : Fin 2} {c : ℕ → ℂ}
    (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    IntegrableOn (fun u : ℝ ↦ ‖thetaSeries j c u‖ ^ 2 * u ^ (δ - 1)) (Set.Ioi r) := by
  let m : ℕ := ⌈δ⌉₊
  have hm_ge : δ ≤ (m : ℝ) := Nat.le_ceil δ
  let K : ℝ := (49 / 25 : ℝ) / r ^ 2 * (m.factorial : ℝ)
  have h_maj : IntegrableOn (fun u : ℝ ↦ K * rexp (-u)) (Set.Ioi r) :=
    (integrableOn_exp_neg_Ioi r).const_mul K
  have h_le (u : ℝ) (hu : r < u) :
      ‖‖thetaSeries j c u‖ ^ 2 * u ^ (δ - 1)‖ ≤ K * rexp (-u) := by
    have hu_pos : 0 < u := hr.trans hu
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (rpow_nonneg hu_pos.le _))]
    have hθ : ‖thetaSeries j c u‖ ^ 2 ≤ (49 / 25 : ℝ) * rexp (-2 * u) / u := by
      have h1 := norm_thetaSeries_le (j := j) hc hu_pos
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [div_pow, mul_pow, Real.sq_sqrt hu_pos.le, ← Real.exp_nat_mul] at h2
      norm_num at h2
      simpa only [neg_mul] using h2
    have hu_pow : u ^ δ ≤ (m.factorial : ℝ) * rexp u := by
      have hm_fact : (1 : ℝ) ≤ m.factorial := Nat.one_le_cast.2 (Nat.factorial_pos m)
      rcases le_or_gt u 1 with hu1 | hu1
      · calc u ^ δ ≤ 1 := rpow_le_one hu_pos.le hu1 hδ.le
          _ ≤ (m.factorial : ℝ) * 1 := by linarith
          _ ≤ (m.factorial : ℝ) * rexp u :=
              mul_le_mul_of_nonneg_left (one_le_exp hu_pos.le) (by positivity)
      · calc u ^ δ ≤ u ^ (m : ℝ) := rpow_le_rpow_of_exponent_le hu1.le hm_ge
          _ = u ^ m := rpow_natCast u m
          _ ≤ (m.factorial : ℝ) * rexp u := by
              have hdiv := Real.pow_div_factorial_le_exp u hu_pos.le m
              exact (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).1 hdiv |>.trans_eq
                (mul_comm _ _)
    have h_u2 : u ^ (-2 : ℝ) ≤ 1 / r ^ 2 := by
      rw [rpow_neg hu_pos.le, rpow_two, one_div]
      exact inv_anti₀ (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le hu.le 2)
    have h_split : u⁻¹ * u ^ (δ - 1) = u ^ (-2 : ℝ) * u ^ δ := by
      rw [← rpow_neg_one, ← rpow_add hu_pos, ← rpow_add hu_pos]; congr 1; ring
    calc ‖thetaSeries j c u‖ ^ 2 * u ^ (δ - 1)
        ≤ ((49 / 25 : ℝ) * rexp (-2 * u) / u) * u ^ (δ - 1) :=
          mul_le_mul_of_nonneg_right hθ (rpow_nonneg hu_pos.le _)
      _ = (49 / 25 : ℝ) * rexp (-2 * u) * (u ^ (-2 : ℝ) * u ^ δ) := by
          rw [div_eq_mul_inv, mul_assoc, h_split]
      _ ≤ (49 / 25 : ℝ) * rexp (-2 * u) * ((1 / r ^ 2) * ((m.factorial : ℝ) * rexp u)) := by
          gcongr
      _ = K * (rexp (-2 * u) * rexp u) := by dsimp only [K]; ring
      _ = K * rexp (-u) := by rw [← Real.exp_add]; congr 2; ring
  have h_meas : Measurable fun u : ℝ ↦ ‖thetaSeries j c u‖ ^ 2 * u ^ (δ - 1) :=
    (measurable_thetaSeries.norm.pow_const 2).mul (measurable_id.pow_const _)
  exact h_maj.mono' h_meas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi h_le)

/-- **Second moment of the tail integral**: for `δ > 0`, `T > 0`, and `|αₙ| ≤ 1`,
`∑_{0 < v ≤ T²} (∫_{1/T}^∞ |θ_v(u)| du / u)² ≤ C T ^ (2 + 2 δ)`.
Applying Cauchy–Schwarz inside the `u`-integral preserves the second moment in `v` instead of
collapsing it to a first moment, doubling the zero-density saving exponent. -/
lemma sum_sq_integral_norm_thetaSeries_div_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ α : ℕ → ℂ, (∀ n : ℕ, ‖α n‖ ≤ 1) →
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊,
          (∫ u : ℝ in Set.Ioi T⁻¹,
              ‖thetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u‖ / u) ^ 2 ≤
        C * T ^ (2 + 2 * δ) := by
  obtain ⟨C, hC⟩ := sum_sq_thetaSeries_jacobiSym_le j hδ
  refine ⟨C / δ ^ 2, fun T hT α hα ↦ ?_⟩
  let θ (v : ℕ) : ℝ → ℂ := thetaSeries j fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)
  have h_int (v : ℕ) : IntegrableOn (fun u ↦ ‖θ v u‖ / u) (Set.Ioi T⁻¹) :=
    integrableOn_norm_thetaSeries_div (norm_mul_jacobiSym_le_one hα v) (inv_pos.2 hT)
  have h_sq_int (v : ℕ) : IntegrableOn (fun u ↦ ‖θ v u‖ ^ 2 * u ^ (δ - 1)) (Set.Ioi T⁻¹) :=
    integrableOn_sq_norm_thetaSeries_mul_rpow (norm_mul_jacobiSym_le_one hα v) (inv_pos.2 hT) hδ
  calc ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, (∫ u : ℝ in Set.Ioi T⁻¹, ‖θ v u‖ / u) ^ 2
      ≤ ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊,
          (T ^ δ / δ) * ∫ u : ℝ in Set.Ioi T⁻¹, ‖θ v u‖ ^ 2 * u ^ (δ - 1) :=
        Finset.sum_le_sum fun v _ ↦ sq_integral_div_le_mul_integral_sq hT hδ (h_int v) (h_sq_int v)
    _ = (T ^ δ / δ) * ∫ u : ℝ in Set.Ioi T⁻¹,
          ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v u‖ ^ 2 * u ^ (δ - 1) := by
        rw [← Finset.mul_sum, integral_finsetSum _ fun v _ ↦ h_sq_int v]
    _ ≤ (T ^ δ / δ) * ∫ u : ℝ in Set.Ioi T⁻¹, C * T ^ 2 * u ^ (-δ - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine setIntegral_mono_on (integrable_finsetSum _ fun v _ ↦ h_sq_int v)
          ((integrableOn_Ioi_rpow_of_lt (by linarith) (inv_pos.2 hT)).const_mul _) measurableSet_Ioi
          fun u (hu : T⁻¹ < u) ↦ ?_
        have hu_pos : 0 < u := (inv_pos.2 hT).trans hu
        rw [← Finset.sum_mul]
        calc (∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v u‖ ^ 2) * u ^ (δ - 1)
            ≤ (C * (T ^ 2 * u ^ (-2 * δ))) * u ^ (δ - 1) :=
              mul_le_mul_of_nonneg_right (hC T hT u hu.le α hα) (rpow_nonneg hu_pos.le _)
          _ = C * T ^ 2 * u ^ (-δ - 1) := by
              rw [mul_assoc, mul_assoc, ← rpow_add hu_pos, ← mul_assoc]
              congr 2; ring
    _ = C / δ ^ 2 * T ^ (2 + 2 * δ) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (inv_pos.2 hT),
          show (-δ - 1 + 1 : ℝ) = -δ by ring, inv_rpow hT.le, rpow_neg hT.le, inv_inv,
          neg_div_neg_eq]
        have hT_pow : T ^ δ * (T ^ 2 * T ^ δ) = T ^ (2 + 2 * δ) := by
          rw [← rpow_natCast T 2, Nat.cast_ofNat, ← rpow_add hT, ← rpow_add hT]; congr 1; ring
        calc (T ^ δ / δ) * (C * T ^ 2 * (T ^ δ / δ))
            = (C / δ ^ 2) * (T ^ δ * (T ^ 2 * T ^ δ)) := by ring
          _ = C / δ ^ 2 * T ^ (2 + 2 * δ) := by rw [hT_pow]

/-- **Second moment of `thetaTailIntegral`**: for `δ, T > 0` and `|αₙ| ≤ 1`,
`∑_{0 < v ≤ T²} thetaTailIntegral j (fun n ↦ α n * (-v/n°)) T ^ 2 ≪_δ T ^ (2 + 2 * δ)`
(strictly superseding the former first-moment `sum_thetaTailIntegral_le`). -/
lemma sum_sq_thetaTailIntegral_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ α : ℕ → ℂ, (∀ n : ℕ, ‖α n‖ ≤ 1) →
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊,
          thetaTailIntegral j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) T ^ 2 ≤
        C * T ^ (2 + 2 * δ) := by
  obtain ⟨C, hC⟩ := sum_sq_integral_norm_thetaSeries_div_le j hδ
  refine ⟨4 * C, fun T hT α hα ↦ ?_⟩
  have h_pt (v : ℕ) :
      thetaTailIntegral j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) T ^ 2 ≤
        2 * (∫ u : ℝ in Set.Ioi T⁻¹,
            ‖thetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u‖ / u) ^ 2 +
        2 * (∫ u : ℝ in Set.Ioi T⁻¹,
            ‖thetaSeries j (fun n : ℕ ↦ (α n * μ n) * J(-v | ordCompl[2] n)) u‖ / u) ^ 2 := by
    rw [thetaTailIntegral_eq_add (norm_mul_jacobiSym_le_one hα _) hT]
    have hfun : (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n) * μ n) =
        (fun n : ℕ ↦ (α n * μ n) * J(-v | ordCompl[2] n)) := funext fun n ↦ by ring
    rw [hfun]
    nlinarith [sq_nonneg ((∫ u : ℝ in Set.Ioi T⁻¹,
        ‖thetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u‖ / u) -
      (∫ u : ℝ in Set.Ioi T⁻¹,
        ‖thetaSeries j (fun n : ℕ ↦ (α n * μ n) * J(-v | ordCompl[2] n)) u‖ / u))]
  calc ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊,
          thetaTailIntegral j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) T ^ 2
      ≤ ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊,
          (2 * (∫ u : ℝ in Set.Ioi T⁻¹,
              ‖thetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u‖ / u) ^ 2 +
            2 * (∫ u : ℝ in Set.Ioi T⁻¹,
              ‖thetaSeries j (fun n : ℕ ↦ (α n * μ n) * J(-v | ordCompl[2] n)) u‖ / u) ^ 2) :=
        Finset.sum_le_sum fun v _ ↦ h_pt v
    _ = 2 * (∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, (∫ u : ℝ in Set.Ioi T⁻¹,
              ‖thetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u‖ / u) ^ 2) +
        2 * (∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, (∫ u : ℝ in Set.Ioi T⁻¹,
              ‖thetaSeries j (fun n : ℕ ↦ (α n * μ n) * J(-v | ordCompl[2] n)) u‖ / u) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (C * T ^ (2 + 2 * δ)) + 2 * (C * T ^ (2 + 2 * δ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hC T hT α hα) zero_le_two)
          (mul_le_mul_of_nonneg_left (hC T hT _ (norm_mul_moebius_le_one hα)) zero_le_two)
    _ = 4 * C * T ^ (2 + 2 * δ) := by ring

/-- For a prime `d ≡ 7 mod 8` and `n ≠ 0`, `(2/d) = 1` and reciprocity give `(n/d) = (-d/n°)`, with
`n°` the odd part of `n`. -/
lemma legendreSym_eq_jacobiSym_ordCompl {d : ℕ} [Fact d.Prime] (h8 : d % 8 = 7) {n : ℕ}
    (hn : n ≠ 0) : legendreSym d n = J(-d | ordCompl[2] n) := by
  obtain ⟨k, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hn
  have hd : Odd d := odd_iff.2 (by omega)
  have h_two : J(2 | d) = 1 := by
    rw [jacobiSym.at_two hd, χ₈_nat_mod_eight, h8]
    rfl
  calc legendreSym d (2 ^ k * m : ℕ)
    _ = J(m | d) := by simp [to_jacobiSym, mul_left, pow_left, h_two]
    _ = J(-1 | m) * J(d | m) := by
      rw [quadratic_reciprocity' hm hd, qrSign, χ₄_nat_three_mod_four (by omega)]
    _ = J(-d | ordCompl[2] (2 ^ k * m)) := by
      rw [ordCompl_pow_mul_of_not_dvd k prime_two hm.not_two_dvd_nat, ← mul_left, neg_one_mul]

/-- The product `ψ.mul ε` of two primitive characters of coprime moduli `M` and `d` (of level
`M.lcm d = M * d`) is primitive. -/
lemma isPrimitive_mul_of_coprime {M d : ℕ} [NeZero M] [NeZero d] {ψ : DirichletCharacter ℂ M}
    {ε : DirichletCharacter ℂ d} (hψ : ψ.IsPrimitive) (hε : ε.IsPrimitive) (hM : M.Coprime d) :
    (ψ.mul ε).IsPrimitive := by
  have h_mul : ψ.mul ε =
      ψ.changeLevel (Nat.dvd_lcm_left M d) * ε.changeLevel (Nat.dvd_lcm_right M d) := rfl
  have h_dvd (χ : DirichletCharacter ℂ (M.lcm d)) :
      (ψ.mul ε * χ⁻¹).conductor ∣ (ψ.mul ε).conductor * χ.conductor := by
    grw [conductor_mul_dvd_lcm_conductor, Nat.lcm_dvd_mul, conductor_inv]
  have hψ_cond : ψ.conductor = M := hψ
  have hε_cond : ε.conductor = d := hε
  have hMn : M ∣ (ψ.mul ε).conductor * d := by
    have h1 := h_dvd (ε.changeLevel (Nat.dvd_lcm_right M d))
    rw [show ψ.mul ε * (ε.changeLevel (Nat.dvd_lcm_right M d))⁻¹ =
        ψ.changeLevel (Nat.dvd_lcm_left M d) by rw [h_mul, mul_inv_cancel_right],
      conductor_changeLevel, hψ_cond, conductor_changeLevel, hε_cond] at h1
    exact h1
  have hdn : d ∣ (ψ.mul ε).conductor * M := by
    have h1 := h_dvd (ψ.changeLevel (Nat.dvd_lcm_left M d))
    rw [show ψ.mul ε * (ψ.changeLevel (Nat.dvd_lcm_left M d))⁻¹ =
        ε.changeLevel (Nat.dvd_lcm_right M d) by rw [h_mul, mul_comm, inv_mul_cancel_left],
      conductor_changeLevel, hε_cond, conductor_changeLevel, hψ_cond] at h1
    exact h1
  have h_prod_dvd : M * d ∣ (ψ.mul ε).conductor :=
    hM.mul_dvd_of_dvd_of_dvd (hM.dvd_mul_right.mp hMn) (hM.symm.dvd_mul_right.mp hdn)
  exact (ψ.mul ε).conductor_dvd_level.antisymm ((Nat.lcm_dvd_mul M d).trans h_prod_dvd)

/-- The Legendre symbol modulo an odd prime `d`, mapped to `ℂ`, is a primitive Dirichlet character
modulo `d`. -/
lemma isPrimitive_quadraticChar_ringHomComp {d : ℕ} [Fact d.Prime] (h2 : d ≠ 2) :
    DirichletCharacter.IsPrimitive
      ((quadraticChar (ZMod d)).ringHomComp (algebraMap ℤ ℂ) : DirichletCharacter ℂ d) :=
  ((dvd_prime Fact.out).1 (conductor_dvd_level _)).resolve_left
    (mt eq_one_iff_conductor_eq_one.2 (quadraticChar_ringHomComp_ne_one d h2))

/-- The number `d` is a prime, and the `L`-function of the twist
`ψ.mul ((quadraticChar (ZMod d)).ringHomComp (algebraMap ℤ ℂ))` has a zero in the box `re s ≥ β`,
`|im s| ≤ H`. -/
structure IsPrimeWithTwistZero (ψ : DirichletCharacter ℂ N) (β H : ℝ) (d : ℕ) : Prop where
  /-- The number `d` is prime. -/
  [prime : Fact d.Prime]
  /-- The function `L(s, ψ (·/d))` vanishes at a point of the box. -/
  exists_zero : ∃ s : ℂ, β ≤ s.re ∧ |s.im| ≤ H ∧
    (ψ.mul ((quadraticChar (ZMod d)).ringHomComp (algebraMap ℤ ℂ))).LFunction s = 0

open scoped Classical in
/-- Let `ψ` be primitive modulo `M`, `σ > 1/2`, `θ < σ - 1/2`, and `H` real. Then only
`O(T ^ (2 - θ))` primes `d ≡ 7 mod 8` with `M d ≤ T²` and prime to `M` have a twist `ψ (·/d)` whose
`L`-function has a zero in the box `re s ≥ σ`, `|im s| ≤ H` (`IsPrimeWithTwistZero`). -/
lemma exists_card_zero_mul_quadraticChar_le {σ θ : ℝ} (hσ : 1 / 2 < σ)
    (hθ : θ < σ - 1 / 2) (H : ℝ) {M : ℕ} [NeZero M]
    {ψ : DirichletCharacter ℂ M} (hψ : ψ.IsPrimitive) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
      #{d ∈ Ioc 0 ⌊T ^ 2⌋₊ | d % 8 = 7 ∧ M.Coprime d ∧ M * d ≤ T ^ 2 ∧
        IsPrimeWithTwistZero ψ σ H d} ≤ C * T ^ (2 - θ) := by
  -- The parity `j` of the twists does not depend on `d`: it is opposite to that of `ψ`.
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, ψ (-1) = -(-1) ^ j.val := ψ.even_or_odd.elim
    (fun h ↦ ⟨1, h.trans (by norm_num)⟩) fun h ↦ ⟨0, h.trans (by norm_num)⟩
  set θ₀ : ℝ := max 0 θ
  have hθ₀_lt : θ₀ < σ - 1 / 2 := max_lt (by linarith) hθ
  set α : ℝ := ((σ - 1 / 2) + θ₀) / 4
  have hα_pos : 0 < α := by
    have : 0 ≤ θ₀ := le_max_left _ _
    dsimp only [α]; linarith
  have hσ_gt : 1 / 2 + 2 * α < σ := by dsimp only [α]; linarith
  set δ' : ℝ := (2 * α - θ₀) / 2
  have hδ'_pos : 0 < δ' := by dsimp only [δ', α]; linarith
  obtain ⟨C, hC⟩ := sum_sq_thetaTailIntegral_le j hδ'_pos
  refine ⟨max C 0, ?_⟩
  filter_upwards [eventually_rpow_lt_thetaTailIntegral j hα_pos hσ_gt H, eventually_ge_atTop (1 : ℝ)]
    with T h_lines hT1
  have hT : 0 < T := zero_lt_one.trans_le hT1
  let F (v : ℕ) : ℝ := thetaTailIntegral j (fun n : ℕ ↦ ψ n * J(-v | ordCompl[2] n)) T
  have h_large (d : ℕ) (h8 : d % 8 = 7) (hM : M.Coprime d) (hd : M * d ≤ T ^ 2)
      (h_twist : IsPrimeWithTwistZero ψ σ H d) : T ^ α < F d := by
    have : Fact d.Prime := h_twist.prime
    obtain ⟨s, h_re, h_im, h_zero⟩ := h_twist.exists_zero
    let ε : DirichletCharacter ℂ d := (quadraticChar (ZMod d)).ringHomComp (algebraMap ℤ ℂ)
    have hε_int (k : ℤ) : ε k = (legendreSym d k : ℂ) := by
      simp [ε, legendreSym]
    have h_par : (ψ.mul ε) (-1) = (-1) ^ j.val := by
      have h1 := mul_apply_int ψ ε (-1)
      rw [hε_int (-1)] at h1
      simp only [Int.cast_neg, Int.cast_one] at h1
      rw [hj, legendreSym.at_neg_one (show d ≠ 2 by omega),
        χ₄_nat_three_mod_four (show d % 4 = 3 by omega)] at h1
      simpa using h1
    have h_coeff (n : ℕ+) : (ψ.mul ε) n = ψ n * J(-d | ordCompl[2] (n : ℕ)) := by
      have h1 := mul_apply_int ψ ε (n : ℕ)
      rw [hε_int (n : ℕ), legendreSym_eq_jacobiSym_ordCompl h8 n.ne_zero] at h1
      simpa using h1
    have hd_lcm : (M.lcm d : ℝ) ≤ T ^ 2 := by
      rw [hM.lcm_eq_mul]; exact_mod_cast hd
    have h_lt := h_lines
      (isPrimitive_mul_of_coprime hψ (isPrimitive_quadraticChar_ringHomComp (by omega)) hM)
      (mul_ne_one_of_coprime ψ (quadraticChar_ringHomComp_ne_one d (by omega)) hM)
      h_par hd_lcm h_re h_im h_zero
    have h_eq_F : thetaTailIntegral j (fun n : ℕ ↦ (ψ.mul ε) n) T = F d := by
      simp only [F, thetaTailIntegral, thetaSeries, gaussianTheta, h_coeff]
    rwa [h_eq_F] at h_lt
  -- The number of these primes times `T ^ (2 * α)` is at most `∑ F v ^ 2`.
  refine le_of_mul_le_mul_right ?_ (rpow_pos_of_pos hT (2 * α))
  let S : Finset ℕ := {d ∈ Ioc 0 ⌊T ^ 2⌋₊ | d % 8 = 7 ∧ M.Coprime d ∧ M * d ≤ T ^ 2 ∧
    IsPrimeWithTwistZero ψ σ H d}
  have hT_sq : T ^ (2 * α) = (T ^ α) ^ 2 := by
    rw [← rpow_natCast (T ^ α) 2, ← rpow_mul hT.le]; congr 1; norm_num; ring
  calc #S * T ^ (2 * α)
    _ ≤ ∑ d ∈ S, F d ^ 2 := by
      simpa using card_nsmul_le_sum S (fun v ↦ F v ^ 2) _ fun d hd_mem ↦ by
        obtain ⟨_, h8, hM, hd, h_twist⟩ := mem_filter.1 hd_mem
        rw [hT_sq]
        exact pow_le_pow_left₀ (rpow_nonneg hT.le _) (h_large d h8 hM hd h_twist).le 2
    _ ≤ ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, F v ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ ↦ sq_nonneg _
    _ ≤ C * T ^ (2 + 2 * δ') := hC T hT _ fun n ↦ ψ.norm_le_one n
    _ ≤ max C 0 * T ^ (2 + 2 * δ') := mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hT.le _)
    _ = max C 0 * T ^ (2 - θ₀) * T ^ (2 * α) := by
      rw [mul_assoc, ← rpow_add hT]
      congr 2; dsimp only [δ']; ring
    _ ≤ max C 0 * T ^ (2 - θ) * T ^ (2 * α) := by
      have hθ_le : 2 - θ₀ ≤ 2 - θ := by linarith [le_max_right (0 : ℝ) θ]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hT1 hθ_le) (le_max_right _ _))
        (rpow_nonneg hT.le _)

/-- A prime `d` of the class `a` modulo `N` is bad if some `L(s, ξ (·/d))`, with `ξ` modulo `N`, has
a zero in the box `re s ≥ β`, `|im s| ≤ H`. -/
def IsBadPrime (a : ZMod N) (β H : ℝ) (d : ℕ) : Prop :=
  (d : ZMod N) = a ∧ ∃ ξ : DirichletCharacter ℂ N, IsPrimeWithTwistZero ξ β H d

open scoped Classical in
/-- **Bad primes are rare.** Let `β > 1/2`, `θ < (β - 1/2) / 2`, and let `a` be a class modulo `N`
all of whose primes are `≡ 7 mod 8` and prime to `N` (this holds if `8 ∣ N` and `a ≡ 7 mod 8` is
prime to `N`). The number of primes `d ≤ X` of the class that are bad (`IsBadPrime`: some
`L(s, ξ (·/d))` with `ξ` modulo `N` has a zero with `re s ≥ β`, `|im s| ≤ H`) is
`O(X ^ (1 - θ))`. -/
lemma zero_density_mul_quadraticChar {N : ℕ} [NeZero N] {β θ : ℝ} (hβ : 1 / 2 < β)
    (hθ : θ < (β - 1 / 2) / 2) (H : ℝ) {a : ZMod N}
    (h_class : ∀ d : ℕ, d.Prime → (d : ZMod N) = a → d % 8 = 7 ∧ N.Coprime d) :
    (fun X : ℕ ↦ (#{d ∈ Ioc 0 X | IsBadPrime a β H d} : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) ^ (1 - θ) := by
  -- Take `T² = N X`, pass from each `ξ` to the primitive character that induces it, and sum.
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h_exists (ξ : DirichletCharacter ℂ N) :
      ∃ (M : ℕ) (hMN : M ∣ N) (ψ : DirichletCharacter ℂ M),
        NeZero M ∧ ψ.IsPrimitive ∧ changeLevel hMN ψ = ξ :=
    exists_isPrimitive_changeLevel_eq ξ
  choose M hMN ψ hM hψ h_induced using h_exists
  let S (ξ : DirichletCharacter ℂ N) (T : ℝ) : Finset ℕ :=
    {d ∈ Ioc 0 ⌊T ^ 2⌋₊ | d % 8 = 7 ∧ (M ξ).Coprime d ∧ M ξ * d ≤ T ^ 2 ∧
      IsPrimeWithTwistZero (ψ ξ) β H d}
  have h_card (ξ : DirichletCharacter ℂ N) :
      ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, #(S ξ T) ≤ C * T ^ (2 - 2 * θ) :=
    exists_card_zero_mul_quadraticChar_le hβ (by linarith) H (hψ ξ)
  choose C hC using h_card
  have h_tendsto : Tendsto (fun X : ℕ ↦ √(N * X)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hN)
  refine .of_bound ((∑ ξ, C ξ) * N ^ (1 - θ)) ?_
  -- The bounds for all `ξ` hold at `T = √(N X)` once `X` is large.
  filter_upwards [h_tendsto.eventually (eventually_all.2 hC)] with X hX
  set T : ℝ := √(N * X)
  have hT : T ^ 2 = N * X := sq_sqrt (by positivity)
  have h_pow : T ^ (2 - 2 * θ) = N ^ (1 - θ) * X ^ (1 - θ) := by
    rw [← mul_rpow hN.le X.cast_nonneg, ← hT, ← rpow_natCast_mul (sqrt_nonneg _), Nat.cast_ofNat]
    congr 1; ring
  suffices h_subset : {d ∈ Ioc 0 X | IsBadPrime a β H d} ⊆ univ.biUnion (S · T) by
    rw [Real.norm_natCast, norm_of_nonneg (by positivity), mul_assoc, ← h_pow, sum_mul]
    calc (#{d ∈ Ioc 0 X | IsBadPrime a β H d} : ℝ)
      _ ≤ ∑ ξ, (#(S ξ T) : ℝ) := mod_cast (card_le_card h_subset).trans card_biUnion_le
      _ ≤ ∑ ξ, C ξ * T ^ (2 - 2 * θ) := sum_le_sum fun ξ _ ↦ hX ξ
  intro d hd
  obtain ⟨hd_mem, hd_class, ξ, h_twist⟩ := mem_filter.1 hd
  have hd_prime : Fact d.Prime := h_twist.prime
  obtain ⟨s, h_re, h_im, h_zero⟩ := h_twist.exists_zero
  obtain ⟨hd_pos, hd_le⟩ := mem_Ioc.1 hd_mem
  obtain ⟨h8, h_coprime⟩ := h_class d hd_prime.out hd_class
  have h_coprime' : (M ξ).Coprime d := h_coprime.of_dvd_left (hMN ξ)
  have h_cond : M ξ * d ≤ N * X := Nat.mul_le_mul (le_of_dvd (NeZero.pos N) (hMN ξ)) hd_le
  -- The `L`-functions of the two twists differ by Euler factors, which do not vanish at `s`.
  let ε : DirichletCharacter ℂ d := (quadraticChar (ZMod d)).ringHomComp (algebraMap ℤ ℂ)
  have h_lcm_dvd : (M ξ).lcm d ∣ N.lcm d :=
    Nat.lcm_dvd (dvd_trans (hMN ξ) (Nat.dvd_lcm_left N d)) (Nat.dvd_lcm_right N d)
  have h_level : ξ.mul ε = ((ψ ξ).mul ε).changeLevel h_lcm_dvd := by
    conv_lhs => rw [← h_induced ξ]
    change (changeLevel (Nat.dvd_lcm_left N d) (changeLevel (hMN ξ) (ψ ξ)) *
        changeLevel (Nat.dvd_lcm_right N d) ε) =
      changeLevel h_lcm_dvd (changeLevel (Nat.dvd_lcm_left (M ξ) d) (ψ ξ) *
        changeLevel (Nat.dvd_lcm_right (M ξ) d) ε)
    simp [map_mul, ← changeLevel_trans]
  have h_zero' : ((ψ ξ).mul ε).LFunction s = 0 := by
    rw [h_level, LFunction_changeLevel _ _
        (.inl (mul_ne_one_of_coprime (ψ ξ) (quadraticChar_ringHomComp_ne_one d (by omega)) h_coprime'))]
      at h_zero
    exact (mul_eq_zero.1 h_zero).resolve_right (prod_euler_factor_ne_zero _ (by linarith))
  have h_cond' : (M ξ : ℝ) * d ≤ T ^ 2 :=
    (mod_cast h_cond : (M ξ : ℝ) * d ≤ N * X).trans hT.ge
  refine mem_biUnion.2 ⟨ξ, mem_univ ξ, mem_filter.2 ⟨mem_Ioc.2 ⟨hd_pos, ?_⟩,
    h8, h_coprime', h_cond', ⟨s, h_re, h_im, h_zero'⟩⟩⟩
  rw [hT, ← Nat.cast_mul, floor_natCast]
  exact (Nat.le_mul_of_pos_left d (NeZero.pos _)).trans h_cond

/-- **Choice of the prime.** Let `β > 1/2`, `H` real and `a` an invertible class mod `N` all of
whose primes are `≡ 7 mod 8` and prime to `N`. For some prime `d` of the class no
`L(s, ξ (·/d))` (`(ξ.mul ((quadraticChar (ZMod d)).ringHomComp (algebraMap ℤ ℂ))).LFunction`),
`ξ` mod `N`, vanishes in `β ≤ re s`, `|im s| ≤ H`.

The bound on bad primes is played against the divergence of `∑ log p / p` over the class
(Dirichlet), so the prime number theorem for progressions is not needed. -/
lemma exists_LFunction_mul_quadraticChar_ne_zero {N : ℕ} [NeZero N] {β : ℝ} (H : ℝ) {a : ZMod N}
    (hβ : 1 / 2 < β) (ha : IsUnit a)
    (h_class : ∀ d : Primes, ((d : ℕ) : ZMod N) = a → (d : ℕ) % 8 = 7 ∧ N.Coprime d) :
    ∃ d : Primes, ((d : ℕ) : ZMod N) = a ∧ ∀ (ξ : DirichletCharacter ℂ N) (s : ℂ),
      β ≤ s.re → |s.im| ≤ H →
        (ξ.mul ((quadraticChar (ZMod d)).ringHomComp (algebraMap ℤ ℂ))).LFunction s ≠ 0 := by
  classical
  -- For `31 / 32 < β`, every prime `d` in the class works directly from Cureton–Thorner.
  by_cases hβ_gt : 31 / 32 < β
  · obtain ⟨p, hp, hpa⟩ : ∃ p : ℕ, p.Prime ∧ (p : ZMod N) = a := by
      by_contra! h_none
      refine not_summable_residueClass_prime_div ha (summable_zero.congr fun n ↦ ?_)
      by_cases hp : n.Prime
      · simp [hp, residueClass, h_none n hp]
      · simp [hp]
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero (N.lcm p) := ⟨Nat.lcm_ne_zero (NeZero.ne N) hp.ne_zero⟩
    obtain ⟨h8, hcop⟩ := h_class ⟨p, hp⟩ hpa
    have hp2 : p ≠ 2 := by change p % 8 = 7 at h8; omega
    exact ⟨⟨p, hp⟩, hpa, fun ξ s hs _ ↦
      LFunction_ne_zero_of_re_gt _
        (.inl (mul_ne_one_of_coprime ξ (quadraticChar_ringHomComp_ne_one p hp2) hcop))
        (hβ_gt.trans_le hs)⟩
  have hβ_le : β ≤ 31 / 32 := not_lt.1 hβ_gt
  set θ : ℝ := (β - 1 / 2) / 4
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt : θ < (β - 1 / 2) / 2 := by dsimp only [θ]; linarith
  -- If every prime of the class were bad, only `O(X ^ (1 - θ))` of them would be at most `X`,
  -- so `∑ log d / d` over the class would converge.
  by_contra! h_all
  have h_bad (d : Primes) (hd_class : ((d : ℕ) : ZMod N) = a) :
      IsBadPrime a β H d := by
    obtain ⟨ξ, s, h_re, h_im, h_zero⟩ := h_all d hd_class
    exact ⟨hd_class, ξ, ⟨s, h_re, h_im, h_zero⟩⟩
  let f (n : ℕ) : ℂ := if n.Prime ∧ n = a then 1 else 0
  have h_count : (fun X ↦ ∑ n ∈ Icc 1 X, ‖f n‖) =O[atTop] fun X : ℕ ↦ (X : ℝ) ^ (1 - θ) := by
    refine .trans (.of_norm_le fun X ↦ ?_)
      (zero_density_mul_quadraticChar hβ hθ_lt H fun d hd ↦ h_class ⟨d, hd⟩)
    simp only [f, apply_ite norm, norm_one, norm_zero, sum_boole, Real.norm_natCast, Nat.cast_le]
    -- Every prime of the class is bad, so it is counted by `zero_density_mul_quadraticChar`.
    refine card_le_card fun d hd ↦ ?_
    obtain ⟨hd_mem, hd_prime, hd_class⟩ := mem_filter.1 hd
    exact mem_filter.2 ⟨by simpa [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using hd_mem,
      h_bad ⟨d, hd_prime⟩ hd_class⟩
  have h_conv : LSeriesSummable f (1 - θ / 2) :=
    LSeriesSummable_of_sum_norm_bigO h_count (by dsimp only [θ]; linarith) (by simpa)
  have h_log : LSeriesSummable (logMul f) 1 := LSeriesSummable_logMul_of_lt_re
    (h_conv.abscissaOfAbsConv_le.trans_lt (mod_cast by simpa))
  -- The terms `Λ(p) / p` of the divergent series are those of this one, as `Λ(p) = log p`.
  refine not_summable_residueClass_prime_div ha (h_log.norm.of_norm_bounded fun n ↦ ?_)
  show ‖(if n.Prime then residueClass a n else 0) / n‖ ≤ ‖term (logMul f) 1 n‖
  by_cases hp : n.Prime
  · by_cases ha' : (n : ZMod N) = a
    · simp only [hp, ha', ite_true, residueClass,
        Set.indicator_of_mem (show n ∈ {m : ℕ | (m : ZMod N) = a} from ha'),
        vonMangoldt_apply_prime hp, term_of_ne_zero hp.ne_zero, logMul, f, and_self, cpow_one,
        mul_one, ← natCast_log, norm_div, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), le_refl]
    · simp only [hp, ite_true, residueClass,
        Set.indicator_of_notMem (show n ∉ {m : ℕ | (m : ZMod N) = a} from ha'),
        zero_div, norm_zero, norm_nonneg]
  · simp only [hp, ite_false, zero_div, norm_zero, norm_nonneg]

end New

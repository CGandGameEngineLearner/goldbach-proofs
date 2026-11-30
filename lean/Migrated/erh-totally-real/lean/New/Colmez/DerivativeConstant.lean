
import New.Reduction.Zeros.HeckeThetaFold
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# The constant of the derivative series: `c₀`, `c₂` and `c₁` of Yuan–Zhang Theorem 7.2

Source: X. Yuan, S. Zhang, *On the averaged Colmez conjecture*, Ann. of Math. 187 (2018), §7.1:
"Decomposition of constant term" and the end of the proof of Theorem 7.2 (item (3) of the theorem).

There `L(s, η)` is the completed `L`-function of the quadratic character `η` of `E/F` "with gamma
factors", `L∞(s, η) = (π ^ (-(s+1)/2) Γ((s+1)/2)) ^ m`, `m = [F : ℚ]`, and the constants are

* `c₀ = d/ds|₀ log (L(s, η) / L(s + 1, η))`, which the functional equation turns into
  `2 L'(0, η) / L(0, η) + log |d_E / d_F|`;
* `c₂ / m = 2π ∫₀^∞ e ^ (-4πy) log y dy = -(γ + log 4π) / 2` (the effect of the holomorphic
  projection on `log δ(g∞) W⁽²⁾(g∞)`);
* `c₁ = c₀ - 2 c₂ = 2 L_f'(0, η) / L_f(0, η) + log |d_E / d_F|`, with `L_f` the finite part.

This file proves these three statements for the `L`-function of the tree,
`New.entireRayHeckeL k η` (the finite part `L_f`), for every primitive, non-principal, real-valued,
totally odd narrow ray-class character `η` of a totally real field `k` with modulus `m`; here
`|d_E / d_F|` is `|d_k| · N m`. The input is the functional equation of the tree in its
logarithmic-derivative form, `New.logDeriv_entireRayHeckeL_zero_of_totallyOdd`.

* `completedOddL`: `Γ_ℝ(s + 1) ^ [k : ℚ] · L_f(s, η)`;
* `derivativeConstantC0`: `c₀`, the logarithmic derivative at `0` of `s ↦ L(s) / L(s + 1)`;
* `holomorphicProjectionIntegral`: `2π ∫₀^∞ e ^ (-4πy) log y dy`;
* `holomorphicProjectionIntegral_eq`: its value `-(γ + log 4π) / 2`;
* `derivativeConstantC0_eq`: `c₀ = 2 L_f'/L_f(0) + log (|d_k| N m) - [k : ℚ] (γ + log 4π)`;
* `derivativeConstantC1_eq`: `c₀ - 2 [k : ℚ] · (2π ∫₀^∞ e ^ (-4πy) log y dy)
    = 2 L_f'/L_f(0) + log (|d_k| N m)`;
* `derivativeConstantC1_quadChar`: the same for `P.quadChar`, where `N m = P.d`.
-/

noncomputable section

namespace ERH.Colmez

open Complex MeasureTheory Set
open DedekindZetaZeroFree NumberField
open scoped Classical

variable (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The completed `L`-function of a totally odd character in the normalisation of Yuan–Zhang §7.1:
`L(s, η) = L∞(s, η) L_f(s, η)` with `L∞(s, η) = (π ^ (-(s+1)/2) Γ((s+1)/2)) ^ [k : ℚ]`. -/
def completedOddL {m : Ideal (𝓞 k)} (η : RayClassCharacter k m) (s : ℂ) : ℂ :=
  Complex.Gammaℝ (s + 1) ^ Module.finrank ℚ k * New.entireRayHeckeL k η s

/-- The constant `c₀ = d/ds|₀ log (L(s, η) / L(s + 1, η))` of Yuan–Zhang §7.1, for the completed
`L`-function. -/
def derivativeConstantC0 {m : Ideal (𝓞 k)} (η : RayClassCharacter k m) : ℂ :=
  logDeriv (fun s : ℂ ↦ completedOddL k η s / completedOddL k η (s + 1)) 0

/-- The integral `2π ∫₀^∞ e ^ (-4πy) log y dy` of the proof of Yuan–Zhang Theorem 7.2: the
constant `c₂ / [F : ℚ]` by which the holomorphic projection replaces `log δ(g∞)`. -/
def holomorphicProjectionIntegral : ℝ :=
  ∫ y in Ioi (0 : ℝ), 2 * Real.pi * (Real.exp (-(4 * Real.pi * y)) * Real.log y)

/-- `t ↦ log t · e ^ (-t)` is integrable on `(0, ∞)`: otherwise its integral would be `0`, which
is `-γ ≠ 0`. -/
lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Ioi 0) := by
  by_contra h
  have h0 : ∫ t in Ioi (0 : ℝ), Real.log t * Real.exp (-t) = 0 := integral_undef h
  have hγ := Real.eulerMascheroniConstant_eq_neg_integral_log
  rw [h0, neg_zero] at hγ
  linarith [Real.one_half_lt_eulerMascheroniConstant]

/-- `2π ∫₀^∞ e ^ (-4πy) log y dy = -(γ + log 4π) / 2` (Yuan–Zhang, proof of Theorem 7.2). -/
theorem holomorphicProjectionIntegral_eq :
    holomorphicProjectionIntegral =
      -(Real.eulerMascheroniConstant + Real.log (4 * Real.pi)) / 2 := by
  have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
  set g : ℝ → ℝ := fun t ↦ Real.log t * Real.exp (-t) - Real.log (4 * Real.pi) * Real.exp (-t)
    with hg
  have hcongr : ∫ y in Ioi (0 : ℝ), 2 * Real.pi * (Real.exp (-(4 * Real.pi * y)) * Real.log y) =
      ∫ y in Ioi (0 : ℝ), 2 * Real.pi * g (4 * Real.pi * y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : y ≠ 0 := (mem_Ioi.1 hy).ne'
    simp only [hg]
    rw [Real.log_mul h4.ne' hy0]
    ring
  have hexp : IntegrableOn (fun t : ℝ ↦ Real.log (4 * Real.pi) * Real.exp (-t)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi (0 : ℝ)).const_mul _
  have hg_int : ∫ t in Ioi (0 : ℝ), g t =
      -Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
    simp only [hg]
    rw [integral_sub integrableOn_log_mul_exp_neg hexp, integral_const_mul,
      integral_exp_neg_Ioi_zero, mul_one]
    have hγ := Real.eulerMascheroniConstant_eq_neg_integral_log
    linarith
  rw [holomorphicProjectionIntegral, hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi g 0 h4, mul_zero, hg_int, smul_eq_mul]
  field_simp
  ring

variable {k}

omit [NumberField.IsTotallyReal k] in
/-- The logarithmic derivative of the completed `L`-function:
`L'/L(z) = [k : ℚ] · Γ_ℝ'/Γ_ℝ(z + 1) + L_f'/L_f(z)` wherever `Re z > -1` and `L_f(z) ≠ 0`. -/
theorem logDeriv_completedOddL {m : Ideal (𝓞 k)} (η : RayClassCharacter k m) (z : ℂ)
    (hz : -1 < z.re) (hLz : New.entireRayHeckeL k η z ≠ 0) :
    DifferentiableAt ℂ (completedOddL k η) z ∧ completedOddL k η z ≠ 0 ∧
      logDeriv (completedOddL k η) z =
        (Module.finrank ℚ k : ℂ) * logDeriv Complex.Gammaℝ (z + 1) +
          logDeriv (New.entireRayHeckeL k η) z := by
  have hG_d : DifferentiableAt ℂ Complex.Gammaℝ (z + 1) := by
    have hEq : Complex.Gammaℝ = fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) :=
      funext fun w ↦ Complex.Gammaℝ_def w
    rw [hEq]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
    refine (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpi_ne)).mul ?_
    refine (Complex.differentiableAt_Gamma _ fun n hn ↦ ?_).comp (z + 1) (by fun_prop)
    have hre := congrArg Complex.re hn
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re, Complex.neg_re,
      Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hG_comp : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gammaℝ (w + 1)) z :=
    DifferentiableAt.comp z hG_d (differentiableAt_id.add (differentiableAt_const 1))
  have hL_d : DifferentiableAt ℂ (New.entireRayHeckeL k η) z :=
    (New.analyticAt_entireRayHeckeL k η z).differentiableAt
  have hG_ne : Complex.Gammaℝ (z + 1) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hGpow_ne : Complex.Gammaℝ (z + 1) ^ Module.finrank ℚ k ≠ 0 := pow_ne_zero _ hG_ne
  refine ⟨(hG_comp.pow _).mul hL_d, mul_ne_zero hGpow_ne hLz, ?_⟩
  have h_m1 : logDeriv (completedOddL k η) z =
      logDeriv (fun w : ℂ ↦ Complex.Gammaℝ (w + 1) ^ Module.finrank ℚ k) z +
        logDeriv (New.entireRayHeckeL k η) z :=
    logDeriv_mul z hGpow_ne hLz (hG_comp.pow _) hL_d
  have h_Gpow_ld : logDeriv (fun w : ℂ ↦ Complex.Gammaℝ (w + 1) ^ Module.finrank ℚ k) z =
      (Module.finrank ℚ k : ℂ) * logDeriv Complex.Gammaℝ (z + 1) := by
    rw [logDeriv_fun_pow hG_comp, logDeriv_apply, logDeriv_apply]
    have hderiv_shift :
        deriv (fun w : ℂ ↦ Complex.Gammaℝ (w + 1)) z = deriv Complex.Gammaℝ (z + 1) := by
      have hcomp : HasDerivAt (Complex.Gammaℝ ∘ fun w : ℂ ↦ w + 1)
          (deriv Complex.Gammaℝ (z + 1) * 1) z :=
        HasDerivAt.comp z hG_d.hasDerivAt ((hasDerivAt_id' z).add_const 1)
      simpa [Function.comp_def] using hcomp.deriv
    rw [hderiv_shift]
  rw [h_m1, h_Gpow_ld]

/-- `Γ_ℝ'/Γ_ℝ(1) = -(γ + log 4π) / 2`: the source's
`L∞'(0, η) / L∞(0, η) = -(m/2)(γ + log 4π)` for one real place. -/
lemma logDeriv_Gammaℝ_one :
    logDeriv Complex.Gammaℝ 1 =
      ((-(Real.eulerMascheroniConstant + Real.log (4 * Real.pi)) / 2 : ℝ) : ℂ) := by
  rw [logDeriv_apply, Complex.hasDerivAt_Gammaℝ_one.deriv, Complex.Gammaℝ_one, div_one]
  push_cast
  rw [Complex.ofReal_log (by positivity)]
  push_cast
  ring

variable (k)

/-- **The constant `c₀`** (Yuan–Zhang §7.1, "Decomposition of constant term"): for the completed
`L`-function of a primitive, non-principal, real-valued, totally odd character,
`c₀ = 2 L_f'(0, η)/L_f(0, η) + log (|d_k| N m) - [k : ℚ] (γ + log 4π)`; the last term is
`2 L∞'(0, η)/L∞(0, η)`, so this is the source's `c₀ = 2 L'(0, η)/L(0, η) + log |d_E/d_F|`. -/
theorem derivativeConstantC0_eq (m : Ideal (𝓞 k)) (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (hprim : η.IsPrimitive) (hnon : ¬ η.IsPrincipal)
    (hreal : ∀ I : Ideal (𝓞 k), (η I).im = 0)
    (hodd : New.realSignFinset hm η = Finset.univ) :
    derivativeConstantC0 k η =
      2 * logDeriv (New.entireRayHeckeL k η) 0 +
        (Real.log (((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)) : ℂ) -
        (Module.finrank ℚ k : ℂ) *
          ((Real.eulerMascheroniConstant + Real.log (4 * Real.pi) : ℝ) : ℂ) := by
  have hL0_ne : New.entireRayHeckeL k η 0 ≠ 0 :=
    New.entireRayHeckeL_zero_ne_zero_of_totallyOdd k m hm η hprim hnon hreal hodd
  have hL1_ne : New.entireRayHeckeL k η 1 ≠ 0 :=
    New.entireRayHeckeL_ne_zero_of_re_gt k hm η (s := 1) (by norm_num)
  obtain ⟨hd0, hne0, hld0⟩ := logDeriv_completedOddL η 0 (by norm_num) hL0_ne
  obtain ⟨hd1, hne1, hld1⟩ := logDeriv_completedOddL η 1 (by norm_num) hL1_ne
  have hshift_d : DifferentiableAt ℂ (fun s : ℂ ↦ completedOddL k η (s + 1)) 0 := by
    have h1 : DifferentiableAt ℂ (completedOddL k η) ((0 : ℂ) + 1) := by simpa using hd1
    exact DifferentiableAt.comp 0 h1 (differentiableAt_id.add (differentiableAt_const 1))
  have hshift_ld : logDeriv (fun s : ℂ ↦ completedOddL k η (s + 1)) 0 =
      logDeriv (completedOddL k η) 1 := by
    rw [logDeriv_apply, logDeriv_apply]
    have hcomp : HasDerivAt (completedOddL k η ∘ fun w : ℂ ↦ w + 1)
        (deriv (completedOddL k η) ((0 : ℂ) + 1) * 1) 0 :=
      HasDerivAt.comp 0 (by simpa using hd1.hasDerivAt) ((hasDerivAt_id' (0 : ℂ)).add_const 1)
    have hderiv : deriv (fun s : ℂ ↦ completedOddL k η (s + 1)) 0 =
        deriv (completedOddL k η) 1 := by
      simpa [Function.comp_def] using hcomp.deriv
    rw [hderiv, zero_add]
  have hc0 : derivativeConstantC0 k η =
      logDeriv (completedOddL k η) 0 - logDeriv (completedOddL k η) 1 := by
    have hfun : (fun s : ℂ ↦ completedOddL k η s / completedOddL k η (s + 1)) =
        completedOddL k η / fun s : ℂ ↦ completedOddL k η (s + 1) := rfl
    rw [derivativeConstantC0, hfun,
      logDeriv_div (f := completedOddL k η) (g := fun s : ℂ ↦ completedOddL k η (s + 1)) 0 hne0
        (by simpa using hne1) hd0 hshift_d, hshift_ld]
  have hrefl := New.logDeriv_entireRayHeckeL_zero_of_totallyOdd k m hm η hprim hnon hreal hodd
  have hGsum := New.logDeriv_Gammaℝ_one_add_two
  have hG1 := logDeriv_Gammaℝ_one
  rw [hc0, hld0, hld1, zero_add, show (1 : ℂ) + 1 = 2 by norm_num]
  push_cast at hrefl hGsum hG1 ⊢
  have h2π : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]; push_cast; rfl
  linear_combination hrefl - (Module.finrank ℚ k : ℂ) * hGsum +
    2 * (Module.finrank ℚ k : ℂ) * hG1

/-- **The constant `c₁`** (Yuan–Zhang Theorem 7.2 (3) and the end of its proof):
`c₁ = c₀ - 2 c₂` with `c₂ = [k : ℚ] · 2π ∫₀^∞ e ^ (-4πy) log y dy`, and
`c₁ = 2 L_f'(0, η)/L_f(0, η) + log (|d_k| N m)`: the archimedean factors of the completed
`L`-function cancel against the constant of the holomorphic projection. -/
theorem derivativeConstantC1_eq (m : Ideal (𝓞 k)) (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (hprim : η.IsPrimitive) (hnon : ¬ η.IsPrincipal)
    (hreal : ∀ I : Ideal (𝓞 k), (η I).im = 0)
    (hodd : New.realSignFinset hm η = Finset.univ) :
    derivativeConstantC0 k η -
        2 * ((Module.finrank ℚ k : ℂ) * (holomorphicProjectionIntegral : ℂ)) =
      2 * logDeriv (New.entireRayHeckeL k η) 0 +
        (Real.log (((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)) : ℂ) := by
  rw [derivativeConstantC0_eq k m hm η hprim hnon hreal hodd, holomorphicProjectionIntegral_eq]
  push_cast
  ring

/-- **The constant `c₁` for the CM host** `P.F = k(√−δ)`: for the quadratic character `P.quadChar`
of `P.F / k` (modulus `(δ)`, of norm `P.d`), the constant `c₁ = c₀ - 2 c₂` of Yuan–Zhang
Theorem 7.2 is `2 L_f'(0, η)/L_f(0, η) + log (|d_k| · P.d)`, and `|d_k| · P.d = |d_{P.F}| / |d_k|`
is the source's `|d_E / d_F|`. -/
theorem derivativeConstantC1_quadChar (P : New.Parameters k) :
    derivativeConstantC0 k P.quadChar -
        2 * ((Module.finrank ℚ k : ℂ) * (holomorphicProjectionIntegral : ℂ)) =
      2 * logDeriv (New.entireRayHeckeL k P.quadChar) 0 +
        (Real.log (((|NumberField.discr k| : ℤ) : ℝ) * (P.d : ℝ)) : ℂ) := by
  have hreal : ∀ I : Ideal (𝓞 k), (P.quadChar I).im = 0 := by
    intro I
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      have h0 : P.quadChar ⊥ = 0 := (P.quadChar.eq_zero_iff' ⊥).2 (Or.inl rfl)
      simp [h0]
    | h₂ u hu =>
      have hu1 : u = ⊤ := (Ideal.isUnit_iff.1 hu)
      rw [hu1, P.quadChar.map_top', Complex.one_im]
    | h₃ J Q hJ_ne hQ ih =>
      have hQ_prime : Q.IsPrime := Ideal.isPrime_of_prime hQ
      let q : New.FinPlace k := ⟨Q, hQ_prime, hQ.ne_zero⟩
      rw [P.quadChar.map_mul', Complex.mul_im, P.quadChar_prime_im q, ih]
      ring
  exact derivativeConstantC1_eq k (Ideal.span {P.δ}) P.isPrime_span_δ.2.1 P.quadChar
    (New.quadRayClassChar_isPrimitive k P.δ_totPos P.four_dvd_one_add_δ P.isPrime_span_δ.1)
    P.quadChar_not_isPrincipal hreal
    (New.realSignFinset_quadRayClassChar_eq_univ k P.δ_totPos P.four_dvd_one_add_δ
      P.isPrime_span_δ.2.1)

end ERH.Colmez

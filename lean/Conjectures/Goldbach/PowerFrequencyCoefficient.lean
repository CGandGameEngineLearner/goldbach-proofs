import Mathlib

/-!
Power frequency coefficient extraction

Reusable Fourier machinery for circle-method arguments built on binary
frequency exponential sums.  For a weight system `wt` on exponents
`1, ..., L` the kernel `GG L t = sum_j wt L j * e(2^j t)` is the binary
frequency exponential sum; `gpow L p M` is the coefficient of `e(M t)`
inside `GG L t ^ p`, defined by the convolution recursion; the main
theorem `Conjectures.Goldbach.PowerFrequencyCoefficient` states that this
coefficient is recovered by integrating against `e(-K t)`, namely the
integral over the unit interval of `GG L t ^ p * e(-K t)` equals
`gpow L p K`.

Supporting facts made available for reuse: orthogonality of characters on
the unit interval for integer frequencies, termwise integration of finite
exponential sums, and commutation of the real part with the interval
integral.
-/

open Complex Real Finset MeasureTheory

namespace Conjectures.Goldbach.PowerFrequencyCoefficient_aux

noncomputable section

/-- The unit-frequency complex exponential `e(t) = exp(2 pi i t)`. -/
def ee (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

lemma ee_zero : ee 0 = 1 := by
  simp [ee]

lemma ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  have h : (2 * Real.pi * Complex.I * ((s + t : ℝ) : ℂ) : ℂ)
      = 2 * Real.pi * Complex.I * (s : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ) := by
    push_cast
    ring
  simp only [ee, h, Complex.exp_add]

lemma continuous_ee : Continuous ee := by
  unfold ee
  fun_prop

lemma continuous_ee_comp_linear (c : ℝ) : Continuous (fun t : ℝ => ee (c * t)) := by
  unfold ee
  fun_prop

/-- Orthogonality of characters on the unit interval: the integral of
`e(n t)` over `[0,1]` is one for zero frequency and zero otherwise. -/
lemma integral_ee (n : ℤ) : ∫ t in (0 : ℝ)..1, ee ((n : ℝ) * t) = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hfun : (fun t : ℝ => ee (((0 : ℤ) : ℝ) * t)) = fun _ => (1 : ℂ) := by
      funext t
      simp only [Int.cast_zero, zero_mul, ee_zero]
    rw [hfun, intervalIntegral.integral_const]
    simp
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hc0 : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hn0
    have hder : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ))
            / (2 * Real.pi * Complex.I * (n : ℂ)))
          ((fun y : ℝ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ))
            * (2 * Real.pi * Complex.I * (n : ℂ)) / (2 * Real.pi * Complex.I * (n : ℂ))) x) x := by
      intro x _
      exact HasDerivAt.comp_ofReal (z := x)
        (((hasDerivAt_const_mul (𝕜 := ℂ) (2 * Real.pi * Complex.I * (n : ℂ)) (x := (x : ℂ))).cexp)
          |>.div_const _)
    have hconv : (fun y : ℝ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ))
            * (2 * Real.pi * Complex.I * (n : ℂ)) / (2 * Real.pi * Complex.I * (n : ℂ)))
          = fun y : ℝ => ee ((n : ℝ) * y) := by
      funext y
      have h1 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ))
          * (2 * Real.pi * Complex.I * (n : ℂ)) / (2 * Real.pi * Complex.I * (n : ℂ))
          = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ)) := by
        field_simp
      rw [h1]
      unfold ee
      congr 1
      push_cast
      ring
    have hcont : Continuous (fun y : ℝ => ee ((n : ℝ) * y)) := continuous_ee_comp_linear _
    have hint : IntervalIntegrable (fun y : ℝ => ee ((n : ℝ) * y)) volume (0 : ℝ) 1 :=
      hcont.intervalIntegrable (μ := volume) 0 1
    have hFTE : ∫ t in (0 : ℝ)..1, (fun y : ℝ => ee ((n : ℝ) * y)) t
        = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (1 : ℂ))
            / (2 * Real.pi * Complex.I * (n : ℂ))
          - Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (0 : ℂ))
            / (2 * Real.pi * Complex.I * (n : ℂ)) := by
      rw [← hconv]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hconv.symm ▸ hint)
    rw [hFTE]
    have he1 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (1 : ℂ)) = 1 := by
      rw [mul_one]
      have h2 : (2 * Real.pi * Complex.I * (n : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
        ring
      rw [h2, Complex.exp_int_mul_two_pi_mul_I]
    have he0 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (0 : ℂ)) = 1 := by
      simp only [mul_zero, Complex.exp_zero]
    rw [he1, he0, sub_self, ite_eq_right (by simp [hn])]

/-- Orthogonality with the sign convention used when twisting by `e(-K t)`. -/
lemma integral_ee_neg (K : ℤ) :
    ∫ t in (0 : ℝ)..1, ee (-(K : ℝ) * t) = if K = 0 then 1 else 0 := by
  rw [show (-(K : ℝ)) = (((-K : ℤ) : ℝ)) from (Int.cast_neg K).symm, integral_ee]
  by_cases h : K = 0 <;> simp [h]

/-- Termwise integration of a finite complex exponential sum: only the zero
frequency terms survive the integral over the unit interval. -/
lemma integral_expSum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (n : ι → ℤ) :
    ∫ t in (0 : ℝ)..1, (∑ i ∈ s, c i * ee ((n i : ℝ) * t))
      = ∑ i ∈ s, if n i = 0 then c i else 0 := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_const_mul, integral_ee]
    rcases eq_or_ne (n i) 0 with h | h <;> simp [h]
  · intro i _
    exact (continuous_const.mul (continuous_ee_comp_linear _)).intervalIntegrable (μ := volume) 0 1

/-- The real part may be taken outside the interval integral. -/
lemma intervalIntegral_re (f : ℝ → ℂ) (a b : ℝ) (hf : IntervalIntegrable f volume a b) :
    ∫ t in a..b, (f t).re = (∫ t in a..b, f t).re := by
  rcases le_total a b with hab | hab
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_re hf.1
  · rw [intervalIntegral.integral_of_ge hab, intervalIntegral.integral_of_ge hab]
    have h2 : ∫ x in Set.Ioc b a, (f x).re = (∫ x in Set.Ioc b a, f x).re := integral_re hf.2
    rw [h2, Complex.neg_re]

/-- Weight of the binary frequency `2^j` inside the kernel, given a weight
system `om` on exponents. -/
def wt (om : ℕ → ℝ) (L : ℕ) (j : ℕ) : ℝ := om j / (L - 2 : ℕ)

/-- The binary frequency exponential sum `G(t) = sum_{j=1..L} wt j * e(2^j t)`. -/
def GG (om : ℕ → ℝ) (L : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 L, (wt om L j : ℂ) * ee ((2 ^ j : ℕ) * t)

lemma continuous_GG (om : ℕ → ℝ) (L : ℕ) : Continuous (GG om L) := by
  unfold GG
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_ee_comp_linear _))

lemma continuous_GGpow (om : ℕ → ℝ) (L p : ℕ) :
    Continuous (fun t : ℝ => GG om L t ^ p) :=
  (continuous_GG om L).pow p

/-- Multiplying the kernel by a character shifts the frequency of every term. -/
lemma GG_mul_ee (om : ℕ → ℝ) (L : ℕ) (K : ℤ) (t : ℝ) :
    GG om L t * ee (-(K : ℝ) * t)
      = ∑ j ∈ Finset.Icc 1 L, (wt om L j : ℂ)
          * ee (-(((K - (2 ^ j : ℤ) : ℤ) : ℝ)) * t) := by
  unfold GG
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have he : ee ((2 ^ j : ℕ) * t) * ee (-(K : ℝ) * t)
      = ee (-(((K - (2 ^ j : ℤ) : ℤ) : ℝ)) * t) := by
    rw [← ee_add]
    congr 1
    push_cast
    ring
  rw [mul_assoc, he]

/-- Coefficient of `e(M t)` inside `G(t)^p`, by the convolution recursion. -/
def gpow (om : ℕ → ℝ) (L : ℕ) : ℕ → ℤ → ℂ
  | 0, M => if M = 0 then 1 else 0
  | p + 1, M => ∑ j ∈ Finset.Icc 1 L, (wt om L j : ℂ) * gpow om L p (M - (2 ^ j : ℤ))

/-- Coefficient extraction for powers of the binary frequency kernel: integrating
`G(t)^p` against `e(-K t)` over the unit interval returns the recursion
coefficient `gpow p K`. -/
lemma coeff_gpow (om : ℕ → ℝ) (L p : ℕ) : ∀ K : ℤ,
    ∫ t in (0 : ℝ)..1, (GG om L t ^ p) * ee (-(K : ℝ) * t) = gpow om L p K := by
  induction p with
  | zero =>
    intro K
    have h0 : (fun t : ℝ => GG om L t ^ (0 : ℕ) * ee (-(K : ℝ) * t))
        = fun t : ℝ => ee (-(K : ℝ) * t) := by
      funext t
      simp only [pow_zero, one_mul]
    rw [h0, integral_ee_neg]
    rcases eq_or_ne K 0 with h | h <;> simp [gpow, h]
  | succ p ih =>
    intro K
    have hsplit : ∀ t : ℝ, GG om L t ^ (p + 1) * ee (-(K : ℝ) * t)
        = ∑ j ∈ Finset.Icc 1 L,
            (wt om L j : ℂ) * (GG om L t ^ p * ee (-(((K - (2 ^ j : ℤ) : ℤ) : ℝ)) * t)) := by
      intro t
      rw [pow_succ, mul_assoc, GG_mul_ee, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    conv_lhs =>
      arg 1
      intro t
      rw [hsplit t]
    rw [intervalIntegral.integral_finsetSum]
    swap
    · intro j _
      exact (continuous_const.mul ((continuous_GGpow om L p).mul (continuous_ee_comp_linear _)))
        |>.intervalIntegrable (μ := volume) 0 1
    simp_rw [intervalIntegral.integral_const_mul]
    have hsum : (∑ j ∈ Finset.Icc 1 L, (wt om L j : ℂ)
          * ∫ t in (0 : ℝ)..1, (GG om L t ^ p) * ee (-(((K - (2 ^ j : ℤ) : ℤ) : ℝ)) * t))
        = ∑ j ∈ Finset.Icc 1 L, (wt om L j : ℂ) * gpow om L p (K - (2 ^ j : ℤ)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [ih]
    rw [hsum]
    rfl


/-- The binomial kernel: `G(t)^(p-m)` times the `m`-th power of the affine
transform `(G(t) - 1/5) / (4/5)`. -/
def binKernel (om : ℕ → ℝ) (L p m : ℕ) (t : ℝ) : ℂ :=
  GG om L t ^ (p - m) * ((GG om L t - 1 / 5) / (4 / 5)) ^ m

/-- Fourier coefficient of the binomial kernel against `e(-K t)`. -/
def coeffB (om : ℕ → ℝ) (L p m : ℕ) (K : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, binKernel om L p m t * ee (-(K : ℝ) * t)

/-- Pointwise binomial expansion of the kernel: the affine power expands into a
finite combination of plain powers of the frequency sum. -/
lemma binKernel_expand (om : ℕ → ℝ) (L p m : ℕ) (hm : m ≤ p) (t : ℝ) :
    binKernel om L p m t
      = (5 / 4 : ℂ) ^ m * ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℂ) * (-(1 / 5 : ℂ)) ^ r * GG om L t ^ (p - r) := by
  have hbin : (GG om L t - 1 / 5) ^ m
      = ∑ r ∈ Finset.range (m + 1),
          (-(1 / 5 : ℂ)) ^ r * GG om L t ^ (m - r) * m.choose r := by
    have h := add_pow (-(1 / 5 : ℂ)) (GG om L t) m
    rw [sub_eq_add_neg, add_comm (GG om L t)]
    exact h
  have hinv : ((4 / 5 : ℂ))⁻¹ = (5 / 4 : ℂ) := by ring
  conv_lhs =>
    rw [binKernel, div_pow, div_eq_mul_inv, ← inv_pow, hinv, hbin, Finset.sum_mul,
      Finset.mul_sum]
  conv_rhs =>
    rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  rw [Finset.mem_range] at hr
  have hpow : GG om L t ^ (p - m) * GG om L t ^ (m - r) = GG om L t ^ (p - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [← hpow]
  ring

/-- Coefficient extraction for the binomial kernel: expanding the affine power
and integrating termwise expresses the Fourier coefficient through the recursion
coefficients of the plain powers. -/
theorem coeffB_eq (om : ℕ → ℝ) (L p m : ℕ) (hm : m ≤ p) (K : ℤ) :
    coeffB om L p m K
      = (5 / 4 : ℂ) ^ m * ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℂ) * (-(1 / 5 : ℂ)) ^ r * gpow om L (p - r) K := by
  have hreshape : ∀ t : ℝ,
      binKernel om L p m t * ee (-(K : ℝ) * t)
      = (5 / 4 : ℂ) ^ m * ∑ r ∈ Finset.range (m + 1),
          ((m.choose r : ℂ) * (-(1 / 5 : ℂ)) ^ r)
            * (GG om L t ^ (p - r) * ee (-(K : ℝ) * t)) := by
    intro t
    rw [binKernel_expand om L p m hm t, mul_assoc, Finset.sum_mul]
    refine congr_arg (fun z : ℂ => (5 / 4 : ℂ) ^ m * z) ?_
    refine Finset.sum_congr rfl (fun r _ => ?_)
    ring
  unfold coeffB
  conv_lhs =>
    arg 1
    intro t
    rw [hreshape t]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  swap
  · intro r _
    exact (continuous_const.mul
        ((continuous_GGpow om L (p - r)).mul (continuous_ee_comp_linear _)))
      |>.intervalIntegrable (μ := volume) 0 1
  apply congr_arg (fun z : ℂ => (5 / 4 : ℂ) ^ m * z)
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [intervalIntegral.integral_const_mul, coeff_gpow]

end

end Conjectures.Goldbach.PowerFrequencyCoefficient_aux

open Conjectures.Goldbach.PowerFrequencyCoefficient_aux

/-- Coefficient extraction for powers of a binary frequency exponential sum:
for every weight system on exponents up to `L`, every power `p` and every
integer frequency `K`, the integral over the unit interval of `G(t)^p e(-K t)`
equals the recursion coefficient `gpow p K`.  Only the real interval integral
and the character orthogonality on the unit interval are used, so the identity
is unconditional and applies to any circle-method decomposition that isolates
resonant frequencies. -/
theorem Conjectures.Goldbach.PowerFrequencyCoefficient (om : ℕ → ℝ) (L p : ℕ) (K : ℤ) :
    ∫ t in (0 : ℝ)..1,
        (Conjectures.Goldbach.PowerFrequencyCoefficient_aux.GG om L t ^ p)
          * Conjectures.Goldbach.PowerFrequencyCoefficient_aux.ee (-(K : ℝ) * t)
      = Conjectures.Goldbach.PowerFrequencyCoefficient_aux.gpow om L p K :=
  Conjectures.Goldbach.PowerFrequencyCoefficient_aux.coeff_gpow om L p K

/-- Coefficient extraction for a binomial kernel built from a binary frequency
exponential sum: for any weight system, any exponents `m ≤ p` and any integer
frequency, the Fourier coefficient of `G^(p-m) ((G - 1/5)/(4/5))^m` equals the
finite binomial combination of the recursion coefficients of the plain powers.
This is the algebraic core of twelve-power Linnik-type decompositions, with the
outer exponent left free. -/
theorem Conjectures.Goldbach.BinomialKernelCoefficient (om : ℕ → ℝ) (L p m : ℕ) (hm : m ≤ p)
    (K : ℤ) :
    Conjectures.Goldbach.PowerFrequencyCoefficient_aux.coeffB om L p m K
      = (5 / 4 : ℂ) ^ m * ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℂ) * (-(1 / 5 : ℂ)) ^ r
            * Conjectures.Goldbach.PowerFrequencyCoefficient_aux.gpow om L (p - r) K :=
  Conjectures.Goldbach.PowerFrequencyCoefficient_aux.coeffB_eq om L p m hm K

import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests

/-!
# The transform of the scalar prime error kernel stays bounded at zero

Task `L-bsd-closure-hw-kernel-lap-z` (desk bsd). The statement module is
`Conjectures.Goldbach.BsdClosureExportArithTests` (definitions of `Z`, `lap`, `polyBound`).

The proof was written for this task. It uses Mathlib and the statement module only.
The mathematics is classical (Dirichlet eta series, logarithmic derivative of the zeta function).

* `eta` is the paired alternating zeta series. It is analytic for `0 < re s`, it is positive at
  real points, and it equals `(1 - 2 ^ (1 - s)) * riemannZeta s` for `1 < re s`.
* `lapC` is the complex transform of a real function. For a measurable function of polynomial
  growth it is analytic for `0 < re σ`.
* For `1 / 2 < re σ` the transform of `Z S` is
  `Tc σ * psum S σ - tentMoment * (1 / (σ - 1 / 2) + 1 / (σ + 1 / 2))`, where `psum S` is the sum
  over the primes of `S` and their squares. Up to an analytic bounded remainder, `psum S σ` is
  the logarithmic derivative of the zeta function at `1 / 2 + σ`
  (Mathlib: `ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div`).
* With all denominators cleared, both sides are analytic on the right half plane. The identity
  theorem extends the formula to `0 < σ < 1 / 2`. There `eta` and `1 - 2 ^ (1 / 2 - σ)` do not
  vanish, and every term is bounded near zero.
-/

namespace LapZAux

open Conjectures.Bsd.SeedTests.Window

/-- Paired Dirichlet eta series. -/
noncomputable def eta (s : ℂ) : ℂ :=
  ∑' m : ℕ, (1 / ((2 * (m : ℂ) + 1) ^ s) - 1 / ((2 * (m : ℂ) + 2) ^ s))

/-- Closed form of the two sided transform of the tent function. -/
noncomputable def Tc (σ : ℂ) : ℂ :=
  (Complex.exp (σ * (width : ℂ)) - 1) * (1 - Complex.exp (-σ * (width : ℂ))) / σ ^ 2

open Classical in
/-- The prime sum attached to the set `S`. -/
noncomputable def psum (S : Set Nat.Primes) (σ : ℂ) : ℂ :=
  ∑' q : PPIdx, if q.1 ∈ S then ((weight q : ℝ) : ℂ) * Complex.exp (-σ * ((shift q : ℝ) : ℂ)) else 0

/-- The complex transform of a real function on the positive half line. -/
noncomputable def lapC (f : ℝ → ℝ) (σ : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-σ * (x : ℂ)) * ((f x : ℝ) : ℂ)


/-! ### Part A -/
/-! Part A: the paired eta series. -/

theorem a_cpow_diff_bound (a : ℝ) (ha : 1 ≤ a) (s : ℂ) (hs : 0 < s.re) :
    ‖((a : ℝ) : ℂ) ^ (-s) - ((a + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hapos : (0 : ℝ) < a := by linarith
  have hderiv : ∀ x ∈ Set.Icc a (a + 1),
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1))
        (Set.Icc a (a + 1)) x := by
    intro x hx
    have hx0 : x ≠ 0 := by
      have := hx.1
      linarith
    exact (hasDerivAt_ofReal_cpow_const hx0 (neg_ne_zero.mpr hs0)).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico a (a + 1),
      ‖(-s) * (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hapos hx.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos hapos hx.1 (by linarith)
  have key : ‖((a + 1 : ℝ) : ℂ) ^ (-s) - ((a : ℝ) : ℂ) ^ (-s)‖
      ≤ ‖s‖ * a ^ (-s.re - 1) * (a + 1 - a) :=
    norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (a + 1)
      (Set.right_mem_Icc.mpr (by linarith))
  rw [norm_sub_rev]
  calc ‖((a + 1 : ℝ) : ℂ) ^ (-s) - ((a : ℝ) : ℂ) ^ (-s)‖
      ≤ ‖s‖ * a ^ (-s.re - 1) * (a + 1 - a) := key
    _ = ‖s‖ * a ^ (-s.re - 1) := by ring

theorem a_term_bound (m : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖1 / ((2 * (m : ℂ) + 1) ^ s) - 1 / ((2 * (m : ℂ) + 2) ^ s)‖
      ≤ ‖s‖ * (2 * (m : ℝ) + 1) ^ (-s.re - 1) := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h := a_cpow_diff_bound (2 * (m : ℝ) + 1) (by linarith) s hs
  have c1 : ((2 * (m : ℝ) + 1 : ℝ) : ℂ) = 2 * (m : ℂ) + 1 := by push_cast; ring
  have c2 : ((2 * (m : ℝ) + 1 + 1 : ℝ) : ℂ) = 2 * (m : ℂ) + 2 := by push_cast; ring
  rw [c1, c2, Complex.cpow_neg, Complex.cpow_neg] at h
  rw [one_div, one_div]
  exact h

theorem a_summable_bound (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun m : ℕ => (2 * (m : ℝ) + 1) ^ (-δ - 1)) := by
  have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-δ - 1)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) h1
  · have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    exact Real.rpow_nonneg (by linarith) _
  · have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    apply Real.rpow_le_rpow_of_nonpos
    · push_cast
      linarith
    · push_cast
      linarith
    · linarith

theorem a_term_summable (s : ℂ) (hs : 0 < s.re) :
    Summable (fun m : ℕ => 1 / ((2 * (m : ℂ) + 1) ^ s) - 1 / ((2 * (m : ℂ) + 2) ^ s)) := by
  refine Summable.of_norm_bounded ((a_summable_bound s.re hs).mul_left ‖s‖) (fun m => ?_)
  exact a_term_bound m s hs

theorem a_ne_one (m : ℕ) : (2 * (m : ℂ) + 1) ≠ 0 := by
  have h : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at h
  exact h

theorem a_ne_two (m : ℕ) : (2 * (m : ℂ) + 2) ≠ 0 := by
  have h : ((2 * m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at h
  exact h

theorem eta_differentiableOn : DifferentiableOn ℂ eta {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  have hU : IsOpen ({s : ℂ | s₀.re / 2 < s.re} ∩ Metric.ball (0 : ℂ) (‖s₀‖ + 1)) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hmem : s₀ ∈ ({s : ℂ | s₀.re / 2 < s.re} ∩ Metric.ball (0 : ℂ) (‖s₀‖ + 1)) := by
    refine ⟨?_, ?_⟩
    · show s₀.re / 2 < s₀.re
      linarith
    · rw [Metric.mem_ball, dist_zero_right]
      linarith
  have hu : Summable (fun m : ℕ => (‖s₀‖ + 1) * (2 * (m : ℝ) + 1) ^ (-(s₀.re / 2) - 1)) :=
    (a_summable_bound (s₀.re / 2) (by linarith)).mul_left _
  have hdiff : ∀ m : ℕ, DifferentiableOn ℂ
      (fun s : ℂ => 1 / ((2 * (m : ℂ) + 1) ^ s) - 1 / ((2 * (m : ℂ) + 2) ^ s))
      ({s : ℂ | s₀.re / 2 < s.re} ∩ Metric.ball (0 : ℂ) (‖s₀‖ + 1)) := by
    intro m s _
    apply DifferentiableAt.differentiableWithinAt
    have h1 : (2 * (m : ℂ) + 1) ≠ 0 := a_ne_one m
    have h2 : (2 * (m : ℂ) + 2) ≠ 0 := a_ne_two m
    refine DifferentiableAt.sub ?_ ?_
    · refine (differentiableAt_const _).div (differentiableAt_id.const_cpow (Or.inl h1)) ?_
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl h1)
    · refine (differentiableAt_const _).div (differentiableAt_id.const_cpow (Or.inl h2)) ?_
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl h2)
  have hle : ∀ (m : ℕ) (w : ℂ),
      w ∈ ({s : ℂ | s₀.re / 2 < s.re} ∩ Metric.ball (0 : ℂ) (‖s₀‖ + 1)) →
      ‖1 / ((2 * (m : ℂ) + 1) ^ w) - 1 / ((2 * (m : ℂ) + 2) ^ w)‖
        ≤ (‖s₀‖ + 1) * (2 * (m : ℝ) + 1) ^ (-(s₀.re / 2) - 1) := by
    intro m w hw
    have hw1 : s₀.re / 2 < w.re := hw.1
    have hw2 : ‖w‖ < ‖s₀‖ + 1 := by
      have h := hw.2
      rwa [Metric.mem_ball, dist_zero_right] at h
    have hwre : 0 < w.re := by linarith
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    refine (a_term_bound m w hwre).trans ?_
    refine mul_le_mul hw2.le ?_ (Real.rpow_nonneg (by linarith) _) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hd := Complex.differentiableOn_tsum_of_summable_norm hu hdiff hU hle
  exact ((hd s₀ hmem).differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

theorem eta_ne_zero (x : ℝ) (hx : 0 < x) : eta (x : ℂ) ≠ 0 := by
  have hterm : ∀ m : ℕ,
      (1 : ℂ) / ((2 * (m : ℂ) + 1) ^ (x : ℂ)) - 1 / ((2 * (m : ℂ) + 2) ^ (x : ℂ))
        = ((1 / (2 * (m : ℝ) + 1) ^ x - 1 / (2 * (m : ℝ) + 2) ^ x : ℝ) : ℂ) := by
    intro m
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_cpow (by linarith), Complex.ofReal_cpow (by linarith)]
    push_cast
    rfl
  have hsum : Summable
      (fun m : ℕ => 1 / (2 * (m : ℝ) + 1) ^ x - 1 / (2 * (m : ℝ) + 2) ^ x) := by
    have h := a_term_summable (x : ℂ) (by simpa using hx)
    exact Complex.summable_ofReal.mp (h.congr hterm)
  have hpos : ∀ m : ℕ, 0 < 1 / (2 * (m : ℝ) + 1) ^ x - 1 / (2 * (m : ℝ) + 2) ^ x := by
    intro m
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ x := Real.rpow_pos_of_pos (by linarith) x
    have h2 : (2 * (m : ℝ) + 1) ^ x < (2 * (m : ℝ) + 2) ^ x :=
      Real.rpow_lt_rpow (by linarith) (by linarith) hx
    exact sub_pos.mpr (one_div_lt_one_div_of_lt h1 h2)
  have htsum : 0 < ∑' m : ℕ, (1 / (2 * (m : ℝ) + 1) ^ x - 1 / (2 * (m : ℝ) + 2) ^ x) :=
    hsum.tsum_pos (fun m => (hpos m).le) 0 (hpos 0)
  have heq : eta (x : ℂ)
      = ((∑' m : ℕ, (1 / (2 * (m : ℝ) + 1) ^ x - 1 / (2 * (m : ℝ) + 2) ^ x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold eta
    exact tsum_congr hterm
  rw [heq]
  exact Complex.ofReal_ne_zero.mpr htsum.ne'

theorem a_two_mul_cpow (k : ℕ) (s : ℂ) :
    (2 * (k : ℂ) + 2) ^ s = (2 : ℂ) ^ s * ((k : ℂ) + 1) ^ s := by
  have h := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := (k : ℝ) + 1) (by norm_num)
    (by positivity) s
  have e : (2 * (k : ℂ) + 2) = ((2 : ℝ) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, h]
  push_cast
  rfl

theorem eta_eq (s : ℂ) (hs : 1 < s.re) : eta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ → ℂ, f = fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s := ⟨_, rfl⟩
  have hfa : ∀ n : ℕ, f n = 1 / ((n : ℂ) + 1) ^ s := fun n => by rw [hfdef]
  have hf : Summable f := by
    have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    refine h.congr (fun n => ?_)
    rw [hfa]
    push_cast
    rfl
  have hz : riemannZeta s = ∑' n : ℕ, f n := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    exact tsum_congr (fun n => (hfa n).symm)
  have he : Summable (fun k : ℕ => f (2 * k)) :=
    hf.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hf.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hsplit : (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) = ∑' k : ℕ, f k :=
    tsum_even_add_odd he ho
  have hE : ∀ k : ℕ, f (2 * k) = 1 / (2 * (k : ℂ) + 1) ^ s := by
    intro k
    rw [hfa]
    push_cast
    rfl
  have hO : ∀ k : ℕ, f (2 * k + 1) = 1 / (2 * (k : ℂ) + 2) ^ s := by
    intro k
    have e : (((2 * k + 1 : ℕ) : ℂ) + 1) = 2 * (k : ℂ) + 2 := by
      push_cast
      ring
    rw [hfa, e]
  have hO' : ∀ k : ℕ, f (2 * k + 1) = (2 : ℂ) ^ (-s) * f k := by
    intro k
    rw [hO k, hfa k, a_two_mul_cpow, Complex.cpow_neg, one_div, one_div, mul_inv]
  have h1 : eta s = (∑' k : ℕ, f (2 * k)) - ∑' k : ℕ, f (2 * k + 1) := by
    rw [← he.tsum_sub ho]
    unfold eta
    exact tsum_congr (fun m => by rw [hE m, hO m])
  have h3 : (∑' k : ℕ, f (2 * k + 1)) = (2 : ℂ) ^ (-s) * ∑' k : ℕ, f k := by
    rw [← tsum_mul_left]
    exact tsum_congr hO'
  have h4 : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  rw [h1, hz, h4]
  linear_combination hsplit - 2 * h3

/-! ### Part B -/
/-! Part B: the transform is analytic on the right half plane, and `Z` is measurable. -/

/-- A power of `1 + x` is at most a constant times a slow exponential. -/
lemma b_pow_le (c : ℝ) (hc : 0 < c) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (1 + x) ^ n ≤ ((n.factorial : ℝ) / c ^ n * Real.exp c) * Real.exp (c * x) := by
  have h1 : (c * (1 + x)) ^ n / (n.factorial : ℝ) ≤ Real.exp (c * (1 + x)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) n
  have h2 : Real.exp (c * (1 + x)) = Real.exp c * Real.exp (c * x) := by
    rw [← Real.exp_add]
    ring_nf
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hcn : 0 < c ^ n := by positivity
  rw [h2, div_le_iff₀ hfac, mul_pow] at h1
  have h3 : (1 + x) ^ n = (c ^ n * (1 + x) ^ n) / c ^ n := by
    field_simp
  rw [h3, div_le_iff₀ hcn]
  calc c ^ n * (1 + x) ^ n ≤ Real.exp c * Real.exp (c * x) * (n.factorial : ℝ) := h1
    _ = (n.factorial : ℝ) / c ^ n * Real.exp c * Real.exp (c * x) * c ^ n := by
      field_simp

/-- Polynomial times decaying exponential is integrable on the positive half line. -/
lemma b_int (a : ℝ) (ha : 0 < a) (n : ℕ) :
    MeasureTheory.IntegrableOn (fun x : ℝ => (1 + x) ^ n * Real.exp (-a * x)) (Set.Ioi (0 : ℝ)) := by
  have hc : 0 < a / 2 := by positivity
  have hbd : MeasureTheory.IntegrableOn
      (fun x : ℝ => ((n.factorial : ℝ) / (a / 2) ^ n * Real.exp (a / 2)) * Real.exp (-(a / 2) * x))
      (Set.Ioi (0 : ℝ)) :=
    (exp_neg_integrableOn_Ioi 0 hc).const_mul _
  refine MeasureTheory.Integrable.mono' hbd (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi ?_
  intro x hx
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  have h1 := b_pow_le (a / 2) hc n x hx0
  have h2 : 0 ≤ (1 + x) ^ n * Real.exp (-a * x) := by positivity
  rw [Real.norm_of_nonneg h2]
  have h3 : Real.exp (-(a / 2) * x) = Real.exp (a / 2 * x) * Real.exp (-a * x) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h3, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- Pointwise bound of the integrand of the transform. -/
lemma b_norm_le (f : ℝ → ℝ) (C : ℝ) (n : ℕ)
    (hb : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * (1 + x) ^ n) (a : ℝ) (σ : ℂ) (hσ : a ≤ σ.re)
    (x : ℝ) (hx : 0 ≤ x) :
    ‖Complex.exp (-σ * (x : ℂ)) * ((f x : ℝ) : ℂ)‖ ≤ |C| * ((1 + x) ^ n * Real.exp (-a * x)) := by
  have h1 : ‖Complex.exp (-σ * (x : ℂ))‖ = Real.exp (-σ.re * x) := by
    rw [Complex.norm_exp]
    congr 1
    simp
  have h2 : ‖((f x : ℝ) : ℂ)‖ = |f x| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h3 : Real.exp (-σ.re * x) ≤ Real.exp (-a * x) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h4 : |f x| ≤ |C| * (1 + x) ^ n :=
    (hb x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  rw [norm_mul, h1, h2]
  calc Real.exp (-σ.re * x) * |f x| ≤ Real.exp (-a * x) * (|C| * (1 + x) ^ n) :=
        mul_le_mul h3 h4 (abs_nonneg _) (Real.exp_pos _).le
    _ = |C| * ((1 + x) ^ n * Real.exp (-a * x)) := by ring

theorem lapC_differentiableOn (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (n : ℕ)
    (hb : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * (1 + x) ^ n) :
    DifferentiableOn ℂ (lapC f) {σ : ℂ | 0 < σ.re} := by
  intro σ₀ hσ₀
  have hσ₀' : 0 < σ₀.re := hσ₀
  have ha : 0 < σ₀.re / 2 := by positivity
  have hmeas : ∀ σ : ℂ, MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ => Complex.exp (-σ * (x : ℂ)) * ((f x : ℝ) : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro σ
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.measurable_ofReal.comp hf).aestronglyMeasurable
  have hmeas' : MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ => -(x : ℂ) * Complex.exp (-σ₀ * (x : ℂ)) * ((f x : ℝ) : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.measurable_ofReal.comp hf).aestronglyMeasurable
  have hint : MeasureTheory.Integrable
      (fun x : ℝ => Complex.exp (-σ₀ * (x : ℂ)) * ((f x : ℝ) : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine MeasureTheory.Integrable.mono' ((b_int (σ₀.re / 2) ha n).const_mul |C|) (hmeas σ₀) ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi ?_
    intro x hx
    exact b_norm_le f C n hb (σ₀.re / 2) σ₀ (by linarith) x (le_of_lt hx)
  have hbound : ∀ᵐ (x : ℝ) ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ σ ∈ Metric.ball σ₀ (σ₀.re / 2),
        ‖-(x : ℂ) * Complex.exp (-σ * (x : ℂ)) * ((f x : ℝ) : ℂ)‖
          ≤ |C| * ((1 + x) ^ (n + 1) * Real.exp (-(σ₀.re / 2) * x)) := by
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi ?_
    intro x hx σ hσ
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    have hre : σ₀.re / 2 ≤ σ.re := by
      have h1 : ‖σ - σ₀‖ < σ₀.re / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hσ
      have h2 : |(σ - σ₀).re| ≤ ‖σ - σ₀‖ := Complex.abs_re_le_norm _
      have h3 : (σ - σ₀).re = σ.re - σ₀.re := Complex.sub_re _ _
      rw [h3] at h2
      linarith [(abs_le.mp h2).1]
    have h4 := b_norm_le f C n hb (σ₀.re / 2) σ hre x hx0
    have h5 : ‖-(x : ℂ) * Complex.exp (-σ * (x : ℂ)) * ((f x : ℝ) : ℂ)‖
        = x * ‖Complex.exp (-σ * (x : ℂ)) * ((f x : ℝ) : ℂ)‖ := by
      rw [mul_assoc, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx0]
    rw [h5]
    have h6 : 0 ≤ |C| * ((1 + x) ^ n * Real.exp (-(σ₀.re / 2) * x)) := by positivity
    calc x * ‖Complex.exp (-σ * (x : ℂ)) * ((f x : ℝ) : ℂ)‖
        ≤ (1 + x) * (|C| * ((1 + x) ^ n * Real.exp (-(σ₀.re / 2) * x))) :=
          mul_le_mul (by linarith) h4 (norm_nonneg _) (by linarith)
      _ = |C| * ((1 + x) ^ (n + 1) * Real.exp (-(σ₀.re / 2) * x)) := by ring
  have hdiff : ∀ᵐ (x : ℝ) ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ σ ∈ Metric.ball σ₀ (σ₀.re / 2),
        HasDerivAt (fun τ : ℂ => Complex.exp (-τ * (x : ℂ)) * ((f x : ℝ) : ℂ))
          (-(x : ℂ) * Complex.exp (-σ * (x : ℂ)) * ((f x : ℝ) : ℂ)) σ := by
    refine Filter.Eventually.of_forall ?_
    intro x σ _
    have h0 : HasDerivAt (fun τ : ℂ => -τ * (x : ℂ)) (-1 * (x : ℂ)) σ :=
      (hasDerivAt_neg' σ).mul_const (x : ℂ)
    have h := h0.cexp.mul_const ((f x : ℝ) : ℂ)
    convert h using 1
    ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun (σ : ℂ) (x : ℝ) => Complex.exp (-σ * (x : ℂ)) * ((f x : ℝ) : ℂ))
    (F' := fun (σ : ℂ) (x : ℝ) => -(x : ℂ) * Complex.exp (-σ * (x : ℂ)) * ((f x : ℝ) : ℂ))
    (x₀ := σ₀) (s := Metric.ball σ₀ (σ₀.re / 2))
    (bound := fun x : ℝ => |C| * ((1 + x) ^ (n + 1) * Real.exp (-(σ₀.re / 2) * x)))
    (Metric.ball_mem_nhds σ₀ ha) (Filter.Eventually.of_forall hmeas) hint hmeas' hbound
    ((b_int (σ₀.re / 2) ha (n + 1)).const_mul |C|) hdiff
  exact key.2.differentiableAt.differentiableWithinAt

/-- The tent function is continuous. -/
lemma b_tent_continuous : Continuous tent := by
  show Continuous (fun x : ℝ => max (width - |x|) 0)
  exact (continuous_const.sub continuous_abs).max continuous_const

/-- Membership in the patch. -/
lemma b_mem_patch (S : Set Nat.Primes) (d : ℝ) (q : PPIdx) :
    q ∈ patch S d ↔ q.1 ∈ S ∧ |d - shift q| ≤ 1 := by
  unfold patch
  rw [Set.Finite.mem_toFinset]
  rfl

/-- The scalar kernel is continuous. -/
lemma b_kernel_continuous (S : Set Nat.Primes) : Continuous (kernel S (fun _ => 1)) := by
  classical
  rw [continuous_iff_continuousAt]
  intro d₀
  have hev : (fun d : ℝ => ∑ q ∈ (finite_shift_le (d₀ + 2)).toFinset,
      (if q.1 ∈ S then weight q * tent (d - shift q) else 0))
      =ᶠ[nhds d₀] kernel S (fun _ => 1) := by
    filter_upwards [Iio_mem_nhds (show d₀ < d₀ + 1 by linarith)] with d hd
    have hd' : d < d₀ + 1 := hd
    have hsub : patch S d ⊆ (finite_shift_le (d₀ + 2)).toFinset := by
      intro q hq
      have hq' := (b_mem_patch S d q).mp hq
      rw [Set.Finite.mem_toFinset]
      show shift q ≤ d₀ + 2
      linarith [(abs_le.mp hq'.2).1]
    unfold kernel
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro q hq
      have hq' := (b_mem_patch S d q).mp hq
      simp [hq'.1]
    · intro q _ hq
      by_cases hS : q.1 ∈ S
      · have hnot : ¬ |d - shift q| ≤ 1 := fun h => hq ((b_mem_patch S d q).mpr ⟨hS, h⟩)
        have ht : tent (d - shift q) = 0 := by
          unfold tent
          apply max_eq_right
          have hw := width_lt_half
          linarith
        simp [ht]
      · simp [hS]
  have hcont : ContinuousAt (fun d : ℝ => ∑ q ∈ (finite_shift_le (d₀ + 2)).toFinset,
      (if q.1 ∈ S then weight q * tent (d - shift q) else 0)) d₀ := by
    apply Continuous.continuousAt
    apply continuous_finsetSum
    intro q _
    split_ifs
    · exact continuous_const.mul (b_tent_continuous.comp (continuous_id.sub continuous_const))
    · exact continuous_const
  exact hcont.congr hev

theorem Z_measurable (S : Set Nat.Primes) : Measurable (Z S) := by
  have h1 : Continuous (kernel S (fun _ => 1)) := b_kernel_continuous S
  have h2 : Continuous (Z S) := by
    show Continuous (fun d : ℝ =>
      kernel S (fun _ => 1) d - tentMoment * (Real.exp (d / 2) + Real.exp (-d / 2)))
    exact h1.sub (continuous_const.mul
      ((Real.continuous_exp.comp (continuous_id.div_const 2)).add
        (Real.continuous_exp.comp (continuous_neg.div_const 2))))
  exact h2.measurable

/-! ### Part C1 -/
/-! Part C1: the transform of the tent function. -/

theorem c1_tent_continuous : Continuous tent := by
  unfold tent
  exact (continuous_const.sub continuous_abs).max continuous_const

theorem c1_tent_eq_zero {x : ℝ} (h : width ≤ |x|) : tent x = 0 := by
  unfold tent
  exact max_eq_right (by linarith)

theorem c1_tent_shift_eq_zero (a x : ℝ) (hx : x ∉ Set.Ioc (a - width) (a + width)) :
    tent (x - a) = 0 := by
  apply c1_tent_eq_zero
  by_contra hlt
  rw [not_le, abs_lt] at hlt
  exact hx ⟨by linarith [hlt.1], by linarith [hlt.2]⟩

theorem c1_integrand_continuous (a : ℝ) (σ : ℂ) :
    Continuous (fun x : ℝ => Complex.exp (-σ * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ)) := by
  have h1 : Continuous (fun x : ℝ => Complex.exp (-σ * (x : ℂ))) := by fun_prop
  have h2 : Continuous (fun x : ℝ => ((tent (x - a) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (c1_tent_continuous.comp (continuous_id.sub continuous_const))
  exact h1.mul h2

theorem c1_hasDerivAt (σ : ℂ) (hσ : σ ≠ 0) (c d : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (-σ * (y : ℂ)) * (-(c + d * (y : ℂ)) / σ - d / σ ^ 2))
      (Complex.exp (-σ * (x : ℂ)) * (c + d * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun z : ℂ => z) 1 (x : ℂ) := hasDerivAt_id _
  have h2 : HasDerivAt (fun z : ℂ => Complex.exp (-σ * z))
      (Complex.exp (-σ * (x : ℂ)) * (-σ * 1)) (x : ℂ) := (h1.const_mul (-σ)).cexp
  have h3 : HasDerivAt (fun z : ℂ => (-(c + d * z) / σ - d / σ ^ 2)) (-(d * 1) / σ) (x : ℂ) :=
    ((((h1.const_mul d).const_add c).neg).div_const σ).sub_const _
  have h4 := (h2.mul h3).comp_ofReal
  convert h4 using 1
  field_simp
  ring

theorem c1_piece (σ : ℂ) (hσ : σ ≠ 0) (c d : ℂ) (p q : ℝ) :
    ∫ x in p..q, Complex.exp (-σ * (x : ℂ)) * (c + d * (x : ℂ)) =
      Complex.exp (-σ * (q : ℂ)) * (-(c + d * (q : ℂ)) / σ - d / σ ^ 2)
        - Complex.exp (-σ * (p : ℂ)) * (-(c + d * (p : ℂ)) / σ - d / σ ^ 2) := by
  have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (-σ * (x : ℂ)) * (c + d * (x : ℂ)))
      MeasureTheory.volume p q :=
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (-σ * (x : ℂ)) * (c + d * (x : ℂ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => c1_hasDerivAt σ hσ c d x) hint]

theorem tent_transform (a : ℝ) (ha : width < a) (σ : ℂ) (hσ : σ ≠ 0) :
    ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-σ * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ)
      = Complex.exp (-σ * (a : ℂ)) * Tc σ := by
  have hw : 0 < width := width_pos
  have step1 : ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-σ * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ)
      = ∫ x in (a - width)..(a + width),
          Complex.exp (-σ * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · intro x hx
      have hpos : 0 < a - width := by linarith
      exact lt_trans hpos hx.1
    · intro x hx
      have h0 : tent (x - a) = 0 := c1_tent_shift_eq_zero a x hx.2
      show Complex.exp (-σ * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ) = 0
      rw [h0, Complex.ofReal_zero, mul_zero]
  have hint1 : IntervalIntegrable
      (fun x : ℝ => Complex.exp (-σ * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ))
      MeasureTheory.volume (a - width) a := (c1_integrand_continuous a σ).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun x : ℝ => Complex.exp (-σ * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ))
      MeasureTheory.volume a (a + width) := (c1_integrand_continuous a σ).intervalIntegrable _ _
  have hL : ∫ x in (a - width)..a, Complex.exp (-σ * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ)
      = ∫ x in (a - width)..a,
          Complex.exp (-σ * (x : ℂ)) * ((((width - a : ℝ)) : ℂ) + 1 * (x : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have h0 : tent (x - a) = (width - a) + x := by
      unfold tent
      rw [abs_of_nonpos (by linarith [hx.2]), max_eq_left (by linarith [hx.1])]
      ring
    show Complex.exp (-σ * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ)
      = Complex.exp (-σ * (x : ℂ)) * ((((width - a : ℝ)) : ℂ) + 1 * (x : ℂ))
    rw [h0]
    push_cast
    ring
  have hR : ∫ x in a..(a + width), Complex.exp (-σ * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ)
      = ∫ x in a..(a + width),
          Complex.exp (-σ * (x : ℂ)) * ((((width + a : ℝ)) : ℂ) + (-1) * (x : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have h0 : tent (x - a) = (width + a) - x := by
      unfold tent
      rw [abs_of_nonneg (by linarith [hx.1]), max_eq_left (by linarith [hx.2])]
      ring
    show Complex.exp (-σ * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ)
      = Complex.exp (-σ * (x : ℂ)) * ((((width + a : ℝ)) : ℂ) + (-1) * (x : ℂ))
    rw [h0]
    push_cast
    ring
  have hP : Complex.exp (-σ * ((a - width : ℝ) : ℂ))
      = Complex.exp (-σ * (a : ℂ)) * Complex.exp (σ * (width : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hQ : Complex.exp (-σ * ((a + width : ℝ) : ℂ))
      = Complex.exp (-σ * (a : ℂ)) * Complex.exp (-σ * (width : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hPQ : Complex.exp (σ * (width : ℂ)) * Complex.exp (-σ * (width : ℂ)) = 1 := by
    rw [← Complex.exp_add, show σ * (width : ℂ) + -σ * (width : ℂ) = 0 by ring, Complex.exp_zero]
  rw [step1, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hL, hR,
    c1_piece σ hσ, c1_piece σ hσ, hP, hQ]
  unfold Tc
  push_cast
  linear_combination (Complex.exp (-σ * (a : ℂ)) / σ ^ 2) * hPQ

theorem tent_integrable (a : ℝ) (σ : ℂ) :
    MeasureTheory.IntegrableOn (fun x : ℝ => Complex.exp (-σ * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
  have hs : HasCompactSupport
      (fun x : ℝ => Complex.exp (-σ * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ)) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := a - width) (b := a + width)) ?_
    intro x hx
    have h0 : tent (x - a) = 0 :=
      c1_tent_shift_eq_zero a x (fun h => hx (Set.Ioc_subset_Icc_self h))
    show Complex.exp (-σ * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ) = 0
    rw [h0, Complex.ofReal_zero, mul_zero]
  exact ((c1_integrand_continuous a σ).integrable_of_hasCompactSupport hs).integrableOn

theorem c1_int1 : ∫ x in Set.Ioc 0 width, Real.exp (x / 2) = 2 * (Real.exp (width / 2) - 1) := by
  rw [← intervalIntegral.integral_of_le width_pos.le]
  have h : ∀ x ∈ Set.uIcc 0 width,
      HasDerivAt (fun y : ℝ => 2 * Real.exp (y / 2)) (Real.exp (x / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    have h2 := (h1.exp).const_mul 2
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ => Real.exp (x / 2)) MeasureTheory.volume 0 width :=
    (by fun_prop : Continuous fun x : ℝ => Real.exp (x / 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hint, zero_div, Real.exp_zero]
  ring

theorem c1_int2 : ∫ x in Set.Ioc 0 width, Real.exp (-x / 2) = 2 * (1 - Real.exp (-width / 2)) := by
  rw [← intervalIntegral.integral_of_le width_pos.le]
  have h : ∀ x ∈ Set.uIcc 0 width,
      HasDerivAt (fun y : ℝ => -2 * Real.exp (-y / 2)) (Real.exp (-x / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -y / 2) (-1 / 2) x := ((hasDerivAt_id x).neg).div_const 2
    have h2 := (h1.exp).const_mul (-2)
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ => Real.exp (-x / 2)) MeasureTheory.volume 0 width :=
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hint, neg_zero, zero_div, Real.exp_zero]
  ring

theorem tentMoment_eq : ((tentMoment : ℝ) : ℂ) = Tc (1 / 2) := by
  unfold tentMoment Tc
  rw [c1_int1, c1_int2]
  push_cast
  have e1 : (1 / 2 : ℂ) * (width : ℂ) = (width : ℂ) / 2 := by ring
  have e2 : -(1 / 2 : ℂ) * (width : ℂ) = -(width : ℂ) / 2 := by ring
  rw [e1, e2]
  ring

theorem Tc_bound (σ : ℝ) (h0 : 0 < σ) (h1 : σ ≤ 1) : ‖Tc (σ : ℂ)‖ ≤ 1 := by
  have hw : width = 1 / 10 := rfl
  have key : Tc (σ : ℂ)
      = (((Real.exp (σ * width) - 1) * (1 - Real.exp (-(σ * width))) / σ ^ 2 : ℝ) : ℂ) := by
    unfold Tc
    push_cast
    rw [neg_mul]
  rw [key, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = σ * width := ⟨_, rfl⟩
  rw [← hy]
  have hy' : y = σ / 10 := by rw [hy, hw]; ring
  have hy0 : 0 < y := by rw [hy']; positivity
  have hy1 : y ≤ 1 / 10 := by rw [hy']; linarith
  have e1 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
  have e2 : -y + 1 ≤ Real.exp (-y) := Real.add_one_le_exp (-y)
  have e3 : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e4 : 0 < Real.exp y := Real.exp_pos y
  have e5 : 0 < Real.exp (-y) := Real.exp_pos (-y)
  have e6 : Real.exp y * (1 - y) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left e2 e4.le
    linarith
  have e7 : Real.exp y ≤ 2 := by nlinarith
  have hA0 : 0 ≤ Real.exp y - 1 := by linarith
  have hA1 : Real.exp y - 1 ≤ 2 * y := by nlinarith
  have hB0 : 0 ≤ 1 - Real.exp (-y) := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.exp y by linarith) e5.le
    linarith
  have hB1 : 1 - Real.exp (-y) ≤ y := by linarith
  have hprod : (Real.exp y - 1) * (1 - Real.exp (-y)) ≤ 2 * y * y :=
    mul_le_mul hA1 hB1 hB0 (by linarith)
  have hσ2 : 0 < σ ^ 2 := by positivity
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hA0 hB0) hσ2.le), div_le_one hσ2]
  have hfin : 2 * y * y ≤ σ ^ 2 := by rw [hy']; nlinarith
  linarith

theorem Tc_differentiableAt (σ : ℂ) (hσ : σ ≠ 0) : DifferentiableAt ℂ Tc σ := by
  have h1 : DifferentiableAt ℂ
      (fun s : ℂ => (Complex.exp (s * (width : ℂ)) - 1) * (1 - Complex.exp (-s * (width : ℂ))))
      σ := by fun_prop
  have h2 : DifferentiableAt ℂ (fun s : ℂ => s ^ 2) σ := by fun_prop
  exact h1.div h2 (pow_ne_zero 2 hσ)

/-! ### Part C2 -/
/-! Part C2: the transform of `Z S` on the half plane `1 / 2 < re σ`. -/

theorem c2_tent_nonneg (y : ℝ) : 0 ≤ tent y := le_max_right _ _

theorem c2_tent_eq_zero {y : ℝ} (h : 1 < |y|) : tent y = 0 := by
  unfold tent
  apply max_eq_right
  have := width_lt_half
  linarith

/-- The kernel with constant test function is a sum over all prime powers. -/
theorem c2_kernel_eq_tsum (S : Set Nat.Primes) [∀ p : Nat.Primes, Decidable (p ∈ S)] (x : ℝ) :
    kernel S (fun _ => 1) x
      = ∑' q : PPIdx, (if q.1 ∈ S then weight q * tent (x - shift q) else 0) := by
  rw [tsum_eq_sum (s := patch S x)]
  · unfold kernel
    refine Finset.sum_congr rfl ?_
    intro q hq
    have hq' : q.1 ∈ S := by
      simp only [patch, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hq
      exact hq.1
    rw [ite_eq_left hq', mul_one]
  · intro q hq
    by_cases hS : q.1 ∈ S
    · have hq' : ¬ |x - shift q| ≤ 1 := by
        intro h
        apply hq
        simp only [patch, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨hS, h⟩
      rw [ite_eq_left hS, c2_tent_eq_zero (not_le.mp hq'), mul_zero]
    · rw [ite_eq_right hS]

/-- The integral of the norm of one term, by the tent transform at a real parameter. -/
theorem c2_norm_integral (a : ℝ) (ha : width < a) (σ : ℂ) (hσ : 0 < σ.re) :
    ∫ x in Set.Ioi (0 : ℝ), ‖Complex.exp (-σ * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ)‖
      = Real.exp (-σ.re * a) * ‖Tc (σ.re : ℂ)‖ := by
  have hr : ((σ.re : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hσ.ne'
  have h1 := tent_transform a ha (σ.re : ℂ) hr
  have h2 : ∀ x : ℝ, Complex.exp (-(σ.re : ℂ) * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ)
      = ((Real.exp (-σ.re * x) * tent (x - a) : ℝ) : ℂ) := by
    intro x
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  simp_rw [h2] at h1
  rw [integral_complex_ofReal] at h1
  have hre : ∀ y : ℝ, (-σ * (y : ℂ)).re = -σ.re * y := by
    intro y
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hre' : ∀ y : ℝ, (-(σ.re : ℂ) * (y : ℂ)).re = -σ.re * y := by
    intro y
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have h3 : ∀ x : ℝ, ‖Complex.exp (-σ * (x : ℂ)) * ((tent (x - a) : ℝ) : ℂ)‖
      = Real.exp (-σ.re * x) * tent (x - a) := by
    intro x
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (c2_tent_nonneg _),
      hre x]
  simp_rw [h3]
  have h4 : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-σ.re * x) * tent (x - a) :=
    MeasureTheory.integral_nonneg (fun x => mul_nonneg (Real.exp_pos _).le (c2_tent_nonneg _))
  have h5 := congrArg norm h1
  rw [Complex.norm_real, Real.norm_of_nonneg h4, norm_mul, Complex.norm_exp, hre' a] at h5
  exact h5

/-- Summability of the majorant series over prime powers. -/
theorem c2_summable (r : ℝ) (hr : 1 / 2 < r) :
    Summable (fun q : PPIdx => weight q * Real.exp (-r * shift q)) := by
  have hδpos : 0 < (r - 1 / 2) / 2 := by linarith
  have hp : Summable (fun p : Nat.Primes =>
      (1 / ((r - 1 / 2) / 2)) * (p : ℝ) ^ (-(1 + (r - 1 / 2) / 2))) :=
    (Nat.Primes.summable_rpow.mpr (by linarith)).mul_left _
  have hb : Summable (fun _ : Bool => (1 : ℝ)) := Summable.of_finite
  have hprod := hp.mul_of_nonneg hb (fun p => by positivity) (fun _ => zero_le_one)
  refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) hprod
  · exact mul_nonneg (weight_pos q).le (Real.exp_pos _).le
  · have hL : 0 < logp q.1 := logp_pos q.1
    have hpos : (0 : ℝ) < (q.1 : ℕ) := by exact_mod_cast q.1.property.pos
    have h1 : logp q.1 ≤ Real.exp (logp q.1 * ((r - 1 / 2) / 2)) / ((r - 1 / 2) / 2) := by
      have := Real.log_le_rpow_div hpos.le hδpos
      rwa [Real.rpow_def_of_pos hpos] at this
    have h2 : ((q.1 : ℕ) : ℝ) ^ (-(1 + (r - 1 / 2) / 2))
        = Real.exp (logp q.1 * (-(1 + (r - 1 / 2) / 2))) := Real.rpow_def_of_pos hpos _
    have h3 : Real.exp (-shift q / 2) * Real.exp (-r * shift q)
        ≤ Real.exp (-(1 / 2 + r) * logp q.1) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := logp_le_shift q
      nlinarith
    calc weight q * Real.exp (-r * shift q)
        = logp q.1 * (Real.exp (-shift q / 2) * Real.exp (-r * shift q)) := by
          unfold weight; ring
      _ ≤ logp q.1 * Real.exp (-(1 / 2 + r) * logp q.1) :=
          mul_le_mul_of_nonneg_left h3 hL.le
      _ ≤ (Real.exp (logp q.1 * ((r - 1 / 2) / 2)) / ((r - 1 / 2) / 2))
            * Real.exp (-(1 / 2 + r) * logp q.1) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 / ((r - 1 / 2) / 2) * ((q.1 : ℕ) : ℝ) ^ (-(1 + (r - 1 / 2) / 2)) * 1 := by
          rw [h2, div_mul_eq_mul_div, ← Real.exp_add, mul_one, one_div_mul_eq_div]
          congr 2
          ring

/-- A pointwise series with summable norm integrals has finite integral. -/
theorem c2_hasFiniteIntegral_tsum {α ι : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    [Countable ι] {F : ι → α → ℂ} (hF_int : ∀ i, MeasureTheory.Integrable (F i) μ)
    (hF_sum : Summable fun i => ∫ a, ‖F i a‖ ∂μ) :
    MeasureTheory.HasFiniteIntegral (fun a => ∑' i, F i a) μ := by
  unfold MeasureTheory.HasFiniteIntegral
  calc ∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ :=
        MeasureTheory.lintegral_mono (fun a => eNorm_tsum_le_tsum_eNorm)
    _ = ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ :=
        MeasureTheory.lintegral_tsum (fun i => (hF_int i).1.eNorm)
    _ = ∑' i, ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := by
        congr 1
        funext i
        exact (MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hF_int i)).symm
    _ < ⊤ := hF_sum.tsum_ofReal_lt_top

/-- The transform of the two exponential terms. -/
theorem c2_exp_part (σ : ℂ) (hσ : 1 / 2 < σ.re) :
    MeasureTheory.IntegrableOn
        (fun x : ℝ => Complex.exp (-σ * (x : ℂ)) * ((Real.exp (x / 2) + Real.exp (-x / 2) : ℝ) : ℂ))
        (Set.Ioi (0 : ℝ)) ∧
      ∫ x in Set.Ioi (0 : ℝ),
          Complex.exp (-σ * (x : ℂ)) * ((Real.exp (x / 2) + Real.exp (-x / 2) : ℝ) : ℂ)
        = 1 / (σ - 1 / 2) + 1 / (σ + 1 / 2) := by
  have h2 : (fun x : ℝ =>
        Complex.exp (-σ * (x : ℂ)) * ((Real.exp (x / 2) + Real.exp (-x / 2) : ℝ) : ℂ))
      = fun x : ℝ => Complex.exp ((1 / 2 - σ) * (x : ℂ)) + Complex.exp ((-1 / 2 - σ) * (x : ℂ)) := by
    funext x
    rw [Complex.ofReal_add, Complex.ofReal_exp, Complex.ofReal_exp, mul_add, ← Complex.exp_add,
      ← Complex.exp_add, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    congr 2 <;> ring
  have ha1 : ((1 : ℂ) / 2 - σ).re < 0 := by
    rw [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    linarith
  have ha2 : ((-1 : ℂ) / 2 - σ).re < 0 := by
    rw [Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re, Complex.one_re]
    linarith
  have hi1 := integrableOn_exp_mul_complex_Ioi ha1 0
  have hi2 := integrableOn_exp_mul_complex_Ioi ha2 0
  rw [h2]
  refine ⟨hi1.add hi2, ?_⟩
  rw [MeasureTheory.integral_add hi1 hi2, integral_exp_mul_complex_Ioi ha1 0,
    integral_exp_mul_complex_Ioi ha2 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show (1 : ℂ) / 2 - σ = -(σ - 1 / 2) by ring, show (-1 : ℂ) / 2 - σ = -(σ + 1 / 2) by ring,
    neg_div_neg_eq, neg_div_neg_eq]

/-- The transform of the kernel part: interchange of the prime power sum and the integral. -/
theorem c2_kernel_transform (S : Set Nat.Primes) (σ : ℂ) (hσ : 1 / 2 < σ.re) :
    MeasureTheory.IntegrableOn
        (fun x : ℝ => Complex.exp (-σ * (x : ℂ)) * ((kernel S (fun _ => 1) x : ℝ) : ℂ))
        (Set.Ioi (0 : ℝ)) ∧
      ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-σ * (x : ℂ)) * ((kernel S (fun _ => 1) x : ℝ) : ℂ)
        = Tc σ * psum S σ := by
  classical
  have hre : 0 < σ.re := by linarith
  have hσ0 : σ ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hre
    exact lt_irrefl _ hre
  set F : PPIdx → ℝ → ℂ := fun q x =>
    if q.1 ∈ S then
      ((weight q : ℝ) : ℂ) * (Complex.exp (-σ * (x : ℂ)) * ((tent (x - shift q) : ℝ) : ℂ))
    else 0 with hF
  have hF_int : ∀ q, MeasureTheory.Integrable (F q)
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro q
    by_cases hq : q.1 ∈ S
    · simp only [hF, ite_eq_left hq]
      exact (tent_integrable (shift q) σ).const_mul _
    · simp only [hF, ite_eq_right hq]
      exact MeasureTheory.integrable_zero _ _ _
  have hF_norm : ∀ q, ∫ x in Set.Ioi (0 : ℝ), ‖F q x‖
      = if q.1 ∈ S then weight q * (Real.exp (-σ.re * shift q) * ‖Tc (σ.re : ℂ)‖) else 0 := by
    intro q
    by_cases hq : q.1 ∈ S
    · have h : ∀ x : ℝ, ‖((weight q : ℝ) : ℂ)
            * (Complex.exp (-σ * (x : ℂ)) * ((tent (x - shift q) : ℝ) : ℂ))‖
          = weight q * ‖Complex.exp (-σ * (x : ℂ)) * ((tent (x - shift q) : ℝ) : ℂ)‖ := by
        intro x
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_pos q).le]
      simp only [hF, ite_eq_left hq, h]
      rw [MeasureTheory.integral_const_mul, c2_norm_integral _ (width_lt_shift q) σ hre]
    · simp only [hF, ite_eq_right hq, norm_zero, MeasureTheory.integral_zero]
  have hF_sum : Summable (fun q => ∫ x in Set.Ioi (0 : ℝ), ‖F q x‖) := by
    have hs := (c2_summable σ.re hσ).mul_right ‖Tc (σ.re : ℂ)‖
    refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) hs
    · exact MeasureTheory.integral_nonneg (fun x => norm_nonneg _)
    · rw [hF_norm q]
      by_cases hq : q.1 ∈ S
      · rw [ite_eq_left hq]
        exact le_of_eq (by ring)
      · rw [ite_eq_right hq]
        exact mul_nonneg (mul_nonneg (weight_pos q).le (Real.exp_pos _).le) (norm_nonneg _)
  have hsum : ∀ x : ℝ, ∑' q, F q x
      = Complex.exp (-σ * (x : ℂ)) * ((kernel S (fun _ => 1) x : ℝ) : ℂ) := by
    intro x
    rw [c2_kernel_eq_tsum S x, Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr (fun q => ?_)
    by_cases hq : q.1 ∈ S
    · simp only [hF, ite_eq_left hq]
      rw [Complex.ofReal_mul]
      ring
    · simp only [hF, ite_eq_right hq]
      rw [Complex.ofReal_zero, mul_zero]
  have hF_val : ∀ q, ∫ x in Set.Ioi (0 : ℝ), F q x
      = (if q.1 ∈ S then ((weight q : ℝ) : ℂ) * Complex.exp (-σ * ((shift q : ℝ) : ℂ)) else 0)
          * Tc σ := by
    intro q
    by_cases hq : q.1 ∈ S
    · simp only [hF, ite_eq_left hq]
      rw [MeasureTheory.integral_const_mul, tent_transform _ (width_lt_shift q) σ hσ0, mul_assoc]
    · simp only [hF, ite_eq_right hq, MeasureTheory.integral_zero, zero_mul]
  have hint := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  refine ⟨?_, ?_⟩
  · have hk : Measurable (kernel S (fun _ => 1)) := by
      have h : Measurable
          (fun d : ℝ => Z S d + tentMoment * (Real.exp (d / 2) + Real.exp (-d / 2))) :=
        (Z_measurable S).add (measurable_const.mul
          ((Real.measurable_exp.comp (measurable_id.div_const 2)).add
            (Real.measurable_exp.comp (measurable_id.neg.div_const 2))))
      have he : kernel S (fun _ => 1)
          = fun d : ℝ => Z S d + tentMoment * (Real.exp (d / 2) + Real.exp (-d / 2)) := by
        funext d
        unfold Z
        ring
      rw [he]
      exact h
    have hmeas : Measurable
        (fun x : ℝ => Complex.exp (-σ * (x : ℂ)) * ((kernel S (fun _ => 1) x : ℝ) : ℂ)) :=
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable).mul
        (Complex.measurable_ofReal.comp hk)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have hfin := c2_hasFiniteIntegral_tsum hF_int hF_sum
    simp only [hsum] at hfin
    exact hfin
  · simp only [← hsum]
    rw [← hint]
    simp only [hF_val]
    rw [tsum_mul_right, mul_comm]
    rfl

theorem Z_transform (S : Set Nat.Primes) (σ : ℂ) (hσ : 1 / 2 < σ.re) :
    lapC (Z S) σ = Tc σ * psum S σ - ((tentMoment : ℝ) : ℂ) * (1 / (σ - 1 / 2) + 1 / (σ + 1 / 2)) := by
  have hK := c2_kernel_transform S σ hσ
  have hE := c2_exp_part σ hσ
  have h1 : (fun x : ℝ => Complex.exp (-σ * (x : ℂ)) * ((Z S x : ℝ) : ℂ))
      = fun x : ℝ => Complex.exp (-σ * (x : ℂ)) * ((kernel S (fun _ => 1) x : ℝ) : ℂ)
        - ((tentMoment : ℝ) : ℂ) * (Complex.exp (-σ * (x : ℂ))
            * ((Real.exp (x / 2) + Real.exp (-x / 2) : ℝ) : ℂ)) := by
    funext x
    unfold Z
    rw [Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  unfold lapC
  rw [h1, MeasureTheory.integral_sub hK.1 (hE.1.const_mul _), MeasureTheory.integral_const_mul,
    hK.2, hE.2]

/-! ### Part D -/
/-- The local term at the prime `p` and the exponent `j + 1`. -/
noncomputable def d_t (p : Nat.Primes) (j : ℕ) (σ : ℂ) : ℂ :=
  ((logp p : ℝ) : ℂ) * Complex.exp (-(1 / 2 + σ) * (((((j : ℝ) + 1) * logp p : ℝ)) : ℂ))

theorem d_psum_term (q : PPIdx) (σ : ℂ) :
    ((weight q : ℝ) : ℂ) * Complex.exp (-σ * ((shift q : ℝ) : ℂ))
      = d_t q.1 (if q.2 then 1 else 0) σ := by
  obtain ⟨p, b⟩ := q
  have hs : shift (p, b) = (((if b then 1 else 0 : ℕ) : ℝ) + 1) * logp p := by
    cases b <;> norm_num [shift, ppow]
  unfold d_t weight
  rw [hs]
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem d_term_eq (p : Nat.Primes) (j : ℕ) (σ : ℂ) :
    LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (1 / 2 + σ)
      ((p : ℕ) ^ (j + 1)) = d_t p j σ := by
  have hp : (p : ℕ).Prime := p.property
  have hn : (p : ℕ) ^ (j + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [LSeries.term_of_ne_zero hn]
  have h1 : ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (j + 1)) = logp p := by
    rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero j),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    rfl
  have h2 : Complex.log (((p : ℕ) ^ (j + 1) : ℕ) : ℂ) = (((((j : ℝ) + 1) * logp p : ℝ)) : ℂ) := by
    rw [← Complex.natCast_log]
    congr 1
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    rfl
  have hn' : (((p : ℕ) ^ (j + 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero hn', h1, h2, div_eq_mul_inv, ← Complex.exp_neg]
  unfold d_t
  congr 2
  ring

theorem d_norm_t (p : Nat.Primes) (j : ℕ) (σ : ℂ) :
    ‖d_t p j σ‖ = logp p * Real.exp (-(1 / 2 + σ.re) * (((j : ℝ) + 1) * logp p)) := by
  unfold d_t
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (logp_pos p).le]
  congr 2
  simp

theorem d_norm_t_le (p : Nat.Primes) (j : ℕ) (σ : ℂ) (hσ : 0 ≤ σ.re) :
    ‖d_t p j σ‖ ≤ logp p := by
  rw [d_norm_t]
  have hL := logp_pos p
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h1 : Real.exp (-(1 / 2 + σ.re) * (((j : ℝ) + 1) * logp p)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (1 / 2 + σ.re) * (((j : ℝ) + 1) * logp p) := by positivity
    linarith
  nlinarith

/-- The majorant of the tail terms. -/
noncomputable def d_u (pj : Nat.Primes × ℕ) : ℝ :=
  (logp pj.1 * Real.exp (-(3 / 2) * logp pj.1)) * Real.exp (-(1 / 4)) ^ pj.2

theorem d_tail_le (p : Nat.Primes) (j : ℕ) (σ : ℂ) (hσ : 0 ≤ σ.re) :
    ‖d_t p (j + 2) σ‖ ≤ d_u (p, j) := by
  rw [d_norm_t]
  unfold d_u
  have hL := logp_pos p
  have hL2 := half_le_logp p
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hL.le
  rw [Real.exp_le_exp]
  push_cast
  nlinarith [mul_nonneg hj (sub_nonneg.mpr hL2), mul_nonneg hσ (mul_nonneg (by positivity : (0:ℝ) ≤ (j : ℝ) + 2 + 1) hL.le)]

theorem d_summable_u : Summable d_u := by
  have hf : Summable (fun p : Nat.Primes => logp p * Real.exp (-(3 / 2) * logp p)) := by
    have h54 : Summable (fun p : Nat.Primes => 4 * ((p : ℕ) : ℝ) ^ (-(5 / 4) : ℝ)) :=
      (Nat.Primes.summable_rpow.mpr (by norm_num)).mul_left 4
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) h54
    · have := logp_pos p
      positivity
    · have hL := logp_pos p
      have hpos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.property.pos
      rw [Real.rpow_def_of_pos hpos]
      have h1 : logp p / 4 + 1 ≤ Real.exp (logp p / 4) := Real.add_one_le_exp _
      have h2 : Real.exp (Real.log ((p : ℕ) : ℝ) * (-(5 / 4))) =
          Real.exp (logp p / 4) * Real.exp (-(3 / 2) * logp p) := by
        rw [← Real.exp_add]
        congr 1
        unfold logp
        ring
      rw [h2]
      have h3 : 0 < Real.exp (-(3 / 2) * logp p) := Real.exp_pos _
      nlinarith
  have hg : Summable (fun j : ℕ => Real.exp (-(1 / 4)) ^ j) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; norm_num)
  have hf0 : (0 : Nat.Primes → ℝ) ≤ fun p : Nat.Primes => logp p * Real.exp (-(3 / 2) * logp p) := by
    intro p
    have := logp_pos p
    exact mul_nonneg this.le (Real.exp_pos _).le
  have hg0 : (0 : ℕ → ℝ) ≤ fun j : ℕ => Real.exp (-(1 / 4)) ^ j := by
    intro j
    exact pow_nonneg (Real.exp_pos _).le j
  exact Summable.mul_of_nonneg hf hg hf0 hg0

theorem d_differentiable_t (p : Nat.Primes) (j : ℕ) : Differentiable ℂ (fun σ : ℂ => d_t p j σ) := by
  unfold d_t
  fun_prop

theorem d_zeta_sum (σ : ℂ) (hσ : 1 / 2 < σ.re) :
    Summable (fun pj : Nat.Primes × ℕ => d_t pj.1 pj.2 σ) ∧
      ∑' pj : Nat.Primes × ℕ, d_t pj.1 pj.2 σ
        = - deriv riemannZeta (1 / 2 + σ) / riemannZeta (1 / 2 + σ) := by
  have hs : 1 < (1 / 2 + σ).re := by
    simp only [Complex.add_re]
    norm_num
    linarith
  have hsum : Summable (LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
      (1 / 2 + σ)) := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have hfe : ∀ pj : Nat.Primes × ℕ,
      LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (1 / 2 + σ)
        ((Nat.Primes.prodNatEquiv pj : {n : ℕ // IsPrimePow n}) : ℕ) = d_t pj.1 pj.2 σ := by
    rintro ⟨p, j⟩
    exact d_term_eq p j σ
  have hsupp : Function.support
      (LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (1 / 2 + σ))
        ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn
    by_contra h
    apply hn
    have h0 : ArithmeticFunction.vonMangoldt n = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h
    simp [LSeries.term, h0]
  constructor
  · have h1 := hsum.comp_injective
      (Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective)
    refine h1.congr ?_
    intro pj
    exact hfe pj
  · rw [← hL]
    unfold LSeries
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    have h2 := Equiv.tsum_eq Nat.Primes.prodNatEquiv
      (fun x : {n : ℕ // IsPrimePow n} =>
        LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (1 / 2 + σ) (x : ℕ))
    refine Eq.trans ?_ h2
    exact tsum_congr (fun pj => (hfe pj).symm)

theorem d_split (F : Nat.Primes × ℕ → ℂ) (hF : Summable F) :
    ∑' pj, F pj = ∑' p : Nat.Primes, (F (p, 0) + F (p, 1))
      + ∑' pj : Nat.Primes × ℕ, F (pj.1, pj.2 + 2) := by
  have hF2 : Summable (fun pj : Nat.Primes × ℕ => F (pj.1, pj.2 + 2)) :=
    hF.comp_injective (fun a b h => by
      have h' := Prod.mk.inj h
      exact Prod.ext h'.1 (Nat.add_right_cancel h'.2))
  have h0 : Summable (fun p : Nat.Primes => F (p, 0)) :=
    hF.comp_injective (fun a b h => (Prod.mk.inj h).1)
  have h1 : Summable (fun p : Nat.Primes => F (p, 1)) :=
    hF.comp_injective (fun a b h => (Prod.mk.inj h).1)
  rw [hF.tsum_prod, hF2.tsum_prod, ← (h0.add h1).tsum_add hF2.prod]
  refine tsum_congr (fun p => ?_)
  have h3 := (hF.prod_factor p).sum_add_tsum_nat_add 2
  rw [← h3]
  simp [Finset.sum_range_succ]

theorem d_psum_split (S : Set Nat.Primes) (hS : Set.Finite {p : Nat.Primes | p ∉ S})
    (σ : ℂ) (hF : Summable (fun pj : Nat.Primes × ℕ => d_t pj.1 pj.2 σ)) :
    ∑' p : Nat.Primes, (d_t p 0 σ + d_t p 1 σ)
      = psum S σ + ∑ p ∈ hS.toFinset, (d_t p 0 σ + d_t p 1 σ) := by
  classical
  have hFb : Summable (fun q : PPIdx => d_t q.1 (if q.2 then 1 else 0) σ) :=
    hF.comp_injective (f := fun pj : Nat.Primes × ℕ => d_t pj.1 pj.2 σ)
      (i := fun q : PPIdx => (q.1, if q.2 then 1 else 0)) (fun a b h => by
      have h' := Prod.mk.inj h
      refine Prod.ext h'.1 ?_
      have h2 := h'.2
      revert h2
      cases a.2 <;> cases b.2 <;> simp)
  have hh' : Summable (fun q : PPIdx =>
      if q.1 ∈ S then 0 else d_t q.1 (if q.2 then 1 else 0) σ) := by
    refine summable_of_ne_finset_zero (s := hS.toFinset ×ˢ (Finset.univ : Finset Bool)) ?_
    intro q hq
    have hqS : q.1 ∈ S := by
      by_contra hc
      exact hq (by simp [hc])
    simp [hqS]
  have hh : Summable (fun q : PPIdx =>
      if q.1 ∈ S then d_t q.1 (if q.2 then 1 else 0) σ else 0) := by
    refine (hFb.sub hh').congr ?_
    intro q
    by_cases hq : q.1 ∈ S <;> simp [hq]
  have hps : psum S σ = ∑' q : PPIdx,
      if q.1 ∈ S then d_t q.1 (if q.2 then 1 else 0) σ else 0 := by
    unfold psum
    refine tsum_congr (fun q => ?_)
    by_cases hq : q.1 ∈ S
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hq), ite_eq_left_of_eq_true _ _ (eq_true hq)]
      exact d_psum_term q σ
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hq), ite_eq_right_of_eq_false _ _ (eq_false hq)]
  have hfin : ∑' q : PPIdx, (if q.1 ∈ S then 0 else d_t q.1 (if q.2 then 1 else 0) σ)
      = ∑ p ∈ hS.toFinset, (d_t p 0 σ + d_t p 1 σ) := by
    rw [tsum_eq_sum (s := hS.toFinset ×ˢ (Finset.univ : Finset Bool))]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hpS : p ∉ S := by simpa using hp
      rw [Fintype.sum_bool]
      simp only [hpS, ite_false, ite_true]
      exact add_comm _ _
    · intro q hq
      have hqS : q.1 ∈ S := by
        by_contra hc
        exact hq (by simp [hc])
      simp [hqS]
  have htot : ∑' q : PPIdx, d_t q.1 (if q.2 then 1 else 0) σ
      = ∑' p : Nat.Primes, (d_t p 0 σ + d_t p 1 σ) := by
    rw [hFb.tsum_prod]
    refine tsum_congr (fun p => ?_)
    rw [tsum_bool]
    simp
  rw [hps, ← hfin, ← hh.tsum_add hh', ← htot]
  refine tsum_congr (fun q => ?_)
  by_cases hq : q.1 ∈ S <;> simp [hq]

theorem psum_decomp (S : Set Nat.Primes) (hS : Set.Finite {p : Nat.Primes | p ∉ S}) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R {σ : ℂ | 0 < σ.re} ∧
      (∃ B : ℝ, ∀ σ : ℝ, 0 < σ → ‖R (σ : ℂ)‖ ≤ B) ∧
      ∀ σ : ℂ, 1 / 2 < σ.re →
        psum S σ = - deriv riemannZeta (1 / 2 + σ) / riemannZeta (1 / 2 + σ) - R σ := by
  refine ⟨fun σ => (∑' pj : Nat.Primes × ℕ, d_t pj.1 (pj.2 + 2) σ)
      + ∑ p ∈ hS.toFinset, (d_t p 0 σ + d_t p 1 σ), ?_, ?_, ?_⟩
  · refine DifferentiableOn.add ?_ ?_
    · refine Complex.differentiableOn_tsum_of_summable_norm d_summable_u
        (fun pj => (d_differentiable_t pj.1 (pj.2 + 2)).differentiableOn)
        (isOpen_lt continuous_const Complex.continuous_re) ?_
      intro pj w hw
      exact d_tail_le pj.1 pj.2 w (le_of_lt hw)
    · refine Differentiable.differentiableOn ?_
      refine Differentiable.fun_sum (fun p _ => ?_)
      exact (d_differentiable_t p 0).add (d_differentiable_t p 1)
  · refine ⟨(∑' pj : Nat.Primes × ℕ, d_u pj) + ∑ p ∈ hS.toFinset, (logp p + logp p), ?_⟩
    intro σ hσ
    have hre : (0 : ℝ) ≤ ((σ : ℂ)).re := by
      rw [Complex.ofReal_re]
      exact hσ.le
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact tsum_of_norm_bounded d_summable_u.hasSum
        (fun pj => d_tail_le pj.1 pj.2 (σ : ℂ) hre)
    · refine norm_sum_le_of_le _ (fun p _ => ?_)
      exact (norm_add_le _ _).trans
        (add_le_add (d_norm_t_le p 0 (σ : ℂ) hre) (d_norm_t_le p 1 (σ : ℂ) hre))
  · intro σ hσ
    obtain ⟨hF, hz⟩ := d_zeta_sum σ hσ
    have h1 := d_split (fun pj : Nat.Primes × ℕ => d_t pj.1 pj.2 σ) hF
    have h2 := d_psum_split S hS σ hF
    rw [← hz, h1]
    simp only []
    rw [h2]
    ring

/-! Assembly. -/

/-- The factor that links `eta` and the zeta function, in the shifted variable. -/
noncomputable def gfun (σ : ℂ) : ℂ := 1 - (2 : ℂ) ^ (1 / 2 - σ)

theorem lapC_ofReal (f : ℝ → ℝ) (σ : ℝ) : lapC f (σ : ℂ) = ((lap f σ : ℝ) : ℂ) := by
  unfold lapC lap
  rw [← integral_complex_ofReal]
  congr 1
  funext x
  push_cast
  rfl

theorem gfun_ne_zero (σ : ℝ) (h : σ < 1 / 2) : gfun (σ : ℂ) ≠ 0 := by
  unfold gfun
  have h1 : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 - σ) := Real.one_lt_rpow (by norm_num) (by linarith)
  have h2 : ((2 : ℂ)) ^ ((1 : ℂ) / 2 - (σ : ℂ)) = (((2 : ℝ) ^ (1 / 2 - σ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    rfl
  rw [h2]
  intro h3
  have h4 : ((1 - (2 : ℝ) ^ (1 / 2 - σ) : ℝ) : ℂ) = 0 := by
    push_cast
    exact h3
  have h5 := Complex.ofReal_eq_zero.mp h4
  linarith

theorem halfplane_open : IsOpen {s : ℂ | 0 < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem eta_diffAt (σ : ℂ) (h : 0 < σ.re) : DifferentiableAt ℂ (fun z : ℂ => eta (1 / 2 + z)) σ := by
  have h1 : DifferentiableAt ℂ eta (1 / 2 + σ) :=
    eta_differentiableOn.differentiableAt (halfplane_open.mem_nhds (by
      show 0 < (1 / 2 + σ).re
      simp
      linarith))
  have h2 : DifferentiableAt ℂ (fun z : ℂ => 1 / 2 + z) σ :=
    (differentiableAt_const _).add differentiableAt_id
  exact DifferentiableAt.comp σ h1 h2

theorem deta_diffAt (σ : ℂ) (h : 0 < σ.re) :
    DifferentiableAt ℂ (fun z : ℂ => deriv eta (1 / 2 + z)) σ := by
  have h1 : DifferentiableAt ℂ (deriv eta) (1 / 2 + σ) :=
    (eta_differentiableOn.deriv halfplane_open).differentiableAt (halfplane_open.mem_nhds (by
      show 0 < (1 / 2 + σ).re
      simp
      linarith))
  have h2 : DifferentiableAt ℂ (fun z : ℂ => 1 / 2 + z) σ :=
    (differentiableAt_const _).add differentiableAt_id
  exact DifferentiableAt.comp σ h1 h2

theorem pow_diffAt (σ : ℂ) : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ (1 / 2 - z)) σ :=
  ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl two_ne_zero)

theorem gfun_diffAt (σ : ℂ) : DifferentiableAt ℂ gfun σ :=
  (differentiableAt_const _).sub (pow_diffAt σ)

/-- The logarithmic derivative identity on the half plane of absolute convergence. -/
theorem logderiv_id (σ : ℂ) (h : 1 / 2 < σ.re) :
    eta (1 / 2 + σ) * gfun σ * (- deriv riemannZeta (1 / 2 + σ) / riemannZeta (1 / 2 + σ))
      = - deriv eta (1 / 2 + σ) * gfun σ
        + eta (1 / 2 + σ) * ((2 : ℂ) ^ (1 / 2 - σ) * Complex.log 2) := by
  set s : ℂ := 1 / 2 + σ with hs
  have hs1 : 1 < s.re := by
    rw [hs]
    simp
    linarith
  have hsne : s ≠ 1 := by
    intro h0
    rw [h0] at hs1
    simp at hs1
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs1
  have e1 : (1 : ℂ) - s = 1 / 2 - σ := by
    rw [hs]
    ring
  have h1 : eta s = gfun σ * riemannZeta s := by
    rw [eta_eq s hs1, e1]
    rfl
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : eta =ᶠ[nhds s] fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z := by
    filter_upwards [hopen.mem_nhds hs1] with z hz1
    exact eta_eq z hz1
  have hd0 : HasDerivAt (fun z : ℂ => 1 - z) (0 - 1) s :=
    (hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)
  have hd1 : HasDerivAt (fun z : ℂ => (2 : ℂ) ^ (1 - z)) ((2 : ℂ) ^ (1 - s) * Complex.log 2 * (0 - 1)) s :=
    hd0.const_cpow (Or.inl two_ne_zero)
  have hd2 : HasDerivAt (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z))
      (0 - (2 : ℂ) ^ (1 - s) * Complex.log 2 * (0 - 1)) s :=
    (hasDerivAt_const s (1 : ℂ)).sub hd1
  have hd3 := hd2.mul (differentiableAt_riemannZeta hsne).hasDerivAt
  have h2 : deriv eta s = (0 - (2 : ℂ) ^ (1 - s) * Complex.log 2 * (0 - 1)) * riemannZeta s
      + (1 - (2 : ℂ) ^ (1 - s)) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    exact hd3.deriv
  rw [e1] at h2
  have h3 : (1 : ℂ) - (2 : ℂ) ^ (1 / 2 - σ) = gfun σ := rfl
  rw [h3] at h2
  rw [h1, h2]
  field_simp
  ring

theorem alg1 (a b e g L T r m e' g' lam : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hL : e * g * lam = - e' * g + e * g')
    (hZt : L = T * (lam - r) - m * (1 / a + 1 / b)) :
    a * (e * g) * (L + T * r) + m * (e * g) * (1 + a / b) = a * T * (- e' * g + e * g') := by
  rw [← hL, hZt]
  field_simp
  ring

theorem alg2 (a b e g L T r m e' g' : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (he : e ≠ 0) (hg : g ≠ 0)
    (hk : a * (e * g) * (L + T * r) + m * (e * g) * (1 + a / b) = a * T * (- e' * g + e * g')) :
    L = T * (- e' / e + g' / g) - T * r - m * (1 / a + 1 / b) := by
  have hc : a * (e * g) ≠ 0 := mul_ne_zero ha (mul_ne_zero he hg)
  have h1 : a * (e * g) * (L + T * r + m * (1 / a + 1 / b))
      = a * (e * g) * (T * (- e' / e + g' / g)) := by
    have l1 : a * (e * g) * (L + T * r + m * (1 / a + 1 / b))
        = a * (e * g) * (L + T * r) + m * (e * g) * (1 + a / b) := by
      field_simp
    have l2 : a * (e * g) * (T * (- e' / e + g' / g)) = a * T * (- e' * g + e * g') := by
      field_simp
    rw [l1, l2]
    exact hk
  have h2 := mul_left_cancel₀ hc h1
  rw [← h2]
  ring

/-- The cleared identity, valid on the whole right half plane. -/
theorem key (S : Set Nat.Primes) (R : ℂ → ℂ) (C : ℝ) (n : ℕ)
    (hpoly : ∀ x : ℝ, 0 ≤ x → |Z S x| ≤ C * (1 + x) ^ n)
    (hRd : DifferentiableOn ℂ R {σ : ℂ | 0 < σ.re})
    (hR : ∀ σ : ℂ, 1 / 2 < σ.re →
      psum S σ = - deriv riemannZeta (1 / 2 + σ) / riemannZeta (1 / 2 + σ) - R σ) :
    ∀ σ : ℂ, 0 < σ.re →
      (σ - 1 / 2) * (eta (1 / 2 + σ) * gfun σ) * (lapC (Z S) σ + Tc σ * R σ)
        + ((tentMoment : ℝ) : ℂ) * (eta (1 / 2 + σ) * gfun σ) * (1 + (σ - 1 / 2) / (σ + 1 / 2))
      = (σ - 1 / 2) * Tc σ * (- deriv eta (1 / 2 + σ) * gfun σ
          + eta (1 / 2 + σ) * ((2 : ℂ) ^ (1 / 2 - σ) * Complex.log 2)) := by
  have hLd := lapC_differentiableOn (Z S) (Z_measurable S) C n hpoly
  have hf : DifferentiableOn ℂ (fun σ : ℂ =>
      (σ - 1 / 2) * (eta (1 / 2 + σ) * gfun σ) * (lapC (Z S) σ + Tc σ * R σ)
        + ((tentMoment : ℝ) : ℂ) * (eta (1 / 2 + σ) * gfun σ) * (1 + (σ - 1 / 2) / (σ + 1 / 2)))
      {σ : ℂ | 0 < σ.re} := by
    intro σ hσ
    have hσ' : 0 < σ.re := hσ
    have hne : σ ≠ 0 := by
      intro h0
      rw [h0] at hσ'
      simp at hσ'
    have hne2 : σ + 1 / 2 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have a1 : DifferentiableAt ℂ (fun z : ℂ => z - 1 / 2) σ :=
      differentiableAt_id.sub (differentiableAt_const _)
    have a2 : DifferentiableAt ℂ (fun z : ℂ => z + 1 / 2) σ :=
      differentiableAt_id.add (differentiableAt_const _)
    have a3 := eta_diffAt σ hσ'
    have a4 := gfun_diffAt σ
    have a5 : DifferentiableAt ℂ (lapC (Z S)) σ := hLd.differentiableAt (halfplane_open.mem_nhds hσ')
    have a6 := Tc_differentiableAt σ hne
    have a7 : DifferentiableAt ℂ R σ := hRd.differentiableAt (halfplane_open.mem_nhds hσ')
    have a8 : DifferentiableAt ℂ (fun _ : ℂ => ((tentMoment : ℝ) : ℂ)) σ := differentiableAt_const _
    have a9 : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) σ := differentiableAt_const _
    exact (((a1.mul (a3.mul a4)).mul (a5.add (a6.mul a7))).add
      ((a8.mul (a3.mul a4)).mul (a9.add (a1.div a2 hne2)))).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun σ : ℂ =>
      (σ - 1 / 2) * Tc σ * (- deriv eta (1 / 2 + σ) * gfun σ
          + eta (1 / 2 + σ) * ((2 : ℂ) ^ (1 / 2 - σ) * Complex.log 2)))
      {σ : ℂ | 0 < σ.re} := by
    intro σ hσ
    have hσ' : 0 < σ.re := hσ
    have hne : σ ≠ 0 := by
      intro h0
      rw [h0] at hσ'
      simp at hσ'
    have a1 : DifferentiableAt ℂ (fun z : ℂ => z - 1 / 2) σ :=
      differentiableAt_id.sub (differentiableAt_const _)
    have a3 := eta_diffAt σ hσ'
    have a3' := deta_diffAt σ hσ'
    have a4 := gfun_diffAt σ
    have a6 := Tc_differentiableAt σ hne
    have a10 : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ (1 / 2 - z) * Complex.log 2) σ :=
      (pow_diffAt σ).mul (differentiableAt_const _)
    exact ((a1.mul a6).mul ((a3'.neg.mul a4).add (a3.mul a10))).differentiableWithinAt
  have hconn : IsPreconnected {σ : ℂ | 0 < σ.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h1mem : (1 : ℂ) ∈ {σ : ℂ | 0 < σ.re} := by
    show 0 < (1 : ℂ).re
    simp
  have hopen2 : IsOpen {z : ℂ | 1 / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : (fun σ : ℂ =>
      (σ - 1 / 2) * (eta (1 / 2 + σ) * gfun σ) * (lapC (Z S) σ + Tc σ * R σ)
        + ((tentMoment : ℝ) : ℂ) * (eta (1 / 2 + σ) * gfun σ) * (1 + (σ - 1 / 2) / (σ + 1 / 2)))
      =ᶠ[nhds (1 : ℂ)] (fun σ : ℂ =>
      (σ - 1 / 2) * Tc σ * (- deriv eta (1 / 2 + σ) * gfun σ
          + eta (1 / 2 + σ) * ((2 : ℂ) ^ (1 / 2 - σ) * Complex.log 2))) := by
    have hm : (1 : ℂ) ∈ {z : ℂ | 1 / 2 < z.re} := by
      show 1 / 2 < (1 : ℂ).re
      norm_num
    filter_upwards [hopen2.mem_nhds hm] with σ hσ
    have hσ' : 1 / 2 < σ.re := hσ
    have hne1 : σ - 1 / 2 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hne2 : σ + 1 / 2 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hL := logderiv_id σ hσ'
    exact alg1 _ _ _ _ _ _ _ _ _ _ _ hne1 hne2 hL (by rw [Z_transform S σ hσ', hR σ hσ'])
  have hEq := (hf.analyticOnNhd halfplane_open).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd halfplane_open) hconn h1mem hev
  intro σ hσ
  exact hEq hσ

theorem main (S : Set Nat.Primes) (hS : Set.Finite {p : Nat.Primes | p ∉ S}) (hZ : polyBound (Z S)) :
    ∃ C : ℝ, 0 < C ∧
      Filter.Eventually (fun σ : ℝ => |lap (Z S) σ| ≤ C) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
  obtain ⟨C0, n, _, hpoly⟩ := hZ
  obtain ⟨R, hRd, ⟨B, hB⟩, hR⟩ := psum_decomp S hS
  have hkey := key S R C0 n hpoly hRd hR
  have hΨ : ContinuousAt (fun σ : ℂ => - deriv eta (1 / 2 + σ) / eta (1 / 2 + σ)
      + (2 : ℂ) ^ (1 / 2 - σ) * Complex.log 2 / gfun σ) 0 := by
    have h0 : (0 : ℝ) < (0 : ℂ).re + 1 := by simp
    have hpos : (0 : ℝ) < ((1 : ℂ) / 2 + 0).re := by simp
    have e0 : eta (1 / 2 + 0) ≠ 0 := by
      have := eta_ne_zero (1 / 2) (by norm_num)
      have e : (((1 / 2 : ℝ)) : ℂ) = 1 / 2 + 0 := by
        push_cast
        ring
      rw [e] at this
      exact this
    have g0 : gfun 0 ≠ 0 := by
      have := gfun_ne_zero 0 (by norm_num)
      simpa using this
    have c1 : ContinuousAt (fun z : ℂ => eta (1 / 2 + z)) 0 := by
      have h1 : DifferentiableAt ℂ eta (1 / 2 + 0) :=
        eta_differentiableOn.differentiableAt (halfplane_open.mem_nhds hpos)
      have h2 : DifferentiableAt ℂ (fun z : ℂ => 1 / 2 + z) 0 :=
        (differentiableAt_const _).add differentiableAt_id
      exact (DifferentiableAt.comp (0 : ℂ) h1 h2).continuousAt
    have c2 : ContinuousAt (fun z : ℂ => deriv eta (1 / 2 + z)) 0 := by
      have h1 : DifferentiableAt ℂ (deriv eta) (1 / 2 + 0) :=
        (eta_differentiableOn.deriv halfplane_open).differentiableAt (halfplane_open.mem_nhds hpos)
      have h2 : DifferentiableAt ℂ (fun z : ℂ => 1 / 2 + z) 0 :=
        (differentiableAt_const _).add differentiableAt_id
      exact (DifferentiableAt.comp (0 : ℂ) h1 h2).continuousAt
    have c3 : ContinuousAt (fun z : ℂ => (2 : ℂ) ^ (1 / 2 - z) * Complex.log 2) 0 :=
      ((pow_diffAt 0).mul (differentiableAt_const _)).continuousAt
    have c4 : ContinuousAt gfun 0 := (gfun_diffAt 0).continuousAt
    exact (c2.neg.div c1 e0).add (c3.div c4 g0)
  have hev : ∀ᶠ σ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ‖(fun σ : ℂ => - deriv eta (1 / 2 + σ) / eta (1 / 2 + σ)
        + (2 : ℂ) ^ (1 / 2 - σ) * Complex.log 2 / gfun σ) (σ : ℂ)‖
      < ‖(fun σ : ℂ => - deriv eta (1 / 2 + σ) / eta (1 / 2 + σ)
        + (2 : ℂ) ^ (1 / 2 - σ) * Complex.log 2 / gfun σ) 0‖ + 1 := by
    have h1 := hΨ.norm.eventually (Iio_mem_nhds (lt_add_one _))
    have h2 : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (nhds (0 : ℝ)) (nhds (0 : ℂ)) := by
      have := Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))
      simpa [ContinuousAt] using this
    exact (h2.eventually h1).filter_mono nhdsWithin_le_nhds
  set M : ℝ := ‖(fun σ : ℂ => - deriv eta (1 / 2 + σ) / eta (1 / 2 + σ)
        + (2 : ℂ) ^ (1 / 2 - σ) * Complex.log 2 / gfun σ) 0‖ with hM
  refine ⟨(M + 1) + |B| + 6 * |tentMoment| + 1, by positivity, ?_⟩
  filter_upwards [hev, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with σ hσΨ hσ
  obtain ⟨hσ0, hσ1⟩ := hσ
  have hk := hkey (σ : ℂ) (by simpa using hσ0)
  have he : eta (1 / 2 + (σ : ℂ)) ≠ 0 := by
    have := eta_ne_zero (1 / 2 + σ) (by linarith)
    have e : (((1 / 2 + σ : ℝ)) : ℂ) = 1 / 2 + (σ : ℂ) := by
      push_cast
      ring
    rw [e] at this
    exact this
  have hg := gfun_ne_zero σ (by linarith)
  have ha : (σ : ℂ) - 1 / 2 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hb : (σ : ℂ) + 1 / 2 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hT : ‖Tc (σ : ℂ)‖ ≤ 1 := Tc_bound σ hσ0 (by linarith)
  have hRb : ‖R (σ : ℂ)‖ ≤ |B| := (hB σ hσ0).trans (le_abs_self B)
  have hia : ‖(1 : ℂ) / ((σ : ℂ) - 1 / 2)‖ ≤ 4 := by
    have e : (σ : ℂ) - 1 / 2 = ((σ - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs]
    have h4 : (1 : ℝ) / 4 ≤ |σ - 1 / 2| := by
      rw [abs_of_neg (by linarith)]
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hib : ‖(1 : ℂ) / ((σ : ℂ) + 1 / 2)‖ ≤ 2 := by
    have e : (σ : ℂ) + 1 / 2 = ((σ + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs]
    have h4 : (1 : ℝ) / 2 ≤ |σ + 1 / 2| := by
      rw [abs_of_pos (by linarith)]
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hm : ‖((tentMoment : ℝ) : ℂ)‖ = |tentMoment| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hlap : lapC (Z S) (σ : ℂ)
      = Tc (σ : ℂ) * (- deriv eta (1 / 2 + (σ : ℂ)) / eta (1 / 2 + (σ : ℂ))
        + (2 : ℂ) ^ (1 / 2 - (σ : ℂ)) * Complex.log 2 / gfun (σ : ℂ))
        - Tc (σ : ℂ) * R (σ : ℂ)
        - ((tentMoment : ℝ) : ℂ) * (1 / ((σ : ℂ) - 1 / 2) + 1 / ((σ : ℂ) + 1 / 2)) :=
    alg2 _ _ _ _ _ _ _ _ _ _ ha hb he hg hk
  have hnorm : ‖lapC (Z S) (σ : ℂ)‖ ≤ (M + 1) + |B| + 6 * |tentMoment| := by
    rw [hlap]
    have t1 : ‖Tc (σ : ℂ) * (- deriv eta (1 / 2 + (σ : ℂ)) / eta (1 / 2 + (σ : ℂ))
        + (2 : ℂ) ^ (1 / 2 - (σ : ℂ)) * Complex.log 2 / gfun (σ : ℂ))‖ ≤ M + 1 := by
      rw [norm_mul]
      have hΨ' : ‖- deriv eta (1 / 2 + (σ : ℂ)) / eta (1 / 2 + (σ : ℂ))
        + (2 : ℂ) ^ (1 / 2 - (σ : ℂ)) * Complex.log 2 / gfun (σ : ℂ)‖ ≤ M + 1 := le_of_lt hσΨ
      calc ‖Tc (σ : ℂ)‖ * ‖- deriv eta (1 / 2 + (σ : ℂ)) / eta (1 / 2 + (σ : ℂ))
            + (2 : ℂ) ^ (1 / 2 - (σ : ℂ)) * Complex.log 2 / gfun (σ : ℂ)‖
          ≤ 1 * (M + 1) := mul_le_mul hT hΨ' (norm_nonneg _) (by norm_num)
        _ = M + 1 := one_mul _
    have t2 : ‖Tc (σ : ℂ) * R (σ : ℂ)‖ ≤ |B| := by
      rw [norm_mul]
      calc ‖Tc (σ : ℂ)‖ * ‖R (σ : ℂ)‖ ≤ 1 * |B| := mul_le_mul hT hRb (norm_nonneg _) (by norm_num)
        _ = |B| := one_mul _
    have t3 : ‖((tentMoment : ℝ) : ℂ) * (1 / ((σ : ℂ) - 1 / 2) + 1 / ((σ : ℂ) + 1 / 2))‖
        ≤ 6 * |tentMoment| := by
      rw [norm_mul, hm]
      have := norm_add_le ((1 : ℂ) / ((σ : ℂ) - 1 / 2)) (1 / ((σ : ℂ) + 1 / 2))
      nlinarith [abs_nonneg tentMoment]
    calc _ ≤ ‖Tc (σ : ℂ) * (- deriv eta (1 / 2 + (σ : ℂ)) / eta (1 / 2 + (σ : ℂ))
        + (2 : ℂ) ^ (1 / 2 - (σ : ℂ)) * Complex.log 2 / gfun (σ : ℂ)) - Tc (σ : ℂ) * R (σ : ℂ)‖
          + ‖((tentMoment : ℝ) : ℂ) * (1 / ((σ : ℂ) - 1 / 2) + 1 / ((σ : ℂ) + 1 / 2))‖ := norm_sub_le _ _
      _ ≤ (‖Tc (σ : ℂ) * (- deriv eta (1 / 2 + (σ : ℂ)) / eta (1 / 2 + (σ : ℂ))
        + (2 : ℂ) ^ (1 / 2 - (σ : ℂ)) * Complex.log 2 / gfun (σ : ℂ))‖ + ‖Tc (σ : ℂ) * R (σ : ℂ)‖)
          + ‖((tentMoment : ℝ) : ℂ) * (1 / ((σ : ℂ) - 1 / 2) + 1 / ((σ : ℂ) + 1 / 2))‖ := by
        gcongr
        exact norm_sub_le _ _
      _ ≤ (M + 1) + |B| + 6 * |tentMoment| := by linarith
  have hfin : |lap (Z S) σ| = ‖lapC (Z S) (σ : ℂ)‖ := by
    rw [lapC_ofReal, Complex.norm_real, Real.norm_eq_abs]
  rw [hfin]
  linarith

end LapZAux

theorem Conjectures.Bsd.ClosureHwKernelLapZ : (∀ S : Set Nat.Primes, Set.Finite {p : Nat.Primes | p ∉ S} → Conjectures.Bsd.SeedTests.Window.polyBound (Conjectures.Bsd.SeedTests.Window.Z S) → ∃ C : ℝ, 0 < C ∧ Filter.Eventually (fun σ : ℝ => |Conjectures.Bsd.SeedTests.Window.lap (Conjectures.Bsd.SeedTests.Window.Z S) σ| ≤ C) (nhdsWithin (0 : ℝ) (Set.Ioi 0))) := by
  intro S hS hZ
  exact LapZAux.main S hS hZ

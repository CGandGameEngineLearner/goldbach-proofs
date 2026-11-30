import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open MeasureTheory Finset Complex
open scoped BigOperators Interval

namespace Goldbach.LinnikFiveTransfer4D

noncomputable section

/-- 4-branch change-of-variables identity for the quadrupling map t -> 4*t mod 1. -/
theorem quarters (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t) =
      (1 / 4 : ℝ) *
        (∫ t in (0 : ℝ)..1,
          f ((1 / 4 : ℝ) * t) + f ((1 / 4 : ℝ) * t + 1 / 4) +
          f ((1 / 4 : ℝ) * t + 1 / 2) + f ((1 / 4 : ℝ) * t + 3 / 4)) := by
  have hne : (1 / 4 : ℝ) ≠ 0 := by norm_num
  have h0 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f hne
  have h1 := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) f hne (1 / 4 : ℝ)
  have h2 := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) f hne (1 / 2 : ℝ)
  have h3 := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) f hne (3 / 4 : ℝ)
  have i0 : IntervalIntegrable (fun t => f ((1 / 4 : ℝ) * t)) volume 0 1 :=
    (hf.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have i1 : IntervalIntegrable (fun t => f ((1 / 4 : ℝ) * t + 1 / 4)) volume 0 1 :=
    (hf.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun t => f ((1 / 4 : ℝ) * t + 1 / 2)) volume 0 1 :=
    (hf.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable 0 1
  have i3 : IntervalIntegrable (fun t => f ((1 / 4 : ℝ) * t + 3 / 4)) volume 0 1 :=
    (hf.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add ((i0.add i1).add i2) i3,
    intervalIntegral.integral_add (i0.add i1) i2,
    intervalIntegral.integral_add i0 i1,
    h0, h1, h2, h3]
  norm_num
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (0 : ℝ) (1 / 4)) (hf.intervalIntegrable (1 / 4) (1 / 2))
  have hb := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (0 : ℝ) (1 / 2)) (hf.intervalIntegrable (1 / 2) (3 / 4))
  have hc := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (0 : ℝ) (3 / 4)) (hf.intervalIntegrable (3 / 4) 1)
  linarith

/-- Orbit sum along the quadrupling map T_4(t) = 4*t mod 1. -/
def quadOrbit (V : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | m + 1 => fun t => V t + quadOrbit V m (4 * t)

lemma quadOrbit_cont {V : ℝ → ℝ} (hV : Continuous V) (m : ℕ) : Continuous (quadOrbit V m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih => exact hV.add (ih.comp (continuous_const.mul continuous_id))

lemma quadOrbit_periodic {V : ℝ → ℝ} (hper : ∀ t, V (t + 1) = V t) (m : ℕ) (t : ℝ) :
    quadOrbit V m (t + 1) = quadOrbit V m t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    have h4 : quadOrbit V m (4 * t + 4) = quadOrbit V m (4 * t) := by
      have h1 := ih (4 * t + 3)
      have h2 := ih (4 * t + 2)
      have h3 := ih (4 * t + 1)
      have h0 := ih (4 * t)
      have e1 : 4 * t + 4 = (4 * t + 3) + 1 := by ring
      have e2 : 4 * t + 3 = (4 * t + 2) + 1 := by ring
      have e3 : 4 * t + 2 = (4 * t + 1) + 1 := by ring
      rw [e1, h1, e2, h2, e3, h3, h0]
    simp only [quadOrbit, hper]
    rw [show 4 * (t + 1) = 4 * t + 4 by ring, h4]

/-- 4-branch Ruelle transfer operator (L_V^(4) h)(t) = (1/4) sum_{k=0}^3 exp(V((t+k)/4)) h((t+k)/4). -/
def transfer4 (V h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) *
    (Real.exp (V ((1 / 4 : ℝ) * t)) * h ((1 / 4 : ℝ) * t) +
     Real.exp (V ((1 / 4 : ℝ) * t + 1 / 4)) * h ((1 / 4 : ℝ) * t + 1 / 4) +
     Real.exp (V ((1 / 4 : ℝ) * t + 1 / 2)) * h ((1 / 4 : ℝ) * t + 1 / 2) +
     Real.exp (V ((1 / 4 : ℝ) * t + 3 / 4)) * h ((1 / 4 : ℝ) * t + 3 / 4))

/-- Exact inductive exponential-moment bound from a 4-branch Ruelle sub-eigenfunction. -/
theorem transfer4_weighted_moment
    {V h : ℝ → ℝ} {U : ℝ}
    (hV : Continuous V) (hVper : ∀ t, V (t + 1) = V t)
    (hh : Continuous h) (_hhpos : ∀ t, 0 < h t)
    (heig : ∀ t, transfer4 V h t ≤ Real.exp U * h t) (m : ℕ) :
    (∫ t in (0 : ℝ)..1, Real.exp (quadOrbit V m t) * h t) ≤
      Real.exp ((m : ℝ) * U) * (∫ t in (0 : ℝ)..1, h t) := by
  induction m with
  | zero =>
    simp [quadOrbit]
  | succ m ih =>
    let f : ℝ → ℝ := fun t => Real.exp (quadOrbit V (m + 1) t) * h t
    have hf : Continuous f :=
      (Real.continuous_exp.comp (quadOrbit_cont hV (m + 1))).mul hh
    have hq := quarters f hf
    have hpt : ∀ t : ℝ,
        (1 / 4 : ℝ) * (f ((1 / 4 : ℝ) * t) + f ((1 / 4 : ℝ) * t + 1 / 4) +
          f ((1 / 4 : ℝ) * t + 1 / 2) + f ((1 / 4 : ℝ) * t + 3 / 4)) ≤
          Real.exp U * (Real.exp (quadOrbit V m t) * h t) := by
      intro t
      have p0 : quadOrbit V m (4 * ((1 / 4 : ℝ) * t)) = quadOrbit V m t := by
        rw [show 4 * ((1 / 4 : ℝ) * t) = t by ring]
      have p1 : quadOrbit V m (4 * ((1 / 4 : ℝ) * t + 1 / 4)) = quadOrbit V m t := by
        rw [show 4 * ((1 / 4 : ℝ) * t + 1 / 4) = t + 1 by ring, quadOrbit_periodic hVper]
      have p2 : quadOrbit V m (4 * ((1 / 4 : ℝ) * t + 1 / 2)) = quadOrbit V m t := by
        rw [show 4 * ((1 / 4 : ℝ) * t + 1 / 2) = (t + 1) + 1 by ring,
          quadOrbit_periodic hVper, quadOrbit_periodic hVper]
      have p3 : quadOrbit V m (4 * ((1 / 4 : ℝ) * t + 3 / 4)) = quadOrbit V m t := by
        rw [show 4 * ((1 / 4 : ℝ) * t + 3 / 4) = ((t + 1) + 1) + 1 by ring,
          quadOrbit_periodic hVper, quadOrbit_periodic hVper, quadOrbit_periodic hVper]
      have hfactor :
          (1 / 4 : ℝ) * (f ((1 / 4 : ℝ) * t) + f ((1 / 4 : ℝ) * t + 1 / 4) +
            f ((1 / 4 : ℝ) * t + 1 / 2) + f ((1 / 4 : ℝ) * t + 3 / 4)) =
          Real.exp (quadOrbit V m t) * transfer4 V h t := by
        dsimp [f, quadOrbit, transfer4]
        rw [p0, p1, p2, p3, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
        ring
      rw [hfactor]
      have hle := mul_le_mul_of_nonneg_left (heig t) (Real.exp_pos (quadOrbit V m t)).le
      linarith
    have hint_l : IntervalIntegrable
        (fun t => (1 / 4 : ℝ) * (f ((1 / 4 : ℝ) * t) + f ((1 / 4 : ℝ) * t + 1 / 4) +
          f ((1 / 4 : ℝ) * t + 1 / 2) + f ((1 / 4 : ℝ) * t + 3 / 4))) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hint_r : IntervalIntegrable
        (fun t => Real.exp U * (Real.exp (quadOrbit V m t) * h t)) volume 0 1 :=
      (Continuous.intervalIntegrable
        (continuous_const.mul ((Real.continuous_exp.comp (quadOrbit_cont hV m)).mul hh)) 0 1)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1)
      (by norm_num) hint_l hint_r (fun t _ => hpt t)
    rw [intervalIntegral.integral_const_mul] at hmono
    rw [intervalIntegral.integral_const_mul] at hmono
    have hstep : (∫ t in (0 : ℝ)..1, f t) ≤
        Real.exp U * (∫ t in (0 : ℝ)..1, Real.exp (quadOrbit V m t) * h t) := by
      linarith [hq, hmono]
    have hmul := mul_le_mul_of_nonneg_left ih (Real.exp_pos U).le
    have hexp : Real.exp U * Real.exp ((m : ℝ) * U) = Real.exp (((m + 1 : ℕ) : ℝ) * U) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    calc
      (∫ t in (0 : ℝ)..1, f t)
        ≤ Real.exp U * (Real.exp ((m : ℝ) * U) * ∫ t in (0 : ℝ)..1, h t) := hstep.trans hmul
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * U) * ∫ t in (0 : ℝ)..1, h t := by
        rw [← mul_assoc, hexp]

/-- Unweighted exponential moment bound from a positive bounded Ruelle sub-eigenfunction. -/
theorem transfer4_exp_moment
    {V h : ℝ → ℝ} {U hmin hmax : ℝ}
    (hV : Continuous V) (hVper : ∀ t, V (t + 1) = V t)
    (hh : Continuous h) (hmin_pos : 0 < hmin)
    (hbounds : ∀ t, hmin ≤ h t ∧ h t ≤ hmax)
    (heig : ∀ t, transfer4 V h t ≤ Real.exp U * h t) (m : ℕ) :
    (∫ t in (0 : ℝ)..1, Real.exp (quadOrbit V m t)) ≤
      (hmax / hmin) * Real.exp ((m : ℝ) * U) := by
  have hhpos : ∀ t, 0 < h t := fun t => lt_of_lt_of_le hmin_pos (hbounds t).1
  have hwm := transfer4_weighted_moment hV hVper hh hhpos heig m
  have hlow : hmin * (∫ t in (0 : ℝ)..1, Real.exp (quadOrbit V m t)) ≤
      ∫ t in (0 : ℝ)..1, Real.exp (quadOrbit V m t) * h t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (continuous_const.mul (Real.continuous_exp.comp (quadOrbit_cont hV m))) 0 1)
      (Continuous.intervalIntegrable ((Real.continuous_exp.comp (quadOrbit_cont hV m)).mul hh) 0 1)
      fun t _ => ?_
    have := mul_le_mul_of_nonneg_left (hbounds t).1 (Real.exp_pos (quadOrbit V m t)).le
    linarith
  have hup : (∫ t in (0 : ℝ)..1, h t) ≤ hmax := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1)
      (by norm_num) (hh.intervalIntegrable 0 1) (intervalIntegrable_const)
      fun t _ => (hbounds t).2
    simpa using h1
  have hcomb : hmin * (∫ t in (0 : ℝ)..1, Real.exp (quadOrbit V m t)) ≤
      Real.exp ((m : ℝ) * U) * hmax :=
    hlow.trans (hwm.trans (mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le))
  rw [div_mul_eq_mul_div, le_div_iff₀ hmin_pos]
  linarith

/-- Generalized alternating / parity-split exponential identity (generalizing Li-Liu Lemma 5.1):
for ANY sequence of continuous 1-periodic odd-half-periodic functions w_j,
integral_0^1 prod_{j < L} (exp(w_j(2^j t)) / cosh(w_j(2^j t))) dt = 1. -/
lemma halves (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t) =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, f ((1 / 2 : ℝ) * t) + f ((1 / 2 : ℝ) * t + 1 / 2)) := by
  have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have h2 := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) f (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)
  have i1 : IntervalIntegrable (fun t : ℝ => f ((1 / 2 : ℝ) * t)) volume 0 1 :=
    (hf.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun t : ℝ => f ((1 / 2 : ℝ) * t + 1 / 2)) volume 0 1 :=
    (hf.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add i1 i2, h1, h2]
  norm_num
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (0 : ℝ) (1 / 2)) (hf.intervalIntegrable (1 / 2) 1)
  linarith only [h]

theorem alternating_exp_cosh_integral_eq_one
    (w : ℕ → ℝ → ℝ)
    (hw_cont : ∀ j, Continuous (w j))
    (hw_odd : ∀ j t, w j (t + 1 / 2) = -w j t) :
    ∀ L : ℕ,
      (∫ t in (0 : ℝ)..1,
        ∏ j ∈ Finset.range L, Real.exp (w j ((2 : ℝ) ^ j * t)) / Real.cosh (w j ((2 : ℝ) ^ j * t))) = 1 := by
  have hstep : ∀ (L : ℕ) (w' : ℕ → ℝ → ℝ),
      (∀ j, Continuous (w' j)) → (∀ j t, w' j (t + 1 / 2) = -w' j t) →
      (∫ t in (0 : ℝ)..1,
        ∏ j ∈ Finset.range L,
          Real.exp (w' j ((2 : ℝ) ^ j * t)) / Real.cosh (w' j ((2 : ℝ) ^ j * t))) = 1 := by
    intro L
    induction L with
    | zero =>
      intro w' _ _
      simp
    | succ L ih =>
      intro w' hc' ho'
      have hp' : ∀ j t, w' j (t + 1) = w' j t := fun j t => by
        rw [show t + 1 = (t + 1 / 2) + 1 / 2 by ring, ho', ho', neg_neg]
      let term : ℕ → ℝ → ℝ := fun j x =>
        Real.exp (w' j ((2 : ℝ) ^ j * x)) / Real.cosh (w' j ((2 : ℝ) ^ j * x))
      let tail : ℝ → ℝ := fun t =>
        ∏ j ∈ Finset.range L,
          Real.exp (w' (j + 1) ((2 : ℝ) ^ j * t)) / Real.cosh (w' (j + 1) ((2 : ℝ) ^ j * t))
      let g : ℝ → ℝ := fun t => ∏ j ∈ Finset.range (L + 1), term j t
      have hg_cont : Continuous g := by
        dsimp [g, term]
        have hcp : ∀ n : ℕ, Continuous (fun t : ℝ => ∏ j ∈ Finset.range n,
            Real.exp (w' j ((2 : ℝ) ^ j * t)) / Real.cosh (w' j ((2 : ℝ) ^ j * t))) := by
          intro n
          induction n with
          | zero => simp [continuous_const]
          | succ n ihn =>
            simp_rw [Finset.prod_range_succ]
            exact ihn.mul ((Real.continuous_exp.comp ((hc' n).comp (continuous_const.mul continuous_id))).div
              (Real.continuous_cosh.comp ((hc' n).comp (continuous_const.mul continuous_id)))
              fun t => (Real.cosh_pos _).ne')
        exact hcp (L + 1)
      change (∫ t in (0 : ℝ)..1, g t) = 1
      rw [halves g hg_cont]
      have hper_nat : ∀ (j n : ℕ) (x : ℝ), w' j (x + (n : ℝ)) = w' j x := by
        intro j n
        induction n with
        | zero => intro x; simp
        | succ n ihn =>
          intro x
          rw [Nat.cast_succ, ← add_assoc, hp', ihn]
      have hsplit (x : ℝ) : g x = (Real.exp (w' 0 x) / Real.cosh (w' 0 x)) * tail (2 * x) := by
        dsimp [g, term, tail]
        rw [Finset.prod_range_succ']
        simp only [pow_zero, one_mul]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have harg : (2 : ℝ) ^ (j + 1) * x = (2 : ℝ) ^ j * (2 * x) := by rw [pow_succ]; ring
        rw [harg]
      have htail_shift (t : ℝ) : tail (2 * ((1 / 2 : ℝ) * t + 1 / 2)) = tail t := by
        dsimp [tail]
        refine Finset.prod_congr rfl fun j _ => ?_
        have harg : (2 : ℝ) ^ j * (2 * ((1 / 2 : ℝ) * t + 1 / 2)) =
            (2 : ℝ) ^ j * t + ((2 ^ j : ℕ) : ℝ) := by
          push_cast
          ring
        rw [harg, hper_nat]
      have hpair (t : ℝ) :
          g ((1 / 2 : ℝ) * t) + g ((1 / 2 : ℝ) * t + 1 / 2) = 2 * tail t := by
        rw [hsplit ((1 / 2 : ℝ) * t), hsplit ((1 / 2 : ℝ) * t + 1 / 2), htail_shift]
        rw [show 2 * ((1 / 2 : ℝ) * t) = t by ring, ho' 0 ((1 / 2 : ℝ) * t), Real.cosh_neg]
        have hcpos : Real.cosh (w' 0 ((1 / 2 : ℝ) * t)) ≠ 0 := (Real.cosh_pos _).ne'
        have hsum2 : Real.exp (w' 0 ((1 / 2 : ℝ) * t)) / Real.cosh (w' 0 ((1 / 2 : ℝ) * t)) +
            Real.exp (-w' 0 ((1 / 2 : ℝ) * t)) / Real.cosh (w' 0 ((1 / 2 : ℝ) * t)) = 2 := by
          rw [← add_div, div_eq_iff hcpos, Real.cosh_eq]
          ring
        rw [← add_mul, hsum2]
      simp_rw [hpair]
      rw [intervalIntegral.integral_const_mul]
      have hrec := ih (fun j => w' (j + 1)) (fun j => hc' (j + 1)) (fun j => ho' (j + 1))
      dsimp [tail]
      rw [hrec]
      norm_num
  intro L
  exact hstep L w hw_cont hw_odd

/-- Exact algebraic mod-3 parity sign-flip identity explaining why parity-twisting rescues 3 | N:
gamma_3(1) = -1/2 and gamma_tilde_3(1) = i * sqrt(3) / 2,
so gamma_3(1)^5 = -1/32 < 0 whereas gamma_3(1)^5 + gamma_3(1)^3 * gamma_tilde_3(1)^2 = +1/16 > 0. -/
theorem mod3_parity_sign_flip :
    let g3 : ℂ := (-1 / 2 : ℂ)
    let gt3 : ℂ := (((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)
    g3 ^ 5 = (-1 / 32 : ℂ) ∧
    gt3 ^ 2 = (-3 / 4 : ℂ) ∧
    g3 ^ 5 + g3 ^ 3 * gt3 ^ 2 = (1 / 16 : ℂ) := by
  dsimp only
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = (3 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hgt : ((((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 = (-3 / 4 : ℂ) := by
    push_cast
    calc
      ((Real.sqrt 3 : ℂ) / 2 * Complex.I) ^ 2
        = ((Real.sqrt 3 : ℂ) ^ 2 / 4) * Complex.I ^ 2 := by ring
      _ = (3 / 4 : ℂ) * (-1) := by rw [hsq, Complex.I_sq]
      _ = (-3 / 4 : ℂ) := by ring
  refine ⟨by norm_num, hgt, ?_⟩
  rw [hgt]
  norm_num

end
end Goldbach.LinnikFiveTransfer4D

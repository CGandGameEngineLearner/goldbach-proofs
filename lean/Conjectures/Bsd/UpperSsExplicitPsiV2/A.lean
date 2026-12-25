import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaB

/-!
Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
OAI/NumberTheory/RankCircuits/Analytic/Zeta/{Moments,BasicMoment,Arch}.
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaB.Zeta.Moms

open Set MeasureTheory Filter

variable {𝕜 : Type*} [RCLike 𝕜]

abbrev I := Icc (0:ℝ) 1

structure Mom (n : ℕ) (f : ℝ → 𝕜) (v : 𝕜) : Prop where
  cont : ContinuousOn (fun x : ℝ ↦ (x:𝕜)^n * f x) I
  val : ((n+2:𝕜)*(n+1)) * (∫ x in (0:ℝ)..1, (x:𝕜)^n * f x) = v

namespace Mom

variable {n : ℕ} {f g : ℝ → 𝕜} {a b : 𝕜}

lemma int (h : Mom n f a) : IntervalIntegrable (fun x : ℝ ↦ (x:𝕜)^n * f x) volume (0:ℝ) 1 :=
  h.cont.intervalIntegrable_of_Icc zero_le_one

lemma add (hf : Mom n f a) (hg : Mom n g b) : Mom n (fun x ↦ f x + g x) (a+b) where
  cont := by simp only [mul_add]; exact hf.cont.add hg.cont
  val := by
    rw [← hf.val, ← hg.val]
    simp only [mul_add, intervalIntegral.integral_add hf.int hg.int]

lemma sub (hf : Mom n f a) (hg : Mom n g b) : Mom n (fun x ↦ f x - g x) (a-b) where
  cont := by simp only [mul_sub]; exact hf.cont.sub hg.cont
  val := by simp only [mul_sub, intervalIntegral.integral_sub hf.int hg.int, hf.val, hg.val]

lemma smul (c : 𝕜) (hf : Mom n f a) : Mom n (fun x ↦ c * f x) (c*a) := by
  constructor <;> simp only [mul_left_comm _ c]
  · exact continuousOn_const.mul hf.cont
  · rw [intervalIntegral.integral_const_mul, mul_left_comm _ c, hf.val]

lemma div (c : 𝕜) (hf : Mom n f a) : Mom n (fun x ↦ f x / c) (a/c) := by
  simpa only [div_eq_inv_mul] using hf.smul c⁻¹

lemma reval (hf : Mom n f a) (e : a = b) : Mom n f b := e ▸ hf

lemma cast {f : ℝ → ℝ} {a : ℝ} (hf : Mom n f a) :
    Mom n (fun x ↦ (f x : ℂ)) (a : ℂ) where
  cont := by simpa [Function.comp_def] using (Complex.continuous_ofReal.comp_continuousOn hf.cont)
  val := by rw [← hf.val]; simp [← intervalIntegral.integral_ofReal]

lemma tsum_both {ι : Type*} [Countable ι] {F : ι → ℝ → 𝕜} {v : ι → 𝕜} {u : ι → ℝ}
    (hm : ∀ i, Mom n (F i) (v i)) (hu : Summable u)
    (hb : ∀ i, ∀ x ∈ I, ‖(x:𝕜)^n * F i x‖ ≤ u i) :
    Mom n (fun x ↦ ∑' i, F i x) (∑' i, v i) ∧ Summable v := by
  have aeI : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), x ∈ I :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ Ioc_subset_Icc_self hx
  have hs : HasSum (fun i ↦ ∫ x in (0:ℝ)..1, (x:𝕜)^n * F i x)
      (∫ x in (0:ℝ)..1, (x:𝕜)^n * ∑' i, F i x) := by
    simp only [intervalIntegral.integral_of_le zero_le_one, ← tsum_mul_left]
    refine hasSum_integral_of_dominated_convergence (fun i _ ↦ u i)
      (fun i ↦ (hm i).int.1.aestronglyMeasurable) (fun i ↦ aeI.mono fun _ hx ↦ hb i _ hx)
      (Eventually.of_forall (fun _ ↦ hu)) (integrable_const _) (aeI.mono fun x hx ↦ ?_)
    exact (hu.of_norm_bounded (fun i ↦ hb i _ hx)).hasSum
  have hv := (hs.mul_left _).congr_fun fun i ↦ (hm i).val.symm
  refine ⟨⟨?_,hv.tsum_eq.symm⟩,hv.summable⟩
  simp only [← tsum_mul_left]
  exact continuousOn_tsum (fun i ↦ (hm i).cont) hu hb

end Mom

private lemma real_unique {f : ℝ → ℝ} (hc : ContinuousOn f I)
    (h : ∀ n : ℕ, ∫ x in (0:ℝ)..1, (x^2)^n * f x = 0) {x : ℝ} (hx : x ∈ I) :
    f x = 0 := by
  by_contra hn
  let L := ∫ x in (0:ℝ)..1, (f x)^2
  have hp : 0 < L :=
    intervalIntegral.integral_pos zero_lt_one (hc.pow _) (fun _ _ ↦ sq_nonneg _)
      ⟨_,hx,sq_pos_of_ne_zero hn⟩
  have hi (p : Polynomial ℝ) :
      IntervalIntegrable (fun x ↦ p.eval (x^2) * f x) volume 0 1 :=
    ((p.continuous.comp (continuous_id'.pow _)).continuousOn.mul hc).intervalIntegrable_of_Icc
      zero_le_one
  have hz (p : Polynomial ℝ) : ∫ x in (0:ℝ)..1, p.eval (x^2) * f x = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q ih jh =>
      simp only [Polynomial.eval_add, add_mul, intervalIntegral.integral_add (hi p) (hi q),
        ih, jh, add_zero]
    | monomial n a =>
      simp only [Polynomial.eval_monomial, mul_assoc, intervalIntegral.integral_const_mul,
        h, mul_zero]
  have hsqrt : MapsTo Real.sqrt I I := by
    rintro y ⟨h0,h1⟩
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [show (1:ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt h1
  obtain ⟨p,hq⟩ := exists_polynomial_near_of_continuousOn 0 1 _
    (hc.comp Real.continuous_sqrt.continuousOn hsqrt) (√(L/2)) (by positivity)
  have hh : L ≤ L/2 := calc
    _ ≤ ∫ y in (0:ℝ)..1, 2 * (p.eval (y^2) * f y) + L/2 := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hc.pow 2).intervalIntegrable_of_Icc zero_le_one)
        (((hi p).const_mul _).add intervalIntegrable_const) ?_
      rintro y ⟨hy,hy'⟩
      have he := hq (y^2) ⟨by positivity, by nlinarith⟩
      simp only [Function.comp_apply, Real.sqrt_sq hy] at he
      have h2 : (p.eval (y^2) - f y)^2 ≤ L/2 := by
        have ha : |p.eval (y^2) - f y| ≤ √(L/2) := by
          have := he.le
          simpa [Real.norm_eq_abs] using this
        have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
        rw [sq_abs, Real.sq_sqrt (by positivity)] at hb
        exact hb
      nlinarith [sq_nonneg (p.eval (y^2))]
    _ = _ := by
      rw [intervalIntegral.integral_add ((hi p).const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, hz]
      simp
  linarith

lemma moment_unique {f g : ℝ → ℂ}
    (h : ∀ n : ℕ, ∃ v, Mom (2*n+2) f v ∧ Mom (2*n+2) g v)
    {x : ℝ} (hx : x ∈ Ioc 0 1) : f x = g x := by
  let d (x) := f x - g x
  have hd (n) : Mom (2*n+2) d 0 := by
    obtain ⟨v,hf,hg⟩ := h n
    exact (hf.sub hg).reval (sub_self _)
  let e (y : ℝ) := (y : ℂ)^2 * d y
  have hc : ContinuousOn e I := (hd 0).cont
  have hh (L : ℂ →L[ℝ] ℝ) : L (e x) = 0 := by
    refine real_unique (L.continuous.comp_continuousOn hc) ?_ (Ioc_subset_Icc_self hx)
    intro n
    have he (y : ℝ) : (y^2)^n * (L ∘ e) y = L ((y : ℂ)^(2*n+2)*d y) := by
      rw [Function.comp_apply, ← smul_eq_mul, ← map_smul]
      simp [e, pow_add, pow_mul, mul_assoc]
    simp only [he]
    erw [L.intervalIntegral_comp_comm (hd n).int,
      (mul_eq_zero.mp (hd n).val).resolve_left (by norm_cast), map_zero]
  have h0 : e x = 0 := Complex.ext (hh Complex.reCLM) (hh Complex.imCLM)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.1.ne')))

/-! Basic moment integrals. -/

open Real

lemma pow (n m : ℕ) :
    Mom n (fun x : ℝ ↦ x^m) (((n:ℝ)+2)*((n:ℝ)+1)/(n+m+1)) where
  cont := by fun_prop
  val := by
    simp [← pow_add, integral_pow, div_eq_mul_inv]

lemma unit (n : ℕ) : Mom n (fun _ ↦ (1 : ℝ)) (n+2) := by
  simpa [mul_div_cancel_right₀ _ (show ((n : ℝ)+1) ≠ 0 by positivity)] using pow n 0

lemma linear (n : ℕ) : Mom n (fun x ↦ (x : ℝ)) (n+1) := by
  simpa using ((pow n 1).reval (b := (n:ℝ)+1) (by
    push_cast
    rw [div_eq_iff (by positivity)]
    ring))

lemma line (n : ℕ) : Mom n (fun x ↦ (1-x : ℝ)) 1 :=
  ((unit n).sub (linear n)).reval (by ring)

private lemma continuous_power_log (n : ℕ) (hn : 0 < n) :
    Continuous (fun x : ℝ ↦ x^n * log x) := by
  cases n with
  | zero => cases hn
  | succ n =>
    simp only [pow_succ, mul_assoc]
    exact (continuous_id'.pow n).mul continuous_mul_log

private lemma integral_power_log (n : ℕ) (hn : 0 < n) :
    ∫ x in (0:ℝ)..1, x^n * log x = -1/(n+1 : ℝ)^2 := by
  have hd (x) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (fun x ↦ x^(n+1) * log x)
      ((n+1 : ℝ) * (x^n * log x) + x^n) x := by
    refine ((hasDerivAt_pow (n+1) x).mul (Real.hasDerivAt_log hx.1.ne')).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    have := hx.1.ne'
    field_simp
  have h₁ := ((continuous_power_log n hn).intervalIntegrable 0 1 (μ := volume)).const_mul
    (n+1 : ℝ)
  have h₂ : IntervalIntegrable (fun x ↦ x^n) volume (0:ℝ) 1 :=  (continuous_id'.pow n).intervalIntegrable (0:ℝ) 1 (μ := volume)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuous_power_log (n+1) (by omega)).continuousOn hd (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul, integral_pow] at h
  simp at h
  have hn1 : (n:ℝ) + 1 ≠ 0 := by positivity
  have e : ((n:ℝ)+1)⁻¹ * ((n:ℝ)+1) = 1 := inv_mul_cancel₀ hn1
  rw [eq_div_iff (by positivity)]
  linear_combination ((n:ℝ)+1) * h - e

lemma entropy (n : ℕ) : Mom n (fun x ↦ x * log x) (-((n+1)/(n+2))) where
  cont := ((continuous_id'.pow n).mul continuous_mul_log).continuousOn
  val := by
    simp only [RCLike.ofReal_real_eq_id, id_eq, ← mul_assoc, ← pow_succ]
    rw [integral_power_log _ (by omega)]
    push_cast
    have h1 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

lemma poleTerm (n : ℕ) (hn : 0 < n) :
    Mom n (fun x ↦ (1-x)*log x) (-(1/(n+1) + 1/(n+2))) := by
  have hl : Mom n log (-((n+2)/(n+1))) :=
    ⟨(continuous_power_log n hn).continuousOn, by
      simp [integral_power_log n hn]
      have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
      field_simp⟩
  simp only [sub_mul, one_mul]
  refine (hl.sub (entropy n)).reval ?_
  have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

lemma ramp (n : ℕ) {c : ℝ} (hc : c ∈ I) :
    Mom n (fun x ↦ max (c-x) 0) (c^(n+2)) := by
  have h : Continuous (fun x ↦ x^n * max (c-x) 0) := by fun_prop
  refine ⟨h.continuousOn,?_⟩
  have h0 : (∫ x in c..1, x^n * max (c-x) 0) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) ?_]
    · simp
    rw [uIcc_of_le hc.2]; exact fun x hx ↦ by simp [hx.1]
  have hi (m : ℕ) : IntervalIntegrable (fun x ↦ x^m) volume 0 c :=
    (continuous_id'.pow m).intervalIntegrable 0 c
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 c) (h.intervalIntegrable c 1), h0, add_zero,
    intervalIntegral.integral_congr (g := fun x ↦ c*x^n - x^(n+1)) ?_,
    intervalIntegral.integral_sub ((hi _).const_mul _) (hi _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · simp
    field_simp
    ring
  · rw [uIcc_of_le hc.1]
    intro x hx
    simp only [max_eq_left (sub_nonneg.mpr hx.2)]
    ring

open Complex in
lemma cpow (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Mom n (fun x ↦ (x:ℂ)^z) (((n:ℂ)+2)*((n:ℂ)+1)/(n+z+1)) := by
  have hn : 0 < ((n:ℂ)+z).re := by simp; positivity
  have he (x : ℝ) : (x:ℂ)^n * (x:ℂ)^z = (x:ℂ)^((n:ℂ)+z) := by
    by_cases hx : x = 0
    · simp only [hx, ofReal_zero, zero_cpow (show z ≠ 0 from fun e ↦ by simp [e] at hz),
        zero_cpow (show (n:ℂ)+z ≠ 0 from fun e ↦ by simp [e] at hn), mul_zero]
    rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx), Complex.cpow_natCast]
  have hn' : (n:ℂ)+z+1 ≠ 0 := by
    intro e; rw [eq_neg_of_add_eq_zero_left e, neg_re, one_re] at hn; linarith
  constructor <;> simp only [RCLike.ofReal_eq_complex_ofReal, he]
  · exact (continuous_ofReal_cpow_const hn).continuousOn
  · rw [integral_cpow (.inl (by linarith))]
    rw [ofReal_zero, ofReal_one, zero_cpow hn', Complex.one_cpow, sub_zero, ← mul_div_assoc,
      mul_one]

end Conjectures.Bsd.ErUpperMegaB.Zeta.Moms

/-! Archimedean term and harmonic-number moments. -/

namespace Conjectures.Bsd.ErUpperMegaB.Zeta

open Real Filter

private def Hh (m : ℕ) := ∑ n ∈ Finset.range m, (n+1 : ℝ)⁻¹

private lemma Hh_succ (m) : Hh (m+1) = Hh m + (m+1 : ℝ)⁻¹ := Finset.sum_range_succ _ _

private lemma telescope (f : ℕ → ℝ) (h : ∀ n, f (n+1) ≤ f n)
    (ht : Tendsto f atTop (nhds 0)) :
    HasSum (fun n ↦ f n - f (n+1)) (f 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr (h n))]
  simp_rw [Finset.sum_range_sub']
  simpa using ht.const_sub (f 0)

private lemma diffs (m : ℕ) :
    HasSum (fun n : ℕ ↦ (n+1 : ℝ)⁻¹ - (n+m+1 : ℝ)⁻¹) (Hh m) := by
  induction m with
  | zero => simp [Hh]
  | succ m ih =>
    have ht : Tendsto (fun n : ℕ ↦ (n+m+1 : ℝ)⁻¹) atTop (nhds 0) := by
      simpa [Function.comp_def] using
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp (tendsto_add_atTop_nat m)
    have h := telescope _ (fun n ↦ by gcongr; omega) ht
    simp only [Nat.cast_zero, zero_add] at h
    rw [Hh_succ]
    refine (ih.add h).congr_fun (fun n ↦ ?_)
    push_cast
    ring_nf

open Moms

private lemma sqsum : Summable (fun n : ℕ ↦ 1/(n+1:ℝ)^2) := by
  simpa [Function.comp_def] using
    (summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective

lemma arch_piece_bound {k : ℕ} (hk : 0 < k) (n : ℕ) {x : ℝ} (hx : x ∈ Moms.I) :
    ‖arch_piece k n x‖ ≤ 1/(n+1:ℝ)^2 := by
  have hpow : x^(k*(n+1)+1) ≤ 1 := pow_le_one₀ hx.1 hx.2
  rw [arch_piece, Real.norm_of_nonneg
    (div_nonneg (sub_nonneg.mpr hpow) (by positivity))]
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hpos := pow_nonneg hx.1 (k*(n+1)+1)
  refine div_le_div₀ (by norm_num) (by linarith) (by positivity) ?_
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith

lemma arch_hasSum {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Moms.I) :
    HasSum (fun n ↦ arch_piece k n x) (arch_series k x) :=
  (sqsum.of_norm_bounded (fun n ↦ arch_piece_bound hk n hx)).hasSum

private lemma series_moment (k n m : ℕ) (hk : 0 < k) (hs : n+2 = k*m) :
    Mom n (arch_series k) (Hh m) := by
  rw [← (diffs m).tsum_eq]
  refine (Mom.tsum_both (F := arch_piece k) (fun i ↦ ?_) sqsum ?_).1
  · refine (((unit n).sub (pow n _)).div _).reval ?_
    push_cast
    have hs' : (n:ℝ) = k*m-2 := by
      have : ((n+2 : ℕ):ℝ) = ((k*m : ℕ):ℝ) := by rw [hs]
      push_cast at this; linarith
    have hm : (m:ℝ) ≠ 0 := by
      intro e; rw [e] at hs'; have := Nat.cast_nonneg (α := ℝ) n; linarith
    have h1 : (i:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k:ℝ)*((i:ℝ)+1) + 1 ≠ 0 := by positivity
    have h3 : (n:ℝ) + (k*(i+1)+1) + 1 ≠ 0 := by positivity
    have h4 : (i:ℝ) + m + 1 ≠ 0 := by positivity
    have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [hs']
    rw [hs'] at h3
    field_simp
    ring
  · intro i x hx
    simp only [RCLike.ofReal_real_eq_id, id_eq, norm_mul, Real.norm_of_nonneg (pow_nonneg hx.1 _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans
      (arch_piece_bound hk i hx)

private lemma digamma_H (m : ℕ) :
    Complex.digamma (m+1) + (eulerMascheroniConstant : ℂ) = Hh m := by
  induction m with
  | zero => simp [Hh, Complex.digamma_one]
  | succ m ih =>
    have hn (l : ℕ) : (m+1 : ℂ) ≠ -l := by
      intro e; apply_fun Complex.re at e; simp at e
      have := Nat.cast_nonneg (α := ℝ) l
      have := Nat.cast_nonneg (α := ℝ) m
      linarith
    rw [Hh_succ]
    push_cast
    rw [Complex.digamma_apply_add_one _ hn, ← ih]; ring

lemma arch_moment (k n m : ℕ) (hk : 0 < k) (hs : n+2 = k*m) :
    Mom n (fun x ↦ (arch k x : ℂ))
      (-(Complex.digamma ((n+2)/(k:ℂ)) + (eulerMascheroniConstant : ℂ))) := by
  cases m with
  | zero => simp at hs
  | succ m =>
    have hm : Mom n (arch k) (-Hh m) := by
      refine ((((line n).add (entropy n)).smul (k:ℝ)).sub (series_moment k n _ hk hs)).reval ?_
      rw [Hh_succ]
      have hs' : ((n:ℝ) + 2) = k*((m:ℝ)+1) := by exact_mod_cast hs
      have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
      have h1 : (m:ℝ) + 1 ≠ 0 := by positivity
      have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      have key : (k:ℝ) * (1 + -(((n:ℝ)+1)/((n:ℝ)+2))) = ((m:ℝ)+1)⁻¹ := by
        have e1 : (1:ℝ) + -(((n:ℝ)+1)/((n:ℝ)+2)) = 1/((n:ℝ)+2) := by field_simp; ring
        rw [e1, hs']; field_simp
      linarith [key]
    refine hm.cast.reval ?_
    rw [Complex.ofReal_neg, ← digamma_H]
    have he : (n+2 : ℂ) = k*((m:ℂ)+1) := by exact_mod_cast hs
    rw [he, mul_div_cancel_left₀ _ (by exact_mod_cast hk.ne')]

lemma arch_small {k : ℕ} (hk : 0 < k) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ Moms.I,
      |arch k x - arch k 0| ≤ A*x*(1+|log x|) := by
  let B := ∑' n : ℕ, 1/(n+1:ℝ)^2
  have hB : 0 ≤ B := tsum_nonneg (fun _ ↦ by positivity)
  refine ⟨k+B, by positivity, ?_⟩
  rintro x ⟨h0,h1⟩
  have hd := (arch_hasSum hk (by simp [Moms.I] : (0:ℝ) ∈ Moms.I)).sub (arch_hasSum hk ⟨h0,h1⟩)
  have hp (n : ℕ) : arch_piece k n 0 - arch_piece k n x =
      x^(k*(n+1)+1)/((n+1)*(k*(n+1)+1 : ℝ)) := by
    rw [arch_piece, arch_piece, ← sub_div]
    simp
  simp_rw [hp] at hd
  have hl : 0 ≤ arch_series k 0 - arch_series k x :=
    hasSum_le (fun n ↦ by positivity) hasSum_zero hd
  have hu : arch_series k 0 - arch_series k x ≤ x*B := by
    refine hasSum_le (fun n ↦ ?_) hd (sqsum.hasSum.mul_left x)
    rw [← mul_div_assoc, mul_one, pow_succ]
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    refine div_le_div₀ h0 (mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)) (by positivity) ?_
    rw [sq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have hxl : x * log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 (log_nonpos h0 h1)
  have habs : |x * log x| = x * |log x| := by rw [abs_mul, abs_of_nonneg h0]
  have hxa : -(x*|log x|) ≤ x * log x := by rw [← habs]; exact neg_abs_le _
  have hk0 : (0:ℝ) ≤ k := by positivity
  have hxl2 : 0 ≤ x * |log x| := mul_nonneg h0 (abs_nonneg _)
  simp only [arch]
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hk0 hxl2, mul_nonneg hB hxl2, mul_nonneg hk0 h0]

end Conjectures.Bsd.ErUpperMegaB.Zeta

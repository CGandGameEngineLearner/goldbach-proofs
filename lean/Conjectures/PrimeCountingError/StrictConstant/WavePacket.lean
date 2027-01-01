import Mathlib
import Conjectures.PrimeCountingError.StrictConstant.ZeroSampling

-- Prime-counting error project. Strict coefficient bound under RH.

noncomputable abbrev StrictPCE.realDifferential (f : ℝ → ℝ) : ℝ → ℝ := deriv f

-- PrimeError.CurvedCosine
section
noncomputable section

open Real Set Finset

namespace StrictPCE.Curved.Test

variable (s : StrictPCE.Curved.Test)

def IsReal : Prop := ∀ x ∈ Icc s.lo s.hi, (s.f x).im = 0

def cosine (t : ℝ) :=
  ∫ x in s.lo..s.hi, (s.f x).re / √x * cos (t * log x)

lemma cosine_even (t : ℝ) : s.cosine (-t) = s.cosine t := by
  simp only [cosine, neg_mul, cos_neg]

lemma mellin_re (z : ℂ) :
    (s.mellin z).re = ∫ x in s.lo..s.hi, ((x:ℂ)^(z-1) * s.f x).re :=
  (Complex.reCLM.intervalIntegral_comp_comm
    (s.integrable ((s.continuous_power (z-1)).mul s.continuous_f))).symm

lemma mellin_one : (s.mellin 1).re = ∫ x in s.lo..s.hi, (s.f x).re := by
  simp [mellin_re]

lemma critical_real {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : z.re = 1/2) :
    ((x:ℂ)^(z-1)).re = (√x)⁻¹ * cos (z.im * log x) := by
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log hx.le,
    Complex.exp_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,hz,sub_zero,
    show (1:ℝ)/2-1 = -(1/2) by norm_num,
    ← rpow_def_of_pos hx, rpow_neg hx.le, ← sqrt_eq_rpow, mul_comm (log x)]

theorem mellin_critical (hs : s.IsReal) {z : ℂ} (hz : z.re = 1/2) :
    (s.mellin z).re = s.cosine z.im := by
  rw [s.mellin_re,cosine]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Complex.mul_re,critical_real (s.pos (s.mem hx)) hz,hs x (s.mem hx)]
  ring

lemma eval_re (x : ℝ) : (s.eval x).re =
    if x ∈ Icc s.lo s.hi then (s.f x).re else 0 := by
  simp [eval,apply_ite Complex.re]

lemma weighted_real (a : ℕ → ℝ) :
    (s.weighted (fun n => (a n:ℂ))).re =
      ∑ n ∈ range (⌊s.hi⌋₊+1), a n * (s.eval n).re := by
  simp only [weighted,Complex.re_sum,Complex.re_ofReal_mul]

end StrictPCE.Curved.Test
end
end

-- PrimeError.CurvedTrivial
section
noncomputable section

open Real Set

namespace StrictPCE.Curved.Test

variable (s : StrictPCE.Curved.Test)

lemma negative_power {x a : ℝ} (ha : 2 ≤ a) (hx : a ≤ x)
    (k : ℕ) {z : ℂ} (hz : z.re ≤ -(k:ℝ)-2) :
    ‖(x:ℂ)^(z-1)‖ ≤ (1/2:ℝ)^k / a^3 := by
  have ha' : 0 < a := by linarith
  have hx' := ha'.trans_le hx
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx', Complex.sub_re, Complex.one_re]
  calc
    _ ≤ x ^ (-((k:ℝ)+(3:ℕ))) :=
      rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    _ = 1 / (x^k * x^3) := by
      rw [rpow_neg hx'.le,rpow_add hx',rpow_natCast,rpow_natCast,one_div]
    _ ≤ 1 / (2^k * a^3) := by gcongr; exact ha.trans hx
    _ = _ := by rw [div_pow, one_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring

variable {M : ℝ}

lemma negative_bound (ha : 2 ≤ s.lo)
    (hf : ∀ x ∈ Icc s.lo s.hi, ‖s.f x‖ ≤ M)
    (k : ℕ) {z : ℂ} (hz : z.re ≤ -(k:ℝ)-2) :
    |(s.mellin z).re| ≤ (1/2:ℝ)^k * (M * (s.hi - s.lo) / s.lo^3) := by
  have ha' : 0 < s.lo := by linarith
  apply (Complex.abs_re_le_norm _).trans
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ => (x:ℂ)^(z-1) * s.f x) (a := s.lo) (b := s.hi)
    (C := (1/2:ℝ)^k / s.lo^3 * M) (by
      intro x hx
      have hx' := s.mem_right hx
      rw [norm_mul]
      exact mul_le_mul (negative_power ha hx'.1 k hz) (hf _ hx') (norm_nonneg _) (by positivity))
  rw [abs_of_nonneg (sub_nonneg.mpr s.hle)] at h
  exact h.trans_eq (by ring)

theorem negative_series (ha : 2 ≤ s.lo)
    (hf : ∀ x ∈ Icc s.lo s.hi, ‖s.f x‖ ≤ M)
    (z : ℕ → ℂ) (hz : ∀ k, (z k).re ≤ -(k:ℝ)-2) :
    |∑' k, (s.mellin (z k)).re| ≤ 2 * M * (s.hi - s.lo) / s.lo^3 := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_right (M * (s.hi - s.lo) / s.lo^3)
  apply (Mellin.abs_tsum_le_of_majorant hg.summable
    (fun k => s.negative_bound ha hf k (hz k))).trans_eq
  rw [hg.tsum_eq]
  ring

end StrictPCE.Curved.Test
end
end

-- integration.CurvedReal
section
noncomputable section

open ArithmeticFunction Finset

open SchoenfeldRH SchoenfeldRH.Explicit

open StrictPCE.Mellin StrictPCE.Poisson

namespace StrictPCE.Curved

variable (s : Test)

def primeSum : ℝ :=
  ∑ n ∈ range (⌊s.hi⌋₊+1), Λ n * (s.eval n).re

def residue : ℝ := ∑' k, (s.mellin (trivZero k)).re

def mainTerm : ℝ := ∫ x in s.lo..s.hi, (s.f x).re

def samples (γ : ℕ → ℝ) : ℝ := ∑' j, s.cosine (γ j)

lemma zero_cosine (hRH : RiemannHypothesis) (hr : s.IsReal) (ρ : Zero) :
    ((Mellin.multiplicity ρ : ℂ) * s.mellin (root ρ)).re =
      (Mellin.multiplicity ρ : ℝ) * s.cosine (root ρ).im := by
  have hz : (root ρ).re = 1/2 := riemannXi_zero_re_of_RH hRH ρ.2
  rw [← Complex.ofReal_natCast,Complex.re_ofReal_mul,s.mellin_critical hr hz]

theorem sampled_formula (hRH : RiemannHypothesis) (hr : s.IsReal) :
    Summable (fun j => s.cosine (xiOrdinate j)) ∧
    Summable (fun k => (s.mellin (trivZero k)).re) ∧
    primeSum s + 2 * samples s xiOrdinate = mainTerm s - residue s := by
  obtain ⟨hz,ht,h⟩ := compact_formula s
  have h0 (ρ : Zero) (he : (root ρ).im = 0) :
      (Mellin.multiplicity ρ : ℝ) * s.cosine 0 = 0 :=
    by rw [zero_height_order hRH ρ he, zero_mul]
  have hc := even_tsum_of_positive
    (q := fun ρ : Zero => (root ρ).im) (m := Mellin.multiplicity)
    xiReflection_involutive xiReflection_im xiReflection_order xiOrdinate_counts
    positive_prefix s.cosine s.cosine_even h0
    ((Complex.hasSum_re hz.hasSum).summable.congr (zero_cosine s hRH hr))
  refine ⟨hc.1,(Complex.hasSum_re ht.hasSum).summable,?_⟩
  have h' := congrArg Complex.re h
  have hlam : (s.weighted lambda).re = primeSum s := s.weighted_real (fun n => Λ n)
  rw [hlam,Complex.sub_re,Complex.sub_re,s.mellin_one,Complex.re_tsum hz,
    Complex.re_tsum ht,tsum_congr (zero_cosine s hRH hr),hc.2] at h'
  unfold samples mainTerm residue
  rw [h']
  ring

theorem residue_bound (ha : 2 ≤ s.lo) {M : ℝ}
    (hf : ∀ x ∈ Set.Icc s.lo s.hi, ‖s.f x‖ ≤ M) :
    |residue s| ≤ 2 * M * (s.hi - s.lo) / s.lo^3 := by
  refine s.negative_series ha hf trivZero fun k => ?_
  rw [trivZero_re]
  linarith only [Nat.cast_nonneg (α := ℝ) k]

end StrictPCE.Curved
end
end

-- integration.CurvedMajorant
section
noncomputable section

open Real Filter Finset

open SchoenfeldRH StrictPCE.Mellin StrictPCE.Poisson

namespace StrictPCE.Curved

theorem poisson_majorant (hRH : RiemannHypothesis) {T : ℝ}
    (hT : 3 ≤ T) (hl : 1 ≤ log T) :
    Summable (fun j => poisson T (xiOrdinate j)) ∧
    (∑' j, poisson T (xiOrdinate j)) ≤ 2*log T := by
  have hp : 0 < T := by linarith
  have h0 (ρ : Zero) (he : (root ρ).im = 0) :
      (Mellin.multiplicity ρ : ℝ) * poisson T 0 = 0 :=
    by rw [zero_height_order hRH ρ he, zero_mul]
  have hs : Summable (poissonTerm root Mellin.multiplicity T) :=
    (hasSum_poisson hRH hp).summable
  have hc := even_tsum_of_positive
    (q := fun ρ : Zero => (root ρ).im) (m := Mellin.multiplicity)
    xiReflection_involutive xiReflection_im xiReflection_order xiOrdinate_counts
    positive_prefix (poisson T) (fun _ => by simp [poisson]) h0 hs
  have hb := total_poisson hRH (by nlinarith : 9 ≤ T^2)
    (by rw [Real.log_pow]; norm_num; linarith)
  rw [sqrt_sq hp.le,Real.log_pow] at hb
  change (∑' ρ, (Mellin.multiplicity ρ : ℝ) * poisson T (root ρ).im) ≤ _ at hb
  rw [hc.2] at hb
  norm_num at hb
  exact ⟨hc.1, by linarith only [hb]⟩

theorem summed_error (hRH : RiemannHypothesis) {T B : ℝ}
    (hT : 3 ≤ T) (hl : 1 ≤ log T) (hB : 0 ≤ B)
    {f : ℝ → ℝ} (hf : Summable (fun j => f (xiOrdinate j)))
    (g : ℝ → ℝ) (hg : ∀ t, T < t → g t = 0)
    (he : ∀ t, 0 < t → |f t - g t| ≤ B * poisson T t) :
    |(∑ j ∈ range (xiCount T), g (xiOrdinate j)) - ∑' j, f (xiOrdinate j)| ≤
      B * (2*log T) := by
  have hfin (j : ℕ) (hj : j ∉ range (xiCount T)) : g (xiOrdinate j) = 0 :=
    hg _ (lt_of_not_ge (fun h => hj (mem_range.mpr ((xiOrdinate_counts T j).mpr h))))
  have hs : Summable (fun j => g (xiOrdinate j)) :=
    summable_of_ne_finset_zero hfin
  obtain ⟨hc,hb⟩ := poisson_majorant hRH hT hl
  have heq : (∑' j, g (xiOrdinate j)) = ∑ j ∈ range (xiCount T), g (xiOrdinate j) :=
    tsum_eq_sum hfin
  rw [abs_sub_comm,← heq,← hf.tsum_sub hs]
  apply (abs_tsum_le_of_majorant (hc.mul_left B) (fun j => he _ (xiOrdinate_pos j))).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb hB

end StrictPCE.Curved
end
end

-- PrimeError.CurvedWindow
section
noncomputable section

open Filter Set Real

open scoped Topology

namespace StrictPCE.Curved

def Test.ofReal {a b : ℝ} {f : ℝ → ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hf : ContDiff ℝ 2 f) (hl : f =ᶠ[𝓝 a] (fun _ => 0))
    (hr : f =ᶠ[𝓝 b] (fun _ => 0)) : Test where
  lo := a
  hi := b
  hlo := ha
  hle := hab
  f x := f x
  d x := Complex.ofReal (StrictPCE.realDifferential f x)
  dd x := Complex.ofReal (StrictPCE.realDifferential (StrictPCE.realDifferential f) x)
  deriv x _ := ((hf.differentiable (by norm_num)) x).hasDerivAt.ofReal_comp
  deriv' x _ := (hf.differentiable_deriv_two x).hasDerivAt.ofReal_comp
  cont := by
    have h : ContDiff ℝ 1 (StrictPCE.realDifferential f) := ContDiff.deriv' (n := 1) hf
    exact (Complex.continuous_ofReal.comp h.continuous_deriv_one).continuousOn
  left := by simp [hl.eq_of_nhds]
  right := by simp [hr.eq_of_nhds]
  left' := by simp [hl.deriv_eq]
  right' := by simp [hr.deriv_eq]

structure Window where
  g : ℝ → ℝ
  a : ℝ
  pos : 0 < a
  small : a < 1
  smooth : ContDiff ℝ 2 g
  bounds : ∀ x, g x ∈ Icc (0:ℝ) 1
  supp : tsupport g ⊆ Ioo a 1

namespace Window

variable (w : Window)

theorem vanishes {u : ℝ} (hu : u ∉ Ioo w.a 1) :
    w.g =ᶠ[𝓝 u] (fun _ => 0) := by
  have h : u ∉ tsupport w.g := fun h => hu (w.supp h)
  filter_upwards [(isClosed_tsupport w.g).isOpen_compl.mem_nhds h] with y hy
  by_contra hn
  exact hy (subset_tsupport w.g (show y ∈ Function.support w.g from hn))

def amplitude (X R x : ℝ) := √X * w.g (x/R) * cos (2*π*X*x)

lemma smooth_amplitude (X R : ℝ) : ContDiff ℝ 2 (w.amplitude X R) := by
  have h : ContDiff ℝ 2 (fun x : ℝ => w.g (x/R)) := w.smooth.comp (contDiff_id.div_const R)
  exact (contDiff_const.mul h).mul (contDiff_const.mul contDiff_id).cos

lemma norm_le (X R x : ℝ) : |w.amplitude X R x| ≤ √X := by
  rw [amplitude,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (w.bounds _).1]
  exact (mul_le_of_le_one_right (mul_nonneg (sqrt_nonneg _) (w.bounds _).1)
    (abs_cos_le_one _)).trans (mul_le_of_le_one_right (sqrt_nonneg _) (w.bounds _).2)

variable {R : ℝ}

lemma outside (X : ℝ) {x : ℝ} (hx : x ∉ Ioo (w.a*R) R) (hp : 0 < R) :
    w.amplitude X R =ᶠ[𝓝 x] (fun _ => 0) := by
  have hm : x/R ∉ Ioo w.a 1 := fun h =>
    hx ⟨(lt_div_iff₀ hp).mp h.1,(div_lt_one hp).mp h.2⟩
  have ht : Tendsto (fun y : ℝ => y/R) (𝓝 x) (𝓝 (x/R)) :=
    (continuous_id.div_const R).continuousAt
  filter_upwards [ht.eventually (w.vanishes hm)] with y hy
  change w.g (y/R) = 0 at hy
  simp [amplitude,hy]

def test (X : ℝ) (hp : 0 < R) (h : 1 < w.a*R) : Test :=
  Test.ofReal h (mul_le_of_le_one_left hp.le w.small.le) (w.smooth_amplitude X R)
    (w.outside X (fun h => (lt_irrefl _ h.1)) hp)
    (w.outside X (fun h => (lt_irrefl _ h.2)) hp)

lemma real_test (X : ℝ) (hp : 0 < R) (h : 1 < w.a*R) : (w.test X hp h).IsReal :=
  fun _ _ => Complex.ofReal_im _

theorem eval_test (X x : ℝ) (hp : 0 < R) (h : 1 < w.a*R) :
    ((w.test X hp h).eval x).re = w.amplitude X R x := by
  rw [Test.eval_re]
  change (if x ∈ Icc (w.a*R) R then w.amplitude X R x else 0) = _
  split
  · rfl
  · rename_i hx
    exact (w.outside X (fun h => hx (Ioo_subset_Icc_self h)) hp).eq_of_nhds.symm

end Window

end StrictPCE.Curved
end
end

-- PrimeError.Oscillatory
section
noncomputable section

open Filter Set MeasureTheory

open scoped Interval

namespace StrictPCE.Oscillatory

def integral (f : ℝ → ℝ) (E : ℝ → ℂ) (a b : ℝ) :=
  ∫ x in a..b, (f x:ℂ) * E x

def edge (u : ℝ → ℝ) (E : ℝ → ℂ) (a b : ℝ) :=
  (u b:ℂ) * E b - (u a:ℂ) * E a

def corrected (f p : ℝ → ℝ) (E : ℝ → ℂ) (B : ℂ) (a b : ℝ) :=
  integral f E a b + B⁻¹ * edge (p * f) E a b

structure Phase (D : ℝ → ℝ) (E : ℝ → ℂ) (B : ℂ) (a b : ℝ) : Prop where
  cont : ContinuousOn D (Icc a b)
  deriv : ∀ x ∈ Icc a b, HasDerivAt E (-B * (D x:ℂ) * E x) x
  bound : ∀ x ∈ Icc a b, ‖E x‖ ≤ 1

variable {a b u v : ℝ} {f g h p D : ℝ → ℝ} {E : ℝ → ℂ} {B : ℂ}

lemma Phase.continuous (e : Phase D E B a b) : ContinuousOn E (Icc a b) :=
  fun x hx => (e.deriv x hx).continuousAt.continuousWithinAt

lemma Phase.mono (e : Phase D E B a b) (hu : a ≤ u) (hv : v ≤ b) : Phase D E B u v :=
  ⟨e.cont.mono (Icc_subset_Icc hu hv),
    fun x hx => e.deriv x (Icc_subset_Icc hu hv hx),
    fun x hx => e.bound x (Icc_subset_Icc hu hv hx)⟩

lemma integrable (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (he : ContinuousOn E (Icc a b)) :
    IntervalIntegrable (fun x => (f x:ℂ) * E x) volume a b :=
  ((Complex.continuous_ofReal.comp_continuousOn hf).mul he).intervalIntegrable_of_Icc hab

lemma corrected_add (hu : a ≤ u) (hv : u ≤ b) (hf : ContinuousOn f (Icc a b))
    (he : ContinuousOn E (Icc a b)) (p : ℝ → ℝ) (B : ℂ) :
    corrected f p E B a u + corrected f p E B u b = corrected f p E B a b := by
  have hl := Icc_subset_Icc (le_refl a) hv
  have hr := Icc_subset_Icc hu (le_refl b)
  unfold corrected integral edge
  rw [add_add_add_comm,intervalIntegral.integral_add_adjacent_intervals
    (integrable hu (hf.mono hl) (he.mono hl)) (integrable hv (hf.mono hr) (he.mono hr))]
  ring

theorem by_parts (hab : a ≤ b) (hB : B ≠ 0) (e : Phase D E B a b)
    (hp : ∀ x ∈ Icc a b, p x * D x = 1)
    (hd : ∀ x ∈ Icc a b, HasDerivAt (p*f) (g x) x) (hg : ContinuousOn g (Icc a b)) :
    corrected f p E B a b = B⁻¹ * integral g E a b := by
  have he' : ContinuousOn (fun x => -B * (D x:ℂ) * E x) (Icc a b) :=
    (continuous_const.continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn e.cont)).mul e.continuous
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x => ((p*f) x:ℂ)) (u' := fun x => (g x:ℂ))
    (v := E) (v' := fun x => -B * (D x:ℂ) * E x)
    (fun x hx => (hd x (by rwa [uIcc_of_le hab] at hx)).ofReal_comp)
    (fun x hx => e.deriv x (by rwa [uIcc_of_le hab] at hx))
    ((Complex.continuous_ofReal.comp_continuousOn hg).intervalIntegrable_of_Icc hab)
    (he'.intervalIntegrable_of_Icc hab)
  have hj : (∫ x in a..b, ((p*f) x:ℂ) * (-B * (D x:ℂ) * E x)) =
      -B * integral f E a b := by
    rw [integral,← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    have hq : (p x:ℂ) * (D x:ℂ) = 1 := by exact_mod_cast hp _ hx
    rw [Pi.mul_apply,Complex.ofReal_mul]
    linear_combination (-B * (f x:ℂ) * E x) * hq
  rw [hj] at hi
  change -B * integral f E a b = edge (p*f) E a b - integral g E a b at hi
  unfold corrected
  apply mul_left_cancel₀ hB
  rw [mul_add,mul_inv_cancel_left₀ hB,mul_inv_cancel_left₀ hB]
  linear_combination -hi

theorem edge_bound (hab : a ≤ b) (e : Phase D E B a b)
    {M : ℝ} (hl : |f a| ≤ M) (hr : |f b| ≤ M) :
    ‖edge f E a b‖ ≤ 2*M := by
  rw [edge,two_mul]
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (e.bound b ⟨hab,le_rfl⟩)).trans hr)
    ((mul_le_of_le_one_right (abs_nonneg _) (e.bound a ⟨le_rfl,hab⟩)).trans hl)

theorem integral_bound (hab : a ≤ b) (e : Phase D E B a b)
    {M : ℝ} (hf : ∀ x ∈ Icc a b, |f x| ≤ M) :
    ‖integral f E a b‖ ≤ M * (b-a) := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => (f x:ℂ) * E x) (a := a) (b := b) (C := M) (by
      rw [uIoc_of_le hab]
      intro x hx
      have hm := Ioc_subset_Icc_self hx
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (e.bound x hm)).trans (hf x hm))
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hi

theorem twice (hab : a ≤ b) (hB : B ≠ 0) (e : Phase D E B a b)
    (hp : ∀ x ∈ Icc a b, p x * D x = 1)
    (hd : ∀ x ∈ Icc a b, HasDerivAt (p*f) (g x) x)
    (hg : ContinuousOn g (Icc a b))
    (hd' : ∀ x ∈ Icc a b, HasDerivAt (p*g) (h x) x)
    (hh : ContinuousOn h (Icc a b)) :
    ‖corrected f p E B a b‖ ≤
      (‖integral h E a b‖ + ‖edge (p*g) E a b‖) / ‖B‖^2 := by
  have hq := by_parts hab hB e hp hd' hh
  rw [corrected,← eq_sub_iff_add_eq] at hq
  rw [by_parts hab hB e hp hd hg,hq,← mul_sub, norm_mul,norm_mul,norm_inv]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (norm_sub_le _ _) (by positivity)) (by positivity)).trans_eq (by rw [div_eq_mul_inv]; ring)

end StrictPCE.Oscillatory
end
end

-- PrimeError.OscillatoryJet
section
noncomputable section

open Filter Set MeasureTheory

open scoped Interval Topology

namespace StrictPCE.Oscillatory

structure Jet where
  f : ℝ → ℝ
  d : ℝ → ℝ
  dd : ℝ → ℝ

namespace Jet

def ofFun (f : ℝ → ℝ) := mk f (deriv f) (deriv (deriv f))

structure Regular (F : Jet) (a b : ℝ) : Prop where
  first : ∀ x ∈ Icc a b, HasDerivAt F.f (F.d x) x
  second : ∀ x ∈ Icc a b, HasDerivAt F.d (F.dd x) x
  cont : ContinuousOn F.dd (Icc a b)

variable {F P : Jet} {a b u v : ℝ}

lemma Regular.mono (h : F.Regular a b) (hu : a ≤ u) (hv : v ≤ b) : F.Regular u v :=
  ⟨fun x hx => h.first x (Icc_subset_Icc hu hv hx),
   fun x hx => h.second x (Icc_subset_Icc hu hv hx),
   h.cont.mono (Icc_subset_Icc hu hv)⟩

lemma Regular.cf (h : F.Regular a b) : ContinuousOn F.f (Icc a b) :=
  fun _ hx => (h.first _ hx).continuousAt.continuousWithinAt

lemma Regular.cd (h : F.Regular a b) : ContinuousOn F.d (Icc a b) :=
  fun _ hx => (h.second _ hx).continuousAt.continuousWithinAt

lemma regular_of_contDiff {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 f x) : (ofFun f).Regular a b := by
  have hd (x : ℝ) (hx : x ∈ Icc a b) : ContDiffAt ℝ 1 (deriv f) x :=
    (hf x hx).derivWithin (by norm_num)
  exact ⟨fun x hx => ((hf x hx).differentiableAt (by norm_num)).hasDerivAt,
    fun x hx => ((hd x hx).differentiableAt (by norm_num)).hasDerivAt,
    fun x hx => ((hd x hx).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt⟩

def step (P F : Jet) (x : ℝ) := P.d x * F.f x + P.f x * F.d x

def stepD (P F : Jet) (x : ℝ) :=
  P.dd x * F.f x + P.d x * F.d x + (P.d x * F.d x + P.f x * F.dd x)

def secondStep (P F : Jet) (x : ℝ) := P.d x * P.step F x + P.f x * P.stepD F x

lemma step_first (hP : P.Regular a b) (hF : F.Regular a b) (x : ℝ) (hx : x ∈ Icc a b) :
    HasDerivAt (P.f * F.f) (P.step F x) x :=
  (hP.first x hx).mul (hF.first x hx)

lemma step_second (hP : P.Regular a b) (hF : F.Regular a b) (x : ℝ) (hx : x ∈ Icc a b) :
    HasDerivAt (P.step F) (P.stepD F x) x :=
  ((hP.second x hx).mul (hF.first x hx)).add ((hP.first x hx).mul (hF.second x hx))

lemma continuous_step (hP : P.Regular a b) (hF : F.Regular a b) :
    ContinuousOn (P.step F) (Icc a b) :=
  (hP.cd.mul hF.cf).add (hP.cf.mul hF.cd)

lemma continuous_secondStep (hP : P.Regular a b) (hF : F.Regular a b) :
    ContinuousOn (P.secondStep F) (Icc a b) :=
  (hP.cd.mul (continuous_step hP hF)).add <| hP.cf.mul <|
    ((hP.cont.mul hF.cf).add (hP.cd.mul hF.cd)).add
      ((hP.cd.mul hF.cd).add (hP.cf.mul hF.cont))

variable {D : ℝ → ℝ} {B : ℂ} {E : ℝ → ℂ}

theorem two_steps (hab : a ≤ b) (hB : B ≠ 0) (e : Phase D E B a b)
    (hp : ∀ x ∈ Icc a b, P.f x * D x = 1)
    (hP : P.Regular a b) (hF : F.Regular a b) :
    ‖corrected F.f P.f E B a b‖ ≤
      (‖integral (P.secondStep F) E a b‖ + ‖edge (P.f * P.step F) E a b‖) / ‖B‖^2 :=
  twice hab hB e hp (step_first hP hF) (continuous_step hP hF)
    (fun x hx => (hP.first x hx).mul (step_second hP hF x hx)) (continuous_secondStep hP hF)

theorem flat (hab : a ≤ b) (hB : B ≠ 0) (e : Phase D E B a b)
    (hp : ∀ x ∈ Icc a b, P.f x * D x = 1)
    (hP : P.Regular a b) (hF : F.Regular a b)
    (hla : F.f a = 0) (hlb : F.f b = 0) (hda : F.d a = 0) (hdb : F.d b = 0)
    {M : ℝ} (hm : ∀ x ∈ Icc a b, |P.secondStep F x| ≤ M) :
    ‖integral F.f E a b‖ ≤ M * (b-a) / ‖B‖^2 := by
  have h := two_steps hab hB e hp hP hF
  simp only [corrected,edge,Pi.mul_apply,step,hla,hlb,hda,hdb,mul_zero,add_zero,
    Complex.ofReal_zero,zero_mul,sub_zero,norm_zero] at h
  exact h.trans (div_le_div_of_nonneg_right (integral_bound hab e hm) (sq_nonneg _))

end Jet

end StrictPCE.Oscillatory
end
end

-- PrimeError.ReflectedWindow
section
noncomputable section

open Filter Real Set

open scoped Topology

open StrictPCE.Oscillatory

namespace StrictPCE.Curved

def Test.ofRealOn {a b : ℝ} {f : ℝ → ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hf : (Jet.ofFun f).Regular a b) (hl : f =ᶠ[𝓝 a] (fun _ => 0))
    (hr : f =ᶠ[𝓝 b] (fun _ => 0)) : Test where
  lo := a
  hi := b
  hlo := ha
  hle := hab
  f x := f x
  d x := Complex.ofReal (StrictPCE.realDifferential f x)
  dd x := Complex.ofReal (StrictPCE.realDifferential (StrictPCE.realDifferential f) x)
  deriv x hx := (hf.first x hx).ofReal_comp
  deriv' x hx := (hf.second x hx).ofReal_comp
  cont := Complex.continuous_ofReal.comp_continuousOn hf.cont
  left := by simp [hl.eq_of_nhds]
  right := by simp [hr.eq_of_nhds]
  left' := by simp [hl.deriv_eq]
  right' := by simp [hr.deriv_eq]

def reciprocalScale (T Y : ℝ) := 2*π*Y/T

namespace Window

variable (w : Window) {S Y q x : ℝ}

def reflected (Y S q x : ℝ) := √Y / x * w.g (S/x) * cos (2*π*(Y/x)+q)

lemma reflected_smooth (Y S q : ℝ) (hx : 0 < x) :
    ContDiffAt ℝ 2 (w.reflected Y S q) x := by
  have h : ContDiffAt ℝ 2 (fun y : ℝ => w.g (S/y)) x :=
    w.smooth.contDiffAt.comp x (contDiffAt_const.div contDiffAt_id hx.ne')
  exact ((contDiffAt_const.div contDiffAt_id hx.ne').mul h).mul
    ((contDiffAt_const.mul (contDiffAt_const.div contDiffAt_id hx.ne')).add contDiffAt_const).cos

lemma outside_reflected (hx : x ∉ Ioo S (S/w.a)) (hx' : 0 < x) :
    w.reflected Y S q =ᶠ[𝓝 x] (fun _ => 0) := by
  have hm : S/x ∉ Ioo w.a 1 := by
    intro h
    exact hx ⟨(div_lt_one hx').mp h.2,(lt_div_iff₀ w.pos).mpr
      ((mul_comm x w.a).trans_lt ((lt_div_iff₀ hx').mp h.1))⟩
  have ht : Tendsto (fun y : ℝ => S/y) (𝓝 x) (𝓝 (S/x)) :=
    continuousAt_const.div continuousAt_id hx'.ne'
  filter_upwards [ht.eventually (w.vanishes hm)] with y hy
  change w.g (S/y) = 0 at hy
  simp [reflected,hy]

lemma reflected_le (hS : 0 < S) : S ≤ S/w.a :=
  (le_div_iff₀ w.pos).mpr (mul_le_of_le_one_right hS.le w.small.le)

def reciprocalTest (Y q : ℝ) (h : 1 < S) : Test :=
  let hp := zero_lt_one.trans h
  Test.ofRealOn h (w.reflected_le hp)
    (Jet.regular_of_contDiff (fun _ hx => w.reflected_smooth Y S q (hp.trans_le hx.1)))
    (w.outside_reflected (fun h => lt_irrefl _ h.1) hp)
    (w.outside_reflected (fun h => lt_irrefl _ h.2) (div_pos hp w.pos))

lemma real_reciprocal (Y q : ℝ) (h : 1 < S) :
    (w.reciprocalTest Y q h).IsReal := fun _ _ => Complex.ofReal_im _

theorem eval_reciprocal (Y q : ℝ) (h : 1 < S) (hx : 0 ≤ x) :
    ((w.reciprocalTest Y q h).eval x).re = w.reflected Y S q x := by
  rw [Test.eval_re]
  change (if x ∈ Icc S (S/w.a) then w.reflected Y S q x else 0) = _
  split
  · rfl
  · rename_i hn
    rcases eq_or_lt_of_le hx with he|hp
    · simp [← he,reflected]
    exact (w.outside_reflected (fun hy => hn (Ioo_subset_Icc_self hy)) hp).eq_of_nhds.symm

lemma reflected_bound (Y q : ℝ) (h : 0 < S) (hx : S ≤ x) :
    |w.reflected Y S q x| ≤ √Y / S := by
  have hp := h.trans_le hx
  rw [reflected,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ √Y / x),
    abs_of_nonneg (w.bounds _).1]
  exact ((mul_le_of_le_one_right (mul_nonneg (by positivity) (w.bounds _).1)
    (abs_cos_le_one _)).trans (mul_le_of_le_one_right (by positivity) (w.bounds _).2)).trans
      (div_le_div_of_nonneg_left (sqrt_nonneg _) h hx)

end Window

end StrictPCE.Curved
end
end

-- PrimeError.CurvedPacket
section
noncomputable section

open Filter Set Real

open StrictPCE.Coefficient.Rectangle

namespace StrictPCE.Curved

lemma norm_cis (z : ℝ) : ‖cis z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma cont_cis : Continuous cis := by unfold cis; fun_prop

def carrier (T t y : ℝ) := T*y - t*log y

def saddle (T t : ℝ) := t - t*log (t/T) + π/4

def length (T X : ℝ) := T/(2*π*X)

namespace Window

variable (w : Window)

def base (y : ℝ) := w.g y / √y

def wave (T t y : ℝ) : ℂ := ↑(w.base y) * cis (carrier T t y)

def packet (T t : ℝ) : ℂ := (↑(√(T/(2*π))) : ℂ) * (∫ y in w.a..1, w.wave T t y)

def lead (T t : ℝ) : ℂ := (w.g (t/T) : ℂ) * cis (saddle T t)

def tint (T t q : ℝ) : ℝ :=
  ∫ y in w.a..1, w.base y * cos (carrier T t y + q)

def kernel (T R t : ℝ) : ℝ :=
  2 * √(T/(2*π)) * (∫ y in w.a..1, w.base y * cos (T*y) * cos (t*log (R*y)))

lemma smooth_base : ContinuousOn w.base (Icc w.a 1) :=
  w.smooth.continuous.continuousOn.div continuous_sqrt.continuousOn
    (fun _ hy => (Real.sqrt_pos.2 (w.pos.trans_le hy.1)).ne')

lemma cont_carrier (T t : ℝ) : ContinuousOn (carrier T t) (Icc w.a 1) := by
  unfold carrier
  refine (continuous_const.mul continuous_id).continuousOn.sub
    (continuous_const.continuousOn.mul ?_)
  exact continuousOn_id.log fun y hy => (w.pos.trans_le hy.1).ne'

lemma cont_wave (T t : ℝ) : ContinuousOn (w.wave T t) (Icc w.a 1) :=
  (Complex.continuous_ofReal.comp_continuousOn w.smooth_base).mul
    (cont_cis.comp_continuousOn (w.cont_carrier T t))

lemma real_wave (T t q : ℝ) :
    (w.packet T t * cis q).re = √(T/(2*π)) * w.tint T t q := by
  have hi : IntervalIntegrable (fun y => w.wave T t y * cis q) MeasureTheory.volume w.a 1 :=
    ((w.cont_wave T t).mul continuous_const.continuousOn).intervalIntegrable_of_Icc w.small.le
  rw [packet,mul_assoc,Complex.re_ofReal_mul,← intervalIntegral.integral_mul_const]
  have hr := Complex.reCLM.intervalIntegral_comp_comm hi
  change (∫ y in w.a..1, (w.wave T t y * cis q).re) =
    (∫ y in w.a..1, w.wave T t y * cis q).re at hr
  rw [← hr,tint]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [wave,mul_assoc,← cis_add,Complex.re_ofReal_mul,cis_re]

lemma tint_integrable (T t q : ℝ) :
    IntervalIntegrable (fun y => w.base y * cos (carrier T t y + q))
      MeasureTheory.volume w.a 1 :=
  (w.smooth_base.mul (continuous_cos.comp_continuousOn
    ((w.cont_carrier T t).add continuous_const.continuousOn))).intervalIntegrable_of_Icc w.small.le

theorem kernel_eq (T t : ℝ) {R : ℝ} (hR : 0 < R) :
    w.kernel T R t =
      (w.packet T t * cis (-(t*log R))).re + (w.packet T (-t) * cis (t*log R)).re := by
  rw [real_wave,real_wave,kernel,tint,tint,← mul_add,
    ← intervalIntegral.integral_add (w.tint_integrable _ _ _) (w.tint_integrable _ _ _),
    mul_comm 2, mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le w.small.le] at hy
  have hp := w.pos.trans_le hy.1
  have he : carrier T t y + -(t * log R) = T*y-t*log (R*y) := by
    rw [carrier,log_mul hR.ne' hp.ne']
    ring
  have he' : carrier T (-t) y + t * log R = T*y+t*log (R*y) := by
    rw [carrier,log_mul hR.ne' hp.ne']
    ring
  rw [he,he',cos_sub,cos_add]
  ring

lemma lead_eq {T X t : ℝ} (hT : 0 < T) (hX : 0 < X) (ht : 0 < t) :
    (w.lead T t * cis (-(t*log (length T X)))).re =
      w.g (t/T) * cos (angle t + t*log X) := by
  rw [lead,mul_assoc,← cis_add,Complex.re_ofReal_mul,cis_re]
  have he : saddle T t + -(t*log (length T X)) = angle t + t*log X := by
    rw [saddle,angle,length,log_div ht.ne' hT.ne',log_div hT.ne' (by positivity),
      log_mul (by positivity) hX.ne',log_div ht.ne' (by positivity)]
    ring
  rw [he]

lemma lead_negative {T t : ℝ} (hT : 0 < T) (ht : 0 < t) :
    w.lead T (-t) = 0 := by
  have he := (w.vanishes (u := -t/T)
    (fun h => (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ht.le) hT.le)) (w.pos.trans h.1))).eq_of_nhds
  simp [lead,he]

lemma twist_gap (a b : ℂ) (q : ℝ) :
    |(a * cis q).re - (b * cis q).re| ≤ ‖a - b‖ := by
  rw [← Complex.sub_re, ← sub_mul]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,norm_cis,mul_one])

theorem pointwise {T X t : ℝ} (hT : 0 < T) (hX : 0 < X) (ht : 0 < t) :
    |w.kernel T (length T X) t - w.g (t/T) * cos (angle t + t*log X)| ≤
      ‖w.packet T t - w.lead T t‖ + ‖w.packet T (-t) - w.lead T (-t)‖ := by
  rw [kernel_eq _ _ _ (by unfold length; positivity), ← w.lead_eq hT hX ht, add_sub_right_comm]
  apply (abs_add_le _ _).trans
  refine add_le_add (twist_gap _ _ _) ?_
  simpa only [w.lead_negative hT ht, zero_mul,Complex.zero_re,sub_zero] using
    twist_gap (w.packet T (-t)) (w.lead T (-t)) (t*log (length T X))

end Window

end StrictPCE.Curved
end
end

-- PrimeError.SmoothCover
section
noncomputable section

open Filter

open scoped Topology

namespace StrictPCE.SmoothLift

theorem coprime_part {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    ∃ k v : ℕ, 0 < k ∧ 0 < v ∧ d.Coprime k ∧ v.primeFactors ⊆ d.primeFactors ∧
      k * v = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hc : d.Coprime n
    · exact ⟨n,1,hn,by norm_num,hc,by simp,by simp⟩
    obtain ⟨p,hp,hpd,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    obtain ⟨k,v,hk,hv,hc',hvd,hkv⟩ :=
      ih (n/p) (Nat.div_lt_self hn hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos)
    refine ⟨k,v*p,hk,Nat.mul_pos hv hp.pos,hc',?_,?_⟩
    · rw [Nat.primeFactors_mul hv.ne' hp.ne_zero]
      exact Finset.union_subset hvd (Nat.primeFactors_mono hpd hd.ne')
    · rw [← mul_assoc,hkv,Nat.div_mul_cancel hpn]

def below (b : ℝ) : Finset ℕ := Finset.Ico 1 ⌈Real.exp b⌉₊

theorem mem_below {b : ℝ} {m : ℕ} :
    m ∈ below b ↔ 0 < m ∧ Real.log m < b := by
  rw [below, Finset.mem_Ico,Nat.lt_ceil]
  constructor
  · rintro ⟨hm,h⟩
    exact ⟨hm,(Real.log_lt_iff_lt_exp (by positivity : 0 < (m:ℝ))).mpr h⟩
  · rintro ⟨hm,h⟩
    exact ⟨hm,(Real.log_lt_iff_lt_exp (by positivity : 0 < (m:ℝ))).mp h⟩

theorem harmonic_lower (b : ℝ) : b ≤ ∑ m ∈ below b, 1 / (m:ℝ) := by
  let r := ⌈Real.exp b⌉₊
  have hr : Real.exp b ≤ r := Nat.le_ceil _
  have hr' : 0 < r := by exact_mod_cast lt_of_lt_of_le (Real.exp_pos b) hr
  calc
    b ≤ Real.log r - Real.log (1:ℕ) := by
      rw [Nat.cast_one, Real.log_one, sub_zero]
      exact (Real.le_log_iff_exp_le (by positivity)).mpr hr
    _ = ∑ i ∈ Finset.Ico 1 r, (Real.log ((i+1:ℕ):ℝ) - Real.log (i:ℝ)) :=
      (Finset.sum_Ico_sub (fun i : ℕ => Real.log (i:ℝ)) hr').symm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i from (Finset.mem_Ico.mp hi).1)
      have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < ((i+1:ℕ):ℝ) / i)
      rw [Real.log_div (by positivity) hi'.ne'] at hl
      apply hl.trans
      push_cast
      field_simp
      linarith

def cumulative (b d : ℝ) : Finset Pair :=
  (below b ×ˢ below d).filter fun x => Squarefree x.1 ∧ x.1.Coprime x.2

theorem cumulative_mem {b d : ℝ} {x : Pair} :
    x ∈ cumulative b d ↔ Reduced x ∧ Real.log x.1 < b ∧ Real.log x.2 < d := by
  rw [cumulative,Finset.mem_filter,Finset.mem_product,mem_below,mem_below]
  constructor
  · rintro ⟨⟨⟨_,hb⟩,hk,hd⟩,hs,hc⟩
    exact ⟨⟨hs,hc,hk⟩,hb,hd⟩
  · rintro ⟨⟨hs,hc,hk⟩,hb,hd⟩
    exact ⟨⟨⟨Nat.pos_of_ne_zero hs.ne_zero,hb⟩,hk,hd⟩,hs,hc⟩

private theorem log_le_of_dvd {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (h : k ∣ n) :
    Real.log k ≤ Real.log n :=
  Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_of_dvd hn h)

theorem covers (b d : ℝ) :
    below b ×ˢ below d ⊆ (lifts (cumulative b d) (max b d)).image combine := by
  rintro ⟨m,n⟩ hx
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hx
  obtain ⟨hm,hb⟩ := mem_below.mp hm
  obtain ⟨hn,hd⟩ := mem_below.mp hn
  let a := ∏ p ∈ m.primeFactors, p
  have ha : Squarefree a := Nat.squarefree_prod_primeFactors m
  have hap : 0 < a := Nat.pos_of_ne_zero ha.ne_zero
  have ham : a ∣ m := Nat.prod_primeFactors_dvd m
  obtain ⟨u,hu⟩ := (show ∃ u, m = a * u from ham)
  have hup : 0 < u := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hu; exact hm.ne' hu
  have hum : u ∣ m := ⟨a,by rw [mul_comm]; exact hu⟩
  obtain ⟨k,v,hk,hv,hc,hvd,hkv⟩ := coprime_part hap hn
  have hkn : k ∣ n := ⟨v,hkv.symm⟩
  have hvn : v ∣ n := ⟨k,by rw [mul_comm]; exact hkv.symm⟩
  refine Finset.mem_image.mpr ⟨⟨(a,k),(u,v)⟩,Finset.mem_sigma.mpr ⟨?_,?_⟩,?_⟩
  · exact cumulative_mem.mpr ⟨⟨ha,hc,hk⟩,(log_le_of_dvd hap hm ham).trans_lt hb,
      (log_le_of_dvd hk hn hkn).trans_lt hd⟩
  · apply Finset.mem_product.mpr
    have hu' : u.primeFactors ⊆ a.primeFactors := by
      rw [show a.primeFactors = m.primeFactors from Nat.primeFactors_prod_primeFactors m]
      exact Nat.primeFactors_mono hum hm.ne'
    exact ⟨mem_packet.mpr ⟨hup,(log_le_of_dvd hup hm hum).trans (hb.le.trans (le_max_left _ _)),hu'⟩,
      mem_packet.mpr ⟨hv,(log_le_of_dvd hv hn hvn).trans (hd.le.trans (le_max_right _ _)),hvd⟩⟩
  · exact Prod.ext hu.symm hkv

theorem cumulative_lower {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    b * d ≤ ∑ x ∈ cumulative b d, arithWeight x := by
  have hi : Set.InjOn combine ↑(lifts (cumulative b d) (max b d)) :=
    combine_injective (fun _ hx => (cumulative_mem.mp hx).1)
  calc
    b*d ≤ (∑ m ∈ below b, 1 / (m:ℝ)) * ∑ n ∈ below d, 1 / (n:ℝ) :=
      mul_le_mul (harmonic_lower b) (harmonic_lower d) hd (by positivity)
    _ = ∑ x ∈ below b ×ˢ below d, pairWeight x := by
      rw [Finset.sum_mul_sum,Finset.sum_product]
      rfl
    _ ≤ ∑ x ∈ (lifts (cumulative b d) (max b d)).image combine, pairWeight x :=
      Finset.sum_le_sum_of_subset_of_nonneg (covers b d) (fun _ _ _ => by unfold pairWeight; positivity)
    _ = ∑ x ∈ cumulative b d, pairWeight x * mass x.1.primeFactors (max b d) ^ 2 := by
      rw [Finset.sum_image hi,lift_identity]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x hx => ?_
      have ha : 0 < x.1 := Nat.pos_of_ne_zero (cumulative_mem.mp hx).1.1.ne_zero
      have hS : ∀ p ∈ x.1.primeFactors, Nat.Prime p :=
        fun _ hp => Nat.prime_of_mem_primeFactors hp
      have hm := (packet_bounds hS (hb.trans (le_max_left b d))).1
      rw [factor_primeFactors ha] at hm
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold mass; positivity) hm 2)
        (by unfold pairWeight; positivity)

def Inside (a b c d : ℝ) (x : Pair) : Prop :=
  Reduced x ∧ a < Real.log x.1 ∧ Real.log x.1 < b ∧ c < Real.log x.2 ∧ Real.log x.2 < d

private theorem nat_log_nonneg {k : ℕ} (hk : 0 < k) : 0 ≤ Real.log k :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ k from hk))

theorem eventual_box_lower {a b c d ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hc : 0 ≤ c) (hcd : c ≤ d)
    (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ s : Finset Pair,
      (∀ x, Inside (a * Real.log T) (b * Real.log T)
        (c * Real.log T) (d * Real.log T) x → x ∈ s) →
      (b-a)*(d-c) - ε ≤ (∑ x ∈ s, arithWeight x) / (Real.log T)^2 := by
  have he : 0 < ε/2 := by positivity
  filter_upwards [eventual_box_bound ha (hab.trans hb) (hc.trans hcd) he,
    eventual_box_bound hab hb hc he,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with T h₁ h₂ hT
  intro s hs
  set t := Real.log T
  let r := cumulative (b*t) (d*t)
  let f (x : Pair) := Real.log x.1 ≤ a*t
  let g (x : Pair) := Real.log x.2 ≤ c*t
  let r' := r.filter (fun x => ¬ f x)
  have ht : 0 < t := hT
  have hl : b*d ≤ (∑ x ∈ r, arithWeight x) / t^2 := by
    rw [le_div_iff₀ (by positivity), show b*d*t^2 = b*t*(d*t) by ring]
    exact cumulative_lower (mul_nonneg (ha.trans hab) ht.le)
      (mul_nonneg (hc.trans hcd) ht.le)
  have hv := h₁ (r.filter f) (by
    intro x hx
    obtain ⟨hm,hu⟩ := Finset.mem_filter.mp hx
    obtain ⟨hr,_,hk⟩ := cumulative_mem.mp hm
    have hd := Nat.pos_of_ne_zero hr.1.ne_zero
    simp only [zero_mul]
    exact ⟨hr,⟨hd,nat_log_nonneg hd,hu⟩,⟨hr.2.2,nat_log_nonneg hr.2.2,hk.le⟩⟩)
  have hh := h₂ (r'.filter g) (by
    intro x hx
    obtain ⟨hm,hu⟩ := Finset.mem_filter.mp hx
    obtain ⟨hm,ha'⟩ := Finset.mem_filter.mp hm
    obtain ⟨hr,hd,_⟩ := cumulative_mem.mp hm
    simp only [zero_mul]
    exact ⟨hr,⟨Nat.pos_of_ne_zero hr.1.ne_zero,(lt_of_not_ge ha').le,hd.le⟩,
      ⟨hr.2.2,nat_log_nonneg hr.2.2,hu⟩⟩)
  have hsub : (r'.filter (fun x => ¬ g x)) ⊆ s := by
    intro x hx
    obtain ⟨hm,hc'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hm,ha'⟩ := Finset.mem_filter.mp hm
    obtain ⟨hr,hd,hk⟩ := cumulative_mem.mp hm
    exact hs x ⟨hr,lt_of_not_ge ha',hd,lt_of_not_ge hc',hk⟩
  have hsum := div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg (f := arithWeight) hsub
      (fun _ _ _ => by unfold arithWeight pairWeight; positivity)) (sq_nonneg t)
  rw [← Finset.sum_filter_add_sum_filter_not r f arithWeight,
    ← Finset.sum_filter_add_sum_filter_not r' g arithWeight, add_div, add_div] at hl
  simp only [sub_zero] at hv hh
  linarith only [hl,hv,hh,hsum]

theorem tendsto_box {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hc : 0 ≤ c) (hcd : c ≤ d)
    (s : ℝ → Finset Pair)
    (hopen : ∀ᶠ T in atTop, ∀ x, Inside (a * Real.log T) (b * Real.log T)
      (c * Real.log T) (d * Real.log T) x → x ∈ s T)
    (hclosed : ∀ᶠ T in atTop, ∀ x ∈ s T,
      InBox (a * Real.log T) (b * Real.log T) (c * Real.log T) (d * Real.log T) x) :
    Tendsto (fun T => (∑ x ∈ s T, arithWeight x) / (Real.log T)^2)
      atTop (𝓝 ((b-a)*(d-c))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/2 := by positivity
  filter_upwards [eventual_box_lower ha hab hb hc hcd he,
    eventual_box_bound hab hb hcd he,hopen,hclosed] with T hlo hhi hi ho
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hε,hlo (s T) hi],by linarith only [hε,hhi (s T) ho]⟩

end StrictPCE.SmoothLift
end
end

-- PrimeError.RectangleMass
section
noncomputable section

open Filter StrictPCE.SmoothLift

open scoped Topology

namespace StrictPCE.Coefficient.Rectangle

private theorem mem_cutoff {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : 0 < k)
    (hl : Real.log k ≤ Real.log T / 2) : k ∈ Finset.Icc 1 ⌊Real.sqrt T⌋₊ := by
  have hpos : 0 < T := by linarith
  rw [← Real.log_sqrt hpos.le] at hl
  rw [Finset.mem_Icc,Nat.le_floor_iff (Real.sqrt_nonneg _)]
  exact ⟨hk,(Real.log_le_log_iff (by positivity) (by positivity)).mp hl⟩

theorem support_of_inside {T : ℝ} (hT : 1 < T) {x : Pair}
    (hx : Inside (3/10 * Real.log T) (29/60 * Real.log T)
      (1/60 * Real.log T) (1/10 * Real.log T) x) : x ∈ support T := by
  obtain ⟨⟨hs,hc,hk⟩,ha,hb,he,hf⟩ := hx
  have ht := Real.log_pos hT
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,hs,hc,
    (lt_div_iff₀ ht).mpr ha,(div_lt_iff₀ ht).mpr hb,
    (lt_div_iff₀ ht).mpr he,(div_lt_iff₀ ht).mpr hf⟩
  · exact mem_cutoff hT (Nat.pos_of_ne_zero hs.ne_zero) (by linarith)
  · exact mem_cutoff hT hk (by linarith)

theorem diagonal_tendsto : Tendsto diagonal atTop (𝓝 A) := by
  have he : A = (29/60-3/10)*(1/10-1/60) := by rw [A_eq]; norm_num
  rw [he]
  exact tendsto_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    support ((eventually_gt_atTop 1).mono fun _ h _ hx => support_of_inside h hx)
    ((eventually_gt_atTop 1).mono fun _ h _ hx => support_box (Real.log_pos h) hx)

variable (γ : ℕ → ℝ)

variable (N : ℝ → ℕ)

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectanglePNT
section
noncomputable section

open Filter MeasureTheory Set Chebyshev

open ArithmeticFunction hiding log

open scoped Topology Interval

namespace StrictPCE.Coefficient.Rectangle

def primeMass (g : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊R⌋₊, g (n/R) * Λ n

def cutoffMass (g : ℝ → ℝ) : ℝ := ∫ s in (0:ℝ)..1, g s

variable {g : ℝ → ℝ}

theorem primeMass_eq (hg : ContDiff ℝ 1 g) {R : ℝ} (hR : 0 < R) :
    primeMass g R / R =
      g 1 * (psi R / R) - ∫ s in (0:ℝ)..1, deriv g s * (psi (R*s)/R) := by
  let F (t : ℝ) := g (t/R)
  have hdiff (t : ℝ) : HasDerivAt F (deriv g (t/R) / R) t := by
    have h := ((hg.differentiable one_ne_zero) (t/R)).hasDerivAt.comp t
      ((hasDerivAt_id' t).div_const R)
    simpa only [Function.comp_def,mul_one_div] using h
  have he : deriv F = fun t => deriv g (t/R) / R := funext fun t => (hdiff t).deriv
  have hcont : Continuous (deriv F) := by
    rw [he]
    exact (hg.continuous_deriv_one.comp (continuous_id.div_const R)).div_const R
  have hs := sum_mul_eq_sub_integral_mul (f := F) (fun n => Λ n) hR.le
    (fun t _ => (hdiff t).differentiableAt) (hcont.integrableOn_Icc)
  have hb : F R = g 1 := by unfold F; rw [div_self hR.ne']
  simp_rw [← psi_eq_sum_Icc] at hs
  rw [hb,← intervalIntegral.integral_of_le hR.le] at hs
  have hc := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := 1) (fun t => deriv F t * psi t) R
  rw [mul_zero,mul_one,smul_eq_mul] at hc
  change (∑ n ∈ Finset.Icc 0 ⌊R⌋₊, F n * Λ n) / R = _
  rw [hs,← hc,sub_div,mul_div_cancel_left₀ _ hR.ne',mul_div_assoc]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  rw [he]
  dsimp only
  rw [mul_div_cancel_left₀ _ hR.ne']
  ring

private theorem scaled_psi {s : ℝ} (hs : 0 < s) :
    Tendsto (fun R : ℝ => psi (R*s) / R) atTop (𝓝 s) := by
  have hr : Tendsto (fun R : ℝ => R*s) atTop atTop :=
    tendsto_id.atTop_mul_const hs
  have ht := (tendsto_psi_div_atTop.comp hr).mul_const s
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  dsimp only [Function.comp_def]
  field_simp

private theorem integral_scaled_psi (hg : ContDiff ℝ 1 g) :
    Tendsto (fun R : ℝ => ∫ s in (0:ℝ)..1, deriv g s * (psi (R*s)/R)) atTop
      (𝓝 (∫ s in (0:ℝ)..1, deriv g s * s)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun R s => deriv g s * (psi (R*s)/R)) (fun s => |deriv g s| * 2) ?_ ?_
    ((hg.continuous_deriv_one.abs.mul continuous_const).intervalIntegrable _ _) ?_
  · refine Eventually.of_forall fun R => ?_
    apply Measurable.aestronglyMeasurable
    exact hg.continuous_deriv_one.measurable.mul
      ((psi_mono.measurable.comp (measurable_const.mul measurable_id)).div_const R)
  · filter_upwards [tendsto_psi_div_atTop.eventually
      (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),eventually_gt_atTop 0] with R h hR
    rw [uIoc_of_le zero_le_one]
    refine Eventually.of_forall fun s hs => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg (psi_nonneg _) hR.le)]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (psi_mono (mul_le_of_le_one_right hR.le hs.2))
        hR.le).trans h.le) (abs_nonneg _)
  · rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall fun s hs => (scaled_psi hs.1).const_mul (deriv g s)

theorem primeMass_tendsto (hg : ContDiff ℝ 1 g) :
    Tendsto (fun R => primeMass g R / R) atTop (𝓝 (cutoffMass g)) := by
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) (u := g) (u' := deriv g) (v := fun s : ℝ => s)
    (v' := fun _ => 1) hg.continuous.continuousOn continuous_id.continuousOn
    (fun x _ => ((hg.differentiable one_ne_zero) x).hasDerivAt)
    (fun x _ => hasDerivAt_id' x) (hg.continuous_deriv_one.intervalIntegrable _ _)
    intervalIntegrable_const
  simp only [mul_one,mul_zero,sub_zero] at hi
  rw [cutoffMass,hi]
  have h := (tendsto_psi_div_atTop.const_mul (g 1)).sub (integral_scaled_psi hg)
  rw [mul_one] at h
  exact h.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ hR => (primeMass_eq hg hR).symm)

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectangleGauss
section
noncomputable section

open Finset

open ArithmeticFunction hiding log

namespace StrictPCE.Coefficient.Rectangle

def additive (d k n : ℕ) : ℝ := Real.cos (2 * Real.pi * ((k:ℝ) * n / d))

def principal (d : ℕ) : ℝ := (moebius d : ℝ) / d.totient

theorem principal_abs (d : ℕ) : |principal d| ≤ 1 := by
  by_cases hd : Squarefree d
  · have ht : (1:ℝ) ≤ d.totient := by
      exact_mod_cast (show 1 ≤ d.totient from Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd.ne_zero))
    have hm : |(moebius d:ℝ)| = 1 := by exact_mod_cast abs_moebius_eq_one_of_squarefree hd
    rw [principal,abs_div,hm,abs_of_nonneg (Nat.cast_nonneg d.totient)]
    exact div_le_self zero_le_one ht
  · simp [principal,moebius_eq_zero_of_not_squarefree hd]

private theorem complete {d k : ℕ} (hd : 0 < d) (hk : d.Coprime k) :
    (∑ n ∈ range d, additive d k n) = if d = 1 then 1 else 0 := by
  by_cases he : d = 1
  · subst d
    simp [additive]
  have h₁ : 1 < d := lt_of_le_of_ne hd (Ne.symm he)
  let z := Complex.exp (2 * Real.pi * Complex.I * ((k:ℂ) / d))
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp_of_coprime k d hd.ne' hk.symm
  have ht := congrArg Complex.re (hz.geom_sum_eq_zero h₁)
  rw [Complex.re_sum,Complex.zero_re] at ht
  rw [ite_eq_right he]
  refine Eq.trans (sum_congr rfl fun n _ => ?_) ht
  rw [additive,← Complex.exp_ofReal_mul_I_re]
  unfold z
  rw [← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

private theorem multiples {a : ℕ} (ha : 0 < a) (m : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ range (a*m) with a ∣ n, f n) = ∑ t ∈ range m, f (a*t) := by
  symm
  refine sum_bij (fun t _ => a*t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp ht) ha),
      dvd_mul_right _ _⟩
  · intro x _ y _ he
    exact Nat.eq_of_mul_eq_mul_left ha he
  · intro n hn
    obtain ⟨hn,⟨t,rfl⟩⟩ := mem_filter.mp hn
    exact ⟨t,mem_range.mpr (lt_of_mul_lt_mul_left (mem_range.mp hn) ha.le),rfl⟩

private theorem multiples_additive {a d k : ℕ} (hd : 0 < d) (hk : d.Coprime k)
    (ha : a ∈ d.divisors) :
    (∑ n ∈ range d with a ∣ n, additive d k n) = if a = d then 1 else 0 := by
  have ha' := Nat.pos_of_mem_divisors ha
  obtain ⟨m,hm⟩ := (Nat.mem_divisors.mp ha).1
  subst d
  have hm' : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hd
  have hmk : m.Coprime k := hk.of_dvd_left (dvd_mul_left _ _)
  have he : a = a*m ↔ m = 1 := by
    constructor
    · intro he
      exact Nat.eq_of_mul_eq_mul_left ha' (by rw [mul_one]; exact he.symm)
    · rintro rfl
      simp
  rw [multiples ha']
  simp only [he]
  rw [← complete hm' hmk]
  refine sum_congr rfl fun t _ => ?_
  simp only [additive,Nat.cast_mul]
  congr 1
  field_simp

private theorem unit_indicator {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (if d.Coprime n then (1:ℝ) else 0) =
      ∑ a ∈ d.divisors with a ∣ n, (moebius a:ℝ) := by
  have hg : 0 < d.gcd n := Nat.gcd_pos_of_pos_left n hd
  have hset : (d.divisors.filter (· ∣ n)) = (d.gcd n).divisors := by
    ext a
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,hg.ne'⟩,fun h => ⟨⟨h.1.1,hd.ne'⟩,h.1.2⟩⟩
  rw [hset]
  have h : (∑ a ∈ (d.gcd n).divisors, moebius a) =
      if d.gcd n = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  have he := congrArg (fun z : ℤ => (z:ℝ)) h
  simpa [Nat.Coprime] using he.symm

theorem gauss_principal {d k : ℕ} (hd : 0 < d) (hk : d.Coprime k) :
    (∑ n ∈ range d with d.Coprime n, additive d k n) = (moebius d:ℝ) := by
  have hu (n : ℕ) :
      (if d.Coprime n then additive d k n else 0) =
        ∑ a ∈ d.divisors, (moebius a:ℝ) * (if a ∣ n then additive d k n else 0) := by
    have he := congrArg (fun z : ℝ => z * additive d k n) (unit_indicator hd n)
    simpa only [sum_filter,sum_mul,ite_mul,mul_ite,one_mul,zero_mul,mul_zero] using he
  rw [sum_filter]
  simp_rw [hu]
  rw [sum_comm]
  have hh (a : ℕ) (ha : a ∈ d.divisors) :
      (∑ n ∈ range d, (moebius a:ℝ) * (if a ∣ n then additive d k n else 0)) =
      if a = d then (moebius a:ℝ) else 0 := by
    rw [← mul_sum,← sum_filter,multiples_additive hd hk ha,mul_ite,mul_one,mul_zero]
  refine Eq.trans (sum_congr rfl hh) ?_
  rw [sum_ite_eq',ite_eq_left (Nat.mem_divisors.mpr ⟨dvd_refl d,hd.ne'⟩)]

theorem gauss_centered {d k : ℕ} (hd : 0 < d) (hk : d.Coprime k) :
    (∑ n ∈ range d with d.Coprime n, (additive d k n - principal d)) = 0 := by
  rw [sum_sub_distrib,gauss_principal hd hk,sum_const,nsmul_eq_mul,
    ← Nat.totient_eq_card_coprime,principal,mul_div_cancel₀ _ (by
      exact_mod_cast (Nat.totient_pos.mpr hd).ne'),sub_self]

theorem omitted_power_bound {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 1 ≤ R) :
    (∑ n ∈ Icc 0 ⌊R⌋₊ with ¬d.Coprime n, Λ n) ≤
      (Real.log R / Real.log 2 + 1) * Real.log d := by
  let N := ⌈Real.log R / Real.log 2⌉₊
  let s := (Icc 0 ⌊R⌋₊).filter fun n => ¬d.Coprime n
  let u := s.filter (fun n => Λ n ≠ 0)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : (∑ n ∈ s, Λ n) = ∑ n ∈ u, Λ n := by
    symm
    refine sum_subset (filter_subset _ _) fun n hn hu => ?_
    exact not_not.mp fun h => hu (mem_filter.mpr ⟨hn,h⟩)
  have hsub : u ⊆ (d^N).divisors := by
    intro n hn
    obtain ⟨hs,hΛ⟩ := mem_filter.mp hn
    obtain ⟨hb,hc⟩ := mem_filter.mp hs
    have hpow := vonMangoldt_ne_zero_iff.mp hΛ
    obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    have hpd : p ∣ d := by
      by_contra hh
      exact hc ((hp.coprime_iff_not_dvd.mpr hh).symm.pow_right _)
    have hp' : 0 < p := hp.pos
    have hl : ((p^a:ℕ):ℝ) ≤ R :=
      (Nat.le_floor_iff (by linarith : 0 ≤ R)).mp (mem_Icc.mp hb).2
    have hla := Real.log_le_log (by positivity) hl
    rw [Nat.cast_pow,Real.log_pow] at hla
    have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num)
      (by exact_mod_cast hp.two_le)
    have han : (a:ℝ) ≤ Real.log R / Real.log 2 :=
      (le_div_iff₀ hlog).mpr ((mul_le_mul_of_nonneg_left hlp (Nat.cast_nonneg a)).trans hla)
    have han' : a ≤ N := by exact_mod_cast han.trans (Nat.le_ceil _)
    exact Nat.mem_divisors.mpr ⟨(pow_dvd_pow p han').trans (pow_dvd_pow_of_dvd hpd N),
      by positivity⟩
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
  rw [vonMangoldt_sum,Nat.cast_pow,Real.log_pow]
  exact mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hR) hlog.le)).le
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d from hd)))

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectanglePrincipal
section
noncomputable section

open Filter StrictPCE.SmoothLift

open ArithmeticFunction hiding log

open scoped Topology

namespace StrictPCE.Coefficient.Rectangle

def primeScale (T : ℝ) (i : Pair) := T * i.1 / (2*Real.pi*i.2)

lemma primeScale_bounds {T : ℝ} (hT : 1 < T) {i : Pair} (hi : i ∈ support T) :
    T / (2*Real.pi) ≤ primeScale T i ∧ primeScale T i ≤ T^2 := by
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  obtain ⟨_,⟨hd,hd₁,hd₂⟩,hk,_,hk₂⟩ := support_box hl hi
  have hdk : (i.2:ℝ) ≤ i.1 :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp (by linarith)
  have hdT : (i.1:ℝ) ≤ T :=
    (Real.log_le_log_iff (by positivity) ht).mp (by linarith)
  have hk' : (1:ℝ) ≤ i.2 := by exact_mod_cast (show 1 ≤ i.2 from hk)
  unfold primeScale
  constructor
  · field_simp
    exact hdk
  · have hπ : 1 ≤ 2*Real.pi * i.2 :=
      one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hk'
    exact (div_le_self (by positivity) hπ).trans (by rw [sq]; gcongr)

def CountLimit (N : ℝ → ℕ) : Prop :=
  Tendsto (fun T : ℝ => (N T:ℝ) / (T * Real.log T)) atTop (𝓝 (1/(2*Real.pi)))

def principalMass (g : ℝ → ℝ) (T : ℝ) (n : ℕ) :=
  (∑ i ∈ support T, (principal i.1)^2 * primeMass g (primeScale T i)) /
    ((n:ℝ) * Real.log T)

def boxAverage (v : ℝ → ℝ) (T : ℝ) :=
  (∑ i ∈ support T, arithWeight i * v (primeScale T i)) / (Real.log T)^2

lemma coeff_principal {i : Pair} (hs : Squarefree i.1)
    (hd : 0 < i.1) (hk : 0 < i.2) :
    arithWeight i = principal i.1 ^ 2 * i.1 / i.2 := by
  have he : mobiusWeight i.1 = principal i.1 * i.1 := by
    unfold mobiusWeight principal
    ring
  rw [← coeff_sq hs,coeff,he,div_pow,Real.sq_sqrt (by positivity)]
  field_simp

lemma coeff_ratio {i : Pair} (hd : 0 < i.1) (hk : 0 < i.2) :
    coeff i * Real.sqrt ((i.2:ℝ) / i.1) = principal i.1 := by
  have hratio := Real.sqrt_div (by positivity : 0 ≤ (i.2:ℝ)) (i.1:ℝ)
  rw [coeff,hratio,Real.sqrt_mul (by positivity : 0 ≤ (i.1:ℝ))]
  have he : mobiusWeight i.1 = principal i.1 * i.1 := by
    unfold mobiusWeight principal
    ring
  rw [he]
  field_simp
  rw [Real.sq_sqrt (by positivity)]

theorem principalMass_eq (g : ℝ → ℝ) {T : ℝ} (hT : 1 < T) (n : ℕ) :
    principalMass g T n =
      ((1/(2*Real.pi)) / ((n:ℝ) / (T * Real.log T))) *
        boxAverage (fun R => primeMass g R / R) T := by
  by_cases hn : n = 0
  · simp [hn,principalMass]
  have hn' := Nat.pos_of_ne_zero hn
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  simp only [principalMass,boxAverage,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨⟨hs,_,hk⟩,⟨hd,_⟩,_⟩ := support_box hl hi
  rw [coeff_principal hs hd hk]
  unfold primeScale
  field_simp

theorem boxAverage_bound {v : ℝ → ℝ} {a ε T : ℝ}
    (h : ∀ i ∈ support T, |v (primeScale T i) - a| ≤ ε) :
    |boxAverage v T - a * diagonal T| ≤ ε * diagonal T := by
  rw [boxAverage,diagonal,← mul_div_assoc,← sub_div,abs_div,
    abs_of_nonneg (sq_nonneg (Real.log T)),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i hi => ?_
  have hw : 0 ≤ arithWeight i := by unfold arithWeight pairWeight; positivity
  rw [mul_comm (arithWeight i),← sub_mul,abs_mul,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_right (h i hi) hw

theorem boxAverage_tendsto {v : ℝ → ℝ} {a : ℝ} (hv : Tendsto v atTop (𝓝 a)) :
    Tendsto (boxAverage v) atTop (𝓝 (a * A)) := by
  have h₀ : Tendsto (fun T => boxAverage v T - a * diagonal T) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have he : 0 < ε/2 := by positivity
    obtain ⟨R,hR⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hv (ε/2) he)
    filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop (R*(2*Real.pi)),
      diagonal_eventual (by norm_num : (0:ℝ) < 1/2)] with T hT hT' hD
    rw [Real.dist_eq,sub_zero]
    have ht := (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mpr hT'
    apply lt_of_le_of_lt (boxAverage_bound (ε := ε/2) (fun i hi => ?_))
    · rw [A_eq] at hD
      exact (mul_le_of_le_one_right he.le (by linarith : diagonal T ≤ 1)).trans_lt (by linarith)
    · have hx := hR (primeScale T i) (ht.trans (primeScale_bounds hT hi).1)
      rw [Real.dist_eq] at hx
      exact hx.le
  have hh := h₀.add (diagonal_tendsto.const_mul a)
  simpa only [sub_add_cancel,zero_add] using hh

theorem principalMass_tendsto {g : ℝ → ℝ} {N : ℝ → ℕ}
    (hg : ContDiff ℝ 1 g) (hN : CountLimit N) :
    Tendsto (fun T => principalMass g T (N T)) atTop (𝓝 (cutoffMass g * A)) := by
  have hπ : (1/(2*Real.pi) : ℝ) ≠ 0 := by positivity
  have hc := (tendsto_const_nhds (x := (1/(2*Real.pi) : ℝ))).div hN hπ
  rw [div_self hπ] at hc
  have hh := hc.mul (boxAverage_tendsto (primeMass_tendsto hg))
  rw [one_mul] at hh
  exact hh.congr' ((eventually_gt_atTop 1).mono fun _ hT => (principalMass_eq g hT _).symm)

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectangleFirst
section
noncomputable section

open Filter StrictPCE.SmoothLift

open ArithmeticFunction hiding log

open scoped Topology

namespace StrictPCE.Coefficient.Rectangle

def cutoff (g : ℝ → ℝ) (γ : ℕ → ℝ) (T : ℝ) (j : ℕ) := g (γ j / T)

def primeTwist (g : ℝ → ℝ) (i : Pair) (R : ℝ) :=
  ∑ n ∈ Finset.Icc 0 ⌊R⌋₊, g (n/R) * Λ n * additive i.1 i.2 n

def centeredTerm (g : ℝ → ℝ) (i : Pair) (R : ℝ) (n : ℕ) :=
  g (n/R) * Λ n * (additive i.1 i.2 n - principal i.1)

def unitSum (g : ℝ → ℝ) (i : Pair) (R : ℝ) :=
  ∑ n ∈ Finset.Icc 0 ⌊R⌋₊ with i.1.Coprime n, centeredTerm g i R n

def omittedSum (g : ℝ → ℝ) (i : Pair) (R : ℝ) :=
  ∑ n ∈ Finset.Icc 0 ⌊R⌋₊ with ¬i.1.Coprime n, centeredTerm g i R n

theorem twist_split (g : ℝ → ℝ) (i : Pair) (R : ℝ) :
    primeTwist g i R = principal i.1 * primeMass g R + (unitSum g i R + omittedSum g i R) := by
  rw [unitSum,omittedSum,Finset.sum_filter_add_sum_filter_not,
    primeTwist,primeMass,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by unfold centeredTerm; ring

def stationaryGap (g : ℝ → ℝ) (γ : ℕ → ℝ) (T : ℝ) (n : ℕ) (i : Pair) :=
  (twisted γ n (cutoff g γ T) (freq i)).re +
    Real.sqrt ((i.2:ℝ)/i.1) * primeTwist g i (primeScale T i)

def normalizedSum (T : ℝ) (n : ℕ) (F : Pair → ℝ) :=
  (∑ i ∈ support T, F i) / ((n:ℝ) * Real.log T)

def stationaryError (g : ℝ → ℝ) (γ : ℕ → ℝ) (T : ℝ) (n : ℕ) :=
  normalizedSum T n fun i => coeff i * stationaryGap g γ T n i

def unitError (g : ℝ → ℝ) (T : ℝ) (n : ℕ) :=
  normalizedSum T n fun i => principal i.1 * unitSum g i (primeScale T i)

def omittedError (g : ℝ → ℝ) (T : ℝ) (n : ℕ) :=
  normalizedSum T n fun i => principal i.1 * omittedSum g i (primeScale T i)

theorem meanRe_normalized (γ : ℕ → ℝ) (w : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    meanRe n w (test γ T) =
      normalizedSum T n (fun i => coeff i * (twisted γ n w (freq i)).re) := by
  rw [meanRe_eq,firstSum,Complex.re_sum,normalizedSum,Finset.sum_div,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  ring

theorem first_split (g : ℝ → ℝ) (γ : ℕ → ℝ) {T : ℝ} (hT : 1 < T) (n : ℕ) :
    meanRe n (cutoff g γ T) (test γ T) =
      -principalMass g T n + stationaryError g γ T n - unitError g T n - omittedError g T n := by
  rw [meanRe_normalized,stationaryError,unitError,omittedError,principalMass]
  simp only [normalizedSum,← neg_div,← add_div,← sub_div,← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hd,hk,_⟩ := support_coordinates hT hi
  rw [stationaryGap,twist_split,mul_add (coeff i),← mul_assoc (coeff i) (Real.sqrt _),
    coeff_ratio hd hk]
  ring

def FitsCutoff (g : ℝ → ℝ) : Prop := ∀ s ∈ Set.Icc (0:ℝ) 1, g s ∈ Set.Icc (0:ℝ) 1

theorem omittedSum_bound {g : ℝ → ℝ} (hg : FitsCutoff g) {i : Pair} (hd : 0 < i.1)
    {R : ℝ} (hR : 1 ≤ R) :
    |omittedSum g i R| ≤ 2 * ((Real.log R / Real.log 2 + 1) * Real.log i.1) := by
  have hR' := zero_lt_one.trans_le hR
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (omitted_power_bound hd hR)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
  have hx := hg ((n:ℝ)/R)
    ⟨by positivity,(div_le_one hR').mpr ((Nat.le_floor_iff hR'.le).mp hn')⟩
  have ha : |additive i.1 i.2 n - principal i.1| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    exact (add_le_add (Real.abs_cos_le_one _) (principal_abs _)).trans (by norm_num)
  rw [centeredTerm,abs_mul,abs_mul,abs_of_nonneg hx.1,
    abs_of_nonneg vonMangoldt_nonneg,mul_comm 2]
  exact mul_le_mul (mul_le_of_le_one_left vonMangoldt_nonneg hx.2) ha
    (abs_nonneg _) vonMangoldt_nonneg

def omittedConstant : ℝ := 2 * (2 / Real.log 2 + 1)

lemma omittedConstant_nonneg : 0 ≤ omittedConstant := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold omittedConstant
  positivity

lemma omitted_summand_bound {g : ℝ → ℝ} (hg : FitsCutoff g) {T : ℝ}
    (hT : 1 < T) (hl : 1 ≤ Real.log T) (ht : 2*Real.pi ≤ T)
    {i : Pair} (hi : i ∈ support T) :
    |principal i.1 * omittedSum g i (primeScale T i)| ≤ omittedConstant * (Real.log T)^2 := by
  obtain ⟨hlo,hhi⟩ := primeScale_bounds hT hi
  have hR := ((one_le_div (by positivity : 0 < 2*Real.pi)).mpr ht).trans hlo
  have hd := (support_coordinates hT hi).1
  have hd' : 0 ≤ Real.log i.1 := Real.log_nonneg (by exact_mod_cast (show 1 ≤ i.1 from hd))
  have h₁ := Real.log_le_log (zero_lt_one.trans_le hR) hhi
  rw [Real.log_pow,Nat.cast_ofNat] at h₁
  have h₂ := (support_box (Real.log_pos hT) hi).2.1.2.2
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₃ : Real.log (primeScale T i) / Real.log 2 + 1 ≤ (2/Real.log 2+1) * Real.log T := by
    have hq := div_le_div_of_nonneg_right h₁ hlog.le
    simp only [div_eq_mul_inv] at hq ⊢
    linarith only [hl,hq]
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (principal_abs i.1)).trans
  apply (omittedSum_bound hg hd hR).trans
  unfold omittedConstant
  rw [sq,mul_assoc 2,← mul_assoc (2/Real.log 2+1)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₃ (by linarith) hd' (by
    have := Real.log_pos hT
    positivity)) (by norm_num)

theorem normalized_bound {T C : ℝ} (hT : 1 < T) (hC : 0 ≤ C)
    {n : ℕ} (hn : T * Real.log T / 20 ≤ (n:ℝ)) (hD : diagonal T ≤ 1)
    {F : Pair → ℝ} (hF : ∀ i ∈ support T,
      |F i| ≤ C * T^(1/4:ℝ) * ((Real.log T)^2 + coeff i ^ 2)) :
    |normalizedSum T n F| ≤ 40 * C / T^(1/6:ℝ) := by
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have hn' : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hs : (∑ i ∈ support T, coeff i ^ 2) ≤ (Real.log T)^2 := by
    have he : (∑ i ∈ support T, coeff i ^ 2) = ∑ i ∈ support T, arithWeight i :=
      Finset.sum_congr rfl fun _ hi => coeff_sq (Finset.mem_filter.mp hi).2.1
    rw [he]
    exact (div_le_one (by positivity : 0 < (Real.log T)^2)).mp hD
  have hm : (∑ i ∈ support T, ((Real.log T)^2 + coeff i ^ 2)) ≤
      2 * T^(7/12:ℝ) * (Real.log T)^2 := by
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_right (support_card_le hT) (sq_nonneg (Real.log T))
    have h₂ := le_mul_of_one_le_left (sq_nonneg (Real.log T))
      (Real.one_le_rpow hT.le (by norm_num : (0:ℝ) ≤ 7/12))
    linarith only [h₁,h₂,hs]
  rw [normalizedSum,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)*Real.log T),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hs' := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hF)
  rw [← Finset.mul_sum] at hs'
  calc
    _ ≤ (C * T^(1/4:ℝ) * (2 * T^(7/12:ℝ) * (Real.log T)^2)) * T^(1/6:ℝ) :=
      mul_le_mul_of_nonneg_right (hs'.trans (mul_le_mul_of_nonneg_left hm (by positivity)))
        (by positivity)
    _ = 40 * C * (T * Real.log T / 20 * Real.log T) := by
      have hp : T^(1/4:ℝ) * T^(7/12:ℝ) * T^(1/6:ℝ) = T := by
        rw [← Real.rpow_add ht,← Real.rpow_add ht]
        norm_num
      linarith only [congrArg (fun z => 2 * C * (Real.log T)^2 * z) hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hl.le) (by positivity)

variable {N : ℝ → ℕ} {γ : ℕ → ℝ} {g : ℝ → ℝ}

lemma CountLimit.lower (hN : CountLimit N) :
    ∀ᶠ T : ℝ in atTop, T * Real.log T / 20 ≤ (N T:ℝ) := by
  have hπ : (1/20:ℝ) < 1/(2*Real.pi) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith [Real.pi_lt_four]
  unfold CountLimit at hN
  filter_upwards [hN.eventually (lt_mem_nhds hπ),eventually_gt_atTop 1] with T h hT
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have hh := (lt_div_iff₀ (by positivity : 0 < T*Real.log T)).mp h
  linarith only [hh]

theorem normalized_tendsto {C : ℝ} (hC : 0 ≤ C) (hN : CountLimit N)
    {F : ℝ → Pair → ℝ} (hF : ∀ᶠ T : ℝ in atTop, ∀ i ∈ support T,
      |F T i| ≤ C * T^(1/4:ℝ) * ((Real.log T)^2 + coeff i ^ 2)) :
    Tendsto (fun T => normalizedSum T (N T) (F T)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := 40*C)).div_atTop
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)))
  filter_upwards [eventually_gt_atTop 1,hN.lower,hF,
    diagonal_eventual (by norm_num : (0:ℝ) < 1/2)] with T hT hn hf hd
  rw [A_eq] at hd
  rw [Real.norm_eq_abs]
  exact normalized_bound hT hC hn (by linarith) hf

theorem omittedError_tendsto (hg : FitsCutoff g) (hN : CountLimit N) :
    Tendsto (fun T => omittedError g T (N T)) atTop (𝓝 0) := by
  unfold omittedError
  apply normalized_tendsto omittedConstant_nonneg hN
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (2*Real.pi),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T hT ht hl
  intro i hi
  refine (omitted_summand_bound hg hT hl ht hi).trans ?_
  exact mul_le_mul (le_mul_of_one_le_right omittedConstant_nonneg
    (Real.one_le_rpow hT.le (by norm_num : (0:ℝ) ≤ 1/4)))
    (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _) (mul_nonneg omittedConstant_nonneg
      (Real.rpow_nonneg (zero_le_one.trans hT.le) _))

def SingleTwist (g : ℝ → ℝ) (γ : ℕ → ℝ) (N : ℝ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ i ∈ support T,
    |stationaryGap g γ T (N T) i| ≤ C * T^(1/4:ℝ)

theorem stationaryError_tendsto (h : SingleTwist g γ N) (hN : CountLimit N) :
    Tendsto (fun T => stationaryError g γ T (N T)) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := h
  unfold stationaryError
  apply normalized_tendsto hC hN
  filter_upwards [h,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T ht hl
  intro i hi
  have he : |coeff i| ≤ (Real.log T)^2 + coeff i ^ 2 := by
    nlinarith only [(show 1 ≤ (Real.log T)^2 from one_le_pow₀ hl),sq_nonneg (|coeff i|-1),sq_abs (coeff i),sq_nonneg (coeff i)]
  rw [abs_mul,mul_comm]
  exact mul_le_mul (ht i hi) he (abs_nonneg _) ((abs_nonneg _).trans (ht i hi))

def centeredMean (g : ℝ → ℝ) (T : ℝ) :=
  (∑ i ∈ support T, principal i.1 * unitSum g i (primeScale T i)) /
    (T * (Real.log T)^2)

lemma unitError_eq {T : ℝ} (hT : 1 < T) (n : ℕ) :
    unitError g T n = centeredMean g T / ((n:ℝ)/(T * Real.log T)) := by
  by_cases hn : n = 0
  · simp [hn,unitError,normalizedSum]
  have hn' := Nat.pos_of_ne_zero hn
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  rw [unitError,normalizedSum,centeredMean]
  field_simp

theorem first_with_center (hg : ContDiff ℝ 1 g) (hb : FitsCutoff g)
    (hN : CountLimit N) (hs : SingleTwist g γ N) :
    Tendsto (fun T => meanRe (N T) (cutoff g γ T) (test γ T) + unitError g T (N T))
      atTop (𝓝 (-(cutoffMass g * A))) := by
  have hh := ((principalMass_tendsto hg hN).neg.add (stationaryError_tendsto hs hN)).sub
    (omittedError_tendsto hb hN)
  rw [add_zero,sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 1] with T hT
  rw [first_split g γ hT]
  ring

def CenteredLower (g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, -ε ≤ centeredMean g T

theorem first_moment_upper (hg : ContDiff ℝ 1 g) (hb : FitsCutoff g) (hN : CountLimit N)
    (hs : SingleTwist g γ N) (hu : CenteredLower g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, meanRe (N T) (cutoff g γ T) (test γ T) ≤ -(cutoffMass g * A) + ε := by
  have h := first_with_center hg hb hN hs
  filter_upwards [eventually_gt_atTop 1,hu (ε/40) (by positivity),hN.lower,
    h.eventually (gt_mem_nhds (show -(cutoffMass g * A) < -(cutoffMass g * A) + ε/2
      by linarith))] with T hT hl hn hh
  have ht := zero_lt_one.trans hT
  have hp := Real.log_pos hT
  have hm : 1/20 ≤ (N T:ℝ)/(T * Real.log T) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hn])
  have he : -(ε/2) ≤ unitError g T (N T) := by
    rw [unitError_eq hT,le_div_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
    linarith only [hl,mul_le_mul_of_nonneg_left hm hε.le]
  change _ + unitError g T (N T) < _ at hh
  linarith only [hh,he]

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectangleCutoff
section
noncomputable section

open Filter MeasureTheory

open scoped Topology

namespace StrictPCE.Coefficient.Rectangle

def window (σ s : ℝ) : ℝ :=
  Real.smoothTransition ((s - σ)/σ) * Real.smoothTransition ((1 - σ - s)/σ)

theorem window_smooth (σ : ℝ) {n : ℕ∞} : ContDiff ℝ n (window σ) := by
  have h₁ : ContDiff ℝ n (fun s : ℝ => (s - σ)/σ) :=
    (contDiff_id.sub contDiff_const).div_const _
  have h₂ : ContDiff ℝ n (fun s : ℝ => (1 - σ - s)/σ) :=
    (contDiff_const.sub contDiff_id).div_const _
  exact (Real.smoothTransition.contDiff.comp h₁).mul (Real.smoothTransition.contDiff.comp h₂)

theorem window_range (σ s : ℝ) : window σ s ∈ Set.Icc (0:ℝ) 1 := by
  unfold window
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),?_⟩
  exact (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

theorem window_fits (σ : ℝ) : FitsCutoff (window σ) := fun _ _ => window_range _ _

theorem window_support {σ : ℝ} (hσ : 0 < σ) :
    tsupport (window σ) ⊆ Set.Icc σ (1-σ) := by
  apply closure_minimal _ isClosed_Icc
  intro s hs
  change window σ s ≠ 0 at hs
  unfold window at hs
  constructor
  · by_contra! h
    exact hs (by rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hσ.le),zero_mul])
  · by_contra! h
    exact hs (by rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hσ.le),mul_zero])

theorem window_one {σ s : ℝ} (hσ : 0 < σ) (hs : s ∈ Set.Icc (2*σ) (1-2*σ)) :
    window σ s = 1 := by
  have h₁ : 1 ≤ (s - σ)/σ := (one_le_div hσ).mpr (by linarith only [hs.1])
  have h₂ : 1 ≤ (1 - σ - s)/σ := (one_le_div hσ).mpr (by linarith only [hs.2])
  rw [window,Real.smoothTransition.one_of_one_le h₁,
    Real.smoothTransition.one_of_one_le h₂,mul_one]

theorem window_C1 (σ : ℝ) : ContDiff ℝ 1 (window σ) :=
  window_smooth σ (n := 1)

theorem window_mass {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1/4) :
    1-4*σ ≤ cutoffMass (window σ) := by
  have hs : 2*σ ≤ 1-2*σ := by linarith
  have hm : ∀ᵐ s ∂volume.restrict (Set.Ioc (0:ℝ) 1), 0 ≤ window σ s :=
    Eventually.of_forall fun _ => (window_range _ _).1
  have hi := (window_C1 σ).continuous.intervalIntegrable (0:ℝ) 1 (μ := volume)
  apply le_trans _ (intervalIntegral.integral_mono_interval (by positivity : 0 ≤ 2*σ) hs
    (by linarith : 1-2*σ ≤ 1) hm hi)
  have he : (∫ s in (2*σ)..(1-2*σ), window σ s) = ∫ _ in (2*σ)..(1-2*σ), (1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs'
    rw [Set.uIcc_of_le hs] at hs'
    exact window_one hσ hs'
  rw [he,intervalIntegral.integral_const,smul_eq_mul]
  linarith

theorem window_weights (σ : ℝ) (γ : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    Weights n (cutoff (window σ) γ T) := fun _ _ => window_range _ _

def width (n : ℕ) : ℝ := 1 / ((n:ℝ)+4)

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem width_le (n : ℕ) : width n ≤ 1/4 :=
  one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem width_tendsto : Tendsto width atTop (𝓝 0) :=
  (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_atTop_add_const_right atTop (4:ℝ) tendsto_natCast_atTop_atTop)

def smoothWeight (γ : ℕ → ℝ) (n : ℕ) (T : ℝ) := cutoff (window (width n)) γ T

variable {γ : ℕ → ℝ} {N : ℝ → ℕ} {δ : ℝ}

def WindowStationary (γ : ℕ → ℝ) (N : ℝ → ℕ) : Prop :=
  ∀ n : ℕ, SingleTwist (window (width n)) γ N

def WindowArithmetic : Prop :=
  ∀ n : ℕ, CenteredLower (window (width n))

def WindowShift (γ : ℕ → ℝ) (N : ℝ → ℕ) (δ : ℝ) : Prop :=
  ∀ n : ℕ, Tendsto (fun T => translate (N T) (unitPhase γ δ T)
    (smoothWeight γ n T) (test γ T)) atTop (𝓝 0)

theorem window_first_upper (hN : CountLimit N) (hs : WindowStationary γ N)
    (ha : WindowArithmetic) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ T in atTop,
      meanRe (N T) (smoothWeight γ n T) (test γ T) ≤ -A + ε := by
  filter_upwards [width_tendsto.eventually (gt_mem_nhds hε)] with n hn
  have hb := window_mass (width_pos n) (width_le n)
  filter_upwards [first_moment_upper (window_C1 _) (window_fits _) hN (hs n) (ha n)
    (by positivity : 0 < ε / 2)] with T ht
  apply ht.trans
  rw [A_eq]
  change width n < ε at hn
  linarith

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.CurvedScale
section
noncomputable section

open Real Set Filter Finset

open ArithmeticFunction hiding log

open StrictPCE.Coefficient.Rectangle StrictPCE.SmoothLift

namespace StrictPCE.Curved

lemma length_pos {T X : ℝ} (hT : 0 < T) (hX : 0 < X) : 0 < length T X := by
  unfold length
  positivity

lemma length_eq {T X R : ℝ} (hX : 0 < X) (hr : R = length T X) :
    2*π*X*R = T := by
  rw [hr,length,mul_div_cancel₀ _ (by positivity)]

lemma length_sqrt {T X R : ℝ} (hX : 0 < X) (hr : R = length T X) :
    √X * √R = √(T/(2*π)) := by
  rw [← Real.sqrt_mul hX.le]
  congr 1
  rw [hr,length]
  field_simp

namespace Window

variable (w : Window)

lemma length_point {T X R : ℝ} (hX : 0 < X) (hR : 0 < R) (hr : R = length T X)
    (t : ℝ) {y : ℝ} (hy : 0 < y) :
    R * (w.amplitude X R (R*y) / √(R*y) * cos (t*log (R*y))) =
      √(T/(2*π)) * (w.base y * cos (T*y) * cos (t*log (R*y))) := by
  rw [amplitude,base,mul_div_cancel_left₀ _ hR.ne',Real.sqrt_mul hR.le,
    ← mul_assoc (2*π*X), length_eq hX hr,← length_sqrt hX hr]
  have hs := Real.sq_sqrt hR.le
  field_simp
  grind

theorem cosine_eq {T X R : ℝ} (hX : 0 < X) (hR : 0 < R) (hr : R = length T X)
    (h : 1 < w.a*R) (t : ℝ) :
    2 * (w.test X hR h).cosine t = w.kernel T R t := by
  change 2 * (∫ x in w.a*R..R, w.amplitude X R x / √x * cos (t*log x)) = _
  have hi := intervalIntegral.smul_integral_comp_mul_left
    (a := w.a) (b := 1) (fun x => w.amplitude X R x / √x * cos (t*log x)) R
  rw [mul_one,mul_comm R w.a,smul_eq_mul] at hi
  rw [kernel,← hi,mul_assoc]
  apply congrArg (2 * ·)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le w.small.le] at hy
  exact w.length_point hX hR hr t (w.pos.trans_le hy.1)

lemma sum_eq {R : ℝ} (hR : 0 < R) (h : 1 < w.a*R) (i : Pair) :
    (∑ n ∈ range (⌊R⌋₊+1), Λ n * ((w.test ((i.2:ℝ)/i.1) hR h).eval n).re) =
      √((i.2:ℝ)/i.1) * primeTwist w.g i R := by
  have hf : range (⌊R⌋₊+1) = Finset.Icc 0 ⌊R⌋₊ := by
    ext n
    simp
  rw [hf,primeTwist,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [w.eval_test,amplitude,additive,
    show 2*π*((i.2:ℝ)/i.1)*n = 2*π*((i.2:ℝ)*n/i.1) by ring]
  ring

def ofWidth {σ : ℝ} (hσ : 0 < σ) (hs : σ ≤ 1/4) : Window where
  g := window σ
  a := σ/2
  pos := by positivity
  small := by linarith
  smooth := window_smooth σ (n := 2)
  bounds := window_range _
  supp := fun _ hx =>
    ⟨by linarith [(window_support hσ hx).1], by linarith [(window_support hσ hx).2]⟩

end Window

end StrictPCE.Curved
end
end

-- PrimeError.ReflectedScale
section
noncomputable section

open Real Set Filter

namespace StrictPCE.Curved

lemma inverse_length {T Y S : ℝ} (hs : S = reciprocalScale T Y) :
    S⁻¹ = length T Y := by
  rw [hs,reciprocalScale,inv_div,length]

lemma reciprocal_mul {T Y S : ℝ} (hT : 0 < T) (hs : S = reciprocalScale T Y) :
    T*S = 2*π*Y := by
  rw [hs,reciprocalScale,mul_div_cancel₀ _ hT.ne']

theorem invert_integral {S a : ℝ} (hS : 0 < S) (ha : 0 < a) (hl : a ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ x, 0 < x → ContinuousAt f x) :
    (∫ x in S..S/a, f x) = ∫ y in a..1, S/y^2 * f (S/y) := by
  have hd (y : ℝ) (hy : y ∈ uIcc a 1) :
      HasDerivAt (fun z : ℝ => S/z) (-(S/y^2)) y := by
    rw [uIcc_of_le hl] at hy
    simpa [neg_div] using! (hasDerivAt_const y S).div (hasDerivAt_id' y) (ha.trans_le hy.1).ne'
  have hc : ContinuousOn (fun y : ℝ => -(S/y^2)) (uIcc a 1) := by
    rw [uIcc_of_le hl]
    refine (continuousOn_const.div (continuousOn_id.pow 2) ?_).neg
    exact fun _ hy => pow_ne_zero _ (ha.trans_le hy.1).ne'
  have h := intervalIntegral.integral_deriv_smul_comp' (g := f) hd hc (by
    rintro _ ⟨y,hy,rfl⟩
    rw [uIcc_of_le hl] at hy
    exact (hf _ (div_pos hS (ha.trans_le hy.1))).continuousWithinAt)
  simp only [smul_eq_mul,Function.comp_apply,neg_mul,intervalIntegral.integral_neg,div_one] at h
  rw [intervalIntegral.integral_symm,← h,neg_neg]

namespace Window

variable (w : Window) {T Y S y : ℝ}

lemma reflected_identity (q : ℝ) (hT : 0 < T) (hS : 0 < S) (hs : S = reciprocalScale T Y)
    (hy : 0 < y) :
    w.reflected Y S q (S/y) = √Y / (S/y) * w.g y * cos (T*y+q) := by
  have he : 2*π*(Y/(S/y)) = T*y := by
    rw [div_div_eq_mul_div,← mul_div_assoc,← mul_assoc,← reciprocal_mul hT hs]
    field_simp
  rw [reflected,div_div_cancel₀ hS.ne',he]

lemma reflected_factor (hY : 0 < Y) (hS : 0 < S) (hs : S = reciprocalScale T Y)
    (hy : 0 < y) :
    S/y^2 * (√Y/(S/y)/√(S/y)) = √(T/(2*π)) / √y := by
  rw [← length_sqrt hY (inverse_length hs),sqrt_inv,sqrt_div hS.le]
  have he := Real.sq_sqrt hy.le
  field_simp
  grind

lemma reflected_log (t : ℝ) (hS : 0 < S) (hy : 0 < y) (hs : S = reciprocalScale T Y) :
    cos (t*log (S/y)) = cos (t*log (length T Y * y)) := by
  rw [← inverse_length hs, log_mul (by positivity) hy.ne',log_inv,log_div hS.ne' hy.ne',
    show t*(-log S + log y) = -(t*(log S-log y)) by ring,cos_neg]

end Window

end StrictPCE.Curved
end
end

-- PrimeError.CurvedMain
section
noncomputable section

open Filter Set Real MeasureTheory

open scoped Interval

namespace StrictPCE.Curved.Window

variable (w : StrictPCE.Curved.Window)

def slope : ℝ := ∫ y in w.a..1, |deriv w.g y|

lemma cont_deriv : Continuous (deriv w.g) :=
  w.smooth.continuous_deriv (by norm_num)

lemma slope_nonneg : 0 ≤ w.slope :=
  intervalIntegral.integral_nonneg w.small.le fun _ _ => abs_nonneg _

lemma oscillation (B : ℝ) :
    |B * ∫ y in w.a..1, w.g y * cos (B*y)| ≤ w.slope := by
  have hd (y : ℝ) : HasDerivAt (fun s => sin (B*s)) (cos (B*y)*B) y := by
    simpa only [mul_one] using ((hasDerivAt_id' y).const_mul B).sin
  have hg y := ((w.smooth.differentiable (by norm_num)) y).hasDerivAt
  have h₁ : IntervalIntegrable (deriv w.g) volume w.a 1 :=
    w.cont_deriv.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun y => cos (B*y)*B) volume w.a 1 :=
    (by fun_prop : Continuous (fun y : ℝ => cos (B*y)*B)).intervalIntegrable _ _
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := w.g) (u' := deriv w.g) (v := fun y => sin (B*y))
    (v' := fun y => cos (B*y)*B) (fun y _ => hg y) (fun y _ => hd y) h₁ h₂
  have hl : w.g w.a = 0 := (w.vanishes (fun h => lt_irrefl _ h.1)).eq_of_nhds
  have hr : w.g 1 = 0 := (w.vanishes (fun h => lt_irrefl _ h.2)).eq_of_nhds
  simp only [hl,hr,zero_mul,sub_zero,zero_sub] at hi
  simp_rw [← mul_assoc,intervalIntegral.integral_mul_const] at hi
  rw [mul_comm,hi,abs_neg]
  have hi' := intervalIntegral.norm_integral_le_integral_norm (μ := volume) w.small.le
    (f := fun y : ℝ => deriv w.g y * sin (B*y))
  simp only [Real.norm_eq_abs] at hi'
  apply hi'.trans
  have hi'' : Continuous (fun y : ℝ => |deriv w.g y * sin (B*y)|) :=
    (w.cont_deriv.mul (continuous_sin.comp (continuous_const.mul continuous_id))).abs
  exact intervalIntegral.integral_mono_on w.small.le
    (hi''.intervalIntegrable _ _)
    (w.cont_deriv.abs.intervalIntegrable _ _)
    (fun y _ => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))

lemma scaled {X R : ℝ} (hp : 0 < R) :
    (∫ x in w.a*R..R, w.amplitude X R x) =
      R * √X * (∫ y in w.a..1, w.g y * cos (2*π*X*R*y)) := by
  have h := intervalIntegral.smul_integral_comp_mul_right
    (a := w.a) (b := 1) (w.amplitude X R) R
  rw [one_mul,smul_eq_mul] at h
  rw [← h,mul_assoc,← intervalIntegral.integral_const_mul (√X)]
  apply congrArg (R * ·)
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [amplitude,mul_div_cancel_right₀ _ hp.ne',
    show 2*π*X*(y*R) = 2*π*X*R*y by ring]
  ring

theorem main_bound {X R : ℝ} (hX : 0 < X) (hp : 0 < R) :
    |∫ x in w.a*R..R, w.amplitude X R x| ≤ (w.slope / (2*π)) / √X := by
  rw [w.scaled hp, le_div_iff₀ (sqrt_pos.mpr hX), le_div_iff₀ (by positivity)]
  have he (z : ℝ) : |R * √X * z| * √X * (2*π) = |2*π*X*R*z| := by
    rw [abs_mul,abs_mul (2*π*X*R),abs_of_pos (by positivity : 0 < R*√X),
      abs_of_pos (by positivity : 0 < 2*π*X*R)]
    linear_combination (R * |z| * (2*π)) * Real.sq_sqrt hX.le
  rw [he]
  exact w.oscillation _

lemma simple_trivial {X R : ℝ} (hX : X ≤ 1) (hp : 0 < R) (ha : 2 ≤ w.a*R) :
    2 * √X * (R - w.a*R) / (w.a*R)^3 ≤ 1 / w.a := by
  have h := w.pos
  have hn : 0 ≤ R - w.a*R := sub_nonneg.mpr (mul_le_of_le_one_left hp.le w.small.le)
  have hx := Real.sqrt_le_one.mpr hX
  have hl : 2 * √X * (R - w.a*R) ≤ 2 * R := by
    apply le_trans _ (show 2*1*R = 2*R by ring).le
    exact mul_le_mul (by gcongr) (sub_le_self _ (by positivity)) hn (by norm_num)
  refine (div_le_div_of_nonneg_right hl (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) h]
  have he := mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ (w.a*R)^2 by nlinarith) (show 0 ≤ w.a*R by positivity)
  linarith only [he]

end StrictPCE.Curved.Window
end
end

-- PrimeError.CurvedTwist
section
noncomputable section

open Real Filter Finset

open StrictPCE.Coefficient.Rectangle StrictPCE.Mellin StrictPCE.SmoothLift

namespace StrictPCE.Curved

def ratio (i : Pair) := (i.2:ℝ)/i.1

lemma ratio_length {T : ℝ} (hT : 1 < T) {i : Pair} (hi : i ∈ support T) :
    0 < ratio i ∧ ratio i ≤ 1 ∧ primeScale T i = length T (ratio i) ∧
    1 / √(ratio i) ≤ T^(1/4:ℝ) := by
  have hl := log_pos hT
  have ht := zero_lt_one.trans hT
  obtain ⟨_,⟨hd,hd₁,hd₂⟩,hk,_,hk₂⟩ := support_box hl hi
  have hdk : (i.2:ℝ) ≤ i.1 :=
    (log_le_log_iff (by positivity) (by positivity)).mp (by linarith)
  unfold ratio
  refine ⟨by positivity,(div_le_one (by positivity)).mpr hdk,?_,?_⟩
  · unfold primeScale length
    field_simp
  · have hk' : (1:ℝ) ≤ i.2 := by exact_mod_cast (show 1 ≤ i.2 from hk)
    have hr := (div_le_self (Nat.cast_nonneg _) hk').trans (support_coordinates hT hi).2.2.1
    rw [one_div,← sqrt_inv,inv_div]
    apply (sqrt_le_sqrt hr).trans
    rw [sqrt_eq_rpow,← rpow_mul ht.le]
    exact rpow_le_rpow_of_exponent_le hT.le (by norm_num)

namespace Window

variable (w : Window)

def PacketEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T in atTop, ∀ t : ℝ,
    ‖w.packet T t - w.lead T t‖ ≤ C * poisson T t

def projection (T X t : ℝ) := w.g (t/T) * cos (angle t + t*log X)

lemma projection_cut {T : ℝ} (hT : 0 < T) (X t : ℝ) (ht : T < t) :
    w.projection T X t = 0 := by
  have hu : t/T ∉ Set.Ioo w.a 1 :=
    fun h => (not_lt_of_ge ht.le) ((div_lt_one hT).mp h.2)
  rw [projection,(w.vanishes hu).eq_of_nhds,zero_mul]

lemma projection_sum (γ : ℕ → ℝ) (n : ℕ) (T : ℝ) (i : Pair) :
    (twisted γ n (cutoff w.g γ T) (freq i)).re =
      ∑ j ∈ range n, w.projection T (ratio i) (γ j) := by
  simp only [twisted,Complex.re_sum,Complex.re_ofReal_mul,cis_re,projection,ratio,cutoff,freq]

lemma error_of_packet {T X C : ℝ} (hT : 0 < T) (hX : 0 < X)
    (he : ∀ t : ℝ, ‖w.packet T t - w.lead T t‖ ≤ C * poisson T t)
    (t : ℝ) (ht : 0 < t) :
    |w.kernel T (length T X) t - w.projection T X t| ≤ 2*C * poisson T t := by
  apply (w.pointwise hT hX ht).trans
  apply (add_le_add (he t) (he (-t))).trans_eq
  simp only [poisson,neg_sq]
  ring

lemma support_length :
    ∀ᶠ T in atTop, ∀ i ∈ support T, 2 ≤ w.a * primeScale T i := by
  have ha := w.pos
  filter_upwards [eventually_gt_atTop (1:ℝ),
    eventually_ge_atTop (2/w.a * (2*π))] with T ht hT
  intro i hi
  rw [mul_comm,← div_le_iff₀ ha]
  exact ((le_div_iff₀ (by positivity : (0:ℝ)<2*π)).mpr hT).trans
    (primeScale_bounds ht hi).1

theorem envelope {C X T : ℝ} (hC : 0 ≤ C) (hT : 1 < T)
    (hx : 1 / √X ≤ T^(1/4:ℝ)) :
    2*C * (2*log T) + (w.slope/(2*π))/√X + 1/w.a ≤
      (16*C + w.slope/(2*π) + 1/w.a) * T^(1/4:ℝ) := by
  have ha := w.pos
  have hs := w.slope_nonneg
  have ht := zero_lt_one.trans hT
  have hl : log T ≤ 4 * T^(1/4:ℝ) :=
    (log_le_rpow_div ht.le (by norm_num : (0:ℝ) < 1/4)).trans_eq (by ring)
  have hg := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ w.slope/(2*π))
  have he := mul_le_mul_of_nonneg_left (one_le_rpow hT.le (by norm_num : (0:ℝ) ≤ 1/4))
    (by positivity : 0 ≤ 1/w.a)
  rw [mul_one_div] at hg
  rw [mul_one] at he
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add (by linarith only [mul_le_mul_of_nonneg_left hl hC]) hg) he

end Window

end StrictPCE.Curved
end
end

-- PrimeError.ReflectedPacket
section
noncomputable section

open Real Filter Set

open StrictPCE.Coefficient.Rectangle StrictPCE.Mellin

namespace StrictPCE.Curved.Window

variable (w : Window)

def kernelWith (T R t q : ℝ) : ℝ :=
  2 * √(T/(2*π)) * (∫ y in w.a..1, w.base y * cos (T*y+q) * cos (t*log (R*y)))

theorem kernelWith_eq (T t q : ℝ) {R : ℝ} (hR : 0 < R) :
    w.kernelWith T R t q =
      (w.packet T t * cis (q-(t*log R))).re + (w.packet T (-t) * cis (q+t*log R)).re := by
  rw [real_wave,real_wave,kernelWith,tint,tint,← mul_add,
    ← intervalIntegral.integral_add (w.tint_integrable _ _ _) (w.tint_integrable _ _ _),
    mul_comm 2, mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le w.small.le] at hy
  have hp := w.pos.trans_le hy.1
  have he : carrier T t y + (q - t * log R) = T*y+q-t*log (R*y) := by
    rw [carrier,log_mul hR.ne' hp.ne']
    ring
  have he' : carrier T (-t) y + (q + t * log R) = T*y+q+t*log (R*y) := by
    rw [carrier,log_mul hR.ne' hp.ne']
    ring
  rw [he,he',cos_sub,cos_add (T*y+q) (t*log (R*y))]
  ring

lemma leadWith_eq (q : ℝ) {T X t : ℝ} (hT : 0 < T) (hX : 0 < X) (ht : 0 < t) :
    (w.lead T t * cis (q-t*log (length T X))).re =
      w.g (t/T) * cos (angle t + t*log X + q) := by
  rw [lead,mul_assoc,← cis_add,Complex.re_ofReal_mul,cis_re]
  have he : saddle T t + (q-t*log (length T X)) = angle t + t*log X + q := by
    rw [saddle,angle,length,log_div ht.ne' hT.ne',log_div hT.ne' (by positivity),
      log_mul (by positivity) hX.ne',log_div ht.ne' (by positivity)]
    ring
  rw [he]

theorem pointwiseWith (q : ℝ) {T X t : ℝ} (hT : 0 < T) (hX : 0 < X) (ht : 0 < t) :
    |w.kernelWith T (length T X) t q - w.g (t/T) * cos (angle t + t*log X + q)| ≤
      ‖w.packet T t - w.lead T t‖ + ‖w.packet T (-t) - w.lead T (-t)‖ := by
  rw [kernelWith_eq _ _ _ _ (by unfold length; positivity), ← w.leadWith_eq q hT hX ht, add_sub_right_comm]
  apply (abs_add_le _ _).trans
  refine add_le_add (twist_gap _ _ _) ?_
  simpa only [w.lead_negative hT ht, zero_mul,Complex.zero_re,sub_zero] using
    twist_gap (w.packet T (-t)) (w.lead T (-t)) (q+t*log (length T X))

def projectionWith (T X q t : ℝ) := w.g (t/T) * cos (angle t + t*log X + q)

lemma projectionWith_cut {T : ℝ} (hT : 0 < T) (X q t : ℝ) (ht : T < t) :
    w.projectionWith T X q t = 0 := by
  have hu : t/T ∉ Ioo w.a 1 :=
    fun h => (not_lt_of_ge ht.le) ((div_lt_one hT).mp h.2)
  rw [projectionWith,(w.vanishes hu).eq_of_nhds,zero_mul]

theorem error_of_rotation {T X C : ℝ} (hT : 0 < T) (hX : 0 < X)
    (he : ∀ t : ℝ, ‖w.packet T t - w.lead T t‖ ≤ C * poisson T t)
    (q t : ℝ) (ht : 0 < t) :
    |w.kernelWith T (length T X) t q - w.projectionWith T X q t| ≤
      2*C * poisson T t := by
  apply (w.pointwiseWith q hT hX ht).trans
  apply (add_le_add (he t) (he (-t))).trans_eq
  simp only [poisson,neg_sq]
  ring

end StrictPCE.Curved.Window
end
end

-- PrimeError.ReflectedCosine
section
noncomputable section

open Real Set

namespace StrictPCE.Curved.Window

variable (w : Window) {T Y S y : ℝ}

lemma reflected_point (q t : ℝ) (hT : 0 < T) (hY : 0 < Y)
    (hS : 0 < S) (hs : S = reciprocalScale T Y) (hy : 0 < y) :
    S/y^2 * (w.reflected Y S q (S/y) / √(S/y) * cos (t*log (S/y))) =
      √(T/(2*π)) * (w.base y * cos (T*y+q) * cos (t*log (length T Y * y))) := by
  rw [w.reflected_identity q hT hS hs hy, reflected_log t hS hy hs,base]
  linear_combination (w.g y * cos (T*y+q) * cos (t*log (length T Y * y))) *
    reflected_factor hY hS hs hy

theorem reflected_cosine (q t : ℝ) (hT : 0 < T) (hY : 0 < Y)
    (h : 1 < S) (hs : S = reciprocalScale T Y) :
    2 * (w.reciprocalTest Y q h).cosine t = w.kernelWith T (length T Y) t q := by
  have hp := zero_lt_one.trans h
  have hc (x : ℝ) (hx : 0 < x) : ContinuousAt
      (fun z => w.reflected Y S q z / √z * cos (t*log z)) x :=
    ((w.reflected_smooth Y S q hx).continuousAt.div continuous_sqrt.continuousAt
      (sqrt_pos.mpr hx).ne').mul (continuous_cos.continuousAt.comp
        (continuousAt_const.mul (continuousAt_log hx.ne')))
  change 2 * (∫ x in S..S/w.a, w.reflected Y S q x / √x * cos (t*log x)) = _
  rw [kernelWith,invert_integral hp w.pos w.small.le hc,mul_assoc]
  apply congrArg (2 * ·)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le w.small.le] at hy
  exact w.reflected_point q t hT hY hp hs (w.pos.trans_le hy.1)

end StrictPCE.Curved.Window
end
end

-- PrimeError.RectangleTranslate
section
noncomputable section

open Filter

open ArithmeticFunction hiding log

open scoped Topology

namespace StrictPCE.Coefficient.Rectangle

def shiftedTerm (g : ℝ → ℝ) (T y : ℝ) (n : ℕ) : ℂ :=
  ↑(Λ n / (n:ℝ) * g (2 * Real.pi * (y / n) / T)) *
    Complex.exp (↑(2 * Real.pi * (y / n)) * Complex.I)

def shiftedPrime (g : ℝ → ℝ) (T y : ℝ) : ℂ := ∑' n : ℕ, shiftedTerm g T y n

def shiftedMain (g : ℝ → ℝ) (T x : ℝ) : ℂ :=
  ∑ i ∈ support T, (principal i.1:ℂ) * shiftedPrime g T (x * ((i.2:ℝ) / i.1))

def TranslatedArithmetic (g : ℝ → ℝ) (δ : ℝ) : Prop :=
  Tendsto (fun T : ℝ => Real.sqrt (T^(2+δ)) / T * ‖shiftedMain g T (T^(2+δ))‖)
    atTop (𝓝 0)

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.ReflectedPrime
section
noncomputable section

open Filter Real Finset

open ArithmeticFunction hiding log

open StrictPCE.Coefficient.Rectangle

namespace StrictPCE.Curved.Window

variable (w : Window) {T Y S : ℝ}

lemma shiftedTerm_eq (hs : S = reciprocalScale T Y) (n : ℕ) :
    shiftedTerm w.g T Y n =
      (↑(Λ n / (n:ℝ) * w.g (S/n)) : ℂ) * cis (2*π*(Y/n)) := by
  rw [shiftedTerm,hs,reciprocalScale,cis,show 2*π*(Y/n)/T = 2*π*Y/T/n by ring]

lemma shifted_finite (hS : 0 < S) (hs : S = reciprocalScale T Y) :
    shiftedPrime w.g T Y = ∑ n ∈ range (⌊S/w.a⌋₊+1), shiftedTerm w.g T Y n := by
  apply tsum_eq_sum
  intro n hn
  have hlo : ⌊S/w.a⌋₊ < n := Nat.lt_of_succ_le (le_of_not_gt (mt mem_range.mpr hn))
  have hu := Nat.lt_of_floor_lt hlo
  have hn' := (div_pos hS w.pos).trans hu
  have h : S/n ∉ Set.Ioo w.a 1 := by
    intro hx
    have h₁ := (div_lt_iff₀ w.pos).mp hu
    have h₂ := (lt_div_iff₀ hn').mp hx.1
    rw [mul_comm] at h₂
    exact h₁.not_ge h₂.le
  simp [w.shiftedTerm_eq hs,(w.vanishes h).eq_of_nhds]

theorem reflected_prime (q : ℝ) (h : 1 < S) (hs : S = reciprocalScale T Y) :
    (∑ n ∈ range (⌊S/w.a⌋₊+1), Λ n * ((w.reciprocalTest Y q h).eval n).re) =
      (↑(√Y) * shiftedPrime w.g T Y * cis q).re := by
  rw [w.shifted_finite (zero_lt_one.trans h) hs,Finset.mul_sum,Finset.sum_mul,Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [w.eval_reciprocal _ _ h (Nat.cast_nonneg n),reflected,w.shiftedTerm_eq hs,
    mul_assoc (↑(√Y) : ℂ),mul_assoc _ (cis _) (cis _),← cis_add,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,cis_re]
  ring

lemma projectionWith_sum (γ : ℕ → ℝ) (n : ℕ) (T Y q : ℝ) :
    (twisted γ n (cutoff w.g γ T) (log Y) * cis q).re =
      ∑ j ∈ range n, w.projectionWith T Y q (γ j) := by
  simp only [twisted,Finset.sum_mul,Complex.re_sum,mul_assoc,← cis_add,
    Complex.re_ofReal_mul,cis_re,projectionWith,cutoff]

end StrictPCE.Curved.Window
end
end

-- PrimeError.ReflectedMain
section
noncomputable section

open Real Filter Set MeasureTheory

open StrictPCE.Oscillatory

namespace StrictPCE.Curved.Window

variable (w : Window)

def quotient (y : ℝ) := w.g y / y

def variation : ℝ := ∫ y in w.a..1, |deriv w.quotient y|

lemma quotient_regular : (Jet.ofFun w.quotient).Regular w.a 1 :=
  Jet.regular_of_contDiff fun _ hy =>
    w.smooth.contDiffAt.div contDiffAt_id (w.pos.trans_le hy.1).ne'

lemma variation_nonneg : 0 ≤ w.variation :=
  intervalIntegral.integral_nonneg w.small.le fun _ _ => abs_nonneg _

lemma reciprocal_oscillation (T q : ℝ) :
    |T * ∫ y in w.a..1, w.quotient y * cos (T*y+q)| ≤ w.variation := by
  have hd (y : ℝ) : HasDerivAt (fun s => sin (T*s+q)) (cos (T*y+q)*T) y := by
    simpa only [mul_one] using (((hasDerivAt_id' y).const_mul T).add_const q).sin
  have he : ContinuousOn (deriv w.quotient) (Icc w.a 1) := w.quotient_regular.cd
  have h₁ : IntervalIntegrable (deriv w.quotient) volume w.a 1 :=
    he.intervalIntegrable_of_Icc w.small.le
  have h₂ : IntervalIntegrable (fun y => cos (T*y+q)*T) volume w.a 1 :=
    (by fun_prop : Continuous (fun y : ℝ => cos (T*y+q)*T)).intervalIntegrable _ _
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := w.quotient) (u' := deriv w.quotient) (v := fun y => sin (T*y+q))
    (v' := fun y => cos (T*y+q)*T) (by
      rw [uIcc_of_le w.small.le]
      exact w.quotient_regular.first) (fun y _ => hd y) h₁ h₂
  have hl : w.quotient w.a = 0 := by
    rw [quotient,(w.vanishes (fun h => lt_irrefl _ h.1)).eq_of_nhds,zero_div]
  have hr : w.quotient 1 = 0 := by
    rw [quotient,(w.vanishes (fun h => lt_irrefl _ h.2)).eq_of_nhds,zero_div]
  simp only [hl,hr,zero_mul,sub_zero,zero_sub] at hi
  simp_rw [← mul_assoc,intervalIntegral.integral_mul_const] at hi
  rw [mul_comm,hi,abs_neg]
  have hi' := intervalIntegral.norm_integral_le_integral_norm (μ := volume) w.small.le
    (f := fun y : ℝ => deriv w.quotient y * sin (T*y+q))
  simp only [Real.norm_eq_abs] at hi'
  apply hi'.trans
  have hi'' : ContinuousOn (fun y : ℝ => |deriv w.quotient y * sin (T*y+q)|) (Icc w.a 1) :=
    (he.mul (by fun_prop : Continuous (fun y : ℝ => sin (T*y+q))).continuousOn).abs
  exact intervalIntegral.integral_mono_on w.small.le
    (hi''.intervalIntegrable_of_Icc w.small.le) (he.abs.intervalIntegrable_of_Icc w.small.le)
    (fun y _ => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))

variable {T Y S : ℝ}

theorem reciprocal_main (q : ℝ) (hT : 0 < T) (hS : 0 < S) (hs : S = reciprocalScale T Y) :
    |∫ x in S..S/w.a, w.reflected Y S q x| ≤ √Y / T * w.variation := by
  have he : (∫ x in S..S/w.a, w.reflected Y S q x) =
      √Y * (∫ y in w.a..1, w.quotient y * cos (T*y+q)) := by
    rw [invert_integral hS w.pos w.small.le
        (fun _ hx => (w.reflected_smooth Y S q hx).continuousAt),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le w.small.le] at hy
    have hp := w.pos.trans_le hy.1
    rw [w.reflected_identity q hT hS hs hp,quotient]
    field_simp
  rw [he,abs_mul,abs_of_nonneg (sqrt_nonneg _),div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  rw [le_div_iff₀ hT,mul_comm]
  simpa only [abs_mul,abs_of_pos hT] using w.reciprocal_oscillation T q

theorem reciprocal_trivial (hS : 0 < S) (h₁ : 1 ≤ S) (ht : T ≤ S^2) (hT : 0 < T) :
    2 * (√Y / S) * (S/w.a - S) / S^3 ≤ √Y / T * (2/w.a) := by
  have ha := w.pos
  have h₂ : T ≤ S^3 := ht.trans (pow_le_pow_right₀ h₁ (by decide))
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_self _ hS.le) (by positivity)) (by positivity))
  rw [show 2 * (√Y / S) * (S/w.a) / S^3 = √Y / S^3 * (2/w.a) by field_simp]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sqrt_nonneg _) hT h₂)
    (by positivity)

end StrictPCE.Curved.Window
end
end

-- integration.ReflectedFormula
section
noncomputable section

open Real Filter Finset

open StrictPCE.Coefficient.Rectangle StrictPCE.Mellin

namespace StrictPCE.Curved.Window

variable (w : Window) {T Y S : ℝ}

theorem reciprocal_formula (hRH : RiemannHypothesis) (q : ℝ)
    (hT : 0 < T) (hY : 0 < Y) (ha : 2 ≤ S) (hs : S = reciprocalScale T Y)
    (ht : T ≤ S^2) :
    Summable (fun j => w.kernelWith T (length T Y) (xiOrdinate j) q) ∧
    |(↑(√Y) * shiftedPrime w.g T Y * cis q).re +
        ∑' j, w.kernelWith T (length T Y) (xiOrdinate j) q| ≤
      √Y / T * (w.variation + 2/w.a) := by
  have h : 1 < S := by linarith
  have hp := zero_lt_one.trans h
  let s := w.reciprocalTest Y q h
  obtain ⟨hc,_,he⟩ := sampled_formula s hRH (w.real_reciprocal Y q h)
  have hh (t : ℝ) : 2 * s.cosine t = w.kernelWith T (length T Y) t q :=
    w.reflected_cosine q t hT hY h hs
  refine ⟨(hc.mul_left 2).congr (fun j => hh (xiOrdinate j)),?_⟩
  have hpr : primeSum s = (↑(√Y) * shiftedPrime w.g T Y * cis q).re :=
    w.reflected_prime q h hs
  have hq : 2 * samples s xiOrdinate = ∑' j, w.kernelWith T (length T Y) (xiOrdinate j) q := by
    rw [samples,← tsum_mul_left]
    exact tsum_congr fun _ => hh _
  have hm : |mainTerm s| ≤ √Y / T * w.variation := w.reciprocal_main q hT hp hs
  have hz : |residue s| ≤ √Y / T * (2/w.a) := by
    refine (residue_bound s (M := √Y / S) ha ?_).trans (w.reciprocal_trivial hp h.le ht hT)
    intro x hx
    change ‖(w.reflected Y S q x:ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact w.reflected_bound _ _ hp hx.1
  rw [← hq,← hpr,he,mul_add]
  exact (abs_sub _ _).trans (add_le_add hm hz)

theorem rotated_twist (hRH : RiemannHypothesis) (q : ℝ)
    (hT : 3 ≤ T) (hl : 1 ≤ log T) (hY : 0 < Y) (ha : 2 ≤ S)
    (hs : S = reciprocalScale T Y) (ht : T ≤ S^2) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ t : ℝ, ‖w.packet T t - w.lead T t‖ ≤ C * poisson T t) :
    |((twisted xiOrdinate (xiCount T) (cutoff w.g xiOrdinate T) (log Y) +
        ↑(√Y) * shiftedPrime w.g T Y) * cis q).re| ≤
      2*C*(2*log T) + √Y / T * (w.variation + 2/w.a) := by
  have hp : 0 < T := by linarith
  obtain ⟨hsum,hbound⟩ := w.reciprocal_formula hRH q hp hY ha hs ht
  have herr := summed_error (f := fun t => w.kernelWith T (length T Y) t q)
    hRH hT hl (by positivity : 0 ≤ 2*C) hsum (w.projectionWith T Y q)
    (w.projectionWith_cut hp _ _) (w.error_of_rotation hp hY he q)
  rw [add_mul,Complex.add_re,w.projectionWith_sum]
  have hu := (abs_add_le _ _).trans (add_le_add herr hbound)
  rw [show ∀ a b c : ℝ, a - b + (c + b) = a + c by intros; ring] at hu
  exact hu

end StrictPCE.Curved.Window
end
end

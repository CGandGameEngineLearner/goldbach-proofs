import Mathlib
import Conjectures.PrimeCountingError.StrictConstant.ExplicitFormula

-- Prime-counting error project. Strict coefficient bound under RH.

-- PrimeError.GridArithmetic
section
namespace StrictPCE.Coefficient

def weightNum (B d : ℕ) : ℕ := 4 * B ^ 2 * (4 * B + 2 * d + 1)

def weightDen (B d : ℕ) : ℕ := ((2 * B + d) * (2 * B + d + 1)) ^ 2

end StrictPCE.Coefficient
end

-- PrimeError.Coefficient
section
open MeasureTheory Set

open scoped Interval

namespace StrictPCE.Coefficient

noncomputable def weight (B d : ℕ) : ℝ :=
  (weightNum B d : ℝ) / weightDen B d

noncomputable def kernel (x : ℝ) : ℝ := 8 / (2 + x) ^ 3

noncomputable def point (B d : ℕ) : ℝ := (d : ℝ) / B

theorem point_zero (B : ℕ) : point B 0 = 0 := by simp [point]

theorem point_self {B : ℕ} (hB : 0 < B) : point B B = 1 := by
  unfold point
  exact div_self (by positivity)

theorem point_nonneg (B d : ℕ) : 0 ≤ point B d := by
  unfold point
  positivity

theorem point_mono (B : ℕ) : Monotone (point B) := by
  intro i j hij
  unfold point
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)

theorem kernel_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ kernel x := by
  unfold kernel
  positivity

theorem kernel_integrable {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable kernel volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro x hx
  have hx0 := ha.trans hx.1
  exact continuousWithinAt_const.div
    ((continuousWithinAt_const.add continuousWithinAt_id).pow 3) (by
       change (2 + x) ^ 3 ≠ 0
       positivity)

theorem kernel_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ => -4 / (2 + t) ^ 2) (kernel x) x := by
  have h₂ : HasDerivAt (fun t : ℝ => 2 + t) 1 x :=
    (hasDerivAt_id' x).const_add (2 : ℝ)
  convert (hasDerivAt_const x (-4 : ℝ)).fun_div (h₂.fun_pow 2)
    (by change (2 + x) ^ 2 ≠ 0; positivity) using 1
  unfold kernel
  norm_num
  field_simp
  ring

theorem kernel_integral {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, kernel x) = 4 / (2 + a) ^ 2 - 4 / (2 + b) ^ 2 := by
  have hder : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ => -4 / (2 + t) ^ 2) (kernel x) x := by
    rw [uIcc_of_le hab]
    exact fun x hx => kernel_deriv (ha.trans hx.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (kernel_integrable ha hab)]
  ring

theorem kernel_integral_unit : (∫ x in (0 : ℝ)..1, kernel x) = 5 / 9 := by
  rw [kernel_integral le_rfl zero_le_one]
  norm_num

theorem integral_row {B : ℕ} (hB : 0 < B) (d : ℕ) :
    (∫ x in point B d..point B (d+1), kernel x) = weight B d := by
  rw [kernel_integral (point_nonneg _ _) (point_mono B (Nat.le_succ d))]
  unfold point weight weightNum weightDen
  push_cast
  have h₁ : (2 : ℝ) * B + d ≠ 0 := by positivity
  have h₂ : (2 : ℝ) * B + d + 1 ≠ 0 := by positivity
  field_simp
  ring

def OnRows (B : ℕ) (gain : ℕ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ d < B, ∀ᵐ x ∂volume.restrict (Ioo (point B d) (point B (d+1))), gain d ≤ g x

theorem point_step (B d : ℕ) : point B d ≤ point B (d+1) :=
  point_mono B (Nat.le_succ d)

theorem point_top {B d : ℕ} (hd : d < B) : point B (d+1) ≤ 1 := by
  have hB := Nat.zero_lt_of_lt hd
  exact (point_mono B (show d+1 ≤ B from hd)).trans_eq (point_self hB)

theorem split_integral {B : ℕ} (hB : 0 < B) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    (∑ d ∈ Finset.range B, ∫ x in point B d..point B (d+1), f x) =
      ∫ x in (0 : ℝ)..1, f x := by
  have hint : ∀ d < B, IntervalIntegrable f volume (point B d) (point B (d+1)) := by
    intro d hd
    apply hf.mono_set
    rw [uIcc_of_le (point_step B d), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (point_nonneg _ _) (point_top hd)
  simpa only [point_zero, point_self hB] using
    intervalIntegral.sum_integral_adjacent_intervals (a := point B) hint

end StrictPCE.Coefficient
end

-- PrimeError.CoefficientFatou
section
open MeasureTheory Set Filter

open scoped Interval Topology

namespace StrictPCE.Coefficient

variable (γ : ℕ → ℝ) (N : ℝ → ℕ)

noncomputable def wave (L : ℝ) (n : ℕ) : ℝ :=
  ‖∑ j ∈ Finset.range n, Complex.exp (↑(L * γ j) * Complex.I)‖ / n

theorem wave_nonneg (L : ℝ) (n : ℕ) : 0 ≤ wave γ L n := by
  unfold wave
  positivity

theorem wave_le_one (L : ℝ) (n : ℕ) : wave γ L n ≤ 1 := by
  cases n with
  | zero => simp [wave]
  | succ n =>
    unfold wave
    rw [div_le_iff₀ (by positivity), one_mul]
    exact (norm_sum_le _ _).trans (by simp only [Complex.norm_exp_ofReal_mul_I,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, le_refl])

noncomputable def z (T α : ℝ) : ℝ := wave γ (α * Real.log T) (N T)

noncomputable def fixedDeficit (δ : ℝ) : ℝ :=
  1 - limsup (fun T => z γ N T (2 + δ)) atTop

noncomputable def height (y δ : ℝ) : ℝ := Real.exp (Real.log y / (2 + δ))

noncomputable def sampled (y δ : ℝ) : ℝ :=
  wave γ (Real.log y) (N (height y δ))

theorem sampled_eq (y : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    sampled γ N y δ = z γ N (height y δ) (2 + δ) := by
  unfold sampled z height
  rw [Real.log_exp, mul_div_cancel₀ _ (by positivity : 2 + δ ≠ 0)]

theorem height_tendsto {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun y => height y δ) atTop atTop :=
  Real.tendsto_exp_atTop.comp
    (Real.tendsto_log_atTop.atTop_div_const (show 0 < 2 + δ by positivity))

theorem sampled_measurable (hN : Monotone N) (y : ℝ) : Measurable (sampled γ N y) := by
  have h : Measurable (wave γ (Real.log y)) := Measurable.of_discrete
  have he : Measurable (height y) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.div (measurable_const.add measurable_id))
  exact h.comp (hN.measurable.comp he)

theorem sampled_nonneg (y δ : ℝ) : 0 ≤ sampled γ N y δ :=
  wave_nonneg γ _ _

theorem sampled_le_one (y δ : ℝ) : sampled γ N y δ ≤ 1 :=
  wave_le_one γ _ _

theorem clipped_tendsto {δ c : ℝ} (hδ : 0 ≤ δ) (hc : c ≤ fixedDeficit γ N δ) :
    Tendsto (fun y => min c (1 - sampled γ N y δ)) atTop (𝓝 c) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hlt : limsup (fun T => z γ N T (2 + δ)) atTop < 1 - b := by
      unfold fixedDeficit at hc
      linarith
    have hbound : ∀ᶠ T in atTop, z γ N T (2 + δ) ≤ 1 :=
      Eventually.of_forall fun _ => wave_le_one γ _ _
    have h := eventually_lt_of_limsup_lt hlt (isBoundedUnder_of_eventually_le hbound)
    filter_upwards [(height_tendsto hδ).eventually h] with y hy
    rw [sampled_eq γ N y hδ, lt_min_iff]
    exact ⟨hb, by linarith⟩
  · exact Eventually.of_forall fun _ => (min_le_left _ _).trans_lt hb

noncomputable def amplitude (y δ : ℝ) : ℝ :=
  kernel δ * sampled γ N y δ

noncomputable def deficit (y δ : ℝ) : ℝ :=
  kernel δ - amplitude γ N y δ

theorem amplitude_nonneg (y : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ amplitude γ N y δ :=
  mul_nonneg (kernel_nonneg hδ) (sampled_nonneg γ N _ _)

theorem amplitude_le_kernel (y : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    amplitude γ N y δ ≤ kernel δ :=
  mul_le_of_le_one_right (kernel_nonneg hδ) (sampled_le_one γ N _ _)

theorem deficit_nonneg (y : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ deficit γ N y δ :=
  sub_nonneg.mpr (amplitude_le_kernel γ N y hδ)

theorem amplitude_integrable (hN : Monotone N) (y : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable (amplitude γ N y) volume a b := by
  have hk := kernel_integrable ha hab
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  apply hk.1.mono' (hk.1.aestronglyMeasurable.mul
    (sampled_measurable γ N hN y).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with δ hδ
  have h := ha.trans hδ.1.le
  change ‖amplitude γ N y δ‖ ≤ kernel δ
  rw [Real.norm_of_nonneg (amplitude_nonneg γ N y h)]
  exact amplitude_le_kernel γ N y h

theorem deficit_integrable (hN : Monotone N) (y : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable (deficit γ N y) volume a b :=
  (kernel_integrable ha hab).sub (amplitude_integrable γ N hN y ha hab)

theorem truncation_le (hN : Monotone N) (y : ℝ) {U : ℝ} (hU : 1 ≤ U) :
    (∫ δ in (0 : ℝ)..U, amplitude γ N y δ) +
      (∫ δ in (0 : ℝ)..1, deficit γ N y δ) ≤ 1 - 4 / (2 + U) ^ 2 := by
  have h0 := amplitude_integrable γ N hN y le_rfl zero_le_one
  have h1 := amplitude_integrable γ N hN y zero_le_one hU
  have hk := kernel_integrable le_rfl zero_le_one
  have ht := intervalIntegral.integral_mono_on hU h1 (kernel_integrable zero_le_one hU)
    (fun _ hδ => amplitude_le_kernel γ N y (zero_le_one.trans hδ.1))
  rw [kernel_integral zero_le_one hU] at ht
  unfold deficit
  rw [← intervalIntegral.integral_add_adjacent_intervals h0 h1,
      intervalIntegral.integral_sub hk h0, kernel_integral_unit]
  linarith

noncomputable def cutoff (y : ℝ) : ℝ := Real.log y / Real.log 100 - 2

theorem cutoff_eventually : ∀ᶠ y in atTop, 1 ≤ cutoff y := by
  have h : 0 < Real.log 100 := Real.log_pos (by norm_num)
  filter_upwards [(Real.tendsto_log_atTop.atTop_div_const h).eventually
    (eventually_ge_atTop 3)] with y hy
  unfold cutoff
  linarith

noncomputable def truncatedIntegral (y : ℝ) : ℝ :=
  ∫ δ in (0 : ℝ)..cutoff y, amplitude γ N y δ

noncomputable def clipped (c y δ : ℝ) : ℝ :=
  min (kernel δ * c) (deficit γ N y δ)

theorem clipped_integrable (hN : Monotone N) (c y : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : IntegrableOn (clipped γ N c y) (Ioo a b) := by
  have hk := (kernel_integrable ha hab).mul_const c
  have hd := deficit_integrable γ N hN y ha hab
  exact (hk.1.mono_set Ioo_subset_Ioc_self).inf (hd.1.mono_set Ioo_subset_Ioc_self)

theorem clipped_kernel_tendsto {δ c : ℝ} (hδ : 0 ≤ δ) (hc : c ≤ fixedDeficit γ N δ) :
    Tendsto (fun y => clipped γ N c y δ) atTop (𝓝 (kernel δ * c)) := by
  have h := (clipped_tendsto γ N hδ hc).const_mul (kernel δ)
  simpa only [mul_min_of_nonneg _ _ (kernel_nonneg hδ), mul_sub, mul_one,
    clipped, deficit, amplitude] using h

noncomputable def clippedRow (B d : ℕ) (c y : ℝ) : ℝ :=
  ∫ δ in Ioo (point B d) (point B (d+1)), clipped γ N c y δ

theorem clippedRow_tendsto (hN : Monotone N) {B d : ℕ} (hB : 0 < B) {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ᵐ δ ∂volume.restrict (Ioo (point B d) (point B (d+1))),
      c ≤ fixedDeficit γ N δ) :
    Tendsto (clippedRow γ N B d c) atTop (𝓝 (weight B d * c)) := by
  have ha := point_nonneg B d
  have hab := point_step B d
  have he : weight B d * c =
      ∫ δ in Ioo (point B d) (point B (d+1)), kernel δ * c := by
    rw [← integral_row hB d, ← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (F := clipped γ N c)
    (fun δ => kernel δ * c) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun y =>
      (clipped_integrable γ N hN c y ha hab).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with δ hδ
    have hδ' := ha.trans hδ.1.le
    have hh : 0 ≤ clipped γ N c y δ := le_min
      (mul_nonneg (kernel_nonneg hδ') hc) (deficit_nonneg γ N y hδ')
    rw [Real.norm_of_nonneg hh]
    exact min_le_left _ _
  · exact ((kernel_integrable ha hab).mul_const c).1.mono_set Ioo_subset_Ioc_self
  · filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with δ hc' hδ
    exact clipped_kernel_tendsto γ N (ha.trans hδ.1.le) hc'

theorem clippedRow_le (hN : Monotone N) (B d : ℕ) (c y : ℝ) :
    clippedRow γ N B d c y ≤ ∫ δ in point B d..point B (d+1), deficit γ N y δ := by
  have ha := point_nonneg B d
  have hab := point_step B d
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact integral_mono (clipped_integrable γ N hN c y ha hab)
    ((deficit_integrable γ N hN y ha hab).1.mono_set Ioo_subset_Ioc_self)
    (fun _ => min_le_right _ _)

noncomputable def clippedSum (B : ℕ) (gain : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ d ∈ Finset.range B, clippedRow γ N B d (gain d) y

theorem clippedSum_tendsto (hN : Monotone N) {B : ℕ} {gain : ℕ → ℝ}
    (hgain : ∀ d < B, 0 ≤ gain d) (hrows : OnRows B gain (fixedDeficit γ N)) :
    Tendsto (clippedSum γ N B gain) atTop
      (𝓝 (∑ d ∈ Finset.range B, weight B d * gain d)) := by
  apply tendsto_finsetSum (f := fun d => clippedRow γ N B d (gain d))
  intro d hd'
  have hd := Finset.mem_range.mp hd'
  exact clippedRow_tendsto γ N hN (Nat.zero_lt_of_lt hd) (hgain d hd) (hrows d hd)

theorem clippedSum_le (hN : Monotone N) {B : ℕ} (hB : 0 < B)
    (gain : ℕ → ℝ) (y : ℝ) :
    clippedSum γ N B gain y ≤ ∫ δ in (0 : ℝ)..1, deficit γ N y δ := by
  rw [← split_integral hB (deficit_integrable γ N hN y le_rfl zero_le_one)]
  exact Finset.sum_le_sum fun d _ => clippedRow_le γ N hN B d (gain d) y

def IntegralEstimate (err : ℝ → ℝ) : Prop :=
  ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 0) ∧
    ∀ᶠ y in atTop, |err y| ≤ truncatedIntegral γ N y + r y

theorem truncatedIntegral_le (hN : Monotone N) {B : ℕ} (hB : 0 < B) (gain : ℕ → ℝ) :
    ∀ᶠ y in atTop, truncatedIntegral γ N y ≤ 1 - clippedSum γ N B gain y := by
  filter_upwards [cutoff_eventually] with y hy
  have h := truncation_le γ N hN y hy
  have hs := clippedSum_le γ N hN hB gain y
  have hx : 0 ≤ 4 / (2 + cutoff y) ^ 2 := by positivity
  unfold truncatedIntegral
  linarith

theorem abs_bounded (hN : Monotone N) {err : ℝ → ℝ} (hf : IntegralEstimate γ N err) :
    IsBoundedUnder (· ≤ ·) atTop (fun y => |err y|) := by
  obtain ⟨r, hr, he⟩ := hf
  refine isBoundedUnder_of_eventually_le (a := 2) ?_
  filter_upwards [cutoff_eventually, he, hr.eventually_lt_const zero_lt_one] with y hy hey hry
  have h := truncation_le γ N hN y hy
  have hd : 0 ≤ ∫ δ in (0 : ℝ)..1, deficit γ N y δ :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ hδ => deficit_nonneg γ N y hδ.1)
  have hx : 0 ≤ 4 / (2 + cutoff y) ^ 2 := by positivity
  unfold truncatedIntegral at hey
  linarith

theorem fatou_bound (hN : Monotone N) {err : ℝ → ℝ} (hf : IntegralEstimate γ N err)
    {B : ℕ} (hB : 0 < B) {gain : ℕ → ℝ}
    (hgain : ∀ d < B, 0 ≤ gain d) (hrows : OnRows B gain (fixedDeficit γ N)) :
    limsup (fun y => |err y|) atTop ≤
      1 - ∑ d ∈ Finset.range B, weight B d * gain d := by
  obtain ⟨r, hr, he⟩ := hf
  have htt := ((clippedSum_tendsto γ N hN hgain hrows).const_sub 1).add hr
  rw [add_zero] at htt
  have hu : ∀ᶠ y in atTop, |err y| ≤ 1 - clippedSum γ N B gain y + r y := by
    filter_upwards [truncatedIntegral_le γ N hN hB gain, he] with y hy hey
    exact hey.trans (add_le_add_left hy _)
  have hl : ∀ᶠ y in atTop, 0 ≤ |err y| := Eventually.of_forall fun _ => abs_nonneg _
  exact (limsup_le_limsup hu (isBoundedUnder_of_eventually_ge hl).isCoboundedUnder_le
    htt.isBoundedUnder_le).trans_eq htt.limsup_eq

end StrictPCE.Coefficient
end

-- PrimeError.OrdinateSum
section
open MeasureTheory Set Filter

open scoped Interval Topology

namespace StrictPCE.Coefficient

variable (γ : ℕ → ℝ) (N : ℝ → ℕ)

def Counts (γ : ℕ → ℝ) (N : ℝ → ℕ) : Prop :=
  ∀ (T : ℝ) (j : ℕ), j < N T ↔ γ j ≤ T

theorem Counts.monotone {γ : ℕ → ℝ} {N : ℝ → ℕ} (h : Counts γ N) : Monotone N := by
  intro S T hST
  by_contra! hlt
  exact (lt_irrefl (N T)) ((h T _).2 (((h S _).1 hlt).trans hST))

def CountBound (N : ℝ → ℕ) : Prop :=
  ∀ T : ℝ, 100 ≤ T → 2 * Real.pi * (N T : ℝ) ≤ T * Real.log T

noncomputable def phase (y : ℝ) (j : ℕ) : ℝ := Real.sin (Real.log y * γ j)

noncomputable def sinePrefix (y : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, phase γ y j

noncomputable def endHeight (y : ℝ) : ℝ := height y 0

noncomputable def stop (y T : ℝ) : ℝ := Real.log y / Real.log T - 2

noncomputable def density (y δ : ℝ) : ℝ := Real.log y / (2 + δ) ^ 2 / height y δ

noncomputable def gate (y T : ℝ) : ℝ → ℝ :=
  (Iic (stop y T)).indicator (density y)

noncomputable def scale (y : ℝ) : ℝ := 16 * Real.pi / Real.log y ^ 2

theorem abs_sinePrefix_le (y : ℝ) (n : ℕ) :
    |sinePrefix γ y n| ≤ (n : ℝ) * wave γ (Real.log y) n := by
  cases n with
  | zero => simp [sinePrefix]
  | succ n =>
    unfold wave
    rw [mul_div_cancel₀ _ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
    simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, sinePrefix, phase] using
      Complex.abs_im_le_norm (∑ j ∈ Finset.range (n+1),
        Complex.exp (↑(Real.log y * γ j) * Complex.I))

theorem endHeight_eq {y : ℝ} (hy : 0 < y) : endHeight y = Real.sqrt y := by
  unfold endHeight height
  rw [add_zero, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy, mul_one_div]

theorem height_pos (y δ : ℝ) : 0 < height y δ := Real.exp_pos _

theorem height_ge_iff {δ T : ℝ} (y : ℝ) (hδ : 0 ≤ δ) (hT : 1 < T) :
    T ≤ height y δ ↔ δ ≤ stop y T := by
  have hl := Real.log_pos hT
  unfold height stop
  rw [← Real.log_le_iff_le_exp (by linarith : 0 < T),
    le_div_iff₀ (by positivity : 0 < 2 + δ), le_sub_iff_add_le, le_div_iff₀ hl, add_comm δ, mul_comm (Real.log T)]

theorem height_stop {y T : ℝ} (hy : 1 < y) (hT : 1 < T) :
    height y (stop y T) = T := by
  have hl := Real.log_pos hy
  have hl' := Real.log_pos hT
  unfold height stop
  rw [add_sub_cancel, div_div_cancel₀ (by positivity : Real.log y ≠ 0)]
  exact Real.exp_log (by linarith)

theorem height_le_endHeight {y δ : ℝ} (hy : 1 < y) (hδ : 0 ≤ δ) :
    height y δ ≤ endHeight y := by
  unfold endHeight height
  rw [add_zero]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (Real.log_pos hy).le
    (by norm_num) (by linarith))

theorem height_ge_floor {y δ : ℝ} (hδ : δ ∈ Icc 0 (cutoff y)) :
    100 ≤ height y δ :=
  (height_ge_iff y hδ.1 (by norm_num : (1:ℝ) < 100)).mpr hδ.2

theorem stop_le_cutoff {y T : ℝ} (hy : 1 < y) (hT : 100 ≤ T) :
    stop y T ≤ cutoff y := by
  unfold stop cutoff
  apply sub_le_sub_right
  exact div_le_div_of_nonneg_left (Real.log_pos hy).le (Real.log_pos (by norm_num))
    (Real.log_le_log (by norm_num) hT)

theorem density_nonneg {y : ℝ} (hy : 1 < y) (δ : ℝ) : 0 ≤ density y δ :=
  div_nonneg (div_nonneg (Real.log_pos hy).le (sq_nonneg _)) (height_pos y δ).le

theorem density_deriv (y : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    HasDerivAt (fun t => (height y t)⁻¹) (density y δ) δ := by
  have h₂ : HasDerivAt (fun t : ℝ => 2 + t) 1 δ :=
    (hasDerivAt_id' δ).const_add (2 : ℝ)
  have he := ((hasDerivAt_const δ (Real.log y)).fun_div h₂
    (by change 2 + δ ≠ 0; positivity)).exp
  have ht := (height_pos y δ).ne'
  unfold density height at *
  convert he.inv ht using 1
  field_simp
  ring

theorem density_integrable (y : ℝ) {U : ℝ} (hU : 0 ≤ U) :
    IntervalIntegrable (density y) volume 0 U := by
  apply ContinuousOn.intervalIntegrable_of_Icc hU
  intro δ hδ
  have hδ' : 0 < 2 + δ := by linarith [hδ.1]
  unfold density height
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))

theorem gate_integrable {y : ℝ} (hy : 0 ≤ cutoff y) (T : ℝ) :
    IntervalIntegrable (gate y T) volume 0 (cutoff y) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
  exact (density_integrable y hy).1.indicator measurableSet_Iic

theorem gate_integral {y T : ℝ} (hy : 1 < y) (hT : 100 ≤ T) (ht : T ≤ endHeight y) :
    (∫ δ in (0 : ℝ)..cutoff y, gate y T δ) = T⁻¹ - (endHeight y)⁻¹ := by
  have hT' : 1 < T := by linarith
  have hu := (height_ge_iff y le_rfl hT').mp ht
  have hU := stop_le_cutoff hy hT
  unfold gate
  rw [intervalIntegral.integral_of_le (hu.trans hU), setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, inf_eq_right.mpr hU, ← intervalIntegral.integral_of_le hu]
  have hd : ∀ δ ∈ uIcc 0 (stop y T), HasDerivAt (fun t => (height y t)⁻¹) (density y δ) δ := by
    rw [uIcc_of_le hu]
    exact fun _ hδ => density_deriv y hδ.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (density_integrable y hu),
    height_stop hy hT']
  rfl

noncomputable def summand (y : ℝ) (j : ℕ) (δ : ℝ) : ℝ :=
  gate y (max 100 (γ j)) δ * phase γ y j

noncomputable def edgeSum (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N (endHeight y)),
    ((max 100 (γ j))⁻¹ - (endHeight y)⁻¹) * phase γ y j

theorem edge_integral (hN : Counts γ N) {y : ℝ} (hy : 1 < y) (hu : 0 ≤ cutoff y) :
    (∫ δ in (0 : ℝ)..cutoff y,
      ∑ j ∈ Finset.range (N (endHeight y)), summand γ y j δ) = edgeSum γ N y := by
  have hi : ∀ j ∈ Finset.range (N (endHeight y)),
      IntervalIntegrable (summand γ y j) volume 0 (cutoff y) :=
    fun j _ => (gate_integrable hu _).mul_const (phase γ y j)
  rw [intervalIntegral.integral_finsetSum hi]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have ht := (hN _ _).mp (Finset.mem_range.mp hj)
  have h100 : 100 ≤ endHeight y := height_ge_floor (show (0:ℝ) ∈ Icc 0 (cutoff y) from ⟨le_rfl, hu⟩)
  unfold summand
  rw [intervalIntegral.integral_mul_const, gate_integral hy (le_max_left _ _)
    (max_le h100 ht)]

theorem gate_iff (hN : Counts γ N) {y δ : ℝ} (hδ : δ ∈ Icc 0 (cutoff y)) (j : ℕ) :
    δ ∈ Iic (stop y (max 100 (γ j))) ↔ j < N (height y δ) := by
  rw [mem_Iic, ← height_ge_iff y hδ.1 (lt_max_of_lt_left (by norm_num : (1:ℝ) < 100)),
    max_le_iff, and_iff_right (height_ge_floor hδ), hN]

theorem edge_sum_eq (hN : Counts γ N) {y δ : ℝ} (hy : 1 < y)
    (hδ : δ ∈ Icc 0 (cutoff y)) :
    (∑ j ∈ Finset.range (N (endHeight y)), summand γ y j δ) =
      density y δ * sinePrefix γ y (N (height y δ)) := by
  have hs := Finset.range_mono (hN.monotone (height_le_endHeight hy hδ.1))
  rw [← Finset.sum_subset hs (f := fun j => summand γ y j δ) (by
    intro j _ hj
    have h := mt (gate_iff γ N hN hδ j).mp (mt Finset.mem_range.mpr hj)
    simp only [summand, gate, indicator_of_notMem h, zero_mul])]
  unfold sinePrefix
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := (gate_iff γ N hN hδ j).mpr (Finset.mem_range.mp hj)
  simp only [summand, gate, indicator_of_mem h]

theorem scale_nonneg (y : ℝ) : 0 ≤ scale y :=
  div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg _)

theorem scale_density_le (hb : CountBound N) {y δ : ℝ} (hy : 1 < y)
    (hδ : δ ∈ Icc 0 (cutoff y)) :
    scale y * density y δ * (N (height y δ) : ℝ) ≤ kernel δ := by
  have hL := Real.log_pos hy
  have hT := height_pos y δ
  have ha : 0 < 2 + δ := by linarith [hδ.1]
  have hc := hb _ (height_ge_floor hδ)
  have he : Real.log (height y δ) = Real.log y / (2 + δ) := Real.log_exp _
  rw [he] at hc
  calc
    _ = 8 / ((2 + δ) ^ 2 * height y δ * Real.log y) *
        (2 * Real.pi * (N (height y δ) : ℝ)) := by
      unfold scale density
      field_simp
      ring
    _ ≤ 8 / ((2 + δ) ^ 2 * height y δ * Real.log y) *
        (height y δ * (Real.log y / (2 + δ))) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = kernel δ := by
      unfold kernel
      field_simp

theorem edge_sum_le (hN : Counts γ N) (hb : CountBound N) {y δ : ℝ}
    (hy : 1 < y) (hδ : δ ∈ Icc 0 (cutoff y)) :
    scale y * |∑ j ∈ Finset.range (N (endHeight y)), summand γ y j δ| ≤
      amplitude γ N y δ := by
  rw [edge_sum_eq γ N hN hy hδ, abs_mul, abs_of_nonneg (density_nonneg hy δ), ← mul_assoc]
  have ha : 0 ≤ scale y * density y δ := mul_nonneg (scale_nonneg y) (density_nonneg hy δ)
  apply (mul_le_mul_of_nonneg_left (abs_sinePrefix_le γ y (N (height y δ))) ha).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (scale_density_le N hb hy hδ)
    (wave_nonneg γ (Real.log y) _)

theorem edgeSum_le (hN : Counts γ N) (hb : CountBound N) {y : ℝ} (hy : 1 < y)
    (hu : 0 ≤ cutoff y) : scale y * |edgeSum γ N y| ≤ truncatedIntegral γ N y := by
  rw [← edge_integral γ N hN hy hu]
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hu)
    (scale_nonneg y)).trans
  rw [← intervalIntegral.integral_const_mul]
  have hs : IntervalIntegrable
      (fun δ => ∑ j ∈ Finset.range (N (endHeight y)), summand γ y j δ)
      volume 0 (cutoff y) := by
    simp only [← Finset.sum_apply]
    exact IntervalIntegrable.sum _ (fun j _ => (gate_integrable hu _).mul_const (phase γ y j))
  apply intervalIntegral.integral_mono_on hu (hs.abs.const_mul (scale y))
    (amplitude_integrable γ N hN.monotone y le_rfl hu)
  exact fun _ => edge_sum_le γ N hN hb hy

noncomputable def sineSum (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N (Real.sqrt y)), phase γ y j / γ j

noncomputable def lowAdjustment (j : ℕ) : ℝ := (γ j)⁻¹ - (max 100 (γ j))⁻¹

noncomputable def lowSum (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N 100), lowAdjustment γ j * phase γ y j

noncomputable def lowBound : ℝ :=
  ∑ j ∈ Finset.range (N 100), |lowAdjustment γ j|

theorem lowSum_le (y : ℝ) : |lowSum γ N y| ≤ lowBound γ N := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

theorem sineSum_eq (hN : Counts γ N) {y : ℝ} (hy : 1 < y) (hu : 0 ≤ cutoff y) :
    sineSum γ N y = edgeSum γ N y +
      (endHeight y)⁻¹ * sinePrefix γ y (N (endHeight y)) + lowSum γ N y := by
  have h100 : 100 ≤ endHeight y := height_ge_floor (show (0:ℝ) ∈ Icc 0 (cutoff y) from ⟨le_rfl, hu⟩)
  have hs := Finset.range_mono (hN.monotone h100)
  have he : lowSum γ N y =
      ∑ j ∈ Finset.range (N (endHeight y)), lowAdjustment γ j * phase γ y j := by
    refine Finset.sum_subset hs (fun j _ hj => ?_)
    have h : 100 ≤ γ j := (lt_of_not_ge (mt (hN _ _).mpr (mt Finset.mem_range.mpr hj))).le
    simp only [lowAdjustment, max_eq_right h, sub_self, zero_mul]
  unfold sineSum edgeSum sinePrefix
  rw [← endHeight_eq (zero_lt_one.trans hy), he, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold lowAdjustment
  ring

theorem endpoint_le (hb : CountBound N) {y : ℝ} (hy : 1 < y) (hu : 0 ≤ cutoff y) :
    scale y * |(endHeight y)⁻¹ * sinePrefix γ y (N (endHeight y))| ≤ 4 / Real.log y := by
  have hL := Real.log_pos hy
  have hT : 0 < endHeight y := height_pos y _
  have h100 : 100 ≤ endHeight y := height_ge_floor (show (0:ℝ) ∈ Icc 0 (cutoff y) from ⟨le_rfl, hu⟩)
  have hc := hb _ h100
  have he : Real.log (endHeight y) = Real.log y / 2 := by
    rw [endHeight, height, Real.log_exp, add_zero]
  rw [he] at hc
  have hs := (abs_sinePrefix_le γ y (N (endHeight y))).trans
    (mul_le_of_le_one_right (by positivity) (wave_le_one _ _ _))
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hT.le), ← mul_assoc]
  apply (mul_le_mul_of_nonneg_left hs (mul_nonneg (scale_nonneg _) (inv_nonneg.mpr hT.le))).trans
  calc
    _ = 8 / (endHeight y * Real.log y ^ 2) *
        (2 * Real.pi * (N (endHeight y) : ℝ)) := by
      unfold scale
      field_simp
      ring
    _ ≤ 8 / (endHeight y * Real.log y ^ 2) *
        (endHeight y * (Real.log y / 2)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 4 / Real.log y := by
      field_simp
      ring

theorem sineSum_le (hN : Counts γ N) (hb : CountBound N) {y : ℝ} (hy : 1 < y)
    (hu : 0 ≤ cutoff y) :
    scale y * |sineSum γ N y| ≤
      truncatedIntegral γ N y + 4 / Real.log y + scale y * lowBound γ N := by
  rw [sineSum_eq γ N hN hy hu]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (scale_nonneg _)).trans
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (lowSum_le γ N y) (scale_nonneg _))
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (scale_nonneg _)).trans
  rw [mul_add]
  exact add_le_add (edgeSum_le γ N hN hb hy hu) (endpoint_le γ N hb hy hu)

theorem scale_tendsto : Tendsto scale atTop (𝓝 0) :=
  ((tendsto_pow_atTop (n := 2) (by decide)).comp Real.tendsto_log_atTop).const_div_atTop _

def SineEstimate (err : ℝ → ℝ) : Prop :=
  Tendsto (fun y => err y + scale y * sineSum γ N y) atTop (𝓝 0)

theorem integralEstimate_of_sine (hN : Counts γ N) (hb : CountBound N)
    {err : ℝ → ℝ} (hf : SineEstimate γ N err) : IntegralEstimate γ N err := by
  unfold SineEstimate at hf
  refine ⟨fun y => |err y + scale y * sineSum γ N y| + 4 / Real.log y +
    scale y * lowBound γ N, ?_, ?_⟩
  · simpa only [abs_zero, zero_mul, zero_add] using
      (hf.abs.add (Real.tendsto_log_atTop.const_div_atTop 4)).add
        (scale_tendsto.mul_const (lowBound γ N))
  · filter_upwards [cutoff_eventually, eventually_gt_atTop (1:ℝ)] with y hu hy
    have h := sineSum_le γ N hN hb hy (zero_le_one.trans hu)
    have hs := abs_sub (err y + scale y * sineSum γ N y) (scale y * sineSum γ N y)
    rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (scale_nonneg y)] at hs
    linarith

end StrictPCE.Coefficient
end

-- integration.OrdinateEnumeration
section
noncomputable section

open Finset StrictPCE.Coefficient

namespace StrictPCE.Mellin

private lemma sorted_index (xs : List ℝ) (hs : xs.Pairwise (· ≤ ·))
    (j : ℕ) (hj : j < xs.length) (T : ℝ) :
    j < (xs.filter fun x => decide (x ≤ T)).length ↔ xs[j] ≤ T := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    obtain ⟨ha, hs'⟩ := List.pairwise_cons.mp hs
    by_cases h : a ≤ T
    · cases j with
      | zero => simp [h]
      | succ j =>
        have hj' : j < xs.length := by simpa using hj
        simpa [h] using ih hs' j hj'
    · have hx : ∀ x ∈ xs, ¬x ≤ T := fun x hx hxt => h ((ha x hx).trans hxt)
      have hnil : (xs.filter fun x => decide (x ≤ T)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx' => by simp [hx x hx']
      have habove : ¬(a :: xs)[j] ≤ T := by
        cases j with
        | zero => exact h
        | succ j => exact hx _ (List.getElem_mem _)
      simp [h, hnil, habove]

private lemma sum_sorted (xs : List ℝ) (f : ℝ → ℝ) (g : ℕ → ℝ)
    (h : ∀ (i : ℕ) (hi : i < xs.length), g i = xs[i]) :
    ∑ i ∈ range xs.length, f (g i) = (xs.map f).sum := by
  induction xs generalizing g with
  | nil => simp
  | cons a xs ih =>
    have h0 : g 0 = a := h 0 (by simp)
    have h1 : ∀ (i : ℕ) (hi : i < xs.length), g (i+1) = xs[i] :=
      fun i hi => h (i+1) (by simpa using hi)
    rw [List.length_cons, sum_range_succ', ih (fun i => g (i+1)) h1, h0]
    simp [add_comm]

section

variable {α : Type*} (ht : α → ℝ) (mult : α → ℕ)

private def heights (s : Finset α) : Multiset ℝ :=
  ∑ a ∈ s, Multiset.replicate (mult a) (ht a)

private lemma heights_card (s : Finset α) :
    (heights ht mult s).card = ∑ a ∈ s, mult a := by
  classical
  unfold heights
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

private lemma heights_map (s : Finset α) (f : ℝ → ℝ) :
    ((heights ht mult s).map f).sum = ∑ a ∈ s, (mult a : ℝ) * f (ht a) := by
  classical
  unfold heights
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, Multiset.map_add, Multiset.sum_add, ih, sum_insert ha]
    simp [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]

private lemma heights_filter (s : Finset α) (T : ℝ) :
    (heights ht mult s).filter (· ≤ T) = heights ht mult (s.filter (fun x => ht x ≤ T)) := by
  classical
  unfold heights
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, Multiset.filter_add, ih, Finset.filter_insert]
    by_cases h : ht a ≤ T
    · have he : (Multiset.replicate (mult a) (ht a)).filter (· ≤ T) =
          Multiset.replicate (mult a) (ht a) :=
        Multiset.filter_eq_self.mpr fun x hx => by
          rw [(Multiset.mem_replicate.mp hx).2]
          exact h
      rw [he, ite_eq_left h, sum_insert (by simp [ha])]
    · have he : (Multiset.replicate (mult a) (ht a)).filter (· ≤ T) = 0 :=
        Multiset.filter_eq_nil.mpr fun x hx => by
          rw [(Multiset.mem_replicate.mp hx).2]
          exact h
      rw [he, ite_eq_right h, zero_add]

theorem enumerate_ordinates (windows : ℝ → Finset α)
    (hmem : ∀ (T : ℝ) a, a ∈ windows T ↔ 0 < ht a ∧ ht a ≤ T)
    (N : ℝ → ℕ) (hN : ∀ T, N T = ∑ a ∈ windows T, mult a)
    (hbig : ∀ j : ℕ, ∃ T : ℝ, j < N T) :
    ∃ γ : ℕ → ℝ, Counts γ N ∧ (∀ j, 0 < γ j) ∧
      ∀ (T : ℝ) (f : ℝ → ℝ),
      ∑ j ∈ range (N T), f (γ j) = ∑ a ∈ windows T, (mult a : ℝ) * f (ht a) := by
  classical
  let xs (U : ℝ) : List ℝ := (heights ht mult (windows U)).sort (· ≤ ·)
  have len (U : ℝ) : (xs U).length = N U := by
    rw [hN]; exact (Multiset.length_sort _).trans (heights_card ht mult _)
  have monotone : Monotone N := by
    intro T U hTU
    rw [hN, hN]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro a ha
    obtain ⟨h0, hT⟩ := (hmem T a).mp ha
    exact (hmem U a).mpr ⟨h0, hT.trans hTU⟩
  have cut (T U : ℝ) (hTU : T ≤ U) :
      ((xs U).filter fun x => decide (x ≤ T)).length = N T := by
    have he : (windows U).filter (fun a => ht a ≤ T) = windows T := by
      ext a
      simp only [mem_filter, hmem]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hTU⟩, h.2⟩⟩
    change ((xs U : Multiset ℝ).filter (· ≤ T)).card = N T
    unfold xs
    rw [Multiset.sort_eq, heights_filter, he, heights_card, hN]
  have aux (U : ℝ) (j : ℕ) (hj : j < N U) (T : ℝ) :
      j < N T ↔ (xs U)[j]'(by rwa [len]) ≤ T := by
    have hj' : j < (xs U).length := by rwa [len]
    have small (S : ℝ) (hSU : S ≤ U) : j < N S ↔ (xs U)[j] ≤ S := by
      have hp := sorted_index (xs U) (Multiset.pairwise_sort _ _) j hj' S
      rwa [cut S U hSU] at hp
    rcases le_total T U with h | h
    · exact small T h
    · exact iff_of_true (hj.trans_le (monotone h)) (((small U le_rfl).mp hj).trans h)
  choose U hu using hbig
  let γ (j : ℕ) := (xs (U j))[j]'(by rw [len]; exact hu j)
  have hc : Counts γ N := fun T j => aux (U j) j (hu j) T
  refine ⟨γ, hc, ?_, ?_⟩
  · intro j
    have h0 : windows 0 = ∅ := by ext a; simp [hmem]
    apply lt_of_not_ge
    intro hj
    have := (hc 0 j).mpr hj
    simp [hN, h0] at this
  · intro T f
    have hg (j : ℕ) (hj : j < (xs T).length) : γ j = (xs T)[j] := by
      have hj' : j < N T := by rwa [← len]
      exact le_antisymm ((hc _ j).mp ((aux T j hj' _).mpr le_rfl))
        ((aux T j hj' _).mp ((hc _ j).mpr le_rfl))
    rw [← len, sum_sorted (xs T) f γ hg]
    change (((xs T : Multiset ℝ).map f).sum) = _
    unfold xs
    rw [Multiset.sort_eq, heights_map]

end

end StrictPCE.Mellin
end
end

-- integration.OrdinateBounds
section
namespace StrictPCE.Mellin

theorem explicit_count_bounds {T n : ℝ} (hT : 100 ≤ T)
    (h : |n - ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8)|
      ≤ 0.2 * Real.log T + 5) :
    T / 100 < n ∧ 2 * Real.pi * n ≤ T * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hp : 0 < 2 * Real.pi := by positivity
  have hp' : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
  have hr : T / 8 ≤ T / (2 * Real.pi) := div_le_div_of_nonneg_left hT0.le hp hp'
  have hlog : Real.log T ≤ T / 10 + 8 := by
    have h' := Real.log_le_sub_one_of_pos (by positivity : 0 < T / 10)
    rw [Real.log_div hT0.ne' (by norm_num)] at h'
    linarith only [h', Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  have hx : 0 ≤ T / (2 * Real.pi) := by positivity
  constructor
  · have h₁ : 1 ≤ Real.log (T / (2 * Real.pi * Real.exp 1)) := by
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
      calc
        _ ≤ 3 * (8 * 3 : ℝ) :=
          mul_le_mul Real.exp_one_lt_three.le
            (mul_le_mul hp' Real.exp_one_lt_three.le (by positivity) (by norm_num))
            (by positivity) (by norm_num)
        _ ≤ T := by linarith
    have hm := mul_le_mul_of_nonneg_left h₁ hx
    linarith only [hm, hr, hlog, hT, (abs_le.mp h).1]
  · have h₂ : Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ Real.log T - 1 := by
      rw [Real.log_div hT0.ne' (by positivity),
        Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith only [Real.log_nonneg (by linarith [Real.two_le_pi] : 1 ≤ 2 * Real.pi)]
    have hm := mul_le_mul_of_nonneg_left h₂ hx
    have hh : n ≤ T / (2 * Real.pi) * Real.log T := by
      linarith only [hm, hr, hlog, hT, (abs_le.mp h).2]
    rw [div_mul_eq_mul_div] at hh
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp hh

end StrictPCE.Mellin
end

-- integration.ZeroOrdinate
section
noncomputable section

open Finset StrictPCE.Coefficient

namespace StrictPCE.Mellin

theorem xiCount_bound : CountBound xiCount := by
  intro T hT
  exact (explicit_count_bounds hT (xiCount_explicit T (by linarith))).2

theorem xiCount_unbounded (j : ℕ) : ∃ T : ℝ, j < xiCount T := by
  let T : ℝ := 100 * (j + 1 : ℝ)
  have hT : 100 ≤ T := by
    unfold T
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have h := (explicit_count_bounds hT (xiCount_explicit T (by linarith))).1
  refine ⟨T, ?_⟩
  have hj : (j : ℝ) < (xiCount T : ℝ) := by linarith [show T / 100 = (j : ℝ) + 1 by unfold T; ring]
  exact_mod_cast hj

theorem exists_xiOrdinates :
    ∃ γ : ℕ → ℝ, Counts γ xiCount ∧ (∀ j, 0 < γ j) ∧
      ∀ (T : ℝ) (f : ℝ → ℝ),
      ∑ j ∈ range (xiCount T), f (γ j) =
        ∑ ρ ∈ positiveRoots T, (analyticOrderNatAt Complex.riemannXi ρ.1 : ℝ) * f ρ.1.im :=
  enumerate_ordinates (fun ρ : XiRoot => ρ.1.im)
    (fun ρ => analyticOrderNatAt Complex.riemannXi ρ.1)
    positiveRoots mem_positiveRoots xiCount (fun _ => rfl) xiCount_unbounded

def xiOrdinate : ℕ → ℝ := exists_xiOrdinates.choose

theorem xiOrdinate_counts : Counts xiOrdinate xiCount := exists_xiOrdinates.choose_spec.1

theorem xiOrdinate_pos (j : ℕ) : 0 < xiOrdinate j := exists_xiOrdinates.choose_spec.2.1 j

theorem xiOrdinate_sum (T : ℝ) (f : ℝ → ℝ) :
    ∑ j ∈ range (xiCount T), f (xiOrdinate j) =
      ∑ ρ ∈ positiveRoots T, (analyticOrderNatAt Complex.riemannXi ρ.1 : ℝ) * f ρ.1.im :=
  exists_xiOrdinates.choose_spec.2.2 T f

theorem xi_even_sum (T : ℝ) (f : ℝ → ℝ) (heven : ∀ u, f (-u) = f u) (hf : f 0 = 0) :
    (∑' ρ : XiRoot, (analyticOrderNatAt Complex.riemannXi ρ.1 : ℝ) *
      (if |ρ.1.im| ≤ T then f ρ.1.im else 0)) =
    2 * ∑ j ∈ range (xiCount T), f (xiOrdinate j) := by
  classical
  let a (ρ : XiRoot) := (analyticOrderNatAt Complex.riemannXi ρ.1 : ℝ) *
    (if |ρ.1.im| ≤ T then f ρ.1.im else 0)
  let s := positiveRoots T
  have hpair (ρ : XiRoot) : a (xiReflection ρ) = a ρ := by
    simp only [a, xiReflection_order, xiReflection_im, abs_neg, heven]
  have hd : Disjoint s (s.image xiReflection) := by
    refine Finset.disjoint_left.mpr ?_
    intro ρ hρ hρ'
    obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hρ'
    have hpos := ((mem_positiveRoots T _).mp hρ).1
    rw [xiReflection_im] at hpos
    exact (not_lt_of_ge ((mem_positiveRoots T _).mp hσ).1.le) (neg_pos.mp hpos)
  have hs : ∀ ρ ∉ s ∪ s.image xiReflection, a ρ = 0 := by
    intro ρ hn
    by_cases hcut : |ρ.1.im| ≤ T
    · rcases lt_trichotomy ρ.1.im 0 with hneg | hzero | hpos
      · exfalso
        apply hn
        refine mem_union_right _ (mem_image.mpr ⟨xiReflection ρ, ?_, xiReflection_involutive _⟩)
        rw [mem_positiveRoots, xiReflection_im]
        exact ⟨neg_pos.mpr hneg, by rwa [abs_of_neg hneg] at hcut⟩
      · simp [a, hzero, hf]
      · exact (hn (mem_union_left _ ((mem_positiveRoots T _).mpr
          ⟨hpos, (le_abs_self _).trans hcut⟩))).elim
    · simp [a, hcut]
  have hp : ∑ ρ ∈ s, a ρ = ∑ j ∈ range (xiCount T), f (xiOrdinate j) := by
    rw [xiOrdinate_sum]
    refine sum_congr rfl ?_
    intro ρ hρ
    obtain ⟨hpos, hle⟩ := (mem_positiveRoots T _).mp hρ
    simp [a, abs_of_pos hpos, hle]
  change (∑' ρ : XiRoot, a ρ) = _
  rw [tsum_eq_sum hs, sum_union hd, sum_image xiReflection_involutive.injective.injOn]
  simp_rw [hpair]
  rw [hp, two_mul]

theorem xi_sine_sum (T L : ℝ) :
    (∑' ρ : {z : ℂ // Complex.riemannXi z = 0},
      (analyticOrderNatAt Complex.riemannXi ρ.1 : ℝ) *
      (if |ρ.1.im| ≤ T then Real.sin (L * ρ.1.im) / ρ.1.im else 0)) =
    2 * ∑ j ∈ range (xiCount T), Real.sin (L * xiOrdinate j) / xiOrdinate j := by
  exact xi_even_sum T (fun u => Real.sin (L * u) / u)
    (fun u => by simp [Real.sin_neg]) (by simp)

end StrictPCE.Mellin
end
end

-- PrimeError.OrdinateInfinite
section
open Filter Finset StrictPCE.Coefficient

open scoped Topology

namespace StrictPCE.Mellin

variable {ι : Type*} {q : ι → ℝ} {m : ι → ℕ} {τ : ι → ι}
  {γ : ℕ → ℝ} {N : ℝ → ℕ}

theorem count_tendsto (hc : Counts γ N) : Tendsto N atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (γ n)] with T hT
  exact ((hc T n).mpr hT).le

private theorem pos_abs_le (q : ι → ℝ) (m : ι → ℕ) (f : ℝ → ℝ) (T : ℝ) (i : ι) :
    (m i:ℝ) * (if 0 < q i ∧ q i ≤ T then |f (q i)| else 0) ≤
      |(m i:ℝ) * f (q i)| := by
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (m i:ℝ) by positivity)]
  split
  · exact le_rfl
  · rw [mul_zero]; positivity

theorem tsum_positive (hc : Counts γ N)
    (hpos : ∀ (T : ℝ) (g : ℝ → ℝ),
      (∑ j ∈ Finset.range (N T), g (γ j)) =
        ∑' i, (m i:ℝ) * (if 0 < q i ∧ q i ≤ T then g (q i) else 0))
    (f : ℝ → ℝ) (hs : Summable (fun i => (m i:ℝ) * f (q i))) :
    Summable (fun j => f (γ j)) ∧
      (∑' j, f (γ j)) = ∑' i, (m i:ℝ) * (if 0 < q i then f (q i) else 0) := by
  have hsum : Summable (fun j => f (γ j)) := by
    apply summable_abs_iff.mp
    refine summable_of_sum_range_le (fun _ => abs_nonneg _)
      (c := ∑' i, |(m i:ℝ) * f (q i)|) ?_
    intro n
    have hsub := range_mono ((hc (γ n) n).mpr le_rfl).le
    apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _))
    rw [hpos (γ n) (fun v => |f v|)]
    have hle := pos_abs_le q m f (γ n)
    have hsm := hs.abs.of_nonneg_of_le (fun i => by split <;> positivity) hle
    exact hsm.tsum_le_tsum hle hs.abs
  refine ⟨hsum,?_⟩
  have hlim : Tendsto
      (fun T => ∑' i, (m i:ℝ) * (if 0 < q i ∧ q i ≤ T then f (q i) else 0))
      atTop (𝓝 (∑' i, (m i:ℝ) * (if 0 < q i then f (q i) else 0))) := by
    refine tendsto_tsum_of_dominated_convergence hs.abs (fun i => ?_) ?_
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (q i)] with T hT
      simp [hT]
    · refine Eventually.of_forall fun T i => ?_
      rw [Real.norm_eq_abs]
      split
      · exact le_rfl
      · rw [mul_zero,abs_zero]; exact abs_nonneg _
  have hn := hsum.hasSum.tendsto_sum_nat.comp (count_tendsto hc)
  apply tendsto_nhds_unique hn
  exact hlim.congr' (Eventually.of_forall fun T => (hpos T f).symm)

theorem even_tsum_of_positive (hτ : Function.Involutive τ)
    (hq : ∀ i, q (τ i) = -q i) (hm : ∀ i, m (τ i) = m i) (hc : Counts γ N)
    (hpos : ∀ (T : ℝ) (g : ℝ → ℝ),
      (∑ j ∈ Finset.range (N T), g (γ j)) =
        ∑' i, (m i:ℝ) * (if 0 < q i ∧ q i ≤ T then g (q i) else 0))
    (f : ℝ → ℝ) (heven : ∀ u, f (-u) = f u)
    (h0 : ∀ i, q i = 0 → (m i:ℝ) * f 0 = 0)
    (hs : Summable (fun i => (m i:ℝ) * f (q i))) :
    Summable (fun j => f (γ j)) ∧
      (∑' i, (m i:ℝ) * f (q i)) = 2 * (∑' j, f (γ j)) := by
  obtain ⟨hsm,hval⟩ := tsum_positive hc hpos f hs
  let P (i : ι) := (m i:ℝ) * (if 0 < q i then f (q i) else 0)
  have hP : Summable P := by
    apply summable_abs_iff.mp
    refine hs.abs.of_nonneg_of_le (fun _ => abs_nonneg _) fun i => ?_
    unfold P
    split
    · exact le_rfl
    · rw [mul_zero,abs_zero]; exact abs_nonneg _
  have he (i : ι) : (m i:ℝ) * f (q i) = P i + (P ∘ τ) i := by
    simp only [P,Function.comp_apply,hm,hq,heven,neg_pos]
    rcases lt_trichotomy (q i) 0 with h|h|h
    · simp [h,h.not_gt]
    · simp [h,h0 i h]
    · simp [h,h.not_gt]
  refine ⟨hsm,?_⟩
  rw [hval,two_mul]
  calc
    _ = ∑' i, (P i + (P ∘ τ) i) := tsum_congr he
    _ = (∑' i, P i) + ∑' i, (P ∘ τ) i := hP.tsum_add (hP.comp_injective hτ.injective)
    _ = _ := congrArg ((∑' i, P i) + ·) ((hτ.toPerm τ).tsum_eq P)

end StrictPCE.Mellin
end

-- PrimeError.PoissonCounts
section
open Filter

namespace StrictPCE.Poisson

theorem count_eventually :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℝ,
      |n - ((T/(2*Real.pi))*Real.log (T/(2*Real.pi*Real.exp 1)) + 7/8)| ≤
        0.2 * Real.log T + 5 → T * Real.log T / 20 ≤ n := by
  filter_upwards [eventually_ge_atTop (512 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (2 * Real.log (2 * Real.pi * Real.exp 1)))]
    with T hT hL hD
  intro n h
  have hT' : 0 < T := by linarith
  have hL' : 0 < Real.log T := by linarith
  have hlog : Real.log T / 2 ≤ Real.log (T / (2 * Real.pi * Real.exp 1)) := by
    rw [Real.log_div hT'.ne' (by positivity)]
    linarith
  have hpi : T / 8 ≤ T / (2 * Real.pi) :=
    div_le_div_of_nonneg_left hT'.le (by positivity) (by linarith [Real.pi_lt_four])
  have hlower := mul_le_mul hpi hlog (by positivity) (by positivity)
  have hsize := mul_le_mul_of_nonneg_right hT hL'.le
  linarith only [(abs_le.mp h).1, hL, hsize, hlower]

end StrictPCE.Poisson
end

-- PrimeError.ZeroTests
section
open MeasureTheory Set Filter

open scoped Interval Topology

namespace StrictPCE.Coefficient

variable (γ : ℕ → ℝ) (N : ℝ → ℕ)

noncomputable def unitPhase (δ T : ℝ) (j : ℕ) : ℂ :=
  Complex.exp (↑(((2 + δ) * Real.log T) * γ j) * Complex.I)

theorem unitPhase_norm (δ T : ℝ) (j : ℕ) : ‖unitPhase γ δ T j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

noncomputable def meanRe (n : ℕ) (w : ℕ → ℝ) (H : ℕ → ℂ) : ℝ :=
  (∑ j ∈ Finset.range n, w j * (H j).re) / n

noncomputable def meanSq (n : ℕ) (w : ℕ → ℝ) (H : ℕ → ℂ) : ℝ :=
  (∑ j ∈ Finset.range n, w j * ‖H j‖ ^ 2) / n

noncomputable def translate (n : ℕ) (η : ℕ → ℂ) (w : ℕ → ℝ) (H : ℕ → ℂ) : ℝ :=
  ‖∑ j ∈ Finset.range n, ↑(w j) * η j * H j‖ / n

def Weights (n : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ j < n, w j ∈ Icc (0:ℝ) 1

theorem fixedDeficit_mem (δ : ℝ) : fixedDeficit γ N δ ∈ Icc (0:ℝ) 1 := by
  have h₁ : ∀ᶠ T in atTop, 0 ≤ z γ N T (2 + δ) :=
    Eventually.of_forall fun _ => wave_nonneg γ _ _
  have h₂ : ∀ᶠ T in atTop, z γ N T (2 + δ) ≤ 1 :=
    Eventually.of_forall fun _ => wave_le_one γ _ _
  have hl := limsup_le_of_le (isBoundedUnder_of_eventually_ge h₁).isCoboundedUnder_le h₂
  have hu : 0 ≤ limsup (fun T => z γ N T (2 + δ)) atTop := by
    apply le_limsup_of_le (isBoundedUnder_of_eventually_le h₂)
    intro b hb
    obtain ⟨T,hT,hbT⟩ := (h₁.and hb).exists
    exact hT.trans hbT
  exact ⟨sub_nonneg.mpr hl, sub_le_self _ hu⟩

end StrictPCE.Coefficient
end

-- PrimeError.DenseTests
section
open MeasureTheory Set Filter

open scoped Interval Topology

namespace StrictPCE.Coefficient

variable (γ : ℕ → ℝ) (N : ℝ → ℕ)

noncomputable def scaleTest (c : ℝ) (H : ℕ → ℂ) (j : ℕ) : ℂ := ↑c * H j

theorem scaled_first (n : ℕ) (w : ℕ → ℝ) (H : ℕ → ℂ) (c : ℝ) :
    meanRe n w (scaleTest c H) = c * meanRe n w H := by
  unfold meanRe scaleTest
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_ofReal_mul]
  ring

theorem scaled_second (n : ℕ) (w : ℕ → ℝ) (H : ℕ → ℂ) (c : ℝ) :
    meanSq n w (scaleTest c H) = c ^ 2 * meanSq n w H := by
  unfold meanSq scaleTest
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem scaled_translate (n : ℕ) (η : ℕ → ℂ) (w : ℕ → ℝ) (H : ℕ → ℂ)
    {c : ℝ} (hc : 0 ≤ c) :
    translate n η w (scaleTest c H) = c * translate n η w H := by
  have he : (∑ j ∈ Finset.range n, ↑(w j) * η j * scaleTest c H j) =
      (↑c : ℂ) * (∑ j ∈ Finset.range n, ↑(w j) * η j * H j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold scaleTest
    ring
  unfold translate
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, mul_div_assoc]

end StrictPCE.Coefficient
end

-- PrimeError.RectangleTest
section
open Real MeasureTheory Set Filter

open scoped Interval Topology

namespace StrictPCE.Coefficient.Rectangle

noncomputable def mobiusWeight (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * d / Nat.totient d

noncomputable def rotation (z : ℝ) : ℂ :=
  Complex.exp (↑(-z * Real.log (z / (2 * Real.pi)) + z + Real.pi / 4) * Complex.I)

noncomputable def term (T z : ℝ) (d k : ℕ) : ℂ :=
  let a := Real.log d / Real.log T
  let p := Real.log k / Real.log T
  if Nat.Coprime d k ∧ 3/10 < a ∧ a < 29/60 ∧ 1/60 < p ∧ p < 1/10 then
    ↑(mobiusWeight d / Real.sqrt ((d:ℝ) * k)) *
      Complex.exp (↑(z * Real.log ((k:ℝ) / d)) * Complex.I)
  else 0

noncomputable def test (γ : ℕ → ℝ) (T : ℝ) (j : ℕ) : ℂ :=
  let s := Finset.Icc 1 ⌊Real.sqrt T⌋₊
  rotation (γ j) / ↑(Real.log T) *
    ∑ d ∈ s, ∑ k ∈ s, term T (γ j) d k

noncomputable def A : ℝ :=
  ∫ _a in (3/10:ℝ)..29/60, ∫ _p in (1/60:ℝ)..1/10, (1:ℝ)

noncomputable def Q : ℝ :=
  ∫ a in (3/10:ℝ)..29/60, ∫ p in (1/60:ℝ)..1/10,
    (1 : ℝ) + 2 * (∫ _s in a..(29/60:ℝ), (1:ℝ)) -
      2 * (∫ _q in (1/60:ℝ)..p, (1:ℝ))

theorem A_eq : A = 11 / 720 := by
  norm_num [A, intervalIntegral.integral_const, smul_eq_mul]

private theorem midpoint {f : ℝ → ℝ} (a b : ℝ) (hf : Continuous f)
    (h : ∀ x, f x + f (a+b-x) = 2 * f ((a+b)/2)) :
    (∫ x in a..b, f x) = (b-a) * f ((a+b)/2) := by
  have hr := intervalIntegral.integral_comp_sub_left (a := a) (b := b) f (a+b)
  rw [add_sub_cancel_right, add_sub_cancel_left] at hr
  have hg : Continuous (fun x => f (a+b-x)) := hf.comp (continuous_const.sub continuous_id)
  have hi := intervalIntegral.integral_add (hf.intervalIntegrable a b (μ := volume))
    (hg.intervalIntegrable a b)
  rw [hr] at hi
  simp_rw [h] at hi
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith

theorem Q_eq : Q = 121 / 7200 := by
  let f := fun a p : ℝ => 1 + 2*(29/60-a) - 2*(p-1/60)
  have hi (a : ℝ) : (∫ p in (1/60:ℝ)..1/10, f a p) =
      (1/10-1/60) * f a ((1/60+1/10)/2) := by
    apply midpoint
    · unfold f
      fun_prop
    · intro x
      unfold f
      ring
  unfold Q
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  change (∫ a in (3/10:ℝ)..29/60, ∫ p in (1/60:ℝ)..1/10, f a p) = _
  simp_rw [hi]
  have h := midpoint (3/10) (29/60) (f := fun a => (1/10-1/60) * f a ((1/60+1/10)/2))
    (by unfold f; fun_prop) (by intro x; unfold f; ring)
  rw [h]
  norm_num [f]

variable (γ : ℕ → ℝ) (N : ℝ → ℕ)

theorem gain_eq : 2 * ((10/11) * A) - (10/11)^2 * Q = 1/72 := by
  rw [A_eq,Q_eq]
  norm_num

end StrictPCE.Coefficient.Rectangle
end

-- PrimeError.SmoothLift
section
noncomputable section

open Filter

open scoped Topology

namespace StrictPCE.SmoothLift

def packet (S : Finset ℕ) (L : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊Real.exp L⌋₊).filter (fun n => n.primeFactors ⊆ S)

def mass (S : Finset ℕ) (L : ℝ) : ℝ :=
  ∑ n ∈ packet S L, 1 / (n : ℝ)

def tangent (S : Finset ℕ) (L : ℝ) : ℝ :=
  ∑ n ∈ packet S L, (L - Real.log n) / (n : ℝ)

def factor (S : Finset ℕ) : ℝ := ∏ p ∈ S, (p:ℝ) / (p - 1 : ℝ)

def loss (S : Finset ℕ) : ℝ := ∑ p ∈ S, Real.log p / (p - 1 : ℝ)

theorem mem_packet {S : Finset ℕ} {L : ℝ} {n : ℕ} :
    n ∈ packet S L ↔ 0 < n ∧ Real.log n ≤ L ∧ n.primeFactors ⊆ S := by
  rw [packet, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff (Real.exp_pos _).le]
  constructor
  · rintro ⟨⟨hn,h⟩,hs⟩
    exact ⟨hn,(Real.log_le_iff_le_exp (by positivity : 0 < (n : ℝ))).mpr h,hs⟩
  · rintro ⟨hn,h,hs⟩
    exact ⟨⟨hn,(Real.log_le_iff_le_exp (by positivity : 0 < (n : ℝ))).mp h⟩,hs⟩

theorem packet_empty {L : ℝ} (hL : 0 ≤ L) : packet ∅ L = {1} := by
  ext n
  rw [mem_packet, Finset.mem_singleton]
  constructor
  · rintro ⟨hn,_,h⟩
    exact (Nat.primeFactors_eq_empty.mp (Finset.subset_empty.mp h)).resolve_left hn.ne'
  · rintro rfl
    simpa using hL

variable {p : ℕ} {S : Finset ℕ} {L : ℝ}

def enlarged (p : ℕ) (S : Finset ℕ) (L : ℝ) : Finset ℕ :=
  packet S L ∪ (packet (insert p S) L).image (fun n => p*n)

theorem packet_subset_enlarged (hp : p.Prime) :
    packet (insert p S) L ⊆ enlarged p S L := by
  intro n hn
  obtain ⟨hn',hL,hS⟩ := mem_packet.mp hn
  by_cases hd : p ∣ n
  · obtain ⟨m,rfl⟩ := hd
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn'
    have hlog := Real.log_le_log (by positivity : 0 < (m:ℝ))
      (show (m:ℝ) ≤ ↑(p*m) by exact_mod_cast Nat.le_mul_of_pos_left m hp.pos)
    rw [Nat.primeFactors_mul hp.ne_zero hm.ne'] at hS
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨m,mem_packet.mpr ⟨hm,hlog.trans hL,Finset.Subset.trans Finset.subset_union_right hS⟩,rfl⟩)
  · refine Finset.mem_union_left _ (mem_packet.mpr ⟨hn',hL,?_⟩)
    intro q hq
    exact (Finset.mem_insert.mp (hS hq)).resolve_left (fun hqp =>
      hd (hqp ▸ Nat.dvd_of_mem_primeFactors hq))

theorem enlarged_sum (hp : p.Prime) (hs : p ∉ S) (L : ℝ) (f : ℕ → ℝ) :
    (∑ n ∈ enlarged p S L, f n) =
      (∑ n ∈ packet S L, f n) + ∑ n ∈ packet (insert p S) L, f (p*n) := by
  have h : Disjoint (packet S L) ((packet (insert p S) L).image fun n => p*n) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hm
    have hx := mem_packet.mp hn
    exact hs (hx.2.2 (hp.mem_primeFactors (dvd_mul_right _ _) hx.1.ne'))
  rw [enlarged,Finset.sum_union h,Finset.sum_image]
  exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he

theorem beyond {n : ℕ} (hp : p.Prime)
    (hn : n ∈ enlarged p S L) (hf : n ∉ packet (insert p S) L) :
    (L - Real.log n) / (n:ℝ) ≤ 0 := by
  have h : ¬Real.log n ≤ L := by
    intro hL
    apply hf
    rcases Finset.mem_union.mp hn with ha|hb
    · obtain ⟨hn',_,hs⟩ := mem_packet.mp ha
      exact mem_packet.mpr ⟨hn',hL,hs.trans (Finset.subset_insert _ _)⟩
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hm',_,hs⟩ := mem_packet.mp hm
    refine mem_packet.mpr ⟨Nat.mul_pos hp.pos hm',hL,?_⟩
    rw [Nat.primeFactors_mul hp.ne_zero hm'.ne',hp.primeFactors]
    exact Finset.union_subset (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)) hs
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h)) (by positivity)

theorem mass_insert (hp : p.Prime) (hs : p ∉ S) (L : ℝ) :
    mass (insert p S) L ≤ mass S L + mass (insert p S) L / p := by
  calc
    _ ≤ ∑ n ∈ enlarged p S L, 1 / (n:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (packet_subset_enlarged hp) (fun _ _ _ => by positivity)
    _ = _ := by
      rw [enlarged_sum hp hs]
      unfold mass
      rw [Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,one_mul]

theorem tangent_insert (hp : p.Prime) (hs : p ∉ S) (L : ℝ) :
    tangent S L +
      (tangent (insert p S) L - Real.log p * mass (insert p S) L) / p ≤
      tangent (insert p S) L := by
  calc
    _ = ∑ n ∈ enlarged p S L, (L - Real.log n) / (n:ℝ) := by
      rw [enlarged_sum hp hs]
      unfold tangent mass
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (mem_packet.mp hn).1
      have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
      rw [Nat.cast_mul, Real.log_mul hp'.ne' hn'.ne']
      field_simp
      ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonpos (packet_subset_enlarged hp)
      (fun _ => beyond hp)

private theorem step {p F M M' J J' A B L : ℝ} (hp : 1 < p) (hB : 0 ≤ B)
    (hm : M ≤ F) (hj : F * (L - A) ≤ J)
    (hm' : M' ≤ M + M'/p) (hj' : J + (J' - B*M') / p ≤ J') :
    M' ≤ p/(p-1) * F ∧ p/(p-1) * F * (L - (B/(p-1) + A)) ≤ J' := by
  have hp' : 0 < p := by linarith
  have he : 0 < p - 1 := by linarith
  have hu : M' ≤ p/(p-1) * F := by
    rw [div_mul_eq_mul_div,le_div_iff₀ he]
    have h := mul_le_mul_of_nonneg_left hm' hp'.le
    rw [mul_add,mul_div_cancel₀ _ hp'.ne'] at h
    linarith only [h,mul_le_mul_of_nonneg_left hm hp'.le]
  refine ⟨hu,?_⟩
  have h := mul_le_mul_of_nonneg_left hj' hp'.le
  rw [mul_add,mul_div_cancel₀ _ hp'.ne'] at h
  apply le_of_mul_le_mul_left _ he
  rw [show (p-1) * (p/(p-1) * F * (L - (B/(p-1) + A))) =
      p * (F * (L-A)) - B * (p/(p-1)*F) by field_simp; ring]
  linarith only [h,mul_le_mul_of_nonneg_left hj hp'.le,mul_le_mul_of_nonneg_left hu hB]

theorem packet_bounds (hS : ∀ p ∈ S, Nat.Prime p) (hL : 0 ≤ L) :
    mass S L ≤ factor S ∧ factor S * (L - loss S) ≤ tangent S L := by
  induction S using Finset.induction_on with
  | empty =>
    simp [mass,tangent,packet_empty hL,factor,loss]
  | @insert p S hs ih =>
    have hp := hS p (Finset.mem_insert_self ..)
    have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    obtain ⟨hm,hj⟩ := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    have h := step hp' (Real.log_nonneg hp'.le) hm hj
      (mass_insert hp hs L) (tangent_insert hp hs L)
    simpa only [factor, loss, Finset.prod_insert hs, Finset.sum_insert hs] using h

theorem tangent_le_mass (S : Finset ℕ) (L : ℝ) :
    tangent S L ≤ L * mass S L := by
  unfold tangent mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from (mem_packet.mp hn).1)
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.log_nonneg hn')) (by positivity)

theorem factor_primeFactors {n : ℕ} (hn : 0 < n) :
    factor n.primeFactors = (n:ℝ) / n.totient := by
  have h₁ : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have h₂ : 0 < ∏ p ∈ n.primeFactors, (p-1:ℝ) := by
    refine Finset.prod_pos fun p hp => sub_pos.mpr ?_
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have h₃ : (∏ p ∈ n.primeFactors, (p-1:ℝ)) =
      ∏ p ∈ n.primeFactors, ((p-1:ℕ):ℝ) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.pos_of_mem_primeFactors hp), Nat.cast_one]
  rw [factor, Finset.prod_div_distrib, div_eq_div_iff h₂.ne' h₁.ne', h₃, mul_comm _ (n.totient:ℝ)]
  have he := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.totient_mul_prod_primeFactors n)
  simp only [Nat.cast_mul, Nat.cast_prod] at he
  exact he

theorem sum_log_primeFactors {n : ℕ} (hn : Squarefree n) :
    (∑ p ∈ n.primeFactors, Real.log p) = Real.log n := by
  have h : ∀ p ∈ n.primeFactors, (p:ℝ) ≠ 0 := fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'
  rw [← Real.log_prod h, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]

theorem loss_le {n : ℕ} (hn : Squarefree n) {M : ℕ} (hM : 0 < M) :
    loss n.primeFactors ≤ loss (Finset.Icc 2 M) + Real.log n / M := by
  unfold loss
  rw [← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≤ M)]
  refine add_le_add ?_ ?_
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,hp'⟩
    · intro p hp _
      have h : (1:ℝ) ≤ p := by
        exact_mod_cast (show 1 ≤ p by have := (Finset.mem_Icc.mp hp).1; omega)
      exact div_nonneg (Real.log_nonneg h) (sub_nonneg.mpr h)
  · rw [← sum_log_primeFactors hn, Finset.sum_div]
    apply le_trans (b := ∑ p ∈ n.primeFactors with ¬p ≤ M, Real.log p / (M:ℝ))
    · refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
      have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from Nat.pos_of_mem_primeFactors hp)
      have hp₂ : (M:ℝ) + 1 ≤ p := by exact_mod_cast (show M + 1 ≤ p by omega)
      exact div_le_div_of_nonneg_left (Real.log_nonneg hp₁) (by positivity) (by linarith)
    · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p hp _ => ?_)
      have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from Nat.pos_of_mem_primeFactors hp)
      exact div_nonneg (Real.log_nonneg hp₁) (by positivity)

theorem eventual_loss {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, Squarefree n → Real.log n ≤ Real.log T →
       loss n.primeFactors ≤ ε * Real.log T := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2 / ε)
  have hM' : 0 < (M:ℝ) := (by positivity : 0 < 2 / ε).trans hM
  have hM0 : 0 < M := by exact_mod_cast hM'
  have hfac : 1 / (M:ℝ) ≤ ε / 2 := by
    rw [div_le_div_iff₀ hM' (by norm_num)]
    linarith [(div_lt_iff₀ hε).mp hM]
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (2 * loss (Finset.Icc 2 M) / ε)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 0)] with T hT hT'
  intro n hn hn'
  apply (loss_le hn hM0).trans
  have hlow := (div_le_iff₀ hε).mp hT
  have hhigh := mul_le_mul_of_nonneg_left hfac hT'
  rw [mul_one_div] at hhigh
  linarith only [hlow,hhigh,div_le_div_of_nonneg_right hn' hM'.le]

theorem eventual_mass {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ T : ℝ in atTop, ∀ d : ℕ, Squarefree d → Real.log d ≤ Real.log T →
      (1 - σ) * ((d:ℝ) / d.totient) ≤ mass d.primeFactors (σ * Real.log T) := by
  filter_upwards [eventual_loss (sq_pos_of_pos hσ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with T hT hT'
  intro d hd hd'
  have hL := mul_pos hσ hT'
  have hp : ∀ p ∈ d.primeFactors, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hm := (packet_bounds hp hL.le).2.trans (tangent_le_mass _ _)
  rw [factor_primeFactors (Nat.pos_of_ne_zero hd.ne_zero)] at hm
  apply le_of_mul_le_mul_left _ hL
  apply le_trans _ hm
  rw [show σ * Real.log T * ((1 - σ) * ((d:ℝ) / d.totient)) =
      (d:ℝ) / d.totient * ((1 - σ) * (σ * Real.log T)) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [hT d hd hd']) (by positivity)

theorem harmonic_bound {a b : ℝ} (hab : a ≤ b) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n ∧ a ≤ Real.log n ∧ Real.log n ≤ b) :
    (∑ n ∈ s, 1 / (n:ℝ)) ≤ 1 + b - a := by
  by_cases h : s.Nonempty
  · let m := s.min' h
    let n := s.max' h
    have hm := hs m (s.min'_mem h)
    have hn := hs n (s.max'_mem h)
    have hmn : m ≤ n := s.min'_le _ (s.max'_mem h)
    have hsub : s ⊆ Finset.Ico m (n+1) := fun i hi =>
      Finset.mem_Ico.mpr ⟨s.min'_le _ hi,Nat.lt_succ_of_le (s.le_max' i hi)⟩
    have h₁ : 1 / (m:ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ m from hm.1)) (by positivity)
    have h₂ : (∑ i ∈ Finset.Ico m n, 1 / ((i+1:ℕ):ℝ)) ≤ Real.log n - Real.log m := by
      rw [← Finset.sum_Ico_sub (fun i => Real.log (i:ℝ)) hmn]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : 0 < (i:ℝ) := by exact_mod_cast hm.1.trans_le (Finset.mem_Ico.mp hi).1
      have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < (i:ℝ)/(i+1:ℕ))
      rw [Real.log_div hi'.ne' (by positivity)] at hl
      have he : (i:ℝ)/(i+1:ℕ) - 1 = -(1 / ((i+1:ℕ):ℝ)) := by
        push_cast
        field_simp
        ring
      linarith only [hl,he]
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)).trans
    have he := Finset.sum_Ico_consecutive (fun i : ℕ => 1 / (i:ℝ))
      (Nat.le_succ m) (Nat.succ_le_succ hmn)
    rw [← he,Finset.sum_Ico_succ_top le_rfl, ← Finset.sum_Ico_add' (fun i : ℕ => 1 / (i:ℝ)) m n 1]
    simp only [Finset.Ico_self,Finset.sum_empty,zero_add]
    linarith only [h₁,h₂,hm.2.1,hn.2.2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
    linarith

end StrictPCE.SmoothLift
end
end

-- PrimeError.SmoothPairs
section
noncomputable section

open Filter

open scoped Topology

namespace StrictPCE.SmoothLift

abbrev Pair := ℕ × ℕ

abbrev Lift := Σ _ : Pair, Pair

def Reduced (x : Pair) : Prop := Squarefree x.1 ∧ x.1.Coprime x.2 ∧ 0 < x.2

def lifts (s : Finset Pair) (L : ℝ) : Finset Lift :=
  s.sigma fun x => packet x.1.primeFactors L ×ˢ packet x.1.primeFactors L

def combine (z : Lift) : Pair :=
  (z.1.1 * z.2.1, z.1.2 * z.2.2)

def pairWeight (x : Pair) : ℝ := 1 / (x.1:ℝ) * (1 / (x.2:ℝ))

def arithWeight (x : Pair) : ℝ :=
  pairWeight x * ((x.1:ℝ) / x.1.totient) ^ 2

theorem recover_factors {d u : ℕ} {L : ℝ} (hd : 0 < d) (hu : u ∈ packet d.primeFactors L) :
    (d*u).primeFactors = d.primeFactors := by
  rw [Nat.primeFactors_mul hd.ne' (mem_packet.mp hu).1.ne']
  exact Finset.union_eq_left.mpr (mem_packet.mp hu).2.2

theorem coprime_aux {d k v : ℕ} {L : ℝ} (hk : 0 < k) (hd : d.Coprime k)
    (hv : v ∈ packet d.primeFactors L) : k.Coprime v := by
  apply (Nat.disjoint_primeFactors hk.ne' (mem_packet.mp hv).1.ne').mp
  exact hd.symm.disjoint_primeFactors.mono_right (mem_packet.mp hv).2.2

theorem combine_injective {s : Finset Pair} {L : ℝ} (hs : ∀ x ∈ s, Reduced x) :
    Set.InjOn combine ↑(lifts s L) := by
  rintro ⟨⟨d,k⟩,⟨u,v⟩⟩ h₁ ⟨⟨e,l⟩,⟨x,y⟩⟩ h₂ he
  obtain ⟨hdk,hh₁⟩ := Finset.mem_sigma.mp h₁
  obtain ⟨hel,hh₂⟩ := Finset.mem_sigma.mp h₂
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp hh₁
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hh₂
  obtain ⟨hd,hd',hk⟩ := hs _ hdk
  obtain ⟨he',he'',hl⟩ := hs _ hel
  change (d*u,k*v) = (e*x,l*y) at he
  obtain ⟨hdu,hkv⟩ := Prod.mk.inj he
  have hde : d = e := by
    have hd₁ := recover_factors (Nat.pos_of_ne_zero hd.ne_zero) hu
    have he₁ := recover_factors (Nat.pos_of_ne_zero he'.ne_zero) hx
    change (d*u).primeFactors = d.primeFactors at hd₁
    change (e*x).primeFactors = e.primeFactors at he₁
    calc
      _ = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd).symm
      _ = ∏ p ∈ e.primeFactors, p := by rw [← hd₁,← he₁,hdu]
      _ = _ := Nat.prod_primeFactors_of_squarefree he'
  subst e
  have hkl : k = l := by
    apply Nat.dvd_antisymm
    · apply (coprime_aux hk hd' hy).dvd_of_dvd_mul_right
      change k ∣ l*y
      rw [← hkv]
      exact dvd_mul_right _ _
    · apply (coprime_aux hl he'' hv).dvd_of_dvd_mul_right
      change l ∣ k*v
      rw [hkv]
      exact dvd_mul_right _ _
  subst l
  have hux := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd.ne_zero) hdu
  have hvy := Nat.eq_of_mul_eq_mul_left hk hkv
  rw [hux,hvy]

theorem lift_identity (s : Finset Pair) (L : ℝ) :
    (∑ z ∈ lifts s L, pairWeight (combine z)) =
      ∑ x ∈ s, pairWeight x * mass x.1.primeFactors L ^ 2 := by
  rw [lifts,Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_product,mass,sq,Finset.sum_mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [combine,pairWeight,Nat.cast_mul,one_div,mul_inv_rev]
  ring

def InWindow (a b : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ a ≤ Real.log n ∧ Real.log n ≤ b

theorem InWindow.extend {a b L : ℝ} {d u : ℕ} {S : Finset ℕ} (h : InWindow a b d)
    (hu : u ∈ packet S L) : InWindow a (b+L) (d*u) := by
  obtain ⟨hd,hda,hdb⟩ := h
  obtain ⟨hu',hl,_⟩ := mem_packet.mp hu
  have h₁ : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u from hu')
  refine ⟨Nat.mul_pos hd hu',?_⟩
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  exact ⟨hda.trans (le_add_of_nonneg_right (Real.log_nonneg h₁)),add_le_add hdb hl⟩

def InBox (a b c d : ℝ) (x : Pair) : Prop :=
  Reduced x ∧ InWindow a b x.1 ∧ InWindow c d x.2

theorem finite_bound {a b c d L : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hL : 0 ≤ L)
    (s : Finset Pair) (hs : ∀ x ∈ s, InBox a b c d x) :
    (∑ x ∈ s, pairWeight x * mass x.1.primeFactors L ^ 2) ≤
      (1 + (b+L) - a) * (1 + (d+L) - c) := by
  let r := lifts s L
  let p := r.image fun z => (combine z).1
  let q := r.image fun z => (combine z).2
  have hz : ∀ z ∈ r, InWindow a (b+L) (combine z).1 ∧ InWindow c (d+L) (combine z).2 := by
    intro z hz
    obtain ⟨hx,hu⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hu
    exact ⟨(hs z.1 hx).2.1.extend hu,(hs z.1 hx).2.2.extend hv⟩
  have hp := harmonic_bound (a := a) (b := b+L) (by linarith) p (by
    intro n hn
    obtain ⟨z,hm,rfl⟩ := Finset.mem_image.mp hn
    exact (hz z hm).1)
  have hq := harmonic_bound (a := c) (b := d+L) (by linarith) q (by
    intro n hn
    obtain ⟨z,hm,rfl⟩ := Finset.mem_image.mp hn
    exact (hz z hm).2)
  rw [← lift_identity]
  apply le_trans (b := ∑ x ∈ p ×ˢ q, pairWeight x)
  · refine Finset.sum_le_sum_of_injOn combine
      (combine_injective (fun x hx => (hs x hx).1)) ?_ (fun _ _ => le_rfl) ?_
    · intro x hx
      obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz',Finset.mem_image_of_mem _ hz'⟩
    · intro x _ _
      unfold pairWeight
      positivity
  · rw [Finset.sum_product]
    apply le_trans (b := (∑ n ∈ p, 1/(n:ℝ)) * ∑ n ∈ q, 1/(n:ℝ))
    · rw [Finset.sum_mul_sum]
      exact le_rfl
    · exact mul_le_mul hp hq (by positivity) (by linarith)

private theorem choose_width (u v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧
      (u + 2*σ) * (v + 2*σ) / (1-σ)^2 < u*v + ε := by
  let G (r : ℝ) := (u + 2*r) * (v + 2*r) / (1-r)^2
  have hcont : ContinuousAt G 0 := by
    unfold G
    fun_prop (disch := norm_num)
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let σ := min (δ/2) (1/2)
  have hσ : 0 < σ := by unfold σ; positivity
  have hclose : dist σ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hσ]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hval := h hclose
  rw [Real.dist_eq,show G 0 = u*v by simp [G]] at hval
  exact ⟨σ,hσ,(min_le_right _ _).trans_lt (by norm_num),
    by change G σ < _; linarith [(abs_lt.mp hval).2]⟩

theorem eventual_box_bound {a b c d ε : ℝ} (hab : a ≤ b) (hb : b ≤ 1) (hcd : c ≤ d)
    (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ s : Finset Pair,
      (∀ x ∈ s, InBox (a * Real.log T) (b * Real.log T)
        (c * Real.log T) (d * Real.log T) x) →
      (∑ x ∈ s, arithWeight x) / (Real.log T)^2 ≤ (b-a)*(d-c) + ε := by
  obtain ⟨σ,hσ,hσ',he⟩ := choose_width (b-a) (d-c) hε
  filter_upwards [eventual_mass hσ,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/σ))] with T hm hT
  intro s hs
  set t := Real.log T
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hT
  have ht' : 1 ≤ σ*t := by rw [mul_comm]; exact (div_le_iff₀ hσ).mp hT
  have hσ₁ : 0 < 1 - σ := sub_pos.mpr hσ'
  have hab' := mul_le_mul_of_nonneg_right hab ht.le
  have hcd' := mul_le_mul_of_nonneg_right hcd ht.le
  apply le_trans _ he.le
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ ((1-σ)^2)]
  calc
    _ ≤ ∑ x ∈ s, pairWeight x * mass x.1.primeFactors (σ*t) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨hred,hd,_⟩ := hs x hx
      have hdt : Real.log x.1 ≤ t :=
        hd.2.2.trans (mul_le_of_le_one_left ht.le hb)
      have hmx := hm x.1 hred.1 hdt
      rw [arithWeight,← mul_assoc,mul_comm ((1-σ)^2),mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmx 2)
        (by unfold pairWeight; positivity)
    _ ≤ (1+(b*t+σ*t)-a*t) * (1+(d*t+σ*t)-c*t) :=
      finite_bound hab' hcd' (by positivity) s hs
    _ ≤ ((b-a+2*σ)*t) * ((d-c+2*σ)*t) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    _ = _ := by ring

end StrictPCE.SmoothLift
end
end

-- PrimeError.RectangleDiagonal
section
noncomputable section

open Filter StrictPCE.SmoothLift

open scoped Topology ComplexConjugate

namespace StrictPCE.Coefficient.Rectangle

def support (T : ℝ) : Finset Pair :=
  let s := Finset.Icc 1 ⌊Real.sqrt T⌋₊
  (s ×ˢ s).filter fun x =>
    Squarefree x.1 ∧ Nat.Coprime x.1 x.2 ∧
    3/10 < Real.log x.1 / Real.log T ∧ Real.log x.1 / Real.log T < 29/60 ∧
    1/60 < Real.log x.2 / Real.log T ∧ Real.log x.2 / Real.log T < 1/10

def coeff (x : Pair) : ℝ := mobiusWeight x.1 / Real.sqrt ((x.1:ℝ) * x.2)

def freq (x : Pair) : ℝ := Real.log ((x.2:ℝ) / x.1)

def waveTerm (z : ℝ) (x : Pair) : ℂ :=
  ↑(coeff x) * Complex.exp (↑(z * freq x) * Complex.I)

def atom (T z : ℝ) (x : Pair) : ℂ :=
  rotation z / ↑(Real.log T) * waveTerm z x

theorem test_eq (γ : ℕ → ℝ) (T : ℝ) (j : ℕ) :
    test γ T j = ∑ x ∈ support T, atom T (γ j) x := by
  simp only [test, support, Finset.sum_filter, Finset.sum_product,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hd : Squarefree d
  · simp only [term, atom, waveTerm, coeff, freq, hd, true_and]
    split <;> simp
  · simp [term,hd,mobiusWeight,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]

def diagonal (T : ℝ) : ℝ :=
  (∑ x ∈ support T, arithWeight x) / (Real.log T)^2

theorem coeff_sq {x : Pair} (hx : Squarefree x.1) :
    coeff x ^ 2 = arithWeight x := by
  have hμ : (ArithmeticFunction.moebius x.1 : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hx
  rw [coeff,div_pow, Real.sq_sqrt (by positivity),mobiusWeight,div_pow,mul_pow,hμ]
  simp only [arithWeight,pairWeight,div_eq_mul_inv,mul_inv_rev]
  ring

theorem support_box {T : ℝ} (hT : 0 < Real.log T) {x : Pair}
    (hx : x ∈ support T) :
    InBox (3/10 * Real.log T) (29/60 * Real.log T)
      (1/60 * Real.log T) (1/10 * Real.log T) x := by
  obtain ⟨hm,hs,hc,ha,hb,he,hf⟩ := Finset.mem_filter.mp hx
  obtain ⟨hd,hk⟩ := Finset.mem_product.mp hm
  have hd' : 0 < x.1 := (Finset.mem_Icc.mp hd).1
  have hk' : 0 < x.2 := (Finset.mem_Icc.mp hk).1
  exact ⟨⟨hs,hc,hk'⟩,⟨hd',((lt_div_iff₀ hT).mp ha).le,((div_lt_iff₀ hT).mp hb).le⟩,
    ⟨hk',((lt_div_iff₀ hT).mp he).le,((div_lt_iff₀ hT).mp hf).le⟩⟩

theorem diagonal_eventual {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, diagonal T ≤ A + ε := by
  filter_upwards [eventual_box_bound (a := 3/10) (b := 29/60)
    (c := 1/60) (d := 1/10) (by norm_num) (by norm_num) (by norm_num) hε,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with T h hT
  have he := h (support T) (fun _ hx => support_box hT hx)
  rw [A_eq,diagonal]
  norm_num at he ⊢
  exact he

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.FullWeightsCore
section
noncomputable section

open Finset ArithmeticFunction

namespace StrictPCE.FullWeights

abbrev Index := ℕ × ℕ

def box (D K : ℕ) : Finset Index :=
  (Icc 1 D ×ˢ Icc 1 K).filter (fun i => i.1.Coprime i.2)

def Reduced (i : Index) : Prop := 0 < i.1 ∧ 0 < i.2 ∧ i.1.Coprime i.2

theorem mem_box {D K : ℕ} {i : Index} :
    i ∈ box D K ↔ Reduced i ∧ i.1 ≤ D ∧ i.2 ≤ K := by
  simp only [box, mem_filter, mem_product, mem_Icc, Reduced]
  exact ⟨fun h => ⟨⟨h.1.1.1, h.1.2.1, h.2⟩, h.1.1.2, h.1.2.2⟩,
    fun h => ⟨⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2.1, h.2.2⟩⟩, h.1.2.2⟩⟩

theorem Reduced.swap {i : Index} (h : Reduced i) : Reduced i.swap :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem mem_swap {D K : ℕ} {i : Index} (h : i ∈ box D K) : i.swap ∈ box K D := by
  obtain ⟨hr, hd, hk⟩ := mem_box.mp h
  exact mem_box.mpr ⟨hr.swap, hk, hd⟩

def mass (i : Index) : ℝ := (i.1 : ℝ) * i.2

theorem Reduced.mass_pos {i : Index} (h : Reduced i) : 0 < mass i :=
  mul_pos (by exact_mod_cast h.1) (by exact_mod_cast h.2.1)

def Climbs (i j : Index) (n : ℕ) : Prop :=
  j.2 * i.1 = n * (i.2 * j.1)

def up (i j : Index) : ℝ :=
  if j.1 ∣ i.1 ∧ i.2 ∣ j.2 then
    vonMangoldt ((i.1 / j.1) * (j.2 / i.2)) / (↑(j.2 / i.2) : ℝ)
  else 0

def edge (i j : Index) : ℝ := up i j + up i.swap j.swap

lemma climbs_of_dvd {i j : Index} (hd : j.1 ∣ i.1) (hk : i.2 ∣ j.2) :
    Climbs i j ((i.1 / j.1) * (j.2 / i.2)) := by
  unfold Climbs
  calc
    _ = (j.2 / i.2 * i.2) * (i.1 / j.1 * j.1) := by
      rw [Nat.div_mul_cancel hd, Nat.div_mul_cancel hk]
    _ = _ := by ac_rfl

lemma Climbs.parts {i j : Index} {n : ℕ} (h : Climbs i j n)
    (hi : Reduced i) (hj : Reduced j) :
    j.1 ∣ i.1 ∧ i.2 ∣ j.2 ∧ (i.1 / j.1) * (j.2 / i.2) = n := by
  have hd : j.1 ∣ i.1 := by
    apply hj.2.2.dvd_of_dvd_mul_left
    rw [show j.2 * i.1 = _ from h]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hk : i.2 ∣ j.2 := by
    apply hi.2.2.symm.dvd_of_dvd_mul_right
    rw [show j.2 * i.1 = _ from h]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact ⟨hd, hk, Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hi.2.1 hj.1)
    (Eq.trans (Eq.symm (climbs_of_dvd hd hk)) h)⟩

theorem up_weighted_symmetry (i j : Index) :
    up i j / mass i = up j.swap i.swap / mass j := by
  simp only [up, Prod.fst_swap, Prod.snd_swap]
  by_cases h : j.1 ∣ i.1 ∧ i.2 ∣ j.2
  · rw [ite_eq_left h, ite_eq_left (And.intro h.2 h.1), Nat.mul_comm (j.2 / i.2)]
    have he : (↑(j.2 / i.2) : ℝ) * mass i = (↑(i.1 / j.1) : ℝ) * mass j := by
      unfold mass
      have hd : (↑(i.1 / j.1) : ℝ) * j.1 = i.1 := by exact_mod_cast Nat.div_mul_cancel h.1
      have hk : (↑(j.2 / i.2) : ℝ) * i.2 = j.2 := by exact_mod_cast Nat.div_mul_cancel h.2
      rw [← mul_assoc _ (j.1 : ℝ), hd, mul_left_comm, hk]
    rw [div_div, div_div, he]
  · have h' : ¬ (i.2 ∣ j.2 ∧ j.1 ∣ i.1) := fun h' => h h'.symm
    rw [ite_eq_right h, ite_eq_right h', zero_div, zero_div]

lemma up_self {i : Index} (hi : Reduced i) : up i i = 0 := by
  simp [up, Nat.div_self hi.1, Nat.div_self hi.2.1]

private lemma reverse_zero {i j : Index} (hi : Reduced i)
    (hd : j.1 ∣ i.1) (hk : i.2 ∣ j.2) : up i.swap j.swap = 0 := by
  by_cases h : j.2 ∣ i.2 ∧ i.1 ∣ j.1
  · have he : i = j := Prod.ext (Nat.dvd_antisymm h.2 hd) (Nat.dvd_antisymm hk h.1)
    subst j
    exact up_self hi.swap
  · simp only [up, Prod.fst_swap, Prod.snd_swap, ite_eq_right h]

theorem edge_of_climbs {i j : Index} {n : ℕ} (hi : Reduced i) (hj : Reduced j)
    (he : Climbs i j n) :
    edge i j = vonMangoldt n * Real.sqrt (mass i / (n * mass j)) := by
  obtain ⟨hd, hk, ha⟩ := he.parts hi hj
  have hD : (↑(i.1 / j.1) : ℝ) * j.1 = i.1 := by exact_mod_cast Nat.div_mul_cancel hd
  have hK : (↑(j.2 / i.2) : ℝ) * i.2 = j.2 := by exact_mod_cast Nat.div_mul_cancel hk
  have hB : 0 < (↑(j.2 / i.2) : ℝ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hj.2.1 hk) hi.2.1
  have hm : (n : ℝ) * mass j = mass i * (↑(j.2 / i.2) : ℝ)^2 := by
    rw [← ha, Nat.cast_mul, mass, mass]
    calc
      _ = ((↑(i.1 / j.1) : ℝ) * j.1) * ((↑(j.2 / i.2) : ℝ) * j.2) := by ring
      _ = _ := by rw [hD, ← hK]; ring
  rw [edge, reverse_zero hi hd hk, add_zero, up, ite_eq_left (And.intro hd hk), ha, hm]
  have hmi := hi.mass_pos
  have heq : mass i / (mass i * (↑(j.2 / i.2) : ℝ)^2) = (1 / (↑(j.2 / i.2) : ℝ))^2 := by
    field_simp
  rw [heq, Real.sqrt_sq (by positivity), mul_one_div]

end StrictPCE.FullWeights
end
end

-- PrimeError.FullWeightsRows
section
noncomputable section

open Finset ArithmeticFunction

namespace StrictPCE.FullWeights

def M (A : ℕ) := ∑ b ∈ Ioc 1 A, vonMangoldt b / (b : ℝ)

def strip (d q : ℕ) := d / q ^ d.factorization q

lemma up_reindex {D K d k : ℕ} (hi : (d, k) ∈ box D K) (F : Index → ℝ) :
    ∑ j ∈ box D K, up (d,k) j * F j =
      ∑ b ∈ Icc 1 (K/k), ∑ t ∈ d.divisors with t.Coprime b,
        vonMangoldt (d / t * b) / (b : ℝ) * F (t,k*b) := by
  obtain ⟨⟨hd, hk, hdk⟩, hdD, _⟩ := mem_box.mp hi
  change 0 < d at hd
  change 0 < k at hk
  change d.Coprime k at hdk
  let s := (box D K).filter (fun j => j.1 ∣ d ∧ k ∣ j.2)
  let t := (Icc 1 (K/k) ×ˢ d.divisors).filter (fun a => a.2.Coprime a.1)
  have hs : ∀ j, j ∈ s ↔ j ∈ box D K ∧ j.1 ∣ d ∧ k ∣ j.2 := fun j => mem_filter
  have ht : ∀ a, a ∈ t ↔ (1 ≤ a.1 ∧ a.1 ≤ K/k) ∧ a.2 ∣ d ∧ a.2.Coprime a.1 := by
    intro a
    simp only [t, mem_filter, mem_product, mem_Icc, Nat.mem_divisors, hd.ne', ne_eq,
      not_false_eq_true, and_true, and_assoc]
  calc
    _ = ∑ j ∈ s, up (d,k) j * F j := by
      unfold s
      rw [sum_filter]
      exact sum_congr rfl fun j _ => by
        by_cases h : j.1 ∣ d ∧ k ∣ j.2 <;> simp [up, h]
    _ = ∑ a ∈ t, vonMangoldt (d / a.2 * a.1) / (a.1 : ℝ) * F (a.2,k*a.1) := by
      symm
      refine sum_bij (fun a _ => (a.2, k*a.1)) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨⟨ha1,hak⟩, htd, hta⟩ := (ht _).mp ha
        have htle := (Nat.le_of_dvd hd htd).trans hdD
        have hkb : k * a.1 ≤ K := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hk).mp hak
        exact (hs _).mpr ⟨mem_box.mpr ⟨⟨Nat.pos_of_dvd_of_pos htd hd, Nat.mul_pos hk ha1,
          (Nat.Coprime.of_dvd_left htd hdk).mul_right hta⟩, htle, hkb⟩, htd, dvd_mul_right _ _⟩
      · intro a _ b _ he
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left hk (congrArg Prod.snd he)) (congrArg Prod.fst he)
      · intro j hj
        obtain ⟨hbox, htd, hk'⟩ := (hs _).mp hj
        obtain ⟨hj', _, hjK⟩ := mem_box.mp hbox
        have h1 := Nat.div_pos (Nat.le_of_dvd hj'.2.1 hk') hk
        have h2 : j.2 / k ≤ K / k := Nat.div_le_div_right hjK
        have h3 := Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd hk') hj'.2.2
        exact ⟨(j.2 / k, j.1), (ht _).mpr ⟨⟨h1,h2⟩, htd, h3⟩,
          Prod.ext rfl (Nat.mul_div_cancel' hk')⟩
      · intro a ha
        have he := ((ht _).mp ha).2.1
        simp [up, he, Nat.mul_div_cancel_left _ hk]
    _ = _ := by
      unfold t
      rw [sum_filter, sum_product]
      exact sum_congr rfl fun b _ => by rw [sum_filter]

private lemma growth_unique {d t q s : ℕ} (hq : q.Prime) (hs : 0 < s)
    (ht : t ∣ d) (hcop : t.Coprime (q^s)) (hpow : IsPrimePow (d / t * q^s)) :
    strip d q = t := by
  obtain ⟨p, e, hp, _, he⟩ := (isPrimePow_nat_iff _).mp hpow
  have hqp : q ∣ p := hq.dvd_of_dvd_pow (by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_pow_self q hs.ne') _)
  have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  subst p
  have hdiv : d / t ∣ q^e := by rw [he]; exact dvd_mul_right _ _
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq).mp hdiv
  have hdt : d = q^j * t := by rw [← hj, Nat.div_mul_cancel ht]
  have hqnd : ¬q ∣ t := hq.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_right (dvd_pow_self q hs.ne') hcop).symm
  rw [hdt]
  exact Nat.ordCompl_pow_mul_of_not_dvd j hq hqnd

lemma growth_sum {d b : ℕ} (hd : 0 < d) (hb : 1 < b) (f : ℕ → ℝ) :
    (∑ t ∈ d.divisors with t.Coprime b,
      vonMangoldt (d / t * b) / (b : ℝ) * f t) =
      vonMangoldt b / (b : ℝ) * f (strip d b.minFac) := by
  by_cases h : IsPrimePow b
  · obtain ⟨q, s, hq, hs, rfl⟩ := (isPrimePow_nat_iff b).mp h
    have ht : strip d q ∈ d.divisors := Nat.mem_divisors.mpr ⟨Nat.ordCompl_dvd d q, hd.ne'⟩
    have hcop : (strip d q).Coprime (q^s) := (Nat.coprime_ordCompl hq hd.ne').symm.pow_right _
    rw [sum_eq_single_of_mem (strip d q) (mem_filter.mpr ⟨ht,hcop⟩)]
    · have hdiv : d / strip d q = q ^ d.factorization q :=
        Nat.div_eq_of_eq_mul_left (Nat.ordCompl_pos _ hd.ne')
          (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
      rw [Nat.pow_minFac hs.ne', hq.minFac_eq, hdiv, ← pow_add,
        vonMangoldt_apply_pow (by omega : d.factorization q + s ≠ 0),
        vonMangoldt_apply_pow hs.ne']
    · intro t ht hne
      obtain ⟨ht', hcop'⟩ := mem_filter.mp ht
      have hz : vonMangoldt (d / t * q^s) = 0 := vonMangoldt_eq_zero_iff.mpr fun hp =>
        hne (growth_unique hq hs (Nat.mem_divisors.mp ht').1 hcop' hp).symm
      rw [hz, zero_div, zero_mul]
  · rw [vonMangoldt_eq_zero_iff.mpr h, zero_div, zero_mul]
    refine sum_eq_zero fun t _ => ?_
    have hz : vonMangoldt (d / t * b) = 0 := vonMangoldt_eq_zero_iff.mpr fun hp =>
      h (hp.dvd (dvd_mul_left _ _) hb.ne')
    rw [hz, zero_div, zero_mul]

theorem up_action {D K d k : ℕ} (hi : (d,k) ∈ box D K) (F : Index → ℝ) :
    ∑ j ∈ box D K, up (d,k) j * F j =
      (∑ a ∈ d.divisors, vonMangoldt a * F (d / a, k)) +
      ∑ b ∈ Ioc 1 (K/k), vonMangoldt b / (b : ℝ) * F (strip d b.minFac, k*b) := by
  obtain ⟨⟨hd, hk, _⟩, _, hkK⟩ := mem_box.mp hi
  have hk' : 1 ≤ K/k := Nat.div_pos hkK hk
  rw [up_reindex hi, ← add_sum_Ioc_eq_sum_Icc hk']
  congr 1
  · have heq : d.divisors.filter (fun t => t.Coprime 1) = d.divisors :=
      filter_true_of_mem fun _ _ => Nat.coprime_one_right _
    rw [heq]
    simp only [Nat.cast_one, div_one, mul_one]
    rw [← Nat.sum_div_divisors d (fun a => vonMangoldt a * F (d/a,k))]
    refine sum_congr rfl fun t ht => ?_
    rw [Nat.div_div_self (Nat.mem_divisors.mp ht).1 (Nat.mem_divisors.mp ht).2]
  · exact sum_congr rfl fun b hb => growth_sum hd (mem_Ioc.mp hb).1 (fun t => F (t,k*b))

theorem swap_sum {D K : ℕ} (f : Index → ℝ) :
    ∑ i ∈ box D K, f i.swap = ∑ i ∈ box K D, f i := by
  exact sum_bij' (fun i _ => i.swap) (fun i _ => i.swap)
    (fun _ hi => mem_swap hi) (fun _ hi => mem_swap hi)
    (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _) (fun _ _ => rfl)

end StrictPCE.FullWeights
end
end

-- PrimeError.FullWeightsMertens
section
noncomputable section

open Finset ArithmeticFunction

namespace StrictPCE.FullWeights

lemma multiples_count (A b : ℕ) (hb : 0 < b) :
    ((Ioc 0 A).filter (b ∣ ·)).card = A/b := by
  have eq : ((Ioc 0 A).filter (b ∣ ·)).card = (Ioc 0 (A/b)).card := by
    symm
    apply card_bij' (fun t _ => t*b) (fun n _ => n/b)
    · intro t ht
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos (mem_Ioc.mp ht).1 hb,
        (Nat.le_div_iff_mul_le hb).mp (mem_Ioc.mp ht).2⟩, dvd_mul_left _ _⟩
    · intro n hn
      obtain ⟨hn,hbn⟩ := mem_filter.mp hn
      have hle := Nat.le_of_dvd (mem_Ioc.mp hn).1 hbn
      exact mem_Ioc.mpr ⟨Nat.div_pos hle hb, Nat.div_le_div_right (mem_Ioc.mp hn).2⟩
    · exact fun t _ => Nat.mul_div_cancel _ hb
    · exact fun n hn => Nat.div_mul_cancel (mem_filter.mp hn).2
  simpa using eq

lemma log_factorial_sum (A : ℕ) :
    (∑ n ∈ Ioc 0 A, Real.log n) =
      ∑ b ∈ Ioc 0 A, vonMangoldt b * (↑(A/b) : ℝ) := by
  have hs (n : ℕ) (hn : n ∈ Ioc 0 A) :
      Real.log n = ∑ b ∈ Ioc 0 A, if b ∣ n then vonMangoldt b else 0 := by
    have hp := (mem_Ioc.mp hn).1
    have he : (Ioc 0 A).filter (· ∣ n) = n.divisors := by
      ext b
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,hp.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,
        (Nat.le_of_dvd hp h.1).trans (mem_Ioc.mp hn).2⟩,h.1⟩⟩
    rw [← sum_filter, he, vonMangoldt_sum]
  rw [sum_congr rfl hs, sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, multiples_count A b (mem_Ioc.mp hb).1,
    mul_comm]

lemma M_eq (A : ℕ) : M A = ∑ b ∈ Ioc 0 A, vonMangoldt b / (b : ℝ) := by
  refine sum_subset (Ioc_subset_Ioc_left zero_le_one) ?_
  intro b hb h
  have he : b = 1 := by
    simp only [mem_Ioc] at hb h
    omega
  simp [he]

lemma M_sandwich (A : ℕ) :
    let s := ∑ n ∈ Ioc 0 A, Real.log n
    s ≤ (A : ℝ) * M A ∧ (A : ℝ) * M A ≤ s + Chebyshev.psi A := by
  dsimp
  rw [log_factorial_sum, M_eq, mul_sum, Chebyshev.psi, Nat.floor_natCast, ← sum_add_distrib]
  have h (b : ℕ) (hb : b ∈ Ioc 0 A) :
      vonMangoldt b * (↑(A/b) : ℝ) ≤ A * (vonMangoldt b / (b:ℝ)) ∧
      A * (vonMangoldt b / (b:ℝ)) ≤ vonMangoldt b * (↑(A/b) : ℝ) + vonMangoldt b := by
    have hb' := (mem_Ioc.mp hb).1
    have hb0 : 0 < (b : ℝ) := by exact_mod_cast hb'
    have hl : (↑(A/b) : ℝ) ≤ A / (b:ℝ) := by
      rw [le_div_iff₀ hb0]
      exact_mod_cast Nat.div_mul_le_self A b
    have hu : (A : ℝ) / b ≤ (↑(A/b) : ℝ) + 1 := by
      rw [div_le_iff₀ hb0]
      have ht : A < (A/b+1)*b := (Nat.div_lt_iff_lt_mul hb').mp (Nat.lt_succ_self _)
      exact_mod_cast ht.le
    have hn := vonMangoldt_nonneg (n := b)
    rw [show A * (vonMangoldt b / (b:ℝ)) = vonMangoldt b * (A / (b:ℝ)) by ring]
    exact ⟨mul_le_mul_of_nonneg_left hl hn, by
      simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hu hn⟩
  exact ⟨sum_le_sum fun b hb => (h b hb).1, sum_le_sum fun b hb => (h b hb).2⟩

lemma log_factorial_lower (A : ℕ) :
    A * (Real.log (A:ℝ) - 1) ≤ ∑ n ∈ Ioc 0 A, Real.log n := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    push_cast
    by_cases h : A = 0
    · norm_num [h]
    have ha : 0 < (A:ℝ) := by positivity
    have hx := Real.log_le_sub_one_of_pos (div_pos (add_pos ha zero_lt_one) ha)
    rw [Real.log_div (by positivity) ha.ne', le_sub_iff_add_le,
      le_div_iff₀ ha] at hx
    linarith

lemma M_lower {A : ℕ} (ha : 0 < A) : Real.log A - 1 ≤ M A := by
  have ha' : 0 < (A:ℝ) := by positivity
  exact (mul_le_mul_iff_right₀ ha').mp ((log_factorial_lower A).trans (M_sandwich A).1)

def rowConstant := Real.log 4 + 4

lemma M_upper {A : ℕ} (ha : 0 < A) : M A ≤ Real.log A + rowConstant := by
  have ha' : 0 < (A:ℝ) := by positivity
  have hu : (∑ n ∈ Ioc 0 A, Real.log n) ≤ (A:ℝ) * Real.log A := by
    have hs := sum_le_sum (s := Ioc (0:ℕ) A) (f := fun n : ℕ => Real.log (n:ℝ))
      (g := fun _ => Real.log A) (fun n hn => Real.log_le_log
        (by exact_mod_cast (mem_Ioc.mp hn).1) (by exact_mod_cast (mem_Ioc.mp hn).2))
    simpa only [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero] using hs
  have hh := (M_sandwich A).2.trans (add_le_add hu (Chebyshev.psi_le_const_mul_self ha'.le))
  apply (mul_le_mul_iff_right₀ ha').mp
  unfold rowConstant
  linarith

end StrictPCE.FullWeights
end
end

-- PrimeError.RectangleOperator
section
noncomputable section

open Finset ArithmeticFunction StrictPCE.FullWeights

open StrictPCE.SmoothLift (Pair)

namespace StrictPCE.Coefficient.Rectangle

def directedPower (T : ℝ) (i j : Pair) : ℝ :=
  ∑ n ∈ Icc 1 ⌊T⌋₊, if i.2*j.1 = n*(j.2*i.1) then
    (vonMangoldt n : ℝ) / Real.sqrt n else 0

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.LinearTest
section
noncomputable section

open Filter Set Real MeasureTheory

namespace StrictPCE.Coefficient

lemma linear_point {η : ℂ} {w r : ℝ} (hη : ‖η‖ = 1) (hw : w ∈ Icc (0:ℝ) 1)
    (H : ℂ) :
    2 * r * ‖η + (w : ℂ) * η * H‖ ≤ r^2 + 1 + 2 * (w * H.re) + w * ‖H‖^2 := by
  have he : η + (w : ℂ) * η * H = η * (1 + (w : ℂ) * H) := by ring
  have h := sq_nonneg (r - ‖1 + (w : ℂ) * H‖)
  have he' : ‖1 + (w : ℂ) * H‖^2 = 1 + w^2 * ‖H‖^2 + 2 * (w * H.re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_one, one_mul,
      Complex.conj_re, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, Complex.re_ofReal_mul]
  rw [he, norm_mul, hη, one_mul]
  have hw' := mul_le_of_le_one_left hw.1 hw.2
  nlinarith only [h,he',mul_le_mul_of_nonneg_right hw' (sq_nonneg ‖H‖)]

theorem linear_raw {n : ℕ} {η : ℕ → ℂ} {w : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hη : ∀ j < n, ‖η j‖ = 1) (hw : Weights n w) (H : ℕ → ℂ) :
    2 * r * ‖∑ j ∈ Finset.range n, η j‖ ≤
      (n : ℝ) * (r^2 + 1) + 2 * (∑ j ∈ Finset.range n, w j * (H j).re) +
      (∑ j ∈ Finset.range n, w j * ‖H j‖ ^ 2) +
      2 * r * ‖∑ j ∈ Finset.range n, ↑(w j) * η j * H j‖ := by
  let f (j : ℕ) := (w j : ℂ) * η j * H j
  have hp := Finset.sum_le_sum (s := Finset.range n)
    (fun j hj => linear_point (r := r) (hη j (Finset.mem_range.mp hj))
      (hw j (Finset.mem_range.mp hj)) (H j))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hp
  have h := mul_le_mul_of_nonneg_left
    (norm_sum_le (Finset.range n) (fun j => η j + f j)) (show 0 ≤ 2*r by positivity)
  have h' := h.trans hp
  rw [Finset.sum_add_distrib] at h'
  have hsub := norm_sub_le ((∑ j ∈ Finset.range n, η j) + ∑ j ∈ Finset.range n, f j)
    (∑ j ∈ Finset.range n, f j)
  rw [add_sub_cancel_right] at hsub
  apply (mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 2*r)).trans
  rw [mul_add]
  exact add_le_add_left h' _

theorem linear_bound {n : ℕ} {η : ℕ → ℂ} {w : ℕ → ℝ}
    (hη : ∀ j < n, ‖η j‖ = 1) (hw : Weights n w) (H : ℕ → ℂ) :
    (‖∑ j ∈ Finset.range n, η j‖ / n)^2 ≤
      1 + 2 * (meanRe n w H + translate n η w H) + meanSq n w H := by
  by_cases hn : n = 0
  · simp [hn, meanRe, meanSq, translate]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  let r := ‖∑ j ∈ Finset.range n, η j‖ / n
  have hr : 0 ≤ r := by unfold r; positivity
  have h1 : r ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    have hc := norm_sum_le_of_le (Finset.range n)
      (fun j hj => (hη j (Finset.mem_range.mp hj)).le)
    simpa using hc
  have h := div_le_div_of_nonneg_right (linear_raw hr hη hw H) (Nat.cast_nonneg (α := ℝ) n)
  simp only [add_div, mul_div_assoc (2*r), mul_div_assoc (2 : ℝ),
    mul_div_cancel_left₀ _ hn'] at h
  have hs := mul_le_of_le_one_left (show 0 ≤ translate n η w H by unfold translate; positivity) h1
  change 2*r*r ≤ r^2+1 + 2*meanRe n w H + meanSq n w H + 2*r*translate n η w H at h
  change r^2 ≤ _
  linarith only [hs,h]

variable (γ : ℕ → ℝ) (N : ℝ → ℕ)

def LinearSaving (δ c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
    ∃ (w : ℕ → ℝ) (H : ℕ → ℂ), Weights (N T) w ∧
      2 * (meanRe (N T) w H + translate (N T) (unitPhase γ δ T) w H) +
        meanSq (N T) w H ≤ -c + ε

theorem gain_of_linear {δ c d : ℝ} (ht : LinearSaving γ N δ c)
    (hd : d ≤ 1) (hc : 2*d-d^2 ≤ c) : d ≤ fixedDeficit γ N δ := by
  unfold fixedDeficit
  rw [le_sub_comm]
  have hlo : ∀ᶠ T in atTop, 0 ≤ z γ N T (2 + δ) :=
    Eventually.of_forall fun _ => wave_nonneg γ _ _
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_le_of_le (isBoundedUnder_of_eventually_ge hlo).isCoboundedUnder_le
  filter_upwards [ht (ε^2) (by positivity)] with T hT
  obtain ⟨w,H,hw,h⟩ := hT
  have hi : (z γ N T (2 + δ))^2 ≤ 1 +
      2 * (meanRe (N T) w H + translate (N T) (unitPhase γ δ T) w H) + meanSq (N T) w H :=
    linear_bound (fun j _ => unitPhase_norm γ δ T j) hw H
  by_contra! hno
  have he := pow_lt_pow_left₀ hno (by linarith : 0 ≤ 1-d+ε) (by decide : (2:ℕ) ≠ 0)
  nlinarith only [he,hi,h,hc,mul_nonneg (sub_nonneg.mpr hd) hε.le]

namespace Rectangle

end Rectangle

end StrictPCE.Coefficient
end
end

-- PrimeError.RectanglePhases
section
noncomputable section

open Filter StrictPCE.SmoothLift

open scoped Topology ComplexConjugate

namespace StrictPCE.Coefficient.Rectangle

def cis (x : ℝ) : ℂ := Complex.exp (↑x * Complex.I)

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis,cis,cis,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem cis_sub (x y : ℝ) : cis (x-y) = cis x * conj (cis y) := by
  rw [cis,cis,cis,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

theorem cis_re (x : ℝ) : (cis x).re = Real.cos x :=
  Complex.exp_ofReal_mul_I_re _

def angle (z : ℝ) := -z * Real.log (z / (2 * Real.pi)) + z + Real.pi / 4

theorem atom_eq (T z : ℝ) (x : Pair) :
    atom T z x = ↑(coeff x / Real.log T) * cis (angle z + z * freq x) := by
  rw [atom, waveTerm, cis_add,Complex.ofReal_div]
  unfold rotation cis angle
  ring

theorem atom_cross (T z : ℝ) (x y : Pair) :
    (atom T z x * conj (atom T z y)).re =
      coeff x * coeff y * Real.cos (z*(freq x - freq y)) / (Real.log T)^2 := by
  rw [atom_eq,atom_eq,map_mul,Complex.conj_ofReal,mul_mul_mul_comm,
    ← cis_sub,show angle z + z * freq x - (angle z + z * freq y) =
      z*(freq x - freq y) by ring,← Complex.ofReal_mul]
  simp only [Complex.mul_re,Complex.ofReal_re,cis_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

variable (γ : ℕ → ℝ)

def twisted (n : ℕ) (w : ℕ → ℝ) (v : ℝ) : ℂ :=
  ∑ j ∈ Finset.range n, ↑(w j) * cis (angle (γ j) + γ j * v)

def firstSum (T : ℝ) (n : ℕ) (w : ℕ → ℝ) (u : ℝ) : ℂ :=
  ∑ x ∈ support T, ↑(coeff x / Real.log T) * twisted γ n w (freq x + u)

theorem first_eq (T : ℝ) (n : ℕ) (w : ℕ → ℝ) (u : ℝ) :
    (∑ j ∈ Finset.range n, ↑(w j) * cis (u * γ j) * test γ T j) =
      firstSum γ T n w u := by
  simp only [firstSum,twisted,test_eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  rw [atom_eq, show angle (γ j) + γ j * (freq x + u) =
    u * γ j + (angle (γ j) + γ j * freq x) by ring,cis_add (u * γ j)]
  ring

theorem meanRe_eq (T : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    meanRe n w (test γ T) = (firstSum γ T n w 0).re / n := by
  rw [← first_eq, Complex.re_sum]
  simp [cis,meanRe,Complex.mul_re]

theorem translate_eq (T δ : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    translate n (unitPhase γ δ T) w (test γ T) =
      ‖firstSum γ T n w ((2+δ) * Real.log T)‖ / n := by
  rw [← first_eq]
  rfl

variable (N : ℝ → ℕ)

theorem freq_injOn {T : ℝ} : Set.InjOn freq ↑(support T) := by
  rintro ⟨d,k⟩ hx ⟨e,l⟩ hy he
  have hx' := Finset.mem_filter.mp hx
  have hy' := Finset.mem_filter.mp hy
  have hd : 0 < d := (Finset.mem_Icc.mp (Finset.mem_product.mp hx'.1).1).1
  have hk : 0 < k := (Finset.mem_Icc.mp (Finset.mem_product.mp hx'.1).2).1
  have hf : 0 < e := (Finset.mem_Icc.mp (Finset.mem_product.mp hy'.1).1).1
  have hl : 0 < l := (Finset.mem_Icc.mp (Finset.mem_product.mp hy'.1).2).1
  have hc : d.Coprime k := hx'.2.2.1
  have hg : e.Coprime l := hy'.2.2.1
  change Real.log ((k:ℝ)/d) = Real.log ((l:ℝ)/e) at he
  have hv := Real.log_injOn_pos (show (0:ℝ) < k / (d:ℝ) by positivity)
    (show (0:ℝ) < l / (e:ℝ) by positivity) he
  have hmul : k * e = l * d := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp hv
  have hde : d = e := by
    apply Nat.dvd_antisymm
    · apply hc.dvd_of_dvd_mul_left
      rw [hmul]
      exact dvd_mul_left _ _
    · apply hg.dvd_of_dvd_mul_left
      rw [← hmul]
      exact dvd_mul_left _ _
  subst e
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hd hmul)

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectangleSpacing
section
noncomputable section

open StrictPCE.SmoothLift Filter

namespace StrictPCE.Coefficient.Rectangle

theorem support_coordinates {T : ℝ} (hT : 1 < T) {x : Pair} (hx : x ∈ support T) :
    0 < x.1 ∧ 0 < x.2 ∧ (x.1:ℝ) ≤ T^(29/60:ℝ) ∧ (x.2:ℝ) ≤ T^(1/10:ℝ) := by
  obtain ⟨_,⟨hd,_,h₁⟩,hk,_,h₂⟩ := support_box (Real.log_pos hT) hx
  have hT' : 0 < T := by linarith
  refine ⟨hd,hk,?_,?_⟩
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow hT']
    exact h₁
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow hT']
    exact h₂

private theorem power_product {T : ℝ} (hT : 1 < T) :
    T^(29/60:ℝ) * T^(1/10:ℝ) = T^(7/12:ℝ) := by
  rw [← Real.rpow_add (by linarith : 0 < T)]
  norm_num

theorem support_card_le {T : ℝ} (hT : 1 < T) :
    ((support T).card:ℝ) ≤ T^(7/12:ℝ) := by
  have hT' : 0 < T := by linarith
  let s := Finset.Icc 1 ⌊T^(29/60:ℝ)⌋₊
  let r := Finset.Icc 1 ⌊T^(1/10:ℝ)⌋₊
  have hsr : support T ⊆ s ×ˢ r := by
    intro x hx
    obtain ⟨hd,hk,h₁,h₂⟩ := support_coordinates hT hx
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd,Nat.le_floor h₁⟩,
      Finset.mem_Icc.mpr ⟨hk,Nat.le_floor h₂⟩⟩
  have hcard : ((support T).card:ℝ) ≤ ((s ×ˢ r).card:ℝ) :=
    by exact_mod_cast Finset.card_le_card hsr
  apply hcard.trans
  simp only [Finset.card_product,s,r,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
  rw [← power_product hT]
  exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    (by positivity) (by positivity)

theorem cross_product_le {T : ℝ} (hT : 1 < T) {x y : Pair}
    (hx : x ∈ support T) (hy : y ∈ support T) :
    ((x.2 * y.1:ℕ):ℝ) ≤ T^(7/12:ℝ) := by
  have hT' : 0 < T := by linarith
  rw [Nat.cast_mul,mul_comm,← power_product hT]
  exact mul_le_mul (support_coordinates hT hy).2.2.1 (support_coordinates hT hx).2.2.2
    (by positivity) (by positivity)

theorem freq_sub_eq {T : ℝ} (hT : 1 < T) {x y : Pair}
    (hx : x ∈ support T) (hy : y ∈ support T) :
    freq x - freq y = Real.log ((x.2 * y.1:ℕ):ℝ) - Real.log ((y.2 * x.1:ℕ):ℝ) := by
  obtain ⟨hd,hk,_⟩ := support_coordinates hT hx
  obtain ⟨he,hl,_⟩ := support_coordinates hT hy
  rw [freq,freq,Nat.cast_mul,Nat.cast_mul,Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  ring

private theorem cross_log_bounds {T : ℝ} (hT : 1 < T) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hb : (m:ℝ) ≤ T^(7/12:ℝ))
    (hlt : Real.log n < Real.log m) :
    1 ≤ T^(7/12:ℝ) * (Real.log m - Real.log n) ∧ Real.log m - Real.log n ≤ Real.log T := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hmn : n < m := by exact_mod_cast (Real.log_lt_log_iff hn' hm').mp hlt
  have hgap : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m from hmn)
  have hl := Real.log_le_sub_one_of_pos (div_pos hn' hm')
  rw [Real.log_div hn'.ne' hm'.ne'] at hl
  have hratio : 1 / (m:ℝ) ≤ 1 - (n:ℝ)/m := by
    field_simp
    linarith
  have hlog : 1 / (m:ℝ) ≤ Real.log m - Real.log n := by linarith only [hl,hratio]
  constructor
  · exact ((div_le_iff₀' hm').mp hlog).trans
      (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hlt.le))
  · have hmt : (m:ℝ) ≤ T := hb.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hT.le (by norm_num : (7/12:ℝ) ≤ 1))
    exact (sub_le_self _ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n from hn)))).trans
      (Real.log_le_log hm' hmt)

theorem freq_spacing {T : ℝ} (hT : 1 < T) {x y : Pair}
    (hx : x ∈ support T) (hy : y ∈ support T) (hxy : freq y < freq x) :
    1 ≤ T^(7/12:ℝ) * (freq x - freq y) ∧ freq x - freq y ≤ Real.log T := by
  obtain ⟨hd,hk,_⟩ := support_coordinates hT hx
  obtain ⟨he,hl,_⟩ := support_coordinates hT hy
  have heq := freq_sub_eq hT hx hy
  rw [heq]
  exact cross_log_bounds hT (Nat.mul_pos hk he) (Nat.mul_pos hl hd)
    (cross_product_le hT hx hy) (by linarith)

private theorem half_row {T : ℝ} (hT : 1 < T) (f : Pair → ℝ)
    (hinj : Set.InjOn f ↑(support T))
    (hsep : ∀ x ∈ support T, ∀ y ∈ support T, f y < f x →
      1 ≤ T^(7/12:ℝ) * (f x - f y) ∧ f x - f y ≤ Real.log T)
    {i : Pair} (hi : i ∈ support T) :
    (∑ x ∈ support T, if f i < f x then 1 / (f x - f i) else 0) ≤
      T^(7/12:ℝ) * (1 + 2 * Real.log T) := by
  let B := T^(7/12:ℝ)
  let s := (support T).filter fun x => f i < f x
  let u (x : Pair) := B * (f x - f i)
  let bin (x : Pair) := ⌊u x⌋₊
  have hT' : 0 < T := by linarith
  have ht := Real.log_pos hT
  have hb : 0 < B := by unfold B; positivity
  have hb' : B ≤ T := by
    simpa [B] using Real.rpow_le_rpow_of_exponent_le hT.le (by norm_num : (7/12:ℝ) ≤ 1)
  have hu (x : Pair) (hx : x ∈ s) : 1 ≤ u x ∧ u x ≤ T*T := by
    obtain ⟨hx,hix⟩ := Finset.mem_filter.mp hx
    obtain ⟨hl,hr⟩ := hsep x hx i hi hix
    exact ⟨hl,mul_le_mul hb' (hr.trans (Real.log_le_self hT'.le))
      (sub_nonneg.mpr hix.le) hT'.le⟩
  have hbin (x : Pair) (hx : x ∈ s) : 0 < bin x := Nat.floor_pos.mpr (hu x hx).1
  have hlt (x : Pair) (hx : x ∈ s) (y : Pair) (hy : y ∈ s)
      (hxy : f x < f y) : bin x < bin y := by
    have hh := (hsep y (Finset.mem_filter.mp hy).1 x (Finset.mem_filter.mp hx).1 hxy).1
    have he : u x + 1 ≤ u y := by
      unfold u B
      linarith only [hh]
    have h := Nat.floor_le (zero_le_one.trans (hu x hx).1)
    apply Nat.le_floor
    rw [Nat.cast_succ]
    exact (add_le_add_left h _).trans he
  have hInj : Set.InjOn bin ↑s := by
    intro x hx y hy he
    rcases lt_trichotomy (f x) (f y) with h|h|h
    · exact False.elim ((hlt x hx y hy h).ne he)
    · exact hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h
    · exact False.elim ((hlt y hy x hx h).ne he.symm)
  have hsum := harmonic_bound (a := 0) (b := 2*Real.log T) (by positivity) (s.image bin) (by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
    have h₁ := hbin x hx
    have h₂ : (bin x:ℝ) ≤ T*T := (Nat.floor_le (zero_le_one.trans (hu x hx).1)).trans (hu x hx).2
    have hl := Real.log_le_log (by exact_mod_cast h₁ : 0 < (bin x:ℝ)) h₂
    rw [Real.log_mul hT'.ne' hT'.ne'] at hl
    exact ⟨h₁,Real.log_nonneg (by exact_mod_cast (show 1 ≤ bin x from h₁)),by linarith⟩)
  rw [Finset.sum_image hInj,sub_zero] at hsum
  rw [← Finset.sum_filter]
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum hb.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have hi' : 0 < f x - f i := sub_pos.mpr (Finset.mem_filter.mp hx).2
  have hk : 0 < (bin x:ℝ) := by exact_mod_cast hbin x hx
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hi' hk, one_mul]
  exact Nat.floor_le (zero_le_one.trans (hu x hx).1)

theorem spacing_row {T : ℝ} (hT : 1 < T) {i : Pair} (hi : i ∈ support T) :
    (∑ j ∈ support T, 1 / |freq i - freq j|) ≤
      2 * T^(7/12:ℝ) * (1 + 2 * Real.log T) := by
  have hplus := half_row hT freq freq_injOn
    (fun _ hx _ hy h => freq_spacing hT hx hy h) hi
  have hminus := half_row hT (fun x => - freq x) (fun _ hx _ hy h =>
    freq_injOn hx hy (neg_inj.mp h)) (by
      intro x hx y hy h
      rw [neg_sub_neg]
      exact freq_spacing hT hy hx (neg_lt_neg_iff.mp h)) hi
  apply le_trans _ ((add_le_add hplus hminus).trans (le_of_eq (by ring)))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases lt_trichotomy (freq i) (freq j) with h|h|h
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr (neg_le_neg h.le)),add_zero,abs_sub_comm,
      abs_of_pos (sub_pos.mpr h)]
  · simp [h]
  · rw [ite_eq_right h.not_gt,ite_eq_left (neg_lt_neg h),zero_add,neg_sub_neg,abs_of_pos (sub_pos.mpr h)]

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectangleSampling
section
noncomputable section

open Filter Finset

open scoped ComplexConjugate

open StrictPCE.SmoothLift (Pair)

namespace StrictPCE.Coefficient.Rectangle

lemma sample_expand (γ W : ℕ → ℝ) (T : ℝ) (j : ℕ) :
    W j * ‖test γ T j‖ ^ 2 =
      (∑ x ∈ support T, ∑ y ∈ support T,
        coeff x * coeff y * (W j * Real.cos ((freq x - freq y) * γ j))) / (Real.log T)^2 := by
  rw [test_eq,← Complex.normSq_eq_norm_sq,← Complex.ofReal_re (Complex.normSq _),
    ← Complex.mul_conj,map_sum,sum_mul_sum,Complex.re_sum,mul_sum,sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum,mul_sum,sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [atom_cross,mul_comm (γ j)]
  ring

theorem sample_hasSum {γ W : ℕ → ℝ} {K : ℝ → ℝ} (T : ℝ)
    (hw : ∀ j, 0 ≤ W j) (hs : Summable W)
    (hk : ∀ u, K u = ∑' j, W j * Real.cos (u * γ j)) :
    HasSum (fun j => W j * ‖test γ T j‖^2)
      ((∑ i ∈ support T, ∑ j ∈ support T, coeff i * coeff j * K (freq i - freq j)) /
        (Real.log T)^2) := by
  have hcos (u : ℝ) : HasSum (fun j => W j * Real.cos (u * γ j)) (K u) := by
    rw [hk]
    apply Summable.hasSum
    refine Summable.of_norm_bounded hs fun j => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw j)]
    exact mul_le_of_le_one_right (hw j) (Real.abs_cos_le_one _)
  simp_rw [sample_expand]
  apply HasSum.div_const
  apply hasSum_sum (f := fun i n => ∑ j ∈ support T,
    coeff i * coeff j * (W n * Real.cos ((freq i - freq j) * γ n)))
  intro i _
  apply hasSum_sum (f := fun j n =>
    coeff i * coeff j * (W n * Real.cos ((freq i - freq j) * γ n)))
  exact fun j _ => (hcos _).mul_left _

end StrictPCE.Coefficient.Rectangle
end
end

-- integration.PoissonSampling
section
noncomputable section

open Real Filter Finset

open SchoenfeldRH StrictPCE.Mellin

namespace StrictPCE.Poisson

theorem positive_prefix (T : ℝ) (f : ℝ → ℝ) :
    (∑ j ∈ range (xiCount T), f (xiOrdinate j)) =
      ∑' ρ : Zero, (Mellin.multiplicity ρ : ℝ) *
        (if 0 < (root ρ).im ∧ (root ρ).im ≤ T then f (root ρ).im else 0) := by
  rw [xiOrdinate_sum, tsum_eq_sum (s := positiveRoots T)]
  · refine sum_congr rfl fun ρ hρ => ?_
    rw [ite_eq_left (show 0 < (root ρ).im ∧ (root ρ).im ≤ T from
      (mem_positiveRoots T ρ).mp hρ)]
    rfl
  · intro ρ hρ
    have hn : ¬(0 < (root ρ).im ∧ (root ρ).im ≤ T) :=
      fun h => hρ ((mem_positiveRoots T ρ).mpr h)
    rw [ite_eq_right hn, mul_zero]

theorem zero_height_order (hRH : RiemannHypothesis) (ρ : Zero) (hρ : (root ρ).im = 0) :
    (Mellin.multiplicity ρ : ℝ) = 0 := by
  have hs : Summable (squareTerm root Mellin.multiplicity) := summable_zero_inv_norm_sq hRH
  have ht : ∑' i, squareTerm root Mellin.multiplicity i ≤ 1/20 := tsum_zero_inv_norm_sq_le hRH
  have he := (hs.le_tsum ρ (fun _ _ => by unfold squareTerm; positivity)).trans ht
  have hz : (root ρ).re = 1/2 := riemannXi_zero_re_of_RH hRH ρ.2
  rw [squareTerm, norm_sq_of_re_eq_half hz, hρ] at he
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1/4+0^2)] at he
  have hlt : (Mellin.multiplicity ρ : ℝ) < 1 := by linarith
  have hlt' : Mellin.multiplicity ρ < 1 := by exact_mod_cast hlt
  rw [Nat.lt_one_iff.mp hlt', Nat.cast_zero]

def sampleWeight (T : ℝ) (j : ℕ) := 2 * weight (parameter T) (xiOrdinate j)

lemma ordinate_sum (hRH : RiemannHypothesis) {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    Summable (fun j => sampleWeight T j * cos (u * xiOrdinate j)) ∧
      transform (parameter T) u = ∑' j, sampleWeight T j * cos (u * xiOrdinate j) := by
  have ha := (parameter_bounds hT).1
  let f (t : ℝ) := weight (parameter T) t * cos (u * t)
  have hf : ∀ t, f (-t) = f t := by simp [f,weight,poisson]
  have h0 (ρ : Zero) (he : (root ρ).im = 0) :
      (Mellin.multiplicity ρ : ℝ) * f 0 = 0 := by rw [zero_height_order hRH ρ he, zero_mul]
  have hc := even_tsum_of_positive
    (q := fun ρ : Zero => (root ρ).im) (m := Mellin.multiplicity)
    xiReflection_involutive xiReflection_im xiReflection_order xiOrdinate_counts
    positive_prefix f hf h0 (term_summable hRH (hT.trans ha) u)
  constructor
  · exact (hc.1.mul_left 2).congr (fun j => (mul_assoc _ _ _).symm)
  · apply hc.2.trans
    rw [← tsum_mul_left]
    exact tsum_congr fun j => (mul_assoc _ _ _).symm

lemma counts : ∀ᶠ T : ℝ in atTop, T * log T / 20 ≤ (xiCount T : ℝ) := by
  filter_upwards [count_eventually, eventually_ge_atTop 3] with T h hT
  exact h _ (xiCount_explicit T hT)

end StrictPCE.Poisson

namespace StrictPCE.Coefficient.Rectangle

open Mellin StrictPCE.Poisson

end StrictPCE.Coefficient.Rectangle
end
end

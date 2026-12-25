import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The Fatou step in the final contradiction

Outside a null set, the first index at which the lower bound holds may
depend on the sample. Only the lower bound itself is uniform on the event.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Peres

variable {Ω ι : Type*}

/-- Average absolute error on a finite set of levels, zero for the empty set. -/
noncomputable def mean_abs (s : Finset ι) (d : ι → Ω → ℝ) (x : Ω) : ℝ :=
  (∑ i ∈ s, |d i x|) / (s.card : ℝ)

theorem mean_abs_nonneg (s : Finset ι) (d : ι → Ω → ℝ) (x : Ω) :
    0 ≤ mean_abs s d x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)

variable {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

theorem integrable_mean_abs (s : Finset ι) {d : ι → Ω → ℝ}
    (hd : ∀ i, Integrable (d i) μ) : Integrable (mean_abs s d) μ :=
  (integrable_finsetSum s (f := fun i x => |d i x|) (fun i _ => (hd i).abs)).div_const _

/-- The finite average commutes with integration, including for an empty window. -/
theorem integral_mean_abs (s : Finset ι) {d : ι → Ω → ℝ}
    (hd : ∀ i, Integrable (d i) μ) :
    (∫ x, mean_abs s d x ∂μ) = (∑ i ∈ s, ∫ x, |d i x| ∂μ) / (s.card : ℝ) := by
  unfold mean_abs
  rw [integral_div, integral_finsetSum s (f := fun i x => |d i x|) (fun i _ => (hd i).abs)]

/-- Level-dependent bounds can be summed before dividing by the window length. -/
theorem integral_mean_abs_le (s : Finset ι) {d : ι → Ω → ℝ} {b : ι → ℝ}
    (hd : ∀ i, Integrable (d i) μ)
    (hb : ∀ i ∈ s, (∫ x, |d i x| ∂μ) ≤ b i) :
    (∫ x, mean_abs s d x ∂μ) ≤ (∑ i ∈ s, b i) / (s.card : ℝ) := by
  rw [integral_mean_abs s hd]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hb) (Nat.cast_nonneg _)

/-- A common nonnegative bound also covers the empty window. -/
theorem integral_mean_abs_le_of_uniform (s : Finset ι) {d : ι → Ω → ℝ} {b : ℝ}
    (hd : ∀ i, Integrable (d i) μ) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, (∫ x, |d i x| ∂μ) ≤ b) :
    (∫ x, mean_abs s d x ∂μ) ≤ b := by
  refine (integral_mean_abs_le s (b := fun _ => b) hd h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hs : (s.card : ℝ) = 0
  · simpa [hs] using hb
  · exact (mul_div_cancel_left₀ b hs).le

/-- A signed variable measurable up to null sets admits an everywhere
bounded, raw measurable sign test in the very same sigma field. -/
theorem exists_measurable_sign_test {d : Ω → ℝ}
    (hd : AEStronglyMeasurable[m] d μ) :
    ∃ φ : Ω → ℝ, Measurable[m] φ ∧ (∀ x, |φ x| ≤ 1) ∧
      ∀ᵐ x ∂μ, φ x * d x = |d x| := by
  let φ : Ω → ℝ := fun x => if 0 ≤ hd.mk d x then 1 else -1
  refine ⟨φ, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le measurable_const hd.measurable_mk)
      measurable_const measurable_const
  · intro x
    unfold φ
    split <;> simp
  · filter_upwards [hd.ae_eq_mk] with x hx
    unfold φ
    rw [← hx]
    split
    · rename_i h
      rw [one_mul, abs_of_nonneg h]
    · rename_i h
      rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

/-- Duality for tests in a given sigma field, as used with the transverse
error at a fixed level. It suffices that the error have a raw version. -/
theorem integral_abs_le_of_subfield_test {d : Ω → ℝ} {b : ℝ}
    (hd : AEStronglyMeasurable[m] d μ)
    (htest : ∀ φ : Ω → ℝ, Measurable[m] φ → (∀ x, |φ x| ≤ 1) →
      |∫ x, φ x * d x ∂μ| ≤ b) :
    (∫ x, |d x| ∂μ) ≤ b := by
  obtain ⟨φ, hm, hφ, heq⟩ := exists_measurable_sign_test (μ := μ) hd
  have h := htest φ hm hφ
  rw [← integral_congr_ae (f := fun x => φ x * d x) (g := fun x => |d x|) heq]
  exact (le_abs_self _).trans h

/-- The full sigma field version of the sign test bound. -/
theorem integral_abs_le_of_measurable_test {d : Ω → ℝ} {b : ℝ}
    (hd : Integrable d μ)
    (htest : ∀ φ : Ω → ℝ, Measurable φ → (∀ x, |φ x| ≤ 1) →
      |∫ x, φ x * d x ∂μ| ≤ b) :
    (∫ x, |d x| ∂μ) ≤ b :=
  integral_abs_le_of_subfield_test hd.aestronglyMeasurable htest

variable [IsFiniteMeasure μ]

/-- A pointwise eventual lower bound on an event forces a lower bound on
any number bounding the expectations along arbitrarily large indices. -/
theorem fatou_eventual_lower {R : Set Ω} {c b : ℝ} {e : ℕ → Ω → ℝ}
    (hR : MeasurableSet R) (hc : 0 ≤ c)
    (hnonneg : ∀ j x, 0 ≤ e j x) (hint : ∀ j, Integrable (e j) μ)
    (hlower : ∀ᵐ x ∂μ, x ∈ R → ∀ᶠ j in atTop, c ≤ e j x)
    (hupper : ∃ᶠ j in atTop, (∫ x, e j x ∂μ) ≤ b) :
    c * (μ R).toReal ≤ b := by
  have hb : 0 ≤ b := by
    obtain ⟨j, hj⟩ := hupper.exists
    exact (integral_nonneg (μ := μ) (f := e j) (hnonneg j)).trans hj
  let f : ℕ → Ω → ℝ≥0∞ := fun j x => ENNReal.ofReal (e j x)
  have hf : ∀ j, AEMeasurable (f j) μ :=
    fun j => (hint j).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal (measure_ne_top μ R)]
  calc
    ENNReal.ofReal c * μ R =
        ∫⁻ x, R.indicator (fun _ => ENNReal.ofReal c) x ∂μ :=
      (lintegral_indicator_const hR _).symm
    _ ≤ ∫⁻ x, liminf (fun j => f j x) atTop ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hlower] with x hx
      by_cases hxR : x ∈ R
      · rw [Set.indicator_of_mem hxR]
        exact le_liminf_of_le (by isBoundedDefault)
          ((hx hxR).mono fun _ hj => ENNReal.ofReal_le_ofReal hj)
      · rw [Set.indicator_of_notMem hxR]
        exact bot_le
    _ ≤ liminf (fun j => ∫⁻ x, f j x ∂μ) atTop := lintegral_liminf_le' hf
    _ ≤ ENNReal.ofReal b := by
      apply liminf_le_of_frequently_le'
      refine hupper.mono fun j hj => ?_
      change (∫⁻ x, ENNReal.ofReal (e j x) ∂μ) ≤ ENNReal.ofReal b
      rw [← ofReal_integral_eq_lintegral_ofReal (hint j) (ae_of_all μ (hnonneg j))]
      exact ENNReal.ofReal_le_ofReal hj

/-- The lower and upper estimates in the final step cannot both hold on
an event of positive measure. -/
theorem fatou_contradiction {R : Set Ω} {c : ℝ} {e : ℕ → Ω → ℝ}
    (hR : MeasurableSet R) (hRpos : 0 < μ R) (hc : 0 < c)
    (hnonneg : ∀ j x, 0 ≤ e j x) (hint : ∀ j, Integrable (e j) μ)
    (hlower : ∀ᵐ x ∂μ, x ∈ R → ∀ᶠ j in atTop, c ≤ e j x)
    (hupper : ∀ᶠ j in atTop, (∫ x, e j x ∂μ) ≤ c / 2 * (μ R).toReal) :
    False := by
  have hm : 0 < (μ R).toReal := ENNReal.toReal_pos hRpos.ne' (measure_ne_top μ R)
  exact (mul_lt_mul_of_pos_right (half_lt_self hc) hm).not_ge
    (fatou_eventual_lower hR hc.le hnonneg hint hlower hupper.frequently)

end Peres

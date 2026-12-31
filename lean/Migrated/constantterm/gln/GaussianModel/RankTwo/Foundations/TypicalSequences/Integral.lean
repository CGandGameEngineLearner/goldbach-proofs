-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Foundations.TypicalSequences.Basic

namespace RankTwoForms
open GaussianFoundations Filter MeasureTheory Topology

section
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {f : X → ℝ} {t ε M : ℝ}

theorem measureReal_lt_le (p : ∀ z, 0 ≤ f z) (int : Integrable f ν) (pos : 0 < t) (h : ∫ z, f z ∂ν ≤ t * ε) : ν.real {z | t < f z} ≤ ε :=
  (measureReal_mono fun _ h => le_of_lt (α := ℝ) h).trans (le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg (.of_forall p) int t).trans h) pos)

theorem integral_le_add_mul {s : Set X} (int : Integrable f ν) (m : 0 ≤ M) (a : ∀ z ∉ s, f z ≤ t) (b : ∀ z, f z ≤ t + M) :
    ∫ z, f z ∂ν ≤ t + M * ν.real s := by
  have k := measurableSet_toMeasurable ν s
  have j := (integrable_const (μ := ν) M).indicator k
  refine (integral_mono int ((integrable_const t).add j) fun z => ?_).trans_eq ?_
  · by_cases h : z ∈ toMeasurable ν s
    · simpa [h] using b z
    · simpa [h] using a z fun k => h (subset_toMeasurable _ _ k)
  · rw [integral_add' (integrable_const t) j, integral_indicator_const _ k]; simp [Measure.real, mul_comm]

end

variable {I α : Type*} {P : I → Type*} [∀ i, MeasurableSpace (P i)] {l : Filter I} {μ : ∀ i, Measure (P i)} [∀ i, IsProbabilityMeasure (μ i)]
  {f g : ∀ i, P i → ℝ} {a b M : ℝ}

def SmallTails (l : Filter I) (μ : ∀ i, Measure (P i)) (f : ∀ i, P i → ℝ) : Prop :=
  ∀ ε > 0, ∃ M, ∀ᶠ i in l, Integrable (f i) (μ i) ∧ ∫ z, max (f i z - M) 0 ∂μ i ≤ ε

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem SmallTails.of_le (int : ∀ᶠ i in l, Integrable (f i) (μ i)) (h : ∀ᶠ i in l, ∀ z, f i z ≤ M) : SmallTails l μ f := fun ε e =>
  ⟨M, by filter_upwards [int, h] with i int h using ⟨int, by simp [h, e.le]⟩⟩

theorem SmallTails.of_sq (int : ∀ᶠ i in l, MemLp (f i) 2 (μ i)) (h : ∀ᶠ i in l, ∫ z, f i z ^ 2 ∂μ i ≤ a) : SmallTails l μ f := fun ε e => by
  obtain ⟨M, pos, le⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (a / ε))).exists
  use M
  filter_upwards [int, h] with i int h
  refine ⟨int.integrable one_le_two, (integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (int.integrable_sq.div_const M)
    (.of_forall fun z => max_le ((le_div_iff₀ pos).2 (by nlinarith [sq_nonneg (f i z - M), sq_nonneg (f i z)])) (by positivity))).trans ?_⟩
  rw [integral_div]; exact (div_le_iff₀' pos).2 (h.trans ((div_le_iff₀ e).1 le))

theorem SmallTails.mono (t : SmallTails l μ g) (int : ∀ᶠ i in l, Integrable (f i) (μ i)) (h : ∀ᶠ i in l, ∀ z, f i z ≤ g i z + a) : SmallTails l μ f := by
  intro ε e
  obtain ⟨M, t⟩ := t ε e
  use M + a
  filter_upwards [t, int, h] with i t int h
  exact ⟨int, (integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (t.1.sub (integrable_const M)).pos_part
    (.of_forall fun z => max_le_max_right _ (by dsimp; linarith [h z]))).trans t.2⟩

theorem SmallTails.integral_le (t : SmallTails l μ f) (h : ∀ᶠ x in typical l μ, ∀ ε > 0, ∀ᶠ i in l, f i (x i) ≤ a + ε) :
    ∀ ε > 0, ∀ᶠ i in l, ∫ z, f i z ∂μ i ≤ a + ε := fun ε e => by
  have e' : 0 < ε / 3 := by positivity
  obtain ⟨M, t⟩ := t _ e'
  have h := ((typical_iff_tendsto_real (p := fun i z => f i z ≤ a + ε / 3)).1 (h.mono fun _ h => h _ e')).const_mul |M - a|
  rw [mul_zero] at h
  filter_upwards [t, h.eventually_le_const e'] with i ⟨int, t⟩ h
  have j : Integrable (fun z => max (f i z - M) 0) (μ i) := (int.sub (integrable_const M)).pos_part
  have := integral_le_add_mul (s := {z | ¬f i z ≤ a + ε / 3}) (t := a + ε / 3) (int.sub j) (abs_nonneg (M - a))
    (fun z n => (sub_le_self _ (le_max_right ..)).trans (not_not.1 n)) fun z => by dsimp; linarith [le_max_left (f i z - M) 0, le_abs_self (M - a)]
  rw [integral_sub' int j] at this; linarith

theorem SmallTails.tendsto_integral (s : SmallTails l μ f) (t : SmallTails l μ fun i z => -f i z)
    (h : ∀ᶠ x in typical l μ, Tendsto (fun i => f i (x i)) l (𝓝 a)) : Tendsto (fun i => ∫ z, f i z ∂μ i) l (𝓝 a) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
  filter_upwards [s.integral_le (h.mono fun _ h _ e => h.eventually_le_const (lt_add_of_pos_right _ e)) ε e,
    t.integral_le (h.mono fun _ h _ e => h.neg.eventually_le_const (lt_add_of_pos_right _ e)) ε e] with i s t
  rw [integral_neg] at t; rw [Real.closedBall_eq_Icc]; exact ⟨by linarith, s⟩

end RankTwoForms

import Conjectures.Collatz.DriftArcCoverage.Base

/- Half-open arcs wrap around the seam. Their exact masses are obtained by
periodicity. Under a translation only the two endpoint strips contribute. -/
noncomputable section
open Finset CollatzDriftPairs DWB MeasureTheory
namespace DAC

theorem arc_formula (l w a : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    arc l w a = (⌊a-l⌋:ℝ) - (⌊a-l-w⌋:ℝ) := by
  have hl := Int.floor_le (a-l)
  have hu := Int.lt_floor_add_one (a-l)
  unfold arc Int.fract
  split
  · have e : ⌊a-l-w⌋ = ⌊a-l⌋ - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [e]
    push_cast
    ring
  · have e : ⌊a-l-w⌋ = ⌊a-l⌋ := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
    rw [e,sub_self]

theorem arc_change (l w a c : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    arc l w a - arc l w (a-c) = arc l c a - arc (l+w) c a := by
  rw [arc_formula _ _ _ hw hw',arc_formula _ _ _ hw hw',
    arc_formula _ _ _ hc hc',arc_formula _ _ _ hc hc',
    show a-c-l = a-l-c by ring,show a-(l+w) = a-l-w by ring,
    show a-l-c-w = a-l-w-c by ring]
  ring

theorem arc_meas (l w : ℝ) : Measurable (arc l w) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_lt (measurable_id.sub measurable_const).fract measurable_const

theorem read_meas (O : Finset ℕ) : Measurable (read O) := by
  unfold read
  exact Finset.measurable_fun_sum O (fun _ _ => arc_meas _ _)

private theorem bounded_int {g : ℝ → ℝ} {K : ℝ} (hg : Measurable g)
    (hb : ∀ a, ‖g a‖ ≤ K) : IntervalIntegrable g volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (integrable_const K).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)

theorem arc_int (l w c : ℝ) : IntervalIntegrable (fun a => arc l w (a+c)) volume 0 1 := by
  apply bounded_int (K:=1) ((arc_meas l w).comp (measurable_id.add measurable_const))
  intro a
  simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (arc_nonneg _ _ _)]
  unfold arc
  split <;> simp

theorem read_int (O : Finset ℕ) (c : ℝ) :
    IntervalIntegrable (fun a => read O (a+c)) volume 0 1 := by
  apply bounded_int (K:=O.card) ((read_meas O).comp (measurable_id.add measurable_const))
  intro a
  simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (read_nonneg _ _)]
  exact read_bound _ _

theorem exp_int (O : Finset ℕ) :
    IntervalIntegrable (fun a => Real.exp (read O a / 100)) volume 0 1 := by
  apply bounded_int (K:=Real.exp ((O.card:ℝ)/100)) ((read_meas O).div_const _).exp
  intro a
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (read_bound _ _) (by norm_num)

theorem delta_int (O : Finset ℕ) (b : ℝ) :
    IntervalIntegrable (fun a => Real.exp (|read O (a+b) - read O a| / 100) - 1)
      volume 0 1 := by
  have hm : Measurable (fun a => read O (a+b) - read O a) :=
    ((read_meas O).comp (measurable_id.add measurable_const)).sub (read_meas O)
  apply bounded_int (K:=Real.exp ((O.card:ℝ)/100)) (((hm.abs.div_const _).exp).sub measurable_const)
  intro a
  have he : |read O (a+b) - read O a| ≤ (O.card:ℝ) := by
    rw [abs_le]
    constructor <;> linarith [read_nonneg O a,read_nonneg O (a+b),read_bound O a,read_bound O (a+b)]
  have hp : 0 ≤ Real.exp (|read O (a+b) - read O a| / 100) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg hp]
  exact (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right he (by norm_num)))

private theorem fract_mass {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    (∫ a in (0:ℝ)..1, if Int.fract a < w then (1:ℝ) else 0) = w := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc]
  calc
    _ = ∫ a in Set.Ico (0:ℝ) 1, (Set.Ico (0:ℝ) w).indicator (fun _ => (1:ℝ)) a := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro a ha
      dsimp only
      rw [Int.fract_eq_self.mpr ha]
      simp [Set.indicator,ha.1]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Ico,Set.inter_eq_right.mpr
        (Set.Ico_subset_Ico_right hw'),setIntegral_const,Real.volume_real_Ico_of_le hw]
      simp

theorem arc_mass (l w c : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    (∫ a in (0:ℝ)..1, arc l w (a+c)) = w := by
  let g := fun a : ℝ => if Int.fract a < w then (1:ℝ) else 0
  have hg : Function.Periodic g 1 := by intro a; simp [g,Int.fract_add_one]
  have he : (fun a => arc l w (a+c)) = (fun a => g (a+(c-l))) := by
    ext a
    simp [arc,g,add_sub_assoc]
  rw [he,intervalIntegral.integral_comp_add_right g,zero_add,add_comm (1:ℝ),
    hg.intervalIntegral_add_eq _ 0,zero_add]
  exact fract_mass hw hw'

private theorem slope_le {x : ℕ} (hx : 0 < x) : 0 ≤ slope x ∧ slope x ≤ 1 := by
  simpa using slope_bounds (Y:=1) (by decide) hx

theorem read_mass (O : Finset ℕ) (c : ℝ) (ho : ∀ x ∈ O, 0 < x) :
    (∫ a in (0:ℝ)..1, read O (a+c)) = ∑ x ∈ O, slope x := by
  unfold read light
  rw [intervalIntegral.integral_finsetSum (f:=fun x a => arc (phase (3*x)) (slope x) (a+c))
    (fun x _ => arc_int _ _ _)]
  exact sum_congr rfl fun x hx =>
    arc_mass _ _ _ (slope_le (ho x hx)).1 (slope_le (ho x hx)).2

private theorem arc_strips (l w a b : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hb : |b| ≤ 1) :
    |arc l w (a+b) - arc l w a| ≤
      arc l |b| (a+max b 0) + arc (l+w) |b| (a+max b 0) := by
  have h : |arc l w (a+b) - arc l w a| =
      |arc l |b| (a+max b 0) - arc (l+w) |b| (a+max b 0)| := by
    rw [← arc_change _ _ _ _ hw hw' (abs_nonneg b) hb]
    rcases le_total 0 b with h|h
    · rw [max_eq_left h,abs_of_nonneg h,add_sub_cancel_right]
    · rw [max_eq_right h,abs_of_nonpos h,add_zero,sub_neg_eq_add,abs_sub_comm]
  rw [h]
  have h1 := arc_nonneg l |b| (a+max b 0)
  have h2 := arc_nonneg (l+w) |b| (a+max b 0)
  rw [abs_le]
  constructor <;> linarith

theorem read_delta (O : Finset ℕ) (b : ℝ) (ho : ∀ x ∈ O, 0 < x) (hb : |b| ≤ 1/2) :
    (∫ a in (0:ℝ)..1, |read O (a+b) - read O a|) ≤ 2 * (O.card:ℝ) * |b| := by
  have hb' : |b| ≤ 1 := by linarith
  let g := fun (x : ℕ) (a : ℝ) =>
    arc (phase (3*x)) |b| (a+max b 0) +
    arc (phase (3*x) + slope x) |b| (a+max b 0)
  have hg (x : ℕ) : IntervalIntegrable (g x) volume 0 1 :=
    (arc_int _ _ _).add (arc_int _ _ _)
  have hsum : IntervalIntegrable (fun a => ∑ x ∈ O, g x a) volume 0 1 := by
    exact ⟨integrable_finsetSum O (f:=g) (fun x _ => (hg x).1),
      integrable_finsetSum O (f:=g) (fun x _ => (hg x).2)⟩
  have hr : IntervalIntegrable (read O) volume 0 1 := by simpa using read_int O 0
  calc
    _ ≤ ∫ a in (0:ℝ)..1, ∑ x ∈ O, g x a := by
      apply intervalIntegral.integral_mono zero_le_one ((read_int O b).sub hr).abs hsum
      intro a
      change |read O (a+b) - read O a| ≤ ∑ x ∈ O, g x a
      rw [read,read,← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum (fun x hx =>
        arc_strips _ _ _ _ (slope_le (ho x hx)).1 (slope_le (ho x hx)).2 hb')
    _ = ∑ _x ∈ O, (|b| + |b|) := by
      rw [intervalIntegral.integral_finsetSum (f:=g) (fun x _ => hg x)]
      refine sum_congr rfl (fun x _ => ?_)
      unfold g
      rw [intervalIntegral.integral_add (arc_int _ _ _) (arc_int _ _ _),
        arc_mass _ _ _ (abs_nonneg b) hb',arc_mass _ _ _ (abs_nonneg b) hb']
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end DAC
end

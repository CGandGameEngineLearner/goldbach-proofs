import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T01Tensor
import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T02Tensor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open MeasureTheory Set Filter
open scoped Topology ENNReal

structure AreaMetric (X : Type*) [ShiftLat X] [MetricSpace X] : Prop where
  integrable (x y : X) : IntegrableOn (call x y) (Ioi 0)
  dist_sq (x y : X) :
    dist x y ^ 2 = 2 * ((∫ t in Ioi 0, call x y t) + ∫ t in Ioi 0, call y x t)

variable {X : Type*} [ShiftLat X]

lemma call_cont (x y : X) : Continuous (call x y) :=
  LipschitzWith.continuous (K := ⟨rate X, rate_nonneg⟩) (.of_dist_le_mul
    fun s t => by rw [Real.dist_eq, Real.dist_eq]; exact call_slope x y s t)

lemma gap_inf_right_sum (a b c : X) :
    gap a (b ⊓ c) = gap a b + gap (a ⊓ b) c := by
  rw [gap_eq, gap_eq, gap_eq, inf_assoc]
  ring

lemma gap_sup_of_le (x y z : X) (h : y ≤ z) :
    gap (x ⊔ y) z = gap x z := by
  rw [gap_eq_sup, gap_eq_sup, sup_assoc, sup_eq_right.mpr h]

lemma gap_inf_of_le (x y z : X) (h : z ≤ y) :
    gap z (x ⊓ y) = gap z x := by
  rw [gap_eq, gap_eq, inf_left_comm, inf_eq_left.mpr h, inf_comm]

lemma call_inf_sup (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    call (x ⊓ y) (x ⊔ y) s = call x y s + call y x s := by
  have e : gap (x ⊔ y) (shift x s) = gap y (shift x s) := by
    rw [sup_comm]
    exact gap_sup_of_le _ _ _ (le_shift x hs)
  unfold call
  rw [shift_inf, gap_inf_right_sum, e]
  congr 1
  exact le_antisymm ((gap_mono_left inf_le_left _).trans_eq
    (gap_sup_of_le _ _ _ (le_shift y hs))) (gap_mono_left
      (le_inf le_sup_left (le_shift x hs)) _)

lemma call_lower (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    call (x ⊓ y) y s = call x y s := by
  rw [call, shift_inf, gap_inf_of_le _ _ _ (le_shift y hs), call]

lemma call_upper (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    call x (x ⊔ y) s = call x y s := by
  rw [sup_comm, call, gap_sup_of_le _ _ _ (le_shift x hs), call]

lemma call_of_le {x y : X} (h : x ≤ y) {s : ℝ} (hs : 0 ≤ s) :
    call y x s = 0 := gap_of_le (h.trans (le_shift y hs))

def callCost (x y : X) : ℝ := 2 * ∫ t in Ioi 0, call x y t

lemma callCost_nonneg (x y : X) : 0 ≤ callCost x y :=
  mul_nonneg (by norm_num) (integral_nonneg (call_nonneg _ _))

lemma callCost_ext {x y z w : X} (h : ∀ s, 0 ≤ s → call x y s = call z w s) :
    callCost x y = callCost z w :=
  congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ioi fun s hs => h s (le_of_lt hs))

lemma callCost_lower (x y : X) : callCost (x ⊓ y) y = callCost x y :=
  callCost_ext fun _ => call_lower x y

lemma callCost_upper (x y : X) : callCost x (x ⊔ y) = callCost x y :=
  callCost_ext fun _ => call_upper x y

lemma callCost_of_le {x y : X} (h : x ≤ y) : callCost y x = 0 := by
  have k : Set.EqOn (call y x) (fun _ => 0) (Ioi 0) := fun _ hs => call_of_le h (le_of_lt hs)
  rw [callCost, setIntegral_congr_fun measurableSet_Ioi k]
  simp

def CallsIntegrable (X : Type*) [ShiftLat X] : Prop :=
  ∀ x y : X, IntegrableOn (call x y) (Ioi 0)

namespace CallsIntegrable

variable (H : CallsIntegrable X)
include H

lemma callCost_inf_sup (x y : X) :
    callCost (x ⊓ y) (x ⊔ y) = callCost x y + callCost y x := by
  unfold callCost
  rw [← mul_add, ← integral_add (H ..) (H ..)]
  exact congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ioi
    fun _ hs => call_inf_sup _ _ (le_of_lt hs))

lemma callCost_sort (x y z w : X) :
    callCost (x ⊓ y) (z ⊓ w) + callCost (x ⊔ y) (z ⊔ w) ≤ callCost x z + callCost y w := by
  unfold callCost
  rw [← mul_add, ← mul_add, ← integral_add (H ..) (H ..), ← integral_add (H ..) (H ..)]
  exact mul_le_mul_of_nonneg_left
    (integral_mono ((H ..).add (H ..)) ((H ..).add (H ..)) (call_sort _ _ _ _))
    (by norm_num)

lemma callCost_shift (x y : X) (s : ℝ) :
    callCost (shift x s) y = callCost x y - 2 * ∫ t in (0 : ℝ)..s, call x y t := by
  unfold callCost
  rw [← mul_sub]
  congr 1
  apply tendsto_nhds_unique_of_eventuallyEq
    (intervalIntegral_tendsto_integral_Ioi _ (H _ _) tendsto_id)
    ((intervalIntegral_tendsto_integral_Ioi _ (H _ _)
      (tendsto_atTop_add_const_left _ s tendsto_id)).sub_const _)
  filter_upwards with t
  simp only [call_shift_left, id_eq, intervalIntegral.integral_comp_add_left, add_zero]
  rw [eq_sub_iff_add_eq, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((call_cont ..).intervalIntegrable ..) ((call_cont ..).intervalIntegrable ..)

lemma callCost_tail (x y : X) :
    Tendsto (fun s => callCost (shift x s) y) atTop (𝓝 0) := by
  simp only [H.callCost_shift]
  unfold callCost
  simpa only [sub_self, id_eq] using
    ((intervalIntegral_tendsto_integral_Ioi _ (H x y) tendsto_id).const_mul 2).const_sub
      (2 * ∫ t in Ioi 0, call x y t)

end CallsIntegrable

lemma callCost_slide (x y : X) (s : ℝ) :
    callCost y (shift x s) = callCost (shift y (-s)) x :=
  callCost_ext fun t _ => by rw [call_shift_left, call_shift_right, sub_eq_add_neg, add_comm]

lemma CallsIntegrable.callCost_sum_shift (H : CallsIntegrable X) (x y : X) (s : ℝ) :
    callCost (shift x s) y + callCost y (shift x s) =
      (callCost x y + callCost y x) + 2 * s * (len x - len y) + rate X * s ^ 2 := by
  have h : (∫ t in (0 : ℝ)..s, call x y t) -
      (∫ t in (0 : ℝ)..s, call y x (-t)) =
      ∫ t in (0 : ℝ)..s, len y - len x - rate X * t := by
    rw [← intervalIntegral.integral_sub ((call_cont ..).intervalIntegrable ..)
      ((show Continuous (fun t => call y x (-t)) from
        (call_cont ..).comp continuous_neg).intervalIntegrable ..)]
    simp only [call_sub_rev]
  rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm 0 (-s),
    intervalIntegral.integral_sub, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul] at h
  · rw [callCost_slide, H.callCost_shift, H.callCost_shift]
    linarith
  · exact continuous_const.intervalIntegrable ..
  · exact (continuous_const.mul continuous_id).intervalIntegrable ..

variable [MetricSpace X]

namespace AreaMetric

lemma of_ennreal (H : ∀ x y : X, ENNReal.ofReal (dist x y ^ 2) =
    2 * ∫⁻ t in Ioi 0, ENNReal.ofReal (call x y t) + ENNReal.ofReal (call y x t)) :
    AreaMetric X := by
  have hm (x y : X) : Measurable (fun t => ENNReal.ofReal (call x y t)) :=
    (call_cont ..).measurable.ennreal_ofReal
  simp only [lintegral_add_left (hm ..)] at H
  have hp (x y : X) : 0 ≤ᵐ[volume.restrict (Ioi 0)] call x y :=
    .of_forall (call_nonneg _ _)
  have hi (x y : X) : IntegrableOn (call x y) (Ioi 0) :=
    ⟨(call_cont ..).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hp ..)).mpr
      (lt_of_le_of_lt (le_self_add.trans ((le_mul_of_one_le_left' (by norm_num)).trans
        (H x y).ge)) ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, fun x y => ?_⟩
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (mul_nonneg (by norm_num)
    (add_nonneg (integral_nonneg_of_ae (hp ..)) (integral_nonneg_of_ae (hp ..))))).mp
  rw [H, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_add
      (integral_nonneg_of_ae (hp ..)) (integral_nonneg_of_ae (hp ..)),
    ofReal_integral_eq_lintegral_ofReal (hi ..) (hp ..),
    ofReal_integral_eq_lintegral_ofReal (hi ..) (hp ..)]

variable (H : AreaMetric X)
include H

lemma calls : CallsIntegrable X := H.integrable

lemma cost (x y : X) :
    dist x y ^ 2 = callCost x y + callCost y x :=
  (H.dist_sq x y).trans (mul_add ..)

lemma cost_of_le {x y : X} (h : x ≤ y) : dist x y ^ 2 = callCost x y := by
  rw [H.cost, callCost_of_le h, add_zero]

lemma sort (x y z w : X) :
    dist (x ⊓ y) (z ⊓ w) ^ 2 + dist (x ⊔ y) (z ⊔ w) ^ 2 ≤
      dist x z ^ 2 + dist y w ^ 2 := by
  simp only [H.cost]
  rw [add_add_add_comm, add_add_add_comm (callCost x z)]
  exact add_le_add (H.calls.callCost_sort ..) (H.calls.callCost_sort ..)

lemma diagonal (x y : X) : dist (x ⊓ y) (x ⊔ y) ^ 2 = dist x y ^ 2 := by
  rw [H.cost_of_le inf_le_sup, H.calls.callCost_inf_sup, H.cost]

lemma axial (x y : X) (s : ℝ) : dist (shift x s) y ^ 2 =
    dist x y ^ 2 + 2 * s * (len x - len y) + rate X * s ^ 2 := by
  rw [H.cost, H.calls.callCost_sum_shift, H.cost]

lemma dist_moved (x : X) (s : ℝ) :
    dist (shift x s) x = √(rate X) * |s| := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), H.axial, dist_self,
    mul_pow, Real.sq_sqrt rate_nonneg, sq_abs]
  ring

lemma len_bound (x y : X) : len x - len y ≤ √(rate X) * dist x y := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle (shift x 1) x y) 2
  rw [H.axial, H.dist_moved, abs_one, mul_one, mul_one, add_sq, Real.sq_sqrt rate_nonneg] at h
  linarith

lemma d1_bound (x y : X) : d1 x y ≤ √(rate X) * dist x y := by
  rw [d1_eq_sub, ← (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (H.diagonal x y), dist_comm]
  exact H.len_bound ..

lemma tendsto_ceiling (x y : X) :
    Tendsto (fun t => shift x t ⊓ y) atTop (𝓝 y) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (H.calls.callCost_tail x y).sqrt
  rw [Real.sqrt_zero] at h
  exact h.congr fun t => by
    rw [← callCost_lower, ← H.cost_of_le inf_le_right, Real.sqrt_sq dist_nonneg]

lemma tendsto_floor (x y : X) :
    Tendsto (fun t => y ⊔ shift x (-t)) atTop (𝓝 y) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (H.calls.callCost_tail y x).sqrt
  rw [Real.sqrt_zero] at h
  exact h.congr fun t => by
    rw [dist_comm, ← Real.sqrt_sq (dist_nonneg (x := y)), H.cost_of_le le_sup_left,
      callCost_upper, callCost_slide, neg_neg]

lemma dense : Dense {x : X | Capped x} := by
  intro x
  refine isClosed_closure.mem_of_tendsto (H.tendsto_ceiling 0 x) (.of_forall fun t => ?_)
  apply isClosed_closure.mem_of_tendsto (H.tendsto_floor 0 _)
  filter_upwards [eventually_ge_atTop (-t)] with s hs
  exact subset_closure ⟨-s, t, le_sup_right, sup_le inf_le_left
    (monotone_shift 0 (neg_le.mp hs))⟩

end AreaMetric

end Conjectures.Bsd.ShaAvTensorV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open MeasureTheory Set
open scoped ENNReal unitInterval

def strike (μ : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ t, max (t - s) 0 ∂μ

class StrikeAPI : Prop where
  strike_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (hμ : Integrable (fun t => t) μ) (hν : Integrable (fun t => t) ν)
      (h : ∀ s, strike μ s = strike ν s) :
    μ = ν
  strike_secant {μ : Measure ℝ} [IsFiniteMeasure μ]
      (hμ : Integrable (fun t => t) μ) {s t : ℝ} (h : s < t) :
    (strike μ s - strike μ t) / (t - s) ∈ Icc (μ.real (Ici t)) (μ.real (Ioi s))
  strike_dominance {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (hμ : Integrable (fun t => t ^ 2) μ) (hν : Integrable (fun t => t ^ 2) ν)
      (h₀ : μ.real univ = ν.real univ) (h₁ : (∫ t, t ∂μ) = ∫ t, t ∂ν)
      (h : ∀ s, strike μ s ≤ strike ν s) :
    μ = ν ∨ (∫ t, t ^ 2 ∂μ) < ∫ t, t ^ 2 ∂ν

export StrikeAPI (strike_ext strike_secant strike_dominance)

section
variable {X : Type*} [WBT X]

def displ (x y : X) : Measure ℝ :=
  Classical.epsilon fun μ => IsFiniteMeasure μ ∧ Integrable (fun t => t) μ ∧
    ∀ s, call x y s = strike μ s

def area (x y : X) : ℝ :=
  2 * ∫ s in Ioi 0, call x y s + call y x s

end

class LawTheory (X : Type*) [WBT X] : Prop where
  displ_finite (x y : X) : IsFiniteMeasure (displ x y)
  displ_mass (x y : X) : (displ x y).real univ = rate X
  displ_int (x y : X) : Integrable (fun t => t) (displ x y)
  displ_sq (x y : X) : Integrable (fun t => t ^ 2) (displ x y)
  displ_call (x y : X) (s : ℝ) : strike (displ x y) s = call x y s
  displ_mean (x y : X) : (∫ t, t ∂displ x y) = len y - len x
  displ_abs (x y : X) : (∫ t, |t| ∂displ x y) = d1 x y
  displ_area (x y : X) : (∫ t, t ^ 2 ∂displ x y) = area x y
  integrableOn_call (x y : X) (s : ℝ) : IntegrableOn (call x y) (Ioi s) volume
  area_le (x y : X) : area x y ≤ dist x y ^ 2
  area_eq_iff {x y : X} (hx : Tight x) : area x y = dist x y ^ 2 ↔ Tight y
  displ_self (x : X) : displ x x = ENNReal.ofReal (rate X) • Measure.dirac 0
  displ_rev (x y : X) : (displ x y).map (fun t => -t) = displ y x
  displ_shift_right (x y : X) (s : ℝ) : displ x (shift y s) = (displ x y).map (· + s)
  displ_chord (x y : X) (t : I) : displ x (chord x y t) = (displ x y).map ((t : ℝ) * ·)
  displ_le {x y : X} {s : ℝ} (h : y ≤ shift x s) : ∀ᵐ t ∂displ x y, t ≤ s
  displ_inf (x y : X) (s : ℝ) : displ x (y ⊓ shift x s) = (displ x y).map (min s)
  displ_sup (x y : X) (s : ℝ) : displ x (y ⊔ shift x s) = (displ x y).map (max s)

export LawTheory (displ_mass displ_int displ_sq displ_call displ_mean displ_abs displ_area
  integrableOn_call area_le area_eq_iff displ_self displ_rev displ_shift_right
  displ_chord displ_le displ_inf displ_sup)

instance {X : Type*} [WBT X] [h : LawTheory X] (x y : X) : IsFiniteMeasure (displ x y) := h.displ_finite x y

universe u

class DisplAPI : Prop where
  laws (X : Type u) [WBT X] : LawTheory X

instance {X : Type u} [WBT X] [h : DisplAPI.{u}] : LawTheory X := h.laws X

variable {X : Type*} [WBT X] [LawTheory X] {x y : X}

lemma area_eq (hx : Tight x) (hy : Tight y) : area x y = dist x y ^ 2 :=
  (area_eq_iff hx).mpr hy

lemma area_bt {B : Type*} [BT B] [LawTheory B] (x y : B) : area x y = dist x y ^ 2 :=
  area_eq (bt_tight _) (bt_tight _)

lemma displ_second (hx : Tight x) (hy : Tight y) :
    (∫ t, t ^ 2 ∂displ x y) = dist x y ^ 2 :=
  (displ_area ..).trans (area_eq hx hy)

lemma displ_unique [StrikeAPI] {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun t => t) μ) (h : ∀ s, call x y s = strike μ s) :
    displ x y = μ :=
  strike_ext (displ_int ..) hμ (fun s => (displ_call ..).trans (h s))

lemma tight_iff_second :
    Tight x ↔ (∫ t, t ^ 2 ∂displ 0 x) = size x ^ 2 := by
  rw [displ_area, ← dist_origin_left, area_eq_iff tight_zero]

end Conjectures.Bsd.ShaAvTensorV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open Set

variable {X : Type*} [Flags X] {x y : X} {U V : Obj X} {a b t : ℝ}

lemma cut_ext (h : ∀ t, cut x t = cut y t) : x = y :=
  le_antisymm (le_iff_cut.mpr fun t => (h t).le) (le_iff_cut.mpr fun t => (h t).ge)

lemma cut_mono (h : x ≤ y) (t : ℝ) : cut x t ≤ cut y t := le_iff_cut.mp h t

lemma antitone_cut (x : X) : Antitone (cut x) := (isFil_cut x).anti
lemma cut_left (x : X) (t : ℝ) : ContinuousWithinAt (cut x) (Iic t) t :=
  (isFil_cut x).left t

lemma cut_assemble {f : ℝ → Obj X} (hf : IsFil f) : cut (assemble X f) = f := by
  simp only [assemble, dite_eq_left hf]
  exact (exists_cut f hf).choose_spec

lemma assemble_cut (x : X) : assemble X (cut x) = x :=
  cut_ext (congrFun (cut_assemble (isFil_cut x)))

lemma cut_anchor (a t : ℝ) :
    cut (anchor a : X) t = if t ≤ a then ⊤ else ⊥ := by
  simp [anchor, cut_shift, cut_zero]

lemma anchor_le_iff : anchor t ≤ x ↔ cut x t = ⊤ := by
  rw [le_iff_cut]
  constructor
  · intro h; simpa [cut_anchor] using h t
  · intro h s
    rw [cut_anchor]
    split
    · exact h.ge.trans (antitone_cut x ‹_›)
    · exact bot_le

lemma le_anchor_iff : x ≤ anchor a ↔ ∀ t, a < t → cut x t = ⊥ := by
  rw [le_iff_cut]
  constructor
  · intro h t ht
    simpa [cut_anchor, not_le.mpr ht] using h t
  · intro h t
    rw [cut_anchor]
    split
    · exact le_top
    · exact (h t (not_le.mp ‹_›)).le

lemma InCap.cut_top (hx : InCap a b x) (ht : t ≤ a) : cut x t = ⊤ :=
  anchor_le_iff.mp ((anchor_mono ht).trans hx.1)

lemma InCap.cut_bot (hx : InCap a b x) (ht : b < t) : cut x t = ⊥ :=
  le_anchor_iff.mp hx.2 _ ht

lemma cut_ind_of_mem (U : Obj X) (ht : 0 < t) (ht' : t ≤ 1) : cut (ind U) t = U := by
  rw [cut_ind, ite_eq_right (not_le.mpr ht), ite_eq_left ht']

lemma cut_ind_one (U : Obj X) : cut (ind U) 1 = U :=
  cut_ind_of_mem _ zero_lt_one le_rfl

lemma ind_le_ind_iff : ind U ≤ ind V ↔ U ≤ V := by
  constructor
  · intro h; simpa [cut_ind_one] using cut_mono h 1
  · intro h
    rw [le_iff_cut]
    intro t
    rw [cut_ind, cut_ind]
    split_ifs <;> first | exact h | exact le_rfl

lemma ind_mono : Monotone (ind : Obj X → X) :=
  fun _ _ => ind_le_ind_iff.mpr

lemma ind_inj : ind U = ind V ↔ U = V := by
  rw [le_antisymm_iff, ind_le_ind_iff, ind_le_ind_iff, ← le_antisymm_iff]

lemma ind_bot : ind (⊥ : Obj X) = 0 := by
  apply cut_ext; intro t; simp [cut_ind, cut_zero]

lemma ind_top : ind (⊤ : Obj X) = anchor 1 := by
  apply cut_ext; intro t
  rw [cut_ind, cut_anchor]
  rcases le_total t 0 with h | _
  · rw [ite_eq_left h, ite_eq_left (h.trans zero_le_one)]
  · split_ifs <;> first | rfl | exfalso; linarith

lemma ind_nonneg (U : Obj X) : 0 ≤ ind U := by
  rw [← ind_bot, ind_le_ind_iff]
  exact bot_le

lemma ind_le_one (U : Obj X) : ind U ≤ anchor 1 := by
  rw [← ind_top, ind_le_ind_iff]
  exact le_top

lemma inCap_ind (U : Obj X) : InCap 0 1 (ind U) :=
  ⟨by simpa [anchor_zero] using ind_nonneg U, ind_le_one U⟩

lemma cut_dil_ind (U : Obj X) (s t : ℝ) :
    cut (dil s (ind U)) t = if t ≤ 0 then ⊤ else if t ≤ s then U else ⊥ := by
  rcases le_or_gt s 0 with h | h
  · rw [dil_nonpos h, cut_zero]
    split
    · rfl
    · rw [ite_eq_right (fun k => (show ¬ t ≤ 0 from ‹_›) (k.trans h))]
  · simp [cut_dil h, cut_ind, div_le_iff₀ h]

lemma dil_ind_le (hs : 0 < a) (hx : 0 ≤ x) :
    dil a (ind U) ≤ x ↔ U ≤ cut x a := by
  constructor
  · intro h
    simpa [cut_dil_ind, not_le.mpr hs] using cut_mono h a
  · intro h
    rw [le_iff_cut]
    intro t
    rw [cut_dil_ind]
    split
    · exact (anchor_le_iff.mp ((anchor_nonpos ‹_›).trans hx)).ge
    split
    · exact h.trans (antitone_cut x ‹_›)
    · exact bot_le

end Conjectures.Bsd.ShaAvTensorV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open Set Filter MeasureTheory
open scoped Topology

class CutTheory (X : Type*) [Flags X] : Prop where
  
  isFil_bounded (f : ℝ → Obj X) (ha : Antitone f)
      (hl : ∀ t, ContinuousWithinAt f (Iic t) t)
      (l u : ℝ) (h₁ : ∀ t ≤ l, f t = ⊤) (h₂ : ∀ t, u < t → f t = ⊥) :
    IsFil f
  
  countable_cut (x : X) : {t | ¬ ContinuousAt (cut x) t}.Countable
  measurable_cut (x : X) : StronglyMeasurable (cut x)
  tendsto_cut_top (x : X) : Tendsto (cut x) atTop (𝓝 ⊥)
  tendsto_cut_bot (x : X) : Tendsto (cut x) atBot (𝓝 ⊤)
  
  continuousAt_cut {x : X} {t : ℝ} (h : ContinuousAt (cut x) t) :
    ContinuousAt (fun p : X × ℝ => cut p.1 p.2) (x, t)
  
  cut_inf (x y : X) (t : ℝ) : cut (x ⊓ y) t = cut x t ⊓ cut y t
  cut_sup (x y : X) (t : ℝ) : cut (x ⊔ y) t = cut x t ⊔ cut y t
  cut_clip (x : X) (a b t : ℝ) :
    cut (clip x a b) t = if t ≤ a then ⊤ else if t ≤ b then cut x t else ⊥
  ind_inf (U V : Obj X) : ind (U ⊓ V) = ind U ⊓ ind V
  ind_sup (U V : Obj X) : ind (U ⊔ V) = ind U ⊔ ind V

  
  len_ind (U : Obj X) : len (ind U) = len U
  size_sq_ind (U : Obj X) : size (ind U) ^ 2 = len U
  pair_ind (U V : Obj X) : pair (ind U) (ind V) = len (U ⊓ V)
  dist_sq_ind (U V : Obj X) : dist (ind U) (ind V) ^ 2 = dist U V
  gap_ind (U V : Obj X) : gap (ind U) (ind V) = gap U V
  continuous_ind : Continuous (ind : Obj X → X)
  isInd_ind (U : Obj X) : IsInd (ind U)
  ind_cut_one {x : X} (hx : IsInd x) : ind (cut x 1) = x

  
  total_obj : total (Obj X) = rate X
  tail_displ (x : X) (t : ℝ) : (displ 0 x).real (Ici t) = len (cut x t)
  integrable_tail (x : X) : Integrable (tailLen (cut x))
  integrable_gap_cut (x y : X) : Integrable (fun t => gap (cut x t) (cut y t))
  integral_gap_cut (x y : X) : (∫ t, gap (cut x t) (cut y t)) = gap x y
  integrable_dist_cut (x y : X) : Integrable (fun t => dist (cut x t) (cut y t))
  integral_dist_cut (x y : X) : (∫ t, dist (cut x t) (cut y t)) = d1 x y
  
  tendsto_clip_cut (x : X) (t : ℝ) :
    Tendsto (fun r : ℝ => clip (shift (dil r x) (1 - r * t)) 0 1) atTop (𝓝 (ind (cut x t)))

export CutTheory (isFil_bounded countable_cut measurable_cut tendsto_cut_top tendsto_cut_bot
  continuousAt_cut cut_inf cut_sup cut_clip ind_inf ind_sup len_ind size_sq_ind
  pair_ind dist_sq_ind gap_ind continuous_ind isInd_ind ind_cut_one total_obj tail_displ
  integrable_tail integrable_gap_cut integral_gap_cut integrable_dist_cut
  integral_dist_cut tendsto_clip_cut)

universe u

class CutAPI : Prop where
  cuts (X : Type u) [Flags X] : CutTheory X
instance {X : Type u} [Flags X] [h : CutAPI.{u}] : CutTheory X := h.cuts X

end Conjectures.Bsd.ShaAvTensorV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [WBT X] {x y z : X}

def excess (x y : X) := dist (y ⊓ x) y

lemma excess_nonneg (x y : X) : 0 ≤ excess x y := dist_nonneg

lemma excess_sup (x y : X) : excess x y = dist x (x ⊔ y) := by
  rw [excess, inf_comm, dist_inf_eq_sup']

lemma excess_shift_right (x y : X) (s : ℝ) :
    excess x (shift y s) = excess (shift x (-s)) y := by
  rw [excess, ← dist_shift _ _ (-s), shift_inf, shift_shift, add_neg_cancel, shift_zero, excess]

lemma excesses (x y : X) : excess x y ^ 2 + excess y x ^ 2 = dist x y ^ 2 := by
  rw [add_comm, excess_sup x, excess]
  exact (dist_sq_rectangle x y).symm

lemma excess_le_of_le (y : X) (h : z ≤ x) :
    excess x y ≤ dist z y := by
  apply le_of_sq_le_sq _ dist_nonneg
  have g := (projects_inf y x).sq_le h
  rw [dist_comm y z, dist_comm y (y ⊓ x)] at g
  unfold excess
  linarith [sq_nonneg (dist (y ⊓ x) z)]

lemma excess_le (x y : X) : excess x y ≤ dist x y := excess_le_of_le y le_rfl

lemma excess_of_le (h : y ≤ x) : excess x y = 0 := by rw [excess, inf_eq_left.mpr h, dist_self]

lemma excess_triangle (x y z : X) : excess x z ≤ excess x y + excess y z :=
  calc
    _ ≤ dist (z ⊓ (y ⊓ x)) z := excess_le_of_le z (inf_le_right.trans inf_le_right)
    _ ≤ _ := (dist_triangle _ (z ⊓ y) z).trans (add_le_add (dist_inf_left_le ..) le_rfl)

lemma excess_upper (x y : X) (s : ℝ) :
    excess (shift x s) y ^ 2 ≤ excess x y ^ 2 - 2 * s * gap y x + rate X * s ^ 2 := by
  calc
    _ ≤ dist (shift (y ⊓ x) s) y ^ 2 := pow_le_pow_left₀ (excess_nonneg ..)
      (excess_le_of_le _ (shift_mono s inf_le_right)) _
    _ = _ := by rw [dist_sq_shift, gap_eq, excess]; ring

lemma excess_lower (x y : X) (s : ℝ) :
    excess x y ^ 2 - 2 * s * gap y x ≤ excess (shift x s) y ^ 2 := by
  have e := excesses (shift x s) y
  rw [dist_sq_shift, excess_shift_right, ← excesses, ← gap_sub_rev] at e
  linarith [excess_upper y x (-s)]

lemma deriv_excess (x y : X) (s : ℝ) :
    HasDerivAt (fun t => -(excess (shift x t) y ^ 2) / 2) (call x y s) s := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hm : Tendsto (fun h => rate X * |h|) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id).abs.const_mul (rate X)
  filter_upwards [hm.eventually_lt_const (show 0 < 2 * c by positivity)] with h hh
  have e := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  rw [mul_assoc, ← sq, sq_abs] at e
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, shift_add, call]
  constructor
  · linarith [excess_upper (shift x s) y h]
  · exact le_trans (by linarith [excess_lower (shift x s) y h])
      (mul_nonneg hc.le (abs_nonneg h))

lemma call_decay (x y : X) (s : ℝ) :
    2 * s * call x y s ≤ excess x y ^ 2 := by
  have e := excess_lower (shift x s) y (-s)
  rw [shift_shift, add_neg_cancel, shift_zero] at e
  unfold call
  linarith [sq_nonneg (excess (shift x s) y)]

lemma tendsto_call_tail (x y : X) : Tendsto (call x y) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (a := excess x y ^ 2 / 2) tendsto_id)
    (.of_forall (call_nonneg x y)) ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact (le_div_iff₀ hs).mpr (by linarith [call_decay x y s])

def runaway (x y : X) := ⨅ s, excess (shift x s) y

lemma tendsto_runaway (x y : X) :
    Tendsto (fun s => excess (shift x s) y) atTop (𝓝 (runaway x y)) := by
  apply tendsto_atTop_ciInf
  · intro s t h
    exact excess_le_of_le y (inf_le_right.trans (monotone_shift x h))
  · exact ⟨0, forall_mem_range.mpr fun _ => excess_nonneg ..⟩

lemma runaway_nonneg (x y : X) : 0 ≤ runaway x y :=
  le_ciInf fun _ => excess_nonneg ..

lemma runaway_le (x y : X) (s : ℝ) : runaway x y ≤ excess (shift x s) y :=
  ciInf_le (f := fun s => excess (shift x s) y)
    ⟨0, forall_mem_range.mpr fun _ => excess_nonneg ..⟩ s

lemma runaway_dist (x y : X) : runaway x y ≤ dist x y := by
  simpa [shift_zero] using (runaway_le x y 0).trans (excess_le ..)

lemma runaway_triangle (x y z : X) : runaway x z ≤ runaway x y + runaway y z := by
  apply ge_of_tendsto' ((tendsto_runaway x y).add (tendsto_runaway y z))
  intro s
  refine (runaway_le x z (s + s)).trans ?_
  have e := excess_triangle (shift x (s + s)) (shift y s) z
  rwa [excess_shift_right, shift_shift, add_assoc, add_neg_cancel, add_zero] at e

lemma runaway_of_capped (hx : Capped x) (hy : Capped y) : runaway x y = 0 := by
  obtain ⟨_, _, h, k⟩ := hx.common hy
  exact le_antisymm ((runaway_le x y _).trans_eq (excess_of_le (k.le_shift h)))
    (runaway_nonneg ..)

lemma runaway_of_tight (hx : Tight x) (hy : Tight y) : runaway x y = 0 := by
  apply le_antisymm _ (runaway_nonneg ..)
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨a, ha, hxa⟩ := Metric.mem_closure_iff.mp hx _ (half_pos he)
  obtain ⟨b, hb, hyb⟩ := Metric.mem_closure_iff.mp hy _ (half_pos he)
  rw [dist_comm] at hyb
  linarith [runaway_triangle x a y, runaway_triangle a b y,
    runaway_of_capped ha hb, runaway_dist x a, runaway_dist b y]

lemma tight_of_runaway (hx : Tight x) (hy : runaway x y = 0) (hz : runaway y x = 0) :
    Tight y := by
  let f (t : ℝ) := (y ⊓ shift x t) ⊔ shift x (-t)
  refine isClosed_tight.mem_of_tendsto (f := f) (b := atTop) ?_ ?_
  · rw [tendsto_iff_dist_tendsto_zero]
    have hm := (tendsto_runaway x y).add (tendsto_runaway y x)
    rw [hy, hz, add_zero] at hm
    refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) hm
    refine (dist_triangle _ (y ⊔ shift x (-t)) _).trans (add_le_add
      (dist_sup_right_le ..) ?_)
    rw [dist_comm, ← excess_sup, excess_shift_right, neg_neg]
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hx.shift _).of_between (hx.shift t) le_sup_right
      (sup_le inf_le_right (monotone_shift x (by linarith)))

lemma integrableCall (x y : X) (s : ℝ) : IntegrableOn (call x y) (Ioi s) volume :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ => deriv_excess x y t)
    (fun _ _ => call_nonneg ..) (((tendsto_runaway x y).pow 2).neg.div_const 2)

lemma cost_runaway (x y : X) :
    callCost x y = excess x y ^ 2 - runaway x y ^ 2 := by
  rw [callCost, integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => deriv_excess x y t)
    (fun _ _ => call_nonneg ..) (((tendsto_runaway x y).pow 2).neg.div_const 2), shift_zero]
  ring

lemma area_cost (x y : X) :
    area x y = callCost x y + callCost y x := by
  rw [area, integral_add (integrableCall ..) (integrableCall ..), mul_add, callCost, callCost]

lemma area_runaway (x y : X) :
    area x y = dist x y ^ 2 - (runaway x y ^ 2 + runaway y x ^ 2) := by
  rw [area_cost, cost_runaway, cost_runaway, ← excesses]
  ring

lemma area_bound (x y : X) : area x y ≤ dist x y ^ 2 := by
  rw [area_runaway]
  exact sub_le_self _ (by positivity)

lemma area_exact_iff (hx : Tight x) : area x y = dist x y ^ 2 ↔ Tight y := by
  rw [area_runaway, sub_eq_self, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff]
  exact ⟨fun h => tight_of_runaway hx h.1 h.2,
    fun h => ⟨runaway_of_tight hx h, runaway_of_tight h hx⟩⟩

lemma BT.areaMetric (X : Type*) [BT X] : AreaMetric X where
  integrable x y := integrableCall ..
  dist_sq x y := by
    rw [mul_add, ← callCost, ← callCost, ← area_cost]
    exact ((area_exact_iff (bt_tight x)).mpr (bt_tight y)).symm

end Conjectures.Bsd.ShaAvTensorV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open Set

def Rotates {X : Type*} [Cone X] (x y z : X) : Prop :=
  pair (cadd x y) z = pair x z + pair y z

structure ConeFlat {X : Type*} [Cone X] (S : Set X) : Prop where
  zero_mem : 0 ∈ S
  dil_mem {x} : x ∈ S → ∀ t, dil t x ∈ S
  cadd_mem {x y} : x ∈ S → y ∈ S → cadd x y ∈ S
  linear {x y z} : x ∈ S → y ∈ S → z ∈ S → pair (cadd x y) z = pair x z + pair y z

def MaxFlat {X : Type*} [Cone X] (S : Set X) : Prop := Maximal ConeFlat S

def coneJoin {X : Type*} [Cone X] (S : Set X) (z : X) : Set X :=
  {p | ∃ x ∈ S, ∃ t : ℝ, 0 ≤ t ∧ p = cadd x (dil t z)}

section
variable {X : Type*} [Cone X] {S : Set X} {x y z : X}

lemma Rotates.swap (h : Rotates x y z) : Rotates y x z := by
  rw [Rotates, cadd_comm, h, add_comm]

lemma Rotates.assoc (h : Rotates x y z) :
    cadd (cadd x y) z = cadd x (cadd y z) := by
  symm
  apply eq_cadd
  rw [size_sq_cadd, size_sq_cadd, size_sq_cadd, h]
  have p := pair_cadd x (cadd y z) y
  have q := pair_cadd x (cadd y z) z
  rw [pair_cadd_left, pair_comm (cadd x _) y] at p
  rw [pair_cadd_right, pair_comm (cadd x _) z] at q
  have e := pair_cadd x y (cadd x (cadd y z))
  rw [pair_comm x, pair_cadd_left] at e
  linarith

lemma Rotates.cycle (h : Rotates x y z) : Rotates y z x := by
  have e := congrArg (fun p => size p ^ 2) h.assoc
  rw [size_sq_cadd, size_sq_cadd, size_sq_cadd, size_sq_cadd, h] at e
  rw [Rotates, pair_comm _ x, pair_comm y x, pair_comm z x]
  linarith

lemma Rotates.dil (h : Rotates x y z) (t : ℝ) : Rotates x y (dil t z) := by
  rcases le_total t 0 with ht | ht
  · simp [Rotates, dil_nonpos ht, pair_zero_right]
  rw [Rotates, pair_dil_right ht, pair_dil_right ht, pair_dil_right ht, h, mul_add]

lemma rotates_self (x z : X) : Rotates x x z := by
  rw [Rotates, cadd_self, pair_dil_left (by norm_num)]
  ring

lemma rotates_dil (x z : X) (s t : ℝ) : Rotates (dil s x) (dil t x) z :=
  (((rotates_self x z).cycle.dil s).cycle.dil t).cycle

lemma move_cadd (h : Rotates x y z) : cadd (cadd x z) y = cadd (cadd x y) z := by
  rw [h.assoc, h.swap.cycle.assoc, cadd_comm z y]

lemma add_shear (h : Rotates x y z) (t : ℝ) : Rotates (cadd x (dil t z)) y z := by
  have r (w : X) : Rotates w (dil t z) z :=
    (((rotates_self z w).cycle.dil t).cycle)
  rw [Rotates, move_cadd (h.dil t), r, r, h]; ring

lemma pair_shear (h : Rotates x y z) (s t : ℝ) :
    pair (cadd x (dil s z)) (cadd y (dil t z)) =
    pair x y + pair (dil s z) y + pair x (dil t z) + pair (dil s z) (dil t z) := by
  rw [pair_comm, ((add_shear h s).dil t).cycle, pair_comm y,
    pair_comm (dil t z), (h.dil s).swap.cycle,
    (rotates_dil z x s t).cycle.cycle]
  ring

lemma sum_shear (h : Rotates x y z) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cadd (cadd x (dil s z)) (cadd y (dil t z)) = cadd (cadd x y) (dil (s + t) z) := by
  rw [← ((add_shear h s).dil t).assoc, move_cadd (h.dil s), dil_add hs ht,
    (rotates_dil z (cadd x y) s t).cycle.cycle.assoc]

lemma subset_coneJoin (S : Set X) (z : X) : S ⊆ coneJoin S z :=
  fun x hx => ⟨x, hx, 0, le_rfl, by simp [dil_zero_left, cadd_zero]⟩

lemma mem_coneJoin (h : (0 : X) ∈ S) (z : X) : z ∈ coneJoin S z :=
  ⟨0, h, 1, zero_le_one, by simp [dil_one_eq, zero_cadd]⟩

lemma ConeFlat.extend (h : ConeFlat S) (hz : ∀ x ∈ S, ∀ y ∈ S, Rotates x y z) :
    ConeFlat (coneJoin S z) where
  zero_mem := subset_coneJoin _ _ h.zero_mem
  dil_mem := by
    rintro _ ⟨x, hx, s, hs, rfl⟩ t
    rcases le_total t 0 with ht | ht
    · rw [dil_nonpos ht]
      exact subset_coneJoin _ _ h.zero_mem
    exact ⟨_, h.dil_mem hx t, t * s, mul_nonneg ht hs, by rw [dil_cadd, dil_dil ht hs]⟩
  cadd_mem := by
    rintro _ _ ⟨x, hx, s, hs, rfl⟩ ⟨y, hy, t, ht, rfl⟩
    exact ⟨_, h.cadd_mem hx hy, s + t, add_nonneg hs ht, sum_shear (hz x hx y hy) hs ht⟩
  linear := by
    rintro _ _ _ ⟨x, hx, s, hs, rfl⟩ ⟨y, hy, t, ht, rfl⟩ ⟨w, hw, u, hu, rfl⟩
    rw [sum_shear (hz x hx y hy) hs ht,
      pair_shear (hz _ (h.cadd_mem hx hy) w hw),
      pair_shear (hz _ hx w hw), pair_shear (hz _ hy w hw),
      h.linear hx hy hw, (hz x hx y hy).dil u]
    simp only [pair_dil_left (add_nonneg hs ht), pair_dil_left hs, pair_dil_left ht]
    ring

lemma ConeFlat.rotates (h : ConeFlat S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    Rotates x y z := h.linear hx hy hz

lemma ConeFlat.geoconvex (h : ConeFlat S) : Geoconvex S := by
  intro x hx y hy t
  rw [chord_eq_cadd]
  exact h.cadd_mem (h.dil_mem hx _) (h.dil_mem hy _)

lemma ConeFlat.exists_max (h : ConeFlat S) : ∃ T, S ⊆ T ∧ MaxFlat T := by
  refine zorn_subset_nonempty {S : Set X | ConeFlat S} ?_ S h
  intro c hc hdir hne
  change ∀ ⦃S⦄, S ∈ c → ConeFlat S at hc
  refine ⟨⋃₀ c, ?_, fun S hS => subset_sUnion_of_mem hS⟩
  constructor
  · obtain ⟨T, hT⟩ := hne
    exact ⟨T, hT, (hc hT).zero_mem⟩
  · rintro x ⟨T, hT, hx⟩ t
    exact ⟨T, hT, (hc hT).dil_mem hx t⟩
  · rintro x y ⟨T, hT, hx⟩ ⟨U, hU, hy⟩
    obtain ⟨V, hV, i, j⟩ := hdir.directedOn T hT U hU
    exact ⟨V, hV, (hc hV).cadd_mem (i hx) (j hy)⟩
  · rintro x y z ⟨T, hT, hx⟩ ⟨U, hU, hy⟩ ⟨W, hW, hz⟩
    obtain ⟨V, hV, i, j⟩ := hdir.directedOn T hT U hU
    obtain ⟨_, h', k, l⟩ := hdir.directedOn V hV W hW
    exact (hc h').linear (k (i hx)) (k (j hy)) (l hz)

lemma MaxFlat.flat (h : MaxFlat S) : ConeFlat S := h.1

lemma MaxFlat.mem (h : MaxFlat S) (hz : ∀ x ∈ S, ∀ y ∈ S, Rotates x y z) : z ∈ S :=
  h.2 (h.flat.extend hz) (subset_coneJoin ..) (mem_coneJoin h.flat.zero_mem z)

lemma MaxFlat.closed (h : MaxFlat S) : IsClosed S := by
  apply isClosed_of_closure_subset
  intro z hz
  refine h.mem fun x hx y hy => ?_
  exact isClosed_eq (continuous_pair_comp continuous_const continuous_id)
    ((continuous_pair_comp continuous_const continuous_id).add
      (continuous_pair_comp continuous_const continuous_id))
    |>.closure_subset_iff.mpr (fun z' hz' => h.flat.linear hx hy hz') hz

lemma coneFlat_zero : ConeFlat ({0} : Set X) where
  zero_mem := rfl
  dil_mem := by rintro _ rfl; simp [dil_zero]
  cadd_mem := by rintro _ _ rfl rfl; simp [cadd_zero]
  linear := by rintro _ _ _ rfl rfl rfl; simp [cadd_zero, pair_zero_left]

lemma coneFlat_ray (x : X) : ConeFlat (coneJoin {0} x) :=
  coneFlat_zero.extend (by rintro _ rfl _ rfl; exact rotates_self ..)

lemma coneFlat_pair (x y : X) : ConeFlat (coneJoin (coneJoin {0} x) y) := by
  apply (coneFlat_ray x).extend
  rintro _ ⟨_, rfl, s, _, rfl⟩ _ ⟨_, rfl, t, _, rfl⟩
  rw [zero_cadd, zero_cadd]
  exact rotates_dil ..

lemma exists_maxFlat_pair (x y : X) : ∃ S, MaxFlat S ∧ x ∈ S ∧ y ∈ S := by
  obtain ⟨S, h, hS⟩ := (coneFlat_pair x y).exists_max
  exact ⟨S, hS, h (subset_coneJoin _ _ (mem_coneJoin (S := {0}) rfl x)),
    h (mem_coneJoin (coneFlat_ray x).zero_mem y)⟩

section
variable {Y : Type*} [Cone Y] {f : X → Y} {c : ℝ}
  (hz : f 0 = 0) (hd : ∀ x y, dist (f x) (f y) = c * dist x y)

open scoped unitInterval

include hd in
lemma similarity_chord (x y : X) (t : I) :
    f (chord x y t) = chord (f x) (f y) t := by
  apply eq_chord
  · rw [hd, hd, dist_chord_left, mul_left_comm]
  · rw [hd, hd, dist_chord_right, mul_left_comm]

include hz hd

lemma similarity_size (x : X) : size (f x) = c * size x := by
  simpa [hz, dist_origin] using hd x 0

lemma similarity_pair (x y : X) : pair (f x) (f y) = c ^ 2 * pair x y := by
  rw [pair, similarity_size hz hd, similarity_size hz hd, hd, pair]
  ring

lemma similarity_dil (x : X) (t : ℝ) : f (dil t x) = dil t (f x) := by
  rcases le_or_gt t 0 with h | h
  · rw [dil_nonpos h, dil_nonpos h, hz]
  apply eq_of_pair
  · rw [pair_dil_right h.le, similarity_pair hz hd, pair_dil_left h.le, pair_self,
      similarity_size hz hd, size_dil h.le]
    exact le_of_eq (by ring)
  · rw [pair_dil_right h.le, similarity_pair hz hd, pair_dil_left h.le, pair_self,
      size_dil h.le, similarity_size hz hd]
    exact le_of_eq (by ring)

lemma similarity_cadd (x y : X) : f (cadd x y) = cadd (f x) (f y) := by
  rw [cadd_eq, similarity_dil hz hd, similarity_chord hd, cadd_eq]

lemma ConeFlat.image (h : ConeFlat S) : ConeFlat (f '' S) where
  zero_mem := ⟨0, h.zero_mem, hz⟩
  dil_mem := by
    rintro _ ⟨x, hx, rfl⟩ t
    exact ⟨_, h.dil_mem hx t, similarity_dil hz hd x t⟩
  cadd_mem := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, h.cadd_mem hx hy, similarity_cadd hz hd x y⟩
  linear := by
    rintro _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz', rfl⟩
    rw [← similarity_cadd hz hd, similarity_pair hz hd, similarity_pair hz hd,
      similarity_pair hz hd, h.linear hx hy hz', mul_add]

end

section
variable {B : Type*} [AxialCone B] {T : Set B}

lemma MaxFlat.anchor_mem (h : MaxFlat T) (t : ℝ) : anchor t ∈ T := by
  refine h.mem fun _ _ _ _ => ?_
  simp [Rotates, pair_anchor, len_cadd, mul_add]

lemma MaxFlat.shift_mem (h : MaxFlat T) {w} (hw : w ∈ T) (t : ℝ) : shift w t ∈ T := by
  rw [← cadd_anchor]
  exact h.flat.cadd_mem hw (h.anchor_mem t)

end

end

variable {X : Type*} [WBTCone X] {S : Set X} {x y z : X}

lemma ConeFlat.pair_sort (h : ConeFlat S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    pair (x ⊓ y) z + pair (x ⊔ y) z = pair x z + pair y z := by
  refine le_antisymm ?_ (pair_supermod ..)
  rw [← h.linear hx hy hz, ← cadd_sort]
  exact pair_cadd ..

lemma ConeFlat.roll_sort (h : ConeFlat S) (hx : x ∈ S) (hy : y ∈ S)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : Rotates a b (x ⊓ y) ∧ Rotates a b (x ⊔ y) := by
  have e {w} (hw : w ∈ S) :
      pair w (x ⊓ y) + pair w (x ⊔ y) = pair w x + pair w y := by
    rw [pair_comm w, pair_comm w, pair_comm w x, pair_comm w y]
    exact h.pair_sort hx hy hw
  have k := e (h.cadd_mem ha hb)
  rw [h.linear ha hb hx, h.linear ha hb hy] at k
  unfold Rotates
  constructor <;> linarith [e ha, e hb, pair_cadd a b (x ⊓ y), pair_cadd a b (x ⊔ y)]

lemma MaxFlat.inf_mem (h : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S :=
  h.mem fun _ ha _ hb => (h.flat.roll_sort hx hy ha hb).1

lemma MaxFlat.sup_mem (h : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S :=
  h.mem fun _ ha _ hb => (h.flat.roll_sort hx hy ha hb).2

lemma ConeFlat.cancel (h : ConeFlat S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hi : x ⊓ z = y ⊓ z) (hs : x ⊔ z = y ⊔ z) : x = y := by
  have e {w} (hw : w ∈ S) : pair x w = pair y w := by
    apply add_right_cancel (b := pair z w)
    rw [← h.pair_sort hx hz hw, hi, hs, h.pair_sort hy hz hw]
  apply eq_of_pair
  · rw [pair_comm, ← e hx, pair_self]
  · rw [e hy, pair_self]

lemma distLaw_of_cancel {L : Type*} [Lattice L] [IsModularLattice L] (T : Set L)
    (hi : ∀ ⦃a b⦄, a ∈ T → b ∈ T → a ⊓ b ∈ T)
    (hs : ∀ ⦃a b⦄, a ∈ T → b ∈ T → a ⊔ b ∈ T)
    (hc : ∀ ⦃a b c⦄, a ∈ T → b ∈ T → c ∈ T → a ⊓ c = b ⊓ c → a ⊔ c = b ⊔ c → a = b)
    {a b c} (ha : a ∈ T) (hb : b ∈ T) (hz : c ∈ T) :
    a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c := by
  let u := a ⊓ (b ⊔ c)
  let m := b ⊓ c ⊔ u
  let v := u ⊓ c ⊔ b ⊓ (c ⊔ u)
  have hu : u ∈ T := hi ha (hs hb hz)
  have e : m = v := by
    apply hc (hs (hi hb hz) hu) (hs (hi hu hz) (hi hb (hs hz hu))) hz
    · rw [sup_inf_assoc_of_le _ inf_le_right,
        sup_inf_assoc_of_le _ (show u ⊓ c ≤ c from inf_le_right),
        inf_assoc b (c ⊔ u), inf_eq_right.mpr (show c ≤ c ⊔ u from le_sup_left), sup_comm]
    · have hbcu : c ⊔ u ≤ c ⊔ b := sup_le le_sup_left
        (by rw [sup_comm c b]; exact inf_le_right)
      rw [sup_comm _ c, ← sup_assoc, sup_eq_left.mpr (show b ⊓ c ≤ c from inf_le_right),
        sup_comm _ c, ← sup_assoc, sup_eq_left.mpr (show u ⊓ c ≤ c from inf_le_right),
        ← sup_inf_assoc_of_le _ (show c ≤ c ⊔ u from le_sup_left), inf_eq_right.mpr hbcu]
  refine le_antisymm ?_ (sup_le (inf_le_inf le_rfl le_sup_left)
    (inf_le_inf le_rfl le_sup_right))
  calc
    u ≤ (a ⊓ c ⊔ b) ⊓ a := by
      refine le_inf ((show u ≤ m from le_sup_right).trans ?_) inf_le_left
      rw [e]
      exact sup_le_sup (inf_le_inf inf_le_left le_rfl) inf_le_left
    _ = _ := by rw [sup_inf_assoc_of_le _ inf_le_left, inf_comm b, sup_comm]

lemma MaxFlat.distrib (h : MaxFlat S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z :=
  distLaw_of_cancel S (fun _ _ => h.inf_mem) (fun _ _ => h.sup_mem)
    (fun _ _ _ => h.flat.cancel) hx hy hz

end Conjectures.Bsd.ShaAvTensorV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [BTCone X] {x y : X}

lemma isInd_zero : IsInd (0 : X) := ⟨le_rfl, anchor_nonneg zero_le_one, by simp [size_zero, len_zero]⟩

lemma isInd_one : IsInd (anchor 1 : X) :=
  ⟨anchor_nonneg zero_le_one, le_rfl, by rw [size_sq_anchor, len_anchor]; simp⟩

lemma closed_isInd : IsClosed {x : X | IsInd x} :=
  isClosed_Ici.inter (isClosed_Iic.inter (isClosed_eq (continuous_size.pow 2) continuous_len))

lemma InCap.size_sq_le_len (hx : InCap 0 1 x) : size x ^ 2 ≤ len x := by
  rw [← pair_self]
  have hx' : 0 ≤ x := (anchor_zero (X := X)).symm.trans_le hx.1
  simpa [pair_anchor] using pair_mono_right hx' hx.2

namespace IsInd

lemma cap (hx : IsInd x) : InCap 0 1 x := ⟨by rw [anchor_zero]; exact hx.1, hx.2.1⟩

lemma sort (hx : IsInd x) (hy : IsInd y) : IsInd (x ⊓ y) ∧ IsInd (x ⊔ y) := by
  have i := hx.cap.inf hy.cap
  have s := hx.cap.sup hy.cap
  refine ⟨⟨le_inf hx.1 hy.1, i.2, ?_⟩, ⟨hx.1.trans le_sup_left, s.2, ?_⟩⟩ <;>
    linarith [hx.2.2, hy.2.2, size_sq_sort x y, len_val x y, i.size_sq_le_len, s.size_sq_le_len]

lemma inf (hx : IsInd x) (hy : IsInd y) : IsInd (x ⊓ y) := (hx.sort hy).1
lemma sup (hx : IsInd x) (hy : IsInd y) : IsInd (x ⊔ y) := (hx.sort hy).2

lemma pair_of_le (hx : IsInd x) (h : x ≤ y) (hy : y ≤ anchor 1) :
    pair x y = len x :=
  le_antisymm (by simpa [pair_anchor] using pair_mono_right hx.1 hy)
    (by rw [← hx.2.2, ← pair_self]; exact pair_mono_right hx.1 h)

lemma dist_of_le (hx : IsInd x) (hy : IsInd y) (h : x ≤ y) :
    dist x y ^ 2 = len y - len x := by
  have e := hx.pair_of_le h hy.2.1
  unfold pair at e
  linarith [hx.2.2, hy.2.2]

lemma dist_sq (hx : IsInd x) (hy : IsInd y) : dist x y ^ 2 = d1 x y := by
  rw [← dist_inf_sup, (hx.inf hy).dist_of_le (hx.sup hy) inf_le_sup, d1_eq_sub]

lemma pair_len (hx : IsInd x) (hy : IsInd y) : pair x y = len (x ⊓ y) := by
  rw [pair, hx.dist_sq hy, d1_eq_sub]
  linarith [len_val x y, hx.2.2, hy.2.2]

end IsInd

namespace IndicatorObj

lemma val_injective : Function.Injective (val : IndicatorObj X → X) := by
  intro a b h; cases a; cases b; simp at h; subst h; rfl

local instance : LE (IndicatorObj X) := ⟨fun x y => x.val ≤ y.val⟩
local instance : LT (IndicatorObj X) := ⟨fun x y => x.val < y.val⟩
local instance : Min (IndicatorObj X) := ⟨fun x y => ⟨_, x.good.inf y.good⟩⟩
local instance : Max (IndicatorObj X) := ⟨fun x y => ⟨_, x.good.sup y.good⟩⟩

local instance : Lattice (IndicatorObj X) :=
  Function.Injective.lattice val val_injective Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

local instance : ValLat (IndicatorObj X) where
  len x := len x.val
  len_mono _ _ h := len_mono h
  len_val x y := ValLat.len_val x.val y.val

local instance : Strict (IndicatorObj X) := ⟨fun {_ _} h => strictMono_len (L := X) h⟩

local instance : BoundedOrder (IndicatorObj X) where
  top := ⟨_, isInd_one⟩
  bot := ⟨_, isInd_zero⟩
  le_top x := x.good.2.1
  bot_le x := x.good.1

local instance : MetricSpace (IndicatorObj X) := rankMetric _

lemma metric (p q : IndicatorObj X) : dist p q = dist p.val q.val ^ 2 :=
  (p.good.dist_sq q.good).symm

local instance : CompleteSpace (IndicatorObj X) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  have hc : CauchySeq (fun n => (f n).val) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hf ⊢
    simpa only [metric, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hf.sqrt
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  have hi := closed_isInd.mem_of_tendsto hz (.of_forall fun n => (f n).good)
  refine ⟨⟨z, hi⟩, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hz ⊢
  simp only [metric]
  simpa using hz.pow 2

abbrev intrinsic : RankLat (IndicatorObj X) := RankLat.of _ len_zero (fun _ _ => rfl)

local instance : RankLat (IndicatorObj X) := intrinsic

lemma total_intrinsic : total (IndicatorObj X) = rate X :=
  (len_anchor 1).trans (mul_one _)

end Conjectures.Bsd.ShaAvTensorV1.AR.IndicatorObj
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open MeasureTheory

variable {X : Type*} [Flags X]

lemma ind_len (U : Obj X) : len (ind U) = len U := by
  have h : tailLen (cut (ind U)) = (Set.Ioc 0 1).indicator (fun _ => len U) := by
    funext t
    rw [tailLen, cut_ind]
    rcases le_or_gt t 0 with ht | ht
    · rw [ite_eq_left ht, ite_eq_left ht, Set.indicator_of_notMem (fun hm => ht.not_gt (Set.mem_Ioc.mp hm).1)]
      exact sub_self _
    rw [ite_eq_right ht.not_ge, ite_eq_right ht.not_ge, sub_zero]
    split
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 1 from ⟨ht, ‹_›⟩)]
    · rw [len_bot, Set.indicator_of_notMem (fun hm => ‹¬_› (Set.mem_Ioc.mp hm).2)]
  rw [len_eq_cut, h, integral_indicator measurableSet_Ioc, setIntegral_const]
  simp

lemma obj_total : total (Obj X) = rate X := by
  rw [total, ← ind_len, ind_top, len_anchor]
  simp

lemma inf_of_cut {x y z : X} (h : ∀ t, cut z t = cut x t ⊓ cut y t) :
    x ⊓ y = z := by
  apply le_antisymm
  · exact le_iff_cut.mpr fun t => (le_inf (cut_mono inf_le_left _) (cut_mono inf_le_right _)).trans
      (h t).ge
  · exact le_inf (le_iff_cut.mpr fun t => (h t).le.trans inf_le_left)
      (le_iff_cut.mpr fun t => (h t).le.trans inf_le_right)

lemma sup_of_cut {x y z : X} (h : ∀ t, cut z t = cut x t ⊔ cut y t) :
    x ⊔ y = z := by
  apply le_antisymm
  · exact sup_le (le_iff_cut.mpr fun t => le_sup_left.trans (h t).ge)
      (le_iff_cut.mpr fun t => le_sup_right.trans (h t).ge)
  · exact le_iff_cut.mpr fun t => (h t).le.trans
      (sup_le (cut_mono le_sup_left _) (cut_mono le_sup_right _))

lemma ind_meet (U V : Obj X) : ind (U ⊓ V) = ind U ⊓ ind V := by
  symm
  apply inf_of_cut
  intro t
  simp only [cut_ind]
  split_ifs <;> simp

lemma ind_join (U V : Obj X) : ind (U ⊔ V) = ind U ⊔ ind V := by
  symm
  apply sup_of_cut
  intro t
  simp only [cut_ind]
  split_ifs <;> simp

lemma dil_ind_inf (U : Obj X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dil t (ind U) ⊓ anchor s = dil s (ind U) := by
  apply inf_of_cut
  intro u
  simp only [cut_dil_ind, cut_anchor]
  split_ifs <;> simp <;> linarith

lemma dil_ind_sup (U : Obj X) {s t : ℝ} (hs : 0 ≤ s) (_hst : s ≤ t) :
    dil t (ind U) ⊔ anchor s = shift (dil (t - s) (ind U)) s := by
  apply sup_of_cut
  intro u
  simp only [cut_shift, cut_dil_ind, cut_anchor, sub_nonpos, sub_le_sub_iff_right]
  split_ifs <;> simp <;> linarith

lemma ind_size_sq (U : Obj X) : size (ind U) ^ 2 = len U := by
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have h := size_sq_sort (dil 2 (ind U)) (anchor 1)
  rw [dil_ind_inf _ zero_le_one h12, dil_ind_sup _ zero_le_one h12,
    show (2 : ℝ) - 1 = 1 by norm_num, dil_one, size_sq_shift, ind_len, size_sq_anchor,
    size_dil (by norm_num)] at h
  linarith

end Conjectures.Bsd.ShaAvTensorV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Layers

def tail (μ : Measure ℝ) (t : ℝ) : ℝ :=
  μ.real (Ici t) - if t ≤ 0 then μ.real univ else 0

def ker (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (if t ≤ x then f t else 0) - (if t ≤ 0 then f t else 0)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}

lemma ker_integral (hf : Continuous f) (x : ℝ) :
    Integrable (ker f x) ∧ (∫ t, ker f x t) = ∫ t in (0 : ℝ)..x, f t := by
  have e : ker f x = fun t => (Ioc 0 x).indicator f t - (Ioc x 0).indicator f t := by
    ext
    simp only [ker, indicator_apply, mem_Ioc]
    grind
  rw [e]
  have hi (a b : ℝ) : Integrable ((Ioc a b).indicator f) :=
    hf.integrableOn_Ioc.integrable_indicator measurableSet_Ioc
  refine ⟨(hi ..).sub (hi ..), ?_⟩
  rw [integral_sub (hi ..) (hi ..), integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc]
  rfl

lemma ker_tail (t : ℝ) : (∫ x, ker f x t ∂μ) = f t * tail μ t := by
  have e : (fun x => ker f x t) =
      fun x => (Ici t).indicator (fun _ => f t) x - (if t ≤ 0 then f t else 0) := by
    ext; simp [ker, indicator_apply]
  rw [e, integral_sub ((integrable_const _).indicator measurableSet_Ici) (integrable_const _),
    integral_indicator_const _ measurableSet_Ici, integral_const, smul_eq_mul, smul_eq_mul, tail]
  split <;> ring

lemma integral (hf : Continuous f)
    (hsign : ∀ x, 0 ≤ ker f x ∨ ker f x ≤ 0)
    {F : ℝ → ℝ} (he : ∀ x, (∫ t in (0 : ℝ)..x, f t) = F x) (hF : Integrable F μ) :
    Integrable (fun t => f t * tail μ t) ∧
    (∫ t, f t * tail μ t) = ∫ x, F x ∂μ := by
  have ex (x : ℝ) := (ker_integral hf x).2.trans (he x)
  have hn (x : ℝ) : (∫ t, ‖ker f x t‖) = ‖F x‖ := by
    rw [← ex]
    simp only [Real.norm_eq_abs]
    rcases hsign x with h | h
    · simp only [show ∀ t, |ker f x t| = ker f x t from fun t => abs_of_nonneg (h t),
        abs_of_nonneg (integral_nonneg h)]
    · simp only [show ∀ t, |ker f x t| = -ker f x t from fun t => abs_of_nonpos (h t),
        abs_of_nonpos (integral_nonpos h), integral_neg]
  have hp : Integrable (Function.uncurry (ker f)) (μ.prod volume) := by
    rw [integrable_prod_iff]
    · exact ⟨.of_forall fun x => (ker_integral hf x).1,
        by simpa only [Function.uncurry, hn] using hF.norm⟩
    · apply Measurable.aestronglyMeasurable
      exact (.sub (.ite (measurableSet_le measurable_snd measurable_fst)
          (hf.measurable.comp measurable_snd) measurable_const)
        (.ite (measurableSet_le measurable_snd measurable_const)
          (hf.measurable.comp measurable_snd) measurable_const))
  simp only [← ker_tail, ← integral_integral_swap hp, ex]
  exact ⟨hp.integral_prod_right, trivial⟩

lemma tail_mean (h : Integrable (fun x => x) μ) :
    Integrable (tail μ) ∧ (∫ t, tail μ t) = ∫ x, x ∂μ := by
  have hs (x : ℝ) : 0 ≤ ker (fun _ => 1) x ∨ ker (fun _ => 1) x ≤ 0 := by
    rcases le_total 0 x with g | g
    · left; intro t; change (0 : ℝ) ≤ _; unfold ker; grind
    · right; intro t; change _ ≤ (0 : ℝ); unfold ker; grind
  simpa using integral continuous_const hs (fun x => by simp) h

lemma tail_square (h : Integrable (fun x => x ^ 2) μ) :
    Integrable (fun t => (2 * t) * tail μ t) ∧
    (∫ t, (2 * t) * tail μ t) = ∫ x, x ^ 2 ∂μ := by
  refine integral (by fun_prop) (fun x => Or.inl ?_) (fun x => ?_) h
  · intro t
    change (0 : ℝ) ≤ _; unfold ker; grind
  · rw [intervalIntegral.integral_const_mul, integral_id]; ring

lemma tail_both (h : Integrable (fun x => x) μ) (k : Integrable (fun x => x ^ 2) μ) :
    Integrable (fun t => (1 + |t|) * tail μ t) := by
  have hi : Integrable (fun t => |t| * tail μ t) := by
    refine (tail_square k).1.mono
      (continuous_abs.aestronglyMeasurable.mul (tail_mean h).1.1) (.of_forall fun t => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_abs, show |(2 : ℝ)| = 2 from by norm_num]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg t]) (abs_nonneg _)
  simp only [add_mul, one_mul]
  exact (tail_mean h).1.add hi

lemma tail_left (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    ContinuousWithinAt (fun s => μ.real (Ici s)) (Iic t) t := by
  unfold ContinuousWithinAt
  have e (s : ℝ) : μ.real (Ici s) = ∫ x, (Ici s).indicator (fun _ => (1 : ℝ)) x ∂μ := by
    rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one]
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun s => ((integrable_const _).indicator measurableSet_Ici).1)
    (.of_forall fun _ => .of_forall fun _ => by rw [indicator_apply]; split <;> simp)
    (integrable_const _) (.of_forall fun x => tendsto_const_nhds.congr' ?_)
  rcases le_or_gt t x with h | h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [indicator_of_mem (mem_Ici.mpr h), indicator_of_mem (mem_Ici.mpr ((mem_Iic.mp hs).trans h))]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with s hs
    rw [indicator_of_notMem (mt mem_Ici.mp h.not_ge),
      indicator_of_notMem (mt mem_Ici.mp (show x < s from hs).not_ge)]

end Conjectures.Bsd.ShaAvTensorV1.AR.Layers
end
end
end

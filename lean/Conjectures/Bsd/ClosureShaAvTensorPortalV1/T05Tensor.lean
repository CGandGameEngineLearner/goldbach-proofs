import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T01Tensor
import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T02Tensor
import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T03Tensor
import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T04Tensor
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Semicontinuity.Basic

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace CutProof

variable {X : Type*} [Flags X]

lemma clip_lower (x : X) : ind (cut x 1) ≤ clip x 0 1 := by
  rw [clip_eq_inf _ zero_le_one, anchor_zero]
  refine le_inf (le_iff_cut.mpr fun t => ?_) (ind_le_one _)
  rw [cut_ind]
  split_ifs with h h'
  · exact (anchor_le_iff.mp ((anchor_nonpos h).trans le_sup_right)).ge
  · exact (antitone_cut x h').trans (cut_mono le_sup_left _)
  · exact bot_le

lemma clip_upper (x : X) : clip x 0 1 ≤ ind (cut x 0) := by
  rw [clip, anchor_zero]
  refine sup_le (le_iff_cut.mpr fun t => ?_) (ind_nonneg _)
  rw [cut_ind]
  split_ifs with h h'
  · exact le_top
  · exact (cut_mono inf_le_left _).trans (antitone_cut x (not_le.mp h).le)
  · exact (le_anchor_iff.mp inf_le_right _ (not_le.mp h')).le

lemma sandwich (x : X) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ind (cut x t) ≤ ramp x t r ∧ ramp x t r ≤ ind (cut x (t - r⁻¹)) := by
  let y := shift (dil r x) (1 - r * t)
  have e (s : ℝ) : cut y s = cut x (t + (s - 1) * r⁻¹) := by
    rw [cut_shift, cut_dil hr]
    congr 1
    field_simp
    ring
  change ind (cut x t) ≤ clip y 0 1 ∧ clip y 0 1 ≤ _
  constructor
  · simpa [e] using clip_lower y
  · simpa [e, sub_eq_add_neg] using clip_upper y

lemma indicator (U : Obj X) : IsInd (ind U) :=
  ⟨ind_nonneg U, ind_le_one U, (ind_size_sq U).trans (ind_len U).symm⟩

lemma gap_eq (U V : Obj X) : gap (ind U) (ind V) = gap U V := by
  rw [AR.gap_eq, ← ind_meet, ind_len, ind_len, AR.gap_eq]

lemma dist_eq (U V : Obj X) : dist (ind U) (ind V) ^ 2 = dist U V := by
  rw [(indicator U).dist_sq (indicator V), d1, gap_eq, gap_eq, dist_eq_d1, d1]

lemma continuous : Continuous (ind : Obj X → X) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have e (y : Obj X) : dist (ind y) (ind x) = √(dist y x) := by
    rw [← dist_eq, Real.sqrt_sq dist_nonneg]
  simp only [e]
  simpa using
    ((show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id).dist (tendsto_const_nhds (x := x))).sqrt

lemma inv_lim (t : ℝ) : Tendsto (fun r => t - r⁻¹) atTop (𝓝[≤] t) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_inv_atTop_zero.const_sub t,
    (eventually_ge_atTop 0).mono fun _ h => sub_le_self _ (inv_nonneg.mpr h)⟩

lemma agrees (x : X) (t : ℝ) : breakPoint x t = ind (cut x t) := by
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto (tendsto_ramp ..)
      ((continuous.tendsto _).comp ((cut_left x t).tendsto.comp (inv_lim t)))
    exact (eventually_gt_atTop 0).mono fun _ h => (sandwich x t h).2
  · exact ge_of_tendsto (tendsto_ramp ..)
      ((eventually_gt_atTop 0).mono fun _ h => (sandwich x t h).1)

lemma joint {x : X} {t : ℝ} (h : ContinuousAt (cut x) t) :
    ContinuousAt (fun p : X × ℝ => cut p.1 p.2) (x, t) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let k := ind (cut x t)
  let g (r : ℝ) (p : X × ℝ) := gap (ramp p.1 p.2 r) k + gap k (ramp p.1 (p.2 + r⁻¹) r)
  have upper (p : X × ℝ) (r : ℝ) (hr : 0 < r) :
      dist (cut p.1 p.2) (cut x t) ≤ g r p := by
    rw [dist_eq_d1, d1, ← gap_eq, ← gap_eq (cut x t)]
    have b := (sandwich p.1 (p.2 + r⁻¹) hr).2
    rw [add_sub_cancel_right] at b
    exact add_le_add (gap_mono_left (sandwich _ _ hr).1 _) (gap_anti_right _ b)
  have cont (r : ℝ) : Continuous (g r) := by
    unfold g ramp
    have hc1 : Continuous (fun p : X × ℝ => clip (shift (dil r p.1) (1 - r * p.2)) 0 1) :=
      continuous_clip_comp (continuous_shift_comp (continuous_dil_comp continuous_const continuous_fst)
        (continuous_const.sub (continuous_const.mul continuous_snd))) continuous_const continuous_const
    have hc2 : Continuous (fun p : X × ℝ => clip (shift (dil r p.1) (1 - r * (p.2 + r⁻¹))) 0 1) :=
      continuous_clip_comp (continuous_shift_comp (continuous_dil_comp continuous_const continuous_fst)
        (continuous_const.sub (continuous_const.mul (continuous_snd.add continuous_const)))) continuous_const continuous_const
    exact (continuous_gap_comp hc1 continuous_const).add (continuous_gap_comp continuous_const hc2)
  have hlim : Tendsto (fun r => gap (cut x (t - r⁻¹)) (cut x t) +
      gap (cut x t) (cut x (t + r⁻¹))) atTop (𝓝 0) := by
    have hl : Tendsto (fun r => t + r⁻¹) atTop (𝓝 t) := by
      simpa using tendsto_inv_atTop_zero.const_add t
    simpa [Function.comp_def, gap_self] using
      (tendsto_gap ((cut_left x t).tendsto.comp (inv_lim t)) (tendsto_const_nhds (x := cut x t))).add
        (tendsto_gap (tendsto_const_nhds (x := cut x t)) (h.tendsto.comp hl))
  obtain ⟨r, hr, he⟩ := ((eventually_gt_atTop 0).and (hlim.eventually_lt_const he)).exists
  rw [← gap_eq, ← gap_eq (cut x t)] at he
  have hh : g r (x, t) < ε :=
    lt_of_le_of_lt (add_le_add (gap_mono_left (sandwich _ _ hr).2 _)
      (gap_anti_right _ (sandwich _ _ hr).1)) he
  exact (((cont r).tendsto _).eventually_lt_const hh).mono fun p => lt_of_le_of_lt (upper p r hr)

lemma countable (x : X) : {t | ¬ ContinuousAt (cut x) t}.Countable := by
  apply ((len_mono.comp_antitone (antitone_cut x)).countable_not_continuousAt).mono
  intro t ht h
  apply ht
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have g (s : ℝ) : dist (cut x s) (cut x t) = |len (cut x s) - len (cut x t)| := by
    rcases le_total s t with k | k
    · rw [dist_comm, dist_rank_of_le (antitone_cut x k), abs_of_nonneg
        (sub_nonneg.mpr (len_mono (antitone_cut x k)))]
    · rw [dist_rank_of_le (antitone_cut x k), abs_sub_comm, abs_of_nonneg
        (sub_nonneg.mpr (len_mono (antitone_cut x k)))]
  simp only [g]
  simpa [Function.comp_def] using (h.tendsto.sub_const (len (cut x t))).abs

lemma meet (x y : X) (t : ℝ) : cut (x ⊓ y) t = cut x t ⊓ cut y t :=
  ind_inj.mp (by rw [ind_meet, ← agrees, break_inf, agrees, agrees])

lemma join (x y : X) (t : ℝ) : cut (x ⊔ y) t = cut x t ⊔ cut y t :=
  ind_inj.mp (by rw [ind_join, ← agrees, break_sup, agrees, agrees])

local instance : DisplAPI := displAPI

lemma tail (x : X) (t : ℝ) : (displ 0 x).real (Ici t) = len (cut x t) := by
  rw [← break_len, agrees, ind_len]

lemma tail_int (x : X) : Integrable (tailLen (cut x)) := by
  have h : tailLen (cut x) = Layers.tail (displ 0 x) := by
    ext
    rw [tailLen, obj_total, Layers.tail, tail, displ_mass]
  rw [h]
  exact (Layers.tail_mean (displ_int ..)).1

lemma gap_tail (x y : X) (t : ℝ) :
    gap (cut x t) (cut y t) = tailLen (cut x) t - tailLen (cut (x ⊓ y)) t := by
  rw [AR.gap_eq, tailLen, tailLen, meet]
  ring

lemma gap_int (x y : X) : Integrable (fun t => gap (cut x t) (cut y t)) := by
  simp only [gap_tail]
  exact (tail_int x).sub (tail_int _)

lemma gap_value (x y : X) : (∫ t, gap (cut x t) (cut y t)) = gap x y := by
  simp only [gap_tail]
  rw [integral_sub (tail_int _) (tail_int _), ← len_eq_cut, ← len_eq_cut, AR.gap_eq]

lemma tail_top (x : X) : Tendsto (cut x) atTop (𝓝 ⊥) := by
  have e : (⋂ t : ℝ, Ici t) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun t h => by
      obtain ⟨s, hs⟩ := exists_gt t
      exact hs.not_ge (mem_iInter.mp h s)
  have k := tendsto_measure_iInter_atTop (μ := displ 0 x) (s := Ici)
    (fun _ => measurableSet_Ici.nullMeasurableSet)
    (fun _ _ => Ici_subset_Ici.mpr) ⟨0, measure_ne_top _ _⟩
  rw [e, measure_empty] at k
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_bot, ← tail, Measure.real]
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp k

lemma tail_bot (x : X) : Tendsto (cut x) atBot (𝓝 ⊤) := by
  have k := tendsto_measure_iUnion_atBot (μ := displ 0 x) (s := Ici)
    (fun _ _ => Ici_subset_Ici.mpr)
  rw [iUnion_Ici] at k
  have h : Tendsto (fun t => (displ 0 x).real (Ici t)) atBot (𝓝 ((displ 0 x).real univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp k
  simp only [tail, displ_mass] at h
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_top, obj_total, sub_self] using h.const_sub (rate X)

lemma bounded {L : Type*} [RankLat L] (f : ℝ → L) (ha : Antitone f)
    (hl : ∀ t, ContinuousWithinAt f (Iic t) t)
    (l u : ℝ) (h₁ : ∀ t ≤ l, f t = ⊤) (h₂ : ∀ t, u < t → f t = ⊥) :
    IsFil f := by
  refine ⟨ha, hl, ?_⟩
  have m : Measurable (tailLen f) :=
    (len_mono.comp_antitone ha).measurable.sub
      (.ite measurableSet_Iic measurable_const measurable_const)
  let s := Ioc (min 0 l) (max 0 u)
  have i : Integrable (s.indicator (fun t => (1 + |t|) * total L)) :=
    Continuous.integrableOn_Ioc (by fun_prop) |>.integrable_indicator measurableSet_Ioc
  apply i.mono' (by fun_prop)
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 1 + |t| by positivity)]
  by_cases lo : t ≤ min 0 l
  · rw [indicator_of_notMem (show t ∉ s from fun h => lo.not_gt h.1),
      tailLen, h₁ _ (le_min_iff.mp lo).2, len_top, ite_eq_left (le_min_iff.mp lo).1]
    simp
  by_cases hi : max 0 u < t
  · rw [indicator_of_notMem (show t ∉ s from fun h => hi.not_ge h.2),
      tailLen, h₂ _ (max_lt_iff.mp hi).2, len_bot, ite_eq_right (max_lt_iff.mp hi).1.not_ge]
    simp
  rw [indicator_of_mem (show t ∈ s from ⟨not_le.mp lo, not_lt.mp hi⟩)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [tailLen, abs_le]
  split <;> constructor <;> linarith [len_nonneg (f t), len_le_total (f t)]

lemma theory : CutTheory X where
  isFil_bounded := bounded
  countable_cut := countable
  measurable_cut x := .of_countable_not_continuousAt (countable x)
  tendsto_cut_top := tail_top
  tendsto_cut_bot := tail_bot
  continuousAt_cut := joint
  cut_inf := meet
  cut_sup := join
  cut_clip x a b t := by
    rw [clip, join, meet, cut_anchor, cut_anchor]
    split_ifs <;> simp
  ind_inf := ind_meet
  ind_sup := ind_join
  len_ind := ind_len
  size_sq_ind := ind_size_sq
  pair_ind U V := by rw [(indicator U).pair_len (indicator V), ← ind_meet, ind_len]
  dist_sq_ind := dist_eq
  gap_ind := gap_eq
  continuous_ind := continuous
  isInd_ind := indicator
  ind_cut_one h := by rw [← agrees, h.break_one]
  total_obj := obj_total
  tail_displ := tail
  integrable_tail := tail_int
  integrable_gap_cut := gap_int
  integral_gap_cut := gap_value
  integrable_dist_cut x y := by
    simp only [dist_eq_d1, d1]
    exact (gap_int x y).add (gap_int y x)
  integral_dist_cut x y := by
    simp only [dist_eq_d1, d1]
    rw [integral_add (gap_int ..) (gap_int ..), gap_value, gap_value]
  tendsto_clip_cut x t := by rw [← agrees]; exact tendsto_ramp x t

end CutProof

lemma cutAPI : CutAPI where
  cuts _ _ := CutProof.theory

end Conjectures.Bsd.ShaAvTensorV1.AR
end
end
end

section

section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

variable {α ι : Type*} [SemilatticeSup α] [Zero α]

def ws (s : Finset ι) (f : ι → α) : α :=
  s.fold (· ⊔ ·) 0 f

lemma ws_empty (f : ι → α) : ws ∅ f = 0 :=
  Finset.fold_empty

lemma ws_insert [DecidableEq ι] {s : Finset ι} {i : ι} (h : i ∉ s) (f : ι → α) :
    ws (insert i s) f = f i ⊔ ws s f :=
  Finset.fold_insert h

lemma ws_le {s : Finset ι} {f : ι → α} {a : α} :
    ws s f ≤ a ↔ 0 ≤ a ∧ ∀ i ∈ s, f i ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ws]
  | @insert i s h ih =>
    rw [ws_insert h, sup_le_iff, ih, Finset.forall_mem_insert]
    exact and_left_comm

lemma ws_nonneg (s : Finset ι) (f : ι → α) : 0 ≤ ws s f :=
  (ws_le.mp (le_refl (ws s f))).1

lemma le_ws (f : ι → α) {s : Finset ι} {i : ι} (hi : i ∈ s) : f i ≤ ws s f :=
  (ws_le.mp (le_refl (ws s f))).2 i hi

end Conjectures.Bsd.ShaAvTensorV1.AR
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

variable {L α : Type*}

namespace Val
variable [Lattice L] (v : Val L)

lemma gap_add_source (x y z : L) : v.gap (x ⊔ y) z ≤ v.gap x z + v.gap y z := by
  simpa only [sup_idem] using v.gap_sup_le x y z z

lemma gap_add_target (x y z : L) : v.gap x (y ⊓ z) ≤ v.gap x y + v.gap x z := by
  simpa only [inf_idem] using v.gap_inf_le x x y z

lemma gap_sup_sum [OrderBot L] (s : Finset α) (x : α → L) (z : L) :
    v.gap (s.sup x) z ≤ ∑ i ∈ s, v.gap (x i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.gap_of_le bot_le]
  | insert i s h ih =>
    rw [Finset.sup_insert, Finset.sum_insert h]
    exact (v.gap_add_source ..).trans (add_le_add le_rfl ih)

lemma gap_ws_sum [Zero L] (s : Finset α) (x : α → L) {z : L} (hz : 0 ≤ z) :
    v.gap (ws s x) z ≤ ∑ i ∈ s, v.gap (x i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ws, v.gap_of_le hz]
  | insert i s h ih =>
    rw [ws_insert h, Finset.sum_insert h]
    exact (v.gap_add_source ..).trans (add_le_add le_rfl ih)

end Val

section
variable [ValLat L]

lemma gap_add_source (x y z : L) : gap (x ⊔ y) z ≤ gap x z + gap y z :=
  (lenVal L).gap_add_source ..

lemma gap_add_target (x y z : L) : gap x (y ⊓ z) ≤ gap x y + gap x z :=
  (lenVal L).gap_add_target ..

lemma gap_sup_sum [OrderBot L] (s : Finset α) (x : α → L) (z : L) :
    gap (s.sup x) z ≤ ∑ i ∈ s, gap (x i) z :=
  (lenVal L).gap_sup_sum ..

lemma gap_ws_sum [Zero L] (s : Finset α) (x : α → L) {z : L} (hz : 0 ≤ z) :
    gap (ws s x) z ≤ ∑ i ∈ s, gap (x i) z :=
  (lenVal L).gap_ws_sum s x hz

end

variable [RankLat L]

lemma gap_le_len (x y : L) : gap x y ≤ len x :=
  sub_le_self _ (len_nonneg _)

lemma len_add_sup (x y : L) : len (x ⊔ y) ≤ len x + len y := by
  rw [← len_val]
  exact le_add_of_nonneg_left (len_nonneg _)

lemma len_sum (s : Finset α) (x : α → L) :
    len (s.sup x) ≤ ∑ i ∈ s, len (x i) := by
  simpa [gap_eq, len_bot] using gap_sup_sum s x ⊥

def redundancy (s : Finset α) (x : α → L) :=
  (∑ i ∈ s, len (x i)) - len (s.sup x)

lemma redundancy_nonneg (s : Finset α) (x : α → L) : 0 ≤ redundancy s x :=
  sub_nonneg.mpr (len_sum ..)

lemma len_sum_eq (s : Finset α) (x : α → L) :
    len (s.sup x) = (∑ i ∈ s, len (x i)) - redundancy s x :=
  (sub_sub_cancel _ _).symm

variable {s t : Finset α} {x y : α → L}

lemma redundancy_union [DecidableEq α] (h : Disjoint s t) (x : α → L) :
    redundancy (s ∪ t) x = redundancy s x + redundancy t x + len (s.sup x ⊓ t.sup x) := by
  unfold redundancy
  rw [Finset.sum_union h, Finset.sup_union]
  linarith [len_val (s.sup x) (t.sup x)]

lemma redundancy_insert [DecidableEq α] {i} (h : i ∉ s) (x : α → L) :
    redundancy (insert i s) x = redundancy s x + len (x i ⊓ s.sup x) := by
  unfold redundancy
  rw [Finset.sum_insert h, Finset.sup_insert]
  linarith [len_val (x i) (s.sup x)]

lemma redundancy_subset (h : s ⊆ t) (x : α → L) :
    redundancy s x ≤ redundancy t x := by
  classical
  rw [← Finset.union_sdiff_of_subset h, redundancy_union Finset.disjoint_sdiff]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (redundancy_nonneg ..)) (len_nonneg _)

lemma redundancy_mono (h : ∀ i ∈ s, x i ≤ y i) : redundancy s x ≤ redundancy s y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [redundancy]
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [redundancy_insert hi, redundancy_insert hi]
    exact add_le_add (ih h.2)
      (len_mono (inf_le_inf h.1 (Finset.sup_mono_fun h.2)))

def Nominal (s : Finset α) (x : α → L) (w : α → ℝ) (e : ℝ) : Prop :=
  (∑ i ∈ s, |len (x i) - w i|) + redundancy s x ≤ e

namespace Nominal

variable {w : α → ℝ} {e : ℝ} (h : Nominal s x w e)
include h

lemma mono {e' : ℝ} (he : e ≤ e') : Nominal s x w e' := le_trans h he

lemma error : (∑ i ∈ s, |len (x i) - w i|) ≤ e :=
  le_trans (le_add_of_nonneg_right (redundancy_nonneg ..)) h

lemma direct : redundancy s x ≤ e := by
  unfold Nominal at h
  refine le_trans (le_add_of_nonneg_left ?_) h
  exact Finset.sum_nonneg (fun i _ => abs_nonneg _)

lemma subset (ht : t ⊆ s) : Nominal t x w e :=
  le_trans (add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => abs_nonneg _))
    (redundancy_subset ht x)) h

lemma sum_len : |(∑ i ∈ s, len (x i)) - ∑ i ∈ s, w i| ≤ e := by
  rw [← Finset.sum_sub_distrib]
  exact le_trans (Finset.abs_sum_le_sum_abs ..) h.error

lemma span : |len (s.sup x) - ∑ i ∈ s, w i| ≤ e := by
  rw [len_sum_eq, sub_right_comm, ← Finset.sum_sub_distrib]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_of_nonneg (redundancy_nonneg ..)]
  exact le_trans (add_le_add (Finset.abs_sum_le_sum_abs ..) le_rfl) h

end Nominal

lemma Nominal.inf_univ [Fintype α] {w : α → ℝ} {e : ℝ} (h : Nominal Finset.univ x w e)
    (hd : Disjoint s t) :
    len (s.sup x ⊓ t.sup x) ≤ e := by
  classical
  have g := (h.subset (Finset.subset_univ (s ∪ t))).direct
  rw [redundancy_union hd] at g
  exact le_trans (le_add_of_nonneg_left
    (add_nonneg (redundancy_nonneg ..) (redundancy_nonneg ..))) g

end Conjectures.Bsd.ShaAvTensorV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR.WT

open WithTop Filter
open scoped Topology

variable {x y : WithTop ℝ} {r a b : ℝ}

lemma exists_lower (x : WithTop ℝ) : ∃ a : ℝ, (a : WithTop ℝ) < x := by
  obtain ⟨c, hc⟩ := exists_lt x
  lift c to ℝ using hc.ne_top
  exact ⟨_, hc⟩

lemma between (h : x < y) : ∃ a : ℝ, x < a ∧ (a : WithTop ℝ) < y := by
  obtain ⟨c, hc, hy⟩ := exists_between h
  lift c to ℝ using hy.ne_top
  exact ⟨_, hc, hy⟩

lemma lower (h : ∀ a : ℝ, (a : WithTop ℝ) < x → (a : WithTop ℝ) ≤ y) : x ≤ y := by
  by_contra! bad
  obtain ⟨a, hy, hx⟩ := between bad
  exact hy.not_ge (h a hx)

lemma upper (h : ∀ a : ℝ, y < (a : WithTop ℝ) → x ≤ a) : x ≤ y := by
  by_contra! bad
  obtain ⟨a, hy, hx⟩ := between bad
  exact hx.not_ge (h a hy)

lemma add_cancel (x : WithTop ℝ) (a : ℝ) : x + a + ↑(-a : ℝ) = x := by
  rw [add_assoc, ← coe_add, add_neg_cancel, coe_zero, add_zero]

lemma add_cancel' (x : WithTop ℝ) (a : ℝ) : x + ↑(-a : ℝ) + a = x := by
  rw [add_assoc, ← coe_add, neg_add_cancel, coe_zero, add_zero]

def translate (a : ℝ) : WithTop ℝ ≃o WithTop ℝ where
  toFun x := x + a
  invFun x := x + ↑(-a : ℝ)
  left_inv x := add_cancel x a
  right_inv x := add_cancel' x a
  map_rel_iff' := WithTop.add_le_add_iff_right coe_ne_top

lemma slide_le : x + a ≤ y ↔ x ≤ y + ↑(-a : ℝ) :=
  (translate a).le_symm_apply.symm

lemma le_slide : x ≤ y + a ↔ x + ↑(-a : ℝ) ≤ y :=
  (translate a).symm_apply_le.symm

lemma slide_lt : x + a < y ↔ x < y + ↑(-a : ℝ) :=
  (translate a).lt_symm_apply.symm

lemma lt_slide : x < y + a ↔ x + ↑(-a : ℝ) < y :=
  (translate a).symm_apply_lt.symm

lemma lower_add {z : WithTop ℝ} (h : ∀ a b : ℝ, (a : WithTop ℝ) < x →
    (b : WithTop ℝ) < y → ↑(a + b : ℝ) ≤ z) : x + y ≤ z := by
  have h' (a : ℝ) (ha : (a : WithTop ℝ) < x) : y + a ≤ z := slide_le.mpr (lower fun b hb =>
    slide_le.mp (by rw [add_comm, ← coe_add]; exact h a b ha hb))
  cases y with
  | top =>
    obtain ⟨a, ha⟩ := exists_lower x
    simpa using h' a ha
  | coe y =>
    exact slide_le.mpr (lower fun a ha => slide_le.mp (by rw [add_comm]; exact h' a ha))

lemma split {z : WithTop ℝ} (h : z < x + y) :
    ∃ a b : ℝ, (a : WithTop ℝ) < x ∧ (b : WithTop ℝ) < y ∧ z < ↑(a + b : ℝ) := by
  by_contra! bad
  exact h.not_ge (lower_add bad)

section
variable {α : Type*} {l : Filter α} {f g : α → WithTop ℝ}

lemma tendsto_wt {f : α → ℝ} (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => (f i : WithTop ℝ)) l (𝓝 a) :=
  (WithTop.continuous_coe.tendsto a).comp hf

lemma lift_tendsto (hf : Tendsto f l (𝓝 a)) :
    ∃ F : α → ℝ, Tendsto F l (𝓝 a) ∧ (fun i => (F i : WithTop ℝ)) =ᶠ[l] f :=
  ⟨_, (tendsto_untopD 0 coe_ne_top).comp hf, by
    filter_upwards [hf.eventually_lt_const (coe_lt_top _)] with i hi
    change ↑(untopD 0 (f i)) = f i
    generalize f i = z at *
    lift z to ℝ using hi.ne
    rfl⟩

lemma tendsto_add (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => f i + g i) l (𝓝 (x + y)) := by
  rcases eq_or_ne (x + y) ⊤ with h | h
  · rw [h, tendsto_nhds_top_iff]
    intro r
    obtain ⟨a, b, ha, hb, hr⟩ := split (show (r : WithTop ℝ) < x + y by rw [h]; exact coe_lt_top _)
    filter_upwards [hf.eventually_const_lt ha, hg.eventually_const_lt hb] with i hi hj
    exact hr.trans_le (add_le_add hi.le hj.le)
  lift x to ℝ using (WithTop.add_ne_top.mp h).1
  lift y to ℝ using (WithTop.add_ne_top.mp h).2
  obtain ⟨F, hF, eF⟩ := lift_tendsto hf
  obtain ⟨G, hG, eG⟩ := lift_tendsto hg
  exact (tendsto_wt (hF.add hG)).congr' (eF.add eG)
end

instance : ContinuousAdd (WithTop ℝ) where
  continuous_add := continuous_iff_continuousAt.mpr fun _ =>
    WT.tendsto_add continuousAt_fst continuousAt_snd

lemma mul_add (c : ℝ) (x y : WithTop ℝ) :
    ↑c * (x + y) = ↑c * x + ↑c * y := by
  rcases eq_or_ne (c : WithTop ℝ) 0 with h | h
  · simp [h]
  cases x <;> cases y
  · simp [WithTop.mul_top h]
  · simp [WithTop.mul_top h]
  · simp [WithTop.mul_top h]
  · rw [← coe_add, ← coe_mul, left_distrib, coe_add, coe_mul, coe_mul]

def scaleHom (c : ℝ) : WithTop ℝ →+ WithTop ℝ where
  toFun x := ↑c * x
  map_zero' := mul_zero _
  map_add' := mul_add c

lemma mul_sum {ι : Type*} (c : ℝ) (s : Finset ι) (f : ι → WithTop ℝ) :
    ↑c * ∑ i ∈ s, f i = ∑ i ∈ s, ↑c * f i :=
  map_sum (scaleHom c) f s

lemma mul_strict (h : 0 < r) : StrictMono (fun x : WithTop ℝ => ↑r * x) :=
  WithTop.mul_right_strictMono (coe_pos.mpr h) coe_ne_top

lemma mul_le (h : 0 ≤ r) (hxy : x ≤ y) : ↑r * x ≤ ↑r * y := by
  rcases h.eq_or_lt with h | h
  · simp [← h]
  · exact (mul_strict h).monotone hxy

lemma mul_nonneg (h : 0 ≤ r) (hx : 0 ≤ x) : 0 ≤ ↑r * x :=
  (mul_zero (r : WithTop ℝ)).symm.le.trans (mul_le h hx)

lemma mul_le_iff (h : 0 < r) : ↑r * x ≤ ↑r * y ↔ x ≤ y := (mul_strict h).le_iff_le

lemma inv_mul_cancel (h : r ≠ 0) (x : WithTop ℝ) : ↑(r⁻¹ : ℝ) * (↑r * x) = x := by
  rw [← mul_assoc, ← coe_mul, inv_mul_cancel₀ h, coe_one, one_mul]

lemma mul_inv_cancel (h : r ≠ 0) (x : WithTop ℝ) : ↑r * (↑(r⁻¹ : ℝ) * x) = x := by
  rw [← mul_assoc, ← coe_mul, mul_inv_cancel₀ h, coe_one, one_mul]

def scale (r : ℝ) (h : 0 < r) : WithTop ℝ ≃o WithTop ℝ where
  toFun x := ↑r * x
  invFun y := ((r⁻¹ : ℝ) : WithTop ℝ) * y
  left_inv := inv_mul_cancel h.ne'
  right_inv := mul_inv_cancel h.ne'
  map_rel_iff' := mul_le_iff h

lemma continuous_scale (h : 0 ≤ r) : Continuous (fun x : WithTop ℝ => ↑r * x) := by
  rcases h.eq_or_lt with h | h
  · simpa [← h] using (continuous_const (y := (0 : WithTop ℝ)))
  · exact (scale _ h).continuous

lemma lowerSemicontinuous_wtMul {X : Type*} [TopologicalSpace X]
    {f : X → WithTop ℝ} (hf : LowerSemicontinuous f) (h : 0 ≤ r) :
    LowerSemicontinuous (fun x => ↑r * f x) :=
  (continuous_scale h).comp_lowerSemicontinuous hf (fun _ _ => mul_le h)

lemma tendsto_wtMul {X : Type*} {l : Filter X}
    {f : X → WithTop ℝ} (hf : Tendsto f l (𝓝 x)) (h : 0 ≤ r) :
    Tendsto (fun i => ↑r * f i) l (𝓝 (↑r * x)) :=
  ((continuous_scale h).tendsto _).comp hf

lemma mul_le_right (hx : 0 ≤ x) (ha : 0 ≤ a) (h : a ≤ b) : ↑a * x ≤ ↑b * x := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  cases x with
  | top => rw [WithTop.mul_top (coe_pos.mpr (ha.trans_lt h)).ne']; exact le_top
  | coe x =>
    rw [← coe_mul, ← coe_mul, coe_le_coe]
    exact mul_le_mul_of_nonneg_right h.le (coe_nonneg.mp hx)

lemma add_mul (ha : 0 ≤ a) (hb : 0 ≤ b) (x : WithTop ℝ) :
    ↑(a + b : ℝ) * x = ↑a * x + ↑b * x := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  cases x with
  | top =>
    rw [WithTop.mul_top (coe_pos.mpr (add_pos_of_pos_of_nonneg h hb)).ne',
      WithTop.mul_top (coe_pos.mpr h).ne', WithTop.top_add]
  | coe x => rw [← coe_mul, right_distrib, coe_add, coe_mul, coe_mul]

lemma cast_nat_mul (n : ℕ) (x : WithTop ℝ) : ↑(n : ℝ) * x = n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, WT.add_mul (by positivity) zero_le_one, ih,
      coe_one, one_mul, succ_nsmul]

end Conjectures.Bsd.ShaAvTensorV1.AR.WT
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open Filter
open scoped Topology unitInterval

variable {X : Type*} [Cat X] {f g : X → WithTop ℝ}

lemma GeoConvex.bound (hf : GeoConvex f) {x y : X} {a b : ℝ}
    (hx : f x ≤ a) (hy : f y ≤ b) (t : I) :
    f (chord x y t) ≤ ↑((1 - (t : ℝ)) * a + t * b : ℝ) := by
  rw [WithTop.coe_add, WithTop.coe_mul, WithTop.coe_mul]
  exact (hf x y t).trans (add_le_add (WT.mul_le (sub_nonneg.mpr t.property.2) hx)
    (WT.mul_le t.property.1 hy))

lemma GeoConvex.of_bound
    (h : ∀ {x y : X} {a b : ℝ}, f x ≤ a → f y ≤ b → ∀ t : I,
      f (chord x y t) ≤ ↑((1 - (t : ℝ)) * a + t * b : ℝ)) :
    GeoConvex f := by
  intro x y t
  rcases eq_or_ne t 0 with rfl | ht
  · simp [chord_zero]
  rcases eq_or_ne t 1 with rfl | hs
  · simp [chord_one]
  cases hx : f x with
  | top =>
    rw [WithTop.mul_top (show (↑(1 - (t : ℝ) : ℝ) : WithTop ℝ) ≠ 0 by
      intro e
      exact hs (Subtype.ext (sub_eq_zero.mp (WithTop.coe_inj.mp e)).symm)), WithTop.top_add]
    exact le_top
  | coe a =>
    cases hy : f y with
    | top =>
      rw [WithTop.mul_top (by simpa using ht), WithTop.add_top]
      exact le_top
    | coe b =>
      rw [← WithTop.coe_mul, ← WithTop.coe_mul, ← WithTop.coe_add]
      exact h hx.le hy.le t

lemma geoConvex_coe {f : X → ℝ} : GeoConvex (fun x => ↑(f x)) ↔
    ∀ x y (t : I), f (chord x y t) ≤ (1 - (t : ℝ)) * f x + t * f y := by
  simp only [GeoConvex, ← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_le_coe]

lemma GeoConvex.level (hf : GeoConvex f) (a : WithTop ℝ) :
    Geoconvex {x | f x ≤ a} := by
  intro x hx y hy t
  change f _ ≤ a
  cases a with
  | top => exact le_top
  | coe a =>
    exact (hf.bound hx hy t).trans (WithTop.coe_le_coe.mpr (by linarith))

lemma GeoConvex.add (hf : GeoConvex f) (hg : GeoConvex g) :
    GeoConvex (fun x => f x + g x) := by
  intro x y t
  rw [WT.mul_add, WT.mul_add, add_add_add_comm]
  exact add_le_add (hf ..) (hg ..)

lemma GeoConvex.mul (hf : GeoConvex f) {c : ℝ} (hc : 0 ≤ c) :
    GeoConvex (fun x => ↑c * f x) := by
  intro x y t
  apply (WT.mul_le hc (hf x y t)).trans
  rw [WT.mul_add, mul_left_comm, mul_left_comm _ _ (f y)]

def StrongCost (f : X → WithTop ℝ) : Prop :=
  ∀ ⦃x y : X⦄ ⦃a b : ℝ⦄, f x ≤ a → f y ≤ b → ∀ t : I,
    f (chord x y t) ≤ ↑((1 - (t : ℝ)) * a + t * b - (1 - (t : ℝ)) * t * dist x y ^ 2 / 2 : ℝ)

lemma GeoConvex.strong_add_dist (hf : GeoConvex f) (z : X) :
    StrongCost (fun x => f x + ↑(dist x z ^ 2 / 2 : ℝ)) := by
  intro x y a b hx hy t
  rw [WT.slide_le, ← WithTop.coe_add] at hx hy ⊢
  apply (hf.bound hx hy t).trans
  rw [WithTop.coe_le_coe, dist_comm x z, dist_comm y z, dist_comm _ z]
  linarith [cn x y t z]

lemma GeoConvex.strong_objective (hf : GeoConvex f) : StrongCost (objective f) :=
  hf.strong_add_dist 0

lemma lsc_objective (hf : LowerSemicontinuous f) : LowerSemicontinuous (objective f) :=
  hf.add (WithTop.continuous_coe.comp (continuous_size.pow 2 |>.div_const 2)).lowerSemicontinuous

namespace StrongCost

lemma quad (hf : StrongCost f) {x : X} (hx : ∀ y, f x ≤ f y) (y : X) :
    f x + ↑(dist x y ^ 2 / 2 : ℝ) ≤ f y := by
  cases hb : f y with
  | top => exact le_top
  | coe b =>
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (((hx y).trans_eq hb).trans_lt
      (WithTop.coe_lt_top _)).ne
    rw [← ha, ← WithTop.coe_add, WithTop.coe_le_coe]
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have g : Tendsto (fun t : ℝ => a + (1 - t) * (dist x y ^ 2 / 2))
        (𝓝[>] 0) (𝓝 (a + dist x y ^ 2 / 2)) := by
      simpa using (((h.const_sub 1).mul_const (dist x y ^ 2 / 2)).const_add a)
    apply le_of_tendsto g
    filter_upwards [self_mem_nhdsWithin, h.eventually_lt_const zero_lt_one] with t ht ht'
    change 0 < t at ht
    have w := WithTop.coe_le_coe.mp ((ha.le.trans (hx _)).trans
      (hf ha.ge hb.le ⟨t, ht.le, ht'.le⟩))
    dsimp at w
    rw [← mul_le_mul_iff_right₀ ht]
    linarith

lemma unique (hf : StrongCost f) {x y : X} (hx : ∀ z, f x ≤ f z)
    (hy : f y ≤ f x) (hx' : f x ≠ ⊤) : x = y := by
  have h : (↑(dist x y ^ 2 / 2 : ℝ) : WithTop ℝ) ≤ 0 :=
    (WithTop.add_le_add_iff_left hx').mp (by rw [add_zero]; exact (hf.quad hx y).trans hy)
  have g := WithTop.coe_le_coe.mp (show _ ≤ (↑(0 : ℝ) : WithTop ℝ) from h)
  exact dist_le_zero.mp (by nlinarith)

lemma bounded (hf : StrongCost f) (hl : LowerSemicontinuous f) {x : X} {a : ℝ}
    (ha : f x = a) :
    ∃ c : ℝ, ∀ y, (c : WithTop ℝ) ≤ f y := by
  have h₀ : (↑(a - 1 : ℝ) : WithTop ℝ) < f x := ha.ge.trans_lt' (WithTop.coe_lt_coe.mpr
    (by linarith))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (hl x _ h₀)
  let k := r⁻¹
  have hk : 0 < k := inv_pos.mpr hr
  refine ⟨a - 2 - k ^ 2, fun y => ?_⟩
  cases hb : f y with
  | top => exact le_top
  | coe b =>
    let t := (2 + k * dist x y)⁻¹
    have hd := mul_nonneg hk.le (dist_nonneg (x := x) (y := y))
    have hp : 0 < 2 + k * dist x y := by linarith
    have ht : 0 < t := inv_pos.mpr hp
    have he : t * (2 + k * dist x y) = 1 := inv_mul_cancel₀ hp.ne'
    have ht' : t ≤ 1 / 2 := by nlinarith
    let u : I := ⟨t, ht.le, by linarith⟩
    have hm : dist (chord x y u) x < r := by
      rw [dist_chord_left, ← mul_lt_mul_iff_right₀ hk,
        show k * r = 1 from inv_mul_cancel₀ hr.ne']
      change k * (t * _) < _
      linarith
    have w := WithTop.coe_le_coe.mp ((h hm).le.trans (hf ha.le hb.le u))
    change a - 1 ≤ (1 - t) * a + t * b - (1 - t) * t * dist x y ^ 2 / 2 at w
    rw [WithTop.coe_le_coe, ← mul_le_mul_iff_right₀ ht]
    linarith [mul_le_mul_of_nonneg_right ht' (mul_nonneg ht.le (sq_nonneg (dist x y))),
      mul_nonneg ht.le (sq_nonneg (k - dist x y / 2))]

lemma exists_min (hf : StrongCost f) (hl : LowerSemicontinuous f) :
    ∃ x, ∀ y, f x ≤ f y := by
  let S := {a : ℝ | ∃ x, f x ≤ a}
  by_cases h : ∃ x, f x ≠ ⊤
  · obtain ⟨x, hx⟩ := h
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hx
    obtain ⟨c, hc⟩ := hf.bounded hl ha.symm
    have hb : BddBelow S := ⟨c, by
      rintro _ ⟨y, hy⟩
      exact WithTop.coe_le_coe.mp ((hc y).trans hy)⟩
    obtain ⟨u, _, hu, hu'⟩ := exists_seq_tendsto_sInf (S := S) ⟨a, x, ha.ge⟩ hb
    change ∀ n, ∃ x, f x ≤ ↑(u n) at hu'
    choose z hz using hu'
    have hc : CauchySeq z := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hu.eventually_lt_const (lt_add_of_pos_right (sInf S)
          (show 0 < ε ^ 2 / 8 by positivity)))
      refine ⟨N, fun i hi j hj => ?_⟩
      have w := csInf_le hb (show _ ∈ S from ⟨_, hf (hz i) (hz j) halfTime⟩)
      rw [coe_halfTime] at w
      exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith [hN i hi, hN j hj])
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
    have he : f p ≤ ↑(sInf S) := hl.isClosed_epigraph.mem_of_tendsto
      (hp.prodMk_nhds (WT.tendsto_wt hu)) (.of_forall hz)
    exact ⟨p, fun y => WT.upper fun b hy =>
      he.trans (WithTop.coe_le_coe.mpr (csInf_le hb ⟨y, hy.le⟩))⟩
  · push Not at h
    exact ⟨0, fun y => by rw [h y]; exact le_top⟩

end StrongCost

lemma GeoConvex.hn (hf : GeoConvex f) (hl : LowerSemicontinuous f) :
    IsHN f (hn f) := by
  have h : ∃ x, IsHN f x := hf.strong_objective.exists_min (lsc_objective hl)
  rw [AR.hn, dite_eq_left h]
  exact h.choose_spec

lemma IsHN.quad {p : X} (hp : IsHN f p) (hf : GeoConvex f) (x : X) :
    objective f p + ↑(dist p x ^ 2 / 2 : ℝ) ≤ objective f x :=
  hf.strong_objective.quad hp x

lemma IsHN.support_rel {p : X} (hp : IsHN f p) (hf : GeoConvex f) (x : X) :
    f p + ↑(size p ^ 2 - pair p x : ℝ) ≤ f x := by
  have h := hp.quad hf x
  rw [objective, objective, WT.le_slide, add_assoc, add_assoc, ← WithTop.coe_add,
    ← WithTop.coe_add, dist_sq_eq] at h
  convert h using 1
  congr 2
  ring

end Conjectures.Bsd.ShaAvTensorV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open Conjectures.Bsd.ShaAvTensorV1.CAT Filter
open scoped unitInterval Topology

lemma halfTime_induction (p : I → Prop) (closed : IsClosed {t | p t})
    (zero : p 0) (one : p 1)
    (half : ∀ a b, p a → p b → p (Set.Icc.convexComb a b halfTime))
    (t : I) : p t := by
  obtain ⟨a, ⟨pa, ha⟩, left⟩ :=
    (closed.inter (isClosed_Iic (a := t))).isCompact.exists_isGreatest
      ⟨0, zero, t.property.1⟩
  obtain ⟨b, ⟨pb, hb⟩, right⟩ :=
    (closed.inter (isClosed_Ici (a := t))).isCompact.exists_isLeast
      ⟨1, one, t.property.2⟩
  change a ≤ t at ha
  change t ≤ b at hb
  rcases ha.eq_or_lt with rfl | ha
  · exact pa
  have e : (a : ℝ) < b := ha.trans_le hb
  let m := Set.Icc.convexComb a b halfTime
  have em : (m : ℝ) = (1 - 1 / 2) * a + 1 / 2 * b := rfl
  rcases le_total m t with h | h
  · have : (m : ℝ) ≤ a := left (a := m) ⟨half a b pa pb, h⟩
    linarith
  · have : (b : ℝ) ≤ m := right (a := m) ⟨half a b pa pb, h⟩
    linarith

lemma GeoConvex.of_half {X : Type*} [Cat X] {f : X → WithTop ℝ}
    (lsc : LowerSemicontinuous f)
    (half : ∀ x y, let m := halfChord x y; f m + f m ≤ f x + f y) :
    GeoConvex f := by
  apply of_bound
  intro x y a b hx hy
  apply halfTime_induction
  · exact lsc.isClosed_epigraph.preimage
      (show Continuous (fun t : I => (chord x y t,
        (((1 - (t : ℝ)) * a + t * b : ℝ) : WithTop ℝ))) from
        Continuous.prodMk (continuous_chord continuous_const continuous_const continuous_id)
          (WithTop.continuous_coe.comp (by fun_prop)))
  · simpa [chord_zero] using hx
  · simpa [chord_one] using hy
  · intro s t hs ht
    rw [chord_convexComb]
    apply (WT.mul_le_iff (show 0 < (1 + 1 : ℝ) by norm_num)).mp
    rw [WT.add_mul zero_le_one zero_le_one, WithTop.coe_one, one_mul]
    refine ((half ..).trans (add_le_add hs ht)).trans ?_
    rw [← WithTop.coe_add, ← WithTop.coe_mul, WithTop.coe_le_coe,
      show (Set.Icc.convexComb s t halfTime : ℝ) = (1 - 1 / 2) * s + 1 / 2 * t from rfl]
    exact le_of_eq (by ring)

namespace Fold
section
variable {X : Type*} [ShiftLat X]

def step (r : ℝ) (p : X × X) :=
  let u := shift p.1 r
  let v := shift p.2 (-r)
  (u ⊓ v, u ⊔ v)

def run : List ℝ → X × X → X × X
  | [], p => p
  | r :: l, p => step r (run l p)

private def Width (p : X × X) (R : ℝ) : Prop :=
  p.1 ≤ p.2 ∧ p.2 ≤ shift p.1 R

private lemma halve {p : X × X} {R : ℝ} (hR : 0 ≤ R) (h : Width p R) :
    Width (step (R / 4) p) (R / 2) := by
  dsimp only [Width, step]
  refine ⟨inf_le_left.trans le_sup_left, ?_⟩
  rw [shift_inf]
  refine sup_le (le_inf (le_shift _ (by positivity)) ?_) (le_inf ?_ (le_shift _ (by positivity)))
  · rw [shift_shift]; exact shift_le_shift h.1 (by linarith)
  · refine (shift_le_shift h.2 le_rfl).trans ?_
    rw [shift_shift, shift_shift]
    exact shift_le_shift le_rfl (by linarith)

lemma thin [MetricSpace X] {x y : X} (hx : Capped x) (hy : Capped y)
    (bound : ∀ a b : X, ∀ r : ℝ, 0 ≤ r → a ≤ b → b ≤ shift a r →
      dist a b ≤ √(rate X) * r) :
    ∃ l : ℕ → List ℝ, Tendsto
      (fun n => dist (run (l n) (x, y)).1 (run (l n) (x, y)).2) atTop (𝓝 0) := by
  obtain ⟨a, ha, hx, hy⟩ := hx.common hy
  let R := a - (-a)
  have hR : 0 ≤ R := sub_nonneg.mpr (by linarith)
  have recu (n : ℕ) : ∃ l, Width (run l (x, y)) (R / 2 ^ n) := by
    induction n with
    | zero =>
      refine ⟨[0], ?_⟩
      simp only [run, step, shift_zero, neg_zero, pow_zero, div_one, Width]
      exact ⟨inf_le_sup, (hx.sup hy).le_shift (hx.inf hy)⟩
    | succ n ih =>
      obtain ⟨l, h⟩ := ih
      rw [pow_succ, ← div_div]
      exact ⟨_ :: l, halve (by positivity) h⟩
  choose l h using recu
  have t : Tendsto (fun n : ℕ => R / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have g := t.const_mul (√(rate X))
  rw [mul_zero] at g
  exact ⟨l, squeeze_zero (fun _ => dist_nonneg)
    (fun n => bound _ _ _ (by positivity) (h n).1 (h n).2) g⟩

end

variable {X : Type*} [WBT X]

lemma stable (l) (p q : X × X) :
    dist (run l p).1 (run l q).1 ^ 2 + dist (run l p).2 (run l q).2 ^ 2 ≤
    dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 := by
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => exact (dist_sq_sort ..).trans (by simpa [dist_shift] using ih)

lemma mid (l) (p : X × X) :
    halfChord (run l p).1 (run l p).2 = halfChord p.1 p.2 := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    dsimp only [run, step]
    rw [halfChord_sort, halfChord_eq, chord_shift, coe_halfTime,
      show (1 - 1 / 2) * r + 1 / 2 * (-r) = 0 by ring, shift_zero]
    exact ih

lemma limit {x y : X} (hx : Tight x) (hy : Tight y) :
    (halfChord x y, halfChord x y) ∈ closure (Set.range (fun l => run l (x, y))) := by
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨u, hu, dx⟩ := Metric.mem_closure_iff.mp hx (ε / 4) (by positivity)
  obtain ⟨v, hv, dy⟩ := Metric.mem_closure_iff.mp hy (ε / 4) (by positivity)
  obtain ⟨l₀, tl⟩ := thin hu hv (fun a b r hr h k =>
    (dist_mono_left h k).trans_eq (by rw [dist_comm, dist_to_shift, abs_of_nonneg hr]))
  obtain ⟨n, dl⟩ := (tl.eventually_lt_const he).exists
  let l := l₀ n
  change dist (run l (u, v)).1 (run l (u, v)).2 < ε at dl
  let p := run l (x, y)
  let q := run l (u, v)
  have e : dist p.1 q.1 + dist p.2 q.2 < ε := by
    apply lt_of_pow_lt_pow_left₀ 2 he.le
    have h : dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 < (ε / 4) ^ 2 + (ε / 4) ^ 2 :=
      (stable ..).trans_lt (add_lt_add (by gcongr) (by gcongr))
    linarith only [h, sq_nonneg ε, sq_nonneg (dist p.1 q.1 - dist p.2 q.2)]
  have d := dist_triangle4 p.1 q.1 q.2 p.2
  rw [dist_comm q.2 p.2] at d
  refine ⟨p, ⟨l, rfl⟩, ?_⟩
  rw [show halfChord x y = halfChord p.1 p.2 from (mid l (x, y)).symm, Prod.dist_eq]
  simp only [dist_halfChord_left, dist_halfChord_right, max_self]
  linarith only [e, d, (show dist q.1 q.2 < ε from dl)]

lemma cost {f : X → WithTop ℝ} (sub : Submod f)
    (move : ∀ x y r, f (shift x r) + f (shift y (-r)) = f x + f y)
    (l) (p : X × X) :
    f (run l p).1 + f (run l p).2 ≤ f p.1 + f p.2 := by
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => exact (sub ..).trans ((move ..).trans_le ih)

end Fold

theorem Submod.geoConvex {X : Type*} [BT X] {f : X → WithTop ℝ}
    (sub : Submod f) (lsc : LowerSemicontinuous f)
    (move : ∀ x y r, f (shift x r) + f (shift y (-r)) = f x + f y) :
    GeoConvex f := by
  have h : LowerSemicontinuous (fun p : X × X => f p.1 + f p.2) :=
    (lsc.comp continuous_fst).add (lsc.comp continuous_snd)
  apply GeoConvex.of_half lsc
  intro x y
  refine closure_minimal ?_ (h.isClosed_preimage (f x + f y))
    (Fold.limit (bt_tight x) (bt_tight y))
  rintro _ ⟨l, rfl⟩
  exact Fold.cost sub move l (x, y)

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

structure Panel {L : Type*} [RankLat L] (D : Set L) : Prop extends Patch D where
  closed : IsClosed D

lemma Patch.panel_closure {L : Type*} [RankLat L] {D : Set L}
    (h : Patch D) : Panel (closure D) where
  bot_mem := subset_closure h.bot_mem
  top_mem := subset_closure h.top_mem
  inf_mem {x y} hx hy := by
    have q : (x, y) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
    exact Set.MapsTo.closure (s := D ×ˢ D) (t := D) (fun p hp => h.inf_mem hp.1 hp.2)
      (continuous_fst.inf continuous_snd) q
  sup_mem {x y} hx hy := by
    have q : (x, y) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
    exact Set.MapsTo.closure (s := D ×ˢ D) (t := D) (fun p hp => h.sup_mem hp.1 hp.2)
      (continuous_fst.sup continuous_snd) q
  distrib {x y z} hx hy hz := by
    have q : (x, y, z) ∈ closure (D ×ˢ D ×ˢ D) := by
      rw [closure_prod_eq, closure_prod_eq]; exact ⟨hx, hy, hz⟩
    have hc : IsClosed {p : L × L × L | p.1 ⊓ (p.2.1 ⊔ p.2.2) =
        p.1 ⊓ p.2.1 ⊔ p.1 ⊓ p.2.2} := isClosed_eq (by fun_prop) (by fun_prop)
    exact closure_minimal (fun (p : L × L × L) (hp : p ∈ D ×ˢ D ×ˢ D) => h.distrib hp.1 hp.2.1 hp.2.2) hc q
  closed := isClosed_closure

variable {X : Type*} [Flags X] [CutTheory X]

lemma MaxFlat.panel {S : Set X} (h : MaxFlat S) : Panel {U | ind U ∈ S} :=
  ⟨h.patch, h.closed.preimage continuous_ind⟩

lemma closed_supported {D : Set (Obj X)} (hd : IsClosed D) : IsClosed (supported D) := by
  apply isClosed_of_closure_subset
  intro x hx t
  have hf : ∃ᶠ u in 𝓝[≤] t, ContinuousAt (cut x) u := by
    intro k
    obtain ⟨l, hl, hs⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp k
    have e := ((countable_cut x).mono hs).measure_zero volume
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero, sub_nonpos] at e
    exact (not_le.mpr hl) e
  refine hd.mem_of_frequently_of_tendsto (hf.mono fun u hu => ?_) ((isFil_cut x).left t)
  exact hd.mem_of_frequently_of_tendsto
    ((mem_closure_iff_frequently.mp hx).mono fun y hy => hy u)
    ((continuousAt_cut hu).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds))

namespace Panel
variable {D : Set (Obj X)} (d : Panel D) {x y : X}
include d

lemma ind_supported {U} (h : U ∈ D) : ind U ∈ supported D := by
  intro t
  rw [cut_ind]
  split_ifs
  · exact d.top_mem
  · exact h
  · exact d.bot_mem

lemma ind_mem_iff {U} : ind U ∈ supported D ↔ U ∈ D :=
  ⟨fun h => by simpa [cut_ind, not_le_of_gt (show (0 : ℝ) < 1 from zero_lt_one)] using h 1,
    d.ind_supported⟩

lemma zero_supported : (0 : X) ∈ supported D := by
  rw [← ind_bot]
  exact d.ind_supported d.bot_mem

lemma shift_supported (hx : x ∈ supported D) (s) : shift x s ∈ supported D :=
  fun _ => by rw [cut_shift]; exact hx _

lemma dil_supported (hx : x ∈ supported D) (s) : dil s x ∈ supported D := by
  rcases le_or_gt s 0 with h | h
  · rw [dil_nonpos h]; exact d.zero_supported
  exact fun _ => by rw [cut_dil h]; exact hx _

lemma inf_supported (hx : x ∈ supported D) (hy : y ∈ supported D) :
    x ⊓ y ∈ supported D :=
  fun _ => by rw [cut_inf]; exact d.inf_mem (hx _) (hy _)

lemma sup_supported (hx : x ∈ supported D) (hy : y ∈ supported D) :
    x ⊔ y ∈ supported D :=
  fun _ => by rw [cut_sup]; exact d.sup_mem (hx _) (hy _)

lemma cadd_supported (hx : x ∈ supported D) (hy : y ∈ supported D) :
    cadd x y ∈ supported D := by
  refine d.dil_supported (x := halfChord x y) ?_ 2
  have c := closed_supported d.closed
  refine (closure_minimal ?_ (c.prod c) (Fold.limit (bt_tight x) (bt_tight y))).1
  rintro _ ⟨l, rfl⟩
  induction l with
  | nil => exact ⟨hx, hy⟩
  | cons r l ih =>
    have p := d.shift_supported ih.1 r
    have q := d.shift_supported ih.2 (-r)
    exact ⟨d.inf_supported p q, d.sup_supported p q⟩

end Conjectures.Bsd.ShaAvTensorV1.AR.Panel
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [Flags X]

structure Tiles (D : Set (Obj X)) (μ : Measure (X → ℝ)) (c : ℝ) : Prop extends Panel D where
  finite : IsFiniteMeasure μ
  nonneg : 0 ≤ c
  mass {U} : U ∈ D → μ.real (seen U) = c * len U
  seen_cut {x} : x ∈ supported D → ∀ t, seen (cut x t) =ᵐ[μ] {ω | t ≤ ω x}
  seen_bot : seen (⊥ : Obj X) =ᵐ[μ] (∅ : Set _)
  seen_top : seen (⊤ : Obj X) =ᵐ[μ] univ
  seen_inf {U V} : U ∈ D → V ∈ D → seen (U ⊓ V) =ᵐ[μ] (seen U ∩ seen V : Set _)
  seen_sup {U V} : U ∈ D → V ∈ D → seen (U ⊔ V) =ᵐ[μ] (seen U ∪ seen V : Set _)

namespace Stone

def high (w : World (Obj X)) (x : X) : EReal :=
  ⨆ t : ℝ, ⨆ (_ : w ∈ holds (cut x t)), (t : EReal)

def score (w : World (Obj X)) (x : X) : ℝ := (high w x).toReal

lemma measurable_high (x : X) : Measurable (fun w => high w x) := by
  apply measurable_of_Ioi
  intro t
  refine IsOpen.measurableSet ?_
  simp only [preimage, mem_Ioi, high, lt_iSup_iff, exists_prop, Set.ofPred_exists]
  exact isOpen_iUnion fun _ => (clopen _).2.inter isOpen_const

lemma measurable_score : Measurable (score (X := X)) :=
  Measurable.of_eval fun x => (measurable_high x).ereal_toReal

lemma le_high {x : X} {t} {w} (hw : w ∈ holds (cut x t)) : (t : EReal) ≤ high w x :=
  le_iSup₂_of_le t hw le_rfl

lemma of_lt_high {x : X} {t : ℝ} {w} (hw : (t : EReal) < high w x) :
    w ∈ holds (cut x t) := by
  simp only [high, lt_iSup_iff] at hw
  obtain ⟨s, h, hs⟩ := hw
  exact mono_holds ((isFil_cut x).anti (EReal.coe_lt_coe_iff.mp hs).le) h

variable {D : Set (Obj X)} {ν : Measure (World (Obj X))} {c : ℝ} (h : Model D ν c) {x : X}
include h

lemma Model.tail (hx : x ∈ supported D) (t : ℝ) :
    holds (cut x t) =ᵐ[ν] {w | (t : EReal) ≤ high w x} := by
  have := h.finite
  refine ae_eq_of_subset_of_measure_ge (fun _ => le_high) ?_
    (meas _).nullMeasurableSet (measure_ne_top ν _)
  rw [← ofReal_measureReal, ← ofReal_measureReal (s := holds _), h.seen (hx t)]
  apply ENNReal.ofReal_le_ofReal
  apply ge_of_tendsto ((continuous_len.tendsto _).comp
    ((isFil_cut x).left t |>.mono Iio_subset_Iic_self) |>.const_mul c)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Function.comp_apply, ← h.seen (hx s)]
  exact measureReal_mono fun w hw => of_lt_high ((EReal.coe_lt_coe_iff.mpr hs).trans_le hw)

variable [CutTheory X]

lemma Model.ae_lt_top (hx : x ∈ supported D) : ∀ᵐ w ∂ν, high w x ≠ ⊤ := by
  have := h.finite
  rw [ae_iff, ← ofReal_measureReal, ENNReal.ofReal_eq_zero]
  rw [← mul_zero c, ← len_bot (L := Obj X)]
  apply ge_of_tendsto (((continuous_len.tendsto _).comp (tendsto_cut_top x)).const_mul c)
  filter_upwards with t
  rw [Function.comp_apply, ← h.seen (hx t)]
  refine measureReal_mono ?_
  intro w hw
  exact of_lt_high (by rw [not_not.mp hw]; exact EReal.coe_lt_top _)

lemma Model.ae_gt_bot (hx : x ∈ supported D) : ∀ᵐ w ∂ν, high w x ≠ ⊥ := by
  have := h.finite
  suffices ({w | high w x ≠ ⊥} : Set _) =ᵐ[ν] univ from this.symm.mono
    fun w hw => hw.mp trivial
  refine ae_eq_of_subset_of_measure_ge (subset_univ _) ?_
    (measurable_high x (measurableSet_singleton _).compl |>.nullMeasurableSet)
    (measure_ne_top ν _)
  rw [← holds_top, ← ofReal_measureReal, ← ofReal_measureReal (s := {w | high w x ≠ ⊥}),
    h.seen h.top_mem]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_tendsto (((continuous_len.tendsto _).comp (tendsto_cut_bot x)).const_mul c)
  filter_upwards with t
  rw [Function.comp_apply, ← h.seen (hx t)]
  exact measureReal_mono fun w hw => ((EReal.bot_lt_coe _).trans_le (le_high hw)).ne'

lemma Model.iff_score (hx : x ∈ supported D) (t : ℝ) :
    holds (cut x t) =ᵐ[ν] {w | t ≤ score w x} := by
  refine (h.tail hx t).trans ?_
  filter_upwards [h.ae_gt_bot hx, h.ae_lt_top hx] with w bw tw

  rw [score, ← EReal.coe_le_coe_iff, EReal.coe_toReal tw bw]

omit [CutTheory X] in
lemma Model.preimage_seen (U : Obj X) : score ⁻¹' AR.seen U =ᵐ[ν] holds U := by
  classical
  filter_upwards [h.ae_bot] with w bw
  let t : ℝ := if _ : w ∈ holds U then 1 else 0
  have e : high w (ind U) = (t : EReal) := by
    apply le_antisymm
    · refine iSup₂_le fun s hs => EReal.coe_le_coe_iff.mpr ?_
      rw [cut_ind] at hs
      split_ifs at hs with h0 h1
      · exact h0.trans (by unfold t; split <;> norm_num)
      · simpa [t, hs] using h1
      · exact False.elim (bw hs)
    · apply le_high
      rw [cut_ind]
      unfold t
      split <;> norm_num [*, holds_top]
  change (score w (ind U) = 1) ↔ (w ∈ holds U)
  simp [score, e, t]

omit h [CutTheory X] in
lemma lift {A B : Set (X → ℝ)} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (g : score ⁻¹' A =ᵐ[ν] score ⁻¹' B) : A =ᵐ[ν.map score] B :=
  (ae_map_iff measurable_score.aemeasurable (ha.iff hb)).mpr g

lemma Model.tiles (d : Panel D) : Tiles D (ν.map score) c where
  toPanel := d
  finite := by have := h.finite; infer_instance
  nonneg := h.nonneg
  mass hu := by
    rw [map_measureReal_apply measurable_score (measurableSet_seen _),
      measureReal_congr (h.preimage_seen _), h.seen hu]
  seen_cut hx t := lift (measurableSet_seen _)
    (measurableSet_le measurable_const (measurable_pi_apply _))
    ((h.preimage_seen _).trans (h.iff_score hx t))
  seen_bot := lift (measurableSet_seen _) .empty <|
    (h.preimage_seen _).trans (h.ae_bot.mono fun _ h => iff_of_false h id)
  seen_top := lift (measurableSet_seen _) .univ <| (h.preimage_seen _).trans (by simp [holds_top])
  seen_inf _ _ :=
    lift (measurableSet_seen _) ((measurableSet_seen _).inter (measurableSet_seen _)) <|
    (h.preimage_seen _).trans (by
      rw [holds_inf, preimage_inter]
      exact ((h.preimage_seen _).inter (h.preimage_seen _)).symm)
  seen_sup hu hv :=
    lift (measurableSet_seen _) ((measurableSet_seen _).union (measurableSet_seen _)) <|
    (h.preimage_seen _).trans <| (h.ae_sup hu hv).trans (by
      rw [preimage_union]
      exact ((h.preimage_seen _).union (h.preimage_seen _)).symm)

end Stone

lemma Panel.tiles [CutTheory X] {D : Set (Obj X)} (d : Panel D) {c : ℝ} (hc : 0 ≤ c) :
    ∃ μ, Tiles D μ c := by
  obtain ⟨ν, h⟩ := Stone.model d.toPatch hc
  exact ⟨_, h.tiles d⟩

end Conjectures.Bsd.ShaAvTensorV1.AR
end
end
end

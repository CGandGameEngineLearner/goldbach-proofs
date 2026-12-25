import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV2

/-!
SPDX-License-Identifier: Apache-2.0

Tensorization over the patched SpaceV2.
The metric and flag lemmas below are adapted from
Conjectures.Bsd.ClosureShaAvTensorPortalV1.T02Tensor through T09Tensor.
The selection and tensorization argument also draws on
Conjectures.Bsd.ClosureShaTensorization. Original source:
OpenAI/math, 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/ShaFiniteness (Apache-2.0).
Changes include reusing the Impossible V1 interfaces for flags and cuts,
proving the scaling of the distance by the area formula,
and passing the energy condition of SpaceV2 into the main comparison.
-/




section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

open MeasureTheory Set
open scoped ENNReal unitInterval

export StrikeAPI (strike_ext strike_secant strike_dominance)

export LawTheory (displ_mass displ_int displ_sq displ_call displ_mean displ_abs displ_area
  integrableOn_call area_le area_eq_iff displ_self displ_rev displ_shift_right
  displ_chord displ_le displ_inf displ_sup)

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

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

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

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

open Set Filter MeasureTheory
open scoped Topology

export CutTheory (isFil_bounded countable_cut measurable_cut tendsto_cut_top tendsto_cut_bot
  continuousAt_cut cut_inf cut_sup cut_clip ind_inf ind_sup len_ind size_sq_ind
  pair_ind dist_sq_ind gap_ind continuous_ind isInd_ind ind_cut_one total_obj tail_displ
  integrable_tail integrable_gap_cut integral_gap_cut integrable_dist_cut
  integral_dist_cut tendsto_clip_cut)

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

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

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

open Set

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

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end


section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

open Set MeasureTheory Filter
open scoped unitInterval ENNReal

variable {X : Type*} [Flags X]


section
variable [CutTheory X] {S : Set X} {x : X}

lemma MaxFlat.patch (h : MaxFlat S) : Patch {U | ind U ∈ S} where
  bot_mem := show ind (⊥ : Obj X) ∈ S from ind_bot (X := X) ▸ h.flat.zero_mem
  top_mem := show ind (⊤ : Obj X) ∈ S from ind_top (X := X) ▸ h.anchor_mem 1
  inf_mem hu hv := by
    simp only [mem_ofPred_eq, ind_inf]
    exact h.inf_mem hu hv
  sup_mem hu hv := by
    simp only [mem_ofPred_eq, ind_sup]
    exact h.sup_mem hu hv
  distrib hu hv hw := by
    apply ind_inj.mp
    simp only [ind_inf, ind_sup]
    exact h.distrib hu hv hw

lemma MaxFlat.cut_mem (h : MaxFlat S) (hx : x ∈ S) (t : ℝ) :
    ind (cut x t) ∈ S :=
  h.closed.mem_of_tendsto (tendsto_clip_cut x t) (.of_forall fun _ =>
    h.sup_mem (h.inf_mem (h.shift_mem (h.flat.dil_mem hx _) _) (h.anchor_mem _))
      (h.anchor_mem _))

end


lemma measurableSet_seen (U : Obj X) : MeasurableSet (seen U) :=
  (show Measurable (fun ω : X → ℝ => ω (ind U)) by fun_prop)
    (measurableSet_singleton (1 : ℝ))

export ScoreTheory (patch_flat scores_scale chains_flat integrable_layer_pair integral_layer_pair)

variable [ScoreTheory X] {S : Set X}

lemma MaxFlat.scores (h : MaxFlat S) : ∃ μ, ScoreLaw S μ :=
  scores_scale h zero_le_one

lemma MaxFlat.scores_prob (h : MaxFlat S) (hp : 0 < rate X) :
    ∃ μ, ScoreLaw S μ (rate X)⁻¹ ∧ IsProbabilityMeasure μ := by
  obtain ⟨μ, k⟩ := scores_scale h (inv_nonneg.mpr hp.le)
  have := k.finite
  have u : μ.real univ = 1 := k.mass.trans (inv_mul_cancel₀ hp.ne')
  exact ⟨μ, k, ⟨by simpa using congrArg ENNReal.ofReal u⟩⟩

lemma MaxFlat.of_cuts [CutTheory X] (h : MaxFlat S) {x : X}
    (hx : ∀ t, ind (cut x t) ∈ S) : x ∈ S := by
  exact h.2 (patch_flat h.patch) (fun _ hy t => subset_closure (h.cut_mem hy t))
    (show x ∈ supported _ from fun t => subset_closure (hx t))

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR
open Filter MeasureTheory Set Topology
variable {X : Type*} [Flags X] [CutTheory X]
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
end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1

open Conjectures.Bsd.ShaAvImpossibleV1.AR
universe u
variable (L : Type u) [RankLat L] [FTh L]
lemma obj_F : Obj (F L) = L := rfl

lemma rate_F : rate (F L) = total L := by
  let := FTh.theory L
  exact (total_obj (X := F L)).symm

end Conjectures.Bsd.ShaAvImpossibleV1
end
end
end
section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1

open Conjectures.Bsd.ShaAvImpossibleV1.AR MeasureTheory
open scoped unitInterval ENNReal

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
universe z1
variable [FlagTheory.{z1}] {X Y Z : Type z1} [Flags X] [Flags Y] [Flags Z]
variable {c d : ℝ}

namespace Push

section
variable {f : L → M} {g : M → N}

theorem id : Push 1 (id : L → L) where
  nonneg := zero_le_one
  bot := rfl
  top := rfl
  gap_le _ _ := (one_mul _).symm.le

lemma comp (q : Push d g) (p : Push c f) : Push (d * c) (g ∘ f) where
  nonneg := mul_nonneg q.nonneg p.nonneg
  bot := by rw [Function.comp_apply, p.bot, q.bot]
  top := by rw [Function.comp_apply, p.top, q.top]
  gap_le _ _ := by
    rw [mul_assoc]
    exact (q.gap_le ..).trans (mul_le_mul_of_nonneg_left (p.gap_le ..) q.nonneg)

lemma weaken (p : Push c f) (h : c ≤ d) : Push d f where
  nonneg := p.nonneg.trans h
  bot := p.bot
  top := p.top
  gap_le _ _ := (p.gap_le ..).trans (mul_le_mul_of_nonneg_right h (gap_nonneg ..))

variable (p : Push c f)
include p

lemma mono : Monotone f := by
  intro U V h
  have k := p.gap_le U V
  rw [gap_of_le h, mul_zero] at k
  exact gap_eq_zero.mp (k.antisymm (gap_nonneg ..))

lemma dist_le (U V : L) : dist (f U) (f V) ≤ c * dist U V := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, mul_add]
  exact add_le_add (p.gap_le ..) (p.gap_le ..)

lemma len_le (U : L) : len (f U) ≤ c * len U := by
  simpa [p.bot, dist_eq_d1, d1_of_ge bot_le, len_bot] using p.dist_le U ⊥

lemma total_le : total M ≤ c * total L := by simpa [p.top, total] using p.len_le ⊤

lemma lipschitz : LipschitzWith ⟨c, p.nonneg⟩ f := .of_dist_le_mul p.dist_le

lemma continuous : Continuous f := p.lipschitz.continuous

lemma abs_tail_le (u : ℝ → L) (t : ℝ) :
    |tailLen (fun t => f (u t)) t| ≤ c * |tailLen u t| := by
  unfold tailLen
  split
  · rw [abs_sub_comm, abs_sub_comm (len (u t)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _))]
    simpa [p.top, dist_eq_d1, d1_of_le le_top, total] using p.dist_le (u t) ⊤
  · simpa [abs_of_nonneg (len_nonneg _)] using p.len_le (u t)

lemma isFil {u : ℝ → L} (h : IsFil u) : IsFil fun t => f (u t) := by
  have a : Antitone (fun t => f (u t)) := p.mono.comp_antitone h.anti
  refine ⟨a, fun t => p.continuous.continuousAt.comp_continuousWithinAt (h.left t), ?_⟩
  apply (h.tail.abs.const_mul c).mono'
  · exact ((measurable_const.add measurable_id'.norm).mul
      ((len_mono.comp_antitone a).measurable.sub
        (measurable_const.ite measurableSet_Iic measurable_const))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (p.abs_tail_le ..) (abs_nonneg _)

end

variable {f : Obj X → Obj Y} (p : Push c f)
include p

lemma cut_push (x : X) (t : ℝ) : cut (push f x : Y) t = f (cut x t) :=
  congrFun (cut_assemble (p.isFil (isFil_cut x))) t

lemma push_mono : Monotone (push f : X → Y) := by
  intro x y h
  rw [le_iff_cut]
  intro t
  rw [p.cut_push, p.cut_push]
  exact p.mono (cut_mono h t)

lemma push_zero : push f (0 : X) = (0 : Y) := by
  refine cut_ext fun t => ?_
  rw [p.cut_push, cut_zero, cut_zero]
  split
  · exact p.top
  · exact p.bot

lemma push_shift (x : X) (s : ℝ) : push f (shift x s) = shift (push f x : Y) s := by
  refine cut_ext fun t => ?_
  rw [cut_shift, p.cut_push, p.cut_push, cut_shift]

lemma push_anchor (s : ℝ) : push f (anchor s : X) = (anchor s : Y) := by
  rw [anchor, anchor, p.push_shift, p.push_zero]

lemma push_ind (U : Obj X) : push f (ind U : X) = (ind (f U) : Y) := by
  refine cut_ext fun t => ?_
  rw [p.cut_push, cut_ind, cut_ind, apply_ite f, apply_ite f, p.top, p.bot]

lemma push_dil (s : ℝ) (x : X) : push f (dil s x) = dil s (push f x : Y) := by
  rcases le_or_gt s 0 with h|h
  · rw [dil_nonpos h, dil_nonpos h, p.push_zero]
  · refine cut_ext fun t => ?_
    rw [cut_dil h, p.cut_push, p.cut_push, cut_dil h]

lemma push_clip (x : X) (a b : ℝ) : push f (clip x a b) = clip (push f x : Y) a b := by
  refine cut_ext fun t => ?_
  rw [cut_clip, p.cut_push, p.cut_push, cut_clip, apply_ite f, apply_ite f, p.top, p.bot]

lemma gap_push_le (x y : X) : gap (push f x : Y) (push f y) ≤ c * gap x y := by
  rw [← integral_gap_cut, ← integral_gap_cut x, ← integral_const_mul]
  refine integral_mono (integrable_gap_cut ..) ((integrable_gap_cut ..).const_mul _) fun t => ?_
  rw [p.cut_push, p.cut_push]
  exact p.gap_le ..

lemma d1_push_le (x y : X) : d1 (push f x : Y) (push f y) ≤ c * d1 x y := by
  rw [d1, d1, mul_add]
  exact add_le_add (p.gap_push_le ..) (p.gap_push_le ..)

lemma call_push_le (x y : X) (s : ℝ) :
    call (push f x : Y) (push f y) s ≤ c * call x y s := by
  rw [call, ← p.push_shift]
  exact p.gap_push_le ..

lemma dist_push_sq_le (x y : X) : dist (push f x : Y) (push f y) ^ 2 ≤ c * dist x y ^ 2 := by
  rw [← area_bt, ← area_bt, area, area, mul_left_comm c, ← integral_const_mul c]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ ?_) (by norm_num)
  · exact Integrable.add (integrableOn_call ..) (integrableOn_call ..)
  · exact (Integrable.add (integrableOn_call ..) (integrableOn_call ..)).const_mul _
  · intro t
    dsimp only
    rw [mul_add]
    exact add_le_add (p.call_push_le ..) (p.call_push_le ..)

lemma size_push_sq_le (x : X) : size (push f x : Y) ^ 2 ≤ c * size x ^ 2 := by
  simpa only [size, p.push_zero] using p.dist_push_sq_le x 0

lemma lipschitz_push : LipschitzWith (Real.sqrt c).toNNReal (push f : X → Y) := by
  refine .of_dist_le_mul fun x y => (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt p.nonneg]
  exact p.dist_push_sq_le ..

lemma continuous_push : Continuous (push f : X → Y) :=
  p.lipschitz_push.continuous

lemma push_comp {g : Obj Y → Obj Z} (q : Push d g) (x : X) :
    push (g ∘ f) x = (push g (push f x : Y) : Z) := by
  refine cut_ext fun t => ?_
  rw [(q.comp p).cut_push, q.cut_push, p.cut_push]
  rfl

end Push

lemma push_id (x : X) : push id x = x :=
  cut_ext fun _ => Push.id.cut_push ..

lemma chord_defect {A B : Type*} [Cat A] [Cat B] {f : A → B}
    (h : ∀ x y, dist (f x) (f y) ^ 2 ≤ c * dist x y ^ 2) (x y : A) (t : I) :
    dist (f (chord x y t)) (chord (f x) (f y) t) ^ 2 ≤
      (1 - t) * t * (c * dist x y ^ 2 - dist (f x) (f y) ^ 2) := by
  refine (cn ..).trans ((sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (h ..) (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left (h ..) t.2.1)) le_rfl).trans_eq ?_)
  rw [dist_chord_left, dist_chord_right]
  ring

lemma Push.push_chord {f : Obj X → Obj Y} (p : Push c f) {x y : X}
    (h : dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2) (t : I) :
    push f (chord x y t) = chord (push f x : Y) (push f y) t := by
  have k := chord_defect p.dist_push_sq_le x y t
  rw [h, sub_self, mul_zero] at k
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (k.antisymm (sq_nonneg _)))

lemma Push.push_cadd {f : Obj X → Obj Y} (p : Push c f) {x y : X}
    (h : dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2) :
    push f (cadd x y) = cadd (push f x : Y) (push f y) := by
  rw [cadd_eq, cadd_eq, p.push_dil, p.push_chord h]

namespace Grade

section
variable {f : L → M} (p : Grade c f)
include p

lemma bot : f ⊥ = ⊥ := len_eq_zero.mp (by rw [p.len_eq, len_bot, mul_zero])

lemma total_eq : total M = c * total L := by simpa [p.top, total] using p.len_eq ⊤

lemma toPush : Push c f where
  nonneg := p.nonneg
  bot := p.bot
  top := p.top
  gap_le U V := by
    rw [gap, gap, mul_sub, ← p.len_eq, ← p.len_eq]
    exact sub_le_sub le_rfl (len_mono (le_inf (p.mono inf_le_left) (p.mono inf_le_right)))

lemma comp {g : N → L} (q : Grade d g) : Grade (c * d) (f ∘ g) where
  nonneg := mul_nonneg p.nonneg q.nonneg
  top := by rw [Function.comp_apply, q.top, p.top]
  mono := p.mono.comp q.mono
  len_eq _ := by rw [Function.comp_apply, p.len_eq, q.len_eq, mul_assoc]

end

end Grade

section Law
variable {x y : X} {z w : Y}

lemma tail_displ' (x : X) (t : ℝ) :
    displ 0 x (Set.Ici t) = ENNReal.ofReal (len (cut x t)) := by
  rw [← tail_displ, ofReal_measureReal]

lemma marginal_scale (hc : 0 ≤ c)
    (h : ∀ t, len (cut z t) = c * len (cut x t)) :
    displ 0 z = ENNReal.ofReal c • displ 0 x := by
  refine Measure.ext_of_Ici _ _ fun t => ?_
  rw [tail_displ', Measure.smul_apply, tail_displ', h, ENNReal.ofReal_mul hc, smul_eq_mul]

lemma dist_sq_of_displ (hc : 0 ≤ c)
    (h : displ z w = ENNReal.ofReal c • displ x y) :
    dist z w ^ 2 = c * dist x y ^ 2 := by
  rw [← displ_second (bt_tight _) (bt_tight _), h, integral_smul_measure,
    displ_second (bt_tight _) (bt_tight _), smul_eq_mul, ENNReal.toReal_ofReal hc]

end Law

namespace Grade

variable {f : Obj X → Obj Y} (p : Grade c f)
include p

lemma rate_eq : rate Y = c * rate X := by rw [← total_obj, ← total_obj]; exact p.total_eq

lemma marginal_push (x : X) :
    displ 0 (push f x : Y) = ENNReal.ofReal c • displ 0 x :=
  marginal_scale p.nonneg fun t => by rw [p.toPush.cut_push, p.len_eq]

lemma len_push (x : X) : len (push f x : Y) = c * len x := by
  have h := @LawTheory.displ_mean Y inferInstance inferInstance 0 (push f x : Y)
  rw [p.marginal_push, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal p.nonneg, displ_mean,
    len_zero, len_zero, sub_zero, sub_zero] at h
  exact h.symm

lemma size_push_sq (x : X) : size (push f x : Y) ^ 2 = c * size x ^ 2 := by
  rw [size, size, dist_comm, dist_comm x]
  exact dist_sq_of_displ p.nonneg (p.marginal_push x)

lemma le_pair_push (x y : X) :
    c * pair x y ≤ pair (push f x : Y) (push f y) := by
  rw [pair, pair, p.size_push_sq, p.size_push_sq, ← mul_div_assoc, mul_sub, mul_add]
  exact div_le_div_of_nonneg_right (sub_le_sub le_rfl (p.toPush.dist_push_sq_le ..)) (by norm_num)

end Grade

namespace Embed

lemma id : Embed 1 (id : L → L) where
  nonneg := zero_le_one
  top := rfl
  mono := monotone_id
  len_eq _ := (one_mul _).symm
  inf _ _ := rfl

section
variable {f : L → M} (p : Embed c f)
include p

lemma toPush : Push c f := p.toGrade.toPush

lemma comp {g : N → L} (q : Embed d g) : Embed (c * d) (f ∘ g) where
  toGrade := p.toGrade.comp q.toGrade
  inf _ _ := by simp [q.inf, p.inf]

lemma gap_eq (U V : L) : gap (f U) (f V) = c * gap U V := by
  rw [gap, gap, ← p.inf, p.len_eq, p.len_eq, mul_sub]

lemma dist_eq (U V : L) : dist (f U) (f V) = c * dist U V := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, p.gap_eq, p.gap_eq, mul_add]

lemma sup (U V : L) : f (U ⊔ V) = f U ⊔ f V := by
  symm
  refine eq_of_len_eq (sup_le (p.mono le_sup_left) (p.mono le_sup_right)) ?_
  have h := p.gap_eq U V
  rw [gap_eq_sup, gap_eq_sup, mul_sub, ← p.len_eq, ← p.len_eq] at h
  exact sub_left_inj.mp h

lemma injective (h : 0 < c) : Function.Injective f := by
  intro x y e
  have k := p.dist_eq x y
  rw [e, dist_self] at k
  exact dist_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_left h.ne')

end

variable {f : Obj X → Obj Y} (p : Embed c f)
include p

lemma gap_push (x y : X) :
    gap (push f x : Y) (push f y) = c * gap x y := by
  rw [← integral_gap_cut, ← integral_gap_cut x, ← integral_const_mul]
  simp_rw [p.toPush.cut_push, p.gap_eq]

lemma call_push (x y : X) (s : ℝ) :
    call (push f x : Y) (push f y) s = c * call x y s := by
  rw [call, ← p.toPush.push_shift, p.gap_push, call]

lemma dist_push_sq (x y : X) :
    dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2 := by
  rw [← area_bt, ← area_bt, area, area, mul_left_comm c, ← integral_const_mul c]
  simp_rw [p.call_push, mul_add]
lemma pair_push (x y : X) :
    pair (push f x : Y) (push f y) = c * pair x y := by
  rw [pair, pair, p.dist_push_sq, p.toGrade.size_push_sq, p.toGrade.size_push_sq,
    ← mul_div_assoc, mul_sub, mul_add]

lemma push_chord (x y : X) (t : I) :
    push f (chord x y t) = chord (push f x : Y) (push f y) t :=
  p.toPush.push_chord (p.dist_push_sq ..) t

lemma push_cadd (x y : X) :
    push f (cadd x y) = cadd (push f x : Y) (push f y) :=
  p.toPush.push_cadd (p.dist_push_sq ..)

lemma push_inf (x y : X) :
    push f (x ⊓ y) = (push f x : Y) ⊓ push f y := by
  apply cut_ext; intro t
  rw [cut_inf, p.toPush.cut_push, p.toPush.cut_push, p.toPush.cut_push, cut_inf, p.inf]

lemma push_sup (x y : X) :
    push f (x ⊔ y) = (push f x : Y) ⊔ push f y := by
  apply cut_ext; intro t
  rw [cut_sup, p.toPush.cut_push, p.toPush.cut_push, p.toPush.cut_push, cut_sup, p.sup]

end Embed

namespace RIso

lemma embed (e : RIso L M) : Embed 1 e where
  nonneg := zero_le_one
  top := e.toOrderIso.map_top
  mono := e.toOrderIso.monotone
  len_eq x := (e.len_eq x).trans (one_mul _).symm
  inf := e.toOrderIso.map_inf

lemma toPush (e : RIso L M) : Push 1 e := e.embed.toPush

lemma trans_apply (e : RIso L M) (f : RIso M N) (x : L) :
    e.trans f x = f (e x) := rfl

lemma one_apply (x : L) : (1 : RIso L L) x = x := rfl

lemma mul_apply (e f : RIso L L) (x : L) : (e * f) x = e (f x) := rfl

lemma symm_apply_apply (e : RIso L M) (x : L) : e.symm (e x) = x :=
  e.toOrderIso.symm_apply_apply _

lemma apply_symm_apply (e : RIso L M) (x : M) : e (e.symm x) = x :=
  e.toOrderIso.apply_symm_apply _

lemma inv_apply_apply (e : RIso L L) (x : L) : e⁻¹ (e x) = x :=
  e.toOrderIso.symm_apply_apply _

lemma apply_inv_apply (e : RIso L L) (x : L) : e (e⁻¹ x) = x :=
  e.toOrderIso.apply_symm_apply _

variable (e : RIso (Obj X) (Obj Y))

lemma isometry_push : Isometry (push e : X → Y) := by
  refine Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [e.embed.dist_push_sq, one_mul]

lemma symm_push_push (x : X) : push e.symm (push e x : Y) = x := by
  apply cut_ext; intro t
  rw [e.symm.toPush.cut_push, e.toPush.cut_push, e.symm_apply_apply]

lemma push_symm_push (y : Y) : push e (push e.symm y : X) = y :=
  e.symm.symm_push_push y

end RIso
end Conjectures.Bsd.ShaAvImpossibleV1
end
end
end

section

section
noncomputable section

open Filter Set Conjectures.Bsd.ShaAvImpossibleV1.AR Topology

namespace Conjectures.Bsd.ShaAvImpossibleV1.CS
open CompleteSublattice

section
variable {L : Type*} [CompleteLattice L] (S : CompleteSublattice L)

theorem sup_mem {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S :=
  S.supClosed' hx hy

theorem inf_mem {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S :=
  S.infClosed' hx hy

theorem iSup_mem {ι : Sort*} {f : ι → L} (h : ∀ i, f i ∈ S) : ⨆ i, f i ∈ S :=
  sSupClosed (range_subset_iff.mpr h)

theorem iInf_mem {ι : Sort*} {f : ι → L} (h : ∀ i, f i ∈ S) : ⨅ i, f i ∈ S :=
  sInfClosed (range_subset_iff.mpr h)

end
end Conjectures.Bsd.ShaAvImpossibleV1.CS

namespace Conjectures.Bsd.ShaAvImpossibleV1

lemma tendsto_finset_sup {ι L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [SupConvergenceClass L] (f : ι → L) :
    Tendsto (fun s : Finset ι => s.sup f) atTop (𝓝 (⨆ i, f i)) := by
  have : (⨆ s : Finset ι, s.sup f) = ⨆ i, f i :=
    le_antisymm (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup _ i)
      (iSup_le fun i => le_iSup_of_le {i} (by simp))
  rw [← this]
  exact tendsto_atTop_iSup (fun _ _ h => Finset.sup_mono h)

lemma tendsto_finset_inf {ι L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [InfConvergenceClass L] (f : ι → L) :
    Tendsto (fun s : Finset ι => s.inf f) atTop (𝓝 (⨅ i, f i)) :=
  tendsto_finset_sup (L := Lᵒᵈ) f

variable {L : Type*} [RankLat L]

lemma gap_le_dist (x y : L) : gap x y ≤ dist x y := by
  rw [dist_eq_d1]
  exact le_add_of_nonneg_right (gap_nonneg ..)

lemma gap_add_source (x y z : L) : gap (x ⊔ y) z ≤ gap x z + gap y z := by
  simpa only [sup_idem] using gap_sup_le x y z z

lemma gap_sup_sum {α : Type*} (s : Finset α) (x : α → L) (z : L) :
    gap (s.sup x) z ≤ ∑ i ∈ s, gap (x i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gap_of_le bot_le]
  | insert i s h ih =>
    rw [Finset.sup_insert, Finset.sum_insert h]
    exact (gap_add_source ..).trans (add_le_add le_rfl ih)

lemma gap_iSup_le {ι : Type*} (f : ι → L) (x : L) {b : ι → ℝ} {r : ℝ}
    (hb : HasSum b r) (h : ∀ i, gap (f i) x ≤ b i) :
    gap (⨆ i, f i) x ≤ r :=
  le_of_tendsto_of_tendsto' (tendsto_gap (tendsto_finset_sup f) tendsto_const_nhds) hb
    (fun s => (gap_sup_sum s f x).trans (Finset.sum_le_sum fun i _ => h i))

end Conjectures.Bsd.ShaAvImpossibleV1

namespace Conjectures.Bsd.ShaAvImpossibleV1.CS
open CompleteSublattice

open Conjectures.Bsd.ShaAvImpossibleV1

variable {L : Type*} [RankLat L]

def ofClosed (s : Set L) (bot : ⊥ ∈ s) (top : ⊤ ∈ s)
    (sup : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊔ y ∈ s)
    (inf : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊓ y ∈ s) (cl : IsClosed s) :
    CompleteSublattice L where
  carrier := s
  supClosed' _ hx _ hy := sup hx hy
  infClosed' _ hx _ hy := inf hx hy
  sSupClosed' t h := by
    rw [sSup_eq_iSup']
    exact cl.mem_of_tendsto (tendsto_finset_sup _) (.of_forall fun _ =>
      Finset.sup_mem s bot (fun _ hx _ hy => sup hx hy) _ _ fun i _ => h i.property)
  sInfClosed' t h := by
    rw [sInf_eq_iInf']
    exact cl.mem_of_tendsto (tendsto_finset_inf _) (.of_forall fun _ =>
      Finset.inf_mem s top (fun _ hx _ hy => inf hx hy) _ _ fun i _ => h i.property)

lemma isClosed (S : CompleteSublattice L) : IsClosed (S : Set L) := by
  apply isClosed_of_closure_subset
  intro x hx
  let y := sInf ((S : Set L) ∩ Ici x)
  have ym : y ∈ S := sInfClosed inter_subset_left
  have xy : x ≤ y := le_sInf fun _ h => h.2
  suffices yx : y ≤ x from le_antisymm yx xy ▸ ym
  by_contra ne
  have pos : 0 < gap y x := by
    rw [gap_of_ge xy]
    exact sub_pos_of_lt (strictMono_len (lt_of_le_not_ge xy ne))
  obtain ⟨ε, εpos, εlt⟩ := exists_between pos
  let b := fun n : ℕ => ε / 2 / 2 ^ n
  have sum : HasSum b ε := hasSum_geometric_two' _
  choose f fm fd using fun n => Metric.mem_closure_iff.mp hx (b n) (by unfold b; positivity)
  have d n : dist (f n) x ≤ b n := by rw [dist_comm]; exact (fd n).le
  have lim : Tendsto f atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) d sum.summable.tendsto_atTop_zero)
  have yi : y ≤ ⨆ i, f i := sInf_le
    ⟨iSup_mem S fm, le_of_tendsto' lim (le_iSup _)⟩
  exact εlt.not_ge ((gap_mono_left yi x).trans
    (gap_iSup_le f x sum fun n => (gap_le_dist ..).trans (d n)))

end Conjectures.Bsd.ShaAvImpossibleV1.CS
end
end
end

section

section
noncomputable section

open MeasureTheory Filter

namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

variable {X : Type*} [Flags X] {S : Set X}

def MaxFlat.lattice [CutTheory X] (h : MaxFlat S) : CompleteSublattice (Obj X) :=
  Conjectures.Bsd.ShaAvImpossibleV1.CS.ofClosed {U | ind U ∈ S} h.patch.bot_mem h.patch.top_mem
    (fun {_ _} => h.patch.sup_mem) (fun {_ _} => h.patch.inf_mem) (h.closed.preimage continuous_ind)

lemma MaxFlat.mem_lattice [CutTheory X] (h : MaxFlat S) {U : Obj X} :
    U ∈ h.lattice ↔ ind U ∈ S := Iff.rfl

namespace ScoreLaw

variable {μ : Measure (X → ℝ)} {c : ℝ} (h : ScoreLaw S μ c)
include h

lemma seen_mono {U V} (hu : ind U ∈ S) (hv : ind V ∈ S) (le : U ≤ V) :
    seen U ≤ᵐ[μ] seen V := by
  have e := h.seen_inf hu hv
  rw [inf_eq_left.mpr le] at e
  exact e.mono fun _ hw h => (hw.mp h).2

lemma seen_le_iff [CutTheory X] (hs : MaxFlat S)
    {U V} (hu : ind U ∈ S) (hv : ind V ∈ S) (hc : c ≠ 0 := by exact one_ne_zero) :
    seen U ≤ᵐ[μ] seen V ↔ U ≤ V := by
  refine ⟨fun le => ?_, h.seen_mono hu hv⟩
  apply inf_eq_left.mp
  apply eq_of_len_eq inf_le_left
  apply mul_left_cancel₀ hc
  rw [← h.measure_seen (hs.patch.inf_mem hu hv), ← h.measure_seen hu]
  apply measureReal_congr
  refine (h.seen_inf hu hv).trans ?_
  filter_upwards [le] with ω hω
  exact ⟨fun hw => hw.1, fun hw => ⟨hw, hω hw⟩⟩

end ScoreLaw

end Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR

variable {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X]

lemma inf_le_cut_cadd (x y : X) (a b : ℝ) :
    cut x a ⊓ cut y b ≤ cut (cadd x y) (a + b) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hs.scores
  have hz := hs.flat.cadd_mem hx hy
  have hu := hs.cut_mem hx a
  have hv := hs.cut_mem hy b
  apply (h.seen_le_iff hs (hs.patch.inf_mem hu hv) (hs.cut_mem hz _)).mp
  filter_upwards [h.seen_inf hu hv, h.seen_cut hx a, h.seen_cut hy b, h.seen_cut hz (a + b),
    h.ae_cadd hx hy] with ω hi ha hb hcz e hw
  exact hcz.mpr ((add_le_add (ha.mp (hi.mp hw).1) (hb.mp (hi.mp hw).2)).trans_eq e.symm)

lemma cut_cadd_le (x y : X) {s t : ℝ} (hst : s < t) :
    cut (cadd x y) t ≤ ⨆ a, cut x a ⊓ cut y (s - a) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hs.scores
  have hz := hs.flat.cadd_mem hx hy
  let U a := cut x a ⊓ cut y (s - a)
  let V := ⨆ a, U a
  have hu a : ind (U a) ∈ S := hs.patch.inf_mem (hs.cut_mem hx a) (hs.cut_mem hy _)
  have hv : ind V ∈ S := Conjectures.Bsd.ShaAvImpossibleV1.CS.iSup_mem hs.lattice (f := U) hu
  have hr : ∀ᵐ ω ∂μ, ∀ a : ℚ, (a : ℝ) ≤ ω x → s - a ≤ ω y → ω ∈ seen V := by
    rw [ae_all_iff]
    intro a
    have repr := (h.seen_inf (hs.cut_mem hx (a : ℝ)) (hs.cut_mem hy (s - a))).trans
      ((h.seen_cut hx _).inter (h.seen_cut hy _))
    filter_upwards [repr, h.seen_mono (hu _) hv (le_iSup U _)] with ω hω hle
    exact fun ha hb => hle (hω.mpr ⟨ha, hb⟩)
  apply (h.seen_le_iff hs (hs.cut_mem hz t) hv).mp
  filter_upwards [h.seen_cut hz t, hr, h.ae_cadd hx hy] with ω hct hr e ht
  have ht' : t ≤ ω (cadd x y) := hct.mp ht
  obtain ⟨a, ha, hb⟩ := exists_rat_btwn (show s - ω y < ω x by linarith)
  exact hr a hb.le (by linarith)

omit [CutTheory X] [ScoreTheory X] in
lemma le_cut_of_forall_lt {x : X} {U : Obj X} {t : ℝ} (h : ∀ s, s < t → U ≤ cut x s) :
    U ≤ cut x t :=
  ge_of_tendsto ((isFil_cut x).left t |>.mono Set.Iio_subset_Iic_self)
    (mem_of_superset self_mem_nhdsWithin h)

lemma cut_cadd (x y : X) (t : ℝ) :
    cut (cadd x y) t = ⨅ s < t, ⨆ a, cut x a ⊓ cut y (s - a) := by
  refine le_antisymm (le_iInf₂ fun s hs => cut_cadd_le x y hs) ?_
  refine le_cut_of_forall_lt fun s hs => iInf₂_le_of_le s hs <| iSup_le fun a => ?_
  simpa using inf_le_cut_cadd x y a (s - a)

end Conjectures.Bsd.ShaAvImpossibleV1
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1

open Conjectures.Bsd.ShaAvImpossibleV1.AR

universe z1
variable {X : Type*} [Flags X] [CutTheory X]

variable {D E : CompleteSublattice (Obj X)} {x y : X}

lemma Lives.mono (h : D ≤ E) (hx : Lives D x) : Lives E x :=
  fun t => h (hx t)

lemma lives_ind {U : Obj X} : Lives D (ind U) ↔ U ∈ D := by
  constructor
  · intro hx; simpa [cut_ind, not_le_of_gt (show (0 : ℝ) < 1 from zero_lt_one)] using hx 1
  · intro hx t; rw [cut_ind]
    split_ifs
    · exact D.top_mem
    · exact hx
    · exact D.bot_mem

lemma lives_zero (D : CompleteSublattice (Obj X)) : Lives D (0 : X) := by
  intro t
  rw [cut_zero]; split
  · exact D.top_mem
  · exact D.bot_mem

lemma Lives.shift (hx : Lives D x) (s : ℝ) : Lives D (shift x s) := by
  intro t
  rw [cut_shift]
  exact hx _

lemma lives_anchor (D : CompleteSublattice (Obj X)) (s : ℝ) : Lives D (anchor s : X) :=
  (lives_zero D).shift s

lemma Lives.dil (hx : Lives D x) (s : ℝ) : Lives D (dil s x) := by
  rcases le_or_gt s 0 with h | h
  · rw [dil_nonpos h]; exact lives_zero _
  intro t; rw [cut_dil h]; exact hx _


lemma Lives.inf (hx : Lives D x) (hy : Lives D y) : Lives D (x ⊓ y) := by
  intro t; rw [cut_inf]
  exact Conjectures.Bsd.ShaAvImpossibleV1.CS.inf_mem D (hx t) (hy t)

lemma Lives.sup (hx : Lives D x) (hy : Lives D y) : Lives D (x ⊔ y) := by
  intro t; rw [cut_sup]
  exact Conjectures.Bsd.ShaAvImpossibleV1.CS.sup_mem D (hx t) (hy t)

lemma lives_closed (D : CompleteSublattice (Obj X)) : IsClosed {x : X | Lives D x} :=
  closed_supported (Conjectures.Bsd.ShaAvImpossibleV1.CS.isClosed D)

variable [ScoreTheory X]

lemma Lives.cadd (hx : Lives D x) (hy : Lives D y) : Lives D (cadd x y) := by
  intro t
  rw [cut_cadd]
  exact Conjectures.Bsd.ShaAvImpossibleV1.CS.iInf_mem D fun _ => Conjectures.Bsd.ShaAvImpossibleV1.CS.iInf_mem D fun _ => Conjectures.Bsd.ShaAvImpossibleV1.CS.iSup_mem D fun _ => Conjectures.Bsd.ShaAvImpossibleV1.CS.inf_mem D (hx _) (hy _)

lemma Lives.chord (hx : Lives D x) (hy : Lives D y) (t) : Lives D (chord x y t) := by
  rw [chord_eq_cadd]
  exact (hx.dil _).cadd (hy.dil _)

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L]

lemma lives_indic {D : CompleteSublattice L} {U : L} : Lives D (indic U) ↔ U ∈ D :=
  lives_ind

lemma lives_closed_F (D : CompleteSublattice L) : IsClosed {x : F L | Lives D x} :=
  lives_closed (X := F L) D

end Conjectures.Bsd.ShaAvImpossibleV1
end
end
end

section

section

namespace Conjectures.Bsd.ShaAvImpossibleV1

variable {B : Type*}

namespace IsFee
variable {f g : (B → ℝ) → ℝ}

lemma nonneg (hf : IsFee f) {x} (hx : 0 ≤ x) : 0 ≤ f x :=
  hf.at_zero.trans (hf.mono hx)

lemma proj (b : B) : IsFee (fun x => x b) where
  cont := continuous_apply b
  mono _ _ h := h b
  concave := ⟨convex_univ, by intros; rfl⟩
  at_zero := le_rfl

lemma const {k : ℝ} (hk : 0 ≤ k) : IsFee (fun _ : B → ℝ => k) where
  cont := continuous_const
  mono := monotone_const
  concave := concaveOn_const _ convex_univ
  at_zero := hk

lemma add (hf : IsFee f) (hg : IsFee g) : IsFee (fun x => f x + g x) where
  cont := hf.cont.add hg.cont
  mono := hf.mono.add hg.mono
  concave := hf.concave.add hg.concave
  at_zero := add_nonneg hf.at_zero hg.at_zero

lemma const_mul (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => k * f x) where
  cont := continuous_const.mul hf.cont
  mono _ _ h := mul_le_mul_of_nonneg_left (hf.mono h) hk
  concave := hf.concave.smul hk
  at_zero := mul_nonneg hk hf.at_zero

lemma mul_const (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => f x * k) := by
  simpa only [mul_comm k] using hf.const_mul hk

lemma div_const (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => f x / k) := by
  simpa only [div_eq_mul_inv] using hf.mul_const (inv_nonneg.mpr hk)

lemma sum {ι : Type*} {h : ι → (B → ℝ) → ℝ} {s : Finset ι}
    (hh : ∀ i ∈ s, IsFee (h i)) : IsFee (fun x => ∑ i ∈ s, h i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const le_rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hh i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hh _ (Finset.mem_insert_of_mem hj)))

end IsFee
end Conjectures.Bsd.ShaAvImpossibleV1
end
end
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.Ops

open Conjectures.Bsd.ShaAvImpossibleV1.AR Filter Topology

variable [FlagTheory.{1}]
variable {V B : Type} [Fintype V] {w : V → ℝ}

namespace Comparison

variable {s : Site w B} {t : Bool → Site w B} {l : s.X} {H : s.L}

def surplus (f : Comparison s t l H) (e : ℕ ↪ ℕ) (c : V → Chamber) : ℝ :=
  let x := s.atom (readdr e c)
  (∑ i, f.wt i * pair ((t i).atom c) (f.g i x)) - size x ^ 2

structure Main (f : Comparison s t l H) (e : ℕ ↪ ℕ) (d : V → Chamber) : Prop where
  lower (c : V → Chamber) :
    -pair l (s.atom (readdr e c)) ≤ f.surplus e c
  energy (c : V → Chamber) :
    size (s.price (fun v => cadd (s.meter.eval (readdr e c v)) (s.meter.eval (d v)))) ^ 2 ≤
      (∑ i, f.wt i * size ((t i).atom c) ^ 2) + size l ^ 2

structure Auxiliary (f : Comparison s t l H) (e : ℕ ↪ ℕ) (x : s.X) : Prop where
  lower (c : V → Chamber) :
    pair x (s.atom (readdr e c)) - pair l (s.atom (readdr e c)) ≤ f.surplus e c

end Comparison

end Conjectures.Bsd.ShaAvImpossibleV1.Ops
end
section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1

theorem scale_add (p q : ℚ) : scale (p + q) = scale p * scale q := by
  rw [scale, Rat.cast_add, Real.exp_add]
  rfl

end Conjectures.Bsd.ShaAvImpossibleV1
end
end
end

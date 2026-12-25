import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M07Edge

/-!
ShaAV EdgeCollisionV port part 8/20 (7 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.CutLaw ===
/-!
# Reading levels (calculus): interfaces

Interface organizing key properties of any `Flags` presentation for downstream
use. `CutAPI` proved in `CutProof`.

Note on names: the elementary identities `len_ind`, `size_sq_ind`, `ind_inf`,
`ind_sup`, `total_obj` here are also available separately in module `Ind`
as `ind_len`, `ind_size_sq`, `ind_meet`, `ind_join`, `obj_total`.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped Topology

/-- Cut calculus for any given flag presentation. In particular, lattice
compatibility, intrinsic indicators, displacement tails, and naturality via the
left zoom formula. -/
class CutTheory (X : Type*) [Flags X] : Prop where
  /- Sufficient condition to construct. -/
  isFil_bounded (f : ℝ → Obj X) (ha : Antitone f)
      (hl : ∀ t, ContinuousWithinAt f (Iic t) t)
      (l u : ℝ) (h₁ : ∀ t ≤ l, f t = ⊤) (h₂ : ∀ t, u < t → f t = ⊥) :
    IsFil f
  /- Regularity and convergence. -/
  countable_cut (x : X) : {t | ¬ ContinuousAt (cut x) t}.Countable
  measurable_cut (x : X) : StronglyMeasurable (cut x)
  tendsto_cut_top (x : X) : Tendsto (cut x) atTop (𝓝 ⊥)
  tendsto_cut_bot (x : X) : Tendsto (cut x) atBot (𝓝 ⊤)
  /- Continuity in the flag at continuity cuts. -/
  continuousAt_cut {x : X} {t : ℝ} (h : ContinuousAt (cut x) t) :
    ContinuousAt (fun p : X × ℝ => cut p.1 p.2) (x, t)
  /- Lattice. -/
  cut_inf (x y : X) (t : ℝ) : cut (x ⊓ y) t = cut x t ⊓ cut y t
  cut_sup (x y : X) (t : ℝ) : cut (x ⊔ y) t = cut x t ⊔ cut y t
  cut_clip (x : X) (a b t : ℝ) :
    cut (clip x a b) t = if t ≤ a then ⊤ else if t ≤ b then cut x t else ⊥
  ind_inf (U V : Obj X) : ind (U ⊓ V) = ind U ⊓ ind V
  ind_sup (U V : Obj X) : ind (U ⊔ V) = ind U ⊔ ind V

  /- Indicators. -/
  len_ind (U : Obj X) : len (ind U) = len U
  size_sq_ind (U : Obj X) : size (ind U) ^ 2 = len U
  pair_ind (U V : Obj X) : pair (ind U) (ind V) = len (U ⊓ V)
  dist_sq_ind (U V : Obj X) : dist (ind U) (ind V) ^ 2 = dist U V
  gap_ind (U V : Obj X) : gap (ind U) (ind V) = gap U V
  continuous_ind : Continuous (ind : Obj X → X)
  isInd_ind (U : Obj X) : IsInd (ind U)
  ind_cut_one {x : X} (hx : IsInd x) : ind (cut x 1) = x

  /- Integrals. -/
  total_obj : total (Obj X) = rate X
  tail_displ (x : X) (t : ℝ) : (displ 0 x).real (Ici t) = len (cut x t)
  integrable_tail (x : X) : Integrable (tailLen (cut x))
  integrable_gap_cut (x y : X) : Integrable (fun t => gap (cut x t) (cut y t))
  integral_gap_cut (x y : X) : (∫ t, gap (cut x t) (cut y t)) = gap x y
  integrable_dist_cut (x y : X) : Integrable (fun t => dist (cut x t) (cut y t))
  integral_dist_cut (x y : X) : (∫ t, dist (cut x t) (cut y t)) = d1 x y
  /-- Indicator recovery via left zoom, useful for naturality of cuts. -/
  tendsto_clip_cut (x : X) (t : ℝ) :
    Tendsto (fun r : ℝ => clip (shift (dil r x) (1 - r * t)) 0 1) atTop (𝓝 (ind (cut x t)))

export CutTheory (isFil_bounded countable_cut measurable_cut tendsto_cut_top tendsto_cut_bot
  continuousAt_cut cut_inf cut_sup cut_clip ind_inf ind_sup len_ind size_sq_ind
  pair_ind dist_sq_ind gap_ind continuous_ind isInd_ind ind_cut_one total_obj tail_displ
  integrable_tail integrable_gap_cut integral_gap_cut integrable_dist_cut
  integral_dist_cut tendsto_clip_cut)

-- Keep lattice lemmas manual to avoid overlaps.
-- INST_TODO: attr [simp] CutTheory.len_ind CutTheory.size_sq_ind

universe u

/-- Cut calculus on all `Flags`. -/
class CutAPI : Prop where
  cuts (X : Type u) [Flags X] : CutTheory X
instance instCutAPICuts [CutAPI.{u}] (X : Type u) [Flags X] : CutTheory X := CutAPI.cuts X

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.CutLaw ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Escape ===
/-!
# Price metric and escape at infinity

A WBT needn't be tight: e.g. an ultralimit can remember L² sizes
even if rank is identically zero in the limit. Extract the
call price from derivative of squared distance to a moving ideal;
compute the defect at infinity.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [WBT X] {x y z : X}

/-- L² analogue of gap, oriented here like call (`gap y x`). -/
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

/-- One-sided derivative estimate: test with a translate of the minimizer. -/
lemma excess_upper (x y : X) (s : ℝ) :
    excess (shift x s) y ^ 2 ≤ excess x y ^ 2 - 2 * s * gap y x + rate X * s ^ 2 := by
  calc
    _ ≤ dist (shift (y ⊓ x) s) y ^ 2 := pow_le_pow_left₀ (excess_nonneg ..)
      (excess_le_of_le _ (shift_mono s inf_le_right)) _
    _ = _ := by rw [dist_sq_shift, gap_eq, excess]; ring

/-- Other side by reversal (sum of the two oriented squares is squared distance,
varying by the axial formula). -/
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

/-- Escaping part of excess. -/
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
  simpa using (runaway_le x y 0).trans (excess_le ..)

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

/-- Vanishing runaways give approximation between shifts of `x`; thus tightness of `y`. -/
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

/-- Exact accounting for the loss in the area formula. -/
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

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Escape ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Strike ===
/-!
# Scalar strike transform

Finite-measure uniqueness, dominance and second moment.

Includes proof of `StrikeAPI`. Uniqueness is by tail masses via left derivatives.
Under equal-mass and equal-mean assumptions, strike dominance implies superiority
in second moment; strict dominance at any strike makes that superiority strict when
second moments are finite, by the area formula.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Strike

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s t u : ℝ}

lemma payoff (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    Integrable (fun x => max (x - s) 0) μ :=
  (hμ.sub (integrable_const s)).sup (integrable_const 0)

lemma nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ strike μ s :=
  integral_nonneg fun _ => le_max_right ..

lemma ae_le_iff (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    strike μ s = 0 ↔ ∀ᵐ x ∂μ, x ≤ s := by
  rw [strike, integral_eq_zero_iff_of_nonneg (f := fun x => max (x - s) 0)
    (fun _ => le_max_right ..) (payoff hμ _)]
  exact eventually_congr (.of_forall fun _ => max_eq_right_iff.trans sub_nonpos)

/-- Call spread payoff. -/
def spread (s t x : ℝ) := max (x - s) 0 - max (x - t) 0

lemma abs_spread (s t x : ℝ) : |spread s t x| ≤ |t - s| :=
  (abs_max_sub_max_le_abs ..).trans_eq (congrArg abs (by abel))

lemma spread_nonneg (h : s ≤ t) (x : ℝ) : 0 ≤ spread s t x :=
  sub_nonneg.mpr (max_le_max (sub_le_sub_left h x) le_rfl)

lemma spread_eq_zero (h : s ≤ t) {x : ℝ} (hx : x ≤ s) : spread s t x = 0 := by
  rw [spread, max_eq_right (sub_nonpos.mpr hx),
    max_eq_right (sub_nonpos.mpr (hx.trans h)), sub_self]

lemma spread_eq_sub (h : s ≤ t) {x : ℝ} (hx : t ≤ x) : spread s t x = t - s := by
  rw [spread, max_eq_left (sub_nonneg.mpr (h.trans hx)), max_eq_left (sub_nonneg.mpr hx)]
  abel

lemma spread_int (s t : ℝ) : Integrable (spread s t) μ :=
  .of_bound (by unfold spread; fun_prop) _ (.of_forall fun x =>
    by rw [Real.norm_eq_abs]; exact abs_spread s t x)

lemma strike_sub (hμ : Integrable (fun x => x) μ) (s t : ℝ) :
    strike μ s - strike μ t = ∫ x, spread s t x ∂μ :=
  (integral_sub (payoff hμ _) (payoff hμ _)).symm

lemma spread_bounds (h : s ≤ t) :
    (∫ x, spread s t x ∂μ) ∈ Icc (μ.real (Ici t) * (t - s)) (μ.real (Ioi s) * (t - s)) := by
  constructor
  · rw [← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ici]
    apply integral_mono ((integrable_const _).indicator measurableSet_Ici) (spread_int ..)
    intro x
    rw [indicator_apply]
    split_ifs with hx
    · exact (spread_eq_sub h hx).ge
    · exact spread_nonneg h x
  · rw [← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ioi]
    apply integral_mono (spread_int ..) ((integrable_const _).indicator measurableSet_Ioi)
    intro x
    rw [indicator_apply]
    split_ifs with hx
    · exact (le_abs_self _).trans ((abs_spread ..).trans_eq (abs_of_nonneg (sub_nonneg.mpr h)))
    · exact (spread_eq_zero h (not_lt.mp hx)).le

lemma secant (hμ : Integrable (fun t => t) μ) (h : s < t) :
    (strike μ s - strike μ t) / (t - s) ∈ Icc (μ.real (Ici t)) (μ.real (Ioi s)) := by
  rw [strike_sub hμ, mem_Icc, le_div_iff₀ (sub_pos.mpr h), div_le_iff₀ (sub_pos.mpr h)]
  exact spread_bounds h.le

/-- Left derivative up to sign: closed tail mass. -/
lemma slope_left (hμ : Integrable (fun x => x) μ) (t : ℝ) :
    Tendsto (fun s => (strike μ s - strike μ t) / (t - s)) (𝓝[<] t)
      (𝓝 (μ.real (Ici t))) := by
  rw [show μ.real (Ici t) = ∫ x, (Ici t).indicator (fun _ => (1 : ℝ)) x ∂μ from
    by rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one]]
  simp only [strike_sub hμ, ← integral_div]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun s => ((spread_int ..).div_const _).1) _ (integrable_const _)
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    rcases lt_or_ge x t with h | h
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with s hs hs'
      rw [indicator_of_notMem (mt mem_Ici.mp h.not_ge), spread_eq_zero
        (le_of_lt hs) (le_of_lt hs'), zero_div]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_mem (mem_Ici.mpr h), spread_eq_sub (le_of_lt hs) h,
        div_self (sub_pos.mpr hs).ne']
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_div, div_le_one (abs_pos.mpr (sub_pos.mpr hs).ne')]
    exact abs_spread ..

lemma ext (hμ : Integrable (fun t => t) μ) (hν : Integrable (fun t => t) ν)
    (h : ∀ s, strike μ s = strike ν s) :
    μ = ν := by
  apply Measure.ext_of_Ici
  intro t
  rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν)]
  congr 1
  apply tendsto_nhds_unique (slope_left hμ _)
  simpa only [h] using slope_left hν t

lemma continuous (hμ : Integrable (fun t => t) μ) : Continuous (strike μ) := by
  apply LipschitzWith.continuous (K := ⟨μ.real univ, measureReal_nonneg⟩)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq, Real.dist_eq, strike_sub hμ, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, ‖spread s t x‖ ∂μ := norm_integral_le_integral_norm ..
    _ ≤ ∫ _x, |t - s| ∂μ := integral_mono (spread_int ..).norm (integrable_const _)
      (fun x => (Real.norm_eq_abs _).trans_le (abs_spread ..))
    _ = _ := by rw [integral_const, abs_sub_comm]; rfl

omit [IsFiniteMeasure μ] in
lemma strike_map {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) :
    strike (μ.map f) s = ∫ x, max (f x - s) 0 ∂μ :=
  integral_map hf.aemeasurable (by fun_prop)

omit [IsFiniteMeasure μ] in
lemma int_map {f : ℝ → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => x) (μ.map f) :=
  (integrable_map_measure (by fun_prop) hf.aemeasurable).mpr hf

/-- Reflected image. -/
abbrev rev (μ : Measure ℝ) : Measure ℝ := μ.map (fun x => -x)

omit [IsFiniteMeasure μ] in
lemma rev_int (hμ : Integrable (fun x => x) μ) : Integrable (fun x => x) (rev μ) :=
  int_map hμ.neg

lemma put (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    Integrable (fun x => max (-x - s) 0) μ :=
  (hμ.neg.sub (integrable_const s)).sup (integrable_const 0)

lemma put_call (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    strike μ s - strike (rev μ) (-s) = (∫ x, x ∂μ) - μ.real univ * s := by
  rw [strike_map measurable_neg, strike, ← integral_sub (payoff hμ _) (put hμ _),
    ← smul_eq_mul, ← integral_const, ← integral_sub hμ (integrable_const _)]
  apply integral_congr_ae
  filter_upwards with x
  grind

lemma abs_moment (hμ : Integrable (fun x => x) μ) :
    (∫ x, |x| ∂μ) = strike μ 0 + strike (rev μ) 0 := by
  rw [strike_map measurable_neg, strike, ← integral_add (payoff hμ _) (put hμ _)]
  apply integral_congr_ae
  filter_upwards with x
  grind

/-- Twice the symmetrized price; integral over positive strikes gives quadratic moment. -/
def both (μ : Measure ℝ) (s : ℝ) := 2 * (strike μ s + strike (rev μ) s)

lemma both_cont (hμ : Integrable (fun x => x) μ) : Continuous (both μ) :=
  continuous_const.mul ((continuous hμ).add (continuous (rev_int hμ)))

lemma both_nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ both μ s :=
  mul_nonneg (by norm_num) (add_nonneg (nonneg ..) (nonneg ..))

lemma triangle_int (x : ℝ) :
    (∫⁻ s in Ioi 0, ENNReal.ofReal (2 * (|x| - s))) = ENNReal.ofReal (x ^ 2) := by
  calc
    _ = ∫⁻ s in Ioi 0,
        (Ioc 0 |x|).indicator (fun y => ENNReal.ofReal (2 * (|x| - y))) s := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          rw [indicator_apply]
          split_ifs with h
          · rfl
          · have : |x| < s := lt_of_not_ge fun he => h ⟨hs, he⟩
            exact ENNReal.ofReal_of_nonpos (by linarith)
    _ = ENNReal.ofReal (∫ s in Ioc 0 |x|, 2 * (|x| - s)) := by
      rw [lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
      symm
      apply ofReal_integral_eq_lintegral_ofReal
      · exact Continuous.integrableOn_Ioc (by fun_prop)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact mul_nonneg (by norm_num) (sub_nonneg.mpr hs.2)
    _ = _ := by
      rw [← intervalIntegral.integral_of_le (abs_nonneg x),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
      · congr 1
        linarith [sq_abs x]
      · exact continuous_const.intervalIntegrable ..
      · exact continuous_id.intervalIntegrable ..

lemma both_ennreal (hμ : Integrable (fun x => x) μ) (hs : 0 ≤ s) :
    ENNReal.ofReal (both μ s) = ∫⁻ x, ENNReal.ofReal (2 * (|x| - s)) ∂μ := by
  rw [both, strike_map measurable_neg, strike,
    ← integral_add (payoff hμ _) (put hμ _), ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal]
  · apply lintegral_congr
    intro x
    rcases le_total s |x| with h | h
    · congr 1
      grind
    · rw [ENNReal.ofReal_of_nonpos, ENNReal.ofReal_of_nonpos] <;> grind
  · exact ((payoff hμ _).add (put hμ _)).const_mul _
  · exact .of_forall fun _ => mul_nonneg (by norm_num) (add_nonneg
      (le_max_right ..) (le_max_right ..))

/-- Area formula (unnormalized). -/
lemma sq_ennreal (hμ : Integrable (fun x => x) μ) :
    (∫⁻ s in Ioi 0, ENNReal.ofReal (both μ s)) =
      ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ := by
  simp only [← triangle_int]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact both_ennreal hμ (le_of_lt hs)

lemma sq_integrable_iff (hμ : Integrable (fun x => x) μ) :
    Integrable (fun x => x ^ 2) μ ↔ IntegrableOn (both μ) (Ioi 0) := by
  have e : HasFiniteIntegral (fun x => x ^ 2) μ ↔
      HasFiniteIntegral (both μ) (volume.restrict (Ioi 0)) := by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _),
      hasFiniteIntegral_iff_ofReal (.of_forall (both_nonneg μ)), sq_ennreal hμ]
  exact ⟨fun h => ⟨(both_cont hμ).aestronglyMeasurable, e.mp h.2⟩,
    fun h => ⟨by fun_prop, e.mpr h.2⟩⟩

lemma of_sq (hμ : Integrable (fun x => x ^ 2) μ) : Integrable (fun x => x) μ := by
  apply (hμ.add (integrable_const 1)).mono' (by fun_prop)
  filter_upwards with x
  change ‖x‖ ≤ x ^ 2 + 1
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

lemma both_integrable (hμ : Integrable (fun x => x ^ 2) μ) :
    IntegrableOn (both μ) (Ioi 0) := (sq_integrable_iff (of_sq hμ)).mp hμ

lemma sq_integral (hμ : Integrable (fun x => x ^ 2) μ) :
    (∫ x, x ^ 2 ∂μ) = ∫ s in Ioi 0, both μ s := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg x) hμ.1,
    integral_eq_lintegral_of_nonneg_ae (.of_forall (both_nonneg μ)) (both_integrable hμ).1,
    sq_ennreal (of_sq hμ)]

/-- Strict quadratic superiority unless laws coincide. -/
lemma dominance (hμ : Integrable (fun t => t ^ 2) μ) (hν : Integrable (fun t => t ^ 2) ν)
    (h₀ : μ.real univ = ν.real univ) (h₁ : (∫ t, t ∂μ) = ∫ t, t ∂ν)
    (h : ∀ s, strike μ s ≤ strike ν s) :
    μ = ν ∨ (∫ t, t ^ 2 ∂μ) < ∫ t, t ^ 2 ∂ν := by
  have hm := of_sq hμ
  have hn := of_sq hν
  have id (s : ℝ) : both ν s - both μ s =
      2 * ((strike ν s - strike μ s) + (strike ν (-s) - strike μ (-s))) := by
    have e := put_call hm (-s)
    have f := put_call hn (-s)
    rw [h₀, h₁] at e
    rw [neg_neg] at e f
    unfold both
    linarith
  have hg : both μ ≤ both ν := fun s => by linarith [id s, h s, h (-s)]
  rw [sq_integral hμ, sq_integral hν]
  have p := both_integrable hμ
  have q := both_integrable hν
  refine (integral_mono p q hg).eq_or_lt.imp_left fun e => ?_
  have e' := Measure.eqOn_open_of_ae_eq
    ((integral_eq_iff_of_ae_le p q (.of_forall hg)).mp e) isOpen_Ioi
    (both_cont hm).continuousOn (both_cont hn).continuousOn
  have E := e'.closure (both_cont hm) (both_cont hn)
  rw [closure_Ioi] at E
  refine ext hm hn fun s => ?_
  rcases le_total 0 s with r | r
  · linarith [id s, E (mem_Ici.mpr r), h s, h (-s)]
  · have g := id (-s)
    rw [neg_neg] at g
    linarith [E (mem_Ici.mpr (neg_nonneg.mpr r)), h s, h (-s)]

end Strike

lemma strikeAPI : StrikeAPI where
  strike_ext := Strike.ext
  strike_secant h _ _ := Strike.secant h
  strike_dominance := Strike.dominance

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Strike ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Scores ===
section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set MeasureTheory Filter
open scoped unitInterval ENNReal

/-- A distributive sublattice of the rank lattice. -/
structure Patch {L : Type*} [RankLat L] (D : Set L) : Prop where
  bot_mem : ⊥ ∈ D
  top_mem : ⊤ ∈ D
  inf_mem {x y} : x ∈ D → y ∈ D → x ⊓ y ∈ D
  sup_mem {x y} : x ∈ D → y ∈ D → x ⊔ y ∈ D
  distrib {x y z} : x ∈ D → y ∈ D → z ∈ D →
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)

variable {X : Type*} [Flags X]

/-- Flags taking values in D. -/
def supported (D : Set (Obj X)) : Set X := {x | ∀ t, cut x t ∈ D}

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

/-- The event observed for object U (when its indicator belongs to the flat in use). -/
def seen (U : Obj X) : Set (X → ℝ) := {ω | ω (ind U) = 1}

lemma measurableSet_seen (U : Obj X) : MeasurableSet (seen U) :=
  (show Measurable (fun ω : X → ℝ => ω (ind U)) by fun_prop)
    (measurableSet_singleton (1 : ℝ))

/-- Coordinates readable with complements within this flat. -/
def opposables (S : Set X) : Set X := {x ∈ S | ∃ y ∈ S, cadd x y = 0}

/-- Sigma algebra of observations of coordinates having opposites in the flat.
The `ScoreLaw.boolean` property says all these events can be represented, up to
null sets, by `seen` of objects in the patch. -/
abbrev booleanEvents (S : Set X) : MeasurableSpace (X → ℝ) :=
  MeasurableSpace.comap (fun ω (x : opposables S) => ω x) inferInstance

/-- Joint scores at scale c (length units by default, c=1). -/
structure ScoreLaw (S : Set X) (μ : Measure (X → ℝ)) (c : ℝ := 1) : Prop where
  finite : IsFiniteMeasure μ
  mass : μ.real univ = c * rate X
  /- Moments and laws -/
  lp {x} : x ∈ S → MemLp (fun ω => ω x) 2 μ
  integral {x} : x ∈ S → (∫ ω, ω x ∂μ) = c * len x
  integral_mul {x y} : x ∈ S → y ∈ S → (∫ ω, ω x * ω y ∂μ) = c * pair x y
  map_eval {x} : x ∈ S → μ.map (fun ω => ω x) = ENNReal.ofReal c • displ 0 x
  map_diff {x y} : x ∈ S → y ∈ S →
    μ.map (fun ω => ω y - ω x) = ENNReal.ofReal c • displ x y
  /- Arithmetic -/
  ae_zero : ∀ᵐ ω ∂μ, ω 0 = 0
  ae_anchor (t) : ∀ᵐ ω ∂μ, ω (anchor t) = t
  ae_inf {x y} : x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (x ⊓ y) = min (ω x) (ω y)
  ae_sup {x y} : x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (x ⊔ y) = max (ω x) (ω y)
  ae_shift {x} : x ∈ S → ∀ t, ∀ᵐ ω ∂μ, ω (shift x t) = ω x + t
  ae_dil {x} : x ∈ S → ∀ {t : ℝ}, 0 ≤ t → ∀ᵐ ω ∂μ, ω (dil t x) = t * ω x
  ae_cadd {x y} : x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (cadd x y) = ω x + ω y
  ae_chord {x y} : x ∈ S → y ∈ S → ∀ t : I,
    ∀ᵐ ω ∂μ, ω (chord x y t) = (1 - (t : ℝ)) * ω x + t * ω y
  ae_ind {U} : ind U ∈ S → ∀ᵐ ω ∂μ, ω (ind U) = 0 ∨ ω (ind U) = 1
  /- Events -/
  measure_seen {U} : ind U ∈ S → μ.real (seen U) = c * len U
  seen_cut {x} : x ∈ S → ∀ t, seen (cut x t) =ᵐ[μ] {ω | t ≤ ω x}
  seen_bot : seen (⊥ : Obj X) =ᵐ[μ] (∅ : Set _)
  seen_top : seen (⊤ : Obj X) =ᵐ[μ] univ
  seen_inf {U V} : ind U ∈ S → ind V ∈ S → seen (U ⊓ V) =ᵐ[μ] (seen U ∩ seen V : Set _)
  seen_sup {U V} : ind U ∈ S → ind V ∈ S → seen (U ⊔ V) =ᵐ[μ] (seen U ∪ seen V : Set _)
  boolean {A} : MeasurableSet[booleanEvents S] A → ∃ U, ind U ∈ S ∧ seen U =ᵐ[μ] A

/-- Layer integrand for evaluating a function of an object. -/
def layer {X : Type*} [Flags X] (g : Obj X → ℝ) (x : X) (t : ℝ) : ℝ :=
  g (cut x t) - if t ≤ 0 then g ⊤ else 0

/-- Joint score theorem and related compatibilities. -/
class ScoreTheory (X : Type*) [Flags X] : Prop where
  /-- Patch implies flat after metric closure. -/
  patch_flat {D : Set (Obj X)} : Patch D → ConeFlat (supported (closure D))
  /-- Maximal flats carry scores. -/
  scores_scale {S : Set X} : MaxFlat S → ∀ {c}, 0 ≤ c → ∃ μ, ScoreLaw S μ c
  /-- Arbitrary two chains fit a maximal flat. -/
  chains_flat {C D : Set (Obj X)} : IsChain (· ≤ ·) C → IsChain (· ≤ ·) D →
    ∃ S : Set X, MaxFlat S ∧ (∀ U ∈ C, ind U ∈ S) ∧ (∀ U ∈ D, ind U ∈ S)
  /-- Level formula for pairing. -/
  integrable_layer_pair (x y : X) :
    Integrable (layer (fun U => pair (ind U) y) x)
  integral_layer_pair (x y : X) :
    (∫ t, layer (fun U => pair (ind U) y) x t) = pair x y

export ScoreTheory (patch_flat scores_scale chains_flat integrable_layer_pair integral_layer_pair)

universe u
class ScoreAPI : Prop where
  scores (X : Type u) [Flags X] : ScoreTheory X
instance instScoreAPIScores [ScoreAPI.{u}] (X : Type u) [Flags X] : ScoreTheory X := ScoreAPI.scores X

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

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Scores ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.StrikeExist ===
/-!
# Existence of strike law

Construct decreasing quantiles by minimizing the tilts of a convex price curve.
Secant bounds place the tails of their distribution, and identify the
expectations of capped payoffs by subdivision. Pass to uncapped payoffs.

This gives the `PricePair` construction theorem (`law`, `call`, `mean`, etc.).
Next, `Displ` applies this with `C` and `D` the calls in the two orientations in WBT.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

open Strike

/-- Increment formula for the price `C`, via spread payoffs (thus not needing
prior integrability of the coordinate). -/
def Tracks (μ : Measure ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, s < t → C s - C t = ∫ x, spread s t x ∂μ

namespace Tracks

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {C D : ℝ → ℝ} {m s t : ℝ}

lemma reverse (h : Tracks μ C)
    (he : ∀ s, C s - D (-s) = m - μ.real univ * s) :
    Tracks (rev μ) D := by
  intro s t hst
  rw [integral_map measurable_neg.aemeasurable (spread_int ..).1]
  have e : (fun x => spread s t (-x)) = fun x => (t - s) - spread (-t) (-s) x := by
    ext x
    unfold spread
    grind
  rw [e, integral_sub (integrable_const _) (spread_int ..), integral_const,
    ← h _ _ (neg_lt_neg hst), smul_eq_mul]
  have hs := he (-s)
  have ht := he (-t)
  rw [neg_neg] at hs ht
  linarith

/-- Recover integrability of the payoff and exact price by monotone convergence. -/
lemma payoff (h : Tracks μ C) (hc : 0 ≤ C) (ht : Tendsto C atTop (𝓝 0)) (s : ℝ) :
    Integrable (fun x => max (x - s) 0) μ ∧ strike μ s = C s := by
  have e : (∫⁻ x, ENNReal.ofReal (max (x - s) 0) ∂μ) = ENNReal.ofReal (C s) := by
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C s - C n))
        atTop (𝓝 (ENNReal.ofReal (C s))) := by
      simpa [Function.comp_def] using
        ENNReal.tendsto_ofReal ((ht.comp tendsto_natCast_atTop_atTop).const_sub (C s))
    refine tendsto_nhds_unique_of_eventuallyEq
      (lintegral_tendsto_of_tendsto_of_monotone
        (f := fun n x => ENNReal.ofReal (spread s n x))
        (fun n => (spread_int ..).aemeasurable.ennreal_ofReal)
        (.of_forall fun x i j hij => ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl
          (max_le_max (sub_le_sub_left (Nat.cast_le.mpr hij) x) le_rfl)))
        (.of_forall fun x => tendsto_const_nhds.congr' ?_)) hlim ?_
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
      rw [spread, max_eq_right (sub_nonpos.mpr hn), sub_zero]
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop s)] with n hn
      rw [h _ _ hn, ofReal_integral_eq_lintegral_ofReal (spread_int ..)
        (.of_forall (spread_nonneg hn.le))]
  have hp : 0 ≤ᵐ[μ] fun x => max (x - s) 0 := .of_forall fun _ => le_max_right ..
  have hm : AEStronglyMeasurable (fun x => max (x - s) 0) μ := by fun_prop
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hp).mpr (e.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [strike, integral_eq_lintegral_of_nonneg_ae hp hm, e, ENNReal.toReal_ofReal (hc s)]

/-- A telescoping secant test, by iterative error-halving. -/
lemma unique {G V : ℝ → ℝ}
    (h : ∀ s t, s < t → |G s - G t| ≤ (V s - V t) * (t - s))
    (hst : s < t) :
    G s = G t := by
  have k (n : ℕ) (a b : ℝ) (hab : a < b) :
      |G a - G b| ≤ (1 / 2 : ℝ) ^ n * ((V a - V b) * (b - a)) := by
    induction n generalizing a b with
    | zero => simpa using h a b hab
    | succ n ih =>
      calc
        _ ≤ |G a - G ((a + b) / 2)| + |G ((a + b) / 2) - G b| := abs_sub_le ..
        _ ≤ _ := (add_le_add (ih a _ (by linarith)) (ih _ b (by linarith))).trans_eq
          (by rw [pow_succ]; ring)
  have hm := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const _)
    (fun n => k n s t hst)
  simpa [sub_eq_zero] using hm

/-- By telescoping, matching secant bounds give identical increments. -/
lemma of_bounds (h : ∀ s t, s < t → (C s - C t) / (t - s) ∈
    Icc (μ.real (Ioi t)) (μ.real (Ioi s))) :
    Tracks μ C := by
  let G (s : ℝ) := C s - ∫ x, spread s 0 x ∂μ
  have sub (s t : ℝ) : G s - G t = (C s - C t) - ∫ x, spread s t x ∂μ := by
    rw [show spread s t = fun x => spread s 0 x - spread t 0 x from by
      ext; unfold spread; ring, integral_sub (spread_int ..) (spread_int ..)]
    unfold G
    ring
  intro s t hst
  rw [← sub_eq_zero, ← sub, sub_eq_zero]
  apply unique (V := fun s => μ.real (Ioi s)) _ hst
  intro a b hab
  rw [sub]
  have hp := sub_pos.mpr hab
  have hk := h a b hab
  rw [mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp] at hk
  obtain ⟨lo, hi⟩ := spread_bounds (μ := μ) hab.le
  have e : μ.real (Ioi b) * (b - a) ≤ μ.real (Ici b) * (b - a) :=
    mul_le_mul_of_nonneg_right (measureReal_mono Ioi_subset_Ici_self) hp.le
  rw [abs_le]
  constructor <;> linarith [hk.1, hk.2]

end Tracks

/-- Sufficient conditions for the existence of a law of mass `R`, first moment `m`,
with `strike` equal to `C`, and for its reflection equal to `D`. -/
structure PricePair (C D : ℝ → ℝ) (R m : ℝ) : Prop where
  rate : 0 ≤ R
  call_nonneg : 0 ≤ C
  put_nonneg : 0 ≤ D
  anti_call : Antitone C
  anti_put : Antitone D
  parity (s : ℝ) : C s - D (-s) = m - R * s
  cont : Continuous C
  convex : ConvexOn ℝ univ C
  call_tail : Tendsto C atTop (𝓝 0)
  put_tail : Tendsto D atTop (𝓝 0)

namespace PricePair

/-- Minimizer at tilt `r`, for use on the open interval from 0 to `R`. -/
def quant (C : ℝ → ℝ) (r : ℝ) : ℝ :=
  Classical.epsilon fun x => ∀ y, C x + r * x ≤ C y + r * y

def secant (C : ℝ → ℝ) (s t : ℝ) := (C s - C t) / (t - s)

/-- Distribution of minimizers. -/
def law (C : ℝ → ℝ) (R : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 R)).map (quant C)

variable {C D : ℝ → ℝ} {R m r s t : ℝ}

instance : IsFiniteMeasure (law C R) := by unfold law; infer_instance

variable (h : PricePair C D R m)
include h

lemma quant_min (hr : r ∈ Ioo 0 R) :
    ∀ y, C (quant C r) + r * quant C r ≤ C y + r * y := by
  refine Classical.epsilon_spec (p := fun x => ∀ y, C x + r * x ≤ C y + r * y) ?_
  apply (h.cont.add (continuous_const.mul continuous_id')).exists_forall_le' 0
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [cocompact_eq_atBot_atTop, eventually_sup]
  constructor
  · filter_upwards [eventually_le_atBot ((m - C 0) / (R - r))] with x hx
    have hp : 0 ≤ D (-x) := h.put_nonneg _
    linarith [(le_div_iff₀ (sub_pos.mpr hr.2)).mp hx, h.parity x]
  · filter_upwards [eventually_ge_atTop (C 0 / r)] with x hx
    have hp : 0 ≤ C x := h.call_nonneg _
    linarith [(div_le_iff₀ hr.1).mp hx]

lemma quant_anti : AntitoneOn (quant C) (Ioo 0 R) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  linarith [h.quant_min ha (quant C b), h.quant_min hb (quant C a)]

lemma quant_meas : AEMeasurable (quant C) (volume.restrict (Ioo 0 R)) := by
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo
  apply Antitone.measurable
  exact fun a b hab => h.quant_anti a.2 b.2 hab

lemma law_apply {s : Set ℝ} (hs : MeasurableSet s) :
    law C R s = volume (quant C ⁻¹' s ∩ Ioo 0 R) := by
  rw [law, Measure.map_apply_of_aemeasurable h.quant_meas hs,
    Measure.restrict_apply' measurableSet_Ioo]

lemma mass : (law C R).real univ = R := by
  rw [Measure.real, h.law_apply MeasurableSet.univ, preimage_univ, univ_inter,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal h.rate]

lemma secant_mem (hst : s < t) : secant C s t ∈ Icc 0 R := by
  rw [secant, mem_Icc, le_div_iff₀ (sub_pos.mpr hst), div_le_iff₀ (sub_pos.mpr hst)]
  constructor
  · linarith [h.anti_call hst.le]
  · linarith [h.parity s, h.parity t, h.anti_put (neg_le_neg hst.le)]

lemma secant_adj {u : ℝ} (hst : s < t) (htu : t < u) : secant C t u ≤ secant C s t := by
  unfold secant
  rw [← neg_sub (C u), ← neg_sub (C t) (C s), neg_div, neg_div, neg_le_neg_iff]
  exact h.convex.slope_mono_adjacent trivial trivial hst htu

lemma secant_hi (hst : s < t) (hr : r ∈ Ioo 0 R) (hq : quant C r ≤ s) :
    secant C s t ≤ r := by
  rcases hq.eq_or_lt with rfl | hlt
  · rw [secant, div_le_iff₀ (sub_pos.mpr hst)]
    linarith [h.quant_min hr t]
  · refine (h.secant_adj hlt hst).trans ?_
    rw [secant, div_le_iff₀ (sub_pos.mpr hlt)]
    linarith [h.quant_min hr s]

lemma secant_lo (hst : s < t) (hr : r ∈ Ioo 0 R) (hq : t < quant C r) :
    r ≤ secant C s t := by
  refine le_trans ?_ (h.secant_adj hst hq)
  rw [secant, le_div_iff₀ (sub_pos.mpr hq)]
  linarith [h.quant_min hr t]

/-- Secant bounds vs. quantiles imply matching secant bounds as in `Tracks.of_bounds`. -/
lemma tracks : Tracks (law C R) C := by
  apply Tracks.of_bounds
  intro s t hst
  let p := secant C s t
  have hp : p ∈ Icc 0 R := h.secant_mem hst
  constructor
  · have g : law C R (Ioi t) ≤ ENNReal.ofReal p := by
      rw [h.law_apply measurableSet_Ioi,
        ← show volume (Ioc 0 p) = ENNReal.ofReal p from by rw [Real.volume_Ioc, sub_zero]]
      exact measure_mono fun r hr => ⟨hr.2.1, h.secant_lo hst hr.2 hr.1⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top g).trans_eq (ENNReal.toReal_ofReal hp.1)
  · have g : ENNReal.ofReal p ≤ law C R (Ioi s) := by
      rw [h.law_apply measurableSet_Ioi,
        ← show volume (Ioo 0 p) = ENNReal.ofReal p from by rw [Real.volume_Ioo, sub_zero]]
      apply measure_mono
      intro r hr
      have he : r ∈ Ioo 0 R := ⟨hr.1, hr.2.trans_le hp.2⟩
      exact ⟨lt_of_not_ge fun hn => hr.2.not_ge (h.secant_hi hst he hn), he⟩
    exact (ENNReal.toReal_ofReal hp.1).symm.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) g)

lemma tracks_rev : Tracks (rev (law C R)) D :=
  h.tracks.reverse (by rw [h.mass]; exact h.parity)

lemma call (s : ℝ) : strike (law C R) s = C s :=
  (h.tracks.payoff h.call_nonneg h.call_tail s).2

lemma put (s : ℝ) : strike (rev (law C R)) s = D s :=
  (h.tracks_rev.payoff h.put_nonneg h.put_tail s).2

lemma int : Integrable (fun x => x) (law C R) := by
  have hp := (h.tracks.payoff h.call_nonneg h.call_tail 0).1
  have hn := (h.tracks_rev.payoff h.put_nonneg h.put_tail 0).1.comp_measurable measurable_neg
  apply (hp.sub hn).congr
  filter_upwards with x
  change max (x - 0) 0 - max (-x - 0) 0 = x
  grind

lemma mean : (∫ x, x ∂law C R) = m := by
  have e := Strike.put_call h.int 0
  rw [h.call, h.put, h.parity, mul_zero, mul_zero, sub_zero, sub_zero] at e
  exact e.symm

end OAI.NumberTheory.HeckeWeil.AR.PricePair
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.StrikeExist ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Chain ===
/-!
# Chains in one coordinate

Any chain in the object lattice fits among the cuts of a single flag.
Use negative length as the parameter where a given object should occur;
fill in antitonically and left-continuously. Thus also two chains fit in
a common score representation (see `ScoreProof`).
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [Flags X] [CutTheory X]

lemma encode_chain {C : Set (Obj X)} (hc : IsChain (· ≤ ·) C) :
    ∃ x : X, ∀ U ∈ C, cut x (-len U) = U := by
  let D := insert ⊤ C
  have hd : IsChain (· ≤ ·) D := hc.insert fun _ _ _ => .inr le_top
  let S s := {U ∈ D | s ≤ -len U}
  let g s := ⨆ U : S s, U.val
  have ag : Antitone g :=
    fun s _ h => iSup_le fun U => le_iSup (fun V : S s => V.val) ⟨U, U.2.1, h.trans U.2.2⟩
  let f (t : ℝ) := ⨅ s : Iio t, g s.val
  have bound {s t} (h : s < t) : f t ≤ g s := iInf_le (fun a : Iio t => g a.val) ⟨s, h⟩
  have af : Antitone f := fun _ _ h => le_iInf fun s => bound (lt_of_lt_of_le s.2 h)
  have lower {t U} (hu : U ∈ D) (ht : t ≤ -len U) : U ≤ f t :=
    le_iInf fun s => le_iSup (fun V : S s.val => V.val) ⟨U, hu, le_trans (le_of_lt s.2) ht⟩
  have left t : ContinuousWithinAt f (Iic t) t := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have k : Tendsto (fun s : Iio t => g s.val) atTop (𝓝 (f t)) :=
      tendsto_atTop_iInf (fun _ _ h => ag h)
    obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp k ε he).exists
    filter_upwards [Ioc_mem_nhdsLE (show s.val < t from s.2)] with u hu
    rw [dist_comm, dist_rank_of_le (af hu.2)]
    rw [dist_comm, dist_rank_of_le (bound s.2)] at hs
    exact (sub_le_sub (len_mono (bound hu.1)) le_rfl).trans_lt hs
  have k : IsFil f := isFil_bounded f af left (-len (⊤ : Obj X)) 0
    (fun _ h => top_unique (lower (mem_insert _ _) h))
    (by
      intro t ht
      obtain ⟨s, h0, h⟩ := exists_between ht
      apply bot_unique
      refine (bound h).trans (iSup_le fun U => ?_)
      exact False.elim (h0.not_ge (U.2.2.trans (neg_nonpos.mpr (len_nonneg _)))))
  obtain ⟨x, e⟩ := exists_cut f k
  refine ⟨x, fun U hu => ?_⟩
  rw [e]
  refine (eq_of_len (lower (mem_insert_of_mem _ hu) le_rfl) ?_).symm
  by_contra! ne
  obtain ⟨s, h₁, h₂⟩ := exists_between (neg_lt_neg ne)
  have : Nonempty (S s) := ⟨⟨U, mem_insert_of_mem _ hu, h₂.le⟩⟩
  have : Std.Total (α := ↥(S s)) (· ≤ ·) := ⟨fun a b => hd.total a.2.1 b.2.1⟩
  have tg : Tendsto (fun U : S s => U.val) atTop (𝓝 (g s)) :=
    tendsto_atTop_iSup (fun _ _ h => h)
  exact h₁.not_ge ((ge_of_tendsto' (ar_tendsto_len tg).neg fun U => U.2.2).trans
    (neg_le_neg (len_mono (bound h₂))))

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Chain ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Panel ===
/-!
# Supported flags

Flags living in a closed distributive patch form a closed convex cone
closed under lattice operations. For closedness use continuity at
non-atom cuts; for convexity use midpoint approximation by folding.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Closed distributive patch. -/
structure Panel {L : Type*} [RankLat L] (D : Set L) : Prop extends Patch D where
  closed : IsClosed D

lemma Patch.panel_closure {L : Type*} [RankLat L] {D : Set L}
    (h : Patch D) : Panel (closure D) where
  bot_mem := subset_closure h.bot_mem
  top_mem := subset_closure h.top_mem
  inf_mem {x y} hx hy := by
    have q : (x, y) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
    exact Set.MapsTo.closure (t := D) (fun _ p => h.inf_mem (Set.mem_prod.mp p).1 (Set.mem_prod.mp p).2)
      (continuous_fst.inf continuous_snd) q
  sup_mem {x y} hx hy := by
    have q : (x, y) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
    exact Set.MapsTo.closure (t := D) (fun _ p => h.sup_mem (Set.mem_prod.mp p).1 (Set.mem_prod.mp p).2)
      (continuous_fst.sup continuous_snd) q
  distrib {x y z} hx hy hz := by
    have q : (x, y, z) ∈ closure (D ×ˢ D ×ˢ D) := by
      rw [closure_prod_eq, closure_prod_eq]; exact ⟨hx, hy, hz⟩
    have hc : IsClosed {p : L × L × L | p.1 ⊓ (p.2.1 ⊔ p.2.2) =
        p.1 ⊓ p.2.1 ⊔ p.1 ⊓ p.2.2} := isClosed_eq (by fun_prop) (by fun_prop)
    exact closure_minimal (fun _ p => h.distrib (Set.mem_prod.mp p).1 (Set.mem_prod.mp (Set.mem_prod.mp p).2).1 (Set.mem_prod.mp (Set.mem_prod.mp p).2).2) hc q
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
-- Uniform API under the cut calculus even though not every lemma needs it.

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

end OAI.NumberTheory.HeckeWeil.AR.Panel
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Panel ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

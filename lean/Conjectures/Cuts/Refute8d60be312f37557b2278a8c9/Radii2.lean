import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Radii
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.TiltGeometry

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.Moment.Truncated -/
noncomputable section FromC02MomentTruncated

noncomputable section
namespace Conjectures.Bsd.BookModel.Moment

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Set Real Filter
open scoped Topology

def ramp (J a b s : ℝ) : ℝ :=
  exp (max a (min s b) / J) - exp (a / J)

namespace ramp

variable {J a b : ℝ}

lemma nonneg (hJ : 0 < J) (a b s : ℝ) : 0 ≤ ramp J a b s :=
  sub_nonneg.mpr (exp_le_exp.mpr (by gcongr; exact le_max_left ..))

lemma continuous (J a b : ℝ) : Continuous (ramp J a b) := by
  unfold ramp
  fun_prop

lemma le (hJ : 0 < J) (h : a ≤ b) (s : ℝ) :
    ramp J a b s ≤ exp (b / J) :=
  (sub_le_self _ (exp_pos _).le).trans
    (exp_le_exp.mpr (by gcongr; exact max_le h (min_le_right ..)))

lemma norm_le (hJ : 0 < J) (h : a ≤ b) (s : ℝ) :
    ‖ramp J a b s‖ ≤ exp (b / J) :=
  (Real.norm_of_nonneg (nonneg hJ a b s)).trans_le (le hJ h s)

lemma integrable (hJ : 0 < J) (h : a ≤ b) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (ramp J a b) μ :=
  Integrable.of_bound (continuous ..).aestronglyMeasurable _
    (ae_of_all _ (norm_le hJ h))

lemma limit (hJ : 0 < J) (s : ℝ) :
    Tendsto (fun n : ℕ => ramp J (-n) n s) atTop (𝓝 (exp (s / J))) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hneg := tendsto_neg_atTop_atBot.comp hn
  have h := tendsto_exp_atBot.comp (hneg.atBot_div_const hJ)
  rw [← sub_zero (exp _)]
  refine (tendsto_const_nhds.sub h).congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop s),
    hneg.eventually (eventually_le_atBot s)] with n hs hs'
  change -(n:ℝ) ≤ s at hs'
  rw [ramp, min_eq_left hs, max_eq_right hs']
  rfl

lemma mul (hJ : 0 < J) (h : a ≤ b) (s t : ℝ) :
    ramp J a b s * ramp J a b t ≤ ramp J (a+a) (b+b) (s+t) := by
  rcases le_total s a with hs|hs
  · rw [ramp, max_eq_left (le_trans (min_le_left ..) hs), sub_self, zero_mul]
    exact nonneg hJ ..
  rcases le_total t a with ht|ht
  · rw [mul_comm, ramp, max_eq_left (le_trans (min_le_left ..) ht), sub_self, zero_mul]
    exact nonneg hJ ..
  let x := min s b
  let y := min t b
  have hx : a ≤ x := le_min hs h
  have hy : a ≤ y := le_min ht h
  have hxy : x + y ≤ min (s+t) (b+b) := le_min
    (add_le_add (min_le_left ..) (min_le_left ..))
    (add_le_add (min_le_right ..) (min_le_right ..))
  unfold ramp
  rw [max_eq_right hx, max_eq_right hy]
  apply le_trans (b := exp ((x+y)/J) - exp ((a+a)/J))
  · rw [add_div, add_div, exp_add, exp_add]
    have h₁ : exp (a/J) ≤ exp (x/J) := by gcongr
    have h₂ : exp (a/J) ≤ exp (y/J) := by gcongr
    linear_combination exp (a/J) * h₁ + exp (a/J) * h₂
  · gcongr
    exact hxy.trans (le_max_right ..)

private def prim (J s t : ℝ) :=
  exp (min s t / J) + exp (t / J) / J * max (s-t) 0

private def kernel (J s t : ℝ) :=
  exp (t / J) / J ^ 2 * max (s-t) 0

private lemma deriv (J s t : ℝ) :
    HasDerivAt (prim J s) (kernel J s t) t := by
  have left (h : t ≤ s) : HasDerivWithinAt (prim J s) (kernel J s t) (Iic s) t := by
    have eq (u : ℝ) (hu : u ≤ s) : prim J s u =
        exp (u/J) + exp (u/J)/J * (s-u) := by
      rw [prim, min_eq_right hu, max_eq_left (sub_nonneg.mpr hu)]
    have d := ((hasDerivAt_id' t).div_const J).exp
    have k := d.add ((d.div_const J).mul ((hasDerivAt_id' t).const_sub s))
    apply HasDerivWithinAt.congr _ eq (eq t h)
    rw [kernel, max_eq_left (sub_nonneg.mpr h)]
    convert k.hasDerivWithinAt using 1
    ring
  have right (h : s ≤ t) : HasDerivWithinAt (prim J s) (kernel J s t) (Ici s) t := by
    have eq (u : ℝ) (hu : s ≤ u) : prim J s u = exp (s/J) := by
      rw [prim, min_eq_left hu, max_eq_right (sub_nonpos.mpr hu), mul_zero, add_zero]
    rw [kernel, max_eq_right (sub_nonpos.mpr h), mul_zero]
    exact (hasDerivWithinAt_const ..).congr eq (eq t h)
  rcases lt_trichotomy t s with h|h|h
  · exact (left h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((left h.le).union (right h.ge)).hasDerivAt (by simp)
  · exact (right h.le).hasDerivAt (Ici_mem_nhds h)

private lemma formula (J : ℝ) (h : a ≤ b) (s : ℝ) :
    ramp J a b s =
      exp (a/J)/J * max (s-a) 0 - exp (b/J)/J * max (s-b) 0 +
        ∫ t in Ioc a b, kernel J s t := by
  have hc : Continuous (kernel J s) := by unfold kernel; fun_prop
  rw [← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv J s t)
      (hc.intervalIntegrable ..)]
  unfold ramp prim
  rcases le_total a s with ha|ha
  · rw [max_eq_right (le_min ha h), min_eq_right ha]; ring
  · rw [min_eq_left ha, min_eq_left (ha.trans h), max_eq_left ha]; ring

variable {Z : Type*} [WBT Z] [LawTheory Z]

private lemma kernel_int (J a b : ℝ) (x y : Z) :
    Integrable (Function.uncurry (kernel J))
      ((displ x y).prod (volume.restrict (Ioc a b))) := by
  let c := fun t : ℝ => exp (t/J) / J^2
  have hc : Continuous c := by unfold c; fun_prop
  have hi : IntegrableOn c (Ioc a b) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj : IntegrableOn (fun t => c t * t) (Ioc a b) :=
    (hc.mul continuous_id').integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have eq : Function.uncurry (kernel J) =
      fun z => max (z.1 * c z.2 - c z.2 * z.2) 0 := by
    funext z
    have hz : 0 ≤ c z.2 := by unfold c; positivity
    change c z.2 * max _ _ = _
    rw [mul_max_of_nonneg _ _ hz, mul_zero, mul_sub, mul_comm _ z.1]
  rw [eq]
  exact (((displ_int x y).mul_prod hi).sub (hj.comp_snd _)).sup (integrable_const 0)

end ramp

def part {Z : Type*} [WBT Z] (J a b : ℝ) (x y : Z) : ℝ :=
  ∫ s, ramp J a b s ∂displ x y

def callOp (J a b : ℝ) (C : ℝ → ℝ) : ℝ :=
  exp (a/J)/J * C a - exp (b/J)/J * C b +
    ∫ t in a..b, exp (t/J) / J^2 * C t

variable {J a b : ℝ} {Z : Type*} [WBT Z] [LawTheory Z]

lemma part_eq (J : ℝ) (h : a ≤ b) (x y : Z) :
    part J a b x y = callOp J a b (call x y) := by
  have i (t : ℝ) : Integrable (fun s => exp (t/J)/J * max (s-t) 0) (displ x y) :=
    (((displ_int x y).sub (integrable_const t)).sup (integrable_const 0)).const_mul _
  have k := ramp.kernel_int J a b x y
  unfold part callOp
  simp_rw [ramp.formula J h]
  rw [integral_add]
  swap; · exact (i a).sub (i b)
  swap; · exact k.integral_prod_left
  rw [integral_sub (i a) (i b),
    integral_integral_swap k, intervalIntegral.integral_of_le h]
  simp only [ramp.kernel, integral_const_mul, ← displ_call, strike]

lemma continuous_callOp (J a b : ℝ) {X : Type*} [TopologicalSpace X]
    {C : X → ℝ → ℝ} (h : Continuous (Function.uncurry C)) :
    Continuous (fun x => callOp J a b (C x)) := by
  have hc (t : ℝ) : Continuous (fun x => C x t) :=
    h.comp (continuous_id.prodMk continuous_const)
  unfold callOp
  apply ((continuous_const.mul (hc a)).sub (continuous_const.mul (hc b))).add
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (((continuous_snd.div_const _).rexp).div_const _).mul h

lemma continuous_part (J : ℝ) (h : a ≤ b) :
    Continuous (fun p : Z × Z => part J a b p.1 p.2) := by
  simp_rw [part_eq J h]
  apply continuous_callOp
  exact continuous_call.comp
    ((continuous_fst.fst).prodMk ((continuous_fst.snd).prodMk continuous_snd))

private lemma interval (J a b : ℝ) {C : ℝ → ℝ} (h : Continuous C) :
    IntervalIntegrable (fun t => exp (t/J) / J^2 * C t) volume a b := by
  apply Continuous.intervalIntegrable
  fun_prop

private lemma callOp_add (J a b : ℝ) {C D : ℝ → ℝ} (h : Continuous C) (k : Continuous D) :
    callOp J a b (C + D) = callOp J a b C + callOp J a b D := by
  unfold callOp
  simp_rw [Pi.add_apply, mul_add]
  rw [intervalIntegral.integral_add (interval J a b h) (interval J a b k)]
  ring

private lemma callOp_smul (J a b c : ℝ) (C : ℝ → ℝ) :
    callOp J a b (c • C) = c * callOp J a b C := by
  unfold callOp
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  rw [intervalIntegral.integral_const_mul]
  ring

lemma callOp_combo (J a b c d : ℝ) {C D : ℝ → ℝ}
    (h : Continuous C) (k : Continuous D) :
    callOp J a b (fun t => c * C t + d * D t) =
      c * callOp J a b C + d * callOp J a b D := by
  change callOp J a b (c • C + d • D) = _
  rw [callOp_add, callOp_smul, callOp_smul]
  · exact h.const_smul _
  · exact k.const_smul _

omit [LawTheory Z] in
lemma part_nonneg (hJ : 0 < J) (a b : ℝ) (x y : Z) :
    0 ≤ part J a b x y :=
  integral_nonneg (ramp.nonneg hJ a b)

lemma part_le (hJ : 0 < J) (h : a ≤ b) {x y : Z} {Q : ℝ}
    (k : ∀ t, call x y t ≤ J * exp (-t/J) * Q) :
    part J a b x y ≤ (1 + (b-a)/J)*Q := by
  have aux (t : ℝ) : exp (t/J) / J * call x y t ≤ Q := by
    refine (mul_le_mul_of_nonneg_left (k t) (by positivity : 0 ≤ exp (t/J) / J)).trans_eq ?_
    rw [neg_div, exp_neg]
    field_simp
  rw [part_eq J h, callOp]
  have hc : Continuous (call x y) :=
    continuous_call.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have si : (∫ t in a..b, exp (t/J) / J^2 * call x y t) ≤ ∫ _ in a..b, Q/J := by
    refine intervalIntegral.integral_mono h (interval J a b hc) intervalIntegrable_const ?_
    intro t
    linear_combination (1/J) * aux t
  rw [intervalIntegral.integral_const, smul_eq_mul] at si
  linear_combination aux a + exp (b/J) / J * call_nonneg x y b + si

lemma fatou_le {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {f : ℝ → ℝ} {g : ι → ℝ → ℝ} {μ : Measure ℝ} {C : ℝ}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (lim : ∀ t, Tendsto (fun i => g i t) l (𝓝 (f t)))
    (hn : ∀ i t, 0 ≤ g i t)
    (bound : ∃ᶠ i in l, Integrable (g i) μ ∧ ∫ t, g i t ∂μ ≤ C) :
    Integrable f μ ∧ ∫ t, f t ∂μ ≤ C := by
  have hC : 0 ≤ C := by
    obtain ⟨i,_,le⟩ := bound.exists
    exact (integral_nonneg (hn i)).trans le
  have fn : 0 ≤ᵐ[μ] f := ae_of_all _ fun t =>
    ge_of_tendsto' (lim t) (fun i => hn i t)
  have hlim (t : ℝ) := (ENNReal.tendsto_ofReal (lim t)).liminf_eq
  have h : (∫⁻ t, ENNReal.ofReal (f t) ∂μ) ≤ ENNReal.ofReal C := by
    simp_rw [← hlim]
    refine (lintegral_liminf_le (fun i => (hg i).measurable.ennreal_ofReal)).trans ?_
    refine liminf_le_of_frequently_le (bound.mono ?_)
    rintro i ⟨hi,le⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hn i))]
    exact ENNReal.ofReal_le_ofReal le
  have hi := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable fn).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  rw [← ofReal_integral_eq_lintegral_ofReal hi fn, ENNReal.ofReal_le_ofReal_iff hC] at h
  exact ⟨hi,h⟩

lemma mgf_of_part_le (hJ : 0 < J) {x y : Z} {Q : ℝ}
    (h : ∀ a b, a ≤ b → part J a b x y ≤ Q) :
    Integrable (fun t => exp (t/J)) (displ x y) ∧
      (∫ t, exp (t/J) ∂(displ x y)) ≤ Q := by
  refine fatou_le (by fun_prop) (fun _ => ramp.continuous ..) (ramp.limit hJ)
    (fun _ => ramp.nonneg hJ _ _) (Frequently.of_forall (fun n => ?_))
  have hn : -(n:ℝ) ≤ n := neg_le_self (Nat.cast_nonneg _)
  exact ⟨ramp.integrable hJ hn _, h _ _ hn⟩

end Conjectures.Bsd.BookModel.Moment

end
end FromC02MomentTruncated

/- C02.Moment.MomentSquare -/
noncomputable section FromC02MomentMomentSquare

noncomputable section
namespace Conjectures.Bsd.BookModel.Moment

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.HeckeWeil.G Optics MeasureTheory Set

variable {J a b : ℝ} {F : Frame} {W : Web F} [Lat W] {A : F}
variable [DisplAPI.{1}]

private lemma pure_square [ProductDisplAPI.{1}] [AllTight W] [TrivialCenter W]
    (hJ : 0 < J) (h : a ≤ b) (x y : W A) :
    part J a b x y ^ 2 ≤ part J (a+a) (b+b) ((Web.ten _ x x)) ((Web.ten _ y y)) := by
  unfold part
  rw [displ_ten_pair, Measure.conv,
    integral_map (by fun_prop) (ramp.continuous ..).aestronglyMeasurable,
    sq, ← integral_prod_mul]
  have i := ramp.integrable hJ h (displ x y)
  refine integral_mono (i.mul_prod i) ?_ (fun z => ramp.mul hJ h z.1 z.2)
  exact Integrable.of_bound ((ramp.continuous ..).comp
    (continuous_fst.add continuous_snd)).aestronglyMeasurable _
      (ae_of_all _ fun z => ramp.norm_le hJ (add_le_add h h) _)

private def curves (x y : Bnd (W A)) (p : Hue W) (t : ℝ) : ℝ :=
  p A y - p A (y ⊓ shift x t)

private def eval (J a b : ℝ) (x y : Bnd (W A)) (p : Hue W) : ℝ :=
  callOp J a b (curves x y p)

variable [RevalAPI.{1}]

private lemma curves_eq (x y : Bnd (W A)) (p : prism W) :
    curves x y p.val = call (see p x) (see p y) := by
  funext t
  rw [call, gap, ← seeShift, ← seeInf, seeLen, seeLen]
  rfl

private lemma curves_lip (x y : Bnd (W A)) {p : Hue W} (hp : p ∈ prism W) :
    LipschitzWith 1 (curves x y p) := by
  rw [curves_eq x y ⟨p,hp⟩]
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simpa [Real.dist_eq, Lat.rate_one] using
    call_slope (see ⟨p,hp⟩ x) (see ⟨p,hp⟩ y) s t

set_option maxHeartbeats 1000000 in
private lemma continuous_eval (J a b : ℝ) (x y : Bnd (W A)) :
    ContinuousOn (eval J a b x y) (prism W) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_callOp J a b (C := fun p : prism W => curves x y p.val) ?_
  refine continuous_prod_of_continuous_lipschitzWith' (fun p : prism W × ℝ => curves x y p.1.val p.2) 1
    (fun p => curves_lip x y p.property) ?_
  intro t
  change Continuous (fun p : prism W => p.val A y - p.val A (y ⊓ shift x t))
  have c (z : Bnd (W A)) : Continuous (fun p : prism W => p.val A z) :=
    (continuous_apply z).comp ((continuous_apply A).comp continuous_subtype_val)
  exact (c _).sub (c _)

private lemma combo_eval (J a b : ℝ) (x y : Bnd (W A))
    {p q : Hue W} (hp : p ∈ prism W) (hq : q ∈ prism W) (c d : ℝ) :
    eval J a b x y (c • p + d • q) =
      c * eval J a b x y p + d * eval J a b x y q := by
  have e : curves x y (c • p + d • q) =
      fun t => c * curves x y p t + d * curves x y q t := by
    funext t
    simp only [curves, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  unfold eval
  rw [e, callOp_combo _ _ _ _ _ (curves_lip x y hp).continuous (curves_lip x y hq).continuous]

omit [DisplAPI] [RevalAPI] in
private lemma sq_combo {x y u v c d : ℝ}
    (hx : x^2 ≤ u) (hy : y^2 ≤ v) (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : c+d = 1) :
    (c*x + d*y)^2 ≤ c*u + d*v := by
  linear_combination c*hx + d*hy + c*d*(sq_nonneg (x-y)) + (c*x^2+d*y^2)*hs

variable [ProductDisplAPI.{1}]

omit [ProductDisplAPI] in
private lemma eval_see (J : ℝ) (h : a ≤ b) (x y : Bnd (W A)) (p : prism W) :
    eval J a b x y p.val = part J a b (see p x) (see p y) := by
  rw [eval, curves_eq, part_eq J h]

private lemma eval_square (hJ : 0 < J) (h : a ≤ b) (x y : Bnd (W A))
    {p : Hue W} (hp : p ∈ prism W) :
    eval J a b x y p ^ 2 ≤ eval J (a+a) (b+b) (cappedTen x x) (cappedTen y y) p := by
  let S := {q | q ∈ prism W ∧
    eval J a b x y q ^ 2 ≤ eval J (a+a) (b+b) (cappedTen x x) (cappedTen y y) q}
  have cl : IsClosed S := (closed_prism W).isClosed_le
    ((continuous_eval _ _ _ _ _).pow 2) (continuous_eval _ _ _ _ _)
  have cv : Convex ℝ S := by
    rintro q ⟨hq,k⟩ r ⟨hr,l⟩ c d hc hd hs
    refine ⟨convex_prism W hq hr hc hd hs, ?_⟩
    rw [combo_eval _ _ _ _ _ hq hr, combo_eval _ _ _ _ _ hq hr]
    exact sq_combo k l hc hd hs
  suffices prism W ⊆ S from (this hp).2
  rw [← closure_convexHull_extremePoints (compact_prism W) (convex_prism W)]
  refine closure_minimal (convexHull_min ?_ cv) cl
  intro q he
  refine ⟨he.1, ?_⟩
  let r : prism W := ⟨q,he.1⟩
  have := (focused_extreme r he).center
  rw [eval_see J h x y r, eval_see J (add_le_add h h) _ _ r, seeTen, seeTen]
  exact pure_square hJ h ..

variable [AllTight W]

omit [ProductDisplAPI] [RevalAPI] [AllTight W] in
private lemma eval_orig (J : ℝ) (h : a ≤ b) (x y : Bnd (W A)) :
    eval J a b x y (original W).val = part J a b x.val y.val := by
  rw [part_eq J h]
  rfl

private lemma square_closed {X Y : Type 1} [WBT X] [WBT Y] [LawTheory X] [LawTheory Y]
    (h : a ≤ b) (J : ℝ) (f : X → Y) (hf : Continuous f) :
    IsClosed {p : X × X | part J a b p.1 p.2 ^ 2 ≤
      part J (a+a) (b+b) (f p.1) (f p.2)} := by
  have h₁ := (continuous_part (Z := X) J h).pow 2
  have h₂ : Continuous (fun p : X × X => (f p.1, f p.2)) :=
    (hf.comp continuous_fst).prodMk (hf.comp continuous_snd)
  have h₃ := (continuous_part (Z := Y) J (add_le_add h h)).comp h₂
  exact isClosed_le h₁ h₃

set_option maxHeartbeats 1000000 in
theorem part_square (hJ : 0 < J) (h : a ≤ b) (x y : W A) :
    part J a b x y ^ 2 ≤ part J (a+a) (b+b) ((Web.ten _ x x)) ((Web.ten _ y y)) := by
  have d : DenseRange (fun z : Bnd (W A) => z.val) := by
    intro z
    have b : {t | Capped t} ⊆ range (fun u : Bnd (W A) => u.val) :=
      fun t ht => ⟨⟨t,ht⟩,rfl⟩
    exact closure_mono b (bt_tight z)
  refine d.induction_on₂ (p := fun x y => part J a b x y ^ 2 ≤
    part J (a+a) (b+b) ((Web.ten _ x x)) ((Web.ten _ y y))) ?_ ?_ x y
  · exact square_closed (X := W A) (Y := W (F.box A A)) h J
      (fun z => W.ten z z) (Web.continuous_gten continuous_id continuous_id)



  · intro u v
    have k := eval_square hJ h u v (original W).property
    rw [eval_orig J h, eval_orig J (add_le_add h h)] at k
    exact k

end Conjectures.Bsd.BookModel.Moment

end
end FromC02MomentMomentSquare

/- C02.Moment.Error -/
noncomputable section FromC02MomentError

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Moment.Desk

open Filter
open scoped Topology

variable {X Y : Plate} {D : Desk X Y}
variable {x x' a : X} {y y' : Y} {J J' K K' : ℝ}

variable [D.Laws]

lemma Good.le_q (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    D.v x + D.rev.v y ≤ D.q x y J :=
  le_of_tendsto (hx.q_lim hy)
    ((eventually_ge_atTop J).mono fun _ hj => hx.q_anti hy hJ hj)

lemma Good.le_T (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    D.v x + D.rev.v y ≤ D.T x y J :=
  (hx.le_q hy hJ).trans (hx.q_le_T hy hJ)

lemma Good.err_nonneg (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    0 ≤ D.err x y J :=
  mul_nonneg hJ.le (sub_nonneg.mpr (hx.le_T hy hJ))

lemma Align.v_eq (p : D.Align x y) : D.v x + D.rev.v y = 0 :=
  tendsto_nhds_unique (p.good.T_lim p.rev.good)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ h => (p.T_eq h).symm))

lemma Align.err_eq (p : D.Align x y) (hJ : 0 < J) : D.err x y J = 0 := by
  rw [err, p.v_eq, p.T_eq hJ, sub_zero, mul_zero]

lemma Control.abs_v_le (hx : D.Control K x) (hy : D.rev.Control K y) :
    |D.v x + D.rev.v y| ≤ 6*K :=
  le_of_tendsto (hx.good.T_lim hy.good).abs
    ((eventually_ge_atTop 2).mono fun _ => hx.abs_T_le hy)

lemma Control.abs_q_le (hx : D.Control K x) (hy : D.rev.Control K y) (hJ : 2 ≤ J) :
    |D.q x y J| ≤ 6*K :=
  abs_le.mpr
    ⟨(abs_le.mp (hx.abs_v_le hy)).1.trans (hx.good.le_q hy.good (zero_lt_two.trans_le hJ)),
      (hx.good.q_le_T hy.good (zero_lt_two.trans_le hJ)).trans (abs_le.mp (hx.abs_T_le hy hJ)).2⟩

lemma Control.err_add (hx : D.Control K x) (hy : D.rev.Control K y) (hJ : 2 ≤ J) :
    |D.err x y J - (D.err x Y.o J + D.err X.o y J)| ≤ 48*K := by
  have h := hx.abs_rect_le (D.control_o hx.one) hy (D.rev.control_o hx.one) hJ
  rw [rect, D.align_o.err_eq (zero_lt_two.trans_le hJ), add_zero,
    sub_sub, add_comm (D.err X.o y J)] at h
  exact h

lemma Control.err_le (hx : D.Control K x) (hy : D.rev.Control K y) (hJ : 2 ≤ J) :
    D.err x y J ≤ 48*K + (D.err x Y.o J + D.err X.o y J) :=
  sub_le_iff_le_add.mp (abs_le.mp (hx.err_add hy hJ)).2

lemma Align.err_le (p : D.Align x y) (hx : D.Control K x)
    (hy : D.rev.Control K y) (hJ : 2 ≤ J) : D.err x Y.o J ≤ 48*K := by
  have jp := zero_lt_two.trans_le hJ
  have h := (abs_le.mp (hx.err_add hy hJ)).1
  rw [p.err_eq jp, zero_sub, neg_le_neg_iff] at h
  exact (le_add_of_nonneg_right (D.good_o.err_nonneg p.rev.good jp)).trans h

lemma Align.gen (p : D.Align x y) : D.Gen x := by
  obtain ⟨k,hx,hy⟩ := (p.good.control.and p.rev.good.control).exists
  exact ⟨p.good, _, (eventually_ge_atTop 2).mono fun _ => p.err_le hx hy⟩

lemma gen_o (D : Desk X Y) [D.Laws] : D.Gen X.o := D.align_o.gen

lemma Gen.err_bounded (hx : D.Gen x) (hy : D.rev.Gen y) :
    ∃ C, ∀ᶠ J in atTop, D.err x y J ≤ C := by
  obtain ⟨k,hxk,hyk⟩ := (hx.toGood.control.and hy.toGood.control).exists
  obtain ⟨c,hc⟩ := hx.bounded
  obtain ⟨d,hd⟩ := hy.bounded
  refine ⟨48*k + (c+d), ?_⟩
  filter_upwards [eventually_ge_atTop 2, hc, hd] with J hJ hc hd
  rw [rev_err] at hd
  exact (hxk.err_le hyk hJ).trans (add_le_add le_rfl (add_le_add hc hd))

lemma Good.qerr_le (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    J * (D.q x y J - (D.v x + D.rev.v y)) ≤ D.err x y J :=
  mul_le_mul_of_nonneg_left (sub_le_sub (hx.q_le_T hy hJ) le_rfl) hJ.le

lemma Good.T_le_R_mul_q (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    D.T x y J ≤ D.R x y J * D.q x y J := by
  have hp := hx.R_pos hy hJ
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hp.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hp.ne'] at h
  rw [T, q, mul_left_comm (D.R x y J)]
  exact mul_le_mul_of_nonneg_left h hJ.le

lemma Good.err_le (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    D.err x y J ≤ J * (D.q x y J - (D.v x + D.rev.v y)) + D.T x y J * D.q x y J := by
  have h := mul_le_mul_of_nonneg_left (hx.T_le_R_mul_q hy hJ) hJ.le
  rw [err,T]
  rw [T] at h
  linear_combination h

lemma Control.err_le_qerr (hx : D.Control K x) (hy : D.rev.Control K y) (hJ : 2 ≤ J) :
    D.err x y J ≤ J * (D.q x y J - (D.v x + D.rev.v y)) + (6*K)^2 := by
  refine (hx.good.err_le hy.good (zero_lt_two.trans_le hJ)).trans (add_le_add le_rfl ?_)
  apply (le_abs_self _).trans
  rw [abs_mul, sq]
  exact mul_le_mul (hx.abs_T_le hy hJ) (hx.abs_q_le hy hJ)
    (abs_nonneg _) (mul_nonneg (by norm_num) hx.pos.le)

lemma Gen.qerr_bounded (hx : D.Gen x) :
    ∃ C, ∀ᶠ J in atTop, J * (D.q x Y.o J - D.v x) ≤ C := by
  obtain ⟨c,h⟩ := hx.bounded
  refine ⟨c, ?_⟩
  filter_upwards [eventually_gt_atTop 0, h] with J hJ h
  exact le_trans (by simpa only [v_o, add_zero] using hx.toGood.qerr_le D.rev.good_o hJ) h

lemma Good.gen (hx : D.Good x) {C : ℝ}
    (h : ∀ᶠ J in atTop, J * (D.q x Y.o J - D.v x) ≤ C) : D.Gen x := by
  obtain ⟨k,hk⟩ := hx.control.exists
  refine ⟨hx, C + (6*k)^2, ?_⟩
  filter_upwards [eventually_ge_atTop 2, h] with J hJ h
  have he := hk.err_le_qerr (D.rev.control_o hk.one) hJ
  rw [v_o, add_zero] at he
  exact he.trans (add_le_add h le_rfl)

lemma Gen.lift (hx : D.Gen x) (t : ℝ) : D.Gen (X.lift x t) := by
  obtain ⟨c,h⟩ := hx.qerr_bounded
  apply (hx.toGood.lift t).gen (C := c)
  filter_upwards [eventually_gt_atTop 0, h] with J hJ h
  rwa [hx.toGood.q_lift D.rev.good_o hJ, hx.toGood.v_lift, add_sub_add_right_eq_sub]

lemma Good.qerr_le_of_speed (hx : D.Good x) {C : ℝ} (hJ : 0 < J)
    (h : ∀ H, J ≤ H → D.q x Y.o J ≤ D.q x Y.o H + C / J) :
    J * (D.q x Y.o J - D.v x) ≤ C := by
  have hv := ge_of_tendsto (hx.q_v.add_const (C/J))
    ((eventually_ge_atTop J).mono h)
  rwa [add_comm, ← sub_le_iff_le_add, le_div_iff₀ hJ, mul_comm] at hv

lemma control_of_bounds (D : Desk X Y) [D.Laws] {b : ℝ} (hb : 0 ≤ b)
    {x : X} (lo : X.lift X.o (-b) ≤ x) (hi : x ≤ X.lift X.o b) :
    D.Control (Real.exp (2*b)) x := by
  have he : Real.exp (b / (1/2)) = Real.exp (2*b) :=
    congrArg Real.exp (by ring)
  have hp := D.align_o.lift (-b)
  rw [neg_neg] at hp
  have hj : (0:ℝ) < 1/2 := by norm_num
  refine ⟨Real.one_le_exp (mul_nonneg zero_le_two hb), (D.fair_o.lift b).down hi, ?_,
    _, _, lo, hp, ?_⟩
  · refine ((D.fair_o.lift b).R_mono D.rev.fair_o hj hi le_rfl).trans_eq ?_
    rw [R_lift_left _ hj, D.align_o.R_eq hj, mul_one, he]
  · rw [R_lift_right _ hj, D.align_o.R_eq hj, mul_one, he]

lemma Align.rawCall_le (p : D.Align x y) (ha : D.Good a) (hJ : 0 < J) (t : ℝ) :
    D.rawCall x a t ≤ J * (Real.exp (-t/J) * D.R a y J) := by
  rw [rawCall, ← Plate.path]
  calc
    _ = D.v (X.path x a t) + D.rev.v y := by rw [← neg_eq_of_add_eq_zero_right p.v_eq]; rfl
    _ ≤ D.T (X.path x a t) y J := (p.good.path ha t).le_T p.rev.good hJ
    _ ≤ _ := by
      have h := p.left.sub_path ha.fair p.right hJ t
      rw [p.R_eq hJ, add_comm, ← sub_le_iff_le_add] at h
      exact mul_le_mul_of_nonneg_left h hJ.le

end Conjectures.Bsd.BookModel.Moment.Desk

end
end
end FromC02MomentError

/- C02.Moment.Pressure -/
noncomputable section FromC02MomentPressure

section
noncomputable section
namespace Conjectures.Bsd.BookModel.Moment
open Conjectures.Bsd.SeedC03.HeckeWeil.G Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Filter
open scoped Topology

variable {F : Frame} {X Y : F → Plate}
variable {W V : Web F} [Lat W] [AllTight W] [Lat V] [AllTight V]

structure Tilt (W : Web F) [Lat W] where
  web : Web F
  [lat : Lat web]
  [tight : AllTight web]
  see {A} : W A → web A
  continuous (A) : Continuous (@see A)
  zero (A) : see (0 : W A) = 0
  shift {A} (x : W A) (t : ℝ) : see (shift x t) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.shift (see x) t
  inf {A} (x y : W A) : see (x ⊓ y) = see x ⊓ see y
  sup {A} (x y : W A) : see (x ⊔ y) = see x ⊔ see y
  ten {A B} (x : W A) (y : W B) : see ((Web.ten _ x y)) = (Web.ten _ (see x) (see y))
  stack {A B C} (s : Split W A B C) (x y) :
    len (see (s.stack x y)) = s.p * len (see x) + (1-s.p) * len (see y)

instance tiltLat {U : Web F} [Lat U] (t : Tilt U) : Lat t.web := t.lat
instance tiltTight {U : Web F} [Lat U] (t : Tilt U) : AllTight t.web := t.tight

namespace Tilt

def refl (W : Web F) [Lat W] [AllTight W] : Tilt W where
  web := W
  see x := x
  continuous _ := continuous_id
  zero _ := rfl
  shift _ _ := rfl
  inf _ _ := rfl
  sup _ _ := rfl
  ten _ _ := rfl
  stack s := s.stack_len

def Pair (f g : Tilt W) : Prop :=
  ∀ ⦃A⦄ (x : W A), len (f.see x) + len (g.see x) = len x + len x

lemma displ_refl {A} (x y : W A) :
    displ ((refl W).see x) ((refl W).see y) = displ x y := rfl

lemma dist_refl {A} (x y : W A) :
    dist ((refl W).see x) ((refl W).see y) = dist x y := rfl

lemma pair_refl (W : Web F) [Lat W] [AllTight W] : (refl W).Pair (refl W) := fun _ _ => rfl

section
variable {f g : Tilt W}

omit [AllTight W]

lemma Pair.symm (e : f.Pair g) : g.Pair f :=
  fun _ x => (add_comm ..).trans (e x)

lemma Pair.call_le (e : f.Pair g) {A} (x y : W A) (t : ℝ) :
    call (f.see x) (f.see y) t ≤ 2 * call x y t := by
  apply le_trans (le_add_of_nonneg_right (call_nonneg (g.see x) (g.see y) t))
  unfold call gap
  rw [← f.shift, ← f.inf, ← g.shift, ← g.inf, ← add_sub_add_comm, e, e]
  exact le_of_eq (by ring)

end
end Tilt

structure Pairing (D : ∀ A, Desk (X A) (Y A)) (t : Double X) (u : Double Y)
    (pt : ∀ ⦃A⦄, X A → W A) (py : ∀ ⦃A⦄, Y A → V A) : Prop where
  left : Suitable D t pt
  right : Suitable (fun A => (D A).rev) u py
  sq : Squares D t u

namespace Pairing

variable {D : ∀ A, Desk (X A) (Y A)} {t : Double X} {u : Double Y}
variable {pt : ∀ ⦃A⦄, X A → W A} {py : ∀ ⦃A⦄, Y A → V A}
variable (h : Pairing D t u pt py) {A : F} {x z : X A} {y : Y A} {J : ℝ}
include h

section
omit [AllTight W] [AllTight V]

lemma symm : Pairing (fun A => (D A).rev) u t py pt :=
  ⟨h.right,h.left,
    fun _ _ _ _ _ hx ha hy hb _ hJ => h.sq hy hb hx ha hJ⟩

variable [∀ A, (D A).Laws]

lemma double (p : (D A).Align x y) :
    (D _).Align (t x x) (u y y) := by
  refine ⟨(h.left.double p.gen p.gen).fair, (h.right.double p.rev.gen p.rev.gen).fair, ?_⟩
  intro J hJ
  rw [h.sq p.gen p.gen p.rev.gen p.rev.gen hJ, p.eq_one hJ, mul_one]

omit h in
private lemma strip {P R C : ℝ} (r : 0 ≤ R)
    (b : ∀ n : ℕ, P^(2^n) ≤ (1 + 2^n * C) * 2 * R^(2^n)) :
    P ≤ R := by
  by_contra! h
  have p := r.trans_lt h
  have z := div_nonneg r p.le
  have k := (div_lt_one p).mpr h
  have lim : Tendsto (fun n : ℕ => (1 + n*C) * 2 * (R/P)^n) atTop (𝓝 0) := by
    have w := ((tendsto_pow_atTop_nhds_zero_of_lt_one z k).add
      ((tendsto_pow_const_mul_const_pow_of_lt_one 1 z k).mul_const C)).const_mul 2
    rw [zero_mul, add_zero, mul_zero] at w
    exact w.congr fun n => by ring
  have le : (1:ℝ) ≤ 0 := by
    apply ge_of_tendsto' (lim.comp (tendsto_pow_atTop_atTop_of_one_lt (r := (2:ℕ)) (by decide)))
    intro n
    simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos p _), one_mul]
    exact b n
  exact not_le.mpr zero_lt_one le

variable [DisplAPI.{1}] [RevalAPI.{1}] [ProductDisplAPI.{1}]
variable {f g : Tilt W} (e : f.Pair g)
include e

lemma part_le_R (p : (D A).Align x y) (hz : (D A).Gen z) (hJ : 0 < J)
    {a b : ℝ} (hab : a ≤ b) :
    part J a b (f.see (pt x)) (f.see (pt z)) ≤ (D A).R z y J := by
  apply strip (C := (b-a)/J) (Desk.R_nonneg ..)
  intro n
  induction n generalizing A x y z a b with
  | zero =>
    rw [pow_zero, pow_zero, pow_one, pow_one, one_mul, mul_assoc]
    apply part_le hJ hab
    intro s
    refine (e.call_le _ _ _).trans ?_
    calc
      _ ≤ 2 * (J * (Real.exp (-s/J) * (D A).R z y J)) :=
        mul_le_mul_of_nonneg_left
          ((h.left.gap p.gen hz s).trans (p.rawCall_le hz.toGood hJ s)) (by norm_num)
      _ = _ := by ring
  | succ n ih =>
    rw [pow_succ' (2:ℕ), pow_mul, pow_mul]
    have k := ih (h.double p) (h.left.double hz hz) (add_le_add hab hab)
    rw [h.left.ten p.gen p.gen, h.left.ten hz hz, f.ten, f.ten,
      h.sq.R hz hz p.rev.gen p.rev.gen hJ, ← pow_two ((D A).R _ _ _)] at k
    refine (pow_le_pow_left₀ (sq_nonneg _) (part_square hJ hab _ _) _).trans ?_
    exact k.trans_eq (by ring)

lemma mgf (p : (D A).Align x y) (hz : (D A).Gen z) (hJ : 0 < J) :
    Integrable (fun t => Real.exp (t/J)) (displ (f.see (pt x)) (f.see (pt z))) ∧
      (∫ t, Real.exp (t/J) ∂displ (f.see (pt x)) (f.see (pt z))) ≤ (D A).R z y J :=
  mgf_of_part_le hJ (fun _ _ hab => h.part_le_R e p hz hJ hab)

private lemma residual (p : (D A).Align x y) (hz : (D A).Gen z) (hJ : 0 < J) :
    let μ := displ (f.see (pt x)) (f.see (pt z))
    let r := fun t => J^2 * (Real.exp (t/J) - (t/J+1))
    Integrable r μ ∧
      (∫ t, r t ∂μ) ≤ J * ((D A).T z y J - (len (f.see (pt z)) - len (f.see (pt x)))) := by
  obtain ⟨i,b⟩ := h.mgf e p hz hJ
  dsimp only
  have k : Integrable (fun t => t/J) (displ (f.see (pt x)) (f.see (pt z))) :=
    (displ_int (f.see (pt x)) (f.see (pt z))).div_const J
  refine ⟨(i.sub (k.add (integrable_const 1))).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub i, integral_add k (integrable_const 1),
    integral_div, integral_const, displ_mean, displ_mass, Lat.rate_one, one_smul]
  · unfold Desk.T
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub b le_rfl) (sq_nonneg _))
    apply le_of_eq; field_simp; ring
  · exact k.add (integrable_const 1)

private lemma len_le (hz : (D A).Gen z) :
    len (f.see (pt z)) ≤ (D A).v z := by
  apply ge_of_tendsto hz.toGood.T_v
  filter_upwards [eventually_gt_atTop 0] with J hJ
  have b := (h.residual e (D A).align_o hz hJ).2
  rw [h.left.origin, f.zero, len_zero, sub_zero] at b
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((integral_nonneg
    (fun t => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.add_one_le_exp _)))).trans b) hJ)

lemma len_tilt (hz : (D A).Gen z) :
    len (f.see (pt z)) = len (pt z) := by
  have k := e (pt z)
  rw [h.left.length hz] at k ⊢
  linarith only [k, h.len_le e hz, h.len_le e.symm hz]

omit h e [DisplAPI] [RevalAPI] [ProductDisplAPI] in
private lemma residual_lim (s : ℝ) :
    Tendsto (fun J => J^2 * (Real.exp (s/J) - (s/J + 1))) atTop (𝓝 (s^2/2)) := by
  have lim := tendsto_const_nhds.div_atTop (a := |s|^3*(4/18)) tendsto_id
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_gt_atTop |s|] with J hJ
  have jp := (abs_nonneg _).trans_lt hJ
  have sm : |s/J| ≤ 1 := by rw [abs_div, abs_of_pos jp, div_le_one jp]; exact hJ.le
  have b := Real.exp_bound sm (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at b
  rw [norm_norm, Real.norm_eq_abs, id_eq]
  have e (u : ℝ) : J ^ 2 * (u - (s/J+1)) - s^2/2 =
      J^2 * (u - (1+s/J+(s/J)^2/2)) := by field_simp; ring
  rw [e, abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left b (sq_nonneg J)).trans_eq
  rw [abs_div, abs_of_pos jp]
  field_simp
  ring

lemma lower (p : (D A).Align x y) (hz : (D A).Gen z) {c : ℝ}
    (hc : c < dist (f.see (pt x)) (f.see (pt z)) ^ 2 / 2) :
    ∀ᶠ J in atTop, c < (D A).err z y J := by
  by_contra! w
  apply hc.not_ge
  rw [← area_bt, ← displ_area, ← integral_div]
  refine (fatou_le (by fun_prop) (by intro; fun_prop) residual_lim
    (fun _ _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.add_one_le_exp _))) ?_).2
  refine (w.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro J ⟨wJ,hJ⟩
  obtain ⟨i,b⟩ := h.residual e p hz hJ
  rw [h.len_tilt e hz, h.len_tilt e p.gen, h.left.length hz, h.left.length p.gen] at b
  rw [Desk.err, show (D A).rev.v y = -(D A).v x by linarith only [p.v_eq],
    ← sub_eq_add_neg] at wJ
  exact ⟨i,b.trans wJ⟩

end

variable [DisplAPI.{1}] [RevalAPI.{1}] [ProductDisplAPI.{1}]
variable [∀ A, (D A).Laws]

lemma upper (p : (D A).Align x y) (hz : (D A).Gen z) {w : Y A} (hw : (D A).rev.Gen w)
    {c : ℝ} (hc : dist (pt x) (pt z) ^ 2 / 2 < c) :
    ∀ᶠ J in atTop, (D A).err z y J < c + (D A).err z w J := by
  rw [dist_comm] at hc
  let b := dist (py y) (py w) ^ 2 / 2
  obtain ⟨r, hr, hr'⟩ := exists_between (add_lt_add_left hc b)
  have k : r - c < b := by linarith only [hr']
  have u := h.sq.rect_upper h.left h.right hz p.gen p.rev.gen hw hr
  have l := h.symm.lower (Tilt.pair_refl V) p.rev hw k
  filter_upwards [u, l, eventually_gt_atTop 0] with J hu hl hJ
  rw [Desk.rect, p.err_eq hJ] at hu
  rw [Desk.rev_err] at hl
  linarith only [hu,hl]

lemma matched (A : F) : (D A).Match (@pt A) where
  mgf p hz _ hJ := by
    rw [← Tilt.displ_refl]
    exact h.mgf (Tilt.pair_refl W) p hz hJ
  lower p hz _ hc := h.lower (Tilt.pair_refl W) p hz hc
  upper p hz _ hc := h.upper p hz (Desk.gen_o _) hc
  exact p q := by
    refine tendsto_order.mpr ⟨fun _ => h.lower (Tilt.pair_refl W) p q.gen, ?_⟩
    intro c hc
    filter_upwards [h.upper p q.gen q.rev.gen hc, eventually_gt_atTop 0] with J u hJ
    rwa [q.err_eq hJ, add_zero] at u

lemma residual_bound {f g : Tilt W} (e : f.Pair g) (hz : (D A).Gen z) :
    ∃ C, ∀ ⦃x y⦄, (D A).Align x y →
      dist (f.see (pt x)) (f.see (pt z)) ^ 2 ≤ dist (pt x) (pt z) ^ 2 + C := by
  obtain ⟨C,b⟩ := hz.bounded
  refine ⟨2*C, ?_⟩
  intro x y p
  by_contra! bad
  have lt : dist (pt x) (pt z) ^ 2 / 2 <
      dist (f.see (pt x)) (f.see (pt z)) ^ 2 / 2 - C := by linarith only [bad]
  obtain ⟨r,r₁,r₂⟩ := exists_between lt
  obtain ⟨J,b,u,l⟩ := (b.and (((h.matched A).upper p hz r₁).and
    (h.lower e p hz (lt_sub_iff_add_lt.mp r₂)))).exists
  exact (u.trans_le (add_le_add le_rfl b)).not_ge l.le

end Pairing
end Conjectures.Bsd.BookModel.Moment

end
end
end FromC02MomentPressure

/- C02.Moment.Axis -/
noncomputable section FromC02MomentAxis

noncomputable section
namespace Conjectures.Bsd.BookModel.Moment
open Conjectures.Bsd.SeedC03.HeckeWeil.G Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Filter
open scoped Topology

variable {F : Frame} {W : Web F} [Lat W] [AllTight W] {A B C : F}

namespace Tilt
variable (f : Tilt W) (s : Split W A B C)

private lemma grade (z : W A) :
    len (f.see z) =
      s.p * len (f.see (s.proj z)) + (1-s.p) * len (f.see (s.ker z)) := by
  refine closure_minimal (t := {z | len (f.see z) =
      s.p * len (f.see (s.proj z)) + (1-s.p) * len (f.see (s.ker z))}) ?_ ?_ (show z ∈ closure {x | Capped x} from bt_tight z)
  · rintro x ⟨a,b,h⟩
    have k := len_val (f.see x) (f.see (s.stack (anchor a) (anchor b)))
    rw [← f.inf, ← f.sup, s.join h, s.meet h, f.stack, f.stack, f.stack] at k
    dsimp
    linear_combination -k
  · have c (D : F) : Continuous (fun x : W D => len (f.see x)) :=
      continuous_len.comp (f.continuous D)
    exact isClosed_eq (c A) ((((c B).comp s.proj_cont).const_mul _).add
      (((c C).comp s.ker_cont).const_mul _))

section
omit [AllTight W]

private lemma call_stack (x x' y y' t) :
    call (f.see (s.stack x y)) (f.see (s.stack x' y')) t =
      s.p * call (f.see x) (f.see x') t + (1-s.p) * call (f.see y) (f.see y') t := by
  unfold call gap
  rw [← f.shift, ← f.inf, ← s.stack_shift, ← s.stack_inf, f.stack, f.stack]
  simp only [f.inf, f.shift]
  ring

private lemma anchor_eq (A : F) (t : ℝ) :
    f.see (anchor t : W A) = anchor t := by
  unfold anchor; rw [f.shift, f.zero]

variable [DisplAPI.{1}]

private lemma dist_stack (x x' y y') :
    dist (f.see (s.stack x y)) (f.see (s.stack x' y')) ^ 2 =
      s.p * dist (f.see x) (f.see x') ^ 2 + (1-s.p) * dist (f.see y) (f.see y') ^ 2 := by
  have i {A : F} (p : ℝ) (x y : W A) : IntegrableOn
      (fun t => p * (call (f.see x) (f.see y) t + call (f.see y) (f.see x) t)) (Set.Ioi 0) :=
    ((integrableOn_call ..).add (integrableOn_call ..)).const_mul _
  rw [← area_bt, ← area_bt, ← area_bt]
  unfold area
  simp_rw [f.call_stack s, add_add_add_comm (s.p * call (f.see x) (f.see x') _) _ (s.p * _) _,
    ← mul_add]
  rw [integral_add (i ..) (i ..), integral_const_mul, integral_const_mul]
  ring

private def pole (s : Split W A B C) (t : ℝ) : W A :=
  s.stack (anchor (-2*t)) 0

private lemma pole_size (t : ℝ) :
    size (f.see (pole s t)) ^ 2 = s.p * (2*t) ^ 2 := by
  rw [← dist_origin, ← f.zero, ← s.stack_zero, pole, f.dist_stack,
    f.anchor_eq, f.zero, dist_self, dist_comm _ (0 : f.web B), anchor,
    dist_sq_shift_right, dist_self, Lat.rate_one]
  ring

end

variable [DisplAPI.{1}]

private def diff (z : W A) : ℝ :=
  s.p * size (f.see (s.proj z)) ^ 2 + (1-s.p) * size (f.see (s.ker z)) ^ 2

private lemma pole_dist {t : ℝ} {z : W A} (hz : InCap (-t) t z) :
    dist (f.see z) (f.see (pole s t)) ^ 2 =
      s.p * (2*t) ^ 2 + 4*t*s.p*len (f.see (s.proj z)) + diff f s z := by
  have k := congrArg (· ^ 2)
    (dist_inf_sup (f.see z) (f.see (s.stack (anchor (-t)) (anchor t))))
  have shiftEq : s.stack (anchor (-t)) (anchor t) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.shift (pole s t) t := by
    rw [pole, ← s.stack_shift, shift_anchor, show -2*t+t = -t by ring]
    rfl
  have ell : len (f.see (pole s t)) = s.p * (-2*t) := by
    rw [pole, f.stack, f.anchor_eq, f.zero, len_anchor, Lat.rate_one, len_zero]
    ring
  rw [← f.inf, ← f.sup, s.join hz, s.meet hz, f.dist_stack, f.anchor_eq, f.anchor_eq,
    shiftEq, f.shift, dist_sq_shift_right (f.see z), ell, f.grade s z,
    dist_comm (anchor (-t)), anchor, anchor, dist_sq_shift_right, dist_sq_shift_right] at k
  simp only [len_zero, dist_origin, Lat.rate_one] at k
  unfold diff
  linear_combination -k

private def slope (z : W A) (t : ℝ) : ℝ :=
  -pair (f.see z) (f.see (pole s t)) / (2*t)

private lemma slope_capped {z : W A} (hz : Capped z) :
    Tendsto (slope f s z) atTop (𝓝 (s.p * len (f.see (s.proj z)))) := by
  let c := (diff f s z - size (f.see z)^2) / 4
  rw [← add_zero (s.p * _)]
  refine (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (a := c) tendsto_id)).congr' ?_
  obtain ⟨a,b,ha,hb⟩ := hz
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop b, eventually_gt_atTop 0]
    with t ta tb tp
  have hz : InCap (-t) t z :=
    ⟨(anchor_mono (neg_le.mp ta)).trans ha, hb.trans (anchor_mono tb)⟩
  rw [slope, pair_eq, pole_size, f.pole_dist s hz]
  dsimp only [c, id]
  field_simp
  ring

omit [AllTight W] in
private lemma slope_dist (x z : W A) {t : ℝ} (ht : 0 < t) :
    dist (slope f s x t) (slope f s z t) ≤ dist (f.see x) (f.see z) := by
  have h : size (f.see (pole s t)) ≤ 2*t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [pole_size]
    exact mul_le_of_le_one_left (sq_nonneg _) s.lt.le
  have p : 0 < 2*t := by positivity
  rw [slope, slope, Real.dist_eq, ← sub_div, neg_sub_neg, abs_div, abs_sub_comm,
    abs_of_pos p, div_le_iff₀ p]
  exact (abs_pair_sub_left ..).trans (mul_le_mul_of_nonneg_left h dist_nonneg)

private lemma slope_lim (z : W A) :
    Tendsto (slope f s z) atTop (𝓝 (s.p * len (f.see (s.proj z)))) := by
  let k (x : W A) := s.p * len (f.see (s.proj x))
  have hc : Continuous k :=
    (continuous_len.comp ((f.continuous _).comp s.proj_cont)).const_mul _
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have hcapped : ∃ᶠ x in 𝓝 z, Capped x :=
    mem_closure_iff_frequently.mp (bt_tight z)
  have he := Metric.tendsto_nhds.mp ((f.continuous _).tendsto z) _ (by positivity : 0 < ε/3)
  have hk := Metric.tendsto_nhds.mp (hc.tendsto z) _ (by positivity : 0 < ε/3)
  obtain ⟨x,hx,e,xk⟩ := (hcapped.and_eventually (he.and hk)).exists
  filter_upwards [Metric.tendsto_nhds.mp (f.slope_capped s hx) (ε/3) (by positivity),
    eventually_gt_atTop 0] with t ht tp
  rw [dist_comm] at e
  refine (dist_triangle4 _ (slope f s x t) (k x) (k z)).trans_lt ?_
  exact (add_lt_add (add_lt_add ((f.slope_dist s z x tp).trans_lt e) ht) xk).trans_eq (by ring)

private lemma axis_lim (z : W A) :
    Tendsto (fun t => (dist (f.see (pole s t)) (f.see z)^2 - s.p * (2*t)^2)/(4*t))
      atTop (𝓝 (s.p * len (f.see (s.proj z)))) := by
  rw [← add_zero (s.p * _)]
  refine ((f.slope_lim s z).add (tendsto_const_nhds.div_atTop
    (a := size (f.see z)^2 / 4) tendsto_id)).congr ?_
  intro t
  dsimp only [slope,id]
  rw [pair_eq, pole_size, dist_comm]
  ring

end Tilt

namespace Pairing

variable {X Y : F → Plate} {V : Web F} [Lat V] [AllTight V]
variable {D : ∀ A, Desk (X A) (Y A)} {t : Double X} {u : Double Y}
variable {pt : ∀ ⦃A⦄, X A → W A} {py : ∀ ⦃A⦄, Y A → V A}
variable (h : Pairing D t u pt py)
variable [DisplAPI.{1}] [RevalAPI.{1}] [ProductDisplAPI.{1}] [∀ A, (D A).Laws]
variable {f g : Tilt W} (e : f.Pair g)
include h e

private lemma proj_le (s : Split W A B C) (axis : Moment.Axis D pt s)
    {z : X A} (hz : (D A).Gen z) :
    len (f.see (s.proj (pt z))) ≤ len (s.proj (pt z)) := by
  obtain ⟨K,k⟩ := h.residual_bound e hz
  have q := ((Tilt.refl W).axis_lim s (pt z)).add
    (tendsto_const_nhds.div_atTop (a := K/4) tendsto_id)
  rw [add_zero] at q
  refine le_of_mul_le_mul_left (le_of_tendsto_of_tendsto (f.axis_lim s (pt z)) q ?_) s.pos
  filter_upwards [eventually_gt_atTop 0] with t tp
  obtain ⟨x,y,p,px⟩ := axis (-2*t)
  have b := k p
  change pt x = Tilt.pole s t at px
  rw [px] at b
  rw [Tilt.dist_refl, id_eq]
  linear_combination (1/(4*t)) * b

theorem tilt_len (z : W A) : len (f.see z) = len z := by
  refine h.left.spanning (fun _ z => len (f.see z) = len z) ?_
    (fun _ _ hz => h.len_tilt e hz) ?_ ?_ A z
  · exact fun _ => isClosed_eq (continuous_len.comp (f.continuous _)) continuous_len
  · intro A B C s axis x hx
    have l := h.proj_le e s axis hx
    have r := h.proj_le e.symm s axis hx
    linarith only [l, r, e (s.proj (pt x))]
  · intro A B C s z hz hp
    have k := f.grade s z
    rw [hp, hz] at k
    have k' : len z = s.p * len (s.proj z) + (1-s.p) * len (s.ker z) :=
      (Tilt.refl W).grade s z
    exact mul_left_cancel₀ (sub_pos.mpr s.lt).ne' (add_left_cancel (k.symm.trans k'))

end Pairing
end Conjectures.Bsd.BookModel.Moment

end
end FromC02MomentAxis

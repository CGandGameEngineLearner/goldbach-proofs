import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M11Edge

/-!
ShaAV EdgeCollisionV port part 12/20 (9 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Edge.Bound ===
/-!
# Exponential moment bounds on flag displacements via call prices
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory Real

private lemma kernel (x d : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun s => exp s * max (x - (r*s+d)) 0) ∧
    ∫ s, exp s * max (x - (r*s+d)) 0 = (r * exp (-d/r)) * exp (r⁻¹*x) := by
  let f := (Set.Ioi (0:ℝ)).indicator (fun t => exp (-t) * t)
  have hf : Integrable f := by
    apply (integrable_indicator_iff measurableSet_Ioi).mpr
    simpa using GammaIntegral_convergent (by norm_num : (0:ℝ)<1+1)
  have h1 : ∫ t, f t = 1 := by
    rw [integral_indicator measurableSet_Ioi]
    have h := Gamma_nat_eq_factorial 1
    rw [Gamma_eq_integral (by norm_num)] at h
    simpa using h
  let u := -d/r+r⁻¹*x
  have e (s) : exp s * max (x - (r*s+d)) 0 = (r * exp u) * f (u-s) := by
    rw [show x - (r*s+d) = r*(u-s) by unfold u; field_simp; ring]
    unfold f
    rcases lt_or_ge 0 (u-s) with hs | hs
    · rw [max_eq_left (mul_nonneg hr.le hs.le), Set.indicator_of_mem (Set.mem_Ioi.mpr hs),
        ← show exp u * exp (-(u-s)) = exp s by rw [← exp_add]; ring_nf]
      ring
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr.le hs),
        Set.indicator_of_notMem (Set.notMem_Ioi.mpr hs), mul_zero, mul_zero]
  simp only [e]
  refine ⟨(hf.comp_sub_left u).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_left_eq_self, h1, mul_one, mul_assoc, ← exp_add]

/-- Exponential moment bound. The exponent on the displacement is `r⁻¹` and
we allow a displacement budget `d`. Thus `r=d=1` gives mgf bound `exp 1`. -/
structure Bnd {X : Type*} [WBT X] (x y : X) (r d : ℝ) : Prop where
  pos : 0 < r
  moment : Moment (displ x y) r⁻¹ (d/r)

variable {X : Type*} [WBT X] {x y z : X} {r d : ℝ}

def tent (x y : X) (r d s : ℝ) : ℝ := exp s * call x y (r*s+d)

lemma tent_meas (x y : X) (r d : ℝ) : Measurable (tent x y r d) :=
  (continuous_exp.mul (continuous_call.comp (show Continuous
    (fun s => (x,y,r*s+d)) by fun_prop))).measurable

lemma tent_nonneg (x y : X) (r d s : ℝ) : 0 ≤ tent x y r d s :=
  mul_nonneg (exp_pos _).le (call_nonneg ..)

namespace Bnd

lemma weaken (h : Bnd x y r d) {a} (ha : d ≤ a) : Bnd x y r a :=
  ⟨h.pos, h.moment.weaken (div_le_div_of_nonneg_right ha h.pos.le)⟩

variable [LawTheory X]

lemma tent_iff (hr : 0 < r) (a) :
    Bnd x y r d ↔ Bill volume (tent x y r a) (r * exp ((d-a)/r)) := by
  have e : tent x y r a = fun s => ∫ t, exp s * max (t - (r*s+a)) 0 ∂displ x y := by
    funext s
    rw [tent, integral_const_mul, ← displ_call, strike]
  rw [e, ← Bill.swap_iff (fun t s => exp s * max (t - (r*s+a)) 0)
    (by unfold Function.uncurry; fun_prop) (by intros; positivity)
    (fun t => (kernel t a hr).1)
    (fun s => (((displ_int x y).sub (integrable_const _)).sup
      (integrable_const _)).const_mul _)]
  simp only [(kernel _ _ hr).2]
  rw [show (d-a)/r = -a/r + d/r by ring, exp_add, ← mul_assoc, Bill.scale_iff (by positivity)]
  exact ⟨(·.moment), (fun h => ⟨hr,h⟩)⟩

lemma bill_iff (hr : 0 < r) : Bnd x y r d ↔ Bill volume (tent x y r d) r := by
  simpa using tent_iff (x := x) (y := y) (d := d) hr d

lemma bill (h : Bnd x y r d) : Bill volume (tent x y r d) r :=
  (bill_iff h.pos).mp h

/-- Exponential triangle inequality, adding temperature and budget. -/
lemma trans {s a} (h : Bnd x y r d) (k : Bnd y z s a) : Bnd x z (r+s) (d+a) := by
  refine (bill_iff (add_pos h.pos k.pos)).mpr
    ((h.bill.add k.bill).mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  rw [tent, tent, tent, ← mul_add, show (r+s)*u+(d+a) = (r*u+d)+(s*u+a) by ring]
  exact mul_le_mul_of_nonneg_left (call_triangle ..) (exp_pos _).le

lemma mono_left (h : Bnd x y r d) (hle : x ≤ z) : Bnd z y r d := by
  refine (bill_iff h.pos).mpr (h.bill.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  rw [tent, tent, call_left, call_left]
  exact mul_le_mul_of_nonneg_left (gap_anti_right _ hle) (exp_pos _).le

omit [LawTheory X] in
private lemma union_call {ι : Type*} (x : X) (y : ι → X) {s : Finset ι} (hs : s.Nonempty)
    (t : ℝ) : call x (s.sup' hs y) t ≤ ∑ i ∈ s, call x (y i) t := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons hs, Finset.sum_cons]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have h := call_sort x x (y a) (s.sup' hs y) t
    rw [inf_idem, sup_idem] at h
    exact (le_add_of_nonneg_left (call_nonneg ..)).trans h

/-- Exponential union bound for joins; no classicality of the family needed. -/
lemma union {ι : Type*} [Fintype ι] [Nonempty ι] {y : ι → X} (h : ∀ i, Bnd x (y i) r d) :
    Bnd x (Finset.univ.sup' Finset.univ_nonempty y) r (d + r * log (Nat.card ι)) := by
  have hr := (h (Classical.arbitrary ι)).pos
  rw [tent_iff hr d, add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne',
    Nat.card_eq_fintype_card, exp_log (by positivity)]
  have k := Bill.sum (fun i => (h i).bill)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at k
  refine k.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_
  simp only [tent, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (union_call ..) (exp_pos _).le

lemma of_le (hn : rate X = 1) (hr : 0 < r) (h : y ≤ shift x d) : Bnd x y r d := by
  have ae : ∀ᵐ t ∂displ x y, exp (r⁻¹*t) ≤ exp (d/r) := by
    rw [div_eq_inv_mul]
    exact (displ_le h).mono fun _ ht => exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht (by positivity))
  refine ⟨hr, ⟨(integrable_const (exp (d/r))).mono' (by fun_prop) (by simpa using ae), ?_⟩⟩
  refine (integral_mono_of_nonneg (.of_forall fun _ => (exp_pos _).le)
    (integrable_const _) ae).trans_eq ?_
  rw [integral_const, displ_mass, hn, one_smul]

lemma self (hn : rate X = 1) (hr : 0 < r) (x : X) : Bnd x x r 0 :=
  of_le hn hr (by rw [shift_zero])

omit [LawTheory X] in
lemma gaussian (hr : 0 < r) {v : NNReal} (h : displ x y = gaussianReal 0 v) :
    Bnd x y r (v / (2*r)) := by
  refine ⟨hr, ?_⟩
  rw [h, show (v:ℝ)/(2*r)/r = v * r⁻¹^2 / 2 by ring]
  exact Moment.gaussian ..

end Bnd
end OAI.NumberTheory.ShaFiniteness.Edge
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Edge.Bound ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.LivesProj ===
/-!
## Metric projection to flags on a complete sublattice

Projection increases pairing with flags supported on the sublattice.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.Transcendence.Schanuel.CAT (project project_self)

variable {X : Type*} [Flags X] (D : CompleteSublattice (Obj X)) {x y : X}

/-- Nearest flag living on D. -/
def livesProj : X → X := project {x | Lives D x}

lemma lives_geoconvex : Geoconvex {x : X | Lives D x} :=
  fun _ hx _ hy t => Lives.chord hx hy t

lemma livesProj_projects (x : X) : Projects {x | Lives D x} x (livesProj D x) :=
  (lives_geoconvex D).projects (lives_closed D).isComplete ⟨0, lives_zero D⟩ x

lemma livesProj_lives (x : X) : Lives D (livesProj D x) :=
  (livesProj_projects D x).mem

lemma livesProj_lip (x y : X) : dist (livesProj D x) (livesProj D y) ≤ dist x y :=
  (livesProj_projects D x).contract (livesProj_projects D y)

lemma livesProj_fixed (hx : Lives D x) : livesProj D x = x :=
  project_self hx

lemma livesProj_mono : Monotone (livesProj D : X → X) := by
  intro x y h
  have hx := livesProj_lives D x
  have hy := livesProj_lives D y
  have hs := dist_sq_sort x y (livesProj D x) (livesProj D y)
  rw [inf_eq_left.mpr h, sup_eq_right.mpr h] at hs
  refine inf_eq_left.mp ((livesProj_projects D x).unique (hx.inf hy) (le_of_sq_le_sq ?_ dist_nonneg))
  linarith [pow_le_pow_left₀ dist_nonneg ((livesProj_projects D y).dist_le (hx.sup hy)) 2]

lemma livesProj_pair (x : X) (hy : Lives D y) : pair x y ≤ pair (livesProj D x) y := by
  have hp := livesProj_projects D x
  have h := hp.sq_le ((livesProj_lives D x).dil 2)
  have g := hp.sq_le hy
  simp only [dist_sq_eq, pair_dil_right (by norm_num : (0:ℝ) ≤ 2), pair_self] at h g
  linarith

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.LivesProj ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Push ===
/-!
# Operations on flags induced by operations on cuts

`Push` maps preserve shifts and scaling, and `dist²`, `d1` and `call` have the
same Lipschitz factor as cut lengths. `Grade` maps also preserve marginal laws
up to that factor. `Embed` maps are homotheties of the cones.

Operations of the type `cone of flags X → ...` work with arbitrary given
flags presentations. When applying a lemma to canonical flag types `F L`, one
may need to provide parameters `(Y := F L)` etc explicitly.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory
open scoped unitInterval ENNReal

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
variable {X Y Z : Type*} [Flags X] [Flags Y] [Flags Z]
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

lemma len_le (U : L) : len (f U) ≤ c * len U := by simpa [p.bot] using p.dist_le U ⊥

lemma total_le : total M ≤ c * total L := by simpa [p.top] using p.len_le ⊤

lemma lipschitz : LipschitzWith ⟨c, p.nonneg⟩ f := .of_dist_le_mul p.dist_le

lemma continuous : Continuous f := p.lipschitz.continuous

lemma abs_tail_le (u : ℝ → L) (t : ℝ) :
    |tailLen (fun t => f (u t)) t| ≤ c * |tailLen u t| := by
  unfold tailLen
  split
  · rw [abs_sub_comm, abs_sub_comm (len (u t)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _))]
    simpa [p.top] using p.dist_le (u t) ⊤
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

lemma total_eq : total M = c * total L := by simpa [p.top] using p.len_eq ⊤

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

instance finite_smul_ofReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal c • μ) := by
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ..)

lemma displ_scale_of_call (hc : 0 ≤ c)
    (h : ∀ t, call z w t = c * call x y t) :
    displ z w = ENNReal.ofReal c • displ x y := by
  refine displ_unique ((displ_int ..).smul_measure ENNReal.ofReal_ne_top) ?_
  intro t
  rw [h, ← displ_call, strike, strike, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal hc]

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

lemma displ_push_of_dist {x y : X}
    (h : dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2) :
    displ (push f x : Y) (push f y) = ENNReal.ofReal c • displ x y := by
  refine (strike_dominance (displ_sq ..) ((displ_sq ..).smul_measure ENNReal.ofReal_ne_top)
    ?_ ?_ ?_).resolve_right ?_
  · rw [displ_mass, measureReal_def, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal p.nonneg, ← measureReal_def,
      displ_mass, p.rate_eq]
  · rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal p.nonneg,
      displ_mean, displ_mean, p.len_push, p.len_push, mul_sub]
  · intro t
    rw [displ_call, strike, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal p.nonneg, ← strike, displ_call]
    exact p.toPush.call_push_le ..
  · rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal p.nonneg,
      displ_area, displ_area, area_bt, area_bt, h]
    exact lt_irrefl _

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

lemma displ_push (x y : X) :
    displ (push f x : Y) (push f y) = ENNReal.ofReal c • displ x y :=
  displ_scale_of_call p.nonneg (p.call_push x y)

lemma dist_push_sq (x y : X) :
    dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2 :=
  dist_sq_of_displ p.nonneg (p.displ_push x y)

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

@[simp] lemma trans_apply (e : RIso L M) (f : RIso M N) (x : L) :
    e.trans f x = f (e x) := rfl

@[simp] lemma one_apply (x : L) : (1 : RIso L L) x = x := rfl

@[simp] lemma mul_apply (e f : RIso L L) (x : L) : (e * f) x = e (f x) := rfl

@[simp] lemma symm_apply_apply (e : RIso L M) (x : L) : e.symm (e x) = x :=
  e.toOrderIso.symm_apply_apply _

@[simp] lemma apply_symm_apply (e : RIso L M) (x : M) : e (e.symm x) = x :=
  e.toOrderIso.apply_symm_apply _

@[simp] lemma inv_apply_apply (e : RIso L L) (x : L) : e⁻¹ (e x) = x :=
  e.toOrderIso.symm_apply_apply _

@[simp] lemma apply_inv_apply (e : RIso L L) (x : L) : e (e⁻¹ x) = x :=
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
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Push ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Rescore ===
/-!
## Rescoring by a continuous increasing function

Define by levels on capped flags. On a maximal flat this operation
computes exactly the corresponding pointwise operation on scores.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Set Filter Topology

variable {X : Type*} [Flags X] {x : X} {f : ℝ → ℝ}

/-- Rescore by applying f. Intended for monotone continuous f on a bounded flag. -/
def rescore (f : ℝ → ℝ) (x : X) : X :=
  assemble X fun t => ⨅ s, ⨅ (_ : f s < t), cut x s

theorem cut_rescore (hf : Monotone f) (hx : Capped x) (t : ℝ) :
    cut (rescore f x) t = ⨅ s, ⨅ (_ : f s < t), cut x s := by
  obtain ⟨a, b, hx⟩ := hx
  let g (t : ℝ) := ⨅ s, ⨅ (_ : f s < t), cut x s
  have hle {s t : ℝ} (h : f s < t) : g t ≤ cut x s := by
    exact iInf₂_le (κ := fun u => f u < t) _ h
  have hg : Antitone g := fun _ _ h =>
    le_iInf₂ (fun _ hs => hle (lt_of_lt_of_le hs h))
  refine congrFun (cut_assemble (isFil_bounded g hg ?_ (f a) (f (b+1)) ?_ ?_)) t
  · intro u
    have e : (⨅ s : Iio u, g s) = g u := by
      refine le_antisymm (le_iInf₂ fun r hr => ?_) (le_iInf (fun s => hg s.property.le))
      obtain ⟨v, hv, hv'⟩ := exists_between hr
      exact iInf_le_of_le ⟨v, hv'⟩ (hle hv)
    rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, ← e]
    exact (tendsto_comp_coe_Iio_atTop (.of_dense _)).mp (tendsto_atTop_iInf (fun _ _ h => hg h))
  · intro t ht
    refine top_unique (le_iInf₂ (fun r hr => ?_))
    exact (InCap.cut_top hx (hf.reflect_lt (hr.trans_le ht)).le).ge
  · intro t ht
    exact bot_unique ((hle ht).trans (InCap.cut_bot hx (lt_add_one b)).le)

lemma Lives.rescore {D} (hl : Lives D x) (hf : Monotone f) (hx : Capped x) :
    Lives D (rescore f x) := by
  intro t
  rw [cut_rescore hf hx]
  exact SubLat.iInf_mem D (fun _ => SubLat.iInf_mem D (fun _ => hl _))

lemma rescore_mono (hf : Monotone f) {y : X} (hx : Capped x) (hy : Capped y) (h : x ≤ y) :
    rescore f x ≤ rescore f y := by
  refine le_iff_cut.mpr (fun t => ?_)
  rw [cut_rescore hf hx, cut_rescore hf hy]
  exact iInf_mono (fun _ => iInf_mono (fun _ => cut_mono h _))

end OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.HeckeWeil.AR
open MeasureTheory Set Filter OAI.NumberTheory.ShaFiniteness

variable {X : Type*} [Flags X] {x y : X} {f : ℝ → ℝ}
  {S : Set X} {μ : Measure (X → ℝ)} {c : ℝ}

lemma MaxFlat.rescore_mem (hs : MaxFlat S) (hf : Monotone f) (h : x ∈ S) (hx : Capped x) :
    rescore f x ∈ S :=
  hs.of_cuts ((show Lives hs.lattice x from hs.cut_mem h).rescore hf hx)

lemma ScoreLaw.ae_mono_cut (m : ScoreLaw S μ c) (hs : MaxFlat S)
    (hx : x ∈ S) (hy : y ∈ S) {a b : ℝ} (h : cut x a ≤ cut y b) :
    ∀ᵐ ω ∂μ, a ≤ ω x → b ≤ ω y :=
  by
    filter_upwards [m.seen_cut hx a, m.seen_mono (hs.cut_mem hx _) (hs.cut_mem hy _) h, m.seen_cut hy b]
      with ω ha hm hb hax
    exact hb.mp (hm (ha.mpr hax))

open Topology in
lemma ScoreLaw.ae_rescore (m : ScoreLaw S μ c) (hs : MaxFlat S)
    (hf : Monotone f) (hc : Continuous f) (h : x ∈ S) (hx : Capped x) :
    ∀ᵐ ω ∂μ, ω (rescore f x) = f (ω x) := by
  let y := rescore f x
  have hy : y ∈ S := hs.rescore_mem hf h hx
  have lo : ∀ᵐ ω ∂μ, ∀ q : ℚ, (q : ℝ) ≤ ω x → f q ≤ ω y := by
    refine ae_all_iff.mpr (fun q => m.ae_mono_cut hs h hy ?_)
    rw [show y = rescore f x from rfl, cut_rescore hf hx]
    exact le_iInf₂ (fun _ hq => antitone_cut x (hf.reflect_lt hq).le)
  have hi : ∀ᵐ ω ∂μ, ∀ q r : ℚ, f q < r → (r : ℝ) ≤ ω y → (q : ℝ) ≤ ω x := by
    refine ae_all_iff.mpr (fun q => ae_all_iff.mpr (fun r => ae_all_iff.mpr
      (fun hr => m.ae_mono_cut hs hy h ?_)))
    rw [show y = rescore f x from rfl, cut_rescore hf hx]
    exact iInf₂_le (κ := fun u => f u < r) _ hr
  filter_upwards [lo, hi] with ω h₁ h₂
  apply le_antisymm
  · refine ge_of_tendsto ((hc.tendsto (ω x)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (ω x)))) (mem_of_superset self_mem_nhdsWithin ?_)
    intro t ht
    obtain ⟨q, hq, hqt⟩ := exists_rat_btwn (mem_Ioi.mp ht)
    change ω y ≤ f t
    by_contra! hh
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hh
    exact hq.not_ge (h₂ q r ((hf hqt.le).trans_lt hr) hr'.le)
  · refine le_of_tendsto ((hc.tendsto (ω x)).mono_left
      (nhdsWithin_le_nhds (s := Iio (ω x)))) (mem_of_superset self_mem_nhdsWithin ?_)
    intro t ht
    obtain ⟨q, htq, hq⟩ := exists_rat_btwn (mem_Iio.mp ht)
    exact (hf htq.le).trans (h₁ q hq.le)

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Rescore ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.ScoreOrder ===
/-!
## Order comparisons by a joint score law
-/

section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.AR.ScoreLaw
open MeasureTheory Filter Set

variable {X : Type*} [Flags X] {S : Set X} {μ : Measure (X → ℝ)} {c : ℝ}
    (m : ScoreLaw S μ c) {x y : X}
include m

lemma ae_le (hx : x ∈ S) (hy : y ∈ S) (h : x ≤ y) : ∀ᵐ ω ∂μ, ω x ≤ ω y := by
  filter_upwards [m.ae_inf hx hy] with ω hω
  rw [inf_eq_left.mpr h] at hω
  exact hω.le.trans (min_le_right ..)

lemma le_of_ae (hs : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S)
    (h : ∀ᵐ ω ∂μ, ω x ≤ ω y) (hc : c ≠ 0 := by exact one_ne_zero) : x ≤ y := by
  refine le_iff_cut.mpr (fun t =>
    (m.seen_le_iff hs (hs.cut_mem hx t) (hs.cut_mem hy t) hc).mp ?_)
  filter_upwards [m.seen_cut hx t, m.seen_cut hy t, h] with ω hx' hy' hxy hw
  exact hy'.mpr (le_trans (hx'.mp hw) hxy)

lemma eq_of_ae (hs : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S)
    (h : ∀ᵐ ω ∂μ, ω x = ω y) (hc : c ≠ 0 := by exact one_ne_zero) : x = y :=
  le_antisymm (m.le_of_ae hs hx hy (h.mono fun _ => Eq.le) hc)
    (m.le_of_ae hs hy hx (h.mono fun _ => Eq.ge) hc)

lemma ae_cap (hs : MaxFlat S) (hx : x ∈ S) {a b : ℝ} (h : InCap a b x) :
    ∀ᵐ ω ∂μ, ω x ∈ Icc a b := by
  filter_upwards [m.ae_le (hs.anchor_mem a) hx h.1, m.ae_le hx (hs.anchor_mem b) h.2,
    m.ae_anchor a, m.ae_anchor b] with ω ha hb ea eb
  exact ⟨ea.ge.trans ha, hb.trans eb.le⟩

lemma ae_ind_cut (hs : MaxFlat S) (hx : x ∈ S) (t : ℝ) :
    ∀ᵐ ω ∂μ, ω (ind (cut x t)) = if t ≤ ω x then 1 else 0 := by
  filter_upwards [m.ae_ind (hs.cut_mem hx t), m.seen_cut hx t] with ω h hω
  have hi : ω (ind (cut x t)) = 1 ↔ t ≤ ω x := hω
  split
  · exact hi.mpr ‹_›
  · exact h.resolve_right (mt hi.mp ‹_›)

lemma int_two (hs : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S) (cx : Capped x) (cy : Capped y)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2)) :
    Integrable (fun ω => f (ω x) (ω y)) μ := by
  obtain ⟨a,b,h⟩ := cx
  obtain ⟨a',b',h'⟩ := cy
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b) |>.prod
    (isCompact_Icc (a := a') (b := b'))).exists_bound_of_continuousOn hf.continuousOn
  have := m.finite
  refine (integrable_const C).mono' ?_ ?_
  · have hm : Measurable (fun ω : X → ℝ => (ω x, ω y)) := by fun_prop
    exact (hf.measurable.comp hm).aestronglyMeasurable
  · filter_upwards [m.ae_cap hs hx h, m.ae_cap hs hy h'] with ω hx hy
    exact hC (ω x, ω y) ⟨hx,hy⟩

lemma int_one (hs : MaxFlat S) (hx : x ∈ S) (cx : Capped x)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun ω => f (ω x)) μ :=
  m.int_two hs hx hx cx cx (f := fun s _ => f s) (hf.comp continuous_fst)

end OAI.NumberTheory.HeckeWeil.AR.ScoreLaw
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.ScoreOrder ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Ops.Cash ===
section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ops
open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory

variable {X I : Type*} [Flags X] [Fintype I]

/-- Operator laws on a domain of flags. -/
structure CashLaw (w : I → ℝ) (D : Set X) (p : (I → X) → X) : Prop where
  pos : ∀ i, 0 < w i
  sum_one : ∑ i, w i = 1
  sup_mem : ∀ ⦃x y⦄, x ∈ D → y ∈ D → x ⊔ y ∈ D
  shift_mem : ∀ ⦃x⦄, x ∈ D → ∀ r, shift x r ∈ D
  mono : ∀ ⦃x y⦄, (∀ i, x i ∈ D) → (∀ i, y i ∈ D) → x ≤ y → p x ≤ p y
  cash : ∀ ⦃x⦄, (∀ i, x i ∈ D) → ∀ r : I → ℝ,
    p (fun i => shift (x i) (r i)) = shift (p x) (∑ i, w i * r i)
  trace : ∀ ⦃x⦄, (∀ i, x i ∈ D) → len (p x) = ∑ i, w i * len (x i)

namespace CashLaw

variable {w : I → ℝ} {D : Set X} {p : (I → X) → X}
variable {x y : I → X} (q : CashLaw w D p)
include q

lemma gap_le (hx : ∀ i, x i ∈ D) (hy : ∀ i, y i ∈ D) :
    gap (p x) (p y) ≤ ∑ i, w i * gap (x i) (y i) := by
  have hz : ∀ i, (x ⊔ y) i ∈ D := fun i => q.sup_mem (hx i) (hy i)
  rw [gap_eq_sup]
  refine (sub_le_sub (len_mono (sup_le (q.mono hx hz le_sup_left)
    (q.mono hy hz le_sup_right))) le_rfl).trans_eq ?_
  rw [q.trace hz, q.trace hy]
  simp only [gap_eq_sup, mul_sub, Finset.sum_sub_distrib, Pi.sup_apply]

lemma call_le (hx : ∀ i, x i ∈ D) (hy : ∀ i, y i ∈ D) (r : I → ℝ) :
    call (p x) (p y) (∑ i, w i * r i) ≤ ∑ i, w i * call (x i) (y i) (r i) := by
  rw [call, ← q.cash hx]
  exact q.gap_le hy fun i => q.shift_mem (hx i) (r i)

lemma call_le_single (hx : ∀ j, x j ∈ D) (hy : ∀ j, y j ∈ D) (i : I)
    (he : ∀ j, j ≠ i → x j = y j) (s : ℝ) :
    call (p x) (p y) s ≤ call (dil (w i) (x i)) (dil (w i) (y i)) s := by
  classical
  let t := s / w i
  have eq : s = w i * t := (mul_div_cancel₀ s (q.pos i).ne').symm
  rw [eq, call_dil _ _ (q.pos i).le]
  have k := q.call_le hx hy (fun j => if j = i then t else 0)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i), ite_eq_left rfl] at k
  · exact k
  · intro j _ h
    simp [h, he j h, call]
  · intro j _ h
    simp [h]

lemma dist_le_single (hx : ∀ j, x j ∈ D) (hy : ∀ j, y j ∈ D) (i : I)
    (he : ∀ j, j ≠ i → x j = y j) :
    dist (p x) (p y) ≤ w i * dist (x i) (y i) := by
  rw [← dist_dil (q.pos i).le]
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [← area_bt, ← area_bt, area, area]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ ?_) (by norm_num)
  · exact Integrable.add (integrableOn_call ..) (integrableOn_call ..)
  · exact Integrable.add (integrableOn_call ..) (integrableOn_call ..)
  · exact fun _ => add_le_add (q.call_le_single hx hy i he _)
      (q.call_le_single hy hx i (fun j h => (he j h).symm) _)

lemma dist_le (hx : ∀ i, x i ∈ D) (hy : ∀ i, y i ∈ D) :
    dist (p x) (p y) ≤ ∑ i, w i * dist (x i) (y i) := by
  classical
  suffices ∀ S : Finset I, (∀ i, i ∉ S → x i = y i) →
      dist (p x) (p y) ≤ ∑ i ∈ S, w i * dist (x i) (y i) from
    this Finset.univ (by simp)
  intro S
  induction S using Finset.induction_on generalizing x with
  | empty =>
    intro he
    have : x = y := funext fun i => he i (by simp)
    simp [this]
  | @insert i S hi ih =>
    intro he
    let z := Function.update x i (y i)
    have zi : z i = y i := Function.update_self ..
    have zj : ∀ j, j ≠ i → z j = x j := fun _ h => Function.update_of_ne h _ _
    have hz : ∀ j, z j ∈ D := by
      intro j
      rcases eq_or_ne j i with rfl|h
      · rw [zi]; exact hy j
      · rw [zj j h]; exact hx j
    rw [Finset.sum_insert hi]
    refine (dist_triangle _ (p z) _).trans (add_le_add ?_ ?_)
    · simpa only [zi] using q.dist_le_single hx hz i (fun j h => (zj j h).symm)
    · have eq : ∀ j ∉ S, z j = y j := by
        intro j hj
        rcases eq_or_ne j i with rfl|h
        · exact zi
        · rw [zj j h, he j (by simp [h,hj])]
      refine (ih hz eq).trans_eq (Finset.sum_congr rfl fun j hj => ?_)
      rw [zj j (ne_of_mem_of_not_mem hj hi)]

lemma lipschitzOn : LipschitzOnWith 1 p {x | ∀ i, x i ∈ D} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [NNReal.coe_one, ← q.sum_one, Finset.sum_mul]
  exact (q.dist_le hx hy).trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (q.pos i).le)

end CashLaw

lemma closure_forall_mem {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    (d : ∀ i, Set (Y i)) :
    closure {y : ∀ i, Y i | ∀ i, y i ∈ d i} = {y | ∀ i, y i ∈ closure (d i)} := by
  simpa [pi] using closure_pi_set univ d

lemma dense_forall_mem {Y : Type*} [TopologicalSpace Y]
    {d : Set Y} (hd : Dense d) (ι : Type*) : Dense {y : ι → Y | ∀ i, y i ∈ d} := by
  intro y
  rw [closure_forall_mem]
  exact fun _ => hd _

/-- Extend from tuples in a dense domain. -/
def cashExtend {D : Set X} (hd : Dense D) (p : (I → X) → X) : (I → X) → X :=
  (dense_forall_mem hd I).extend (fun x => p x)

namespace CashLaw

variable {w : I → ℝ} {D : Set X} {p : (I → X) → X}
variable {x y : I → X} (q : CashLaw w D p)
include q

lemma cashExtend_eq (hd : Dense D) (hx : ∀ i, x i ∈ D) :
    cashExtend hd p x = p x :=
  (dense_forall_mem hd I).extend_eq q.lipschitzOn.to_restrict.continuous ⟨x,hx⟩

lemma continuous_cashExtend (hd : Dense D) : Continuous (cashExtend hd p) :=
  ((dense_forall_mem hd I).uniformContinuous_extend
    q.lipschitzOn.to_restrict.uniformContinuous).continuous

lemma extend (hd : Dense D) : CashLaw w univ (cashExtend hd p) := by
  have hp := q.continuous_cashExtend hd
  have h := dense_forall_mem hd I
  refine ⟨q.pos, q.sum_one, fun _ _ _ _ => trivial, fun _ _ _ => trivial, ?_, ?_, ?_⟩
  · suffices ∀ z : (I → X) × (I → X), cashExtend hd p z.1 ≤ cashExtend hd p (z.1 ⊔ z.2) by
      intro x y _ _ hxy
      simpa only [sup_eq_right.mpr hxy] using this (x,y)
    intro z
    induction z using (h.prod h).induction
    · rename_i z hz
      have k := fun i => q.sup_mem (hz.1 i) (hz.2 i)
      rw [q.cashExtend_eq hd hz.1, q.cashExtend_eq hd (x := z.1 ⊔ z.2) k]
      exact q.mono hz.1 k le_sup_left
    · have c : Continuous (fun z : (I → X) × (I → X) => z.1 ⊔ z.2) :=
        continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sup
          ((continuous_apply i).comp continuous_snd)
      exact isClosed_le (hp.comp continuous_fst) (hp.comp c)
  · intro x hx r
    clear hx
    induction x using h.induction
    · rename_i z hz
      rw [q.cashExtend_eq hd hz, q.cashExtend_eq hd (fun i => q.shift_mem (hz i) _), q.cash hz]
    · exact isClosed_eq
        (hp.comp (continuous_pi fun i => ar_cont_shift (continuous_apply i) continuous_const))
        (ar_cont_shift hp continuous_const)
  · intro x hx
    clear hx
    induction x using h.induction
    · rename_i z hz
      rw [q.cashExtend_eq hd hz, q.trace hz]
    · exact isClosed_eq (ar_cont_len hp) (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (ar_cont_len (continuous_apply i)))

end CashLaw
end OAI.NumberTheory.ShaFiniteness.Ops
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Ops.Cash ===

-- === BEGIN OAI.NumberTheory.ShaAV.SF.Edge.Interface ===
/- Modified from ShaFiniteness.Edge.Interface; see also credits in ShaFiniteness. -/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Ops

/-- Effect of revealing the packet's extra digit on pairing against the priced tags. -/
def TensorModel.digitV [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Site w B} (T : TensorModel s) {u : ParamV} (q : V → Fin u.d → u.Γ)
    (p : PacketV u) (e : Fin u.d → ℤ) : ℝ :=
  let Z := T.phi fun v => s.meter.read (p.tag (q v) e)
  pair Z (s.meter.read p.full) - pair Z (s.meter.read p.m)

/-- Invariance under packet choice and the edge collision (some direction
with tiny digit discrepancy). Discharged by `edgeCollisionV`. -/
class EdgeCollisionV : Prop where
  digit_eq [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
      {s : Site w B} (T : TensorModel s) {u : ParamV} (q : V → Fin u.d → u.Γ)
      (p p' : PacketV u) (e : Fin u.d → ℤ) :
    T.digitV q p e = T.digitV q p' e
  collision [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
      {s : Site w B} (T : TensorModel s) {u : ParamV} (q : V → Fin u.d → u.Γ) (p : PacketV u) :
    ∃ e : Fin u.d → ℤ, IsEdgeV e ∧ |T.digitV q p e| ≤ 1 / u.P ^ 4

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaAV.SF.Edge.Interface ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Edge.Interface ===
section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Ops

/-- Effect of revealing the packet's extra digit on pairing against the priced tags. -/
def TensorModel.digit [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Site w B} (T : TensorModel s) {u : Param} (q : V → Fin u.d → u.Γ)
    (p : Packet u) (e : Fin u.d → ℤ) : ℝ :=
  let Z := T.phi fun v => s.meter.read (p.tag (q v) e)
  pair Z (s.meter.read p.full) - pair Z (s.meter.read p.m)

class EdgeCollision : Prop where
  digit_eq [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
      {s : Site w B} (T : TensorModel s) {u : Param} (q : V → Fin u.d → u.Γ)
      (p p' : Packet u) (e : Fin u.d → ℤ) :
    T.digit q p e = T.digit q p' e
  collision [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
      {s : Site w B} (T : TensorModel s) {u : Param} (q : V → Fin u.d → u.Γ) (p : Packet u) :
    ∃ e : Fin u.d → ℤ, IsEdge e ∧ |T.digit q p e| ≤ 1 / u.P ^ 4

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Edge.Interface ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Edge.Tiny ===
/-!
# Small-variance errors have small thermal cost
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory Real Filter Topology

private lemma tiny {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : 0 ∈ interior (integrableExpSet id μ)) (hz : ∫ x, x ∂μ = 0)
    {c : ℝ} (hc : ∫ x, x^2 ∂μ < 2*c) :
    ∀ᶠ t in 𝓝 (0:ℝ), Moment μ t (c * t^2) := by
  let f := mgf id μ - fun t => c * t^2
  have hd (n : ℕ) : iteratedDeriv n f 0 =
      (∫ x, x^n ∂μ) - c * ((2:ℕ).descFactorial n * (0:ℝ)^(2-n)) := by
    rw [iteratedDeriv_sub (analyticAt_mgf h).contDiffAt (by fun_prop),
      iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_pow, iteratedDeriv_mgf_zero h]
    rfl
  have hl : IsLocalMax f 0 := by
    apply isLocalMax_of_deriv_deriv_neg
    · rw [← iteratedDeriv_one (f := f), ← iteratedDeriv_succ, hd]
      norm_num [Nat.descFactorial]
      linarith
    · rw [← iteratedDeriv_one, hd]
      simp [hz]
    · exact (analyticAt_mgf h).continuousAt.sub (by fun_prop)
  filter_upwards [hl, mem_interior_iff_mem_nhds.mp h] with t ht hi
  refine ⟨hi, le_trans ?_ (add_one_le_exp _)⟩
  simp only [f, Pi.sub_apply, mgf_zero] at ht
  change mgf id μ t ≤ _
  linarith

variable {X : Type*} [Flags X] {x y : X} {r r' d d' : ℝ}

lemma moment_dil {w t a} (hw : 0 ≤ w) (h : Moment (displ x y) (t*w) a) :
    Moment (displ (dil w x) (dil w y)) t a := by
  rw [displ_scale_dil _ _ hw]
  exact h.spread

variable [LawTheory X]

lemma Bnd.reverse (h : Bnd x y r d) : Moment (displ y x) (-r⁻¹) (d/r) := by
  have hm : Moment (displ x y) (-r⁻¹ * -1) (d/r) := by simpa using h.moment
  simpa only [neg_one_mul, displ_rev] using hm.spread

lemma Bnd.interior (h : Bnd x y r d) (k : Bnd y x r' d') :
    0 ∈ interior (integrableExpSet id (displ x y)) := by
  apply mem_interior_iff_mem_nhds.mpr
  have l : -r'⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr k.pos)
  exact mem_of_superset (Icc_mem_nhds l (inv_pos.mpr h.pos))
    (convex_integrableExpSet.ordConnected.out k.reverse.int h.moment.int)

/-- Two flags of equal mean and distance `≤ s` have thermal cost `≤ s*w²` at
temperature `s`, after rescaling by any sufficiently small nonnegative `w`.
We assume some exponential moments in both directions. -/
lemma Bnd.eventually (h : Bnd x y r d) (k : Bnd y x r' d')
    (hn : rate X = 1) (hl : len x = len y) {s : ℝ} (hs : 0 < s) (hd : dist x y ≤ s) :
    ∀ᶠ w in 𝓝 (0:ℝ), 0 ≤ w → Bnd (dil w x) (dil w y) s (s * w^2) := by
  have : (displ x y).real Set.univ = 1 := (displ_mass x y).trans hn
  have : IsProbabilityMeasure (displ x y) := ⟨by simpa using congrArg ENNReal.ofReal this⟩
  have hz : ∫ t, t ∂displ x y = 0 := by rw [displ_mean, hl, sub_self]
  have hc : ∫ t, t^2 ∂displ x y < 2 * s^2 := by
    rw [displ_second (bt_tight _) (bt_tight _)]
    exact (pow_le_pow_left₀ dist_nonneg hd _).trans_lt (by nlinarith)
  have ht : Tendsto (s⁻¹ * ·) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).tendsto.const_mul s⁻¹
  filter_upwards [ht.eventually (tiny (h.interior k) hz hc)] with w hw hw'
  refine ⟨hs, moment_dil hw' ?_⟩
  rwa [show s * w^2 / s = s^2 * (s⁻¹*w)^2 by field_simp]

end OAI.NumberTheory.ShaFiniteness.Edge
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Edge.Tiny ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

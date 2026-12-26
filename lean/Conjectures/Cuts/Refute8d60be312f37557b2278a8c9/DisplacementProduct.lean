import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.TiltGeometry

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.AR.Slab -/
noncomputable section FromHWARSlab

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Slab

def within (a b u : ℝ) := min (max u a) b

def potential (δ a u v : ℝ) := max (max u v - δ - max a (min u v + δ)) 0

lemma bound {δ : ℝ} (h : 0 ≤ δ) (a u v : ℝ) : ‖potential δ a u v‖ ≤ |u - v| := by
  rw [potential, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), abs_eq_max_neg]
  grind

lemma step {δ a b : ℝ} (h : a < b) (k : b - a ≤ δ) (u v : ℝ) :
    potential δ a u v - potential δ b u v ≤
      (within a b u - within a b v) ^ 2 / (b - a) := by
  rcases le_or_gt (potential δ a u v) (potential δ b u v) with g | g
  · exact (sub_nonpos.mpr g).trans (div_nonneg (sq_nonneg _) (sub_nonneg.mpr h.le))
  have e : (within a b u - within a b v) ^ 2 = (b - a) ^ 2 := by
    rw [sq_eq_sq_iff_eq_or_eq_neg]
    unfold potential at g
    unfold within
    grind
  rw [e, sq, mul_div_cancel_right₀ _ (sub_ne_zero.mpr h.ne')]
  unfold potential
  grind

variable {Z : Type*} [WBT Z]

def clipTo (z : Z) (a b : ℝ) (p : Z) : Z := (p ⊔ shift z a) ⊓ shift z b

lemma slice (z p q : Z) {a b : ℝ} (h : a < b) :
    dist (clipTo z a b p) (clipTo z a b q) ^ 2 / (b - a) ≤
      d1 (p ⊔ shift z a) (q ⊔ shift z a) - d1 (p ⊔ shift z b) (q ⊔ shift z b) := by
  have m := monotone_shift z h.le
  refine le_trans (b := d1 (clipTo z a b p) (clipTo z a b q)) ?_ ?_
  · rw [div_le_iff₀' (sub_pos.mpr h), d1_eq_sub, ← dist_inf_sup]
    apply dist_sq_le_of_le (inf_le_left.trans le_sup_left)
    refine (sup_le inf_le_right inf_le_right).trans ?_
    have l r : shift z a ≤ clipTo z a b r := le_inf le_sup_right m
    simpa [shift_shift] using shift_mono (b - a) (le_inf (l p) (l q))
  · rw [le_sub_iff_add_le]
    simpa only [clipTo, sup_assoc, sup_eq_right.mpr m, d1_self, add_zero]
      using d1_sort (p ⊔ shift z a) (shift z b) (q ⊔ shift z a) (shift z b)

lemma smallSteps {δ : ℝ} (h : 0 < δ) {F : ℝ → ℝ}
    (k : ∀ a b, a < b → b - a ≤ δ → F a ≤ F b) : Monotone F := by
  intro a b ab
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  rw [div_lt_iff₀ h] at hn
  induction n generalizing a with
  | zero => simp at hn; exact False.elim (hn.not_ge ab)
  | succ n ih =>
    rcases ab.eq_or_lt with rfl | lt
    · exact le_rfl
    rcases le_or_gt (b - a) δ with w | w
    · exact k _ _ lt w
    refine (k a (a + δ) (by linarith) (by linarith)).trans (ih (by linarith) ?_)
    push_cast at hn; linarith

lemma comparison {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {u v : Ω → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    {z p q : Z}
    (energy : ∀ a b : ℝ, a < b →
      Integrable (fun w => (within a b (u w) - within a b (v w)) ^ 2) μ ∧
      (∫ w, (within a b (u w) - within a b (v w)) ^ 2 ∂μ) ≤
        dist (clipTo z a b p) (clipTo z a b q) ^ 2) :
    (∫ w, |u w - v w| ∂μ) ≤ d1 p q := by
  let P δ a w := potential δ a (u w) (v w)
  have ip δ a : Integrable (P δ a) μ :=
    ((((hu.sup hv).sub (integrable_const _)).sub ((integrable_const _).sup
      ((hu.inf hv).add (integrable_const _)))).sup (integrable_const _))
  let D a := d1 (p ⊔ shift z a) (q ⊔ shift z a)
  have mono {δ : ℝ} (hd : 0 < δ) : Monotone (fun a => (∫ w, P δ a w ∂μ) - D a) := by
    apply smallSteps hd
    intro a b h k
    apply (show ∀ {a b c d : ℝ}, a - c ≤ b - d → a - b ≤ c - d from by intros; linarith)
    rw [← integral_sub (ip ..) (ip ..)]
    obtain ⟨i, e⟩ := energy a b h
    refine le_trans ?_ ((div_le_div_of_nonneg_right e (sub_nonneg.mpr h.le)).trans
      (slice z p q h))
    rw [← integral_div]
    exact integral_mono ((ip ..).sub (ip ..)) (i.div_const _) fun w => step h k ..
  have ip₀ : Integrable (fun w => |u w - v w|) μ := (hu.sub hv).abs
  have upper {δ : ℝ} (hd : 0 < δ) (a : ℝ) : (∫ w, P δ a w ∂μ) ≤ d1 p q := by
    have zeroLim : Tendsto (fun b => ∫ w, P δ b w ∂μ) atTop (𝓝 0) := by
      rw [← integral_zero Ω ℝ (μ := μ)]
      refine tendsto_integral_filter_of_dominated_convergence _
        (.of_forall fun b => (ip ..).1) (.of_forall fun b => .of_forall fun _ => bound hd.le ..)
        ip₀ (.of_forall fun w => tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop (max (u w) (v w))] with b hb
      symm
      exact max_eq_right (sub_nonpos.mpr (le_max_of_le_left (by linarith)))
    suffices (∫ w, P δ a w ∂μ) - D a ≤ 0 from
      (sub_nonpos.mp this).trans (d1_sup_right_le ..)
    exact ge_of_tendsto zeroLim ((eventually_ge_atTop a).mono fun b hb =>
      (mono hd hb).trans (sub_le_self _ (d1_nonneg ..)))
  refine le_of_tendsto (f := fun t : ℝ => ∫ w, P t⁻¹ (-t) w ∂μ) ?_
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => upper (inv_pos.mpr ht) (-t))
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun t => (ip ..).1) ((eventually_ge_atTop 0).mono fun t ht =>
      .of_forall fun _ => bound (inv_nonneg.mpr ht) ..)
    ip₀ (.of_forall fun w => ?_)
  have l : Tendsto (fun t : ℝ => max (|u w - v w| - 2 * t⁻¹) 0) atTop (𝓝 |u w - v w|) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ) |>.const_mul 2).const_sub |u w - v w|).max
      (tendsto_const_nhds (x := 0))
  refine l.congr' ?_
  filter_upwards [eventually_ge_atTop (-(min (u w) (v w))), eventually_ge_atTop 0] with t ht h0
  unfold P potential
  rw [max_eq_right (show -t ≤ min (u w) (v w) + t⁻¹ from by linarith [inv_nonneg.mpr h0]),
    abs_eq_max_neg]
  grind

end Conjectures.Bsd.SeedC03.HeckeWeil.AR.Slab

end
end
end FromHWARSlab

/- HW.AR.ProductProof -/
noncomputable section FromHWARProductProof

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Slab

local instance : DisplAPI := displAPI
local instance : StrikeAPI := strikeAPI

variable {X Y Z : Type*} [BT X] [BT Y] [BT Z]

structure Beam (f : X → Z) : Prop where
  mono : Monotone f
  ray x s : f (shift x s) = shift (f x) s
  iso x y : dist (f x) (f y) ^ 2 = dist x y ^ 2

namespace Beam
variable {f : X → Z} (k : Beam f)
include k

lemma rate_eq : rate Z = rate X := by
  have h := k.iso (shift 0 1) 0
  rwa [k.ray, dist_sq_shift, dist_sq_shift, dist_self, dist_self, sub_self, sub_self,
    one_pow, mul_one, mul_one, add_right_inj, mul_one] at h

lemma lengths (x y : X) : len (f y) - len (f x) = len y - len x := by
  have h := k.iso (shift y 1) x
  rw [k.ray, dist_sq_shift, k.iso, k.rate_eq, dist_sq_shift] at h
  linarith

lemma sort (x y : X) :
    f (x ⊓ y) = f x ⊓ f y ∧ f (x ⊔ y) = f x ⊔ f y := by
  have a := le_inf (k.mono (inf_le_left (a := x) (b := y))) (k.mono inf_le_right)
  have b : f x ⊓ f y ≤ f x ⊔ f y := inf_le_left.trans le_sup_left
  have c : f x ⊔ f y ≤ f (x ⊔ y) := sup_le (k.mono le_sup_left) (k.mono le_sup_right)
  have p := dist_sq_chain a (b.trans c)
  have q := dist_sq_chain b c
  rw [dist_inf_sup, k.iso] at q
  rw [k.iso, dist_inf_sup] at p
  rw [← dist_eq_zero, eq_comm (a := f (x ⊔ y)), ← dist_eq_zero (x := _ ⊔ _)]
  constructor
  · apply sq_eq_zero_iff.mp
    linarith [sq_nonneg (dist (f x ⊔ f y) (f (x ⊔ y))),
      sq_nonneg (dist (f (x ⊓ y)) (f x ⊓ f y))]
  · apply sq_eq_zero_iff.mp
    linarith [sq_nonneg (dist (f x ⊔ f y) (f (x ⊔ y))),
      sq_nonneg (dist (f (x ⊓ y)) (f x ⊓ f y))]

lemma clip (o x : X) (a b : ℝ) :
    f (clipTo o a b x) = clipTo (f o) a b (f x) := by
  rw [clipTo, (k.sort ..).1, (k.sort ..).2, k.ray, k.ray]
  rfl

end Beam

structure Draw (μ : Measure ℝ) (o x : X) (u : ℝ → ℝ) : Prop where
  meas : Measurable u
  law : μ.map u = displ o x

namespace Draw
variable {μ : Measure ℝ} {o x : X} {u : ℝ → ℝ} (d : Draw μ o x u)
include d

lemma slide (s : ℝ) : Draw μ o (shift x s) (fun t => u t + s) :=
  ⟨d.meas.add_const _,
    by rw [displ_shift_right, ← d.law, Measure.map_map (by fun_prop) d.meas]; rfl⟩

lemma clip (a b : ℝ) : Draw μ o (clipTo o a b x) (fun t => within a b (u t)) := by
  refine ⟨(d.meas.sup measurable_const).inf measurable_const, ?_⟩
  rw [clipTo, displ_inf, displ_sup, ← d.law, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) d.meas]
  congr 1
  ext t
  simp [within, max_comm, min_comm]

lemma integrable : Integrable u μ :=
  ((integrable_map_measure measurable_id'.aestronglyMeasurable d.meas.aemeasurable).mp
    (by rw [d.law]; exact displ_int ..))

lemma intSq : Integrable (fun t => u t ^ 2) μ :=
  (integrable_map_measure (measurable_id'.pow_const 2).aestronglyMeasurable d.meas.aemeasurable).mp
    (by rw [d.law]; exact displ_sq ..)

lemma mean : (∫ t, u t ∂μ) = len x - len o := by
  rw [← displ_mean, ← d.law, integral_map d.meas.aemeasurable (by fun_prop)]

lemma sq : (∫ t, u t ^ 2 ∂μ) = dist o x ^ 2 := by
  rw [← area_bt, ← displ_area, ← d.law, integral_map d.meas.aemeasurable (by fun_prop)]

end Draw

structure Axes (o : X) (r : Y) (f : X → Z) (g : Y → Z) : Prop where
  left : Beam f
  right : Beam g
  corner : f o = g r
  mixed x y : dist (f x) (g y) ^ 2 = dist o x ^ 2 + dist r y ^ 2 -
    2 * ((len x - len o) * (len y - len r))

namespace Axes

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {o x : X} {r y : Y} {f : X → Z} {g : Y → Z} (k : Axes o r f g)
  {u v : ℝ → ℝ} (d : Draw μ o x u) (e : Draw ν r y v)

include k d e

lemma energy :
    Integrable (fun z => (u z.1 - v z.2) ^ 2) (μ.prod ν) ∧
    (∫ z, (u z.1 - v z.2) ^ 2 ∂μ.prod ν) = dist (f x) (g y) ^ 2 := by
  have p := d.intSq.comp_fst ν
  have q := e.intSq.comp_snd μ
  have m := (d.integrable.mul_prod e.integrable).const_mul 2
  rw [show (fun z : ℝ × ℝ => (u z.1 - v z.2) ^ 2) =
      fun z => u z.1 ^ 2 + v z.2 ^ 2 - 2 * (u z.1 * v z.2) from funext fun z => by ring]
  refine ⟨(p.add q).sub m, ?_⟩
  erw [integral_sub (p.add q) m, integral_add p q,
    integral_fun_fst (fun t => u t ^ 2), integral_fun_snd (fun t => v t ^ 2),
    integral_const_mul, integral_prod_mul, d.sq, e.sq, d.mean, e.mean, k.mixed]
  simp

lemma mean : (∫ z, u z.1 - v z.2 ∂μ.prod ν) = len (f x) - len (g y) := by
  rw [integral_sub (d.integrable.comp_fst ν) (e.integrable.comp_snd μ),
    integral_fun_fst, integral_fun_snd, d.mean, e.mean, ← k.left.lengths, ← k.right.lengths,
    k.corner]
  simp

lemma positive :
    (∫ z, max (u z.1 - v z.2) 0 ∂μ.prod ν) ≤ gap (f x) (g y) := by
  have c := comparison (d.integrable.comp_fst ν) (e.integrable.comp_snd μ)
    (z := f o) (p := f x) (q := g y) (by
      intro a b _
      rw [← k.left.clip, k.corner, ← k.right.clip]
      obtain ⟨i, m⟩ := k.energy (d.clip a b) (e.clip a b)
      exact ⟨i, m.le⟩)
  have w : Integrable (fun z => u z.1 - v z.2) (μ.prod ν) :=
    (d.integrable.comp_fst _).sub (e.integrable.comp_snd _)
  rw [show (fun z : ℝ × ℝ => max (u z.1 - v z.2) 0) =
    fun z => (|u z.1 - v z.2| + (u z.1 - v z.2)) / 2 from
      funext fun z => by rw [abs_eq_max_neg]; grind,
    integral_div, integral_add w.abs w, k.mean d e]
  rw [d1_eq] at c
  linarith [gap_sub_rev (f x) (g y)]

set_option maxHeartbeats 500000 in
lemma law (rz : rate Z = 1) :
    (μ.prod ν).map (fun z => u z.1 - v z.2) = displ (g y) (f x) := by
  have m := (d.meas.comp measurable_fst).sub (e.meas.comp measurable_snd)
  change Measurable (fun z : ℝ × ℝ => u z.1 - v z.2) at m
  obtain ⟨ip, hp⟩ := k.energy d e
  refine (strike_dominance
    ((integrable_map_measure (by fun_prop) m.aemeasurable).mpr ip)
    (displ_sq ..) ?_ ?_ ?_).resolve_right ?_
  · rw [displ_mass, rz, map_measureReal_apply m .univ]
    simp
  · rw [displ_mean, integral_map m.aemeasurable (by fun_prop), k.mean d e]
  · intro s
    rw [displ_call, call, strike, integral_map m.aemeasurable (by fun_prop),
      ← k.right.ray]
    refine le_trans (le_of_eq ?_) (k.positive d (e.slide s))
    apply integral_congr_ae
    exact Eventually.of_forall fun z => congrArg (fun a : ℝ => max a 0)
      (show u z.1 - v z.2 - s = u z.1 - (v z.2 + s) by ring)
  · rw [integral_map m.aemeasurable (by fun_prop), hp, displ_area, area_bt, dist_comm]
    exact lt_irrefl _

end Axes

lemma prob (r : rate X = 1) (a b : X) : IsProbabilityMeasure (displ a b) :=
  ⟨by rw [← ofReal_measureReal, displ_mass, r, ENNReal.ofReal_one]⟩

end Slab
open Slab

local instance : DisplAPI := displAPI

lemma productDisplAPI : ProductDisplAPI where
  displ_prod rX rY f mono sx sy mixed x x' y y' := by
    have k : Axes x y' (fun u => f u y') (fun v => f x v) := by
      refine ⟨⟨fun _ _ h => mono h le_rfl, fun u => sx u _, fun u v => ?_⟩,
        ⟨fun _ _ h => mono le_rfl h, sy x, fun u v => ?_⟩, rfl, fun u v => ?_⟩
      · simp [mixed]
      · simp [mixed]
      · rw [mixed, dist_comm u x]
        ring
    have := prob rX x x'
    have := prob rY y y'
    have d : Draw (displ x x') x x' id := ⟨measurable_id, Measure.map_id⟩
    have e : Draw (displ y y') y' y (fun t => -t) := ⟨measurable_neg, displ_rev ..⟩
    simpa using (k.law d e (k.left.rate_eq.trans rX)).symm

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARProductProof

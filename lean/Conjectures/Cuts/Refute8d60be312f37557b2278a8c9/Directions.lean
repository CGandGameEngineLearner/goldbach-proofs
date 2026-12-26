import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.AR.TitsMetric -/
noncomputable section FromHWARTitsMetric

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

variable {X : Type*} [Cat X]

namespace Tits

theorem ext {a b : Tits X} (h : a.path = b.path) : a = b := by
  rcases a with ⟨a, ha, na⟩
  rcases b with ⟨b, hb, nb⟩
  change a = b at h
  subst b
  rfl

instance : Zero (Tits X) where
  zero := ⟨fun _ => 0, fun _ _ => by simp, fun _ _ => rfl⟩

@[simp] lemma zero_apply (s : ℝ) : (0 : Tits X) s = 0 := rfl

instance : Dist (Tits X) where
  dist a b := limUnder atTop (fun t => dist (a t) (b t) / t)

lemma chord_mul (a : Tits X) {t : ℝ} (ht : 0 ≤ t) (u : I) :
    chord 0 (a t) u = a (u * t) := by simpa using a.isRay.chord le_rfl ht u

lemma ratio_mono (a b : Tits X) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    dist (a s) (b s) / s ≤ dist (a t) (b t) / t := by
  rw [div_le_iff₀ hs, ← a.chord_fraction hs.le hst, ← b.chord_fraction hs.le hst]
  refine (dist_chord_tip ..).trans_eq ?_
  rw [fraction_eq hs.le hst]
  ring

lemma tends (a b : Tits X) :
    Tendsto (fun t => dist (a t) (b t) / t) atTop (𝓝 (dist a b)) := by
  let f (t : ℝ) := dist (a (max t 1)) (b (max t 1)) / max t 1
  have ht (t : ℝ) : 0 < max t 1 := zero_lt_one.trans_le (le_max_right ..)
  have hm : Monotone f := fun s _ h =>
    ratio_mono a b (ht s) (max_le_max h le_rfl)
  have hb : BddAbove (Set.range f) := by
    refine ⟨size (a 1) + size (b 1), ?_⟩
    rintro _ ⟨t, rfl⟩
    unfold f
    rw [div_le_iff₀ (ht t)]
    refine (dist_le_size_add ..).trans_eq ?_
    rw [a.size_apply (ht t).le, b.size_apply (ht t).le]
    ring
  refine tendsto_nhds_limUnder ⟨_, (tendsto_atTop_ciSup hm hb).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  simp [f, ht]

lemma apply_dist (a b : Tits X) {s : ℝ} (hs : 0 ≤ s) :
    dist (a s) (b s) ≤ s * dist a b := by
  rcases hs.eq_or_lt with rfl | h
  · simp
  rw [← div_le_iff₀' h]
  refine ge_of_tendsto (tends ..) ?_
  filter_upwards [eventually_ge_atTop s] with t ht using ratio_mono a b h ht

instance : MetricSpace (Tits X) where
  dist_self a := tendsto_nhds_unique (tends a a) (by simp)
  dist_comm a b := tendsto_nhds_unique_of_eventuallyEq (tends ..) (tends ..)
    (.of_forall fun _ => by simp only [dist_comm])
  dist_triangle a b c := by
    refine le_of_tendsto_of_tendsto (tends ..) ((tends ..).add (tends ..)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle ..) ht

  eq_of_dist_eq_zero {a b} h := by
    apply Tits.ext; funext s
    rcases le_total s 0 with hs | hs
    · rw [a.nonpos hs, b.nonpos hs]
    exact dist_le_zero.mp ((apply_dist a b hs).trans_eq (by rw [h, mul_zero]))

lemma size_eq (a : Tits X) : size a = size (a 1) := by
  refine tendsto_nhds_unique_of_eventuallyEq (tends a 0) tendsto_const_nhds ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [zero_apply, dist_origin, a.size_apply ht.le, mul_div_cancel_left₀ _ ht.ne']

lemma dist_le_iff {a b : Tits X} {r : ℝ} :
    dist a b ≤ r ↔ ∀ t, 0 < t → dist (a t) (b t) ≤ t * r := by
  refine ⟨fun h t ht => (apply_dist a b ht.le).trans
    (mul_le_mul_of_nonneg_left h ht.le), fun h => le_of_tendsto (tends ..) ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using (div_le_iff₀' ht).mpr (h t ht)

open scoped NNReal in
lemma lipschitz_apply (s : ℝ) :
    LipschitzWith s.toNNReal (fun a : Tits X => a s) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rcases le_total s 0 with hs | hs
  · rw [a.nonpos hs, b.nonpos hs, dist_self]; positivity
  rw [Real.coe_toNNReal _ hs]; exact apply_dist a b hs

instance : CompleteSpace (Tits X) := by
  refine Metric.complete_of_cauchySeq_tendsto (fun f hf => ?_)
  choose p hp using fun s : ℝ => cauchySeq_tendsto_of_complete
    (show CauchySeq (fun n => f n s) from (lipschitz_apply s).uniformContinuous.comp_cauchySeq hf)
  have hr : IsRay p := by
    intro s t hs ht
    exact tendsto_nhds_unique_of_eventuallyEq ((hp s).dist (hp t))
      (((hp _).dist (hp _)).const_mul _)
      (.of_forall fun n => (f n).isRay hs ht)
  let a : Tits X := ⟨p, hr, fun s hs => tendsto_nhds_unique_of_eventuallyEq (hp s)
    tendsto_const_nhds (.of_forall fun n => (f n).nonpos hs)⟩
  refine ⟨a, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [dist_le_iff]
  intro t ht
  apply le_of_tendsto (tendsto_const_nhds.dist (hp t))
  filter_upwards [eventually_ge_atTop N] with m hm using
    dist_le_iff.mp (hN n hn m hm).le t ht

end Tits

def Heads (x : ℝ → X) (a : Tits X) : Prop :=
  Tendsto (fun t => dist (x t) (a t) / t) atTop (𝓝 0)

def Rayed (x : ℝ → X) : Prop := ∃ a : Tits X, Heads x a

lemma Tits.heads (a : Tits X) : Heads a a := by simp [Heads]

lemma heads_const (x : X) : Heads (fun _ => x) 0 :=
  (tendsto_const_nhds (x := dist x 0)).div_atTop tendsto_id

namespace Heads

variable {x y : ℝ → X} {a b : Tits X}

lemma rayed (hx : Heads x a) : Rayed x := ⟨_, hx⟩

lemma congr' (hx : Heads x a) (h : x =ᶠ[atTop] y) : Heads y a :=
  Tendsto.congr' (h.mono (fun t ht => congrArg (fun p => dist p (a t) / t) ht)) hx

lemma of_near (hx : Heads x a) (h : Tendsto (fun t => dist (y t) (x t) / t) atTop (𝓝 0)) :
    Heads y a := by
  unfold Heads at *
  have hg := h.add hx
  rw [add_zero] at hg
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using div_nonneg dist_nonneg ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle ..) ht

lemma of_bound {c : ℝ → ℝ} (hx : Heads x a) (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, dist (y t) (x t) / t ≤ c t) :
    Heads y a :=
  hx.of_near (squeeze_zero'
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => div_nonneg dist_nonneg ht) h hc)

lemma of_bounded (hx : Heads x a) {C : ℝ}
    (h : ∀ᶠ t in atTop, dist (y t) (x t) ≤ C) :
    Heads y a := by
  refine hx.of_bound ((tendsto_const_nhds (x := C)).div_atTop tendsto_id) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), h] with t ht h using
    div_le_div_of_nonneg_right h ht

lemma toward (hx : Heads x a) (s : ℝ) (p : X) :
    Tendsto (fun t => chord p (x t) (fraction s t)) atTop (𝓝 (flow a p s)) := by
  refine (tendsto_flow a p s).congr_dist ?_
  unfold Heads at hx
  have hu := hx.const_mul (max s 0)
  rw [mul_zero] at hu
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop s] with t ht hst
  apply (dist_chord_tip ..).trans_eq
  rcases le_total 0 s with hs | hs
  · rw [fraction_eq hs hst, max_eq_left hs, dist_comm]
    ring
  · simp [fraction_nonpos hs ht, hs]

lemma radial (hx : Heads x a) (s : ℝ) :
    Tendsto (fun t => chord 0 (x t) (fraction s t)) atTop (𝓝 (a s)) := by
  simpa only [flow_zero] using hx.toward s 0

lemma ray_eq (hx : Heads x a) (hr : IsRay x) {s : ℝ} (hs : 0 ≤ s) :
    x s = flow a (x 0) s :=
  tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hx.toward ..)
    ((eventually_ge_atTop s).mono fun _ ht => (hr.chord_fraction hs ht).symm)

lemma unique (ha : Heads x a) (hb : Heads x b) : a = b := by
  apply Tits.ext; funext s
  exact tendsto_nhds_unique (ha.radial s) (hb.radial s)

lemma dist (hx : Heads x a) (hy : Heads y b) :
    Tendsto (fun t => dist (x t) (y t) / t) atTop (𝓝 (dist a b)) := by
  refine (a.tends b).congr_dist ?_
  unfold Heads at hx hy
  have hu := hx.add hy
  rw [add_zero] at hu
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg ht, ← add_div]
  refine div_le_div_of_nonneg_right ?_ ht
  have hi := abs_le.mp (abs_dist_sub_le (x t) (a t) (b t))
  have hj := abs_le.mp (abs_dist_sub_le (y t) (b t) (x t))
  rw [dist_comm (y t) (x t), dist_comm (b t) (x t)] at hj
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma size (hx : Heads x a) :
    Tendsto (fun t => size (x t) / t) atTop (𝓝 (size a)) :=
  hx.dist (heads_const 0)

end Heads

lemma Tits.heads_flow (a : Tits X) (p : X) : Heads (flow a p) a :=
  a.heads.of_bounded (.of_forall fun _ => dist_flow_apply ..)

def heading (x : ℝ → X) : Tits X := by
  classical
  exact if h : Rayed x then h.choose else 0

lemma Rayed.heading {x : ℝ → X} (hx : Rayed x) : Heads x (heading x) := by
  rw [AR.heading, dite_eq_left hx]
  exact hx.choose_spec

lemma Heads.heading {x : ℝ → X} {a} (hx : Heads x a) : heading x = a :=
  hx.rayed.heading.unique hx

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARTitsMetric

/- HW.AR.Rayed -/
noncomputable section FromHWARRayed

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT
open scoped Topology unitInterval

variable {X : Type*} [Cat X]

lemma isRay_of_radial {x : ℝ → X}
    (h : ∀ t, 0 < t → ∀ s, 0 ≤ s → s ≤ t → chord (x 0) (x t) (fraction s t) = x s) :
    IsRay x := by
  intro s t hs ht
  obtain ⟨u, h1, hs', ht'⟩ : ∃ u : ℝ, 1 ≤ u ∧ s ≤ u ∧ t ≤ u :=
    ⟨1 + s + t, by linarith, by linarith, by linarith⟩
  have hu := zero_lt_one.trans_le h1
  rw [← h _ hu _ hs hs', ← h _ hu _ ht ht', ← h _ hu _ zero_le_one h1, dist_chord_time,
    dist_comm (x 0) (chord ..), dist_chord_left, Subtype.dist_eq, Real.dist_eq,
    fraction_eq hs hs', fraction_eq ht ht', fraction_eq zero_le_one h1, ← sub_div,
    abs_div, abs_of_pos hu]
  ring

namespace Rayed

lemma of_radial {x : ℝ → X}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, ∀ t, s ≤ t →
      dist (x s) (chord 0 (x t) (fraction s t)) ≤ ε * s) :
    Rayed x := by
  have hz (r : ℝ) :
      ∃ p, Tendsto (fun t => chord 0 (x t) (fraction r t)) atTop (𝓝 p) := by
    rcases le_or_gt r 0 with hr | hr
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [fraction_nonpos hr ht, chord_zero]
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
    obtain ⟨s, hs, hs'⟩ := ((eventually_ge_atTop r).and (h (ε / r / 2) (by positivity))).exists
    have hs0 := hr.trans_le hs
    refine ⟨s, fun t ht => ?_⟩
    rw [fraction_trans hs0 hs ht, ← chord_chord_tip, dist_comm]
    apply (dist_chord_tip ..).trans_lt
    apply (mul_le_mul_of_nonneg_left (hs' _ ht) (fraction r s).2.1).trans_lt
    rw [fraction_eq hr.le hs]
    exact lt_of_eq_of_lt (by field_simp) (half_lt_self hε)
  choose p hp using hz
  have h0 {r} (hr : r ≤ 0) : p r = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (hp r) tendsto_const_nhds (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [fraction_nonpos hr ht, chord_zero])
  have hr : IsRay p := by
    refine isRay_of_radial (fun s hs r _ hrs => ?_)
    rw [h0 le_rfl]
    apply tendsto_nhds_unique_of_eventuallyEq
      (tendsto_chord tendsto_const_nhds (hp s) tendsto_const_nhds) (hp r)
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [chord_chord_tip, ← fraction_trans hs hrs ht]
  refine ⟨⟨p, hr, @h0⟩, Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), h (ε / 2) (by positivity)] with s hs hs'
  have he : dist (x s) (p s) ≤ ε / 2 * s :=
    le_of_tendsto (tendsto_const_nhds.dist (hp s))
      ((eventually_ge_atTop s).mono fun _ ht => hs' _ ht)
  change dist (dist (x s) (p s) / s) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt ((div_le_iff₀ hs).mpr he) (half_lt_self hε)

lemma of_pair {x : ℝ → X} (a b : Tits X) (c : ℝ)
    (h : ∀ s t, 0 < s → s ≤ t →
      dist (x s) (chord 0 (x t) (fraction s t)) ^ 2 ≤
        c * (((fraction s t : ℝ) * dist (a t) (b t)) ^ 2 - dist (a s) (b s) ^ 2)) :
    Rayed x := by
  let f (s : ℝ) := c * (dist (a s) (b s) / s) ^ 2
  have hf : CauchySeq f := ((a.tends b).pow 2 |>.const_mul c).cauchySeq
  refine of_radial fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε ^ 2) (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop N] with s hs hs'
  intro t ht
  have hd : f t - f s ≤ ε ^ 2 :=
    (le_abs_self _).trans (hN t (hs'.trans ht) s hs').le
  refine le_of_sq_le_sq ((h s t hs ht).trans ?_) (by positivity)
  rw [fraction_eq hs.le ht, mul_pow ε]
  refine Eq.le ?_ |>.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg s))
  have ht0 := hs.trans_le ht
  unfold f
  field_simp

end Rayed

lemma IsRay.rayed {x : ℝ → X} (hx : IsRay x) : Rayed x := by
  refine Rayed.of_radial fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (size (x 0) / ε)] with s hs hs'
  intro t ht
  rw [← hx.chord_fraction hs ht]
  exact (dist_chord_base_le ..).trans ((div_le_iff₀' hε).mp hs')

variable {Y Z : Type*} [Cat Y] [Cat Z] {x : ℝ → X} {y : ℝ → Y}

lemma Heads.map₂ {f : X → Y → Z}
    (hf : ∀ x x' y y', Dist.dist (f x y) (f x' y') ≤ Dist.dist x x' + Dist.dist y y')
    {a b e} (hx : Heads x a) (hy : Heads y b)
    (h : Heads (fun t => f (a t) (b t)) e) :
    Heads (fun t => f (x t) (y t)) e := by
  unfold Heads at hx hy
  have hc := hx.add hy
  rw [zero_add] at hc
  refine h.of_bound hc ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hf ..) ht

lemma Rayed.map₂ {f : X → Y → Z}
    (hf : ∀ x x' y y', dist (f x y) (f x' y') ≤ dist x x' + dist y y')
    (hr : ∀ (a : Tits X) (b : Tits Y), Rayed (fun t => f (a t) (b t)))
    (hx : Rayed x) (hy : Rayed y) :
    Rayed (fun t => f (x t) (y t)) :=
  (Heads.map₂ hf hx.heading hy.heading (hr _ _).heading).rayed

lemma Rayed.map₂_affine {f : X → Y → Z}
    (hf : ∀ x x' y y', dist (f x y) (f x' y') ≤ dist x x' + dist y y')
    (hg : ∀ x x' y y' t, f (chord x x' t) (chord y y' t) = chord (f x y) (f x' y') t)
    (hx : Rayed x) (hy : Rayed y) :
    Rayed (fun t => f (x t) (y t)) := by
  refine hx.map₂ hf (fun a b => ?_) hy
  refine IsRay.rayed (isRay_of_radial fun t _ s hs hst => ?_)
  rw [← hg, a.isRay.chord_fraction hs hst, b.isRay.chord_fraction hs hst]

lemma Rayed.map {f : X → Y} (hx : Rayed x) (hf : Isometry f) :
    Rayed (fun t => f (x t)) :=
  map₂_affine (f := fun x _ => f x)
    (fun _ _ _ _ => (hf.dist_eq ..).le.trans (le_add_of_nonneg_right dist_nonneg))
    (fun x x' _ _ t => hf.map_chord x x' t) hx hx

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARRayed

/- HW.AR.TitsCone -/
noncomputable section FromHWARTitsCone

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

variable {X : Type*} [Cat X]

private lemma chord_nonexp (u : I) (x x' y y' : X) :
    dist (chord x y u) (chord x' y' u) ≤ dist x x' + dist y y' :=
  (dist_chord_le ..).trans (add_le_add
    (mul_le_of_le_one_left dist_nonneg (sub_le_self _ u.2.1))
    (mul_le_of_le_one_left dist_nonneg u.2.2))

lemma Rayed.chord {x y : ℝ → X} (hx : Rayed x) (hy : Rayed y) (u : I) :
    Rayed (fun t => chord (x t) (y t) u) := by
  refine hx.map₂ (f := fun x y => AR.chord x y u) (chord_nonexp u) (fun a b => ?_) hy
  refine Rayed.of_pair a b ((1 - (u : ℝ)) * u) (fun s t hs hst => ?_)
  let v := fraction s t
  let z := AR.chord 0 (AR.chord (a t) (b t) u) v
  rw [dist_comm]
  apply (cn (a s) (b s) u z).trans
  have ha : dist z (a s) ≤ v * (u * dist (a t) (b t)) := by
    rw [← a.chord_fraction hs.le hst, ← dist_chord_left]
    exact dist_chord_tip ..
  have hb : dist z (b s) ≤ v * ((1 - (u : ℝ)) * dist (a t) (b t)) := by
    rw [← b.chord_fraction hs.le hst, ← dist_chord_right]
    exact dist_chord_tip ..
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ha 2)
    (sub_nonneg.mpr u.2.2)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hb 2) u.2.1
  dsimp only [v] at h1 h2
  linear_combination h1 + h2

namespace Tits

instance : Cat (Tits X) where
  comparison := by
    constructor
    intro a b u
    obtain ⟨c, hc⟩ := a.heads.rayed.chord b.heads.rayed u
    refine ⟨c, fun z => ?_⟩
    apply le_of_tendsto_of_tendsto ((z.heads.dist hc).pow 2)
      ((((z.tends a).pow 2).const_mul _ |>.add (((z.tends b).pow 2).const_mul _)).sub
        (((a.tends b).pow 2).const_mul _))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (cn ..) (sq_nonneg t)
  complete := inferInstance

end Tits

lemma Heads.chord {x y : ℝ → X} {a b} (hx : Heads x a) (hy : Heads y b) (u : I) :
    Heads (fun t => chord (x t) (y t) u) (chord a b u) := by
  obtain ⟨c, hc⟩ := hx.rayed.chord hy.rayed u
  suffices c = AR.chord a b u by rwa [← this]
  apply eq_chord
  · exact le_of_tendsto_of_tendsto' (hc.dist hx) ((hx.dist hy).const_mul _) (fun t => by
      rw [dist_chord_left, mul_div_assoc])
  · exact le_of_tendsto_of_tendsto' (hc.dist hy) ((hx.dist hy).const_mul _) (fun t => by
      rw [dist_chord_right, mul_div_assoc])

namespace Tits

instance : Dil (Tits X) where
  dil r a :=
    { path := fun t => a (max r 0 * t)
      nonpos := fun _ ht => a.nonpos
        (mul_nonpos_of_nonneg_of_nonpos (le_max_right ..) ht)
      isRay := by
        have hr := le_max_right r 0
        refine isRay_of_dist (v := max r 0 * size (a 1)) fun s t hs ht => ?_
        rw [a.dist_apply (mul_nonneg hr hs) (mul_nonneg hr ht),
          ← mul_sub, abs_mul, abs_of_nonneg hr]
        ring }

lemma dil_apply {r : ℝ} (hr : 0 ≤ r) (a : Tits X) (t : ℝ) :
    (dil r a) t = a (r * t) :=
  congrArg a (by rw [max_eq_left hr])

lemma dil_nonpos' {r : ℝ} (hr : r ≤ 0) (a : Tits X) :
    dil r a = 0 := by
  apply Tits.ext; funext t
  change a (max r 0 * t) = 0
  rw [max_eq_right hr, zero_mul, a.at_zero]

instance : Cone (Tits X) where
  dil_nonpos := dil_nonpos'
  dil_one a := by apply Tits.ext; funext t; rw [dil_apply zero_le_one, one_mul]
  dil_mul hr hs a := by
    apply Tits.ext; funext t; rw [dil_apply (mul_nonneg hr hs), dil_apply hr, dil_apply hs]
    congr 1; ring
  dist_dil {r} hr a b := by
    rcases hr.eq_or_lt with rfl | hr
    · rw [dil_nonpos' le_rfl, dil_nonpos' le_rfl, dist_self, zero_mul]
    have h := ((a.tends b).comp (tendsto_id.const_mul_atTop hr)).const_mul r
    apply tendsto_nhds_unique_of_eventuallyEq (tends ..) h
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [dil_apply hr.le, dil_apply hr.le]
    dsimp
    field_simp
  dist_dil_self hr hs a := by
    apply tendsto_nhds_unique_of_eventuallyEq (tends ..) tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [dil_apply hr, dil_apply hs, a.dist_apply (mul_nonneg hr ht.le)
      (mul_nonneg hs ht.le), ← sub_mul, abs_mul, abs_of_pos ht, a.size_eq]
    field_simp

def evalOne (a : Tits X) : X := a 1

lemma evalOne_dil (a : Tits X) (t : ℝ) : evalOne (dil t a) = a t := by
  rcases le_total t 0 with ht | ht
  · rw [dil_nonpos ht, a.nonpos ht]; rfl
  · rw [evalOne, dil_apply ht, mul_one]

lemma isSolar_evalOne : IsSolar (evalOne : Tits X → X) where
  size a := a.size_eq.symm
  dist_le x y := by simpa [evalOne] using apply_dist x y zero_le_one

end Tits

lemma Heads.scale {x : ℝ → X} {a} (hx : Heads x a) {r : ℝ} (hr : 0 ≤ r) :
    Heads (fun t => x (r * t)) (dil r a) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [zero_mul, dil_nonpos (show (0 : ℝ) ≤ 0 from le_rfl)]; exact heads_const _
  unfold Heads at hx
  have h := (hx.comp (tendsto_id.const_mul_atTop hr)).const_mul r
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Tits.dil_apply hr.le]
  dsimp
  field_simp

lemma Rayed.scale {x : ℝ → X} (hx : Rayed x) {r : ℝ} (hr : 0 ≤ r) :
    Rayed (fun t => x (r * t)) :=
  (hx.heading.scale hr).rayed

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARTitsCone

/- HW.AR.TitsAxis -/
noncomputable section FromHWARTitsAxis

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

variable {X : Type*} [Axial X]

namespace Tits

instance : Len (Tits X) := ⟨fun a => len (a 1)⟩

lemma len_eq (a : Tits X) : len a = len (a 1) := rfl

instance : Shift (Tits X) where
  rate := rate X
  shift a r :=
    { path := fun t => shift (a t) (max t 0 * r)
      nonpos := fun _ ht => by simp [a.nonpos ht, ht]
      isRay := by
        refine isRay_of_radial (fun t ht s hs hst => ?_)
        rw [chord_shift, a.at_zero, a.chord_fraction hs hst,
          max_eq_left ht.le, max_eq_left hs, ← mul_assoc _ t, fraction_mul hs hst]
        simp }

@[simp] lemma rate_eq : rate (Tits X) = rate X := rfl

lemma shift_formula (a : Tits X) (r t : ℝ) :
    (shift a r) t = shift (a t) (max t 0 * r) := rfl

lemma shift_apply (a : Tits X) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (shift a r) t = shift (a t) (t * r) := by rw [shift_formula, max_eq_left ht]

instance : Axis (Tits X) where
  rate_nonneg := rate_nonneg (X := X)
  shift_zero a := by apply Tits.ext; funext t; rw [shift_formula, mul_zero, shift_zero]
  shift_shift a r s := by apply Tits.ext; funext t; simp only [shift_formula, shift_shift, mul_add]
  len_zero := len_zero (X := X)
  len_shift a s := by rw [len_eq, shift_apply _ _ zero_le_one, one_mul, len_shift, len_eq, rate_eq]

lemma anchor_apply (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (anchor r : Tits X) t = anchor (t * r) := by
  rw [anchor, anchor, shift_apply _ _ ht, zero_apply]

end Tits

lemma Heads.len {x : ℝ → X} {a} (hx : Heads x a) :
    Tendsto (fun t => len (x t) / t) atTop (𝓝 (len a)) := by
  refine (hx.radial 1).len.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [len_chord, len_zero, fraction_eq zero_le_one ht]
  ring

lemma Heads.shift {x : ℝ → X} {a} (hx : Heads x a) (r : ℝ) :
    Heads (fun t => shift (x t) (t * r)) (shift a r) := by
  unfold Heads at *
  refine hx.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Tits.shift_apply _ _ ht, dist_shift]

lemma Rayed.shift {x : ℝ → X} (hx : Rayed x) (r : ℝ) :
    Rayed (fun t => shift (x t) (t * r)) :=
  (hx.heading.shift r).rayed

namespace Tits

instance : Axial (Tits X) where
  dist_sq_shift a b r := by
    rw [rate_eq]
    apply tendsto_nhds_unique_of_eventuallyEq (((shift a r).tends b).pow 2)
      ((((a.tends b).pow 2).add ((a.heads.len.sub b.heads.len).const_mul _)).add
        tendsto_const_nhds)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [shift_apply _ _ ht.le, div_pow, dist_sq_shift]
    field_simp

instance : AxialCone (Tits X) where

lemma axialSolar_evalOne : AxialSolar (evalOne : Tits X → X) where
  toIsSolar := isSolar_evalOne
  shift a r := by rw [evalOne, shift_apply _ _ zero_le_one, one_mul]; rfl

end Conjectures.Bsd.SeedC03.HeckeWeil.AR.Tits

end
end
end FromHWARTitsAxis

/- HW.AR.ClipMetric -/
noncomputable section FromHWARClipMetric

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter Set
open scoped Topology

variable {X : Type*} [WBT X]

lemma projects_Icc (x : X) {a b : X} (h : a ≤ b) :
    Projects (Icc a b) x (x ⊓ b ⊔ a) := by
  refine ⟨⟨le_sup_right, sup_le inf_le_right h⟩, ?_⟩
  intro z hz
  have hi := (projects_inf x b).sq_le hz.2
  have hj := (projects_sup (x ⊓ b) a).sq_le hz.1
  have hc := cross_nonneg (show x ⊓ b ≤ x from inf_le_left)
    (show x ⊓ b ≤ x ⊓ b ⊔ a from le_sup_left)
  rw [cross, dist_self] at hc
  linarith

lemma projects_clip (x : X) {a b : ℝ} (h : a ≤ b) :
    Projects {y | InCap a b y} x (clip x a b) :=
  projects_Icc x (anchor_mono h)

lemma tight_iff_size (x : X) : Tight x ↔
    Tendsto (fun t => size (clip x (-t) t)) atTop (𝓝 (size x)) := by
  refine ⟨fun h => h.tendsto_clip.size, fun h => ?_⟩
  apply isClosed_tight.mem_of_tendsto (f := fun t => clip x (-t) t) (b := atTop) _ (.of_forall
    fun t => (capped_clip ..).tight)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), (h.pow 2).eventually_const_lt
    (sub_lt_self _ (sq_pos_of_pos hε))] with t ht ht'
  have hg := (projects_clip x ((neg_nonpos.mpr ht).trans ht)).sq_le
    (show InCap (-t) t (0 : X) from ⟨anchor_nonpos (neg_nonpos.mpr ht), anchor_nonneg ht⟩)
  rw [dist_origin, dist_origin] at hg
  rw [dist_comm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)

variable {C : Type*} [WBTCone C] {f : C → X}

lemma AxialSolar.tight_iff (hf : AxialSolar f) (hm : Monotone f)
    (x : C) : Tight (f x) ↔ Tight x := by
  simp only [tight_iff_size, ← hf.map_clip hm, hf.size]

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARClipMetric

/- HW.AR.TitsLat -/
noncomputable section FromHWARTitsLat

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter
open scoped Topology

section
variable {X : Type*} [WBT X]

namespace Tits

instance : PartialOrder (Tits X) where
  le a b := ∀ t, a t ≤ b t
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k t := (h t).trans (k t)
  le_antisymm a b h k := by apply Tits.ext; funext t; exact (h t).antisymm (k t)

lemma le_iff {a b : Tits X} : a ≤ b ↔ ∀ t, a t ≤ b t := .rfl

lemma apex_sort (a b : Tits X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (a s ⊓ b s) (chord 0 (a t ⊓ b t) (fraction s t)) ^ 2 +
    dist (a s ⊔ b s) (chord 0 (a t ⊔ b t) (fraction s t)) ^ 2 ≤
    ((fraction s t : ℝ) * dist (a t) (b t)) ^ 2 - dist (a s) (b s) ^ 2 := by
  rw [← a.chord_fraction hs hst, ← b.chord_fraction hs hst,
    dist_comm, dist_comm (_ ⊔ _)]
  refine (sort_slack (le_inf (chord_mono le_rfl inf_le_left _)
      (chord_mono le_rfl inf_le_right _)) (sup_le (chord_mono le_rfl le_sup_left _)
      (chord_mono le_rfl le_sup_right _))).trans (sub_le_sub ?_ le_rfl)
  apply pow_le_pow_left₀ dist_nonneg
  rw [← dist_inf_sup (a t) (b t)]
  exact dist_chord_tip ..

instance : Min (Tits X) := ⟨fun a b => heading (fun t => a t ⊓ b t)⟩
instance : Max (Tits X) := ⟨fun a b => heading (fun t => a t ⊔ b t)⟩

lemma heads_inf (a b : Tits X) : Heads (fun t => a t ⊓ b t) (a ⊓ b) := by
  refine (Rayed.of_pair (x := fun t => a t ⊓ b t) a b 1 ?_).heading
  intro s t hs hst
  rw [one_mul]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (apex_sort a b hs.le hst)

lemma heads_sup (a b : Tits X) : Heads (fun t => a t ⊔ b t) (a ⊔ b) := by
  refine (Rayed.of_pair (x := fun t => a t ⊔ b t) a b 1 ?_).heading
  intro s t hs hst
  rw [one_mul]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (apex_sort a b hs.le hst)

end Tits

variable {x y : ℝ → X} {a b : Tits X}

lemma Heads.inf (hx : Heads x a) (hy : Heads y b) :
    Heads (fun t => x t ⊓ y t) (a ⊓ b) :=
  map₂ (f := fun x y => x ⊓ y) (fun _ _ _ _ => dist_inf_le ..) hx hy (a.heads_inf b)

lemma Heads.sup (hx : Heads x a) (hy : Heads y b) :
    Heads (fun t => x t ⊔ y t) (a ⊔ b) :=
  map₂ (f := fun x y => x ⊔ y) (fun _ _ _ _ => dist_sup_le ..) hx hy (a.heads_sup b)

lemma Rayed.inf (hx : Rayed x) (hy : Rayed y) :
    Rayed (fun t => x t ⊓ y t) :=
  (hx.heading.inf hy.heading).rayed

lemma Rayed.sup (hx : Rayed x) (hy : Rayed y) :
    Rayed (fun t => x t ⊔ y t) :=
  (hx.heading.sup hy.heading).rayed

lemma Heads.le (hx : Heads x a) (hy : Heads y b) (h : ∀ᶠ t in atTop, x t ≤ y t) :
    a ≤ b := fun s => le_of_tendsto_of_tendsto (hx.radial s) (hy.radial s)
      (h.mono fun _ ht => chord_mono le_rfl ht _)

namespace Tits

instance : Lattice (Tits X) where
  sup := max
  inf := min
  inf_le_left a b := (heads_inf a b).le a.heads (.of_forall fun _ => inf_le_left)
  inf_le_right a b := (heads_inf a b).le b.heads (.of_forall fun _ => inf_le_right)
  le_sup_left a b := a.heads.le (heads_sup a b) (.of_forall fun _ => le_sup_left)
  le_sup_right a b := b.heads.le (heads_sup a b) (.of_forall fun _ => le_sup_right)
  le_inf a b c h k := a.heads.le (heads_inf b c) (.of_forall fun t => le_inf (h t) (k t))
  sup_le a b c h k := (heads_sup a b).le c.heads (.of_forall fun t => sup_le (h t) (k t))

instance : ValLat (Tits X) where
  len_mono _ _ h := len_mono (h 1)
  len_val a b :=
    tendsto_nhds_unique_of_eventuallyEq ((heads_inf a b).len.add (heads_sup a b).len)
      (a.heads.len.add b.heads.len) (by
        filter_upwards with t
        rw [← add_div, ← add_div, len_val])

instance : ShiftLat (Tits X) where
  shift_mono s a b h t := by
    change (shift a s) t ≤ (shift b s) t
    rw [shift_formula, shift_formula]
    exact shift_mono _ (h t)
  monotone_shift a r s h t := by
    rw [shift_formula, shift_formula]
    exact monotone_shift _ (mul_le_mul_of_nonneg_left h (le_max_right ..))

instance : WBT (Tits X) where
  dist_sq_sort a b c d := by
    refine le_of_tendsto_of_tendsto'
      ((((heads_inf a b).dist (heads_inf c d)).pow 2).add
        (((heads_sup a b).dist (heads_sup c d)).pow 2))
      (((a.tends c).pow 2).add ((b.tends d).pow 2)) (fun t => ?_)
    simp only [div_pow, ← add_div]
    exact div_le_div_of_nonneg_right (dist_sq_sort ..) (sq_nonneg _)

instance : WBTCone (Tits X) where
  dil_mono _ _ _ h _ := h _

lemma tight_iff (a : Tits X) : Tight a ↔ Tight (a 1) :=
  (axialSolar_evalOne.tight_iff (fun _ _ h => h 1) a).symm

end Tits

lemma Heads.gap (hx : Heads x a) (hy : Heads y b) :
    Tendsto (fun t => gap (x t) (y t) / t) atTop (𝓝 (gap a b)) :=
  (hx.len.sub (hx.inf hy).len).congr' (.of_forall fun _ => by simp only [AR.gap, sub_div])

lemma Heads.call (hx : Heads x a) (hy : Heads y b) (r : ℝ) :
    Tendsto (fun t => call (x t) (y t) (t * r) / t) atTop (𝓝 (call a b r)) :=
  hy.gap (hx.shift r)

end

variable {X : Type*} [BT X]

instance : BT (Tits X) where
  tight a := a.tight_iff.mpr (bt_tight _)

instance : BTCone (Tits X) where

lemma Tits.orderedSolar_evalOne : OrderedSolar (evalOne : Tits X → X) where
  toAxialSolar := axialSolar_evalOne
  mono _ _ h := h 1

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARTitsLat

/- HW.AR.Tits -/
noncomputable section FromHWARTits

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter
open scoped Topology

variable {X Y : Type*} [Cat X] [Cat Y]
variable {x : ℝ → X} {a : Tits X}

lemma Heads.pair_fixed (hx : Heads x a) (z : X) :
    Tendsto (fun t => pair (x t) z / t) atTop (𝓝 (rayPair a z)) := by
  apply (tendsto_pair_apply ..).congr_dist
  unfold Heads at hx
  have h := hx.mul_const (AR.size z)
  rw [zero_mul] at h
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_pos ht, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (abs_pair_sub_left ..) ht.le

lemma Heads.tendsto_cross (hx : Heads x a) (p z w : X) :
    Tendsto (fun t => cross (x t) p z w / t) atTop (𝓝 (rayPair a z - rayPair a w)) := by
  have h := ((hx.pair_fixed z).sub (hx.pair_fixed w)).add
    ((tendsto_const_nhds (x := pair p w - pair p z)).div_atTop tendsto_id)
  rw [add_zero] at h
  apply h.congr
  intro t
  rw [cross_eq, id_eq]
  ring

lemma Heads.cocycle {f : X → Y} (hf : Isometry f)
    (hx : Heads x a) {e : Tits Y} (he : Heads (fun t => f (x t)) e) (z w : X) :
    rayPair e (f z) - rayPair e (f w) = rayPair a z - rayPair a w := by
  apply tendsto_nhds_unique_of_eventuallyEq (he.tendsto_cross (f 0) ..) (hx.tendsto_cross 0 ..)
  filter_upwards with t
  simp only [Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.cross, hf.dist_eq]

namespace Tits

def mapIso (f : X → Y) (a : Tits X) : Tits Y :=
  heading (fun t => f (a t))

lemma heads_mapIso {f : X → Y} (hf : Isometry f) (a : Tits X) :
    Heads (fun t => f (a t)) (mapIso f a) :=
  (a.heads.rayed.map hf).heading

lemma isometry_mapIso {f : X → Y} (hf : Isometry f) :
    Isometry (mapIso f) :=
  Isometry.of_dist_eq fun a b => tendsto_nhds_unique_of_eventuallyEq
    ((heads_mapIso hf a).dist (heads_mapIso hf b)) (a.tends b)
      (.of_forall fun _ => by simp only [hf.dist_eq])

end Tits

lemma Heads.map {f : X → Y} (hf : Isometry f) (hx : Heads x a) :
    Heads (fun t => f (x t)) (Tits.mapIso f a) :=
  (Tits.heads_mapIso hf a).of_near (by simp only [hf.dist_eq]; exact hx)

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARTits

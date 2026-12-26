import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofB

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.AR.Sun -/
noncomputable section FromHWARSun

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open scoped unitInterval

section
variable {X Y : Type*} [Cone X] [Cat Y] {R : X → Y} (hR : IsSolar R)
include hR

lemma IsSolar.zero : R 0 = 0 := size_eq_zero.mp (by rw [hR.size, size_zero])

lemma IsSolar.lipschitz : LipschitzWith 1 R :=
  .of_dist_le_mul fun x y => by simpa using hR.dist_le x y

lemma IsSolar.continuous : Continuous R := hR.lipschitz.continuous

lemma IsSolar.le_pair (x y : X) : pair x y ≤ pair (R x) (R y) := by
  rw [pair, pair, hR.size, hR.size]
  gcongr
  exact hR.dist_le x y

lemma IsSolar.pair_eq_iff (x y : X) :
    pair (R x) (R y) = pair x y ↔ dist (R x) (R y) = dist x y := by
  rw [pair, pair, hR.size, hR.size, div_left_inj' (by norm_num : (2 : ℝ) ≠ 0),
    sub_right_inj, sq_eq_sq₀ dist_nonneg dist_nonneg]

lemma IsSolar.chord_of_dist {x y : X}
    (h : dist (R x) (R y) = dist x y) (t : I) :
    R (chord x y t) = chord (R x) (R y) t := by
  apply eq_chord
  · rw [h, ← dist_chord_left]; exact hR.dist_le ..
  · rw [h, ← dist_chord_right]; exact hR.dist_le ..

lemma IsSolar.dil_unit (x : X) (t : I) :
    R (dil t x) = chord 0 (R x) t := by
  rw [← chord_zero_left, hR.chord_of_dist, hR.zero]
  rw [hR.zero, dist_origin_left, dist_origin_left, hR.size]

lemma IsSolar.dist_self {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    dist (R (dil s x)) (R (dil t x)) = |s - t| * AR.size x := by
  apply le_antisymm ((hR.dist_le ..).trans (dist_dil_self hs ht x).le)
  have h := abs_size_sub (R (dil s x)) (R (dil t x))
  rwa [hR.size, hR.size, size_dil hs, size_dil ht, ← sub_mul, abs_mul,
    abs_of_nonneg (size_nonneg x)] at h

lemma IsSolar.ray (x : X) : IsRay (fun t => R (dil t x)) := by
  intro s t hs ht
  dsimp
  rw [hR.dist_self hs ht, dil_zero_left, dil_one, hR.zero, dist_origin_left, hR.size]

def IsSolar.dir (hR : IsSolar R) (x : X) : Tits Y where
  path t := R (dil t x)
  isRay := hR.ray x
  nonpos _ ht := by rw [dil_nonpos ht, hR.zero]

lemma IsSolar.dir_apply (x : X) (t : ℝ) : hR.dir x t = R (dil t x) := rfl

@[simp] lemma IsSolar.dir_one (x : X) : hR.dir x 1 = R x := by rw [hR.dir_apply, dil_one]

lemma IsSolar.rayPair_dir (x : X) : rayPair (hR.dir x) = charge R x := rfl

end

lemma isSolar_id {X : Type*} [Cone X] : IsSolar (id : X → X) :=
  ⟨fun _ => rfl, fun _ _ => le_rfl⟩

section
variable {X : Type*} [Cone X]

def rad (x : X) : Tits X := isSolar_id.dir x

lemma rad_apply (x : X) (t : ℝ) : rad x t = dil t x := rfl
@[simp] lemma rad_one (x : X) : rad x 1 = x := dil_one _

end

section
variable {X Y : Type*} [AxialCone X] [Axial Y] {R : X → Y} (hR : AxialSolar R)
include hR

lemma AxialSolar.anchor (t : ℝ) : R (anchor t) = anchor t := by
  rw [AR.anchor, hR.shift, hR.zero]; rfl

lemma AxialSolar.rate : rate Y = rate X := by
  have h := hR.size (AR.anchor 1)
  rw [hR.anchor] at h
  have g := congrArg (fun a : ℝ => a ^ (2 : ℕ)) h
  rwa [size_sq_anchor, size_sq_anchor, one_pow, mul_one, mul_one] at g

lemma AxialSolar.len (x : X) : len (R x) = len x := by
  have h := congrArg (fun a => a ^ 2) (hR.size (AR.shift x 1))
  simp only [hR.shift, size_sq_shift, hR.size, hR.rate] at h
  linarith

lemma AxialSolar.dist_anchor (x : X) (r : ℝ) :
    dist (R x) (R (AR.anchor r)) = dist x (AR.anchor r) := by
  rw [← hR.pair_eq_iff, hR.anchor, pair_anchor, pair_anchor, hR.len]

end

section
variable {X Y : Type*} [BTCone X] [WBT Y] {R : X → Y} (hR : OrderedSolar R)
include hR

lemma OrderedSolar.gap_le (x y : X) : gap (R x) (R y) ≤ gap x y := by
  rw [gap, gap, hR.len]
  exact sub_le_sub le_rfl ((hR.len (x ⊓ y)).ge.trans
    (len_mono (le_inf (hR.mono inf_le_left) (hR.mono inf_le_right))))

lemma OrderedSolar.call_le (x y : X) (t : ℝ) : call (R x) (R y) t ≤ call x y t := by
  rw [call, ← hR.shift]
  exact hR.gap_le ..

lemma OrderedSolar.inCap {x : X} {a b : ℝ} (hx : InCap a b x) : InCap a b (R x) :=
  ⟨(hR.anchor _).ge.trans (hR.mono hx.1), (hR.mono hx.2).trans (hR.anchor _).le⟩

lemma OrderedSolar.capped {x : X} : Capped x → Capped (R x) :=
  fun ⟨a, b, h⟩ => ⟨a, b, hR.inCap h⟩

lemma OrderedSolar.tight (x : X) : Tight (R x) :=
  map_mem_closure hR.continuous (bt_tight x) fun _ => hR.capped

end

lemma sort_slack {Y : Type*} [WBT Y] {a b x y : Y}
    (ha : a ≤ x ⊓ y) (hb : x ⊔ y ≤ b) :
    dist a (x ⊓ y) ^ 2 + dist b (x ⊔ y) ^ 2 ≤ dist a b ^ 2 - dist x y ^ 2 := by
  have h₁ := dist_sq_chain ha inf_le_sup
  have h₂ := dist_sq_chain (ha.trans inf_le_sup) hb
  rw [dist_inf_sup] at h₁
  rw [dist_comm b]
  linarith

lemma map_sort_slack {X Y : Type*} [WBT X] [WBT Y] {f : X → Y} (hm : Monotone f)
    (hd : ∀ x y, dist (f x) (f y) ≤ dist x y) (x y : X) :
    dist (f (x ⊓ y)) (f x ⊓ f y) ^ 2 + dist (f (x ⊔ y)) (f x ⊔ f y) ^ 2 ≤
    dist x y ^ 2 - dist (f x) (f y) ^ 2 :=
  (sort_slack (le_inf (hm inf_le_left) (hm inf_le_right))
    (sup_le (hm le_sup_left) (hm le_sup_right))).trans
    (sub_le_sub (pow_le_pow_left₀ dist_nonneg ((hd ..).trans (dist_inf_sup ..).le) _) le_rfl)

section
variable {X Y : Type*} [WBT X] [WBT Y]

lemma sort_map_of_dist {f : X → Y} (hm : Monotone f)
    (hd : ∀ x y, dist (f x) (f y) ≤ dist x y)
    {x y} (h : dist (f x) (f y) = dist x y) :
    f (x ⊓ y) = f x ⊓ f y ∧ f (x ⊔ y) = f x ⊔ f y := by
  have hh := map_sort_slack hm hd x y
  rw [h, sub_self] at hh
  have he := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
    (hh.antisymm (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  simpa using he

variable {C : Type*} [WBTCone C] {f : C → X}

lemma AxialSolar.map_clip (hf : AxialSolar f) (hm : Monotone f)
    (x : C) (a b : ℝ) : f (clip x a b) = clip (f x) a b := by
  rw [clip, clip, (sort_map_of_dist hm hf.dist_le (hf.dist_anchor ..)).2,
    (sort_map_of_dist hm hf.dist_le (hf.dist_anchor ..)).1, hf.anchor, hf.anchor]

end

namespace OrderedSolar
variable {X Y : Type*} [BTCone X] [WBT Y] {R : X → Y} (hR : OrderedSolar R)
include hR

lemma sort_of_dist {x y : X} (h : dist (R x) (R y) = dist x y) :
    R (x ⊓ y) = R x ⊓ R y ∧ R (x ⊔ y) = R x ⊔ R y :=
  sort_map_of_dist hR.mono hR.dist_le h

lemma inf_anchor (x : X) (t : ℝ) : R (x ⊓ anchor t) = R x ⊓ anchor t := by
  rw [(hR.sort_of_dist (hR.dist_anchor ..)).1, hR.anchor]

lemma sup_anchor (x : X) (t : ℝ) : R (x ⊔ anchor t) = R x ⊔ anchor t := by
  rw [(hR.sort_of_dist (hR.dist_anchor ..)).2, hR.anchor]

lemma clip (x : X) (a b : ℝ) : R (clip x a b) = clip (R x) a b :=
  hR.map_clip hR.mono x a b

end OrderedSolar

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARSun

/- HW.AR.Flow -/
noncomputable section FromHWARFlow

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

def fraction (s t : ℝ) : I := Set.projIcc _ _ zero_le_one (s / t)

lemma fraction_eq {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (fraction s t : ℝ) = s / t := by
  rw [fraction, Set.projIcc_of_mem _ (show s / t ∈ Set.Icc (0 : ℝ) 1 from
    ⟨div_nonneg hs (hs.trans hst), div_le_one_of_le₀ hst (hs.trans hst)⟩)]

lemma fraction_mul {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (fraction s t : ℝ) * t = s := by
  rcases (hs.trans hst).eq_or_lt with h | h
  · subst t; simp [hs.antisymm' hst]
  rw [fraction_eq hs hst, div_mul_cancel₀ _ h.ne']

lemma fraction_nonpos {s t : ℝ} (hs : s ≤ 0) (ht : 0 ≤ t) :
    fraction s t = 0 :=
  Set.projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg hs ht)

lemma fraction_trans {r s t : ℝ} (hs : 0 < s) (hrs : r ≤ s) (hst : s ≤ t) :
    fraction r t = fraction s t * fraction r s := by
  rcases le_total 0 r with hr | hr
  · apply Subtype.ext
    change (fraction r t : ℝ) = (fraction s t : ℝ) * (fraction r s : ℝ)
    rw [fraction_eq hr (hrs.trans hst), fraction_eq hs.le hst, fraction_eq hr hrs]
    have ht := hs.trans_le hst
    field_simp
  · rw [fraction_nonpos hr (hs.le.trans hst), fraction_nonpos hr hs.le, mul_zero]

lemma tendsto_fraction (s : ℝ) :
    Tendsto (fun t => (fraction s t : ℝ)) atTop (𝓝 0) := by
  rcases le_total 0 s with hs | hs
  · exact (tendsto_const_nhds.div_atTop tendsto_id).congr'
      ((eventually_ge_atTop s).mono fun _ ht => (fraction_eq hs ht).symm)
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
    simp [fraction_nonpos hs ht]

section
variable {X : Type*} [Cat X] {p : ℝ → X} {s t : ℝ}

lemma isRay_of_dist {X : Type*} [MetricSpace X] {p : ℝ → X} {v : ℝ}
    (h : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → dist (p s) (p t) = |s - t| * v) :
    IsRay p := by
  intro s t hs ht
  rw [h hs ht, h le_rfl zero_le_one]
  simp

lemma IsRay.chord (hp : IsRay p) (hs : 0 ≤ s) (ht : 0 ≤ t) (u : I) :
    chord (p s) (p t) u = p ((1 - (u : ℝ)) * s + u * t) := by
  have hu := sub_nonneg.mpr u.property.2
  have hn : 0 ≤ (1 - (u : ℝ)) * s + u * t := add_nonneg (mul_nonneg hu hs)
    (mul_nonneg u.property.1 ht)
  symm
  apply eq_chord
  · rw [hp hn hs, hp hs ht, show (1 - (u : ℝ)) * s + u * t - s = u * (t - s) by ring,
      abs_mul, abs_of_nonneg u.property.1, abs_sub_comm t s, mul_assoc]
  · rw [hp hn ht, hp hs ht, show (1 - (u : ℝ)) * s + u * t - t = (1 - (u : ℝ)) * (s - t) by ring,
      abs_mul, abs_of_nonneg hu, mul_assoc]

lemma IsRay.chord_fraction (hp : IsRay p) (hs : 0 ≤ s) (hst : s ≤ t) :
    AR.chord (p 0) (p t) (fraction s t) = p s := by
  rw [hp.chord le_rfl (hs.trans hst), mul_zero, zero_add, fraction_mul hs hst]

lemma IsRay.add (hp : IsRay p) (hs : 0 ≤ s) : IsRay (fun t => p (s + t)) :=
  isRay_of_dist (v := dist (p 0) (p 1)) fun _ _ ht hu => by
    rw [hp (add_nonneg hs ht) (add_nonneg hs hu), add_sub_add_left_eq_sub]

lemma dist_chord_base_le (x y z : X) (u : I) :
    dist (chord x z u) (chord y z u) ≤ dist x y :=
  (dist_chord_le ..).trans (by
    rw [dist_self, mul_zero, add_zero]
    exact mul_le_of_le_one_left dist_nonneg (sub_le_self _ u.property.1))

variable (D : Tits X)

namespace Tits

@[simp] lemma at_zero : D 0 = 0 := D.nonpos le_rfl

lemma dist_apply (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (D s) (D t) = |s - t| * size (D 1) := by
  rw [D.isRay hs ht, D.at_zero, dist_origin_left]

lemma size_apply (ht : 0 ≤ t) : size (D t) = t * size (D 1) := by
  simpa [abs_of_nonneg ht, size] using D.dist_apply ht le_rfl

lemma chord_fraction (hs : 0 ≤ s) (hst : s ≤ t) :
    chord 0 (D t) (fraction s t) = D s := by
  simpa only [D.at_zero] using D.isRay.chord_fraction hs hst

lemma tendsto_dist_div (x : X) :
    Tendsto (fun t => dist x (D t) / t) atTop (𝓝 (size (D 1))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_const_nhds (x := size x)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.dist_eq, div_sub' ht.ne', abs_div, abs_of_pos ht,
    ← D.size_apply ht.le, ← dist_origin_left]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le ..) ht.le

end Tits

lemma tendsto_flow (x : X) (s : ℝ) :
    Tendsto (fun t => chord x (D t) (fraction s t)) atTop (𝓝 (flow D x s)) := by
  apply tendsto_nhds_limUnder
  rcases le_total s 0 with hs | hs
  · refine ⟨x, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [fraction_nonpos hs ht, chord_zero]
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨t, ht, he⟩ := ((eventually_gt_atTop s).and
    (((tendsto_fraction s).mul_const (size x)).eventually_lt_const (by simpa using hε))).exists
  refine ⟨t, fun u hu => ?_⟩
  have hh := fraction_trans (hs.trans_lt ht) ht.le hu
  rw [hh, ← chord_chord_tip, ← D.chord_fraction (hs.trans ht.le) hu]
  exact (dist_chord_tip ..).trans_lt ((mul_le_mul_of_nonneg_left
    (dist_chord_base_le ..) (fraction s t).property.1).trans_lt he)

lemma flow_nonpos (x : X) (hs : s ≤ 0) : flow D x s = x := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_flow D x s) tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [fraction_nonpos hs ht, chord_zero]

@[simp] lemma flow_time_zero (x : X) : flow D x 0 = x := flow_nonpos _ _ le_rfl

@[simp] lemma flow_zero (s : ℝ) : flow D 0 s = D s := by
  rcases le_total s 0 with hs | hs
  · rw [flow_nonpos _ _ hs, D.nonpos hs]
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_flow ..) tendsto_const_nhds
    ((eventually_ge_atTop s).mono fun _ ht => D.chord_fraction hs ht)

lemma dist_flow_le (x y : X) (s : ℝ) :
    dist (flow D x s) (flow D y s) ≤ dist x y :=
  le_of_tendsto' ((tendsto_flow ..).dist (tendsto_flow ..)) fun _ => dist_chord_base_le ..

lemma dist_flow_apply (x : X) (s : ℝ) : dist (flow D x s) (D s) ≤ size x := by
  simpa [size] using dist_flow_le D x 0 s

lemma dist_flow_time (x : X) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (flow D x s) (flow D x t) = |s - t| * size (D 1) := by
  apply tendsto_nhds_unique_of_eventuallyEq ((tendsto_flow ..).dist (tendsto_flow ..))
    ((D.tendsto_dist_div x).const_mul |s - t|)
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop t] with u hsu htu
  rw [dist_chord_time, Subtype.dist_eq, Real.dist_eq, fraction_eq hs hsu, fraction_eq ht htu,
    ← sub_div, abs_div, abs_of_nonneg (hs.trans hsu)]
  ring

lemma dist_flow_self (x : X) (ht : 0 ≤ t) :
    dist (flow D x t) x = t * size (D 1) := by
  simpa [abs_of_nonneg ht] using dist_flow_time D x ht le_rfl

lemma flow_ray (x : X) : IsRay (flow D x) := isRay_of_dist fun _ _ => dist_flow_time D x

lemma dist_flow_chord (x : X) (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (flow D x s) (chord x (D t) (fraction s t)) ≤ s / t * size x := by
  rw [← (flow_ray D x).chord_fraction hs hst, flow_time_zero,
    ← fraction_eq hs hst]
  exact (dist_chord_tip ..).trans
    (mul_le_mul_of_nonneg_left (dist_flow_apply ..) (fraction s t).property.1)

lemma IsRay.eq_flow (hp : IsRay p) {C : ℝ}
    (h : ∀ᶠ t in atTop, dist (p t) (D t) ≤ C) (hs : 0 ≤ s) :
    p s = flow D (p 0) s := by
  apply dist_le_zero.mp
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (tendsto_flow ..))
    (zero_mul C ▸ (tendsto_fraction s).mul_const C) ?_
  filter_upwards [eventually_ge_atTop s, h] with t ht ht'
  rw [← hp.chord_fraction hs ht]
  exact (dist_chord_tip ..).trans (mul_le_mul_of_nonneg_left ht' (fraction s t).property.1)

lemma flow_add (x : X) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow D x (s + t) = flow D (flow D x s) t := by
  have hp := (flow_ray D x).add hs
  have h := hp.eq_flow D (C := |s| * size (D 1) + size x) ?_ ht
  · simpa using h
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    apply (dist_triangle _ (flow D x u) _).trans
    rw [dist_flow_time D x (add_nonneg hs hu) hu, add_sub_cancel_right]
    exact add_le_add le_rfl (dist_flow_apply ..)

lemma flow_apply (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow D (D s) t = D (s + t) := by
  simpa using (flow_add D 0 hs ht).symm

end

lemma flow_mono {X : Type*} [WBT X] (D : Tits X) (s : ℝ) :
    Monotone (fun x => flow D x s) :=
  fun _ _ h => le_of_tendsto_of_tendsto' (tendsto_flow ..) (tendsto_flow ..)
    fun _ => chord_mono h le_rfl _

lemma flow_shift {X : Type*} [Axial X] (D : Tits X) (x : X) (a s : ℝ) :
    flow D (shift x a) s = shift (flow D x s) a := by
  have h := (tendsto_flow D x s).shift
    ((tendsto_fraction s).const_sub 1 |>.mul_const a)
  rw [sub_zero, one_mul] at h
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_flow D (shift x a) s) h
  exact .of_forall fun t => by simpa using chord_shift x (D t) a 0 (fraction s t)

section
variable {X : Type*} [Cone X] (D : Tits X)

lemma Tits.as_dil (s : ℝ) : D s = dil s (D 1) := by
  rcases le_total s 0 with hs | hs
  · rw [D.nonpos hs, dil_nonpos hs]
  rcases le_total s 1 with h | h
  · rw [← D.chord_fraction hs h, chord_zero_left, fraction_eq hs h, div_one]
  · rw [← D.chord_fraction zero_le_one h, chord_zero_left, fraction_eq zero_le_one h,
      one_div, dil_inv_dil (zero_lt_one.trans_le h)]

lemma flow_eq_cadd (x : X) (s : ℝ) : flow D x s = cadd x (D s) := by
  rcases le_total s 0 with hs | hs
  · rw [flow_nonpos D x hs, D.nonpos hs, cadd_zero]
  have h := ((tendsto_fraction s).const_sub 1).dil (tendsto_const_nhds (x := x))
  rw [sub_zero, dil_one] at h
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_flow ..) (h.cadd tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [chord_eq_cadd, ← D.chord_fraction hs ht, chord_zero_left]

lemma dil_flow {r} (hr : 0 ≤ r) (x : X) {s} (hs : 0 ≤ s) :
    dil r (flow D x s) = flow D (dil r x) (r * s) := by
  rw [flow_eq_cadd, flow_eq_cadd, dil_cadd, D.as_dil (r * s), dil_mul hr hs, D.as_dil s]

end

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARFlow

/- HW.AR.Busemann -/
noncomputable section FromHWARBusemann

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

section
variable {X : Type*} [Cat X] (D : Tits X) {s t : ℝ}

lemma pair_apply_anti (x : X) (hs : 0 < s) (hst : s ≤ t) :
    pair (D t) x / t ≤ pair (D s) x / s := by
  have h := chord_origin_pair_le (D t) x (fraction s t)
  rw [D.chord_fraction hs.le hst, fraction_eq hs.le hst] at h
  rw [le_div_iff₀ hs, mul_comm]
  exact (show s * (pair (D t) x / t) = s / t * pair (D t) x by ring).le.trans h

private lemma tendsto_rayPair_both (x : X) :
    Tendsto (fun t : ℝ => (size (D t) ^ 2 - dist (D t) x ^ 2) / (2 * t))
      atTop (𝓝 (rayPair D x)) ∧
    Tendsto (fun t : ℝ => pair (D t) x / t)
      atTop (𝓝 (rayPair D x)) := by
  let f (t : ℝ) := pair (D (max 1 t)) x / max 1 t
  have h1 (t : ℝ) : 0 < max 1 t := zero_lt_one.trans_le (le_max_left ..)
  have hf : Tendsto (fun t : ℝ => pair (D t) x / t) atTop (𝓝 (⨅ t, f t)) := by
    refine (tendsto_atTop_ciInf (f := f) (fun s t h =>
      pair_apply_anti D x (h1 s) (max_le_max le_rfl h)) ?_).congr'
      ((eventually_ge_atTop (1 : ℝ)).mono fun t ht => by simp [f, ht])
    refine ⟨-(size (D 1) * size x), ?_⟩
    rintro _ ⟨t, rfl⟩
    have h := (abs_le.mp (abs_pair_le (D (max 1 t)) x)).1
    rw [D.size_apply (h1 t).le] at h
    exact (le_div_iff₀ (h1 t)).mpr (by linarith)
  have hg : Tendsto (fun t : ℝ => (size (D t) ^ 2 - dist (D t) x ^ 2) / (2 * t))
      atTop (𝓝 (⨅ t, f t)) := by
    have h := hf.sub ((tendsto_const_nhds (x := size x ^ 2 / 2)).div_atTop tendsto_id)
    rw [sub_zero] at h
    refine h.congr fun t => ?_
    dsimp
    rw [pair, mul_comm 2 t, div_mul_eq_div_div]
    ring
  rw [rayPair, hg.limUnder_eq]
  exact ⟨hg, hf⟩

lemma tendsto_rayPair (x : X) :
    Tendsto (fun t : ℝ => (size (D t) ^ 2 - dist (D t) x ^ 2) / (2 * t))
      atTop (𝓝 (rayPair D x)) :=
  (tendsto_rayPair_both D x).1

lemma tendsto_pair_apply (x : X) :
    Tendsto (fun t : ℝ => pair (D t) x / t)
      atTop (𝓝 (rayPair D x)) :=
  (tendsto_rayPair_both D x).2

lemma abs_rayPair_sub (x y : X) :
    |rayPair D x - rayPair D y| ≤ size (D 1) * dist x y := by
  apply le_of_tendsto (((tendsto_pair_apply D x).sub (tendsto_pair_apply D y)).abs)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht, mul_comm _ t,
    ← mul_assoc, ← D.size_apply ht.le]
  exact abs_pair_sub_right ..

lemma continuous_rayPair : Continuous (rayPair D) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, size_nonneg (D 1)⟩)
    (fun x y => by rw [Real.dist_eq]; exact abs_rayPair_sub D x y)).continuous

lemma rayPair_chord (x y : X) (u : I) :
    (1 - (u : ℝ)) * rayPair D x + u * rayPair D y ≤ rayPair D (chord x y u) := by
  apply le_of_tendsto_of_tendsto
    (((tendsto_rayPair ..).const_mul _).add ((tendsto_rayPair ..).const_mul _))
    (tendsto_rayPair ..)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [cn x y u (D t), mul_nonneg (mul_nonneg
    (sub_nonneg.mpr u.property.2) u.property.1) (sq_nonneg (dist x y))]

lemma rayPair_self (hs : 0 ≤ s) : rayPair D (D s) = s * size (D 1) ^ 2 := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_pair_apply ..) tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [pair, D.size_apply ht.le, D.size_apply hs, D.dist_apply ht.le hs,
    mul_pow |t - s|, sq_abs, div_eq_iff ht.ne']
  ring

@[simp] lemma rayPair_origin : rayPair D 0 = 0 := by simpa using rayPair_self D le_rfl

lemma abs_rayPair (x : X) : |rayPair D x| ≤ size (D 1) * size x := by
  simpa [dist_origin] using abs_rayPair_sub D x 0

lemma rayPair_flow_ge (E : Tits X) {p : ℝ}
    (h : ∀ᶠ t in atTop, t * p ≤ rayPair D (E t))
    (x : X) (hs : 0 ≤ s) :
    rayPair D x + s * p ≤ rayPair D (flow E x s) := by
  have h₁ := (((tendsto_fraction s).const_sub 1).mul_const (rayPair D x)).add_const (s * p)
  rw [sub_zero, one_mul] at h₁
  apply le_of_tendsto_of_tendsto h₁
    ((continuous_rayPair D).tendsto _ |>.comp (tendsto_flow ..))
  filter_upwards [eventually_ge_atTop s, h] with t ht he
  apply le_trans _ (rayPair_chord ..)
  exact add_le_add le_rfl ((show s * p = (fraction s t : ℝ) * (t * p) by
    rw [← mul_assoc, fraction_mul hs ht]).le.trans
      (mul_le_mul_of_nonneg_left he (fraction s t).property.1))

lemma rayPair_flow (x : X) (hs : 0 ≤ s) :
    rayPair D (flow D x s) = rayPair D x + s * size (D 1) ^ 2 := by
  refine le_antisymm ?_ (rayPair_flow_ge D D
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => (rayPair_self D ht).ge) x hs)
  have h := (abs_le.mp (abs_rayPair_sub D (flow D x s) x)).2
  rw [dist_flow_self D x hs] at h
  linarith

lemma dist_sq_flow_le (x y : X) (hs : 0 ≤ s) :
    dist (flow D x s) y ^ 2 ≤
      dist x y ^ 2 + 2 * s * (rayPair D x - rayPair D y) + (s * size (D 1)) ^ 2 := by
  apply le_of_tendsto_of_tendsto
    (((tendsto_flow ..).dist tendsto_const_nhds).pow 2)
    (((((tendsto_rayPair ..).sub (tendsto_rayPair ..)).const_mul _).const_add _).add
      (((D.tendsto_dist_div x).const_mul s).pow 2))
  filter_upwards [eventually_gt_atTop s] with t ht
  rw [dist_comm _ y]
  apply (cn ..).trans
  rw [dist_comm y, dist_comm y, dist_comm x (D t)]
  have h := mul_nonneg (fraction s t).property.1 (sq_nonneg (dist x y))
  rw [fraction_eq hs ht.le] at h ⊢
  rw [div_mul_eq_div_div, div_mul_eq_div_div]
  simp only [div_eq_mul_inv] at h ⊢
  linarith

lemma le_dist_sq_flow (x y : X) (hs : 0 ≤ s) :
    2 * s * (rayPair D x - rayPair D y) + (s * size (D 1)) ^ 2 ≤
      dist (flow D x s) y ^ 2 := by
  have h := (abs_le.mp (abs_rayPair_sub D (flow D x s) y)).2
  rw [rayPair_flow D x hs] at h
  linarith [mul_le_mul_of_nonneg_left h hs, sq_nonneg (dist (flow D x s) y - s * size (D 1))]

lemma rayPair_sandwich (x : X) (hs : 0 ≤ s) :
    s * rayPair D x ≤ pair (D s) x ∧ pair (D s) x ≤ s * rayPair D x + size x ^ 2 / 2 := by
  have h := dist_sq_flow_le D 0 x hs
  have g := le_dist_sq_flow D 0 x hs
  rw [flow_zero, rayPair_origin] at h g
  rw [dist_origin_left] at h
  rw [pair, D.size_apply hs]
  constructor <;> linarith

end

lemma tendsto_sub_of_flow
    {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, Cat (X i)]
    {D : ∀ i, Tits (X i)} {x y : ∀ i, X i}
    {Y : Type*} [Cat Y] {E : Tits Y} {a b : Y}
    (hv : Tendsto (fun i => size (D i 1)) l (𝓝 (size (E 1))))
    (hd : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => dist (flow (D i) (x i) t) (y i)) l (𝓝 (dist (flow E a t) b))) :
    Tendsto (fun i => rayPair (D i) (y i) - rayPair (D i) (x i)) l
      (𝓝 (rayPair E b - rayPair E a)) := by
  have hd0 := hd 0 le_rfl
  simp only [flow_time_zero] at hd0
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := (dist a b ^ 2 + 2) / ε
  have ht : 0 < t := by unfold t; positivity
  have he : ε * t = dist a b ^ 2 + 2 := by rw [mul_comm, div_mul_cancel₀ _ hε.ne']
  filter_upwards [Metric.tendsto_nhds.mp (((hd t ht.le).pow 2).sub
      ((hv.const_mul t).pow 2)) _ zero_lt_one,
    Metric.tendsto_nhds.mp (hd0.pow 2) _ zero_lt_one] with i hi hj
  rw [Real.dist_eq, abs_lt] at hi hj ⊢
  constructor
  · rw [← mul_lt_mul_iff_left₀ ht]
    linarith [le_dist_sq_flow (D i) (x i) (y i) ht.le,
      dist_sq_flow_le E a b ht.le, mul_pos hε ht]
  · rw [← mul_lt_mul_iff_left₀ ht]
    linarith [dist_sq_flow_le (D i) (x i) (y i) ht.le,
      le_dist_sq_flow E a b ht.le, mul_pos hε ht]

lemma tendsto_rayPair_of_ray
    {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, Cat (X i)]
    {D : ∀ i, Tits (X i)} {x : ∀ i, X i}
    {Y : Type*} [Cat Y] {E : Tits Y} {a : Y}
    (hv : Tendsto (fun i => size (D i 1)) l (𝓝 (size (E 1))))
    (hd : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => dist (D i t) (x i)) l (𝓝 (dist (E t) a))) :
    Tendsto (fun i => rayPair (D i) (x i)) l (𝓝 (rayPair E a)) := by
  simpa using tendsto_sub_of_flow (x := fun _ => 0) (a := 0) (y := x) (b := a)
    hv (by simpa)

lemma rayPair_cone {X : Type*} [Cone X] (D : Tits X) (x : X) :
    rayPair D x = pair (D 1) x := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_pair_apply ..) tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [D.as_dil t, pair_dil_left ht.le, mul_div_cancel_left₀ _ ht.ne']

@[simp] lemma rayPair_rad {X : Type*} [Cone X] (x y : X) :
    rayPair (rad x) y = pair x y := by rw [rayPair_cone, rad_one]

section
variable {X : Type*} [Axial X] (D : Tits X)

lemma Tits.len_apply {t : ℝ} (ht : 0 ≤ t) : len (D t) = t * len (D 1) := by
  rcases le_total t 1 with h | h
  · rw [← D.chord_fraction ht h, len_chord, fraction_eq ht h, len_zero, div_one]
    ring
  · rw [← D.chord_fraction zero_le_one h, len_chord, len_zero, mul_zero, zero_add, ← mul_assoc,
      mul_comm t, fraction_mul zero_le_one h, one_mul]

lemma len_flow (x : X) {s : ℝ} (hs : 0 ≤ s) :
    len (flow D x s) = len x + s * len (D 1) := by
  have h := (((tendsto_fraction s).const_sub 1).mul_const (len x)).add_const (s * len (D 1))
  rw [sub_zero, one_mul] at h
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_flow D x s).len h
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [len_chord, D.len_apply (hs.trans ht), ← mul_assoc _ t, fraction_mul hs ht]

lemma rayPair_shift (x : X) (s : ℝ) :
    rayPair D (shift x s) = rayPair D x + s * len (D 1) := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_pair_apply ..)
    ((tendsto_pair_apply ..).add_const _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [pair_shift_right, D.len_apply ht.le, add_div, mul_left_comm s,
    mul_div_cancel_left₀ _ ht.ne']

end

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARBusemann

/- HW.AR.Charge -/
noncomputable section FromHWARCharge

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

section
variable {X Y : Type*} [Cone X] [Cat Y] {R : X → Y} (hR : IsSolar R)

namespace IsSolar
include hR

lemma speed (x : X) : AR.size (hR.dir x 1) = AR.size x := by
  rw [hR.dir_one, hR.size]

lemma tendsto_pair (x : X) (z : Y) :
    Tendsto (fun t : ℝ => pair (R (dil t x)) z / t) atTop (𝓝 (charge R x z)) :=
  tendsto_pair_apply (hR.dir x) z

lemma pair_le_charge (x y : X) : pair x y ≤ charge R x (R y) := by
  apply ge_of_tendsto (hR.tendsto_pair ..)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [le_div_iff₀ ht, mul_comm, ← pair_dil_left ht.le]
  exact hR.le_pair ..

lemma charge_le_pair (x : X) (z : Y) : charge R x z ≤ pair (R x) z := by
  simpa [hR.rayPair_dir] using (rayPair_sandwich (hR.dir x) z zero_le_one).1

lemma charge_self (x : X) : charge R x (R x) = AR.size x ^ 2 := by
  simpa [hR.rayPair_dir, hR.size] using rayPair_self (hR.dir x) zero_le_one

lemma abs_charge (x : X) (z : Y) :
    |charge R x z| ≤ AR.size x * AR.size z := by
  simpa [hR.rayPair_dir, hR.size] using abs_rayPair (hR.dir x) z

lemma charge_zero_left (z : Y) : charge R 0 z = 0 := by simpa using hR.abs_charge 0 z
lemma charge_zero_right (x : X) : charge R x 0 = 0 := rayPair_origin (hR.dir x)

lemma four_point_charge (x y : X) (z w : Y) :
    charge R x z + charge R y w - charge R y z - charge R x w ≤ dist x y * dist z w := by
  apply le_of_tendsto ((((hR.tendsto_pair ..).add (hR.tendsto_pair ..)).sub
    (hR.tendsto_pair ..)).sub (hR.tendsto_pair ..))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← add_div, ← sub_div, ← sub_div, div_le_iff₀ ht, mul_comm _ t, ← mul_assoc,
    ← dist_dil ht.le]
  exact (four_point ..).trans (mul_le_mul_of_nonneg_right (hR.dist_le ..) dist_nonneg)

lemma abs_charge_sub_left (x y : X) (z : Y) :
    |charge R x z - charge R y z| ≤ dist x y * AR.size z := by
  rw [abs_le', neg_sub]
  constructor
  · simpa [hR.charge_zero_right, dist_origin] using hR.four_point_charge x y z 0
  · rw [dist_comm]
    simpa [hR.charge_zero_right, dist_origin] using hR.four_point_charge y x z 0

lemma abs_charge_sub_right (x : X) (z w : Y) :
    |charge R x z - charge R x w| ≤ AR.size x * dist z w := by
  simpa [hR.rayPair_dir, hR.size] using abs_rayPair_sub (hR.dir x) z w

lemma charge_dil {s : ℝ} (hs : 0 ≤ s) (x : X) (z : Y) :
    charge R (dil s x) z = s * charge R x z := by
  rcases hs.eq_or_lt with he | hs
  · rw [← he, dil_zero_left, hR.charge_zero_left, zero_mul]
  apply tendsto_nhds_unique_of_eventuallyEq (hR.tendsto_pair ..)
    (((hR.tendsto_pair ..).comp (Tendsto.atTop_mul_const' hs tendsto_id)).const_mul s)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp
  rw [← dil_mul ht.le hs.le, div_mul_eq_div_div, mul_div_cancel₀ _ hs.ne']

lemma charge_chord (x : X) (z w : Y) (u : I) :
    (1 - (u : ℝ)) * charge R x z + u * charge R x w ≤ charge R x (chord z w u) :=
  rayPair_chord (hR.dir x) ..

lemma charge_flow_ge (x y : X) (z : Y) {s : ℝ} (hs : 0 ≤ s) :
    charge R x z + s * pair x y ≤ charge R x (flow (hR.dir y) z s) :=
  rayPair_flow_ge (hR.dir x) _
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => by
      rw [hR.rayPair_dir, hR.dir_apply, ← pair_dil_right ht]
      exact hR.pair_le_charge ..) z hs

lemma charge_flow (x : X) (z : Y) {s : ℝ} (hs : 0 ≤ s) :
    charge R x (flow (hR.dir x) z s) = charge R x z + s * AR.size x ^ 2 := by
  rw [← hR.rayPair_dir, rayPair_flow _ _ hs, hR.speed]

end IsSolar
end

lemma tendsto_charge_of_ray
    {ι : Type*} {l : Filter ι}
    {X : ι → Type*} {Y : ι → Type*} [∀ i, Cone (X i)] [∀ i, Cat (Y i)]
    {R : ∀ i, X i → Y i} (hR : ∀ i, IsSolar (R i))
    {x : ∀ i, X i} {z : ∀ i, Y i}
    {A B : Type*} [Cone A] [Cat B] {S : A → B} (hS : IsSolar S) {a : A} {b : B}
    (hv : Tendsto (fun i => size (x i)) l (𝓝 (size a)))
    (hd : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => dist (R i (dil t (x i))) (z i)) l (𝓝 (dist (S (dil t a)) b))) :
    Tendsto (fun i => charge (R i) (x i) (z i)) l (𝓝 (charge S a b)) := by
  have h : Tendsto (fun i => size ((hR i).dir (x i) 1)) l (𝓝 (size (hS.dir a 1))) := by
    simpa only [IsSolar.speed]
  have H := tendsto_rayPair_of_ray (x := z) (a := b) h
    (fun t ht => by simp only [IsSolar.dir_apply]; exact hd t ht)
  simpa only [IsSolar.rayPair_dir] using H

section
variable {X Y : Type*} [Cone X] [Cat Y] {R : X → Y} (hR : IsSolar R)
include hR

lemma IsSolar.tendsto_charge {ι : Type*} {l : Filter ι} {f : ι → X} {g : ι → Y} {x z}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 z)) :
    Tendsto (fun i => charge R (f i) (g i)) l (𝓝 (charge R x z)) :=
  tendsto_charge_of_ray (fun _ => hR) hR hf.size fun _ _ =>
    ((hR.continuous.tendsto _).comp (tendsto_const_nhds.dil hf)).dist hg

lemma IsSolar.continuous_charge {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => charge R (f i) (g i)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    hR.tendsto_charge hf.continuousAt hg.continuousAt

end

lemma IsSolar.charge_cone {X Y : Type*} [Cone X] [Cone Y] {R : X → Y} (hR : IsSolar R)
    (x : X) (z : Y) : charge R x z = pair (R x) z := by
  rw [← hR.rayPair_dir, rayPair_cone, hR.dir_one]

@[simp] lemma charge_id {X : Type*} [Cone X] (x z : X) :
    charge id x z = pair x z := isSolar_id.charge_cone ..

section
variable {X Y : Type*} [AxialCone X] [Axial Y] {R : X → Y} (hR : AxialSolar R)
include hR

lemma AxialSolar.charge_shift_right (x : X) (z : Y) (s : ℝ) :
    charge R x (AR.shift z s) = charge R x z + s * AR.len x := by
  rw [← hR.rayPair_dir, rayPair_shift, hR.dir_one, hR.len]

lemma AxialSolar.charge_shift_left (x : X) (z : Y) (s : ℝ) :
    charge R (AR.shift x s) z = charge R x z + s * AR.len z := by
  apply tendsto_nhds_unique_of_eventuallyEq (hR.tendsto_pair ..)
    ((hR.tendsto_pair ..).add_const _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [dil_shift ht.le, hR.shift, pair_shift_left, add_div, mul_assoc, mul_div_cancel_left₀ _ ht.ne']

end

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARCharge

/- HW.AR.ConeCost -/
noncomputable section FromHWARConeCost

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open scoped unitInterval

section
variable {X : Type*} [Cone X] {f g : X → WithTop ℝ}

lemma ConeHomog.zero (hf : ConeHomog f) : f 0 = 0 := by simpa using hf le_rfl 0

lemma ConeHomog.add (hf : ConeHomog f) (hg : ConeHomog g) :
    ConeHomog (fun x => f x + g x) := by
  intro t ht x
  dsimp
  rw [hf ht, hg ht, WT.wt_mul_add]

lemma ConeHomog.mul (hf : ConeHomog f) (c : ℝ) :
    ConeHomog (fun x => ↑c * f x) := by
  intro t ht x
  dsimp
  rw [hf ht, mul_left_comm]

lemma ConeHomog.convex_iff (hf : ConeHomog f) :
    GeoConvex f ↔ ∀ x y, f (cadd x y) ≤ f x + f y := by
  constructor
  · intro h x y
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    rw [cadd_eq, hf h2]
    refine (WT.mul_le h2 (h ..)).trans ?_
    rw [coe_halfTime, WT.wt_mul_add, ← mul_assoc, ← WithTop.coe_mul,
      ← mul_assoc _ _ (f y), ← WithTop.coe_mul]
    norm_num
  · intro h x y t
    rw [chord_eq_cadd]
    refine (h ..).trans ?_
    rw [hf (sub_nonneg.mpr t.property.2), hf t.property.1]

namespace ConeCost

lemma zero (hf : ConeCost f) : f 0 = 0 := hf.homog.zero
lemma cadd (hf : ConeCost f) (x y : X) : f (cadd x y) ≤ f x + f y :=
  hf.homog.convex_iff.mp hf.convex x y

lemma add (hf : ConeCost f) (hg : ConeCost g) : ConeCost (fun x => f x + g x) :=
  ⟨hf.convex.add hg.convex, hf.lsc.add hg.lsc, hf.homog.add hg.homog⟩

lemma mul (hf : ConeCost f) {c : ℝ} (hc : 0 ≤ c) : ConeCost (fun x => ↑c * f x) :=
  ⟨hf.convex.mul hc, hf.lsc.wtMul hc, hf.homog.mul c⟩

lemma isHN (hf : ConeCost f) : IsHN f (hn f) :=
  hf.convex.hn hf.lsc

end ConeCost

lemma neg_pair_cost (p : X) : ConeCost (fun x => ↑(-pair x p : ℝ)) where
  convex := geoConvex_coe.mpr (fun x y t => by linarith [pair_chord x y p t])
  lsc := (WithTop.continuous_coe.comp
    (continuous_id.pair continuous_const).neg).lowerSemicontinuous
  homog := fun _ ht x => by beta_reduce; rw [pair_dil_left ht, ← mul_neg, WithTop.coe_mul]

lemma IsHN.of_support {p : X}
    (hv : f p ≤ ↑(-(size p ^ 2) : ℝ)) (hs : ∀ x, ↑(-pair x p : ℝ) ≤ f x) :
    IsHN f p := by
  intro x
  rw [objective, objective]
  apply (add_le_add hv le_rfl).trans
  apply le_trans _ (add_le_add (hs x) le_rfl)
  rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
  linarith [dist_sq_eq x p, sq_nonneg (dist x p)]

lemma IsHN.value_le {p : X} (hp : IsHN f p) (hf : ConeCost f) :
    f p ≤ ↑(-(size p ^ 2) : ℝ) := by
  have h := hp.support_rel hf.convex 0
  rwa [hf.zero, pair_zero_right, sub_zero, WT.slide_le, zero_add] at h

lemma IsHN.support {p : X} (hp : IsHN f p) (hf : ConeCost f) (x : X) :
    ↑(-pair x p : ℝ) ≤ f x := by
  have h := (hp.support_rel hf.convex (cadd p x)).trans (hf.cadd ..)
  rw [WithTop.add_le_add_iff_left ((hp.value_le hf).trans_lt (WithTop.coe_lt_top _)).ne,
    pair_comm, pair_cadd_left] at h
  rwa [pair_comm p x, sub_add_eq_sub_sub, sub_self, zero_sub] at h

lemma IsHN.value {p : X} (hp : IsHN f p) (hf : ConeCost f) :
    f p = ↑(-(size p ^ 2) : ℝ) :=
  (hp.value_le hf).antisymm (by simpa only [pair_self] using hp.support hf p)

namespace ConeCost
variable (hf : ConeCost f)
include hf

lemma support (x : X) : ↑(-pair x (hn f) : ℝ) ≤ f x :=
  hf.isHN.support hf x

lemma value : f (hn f) = ↑(-(size (hn f) ^ 2) : ℝ) :=
  hf.isHN.value hf

lemma objective_hn : objective f (hn f) = ↑(-(size (hn f) ^ 2) / 2 : ℝ) := by
  rw [objective, hf.value, ← WithTop.coe_add]
  congr 1
  ring

lemma unique {p : X} (hp : IsHN f p) : hn f = p :=
  hf.convex.strong_objective.unique hf.isHN (hp _)
    (by rw [hf.objective_hn]; exact WithTop.coe_ne_top)

lemma hn_eq {p : X}
    (hv : f p ≤ ↑(-(size p ^ 2) : ℝ)) (hs : ∀ x, ↑(-pair x p : ℝ) ≤ f x) :
    hn f = p :=
  hf.unique (.of_support hv hs)

lemma hn_mul {c : ℝ} (hc : 0 ≤ c) :
    hn (fun x => ↑c * f x) = dil c (hn f) := by
  apply (hf.mul hc).hn_eq
  · rw [hf.homog hc, hf.value, size_dil hc, ← WithTop.coe_mul, ← WithTop.coe_mul,
      WithTop.coe_le_coe]
    linarith
  · intro x
    rw [pair_dil_right hc, ← mul_neg, WithTop.coe_mul]
    exact WT.mul_le hc (hf.support x)

end ConeCost
end

section
variable {X : Type*} [AxialCone X] {f : X → WithTop ℝ} (hf : ConeCost f)
include hf

lemma ConeCost.shift_eq {a : ℝ} (h : ∀ t, f (anchor t) = ↑(t * a : ℝ))
    (x : X) (t : ℝ) : f (shift x t) = f x + ↑(t * a : ℝ) := by
  apply le_antisymm
  · simpa [h] using hf.cadd x (anchor t)
  · rw [WT.slide_le, ← neg_mul]
    simpa [h] using hf.cadd (shift x t) (anchor (-t))

lemma ConeCost.len_hn {a : ℝ} (h : ∀ t, f (anchor t) = ↑(t * a : ℝ)) :
    len (hn f) = -a := by
  have w (t : ℝ) : -(t * len (hn f)) ≤ t * a := by
    have w := hf.support (anchor t)
    rwa [h t, pair_comm, pair_anchor, WithTop.coe_le_coe] at w
  linarith [w 1, w (-1)]

end

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARConeCost

/- HW.AR.Augment -/
noncomputable section FromHWARAugment

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

section
variable {ι : Type*} (ν : ι → ℝ)
  {X : Type*} [Cone X] {Y : ι → Type*} [∀ i, Cat (Y i)]
  (R : ∀ i, X → Y i) (hR : ∀ i, IsSolar (R i)) (h : X → WithTop ℝ)
  (s : Finset ι) (z w : ∀ i, Y i) (f g x y : X)

lemma aug_add_reward :
    aug ν R h s z f x + ↑(reward ν R s z f x) = h x :=
  WT.add_cancel' ..

lemma reward_zero_ref :
    reward ν R s z 0 x = ∑ i ∈ s, ν i * charge (R i) x (z i) := by
  rw [reward, pair_zero_right, zero_add]

lemma aug_zero_ref :
    aug ν R h s z 0 x = h x + ↑(-(∑ i ∈ s, ν i * charge (R i) x (z i)) : ℝ) := by
  rw [aug, reward_zero_ref]

lemma aug_pair :
    aug ν R h s z f = fun x => aug ν R h s z 0 x + ↑(-pair x f : ℝ) := by
  funext x
  rw [aug, reward, aug_zero_ref, neg_add_rev, WithTop.coe_add, add_assoc]

lemma aug_empty : aug ν R h ∅ z 0 = h := by
  funext x
  simp [aug_zero_ref]

variable {R}
include hR

lemma reward_zero : reward ν R s z f 0 = 0 := by
  simp [reward, fun i => (hR i).charge_zero_left]

lemma reward_zero_local : reward ν R s 0 f x = pair x f := by
  simp [reward, fun i => (hR i).charge_zero_right]

lemma aug_zero_local :
    aug ν R h s 0 f x = h x + ↑(-pair x f : ℝ) := by
  rw [aug, reward_zero_local ν hR]

lemma aug_zero : aug ν R h s 0 0 = h := by
  funext x
  rw [aug_zero_local ν hR, pair_zero_right, neg_zero, WithTop.coe_zero, add_zero]

lemma reward_dil {t : ℝ} (ht : 0 ≤ t) :
    reward ν R s z f (dil t x) = t * reward ν R s z f x := by
  rw [reward, reward, pair_dil_left ht, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [(hR i).charge_dil ht, mul_left_comm]

lemma continuous_reward {J : Type*} [TopologicalSpace J]
    {z : J → ∀ i, Y i} {f x : J → X}
    (hz : Continuous z) (hf : Continuous f) (hx : Continuous x) :
    Continuous (fun j => reward ν R s (z j) (f j) (x j)) :=
  (hx.pair hf).add (continuous_finsetSum _ fun i _ => continuous_const.mul
    ((hR i).continuous_charge hx ((continuous_apply i).comp hz)))

lemma lsc_aug (hl : LowerSemicontinuous h) :
    LowerSemicontinuous (aug ν R h s z f) :=
  hl.add (WithTop.continuous_coe.comp (continuous_reward ν hR s
    continuous_const continuous_const continuous_id).neg).lowerSemicontinuous

variable {h}

lemma ConeHomog.aug (hh : ConeHomog h) :
    ConeHomog (aug ν R h s z f) := by
  intro t ht x
  rw [AR.aug, AR.aug, hh ht, reward_dil ν hR _ _ _ _ ht, ← mul_neg, WithTop.coe_mul, WT.wt_mul_add]

lemma aug_convex_iff (hh : ConeHomog h) :
    GeoConvex (aug ν R h s z 0) ↔ ∀ x y,
      h (cadd x y) +
        ↑(∑ i ∈ s, ν i * (charge (R i) x (z i) + charge (R i) y (z i) -
          charge (R i) (cadd x y) (z i)) : ℝ) ≤
        h x + h y := by
  rw [(hh.aug ν hR s z 0).convex_iff]
  refine forall₂_congr fun x y => ?_
  rw [aug_zero_ref, aug_zero_ref, aug_zero_ref, add_add_add_comm, ← WithTop.coe_add, WT.le_slide, add_assoc, ← WithTop.coe_add]
  simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring_nf

variable {ν}

lemma four_point_reward (hν : ∀ i, 0 ≤ ν i) :
    reward ν R s z f x + reward ν R s w g y -
        reward ν R s z f y - reward ν R s w g x ≤
      dist x y * (dist f g + ∑ i ∈ s, ν i * dist (z i) (w i)) := by
  have h := Finset.sum_le_sum (s := s) (fun i _ => mul_le_mul_of_nonneg_left
    ((hR i).four_point_charge x y (z i) (w i)) (hν i))
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_left_comm _ (dist x y), ← Finset.mul_sum] at h
  unfold reward
  linarith [four_point x y f g]

lemma abs_reward (hν : ∀ i, 0 ≤ ν i) :
    |reward ν R s z f x| ≤ size x * (size f + ∑ i ∈ s, ν i * size (z i)) := by
  rw [reward, mul_add, Finset.mul_sum]
  refine (abs_add_le ..).trans (add_le_add (abs_pair_le ..)
    ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)))
  rw [abs_mul, abs_of_nonneg (hν i), mul_left_comm (size x)]
  exact mul_le_mul_of_nonneg_left ((hR i).abs_charge ..) (hν i)

end

lemma sum_restrict {ι : Type*} {μ ν : ι → ℝ} (hμ : 0 ≤ μ) (h : μ ≤ ν) {s : Finset ι}
    {x y : WithTop ℝ} {f : ι → ℝ}
    (hg : ∀ t ⊆ s, x + ↑(∑ i ∈ t, ν i * f i : ℝ) ≤ y) :
    x + ↑(∑ i ∈ s, μ i * f i : ℝ) ≤ y := by
  apply le_trans _ (hg (s.filter fun i => 0 ≤ f i) (Finset.filter_subset ..))
  apply add_le_add le_rfl
  rw [WithTop.coe_le_coe, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hi
  · exact mul_le_mul_of_nonneg_right (h i) hi
  · exact mul_nonpos_of_nonneg_of_nonpos (hμ i) (le_of_not_ge hi)

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARAugment

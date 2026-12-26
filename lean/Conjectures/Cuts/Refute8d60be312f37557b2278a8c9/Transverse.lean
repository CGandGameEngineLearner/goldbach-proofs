import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.LimitSpace
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows2

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.AR.TraCore -/
noncomputable section FromHWARTraCore

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT
open scoped Topology

namespace Tra

variable {X : Type*} [Cat X]

def Good (D : Tits X) (p : ℝ → X) : Prop :=
  ∀ ε > 0, ∀ᶠ s in atTop, ∀ t ≥ s, dist (flow D (p s) (t - s)) (p t) < ε

def sky : Ultrafilter ℝ := Ultrafilter.of atTop

lemma sky_le : (sky : Filter ℝ) ≤ atTop := Ultrafilter.of_le _

private lemma escapes : ∃ f : ℝ → ℕ, Tendsto f atTop atTop := by
  choose f hf using (fun t : ℝ => exists_nat_gt t)
  exact ⟨f, tendsto_atTop.2 fun n => (eventually_ge_atTop (n : ℝ)).mono fun t ht =>
    Nat.cast_le (α := ℝ) |>.mp (ht.trans (hf t).le)⟩

instance : UL.Free sky := ⟨escapes.imp fun _ h => h.mono_left sky_le⟩

abbrev Ambient (D : Tits X) := UL sky D.path

def carrier (D : Tits X) : Set (Ambient D) :=
  {x | ∃ p, Good D p ∧ UL.Lim p x}

lemma good_ray (D : Tits X) : Good D D := fun ε hε =>
  (eventually_ge_atTop 0).mono fun s hs t ht => by
    rw [flow_apply D hs (sub_nonneg.mpr ht), add_sub_cancel, dist_self]
    exact hε

instance (D : Tits X) : Region.Pointed (carrier D) := ⟨⟨_, good_ray D, UL.lim_zero⟩⟩

variable {D : Tits X} {p q : ℝ → X}

lemma Good.approx (h : ∀ ε > 0, ∃ q, Good D q ∧ ∀ᶠ t in atTop, dist (q t) (p t) < ε) :
    Good D p := by
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨q, hq, hp⟩ := h _ hδ
  obtain ⟨T, hT⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop T, hq _ hδ] with s hs hq'
  intro t ht
  refine (dist_triangle4 _ (flow D (q s) (t - s)) (q t) _).trans_lt ?_
  have k := dist_flow_le D (p s) (q s) (t - s)
  rw [dist_comm (p s)] at k
  linarith [hT s hs, hT t (hs.trans ht), hq' t ht]

lemma Good.congr (hp : Good D p)
    (h : Tendsto (fun t => dist (p t) (q t)) atTop (𝓝 0)) : Good D q :=
  .approx fun _ hε => ⟨_, hp, h.eventually_lt_const hε⟩

lemma Good.rel (hp : Good D p) (hq : Good D q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t ≥ s, dist (p t) (q t) ≤ dist (p s) (q s) + ε := by
  filter_upwards [hp _ (half_pos hε), hq _ (half_pos hε)] with s hps hqs
  intro t ht
  refine (dist_triangle4 _ (flow D (p s) (t - s)) (flow D (q s) (t - s)) _).trans ?_
  rw [dist_comm (p t)]
  linarith [hps t ht, hqs t ht, dist_flow_le D (p s) (q s) (t - s)]

lemma Good.near (hp : Good D p) : UL.Near sky p D.path := by
  obtain ⟨s, hs⟩ := (hp.rel (good_ray D) zero_lt_one).exists
  exact ⟨_, sky_le ((eventually_ge_atTop s).mono hs)⟩

lemma tendsto_final_dist (hp : Good D p) (hq : Good D q) {c : ℝ}
    (hc : Tendsto (fun t => dist (p t) (q t)) sky (𝓝 c)) :
    Tendsto (fun t => dist (p t) (q t)) atTop (𝓝 c) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [hp.rel hq (half_pos (sub_pos.mpr hb))] with s hs
    have k := le_of_tendsto hc (show ∀ᶠ t in (sky : Filter ℝ),
      dist (p t) (q t) ≤ dist (p s) (q s) + (c - b) / 2 from
      sky_le ((eventually_ge_atTop s).mono hs))
    linarith
  · intro b hb
    obtain ⟨s, hs, hs'⟩ := (((hp.rel hq (half_pos (sub_pos.mpr hb))).filter_mono sky_le).and
      (hc.eventually_lt_const (show c < b - (b - c) / 2 by linarith))).exists
    exact (eventually_ge_atTop s).mono fun t ht => (hs t ht).trans_lt (by linarith)

private lemma diag {P : ℕ → ℝ → Prop} (h : ∀ n, ∀ᶠ t in atTop, P n t) :
    ∃ d : ℝ → ℕ, Tendsto d atTop atTop ∧ ∀ᶠ t in atTop, P (d t) t := by
  classical
  obtain ⟨n, hn⟩ := escapes
  refine ⟨fun t => Nat.findGreatest (fun k => P k t) (n t), tendsto_atTop.2 fun j => ?_, ?_⟩
  · filter_upwards [hn.eventually (eventually_ge_atTop j), h j] with _ hi hp
    exact Nat.le_findGreatest hi hp
  · filter_upwards [h 0] with i hi
    exact Nat.findGreatest_spec (P := fun k => P k i) (Nat.zero_le (n i)) hi

lemma isClosed_carrier (D : Tits X) : IsClosed (carrier D) := by
  rw [isClosed_iff_frequently]
  intro x hx
  obtain ⟨a, ha, ha'⟩ := exists_seq_forall_of_frequently hx
  choose p hp hp' using (fun n => show ∃ p, Good D p ∧ UL.Lim p (a n) from ha' n)
  obtain ⟨b, hb, hb'⟩ : ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ n, 0 < b n :=
    ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat, fun _ => by positivity⟩
  have hd (n : ℕ) : ∀ᶠ t in atTop, ∀ m ∈ Finset.Iic n,
      dist (p m t) (p n t) < dist (a m) (a n) + b n :=
    (eventually_all_finset _).mpr fun m _ =>
      (tendsto_final_dist (hp m) (hp n) ((hp' m).dist (hp' n))).eventually_lt_const
        (lt_add_of_pos_right _ (hb' n))
  obtain ⟨d, hd₁, hd₂⟩ := diag hd
  let q t := p (d t) t
  have hrel (m : ℕ) {r : ℝ} (hr : dist (a m) x < r) :
      ∀ᶠ t in atTop, dist (p m t) (q t) < r := by
    have h := (((tendsto_const_nhds (x := a m)).dist ha).add hb).comp hd₁
    filter_upwards [hd₂, hd₁.eventually (eventually_ge_atTop m),
      h.eventually_lt_const (show _ < r by simpa using hr)] with t ht hm hk
    exact (ht m (Finset.mem_Iic.mpr hm)).trans hk
  have hq : Good D q := .approx fun ε hε => by
    obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp ha ε hε).exists
    exact ⟨_, hp m, hrel m hm⟩
  obtain ⟨z, hz⟩ := hq.near.lim
  have e : x = z := dist_le_zero.mp (le_of_tendsto_of_tendsto' (ha.dist tendsto_const_nhds)
    ((dist_self x) ▸ ha.dist (tendsto_const_nhds (x := x))) fun m => by
      apply le_of_forall_gt_imp_ge_of_dense
      intro r hr
      exact le_of_tendsto ((hp' m).dist hz)
        (sky_le ((hrel m hr).mono fun _ => le_of_lt)))
  exact ⟨_, hq, e.symm ▸ hz⟩

end Tra

namespace Tra
open scoped unitInterval

variable {X : Type*} [Cat X] {D : Tits X} {p q : ℝ → X}

private def tail : Filter (ℝ × ℝ) :=
  (atTop.comap Prod.fst) ⊓ 𝓟 {r | r.1 ≤ r.2}

private lemma event_tail {P : ℝ × ℝ → Prop} :
    (∀ᶠ r in tail, P r) ↔ (∀ᶠ s in atTop, ∀ t ≥ s, P (s, t)) := by
  rw [tail, eventually_inf_principal, eventually_comap]
  apply eventually_congr
  exact .of_forall fun s => ⟨fun h t => h (a := (s, t)) rfl, by
    rintro h ⟨s, t⟩ rfl; exact h t⟩

private lemma fst_tail : Tendsto Prod.fst tail atTop := fun _ h =>
  event_tail.mpr (Eventually.mono h fun _ hs _ _ => hs)

private lemma snd_tail : Tendsto Prod.snd tail atTop :=
  tendsto_atTop_mono' _ (event_tail.mpr (.of_forall fun _ _ h => h)) fst_tail

private lemma good_iff :
    Good D p ↔ Tendsto (fun r : ℝ × ℝ => dist (flow D (p r.1) (r.2 - r.1)) (p r.2))
      tail (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, event_tail]
  rfl

lemma Good.combo (hp : Good D p) (hq : Good D q)
    (f : X → X → X)
    (h : ∀ x y z w, dist (f x y) (f z w) ≤ dist x z + dist y w)
    (hh : ∀ x y t, dist (flow D (f x y) t) (f (flow D x t) (flow D y t)) ^ 2 ≤
      dist x y ^ 2 - dist (flow D x t) (flow D y t) ^ 2) :
    Good D (fun t => f (p t) (q t)) := by
  obtain ⟨a, ha⟩ := hp.near.lim
  obtain ⟨b, hb⟩ := hq.near.lim
  have k := tendsto_final_dist hp hq (ha.dist hb)
  have k₁ := k.comp fst_tail
  let g (r : ℝ × ℝ) x := flow D x (r.2 - r.1)
  have E := (good_iff.mp hp).add (good_iff.mp hq)
  rw [zero_add] at E
  have k₂ : Tendsto (fun r : ℝ × ℝ => dist (g r (p r.1)) (g r (q r.1))) tail (𝓝 (dist a b)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (sub_zero (dist a b) ▸ (k.comp snd_tail).sub E) k₁ ?_ (fun _ => dist_flow_le ..)
    intro r
    have l := dist_triangle4 (p r.2) (g r (p r.1)) (g r (q r.1)) (q r.2)
    rw [dist_comm (p r.2) (g ..)] at l
    simp only [Function.comp_apply]
    linarith
  have k₃ := (((k₁.pow 2).sub (k₂.pow 2)).sqrt).add E
  rw [sub_self, Real.sqrt_zero, zero_add] at k₃
  apply good_iff.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) k₃
  exact (dist_triangle _ (f (g r (p r.1)) (g r (q r.1))) _).trans
    (add_le_add (Real.le_sqrt_of_sq_le (hh ..)) (h ..))

lemma chord_map_slack {Y : Type*} [Cat Y] (f : X → Y)
    (h : ∀ x y, dist (f x) (f y) ≤ dist x y) (x y : X) (u : I) :
    dist (f (chord x y u)) (chord (f x) (f y) u) ^ 2 ≤
      dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have hu := u.property.1
  have hv := sub_nonneg.mpr u.property.2
  apply (cn ..).trans
  calc
    _ ≤ (1 - (u : ℝ)) * dist (chord x y u) x ^ 2 + u * dist (chord x y u) y ^ 2 -
        (1 - (u : ℝ)) * u * dist (f x) (f y) ^ 2 := by
      gcongr <;> apply h
    _ = (1 - (u : ℝ)) * u * (dist x y ^ 2 - dist (f x) (f y) ^ 2) := by
      rw [dist_chord_left, dist_chord_right]; ring
    _ ≤ _ := mul_le_of_le_one_left (sub_nonneg.mpr (by gcongr; apply h)) (by
      nlinarith [u.property.2])

lemma Good.chord (hp : Good D p) (hq : Good D q) (u : I) :
    Good D (fun t => chord (p t) (q t) u) :=
  hp.combo hq (fun x y => AR.chord x y u) (fun _ _ _ _ => (dist_chord_le ..).trans
      (add_le_add (mul_le_of_le_one_left dist_nonneg (sub_le_self _ u.property.1))
        (mul_le_of_le_one_left dist_nonneg u.property.2)))
    fun x y t => chord_map_slack (fun z => flow D z t) (fun _ _ => dist_flow_le ..) x y u

instance : Region.Geo (carrier D) where
  closed := isClosed_carrier _
  convex := by
    rintro a ⟨p, hp, hp'⟩ b ⟨q, hq, hq'⟩ u
    exact ⟨_, hp.chord hq u, hp'.chord hq' tendsto_const_nhds⟩

end Tra

def Tra {X : Type*} [Cat X] (D : Tits X) :=
  Region (Tra.carrier D)

namespace Tra

open scoped unitInterval

variable {X : Type*} [Cat X] {D : Tits X} {a b : Tra D} {p q : ℝ → X}

instance : Cat (Tra D) :=
  inferInstanceAs (Cat (Region (carrier D)))

def ambient (a : Tra D) : Ambient D := Region.val a

lemma ambient_isometry : Isometry (ambient (D := D)) :=
  Isometry.of_dist_eq fun _ _ => rfl

structure Lim (p : ℝ → X) (a : Tra D) : Prop where
  good : Good D p
  ultra : UL.Lim p a.ambient

lemma exists_lim (a : Tra D) : ∃ p, Lim p a := by
  obtain ⟨_, hp, hp'⟩ := Region.mem a
  exact ⟨_, hp, hp'⟩

def rep (a : Tra D) : ℝ → X := a.exists_lim.choose
lemma lim_rep (a : Tra D) : Lim a.rep a := a.exists_lim.choose_spec

lemma Good.lim (hp : Good D p) : ∃ a : Tra D, Lim p a := by
  obtain ⟨a, ha⟩ := hp.near.lim
  exact ⟨⟨a, _, hp, ha⟩, hp, ha⟩

lemma lim_zero : Lim D (0 : Tra D) := ⟨good_ray D, UL.lim_zero⟩

lemma Lim.unique (hp : Lim p a) (hq : Lim p b) : a = b :=
  ambient_isometry.injective (hp.ultra.unique hq.ultra)

lemma Lim.congr_dist (hp : Lim p a)
    (h : Tendsto (fun t => dist (p t) (q t)) atTop (𝓝 0)) : Lim q a :=
  ⟨hp.good.congr h, hp.ultra.congr_dist (h.mono_left sky_le)⟩

lemma Lim.congr (hp : Lim p a) (h : ∀ᶠ t in atTop, p t = q t) : Lim q a :=
  hp.congr_dist (tendsto_const_nhds.congr' (h.mono fun _ ht => (dist_eq_zero.mpr ht).symm))

lemma Lim.eq (hp : Lim p a) (hq : Lim q b) (h : ∀ t, p t = q t) : a = b :=
  (hp.congr (.of_forall h)).unique hq

lemma Lim.dist (hp : Lim p a) (hq : Lim q b) :
    Tendsto (fun t => dist (p t) (q t)) atTop (𝓝 (dist a b)) :=
  tendsto_final_dist hp.good hq.good (hp.ultra.dist hq.ultra)

lemma Lim.size (hp : Lim p a) :
    Tendsto (fun t => Dist.dist (p t) (D t)) atTop (𝓝 (size a)) :=
  hp.dist lim_zero

def point (D : Tits X) (p : ℝ → X) : Tra D := by
  classical
  exact if h : Good D p then h.lim.choose else 0

lemma Good.lim_point (hp : Good D p) : Lim p (point D p) := by
  unfold point
  rw [dite_eq_left hp]
  exact hp.lim.choose_spec

lemma Lim.dist_zero (hp : Lim p a) (hq : Lim q a) :
    Tendsto (fun t => Dist.dist (p t) (q t)) atTop (𝓝 0) := by simpa using hp.dist hq

lemma Lim.point_eq (hp : Lim p a) : point D p = a :=
  hp.good.lim_point.unique hp

lemma Lim.chord (hp : Lim p a) (hq : Lim q b) (u : I) :
    Lim (fun t => chord (p t) (q t) u) (chord a b u) :=
  ⟨hp.good.chord hq.good u, by
    rw [ambient_isometry.map_chord]
    exact hp.ultra.chord hq.ultra tendsto_const_nhds⟩

lemma Lim.approx (h : ∀ ε > 0, ∃ q b, Lim q b ∧ Dist.dist b a < ε ∧
    ∀ᶠ t in atTop, Dist.dist (q t) (p t) < ε) : Lim p a := by
  apply a.lim_rep.congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q, b, hq, hb, hp⟩ := h _ (half_pos hε)
  filter_upwards [(hq.dist a.lim_rep).eventually_lt_const hb, hp] with t ht ht'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact (dist_triangle_left ..).trans_lt (by simpa using add_lt_add ht ht')

end Tra

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

alias Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord_map_slack := Conjectures.Bsd.SeedC03.HeckeWeil.AR.Tra.chord_map_slack

end
end
end FromHWARTraCore

/- HW.AR.TraSlide -/
noncomputable section FromHWARTraSlide

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT
open scoped Topology unitInterval
namespace Tra

variable {X : Type*} [Cat X] {D : Tits X} {a b : Tra D} {p q : ℝ → X}

def proj (D : Tits X) (x : X) : Tra D := point D (flow D x)

def slide (a : Tra D) (s : ℝ) : Tra D :=
  point D (fun t => a.rep (t + s))

lemma good_flow (D : Tits X) (x : X) : Good D (flow D x) :=
  fun ε hε => (eventually_ge_atTop 0).mono fun s hs t ht => by
    rw [← flow_add D x hs (sub_nonneg.mpr ht), add_sub_cancel, dist_self]
    exact hε

lemma lim_proj (D : Tits X) (x : X) : Lim (flow D x) (proj D x) :=
  (good_flow D x).lim_point

lemma dist_proj_le (D : Tits X) (x y : X) :
    dist (proj D x) (proj D y) ≤ dist x y :=
  le_of_tendsto' ((lim_proj ..).dist (lim_proj ..)) fun _ => dist_flow_le ..

@[simp] lemma proj_zero (D : Tits X) : proj D 0 = 0 :=
  (lim_proj D 0).eq lim_zero fun _ => flow_zero ..

lemma continuous_proj : Continuous (proj D) :=
  LipschitzWith.continuous (K := 1) (.of_dist_le_mul fun x y => by simpa using dist_proj_le D x y)

private lemma time_add (u : ℝ) : Tendsto (fun t => t + u) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_id

lemma Good.slide (hp : Good D p) (u : ℝ) :
    Good D (fun t => p (t + u)) := by
  intro ε hε
  filter_upwards [(time_add u).eventually (hp _ hε)] with s hs
  intro t ht
  simpa using hs (t + u) (add_le_add_left ht u)

lemma Lim.slide (hp : Lim p a) (u : ℝ) :
    Lim (fun t => p (t + u)) (slide a u) :=
  (a.lim_rep.good.slide u).lim_point.congr_dist ((a.lim_rep.dist_zero hp).comp (time_add u))

@[simp] lemma dist_slide (a b : Tra D) (s : ℝ) :
    dist (slide a s) (slide b s) = dist a b :=
  tendsto_nhds_unique ((a.lim_rep.slide s).dist (b.lim_rep.slide s))
    ((a.lim_rep.dist b.lim_rep).comp (time_add s))

@[simp] lemma slide_zero (a : Tra D) : slide a 0 = a :=
  (a.lim_rep.slide 0).eq a.lim_rep fun t => by rw [add_zero]

lemma slide_slide (a : Tra D) (s t : ℝ) : slide (slide a s) t = slide a (s + t) :=
  ((a.lim_rep.slide s).slide t).eq (a.lim_rep.slide (s + t)) fun _ => by
    rw [add_assoc, add_comm t]

lemma proj_flow (D : Tits X) (x : X) {s : ℝ} (hs : 0 ≤ s) :
    proj D (flow D x s) = slide (proj D x) s :=
  ((lim_proj ..).congr ((eventually_ge_atTop 0).mono fun t ht => by
    rw [← flow_add D x hs ht, add_comm])).unique ((lim_proj ..).slide s)

lemma Lim.slide_flow (hp : Lim p a) {s : ℝ} (hs : 0 ≤ s) :
    Lim (fun t => flow D (p t) s) (Tra.slide a s) := by
  apply (hp.slide s).congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hp.good _ hε] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
  simpa using ht (t + s) (le_add_of_nonneg_right hs)

lemma dist_slide_self (a : Tra D) (s t : ℝ) :
    dist (slide a s) (slide a t) = |s - t| * size (D 1) := by
  let u := -(s ⊓ t)
  have hs : 0 ≤ s + u := sub_nonneg.mpr inf_le_left
  have ht : 0 ≤ t + u := sub_nonneg.mpr inf_le_right
  rw [← dist_slide _ _ u, slide_slide, slide_slide]
  exact UL.unique_real (U := sky)
    ((a.lim_rep.slide_flow hs).ultra.dist (a.lim_rep.slide_flow ht).ultra)
    tendsto_const_nhds fun _ => by rw [dist_flow_time D _ hs ht, add_sub_add_right_eq_sub]

lemma continuous_slide :
    Continuous (fun p : Tra D × ℝ => slide p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have k := ((continuous_fst.dist (continuous_const (y := z.1))).add
    (((continuous_snd.sub (continuous_const (y := z.2))).abs).mul
      (continuous_const (y := size (D 1))))).tendsto z
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, dist_self, sub_self,
    abs_zero, zero_mul, zero_add] at k
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) k
  simpa only [dist_slide, dist_slide_self] using! dist_triangle (slide p.1 p.2)
    (slide z.1 p.2) (slide z.1 z.2)

lemma Lim.tendsto_slide_proj (hp : Lim p a) :
    Tendsto (fun t => Tra.slide (proj D (p t)) (-t)) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hp.good _ (half_pos hε)] with t ht
  exact (le_of_tendsto (((lim_proj ..).slide _).dist hp)
    ((eventually_ge_atTop t).mono fun _ hu => (ht _ hu).le)).trans_lt (half_lt_self hε)

lemma induction {P : Tra D → Prop} (a : Tra D) (h : IsClosed {a | P a})
    (base : ∀ x s, P (slide (proj D x) s)) : P a :=
  h.mem_of_tendsto a.lim_rep.tendsto_slide_proj (.of_forall fun _ => base ..)

lemma induction₂ {P : Tra D → Tra D → Prop} (a b : Tra D)
    (h : IsClosed {p : Tra D × Tra D | P p.1 p.2})
    (base : ∀ x y s, P (slide (proj D x) s) (slide (proj D y) s)) : P a b :=
  h.mem_of_tendsto
    (a.lim_rep.tendsto_slide_proj.prodMk_nhds b.lim_rep.tendsto_slide_proj)
    (.of_forall fun _ => base ..)

def longitude (a : Tra D) : ℝ := pair a (slide 0 1)

end Tra

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARTraSlide

/- HW.AR.TraLat -/
noncomputable section FromHWARTraLat

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT
open scoped Topology unitInterval
namespace Tra

variable {X : Type*}

section
variable [Axial X] {D : Tits X} {a b : Tra D} {p q : ℝ → X}

lemma Good.shift (hp : Good D p) (u : ℝ) :
    Good D (fun t => shift (p t) u) :=
  fun _ hε => (hp _ hε).mono fun s h t ht => by
    rw [flow_shift, dist_shift]
    exact h t ht

instance : Region.ShiftClosed (carrier D) :=
  ⟨fun ⟨_, hp, hp'⟩ u => ⟨_, hp.shift u, hp'.shiftConst _⟩⟩

instance : Axial (Tra D) := inferInstanceAs (Axial (Region (carrier D)))

lemma rate_tra : rate (Tra D) = rate X := UL.rate_eq (o := D.path) (U := sky) fun _ => rfl

lemma Lim.shift (hp : Lim p a) (u : ℝ) :
    Lim (fun t => shift (p t) u) (shift a u) :=
  ⟨hp.good.shift u, hp.ultra.shiftConst _⟩

lemma proj_shift (D : Tits X) (x : X) (u : ℝ) :
    proj D (shift x u) = shift (proj D x) u :=
  (lim_proj ..).eq ((lim_proj ..).shift u) fun _ => flow_shift ..

lemma slide_shift (a : Tra D) (s u : ℝ) : slide (shift a u) s = shift (slide a s) u :=
  ((a.lim_rep.shift u).slide s).unique ((a.lim_rep.slide s).shift u)

lemma len_diff_dist {Y : Type*} [Axial Y] (x y : Y) :
    len x - len y = (dist (shift x 1) y ^ 2 - dist (shift x (-1)) y ^ 2) / 4 := by
  rw [dist_sq_shift, dist_sq_shift]; ring

lemma Lim.len_diff (hp : Lim p a) (hq : Lim q b) :
    Tendsto (fun t => len (p t) - len (q t)) atTop (𝓝 (len a - len b)) := by
  simp_rw [len_diff_dist _ (q _), len_diff_dist a b]
  exact ((((hp.shift 1).dist hq).pow 2).sub (((hp.shift (-1)).dist hq).pow 2)).div_const _

lemma Lim.len_sub (hp : Lim p a) :
    Tendsto (fun t => len (p t) - len (D t)) atTop (𝓝 (len a)) := by
  simpa using hp.len_diff lim_zero

lemma proj_len (D : Tits X) (x : X) : len (proj D x) = len x := by

  rw [← sub_eq_zero]
  apply slope_zero (b := size x ^ 2 / 2)
  intro s
  have h := pow_le_pow_left₀ dist_nonneg (dist_proj_le D (shift x s) 0) 2
  rw [proj_shift, proj_zero, dist_origin, dist_origin, size_sq_shift, size_sq_shift,
    rate_tra] at h
  linarith [sq_nonneg (size (proj D x))]

end

section
variable [WBT X] {D : Tits X} {a b : Tra D} {p q : ℝ → X}

lemma Good.inf (hp : Good D p) (hq : Good D q) :
    Good D (fun t => p t ⊓ q t) :=
  hp.combo hq (fun x y => x ⊓ y) dist_inf_le fun x y t =>
    (le_add_of_nonneg_right (sq_nonneg _)).trans
      (map_sort_slack (flow_mono D t) (fun _ _ => dist_flow_le ..) x y)

lemma Good.sup (hp : Good D p) (hq : Good D q) :
    Good D (fun t => p t ⊔ q t) :=
  hp.combo hq (fun x y => x ⊔ y) dist_sup_le fun x y t =>
    (le_add_of_nonneg_left (sq_nonneg _)).trans
      (map_sort_slack (flow_mono D t) (fun _ _ => dist_flow_le ..) x y)

instance : Region.Lat (carrier D) where
  inf_mem := fun ⟨_, hp, hp'⟩ ⟨_, hq, hq'⟩ => ⟨_, hp.inf hq, hp'.inf hq'⟩
  sup_mem := fun ⟨_, hp, hp'⟩ ⟨_, hq, hq'⟩ => ⟨_, hp.sup hq, hp'.sup hq'⟩

instance : WBT (Tra D) := inferInstanceAs (WBT (Region (carrier D)))

lemma Lim.inf (hp : Lim p a) (hq : Lim q b) :
    Lim (fun t => p t ⊓ q t) (a ⊓ b) :=
  ⟨hp.good.inf hq.good, hp.ultra.inf hq.ultra⟩

lemma slide_inf (a b : Tra D) (s : ℝ) :
    slide (a ⊓ b) s = slide a s ⊓ slide b s :=
  ((a.lim_rep.inf b.lim_rep).slide s).unique ((a.lim_rep.slide s).inf (b.lim_rep.slide s))

lemma Lim.sup (hp : Lim p a) (hq : Lim q b) :
    Lim (fun t => p t ⊔ q t) (a ⊔ b) :=
  ⟨hp.good.sup hq.good, hp.ultra.sup hq.ultra⟩

lemma slide_sup (a b : Tra D) (s : ℝ) :
    slide (a ⊔ b) s = slide a s ⊔ slide b s :=
  ((a.lim_rep.sup b.lim_rep).slide s).unique ((a.lim_rep.slide s).sup (b.lim_rep.slide s))

lemma Lim.le (hp : Lim p a) (hq : Lim q b) (h : ∀ᶠ t in atTop, p t ≤ q t) :
    a ≤ b := hp.ultra.le hq.ultra (sky_le h)

lemma proj_mono (D : Tits X) : Monotone (proj D) :=
  fun _ _ h => (lim_proj ..).le (lim_proj ..) (.of_forall fun _ => flow_mono _ _ h)

lemma slide_mono (s : ℝ) : Monotone (fun a : Tra D => slide a s) :=
  fun a b h => inf_eq_left.mp (by rw [← slide_inf, inf_eq_left.mpr h])

lemma Lim.gap (hp : Lim p a) (hq : Lim q b) :
    Tendsto (fun t => gap (p t) (q t)) atTop (𝓝 (gap a b)) :=
  hp.len_diff (hp.inf hq)

lemma Lim.call (hp : Lim p a) (hq : Lim q b) (s : ℝ) :
    Tendsto (fun t => call (p t) (q t) s) atTop (𝓝 (call a b s)) :=
  hq.gap (hp.shift s)

end

end Tra

lemma relative_cap_closure {X : Type*} [WBT X] {x y : X} (hx : Tight x) (hy : Tight y) :
    y ∈ closure {z | ∃ a b, shift x a ≤ z ∧ z ≤ shift x b} := by
  refine closure_minimal (fun y hy => ?_) isClosed_closure hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp hx _ (half_pos hε)
  obtain ⟨a, b, hwy, hyw⟩ : ∃ a b, shift w a ≤ y ∧ y ≤ shift w b := by
    obtain ⟨a, b, h₁, h₂⟩ := Capped.common hw hy
    exact ⟨_, _, le_shift_iff.mp (h₁.le_shift h₂), h₂.le_shift h₁⟩
  refine ⟨y ⊓ shift x b ⊔ shift x a, ⟨a, max a b, le_sup_right,
    sup_le (inf_le_right.trans (monotone_shift x (le_max_right ..)))
      (monotone_shift x (le_max_left ..))⟩, ?_⟩
  have k := (dist_sup_le (y ⊓ shift w b) (shift w a) (y ⊓ shift x b) (shift x a)).trans
    (add_le_add (dist_inf_left_le ..) le_rfl)
  rw [inf_eq_left.mpr hyw, sup_eq_left.mpr hwy, dist_shift, dist_shift, dist_comm w] at k
  linarith

lemma tight_map {X Y : Type*} [WBT X] [WBT Y] {f : X → Y}
    (hc : Continuous f) (hm : Monotone f)
    (hs : ∀ x t, f (shift x t) = shift (f x) t)
    {x y : X} (hx : Tight x) (hf : Tight (f x)) (hy : Tight y) :
    Tight (f y) := by
  apply closure_minimal _ (isClosed_tight.preimage hc) (relative_cap_closure hx hy)
  rintro z ⟨a, b, ha, hb⟩
  exact (hf.shift a).of_between (hf.shift b)
    ((hs ..).ge.trans (hm ha)) ((hm hb).trans (hs ..).le)

namespace Tra
variable {X : Type*} [WBT X] {D : Tits X}

lemma proj_tight (D : Tits X) {x : X} (hx : Tight x) : Tight (proj D x) :=
  tight_map continuous_proj (proj_mono D) (proj_shift D) tight_zero (by simp) hx

lemma slide_tight (hD : ∀ t, Tight (D t)) {a : Tra D} (ha : Tight a) (s : ℝ) :
    Tight (slide a s) := by
  have h (t : ℝ) (ht : 0 ≤ t) : Tight (slide (0 : Tra D) t) := by
    rw [← proj_zero D, ← proj_flow D 0 ht, flow_zero]
    exact proj_tight D (hD t)
  have hc : Continuous (fun a : Tra D => slide a s) :=
    (show LipschitzWith 1 _ from .of_dist_le_mul (fun x y => by simp)).continuous
  rcases le_total 0 s with hs | hs
  · exact tight_map hc (slide_mono s) (fun x => slide_shift x s)
      tight_zero (h s hs) ha
  · exact tight_map hc (slide_mono s) (fun x => slide_shift x s)
      (h (-s) (neg_nonneg.mpr hs)) (by simp [slide_slide]) ha

end Tra

instance {X : Type*} [BT X] {D : Tits X} : BT (Tra D) where
  tight a := a.induction isClosed_tight
    fun _ _ => Tra.slide_tight (fun _ => bt_tight _) (Tra.proj_tight D (bt_tight _)) _

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

alias Conjectures.Bsd.SeedC03.HeckeWeil.AR.len_diff_dist := Conjectures.Bsd.SeedC03.HeckeWeil.AR.Tra.len_diff_dist

end
end
end FromHWARTraLat

/- HW.AR.Tra -/
noncomputable section FromHWARTra

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT
open scoped Topology unitInterval
namespace Tra

variable {X : Type*}

section
variable [Cone X] {D : Tits X} {a b : Tra D} {p q : ℝ → X} {r s : ℝ}

lemma Good.dil (hp : Good D p) (hr : 0 < r) :
    Good D (fun t => dil r (p (t / r))) := by
  intro ε hε
  filter_upwards [(tendsto_id.atTop_div_const hr).eventually (hp _ (div_pos hε hr))]
    with s hs
  intro t ht
  simp only [id_eq] at hs
  have k := hs (t / r) (div_le_div_of_nonneg_right ht hr.le)
  rw [← sub_div, lt_div_iff₀' hr, ← dist_dil hr.le,
    dil_flow _ hr.le _ (div_nonneg (sub_nonneg.mpr ht) hr.le),
    mul_div_cancel₀ _ hr.ne'] at k
  exact k

instance : Dil (Tra D) where
  dil r a := if 0 < r then point D (fun t => dil r (a.rep (t / r))) else 0

lemma Lim.dil (hp : Lim p a) (hr : 0 < r) :
    Lim (fun t => dil r (p (t / r))) (dil r a) := by
  change Lim _ (if 0 < r then _ else _)
  rw [ite_eq_left hr]
  apply (a.lim_rep.good.dil hr).lim_point.congr_dist
  simp_rw [dist_dil hr.le]
  exact mul_zero r ▸ ((a.lim_rep.dist_zero hp).comp (tendsto_id.atTop_div_const hr)).const_mul r

lemma nonpos (hr : r ≤ 0) (a : Tra D) : dil r a = 0 := ite_eq_right hr.not_gt

lemma dil_proj {r : ℝ} (hr : 0 ≤ r) (D : Tits X) (x : X) :
    dil r (proj D x) = proj D (dil r x) := by
  rcases hr.eq_or_lt with h | h
  · subst r
    rw [nonpos le_rfl, dil_zero_left, proj_zero]
  apply ((lim_proj D x).dil h).unique
  apply (lim_proj D (dil r x)).congr
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [dil_flow D hr x (div_nonneg ht hr), mul_div_cancel₀ _ h.ne']

lemma mul_rule (hr : 0 ≤ r) (hs : 0 ≤ s) (a : Tra D) :
    dil (r * s) a = dil r (dil s a) := by
  rcases hr.eq_or_lt with h | h
  · subst r; rw [zero_mul, nonpos le_rfl, nonpos le_rfl]
  rcases hs.eq_or_lt with k | k
  · subst s
    rw [mul_zero, nonpos le_rfl, ← proj_zero D, dil_proj hr, dil_zero]
  exact (a.lim_rep.dil (mul_pos h k)).eq ((a.lim_rep.dil k).dil h) fun t => by
    rw [dil_mul hr hs, show t / (r * s) = t / r / s by field_simp]

lemma similarity (hr : 0 ≤ r) (a b : Tra D) :
    dist (dil r a) (dil r b) = r * dist a b := by
  rcases hr.eq_or_lt with h | h
  · subst r; rw [nonpos le_rfl, nonpos le_rfl, dist_self, zero_mul]
  apply tendsto_nhds_unique ((a.lim_rep.dil h).dist (b.lim_rep.dil h))
  simp_rw [dist_dil hr]
  exact ((a.lim_rep.dist b.lim_rep).comp (tendsto_id.atTop_div_const h)).const_mul _

lemma radial_unit (a : Tra D) (u : I) :
    dil u a = chord 0 a u := by
  rcases u.property.1.eq_or_lt with h | h
  · have : u = 0 := Subtype.ext h.symm
    subst u
    rw [chord_zero]
    exact nonpos (le_refl (0 : ℝ)) a
  apply (a.lim_rep.dil h).unique
  apply (lim_zero.chord a.lim_rep u).congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [a.lim_rep.good _ (div_pos hε h),
    eventually_ge_atTop (0 : ℝ)] with t ht ht'
  have h₁ : t ≤ t / u := (le_div_iff₀ h).mpr (mul_le_of_le_one_right ht' u.property.2)
  have k := ht _ h₁
  rw [lt_div_iff₀' h, ← dist_dil h.le,
      dil_flow D h.le _ (sub_nonneg.mpr h₁), flow_eq_cadd] at k
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, chord_eq_cadd, cadd_comm,
    D.as_dil t, dil_dil (sub_nonneg.mpr u.property.2) ht',
    ← D.as_dil, show (1 - (u : ℝ)) * t = u * (t / u - t) by field_simp]
  exact k

lemma radial_dist (a : Tra D) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (dil r a) (dil s a) = |r - s| * size a := by
  obtain ⟨M, hM, h₁, h₂⟩ : ∃ M, 0 < M ∧ r ≤ M ∧ s ≤ M :=
    ⟨r + s + 1, by linarith, by linarith, by linarith⟩
  apply mul_left_cancel₀ (inv_pos.mpr hM).ne'
  have aux {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ M) :
      dil M⁻¹ (dil x a) = chord 0 a (fraction x M) := by
    rw [← mul_rule (inv_pos.mpr hM).le hx, ← radial_unit,
      fraction_eq hx hx', div_eq_inv_mul]
  rw [← similarity (inv_pos.mpr hM).le, aux hr h₁, aux hs h₂,
    dist_chord_time, Subtype.dist_eq, Real.dist_eq,
    fraction_eq hr h₁, fraction_eq hs h₂, ← sub_div, abs_div, abs_of_pos hM, dist_origin_left]
  ring

instance : Cone (Tra D) where
  dil_nonpos := nonpos
  dil_one a := (radial_unit a 1).trans (chord_one ..)
  dil_mul := mul_rule
  dist_dil := similarity
  dist_dil_self hr hs a := radial_dist a hr hs

lemma dil_slide (hr : 0 ≤ r) (a : Tra D) (s : ℝ) :
    dil r (slide a s) = slide (dil r a) (r * s) := by
  rcases hr.eq_or_lt with h | h
  · subst r; simp
  exact ((a.lim_rep.slide s).dil h).eq ((a.lim_rep.dil h).slide _) fun t => by
    rw [add_div, mul_div_cancel_left₀ _ h.ne']

lemma size_proj (D : Tits X) (x : X) : size (proj D x) = size x :=
  tendsto_nhds_unique ((lim_proj ..).size) (by
    simp_rw [flow_eq_cadd, dist_cadd_right]
    exact tendsto_const_nhds)

lemma isSolar_proj (D : Tits X) : IsSolar (proj D) :=
  ⟨size_proj D, dist_proj_le D⟩

end

instance [AxialCone X] {D : Tits X} : AxialCone (Tra D) where

instance [WBTCone X] {D : Tits X} : WBTCone (Tra D) where
  dil_mono s a b h := by
    rcases le_or_gt s 0 with hs | hs
    · rw [dil_nonpos hs, dil_nonpos hs]
    have e : dil s (a ⊓ b) = dil s a ⊓ dil s b :=
      ((a.lim_rep.inf b.lim_rep).dil hs).eq ((a.lim_rep.dil hs).inf (b.lim_rep.dil hs))
        fun _ => dil_inf ..
    rw [inf_eq_left.mpr h] at e
    exact inf_eq_left.mp e.symm

instance [BTCone X] {D : Tits X} : BTCone (Tra D) where

lemma axialSolar_proj [AxialCone X] (D : Tits X) : AxialSolar (proj D) :=
  ⟨isSolar_proj D, proj_shift D⟩

lemma orderedSolar_proj [BTCone X] (D : Tits X) : OrderedSolar (proj D) :=
  ⟨axialSolar_proj D, proj_mono D⟩

end Tra

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARTra

/- HW.G.TraWeb -/
noncomputable section FromHWGTraWeb

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Tra Filter Web
open scoped Topology

lemma tail_id {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : ℝ → X} {x y} (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y))
    (h : ∀ t, f t = g t) : x = y :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (.of_forall h)

section
variable {X Y : Type*} [Cat X] [Cat Y] {d : Tits X} {e : Tits Y}
    {f : X → Y} (hf : Isometry f) (he : ∀ u, f (d u) = e u)
include hf he

lemma gflow (x : X) (s : ℝ) : f (flow d x s) = flow e (f x) s :=
  tail_id ((hf.continuous.tendsto _).comp (tendsto_flow ..)) (tendsto_flow ..)
    fun u => by simp [hf.map_chord, he]

lemma tgood {p : ℝ → X} (hp : Good d p) : Good e (fun t => f (p t)) :=
  fun _ h => (hp _ h).mono fun s hs t ht => by
    rw [← gflow hf he, hf.dist_eq]
    exact hs t ht

lemma tlim {p : ℝ → X} {a : Tra d} (hp : Lim p a) :
    Lim (fun t => f (p t)) (point e (fun t => f (a.rep t))) :=
  (tgood hf he a.lim_rep.good).lim_point.congr_dist
    (by simpa [hf.dist_eq] using a.lim_rep.dist_zero hp)

end

variable {F : Frame} {A B : F} {W : Web F}

lemma ten_flow [CompleteCat W] {d : Tits (W A)} {e : Tits (W B)}
    {f : Tits (W ((Frame.box _ A B)))} (hf : ∀ t, (Web.ten _ (d t) (e t)) = f t) (x : W A) (y : W B) (s : ℝ) :
    (Web.ten _ (flow d x s) (flow e y s)) = flow f ((Web.ten _ x y)) s :=
  tail_id ((tendsto_flow ..).gten (tendsto_flow ..)) (tendsto_flow ..) fun t => by
    rw [ten_chord, hf]

structure Horizon (W : Web F) [CompleteCat W] where
  D : ∀ A, Tits (W A)
  D_act {A B : F} (g : (Frame.Gate _ A B)) (t : ℝ) : (Web.act _ g (D A t)) = D B t
  D_ten (A B : F) (t : ℝ) : (Web.ten _ (D A t) (D B t)) = D ((Frame.box _ A B)) t
  D_center (A : F) (t : ℝ) : Center (D A t)

namespace Horizon

section
variable [CompleteCat W] (H : Horizon W)

lemma D_unit (t : ℝ) : H.D F.unit t = 0 := by
  apply (isometry_ten_l (H.D F.unit t)).injective
  apply (W.act_isometry (F.unitor _)).injective
  simp only [D_ten, D_act, act_unitor]

variable {x : ℝ → W A} {y : ℝ → W B}

def ac (g : (Frame.Gate _ A B)) (a : Tra (H.D A)) : Tra (H.D B) :=
  point _ (fun t => (Web.act _ g (a.rep t)))

def tn (a : Tra (H.D A)) (b : Tra (H.D B)) : Tra (H.D ((Frame.box _ A B))) :=
  point _ (fun t => (Web.ten _ (a.rep t) (b.rep t)))

lemma goodTen (hx : Good (H.D A) x) (hy : Good (H.D B) y) :
    Good (H.D ((Frame.box _ A B))) (fun t => (Web.ten _ (x t) (y t))) := by
  intro ε h
  filter_upwards [hx _ (half_pos h), hy _ (half_pos h)] with s h1 h2 t ht
  rw [← ten_flow (H.D_ten A B)]
  exact (dist_ten_le ..).trans_lt (by simpa using add_lt_add (h1 t ht) (h2 t ht))

variable {H}

lemma la {a : Tra (H.D A)} (hx : Lim x a) (g : (Frame.Gate _ A B)) :
    Lim (fun t => (Web.act _ g (x t))) (H.ac g a) :=
  tlim (W.act_isometry g) (H.D_act g) hx

lemma ltensor {a : Tra (H.D A)} {b : Tra (H.D B)} (hx : Lim x a) (hy : Lim y b) :
    Lim (fun t => (Web.ten _ (x t) (y t))) (H.tn a b) :=
  (H.goodTen a.lim_rep.good b.lim_rep.good).lim_point.congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_ten_le ..)
      (by simpa using (a.lim_rep.dist_zero hx).add (b.lim_rep.dist_zero hy)))

abbrev web (H : Horizon W) : Web F where
  Pt A := Tra (H.D A)
  act := H.ac
  ten := H.tn
  act_id a := (la a.lim_rep _).eq a.lim_rep fun _ => act_id ..
  act_seq g h a := (la a.lim_rep _).eq (la (la a.lim_rep g) h) fun _ => act_seq ..
  act_par g h a b := (la (ltensor a.lim_rep b.lim_rep) _).eq
    (ltensor (la a.lim_rep g) (la b.lim_rep h)) fun _ => act_par ..
  act_swap a b := (la (ltensor a.lim_rep b.lim_rep) _).eq
    (ltensor b.lim_rep a.lim_rep) fun _ => act_swap ..
  act_assoc a b c := (la (ltensor (ltensor a.lim_rep b.lim_rep) c.lim_rep) _).eq
    (ltensor a.lim_rep (ltensor b.lim_rep c.lim_rep)) fun _ => act_assoc ..
  act_unitor a := (la (ltensor a.lim_rep lim_zero) _).eq a.lim_rep fun _ => by
    rw [D_unit, act_unitor]
  act_zero g := (la lim_zero g).eq lim_zero (H.D_act g)
  dist_act g a b := tail_id ((la a.lim_rep g).dist (la b.lim_rep g))
    (a.lim_rep.dist b.lim_rep) fun _ => dist_act ..
  ten_zero A B := (ltensor lim_zero lim_zero).eq lim_zero (H.D_ten A B)
  dist_ten_r a b c := tail_id ((ltensor a.lim_rep c.lim_rep).dist (ltensor b.lim_rep c.lim_rep))
    (a.lim_rep.dist b.lim_rep) fun _ => dist_ten_r ..

variable (H)

lemma limit_gact
    {a : H.web A} (hx : Lim x a) (g : (Frame.Gate _ A B)) :
    Lim (fun t => (Web.act _ g (x t))) ((Web.act _ g a)) :=
  la hx g

lemma limit_gten
    {a : H.web A} {b : H.web B} (hx : Lim x a) (hy : Lim y b) :
    Lim (fun t => (Web.ten _ (x t) (y t))) ((Web.ten _ a b)) :=
  ltensor hx hy

end
end Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon
alias Conjectures.Bsd.SeedC03.HeckeWeil.AR.Tra.Lim.gact := Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon.limit_gact
alias Conjectures.Bsd.SeedC03.HeckeWeil.AR.Tra.Lim.gten := Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon.limit_gten

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Tra Filter Web
open scoped Topology
variable {F : Frame} {A B : F} {W : Web F}

section
variable [CompleteCat W] (H : Horizon W)
variable {x : ℝ → W A} {y : ℝ → W B}

abbrev project (x : W A) : H.web A := proj (H.D A) x

abbrev glide (a : H.web A) (s : ℝ) : H.web A := slide a s

lemma glim (x : W A) : Lim (flow (H.D A) x) (H.project x) := lim_proj _ _

lemma project_act (g : (Frame.Gate _ A B)) (x : W A) :
    H.project ((Web.act _ g x)) = (Web.act _ g (H.project x)) :=
  (((H.glim x).gact H g).eq (H.glim _) (gflow (W.act_isometry g) (H.D_act g) x)).symm

lemma project_ten (x : W A) (y : W B) :
    H.project ((Web.ten _ x y)) = (Web.ten _ (H.project x) (H.project y)) :=
  (((H.glim x).gten H (H.glim y)).eq (H.glim _) (ten_flow (H.D_ten A B) x y)).symm

lemma glide_act (g : (Frame.Gate _ A B)) (a : H.web A) (s : ℝ) :
    H.glide ((Web.act _ g a)) s = (Web.act _ g (H.glide a s)) :=
  ((a.lim_rep.gact H g).slide s).unique ((a.lim_rep.slide s).gact H g)

lemma glide_ten (a : H.web A) (b : H.web B) (s : ℝ) :
    H.glide ((Web.ten _ a b)) s = (Web.ten _ (H.glide a s) (H.glide b s)) :=
  ((a.lim_rep.gten H b.lim_rep).slide s).unique
    ((a.lim_rep.slide s).gten H (b.lim_rep.slide s))

instance : CompleteCat H.web where
  comparison A := (inferInstance : (Cat (Tra (H.D A)))).comparison
  complete A := (inferInstance : (Cat (Tra (H.D A)))).complete

lemma limit_center
    {a : H.web A} (hx : Lim x a) (hc : ∀ᶠ t in atTop, Center (x t)) : Center a :=
  tendsto_nhds_unique_of_eventuallyEq ((hx.gten H hx).size.pow 2)
    ((hx.size.pow 2).const_mul 2) (hc.mono fun t ht => by
      dsimp only
      rw [← D_ten, ht.dist_sq_ten (H.D_center A t), two_mul])

end
end Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon
alias Conjectures.Bsd.SeedC03.HeckeWeil.AR.Tra.Lim.center := Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon.limit_center

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Tra Filter Web
open scoped Topology
variable {F : Frame} {A B : F} {W : Web F}

section
variable [CompleteCat W] (H : Horizon W)
variable {x : ℝ → W A} {y : ℝ → W B}

lemma center_flow {x : W A} (hx : Center x) (s : ℝ) : Center (flow (H.D A) x s) :=
  isClosed_center.mem_of_tendsto (tendsto_flow ..)
    (.of_forall fun t => hx.chord (H.D_center A t) _)

lemma center_glide_project {x : W A} (hx : Center x) (s : ℝ) :
    Center (H.glide (H.project x) s) :=
  ((H.glim x).slide s).center H (.of_forall fun _ => H.center_flow hx _)

lemma center_project {x : W A} (hx : Center x) : Center (H.project x) :=
  (H.glim x).center H (.of_forall fun _ => H.center_flow hx _)

@[simp] lemma project_zero : H.project (W.o A) = 0 := proj_zero _

@[simp] lemma center_glide_zero (s : ℝ) : Center (H.glide (H.web.o A) s) := by
  simpa only [project_zero] using H.center_glide_project (x := W.o A) center_zero s

lemma dist_glide (a b : H.web A) (s : ℝ) :
    dist (H.glide a s) (H.glide b s) = dist a b := dist_slide _ _ _

@[simp] lemma center_glide (a : H.web A) (s : ℝ) :
    Center (H.glide a s) ↔ Center a := by
  rw [center_iff_drift, center_iff_drift, drift_comm,
    ← (H.center_glide_zero s).drift_left, drift_comm]
  unfold drift coupling
  rw [← H.glide_ten, ← H.glide_ten, H.dist_glide, H.dist_glide]

lemma tendsto_glide_project (a : H.web A) :
    Tendsto (fun t => H.glide (H.project (a.rep t)) (-t)) atTop (𝓝 a) :=
  a.lim_rep.tendsto_slide_proj

end

variable [Lat W] (H : Horizon W)
variable {x : ℝ → W A} {y : ℝ → W B}

instance : Lat H.web where
  kit A := LatKit.of (Tra (H.D A))
  rate_one A := (rate_tra (D := H.D A)).trans (Lat.rate_one A)
  act_inf g a b := ((a.lim_rep.inf b.lim_rep).gact H g).eq
    ((a.lim_rep.gact H g).inf (b.lim_rep.gact H g)) fun _ => Lat.act_inf ..
  act_shift g a s := ((a.lim_rep.shift s).gact H g).eq
    ((a.lim_rep.gact H g).shift s) fun _ => Lat.act_shift ..
  inf_ten a b c := ((a.lim_rep.inf b.lim_rep).gten H c.lim_rep).eq
    ((a.lim_rep.gten H c.lim_rep).inf (b.lim_rep.gten H c.lim_rep)) fun _ => Lat.inf_ten ..
  sup_ten a b c := ((a.lim_rep.sup b.lim_rep).gten H c.lim_rep).eq
    ((a.lim_rep.gten H c.lim_rep).sup (b.lim_rep.gten H c.lim_rep)) fun _ => Lat.sup_ten ..
  shift_ten a s b := ((a.lim_rep.shift s).gten H b.lim_rep).eq
    ((a.lim_rep.gten H b.lim_rep).shift s) fun _ => Lat.shift_ten ..

instance [AllTight W] : AllTight H.web where
  tight {A} a := AR.bt_tight (X := Tra (H.D A)) a

instance [Conic W] : Conic H.web where
  cone A := ConeKit.of (Tra (H.D A))

lemma limit_len {a : H.web A} (hx : Lim x a) :
    Tendsto (fun t => len (x t)) atTop (𝓝 (len a)) := by
  simpa only [fun t => (H.D_center A t).len_zero, sub_zero] using hx.len_sub

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon
alias Conjectures.Bsd.SeedC03.HeckeWeil.AR.Tra.Lim.len := Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon.limit_len

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Tra Filter Web
open scoped Topology
variable {F : Frame} {A B : F} {W : Web F}

variable [Lat W] (H : Horizon W)
variable {x : ℝ → W A} {y : ℝ → W B}

lemma len_glide (a : H.web A) (s : ℝ) : len (H.glide a s) = len a :=
  tendsto_nhds_unique ((a.lim_rep.slide s).len H)
    ((a.lim_rep.len H).comp (tendsto_atTop_add_const_right _ s tendsto_id))

lemma len_project (x : W A) : len (H.project x) = len x := proj_len _ _

lemma project_shift (x : W A) (t : ℝ) :
    H.project (shift x t) = shift (H.project x) t := proj_shift ..

lemma glide_shift (a : H.web A) (s t : ℝ) :
    H.glide (shift a t) s = shift (H.glide a s) t := slide_shift ..

instance [TrivialCenter W] : TrivialCenter H.web where
  center {A} a ha := by
    have hh : Center (dev a) :=
      Tra.induction (P := fun a : H.web A => Center (dev a)) a
        ((isClosed_center (W := H.web) (A := A)).preimage continuous_dev) fun x s => by
          change Center (dev (H.glide (H.project x) s))
          rw [dev, len_glide, len_project, ← glide_shift, center_glide, ← project_shift]
          exact H.center_project (center_dev x)
    simpa [dev, ha] using hh

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon

end
end
end FromHWGTraWeb

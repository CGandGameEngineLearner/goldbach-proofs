import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part01Base
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part02HorizontalLocal
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part04SeamCoefficients

/- HorizonPosAxis -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.HorizonPos
open Horizontal (Plane axis origin across coord)
variable {m : Single} (o : OneHorizontal m)

def flat : Plane →ₗ[ℝ] X := o.C.xLin 0 0 (coord 1) (coord 2) (coord 0)
def K (u : Plane) := m.u.E (flat o u)

theorem flat_apply (u : Plane) : flat o u = o.C.x 0 0 (u 1) (u 2) (u 0) := rfl
theorem flat_origin : flat o origin = o.C.Z := rfl

theorem K_shallow : Shallow (K o) := m.u.E_shallow.comp (flat o)
theorem K_even (x : Plane) : K o (-x) = K o x := by
  rw [K,K,map_neg,m.u.E_even]

theorem strict : |o.C.α-o.C.β| < 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr o.C.beta_le_alpha)]
  linarith only [o.reg, o.C.beta_nonneg]

private theorem fits :
    Horizontal.Fits o.C.α o.C.β o.r 2 0 (ClipChart.slice o.C m.u o.r) := by
  intro s t
  have hv : m.v.half (o.C.x 0 1 s t o.r) = 0 := by rw [o.hv]; ring
  have h := m.odd_u _ hv
  rw [o.C.peak_x,o.C.peak_neg_x,o.hu,o.hc] at h
  rw [ClipChart.slice_one]
  simpa only [Horizontal.value,neg_zero,mul_zero,zero_add,one_mul,mul_one,
    sub_self,add_zero] using h

private theorem strict_slice :
    ∀ᶠ y in 𝓝 axis, y 0 = 0 → K o y = y 1 + y 2 := by
  have hs : Shallow (ClipChart.slice o.C m.u o.r) :=
    m.u.E_shallow.comp (ClipChart.plane o.C o.r)
  have he (y : Plane) : ClipChart.slice o.C m.u o.r (-y) = ClipChart.slice o.C m.u o.r y := by
    rw [ClipChart.slice, ClipChart.slice,map_neg,m.u.E_even]
  obtain ⟨ha,hb⟩ := abs_lt.mp (strict o)
  filter_upwards [Horizontal.seam_local_of_diff ha hb (by norm_num) hs (fits o) he]
    with y hy hy₀
  rw [ClipChart.slice,ClipChart.plane_apply,hy₀,mul_zero] at hy
  rw [K,flat_apply,hy₀,hy]

theorem K_axis : K o axis = 0 := by
  have h := (strict_slice o).self_of_nhds rfl
  simpa [axis] using h

theorem K_cross : ∀ᶠ t : ℝ in 𝓝[>] 0,
    K o (axis + t • across) = t ∧ K o (axis + t • -across) = -t := by
  filter_upwards [(ray axis across).eventually (strict_slice o),
    (ray axis (-across)).eventually (strict_slice o)] with t h₁ h₂
  rw [h₁ (by simp [axis,across]),h₂ (by simp [axis,across])]
  simp [axis,across]

private theorem balanced (c δ : ℝ) (h : |c + o.r*δ + o.C.α - o.C.β| < 1) :
    peak5 (o.C.x 0 δ 1 (-1) (c + o.r*δ)) =
      peak5 (-o.C.x 0 δ 1 (-1) (c + o.r*δ)) := by
  rw [o.C.peak_x,o.C.peak_neg_x]
  have hmax : 1 ≤ max (δ+1) (-δ+1) := by
    rcases le_total δ 0 with hn | hp
    · exact (show 1 ≤ -δ+1 by linarith).trans (le_max_right _ _)
    · exact (show 1 ≤ δ+1 by linarith).trans (le_max_left _ _)
  have ht := abs_lt.mp h
  norm_num only [neg_zero,abs_neg,abs_one,mul_one,mul_neg,zero_add]
  rw [max_comm (-δ+1) (δ+1)]
  rw [max_eq_left (show c + o.r*δ + o.C.α + -o.C.β ≤ max (δ+1) (-δ+1)
    by linarith only [ht.2,hmax])]
  rw [max_eq_left (show -(c + o.r*δ) - o.C.α - -o.C.β ≤ max (δ+1) (-δ+1)
    by linarith only [ht.1,hmax])]

private theorem psi_nonpos (c δ : ℝ) (hc : 0 < c)
    (h : |c + o.r*δ + o.C.α - o.C.β| < 1) :
    psi (m.u.E (o.C.x 0 δ 1 (-1) (c + o.r*δ))) (2*δ) ≤ 0 := by
  let x := o.C.x 0 δ 1 (-1) (c + o.r*δ)
  have he := m.odd_eq x
  have hb := balanced o c δ h
  have hn := neg_le_psi (m.v.E x) (o.k*c)
  rw [abs_of_pos (mul_pos o.hk hc)] at hn
  have hh : c + o.r*δ - o.r*δ = c := add_sub_cancel_right _ _
  unfold x at he
  rw [hb,sub_self,o.hc,o.hu,o.hv,o.center_Z,hh] at he
  unfold x at hn
  linarith only [he,hn]

private theorem zero_off_axis (c : ℝ) (hc : 0 < c)
    (h : |c + o.C.α - o.C.β| < 1) : m.u.E (o.C.x 0 0 1 (-1) c) = 0 := by
  let x := o.C.x 0 0 1 (-1) c
  let v := o.C.x 0 1 0 0 o.r
  have step (δ : ℝ) (hd : |c + o.r*δ + o.C.α - o.C.β| < 1) :
      psi (m.u.E (x + δ • v)) (2*δ) ≤ 0 := by
    have ht := psi_nonpos o c δ hc hd
    unfold x v
    rw [← o.C.x_smul,← o.C.x_add, mul_comm δ o.r]
    simpa only [mul_zero,mul_one,zero_add,add_zero] using ht
  have hg : Continuous (fun δ => |c + o.r*δ + o.C.α - o.C.β|) :=
    (((continuous_const.add (continuous_const.mul continuous_id)).add continuous_const).sub
      continuous_const).abs
  have hh : ∀ᶠ δ in 𝓝 (0 : ℝ), |c + o.r*δ + o.C.α - o.C.β| < 1 :=
    (hg.tendsto 0).eventually_lt_const (by simpa using h)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by simpa using ht.neg
  change m.u.E x = 0
  by_contra hz
  rcases lt_or_gt_of_ne hz with hneg | hplus
  · have hm := m.u.E_shallow.cont.continuousAt.eventually (eventually_lt_nhds hneg)
    obtain ⟨t,ht₀,h₁,h₂⟩ :=
      (hpos.and ((hn.eventually hh).and ((ray x (-v)).eventually hm))).exists
    rw [smul_neg, ← neg_smul] at h₂
    have hp := psi_pos (neg_pos.mpr h₂) (by linarith : 0 < -(2 * -t))
    rw [psi_neg_neg] at hp
    exact hp.not_ge (step (-t) h₁)
  · have hm := m.u.E_shallow.cont.continuousAt.eventually (eventually_gt_nhds hplus)
    obtain ⟨t,ht₀,h₁,h₂⟩ :=
      (hpos.and ((ht.eventually hh).and ((ray x v).eventually hm))).exists
    exact (psi_pos h₂ (by linarith : 0 < 2*t)).not_ge (step t h₁)

theorem K_offset : ∀ᶠ c : ℝ in 𝓝[>] 0, K o (axis + c • origin) = 0 := by
  have hg : Continuous (fun c => |c + o.C.α - o.C.β|) :=
    ((continuous_id.add continuous_const).sub continuous_const).abs
  have hh : ∀ᶠ c in 𝓝 (0 : ℝ), |c + o.C.α - o.C.β| < 1 :=
    (hg.tendsto 0).eventually_lt_const (by simpa using strict o)
  filter_upwards [eventually_mem_nhdsWithin, hh.filter_mono nhdsWithin_le_nhds] with c hc ht
  simpa [K,flat_apply,axis,origin] using zero_off_axis o c hc ht

end MaxFive.HorizonPos
end
end

/- HorizonPosWidth -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive
namespace HorizonPos
open Horizontal (Plane axis origin across coord)

private theorem extend_abs {f g : Plane → ℝ} (hf : Shallow f) (hg : Shallow g)
    (ef : ∀ u, f (-u) = f u) (eg : ∀ u, g (-u) = g u)
    (h : ∀ u : Plane, u 0 = 1 → |f u| = g u) : Shallow (fun u => |f u|) := by
  have hp (u : Plane) (hu : 0 < u 0) : |f u| = g u := by
    have he := h ((u 0)⁻¹ • u) (by simp [hu.ne'])
    have ht := inv_pos.mpr hu
    rw [hf.hom ht.le, hg.hom ht.le, abs_mul, abs_of_pos ht] at he
    exact mul_left_cancel₀ ht.ne' he
  have hall : (fun u => |f u|) = g := by
    funext u
    rcases lt_trichotomy (u 0) 0 with hn | hz | hu
    · simpa only [ef,eg] using hp (-u) (neg_pos.mpr hn)
    · have hc : IsClosed {x : Plane | |f x| = g x} := isClosed_eq hf.cont.abs hg.cont
      apply hc.mem_of_tendsto (ray u origin)
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact hp _ (by simpa [hz,origin] using (show 0 < t from ht))
    · exact hp u hu
  exact hall.symm ▸ hg

private theorem width_shallow :
    Shallow (fun y : Plane => 2 * max |y 1| |y 2|) := by
  convert (Shallow.ridge (coord 1 + coord 2)).add (Shallow.ridge (coord 1 - coord 2)) using 1
  funext y
  change 2 * max |y 1| |y 2| = |y 1 + y 2| + |y 1 - y 2|
  linarith only [half_abs_add_sub (y 1) (y 2)]

variable {m : Single} (o : OneHorizontal m)

private def width (y : Plane) := m.u.s *
  (2 * max |y 1| |y 2| - m.He (flat o y) + m.v.E (flat o y))

private theorem width_one (hs : m.v.s = 1) (s t : ℝ) :
    |m.u.E (o.C.x 0 0 s t 1)| = m.u.s *
      (2 * max |s| |t| - m.He (o.C.x 0 0 s t 1) + m.v.E (o.C.x 0 0 s t 1)) := by
  have hw := m.even_eq (o.C.x 0 0 s t 1)
  rw [o.hu,o.hv,hs,mul_zero,abs_zero,max_eq_left (abs_nonneg _),mul_zero,sub_zero,
    mul_one, abs_of_pos o.hk,one_mul,o.vE_width] at hw
  have hn := o.axis_peak_neg s t zero_le_one
  rcases m.u.sign with hu | hu <;> rw [hu] at hw ⊢ <;> linarith only [hw,hn]

/-- The positive output sign cancels the varying part of the second gate width.
This leaves an exact shallow formula for the absolute value of the first gate. -/
theorem K_abs (hs : m.v.s = 1) : Shallow (fun y => |K o y|) := by
  have hw : Shallow (width o) :=
    ((width_shallow.sub (m.He_shallow.comp (flat o))).add (m.v.E_shallow.comp (flat o))).mul _
  refine extend_abs (K_shallow o) hw (K_even o) ?_ ?_
  · intro y
    simp only [width,Pi.neg_apply,abs_neg,map_neg,m.He_even,m.v.E_even]
  · intro y hy
    rw [K,width,flat_apply,hy]
    exact width_one o hs _ _

end HorizonPos

namespace OneHorizontal
open HorizonPos
variable {m : Single} (o : OneHorizontal m)

/-- The first preactivation vanishes at the detached fifth coordinate, and
its directional derivative has both signs on directions strictly inside the
four-point extremes. This uses only the strict seam. -/
theorem pos_signs (hs : m.v.s = 1) {F : X → ℝ} (hf : Jet m.u.E o.C.Z F) :
    m.u.E o.C.Z = 0 ∧
      (∃ s t : ℝ, |o.C.α*s + o.C.β*t| < max |s| |t| ∧ 0 < F (o.C.x 0 0 s t 0)) ∧
      (∃ s t : ℝ, |o.C.α*s + o.C.β*t| < max |s| |t| ∧ F (o.C.x 0 0 s t 0) < 0) := by
  have hj : Jet (K o) Horizontal.origin (fun x => F (flat o x)) := by
    apply Jet.comp
    exact hf
  obtain ⟨h₀,⟨u,hu,hui,hp⟩,⟨v,hv,hvi,hn⟩⟩ :=
    signs (strict o) (K_shallow o) (K_abs o hs) (K_axis o) (K_offset o) (K_cross o) hj
  rw [flat_apply, hu] at hp
  rw [flat_apply, hv] at hn
  exact ⟨h₀,⟨u 1,u 2,hui,hp⟩,⟨v 1,v 2,hvi,hn⟩⟩

end OneHorizontal
end MaxFive
end
end

/- OneHorSign -/
section
noncomputable section
namespace MaxFive
namespace OneHor

def Opp (a b : ℝ) : Prop := (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)

private lemma opp_iff (a b : ℝ) :
    Opp a b ↔ rel a - rel b ≠ 0 ∧ rel a - rel b ≠ a - b := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [rel_of_nonneg ha, rel_of_nonneg hb]
    simp [Opp, not_lt.mpr ha, not_lt.mpr hb]
  · rw [rel_of_nonneg ha, rel_of_nonpos hb]
    unfold Opp
    constructor
    · rintro (⟨h, k⟩ | ⟨h, k⟩) <;> constructor <;> linarith
    · rintro ⟨h, k⟩
      exact Or.inl ⟨lt_of_le_of_ne ha (by intro e; apply h; linarith),
        lt_of_le_of_ne hb (by intro e; apply k; linarith)⟩
  · rw [rel_of_nonpos ha, rel_of_nonneg hb]
    unfold Opp
    constructor
    · rintro (⟨h, k⟩ | ⟨h, k⟩) <;> constructor <;> linarith
    · rintro ⟨h, k⟩
      exact Or.inr ⟨lt_of_le_of_ne ha (by intro e; apply k; linarith),
        lt_of_le_of_ne hb (by intro e; apply h; linarith)⟩
  · rw [rel_of_nonpos ha, rel_of_nonpos hb]
    simp [Opp, not_lt.mpr ha, not_lt.mpr hb]

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] {G : E → ℝ}

private lemma opp_transport {L M : Form E} (hL : ∀ x, G x - G (-x) = L x)
    (hM : ∀ x, rel (G x) - rel (G (-x)) = M x) {x : E} (hx : Opp (G x) (G (-x)))
    (y : E) (hy : L y ≠ 0) : Opp (G y) (G (-y)) := by
  have hker (v : E) (hv : L v = 0) : M v = 0 := by
    have e := sub_eq_zero.mp ((hL v).trans hv)
    rw [← hM, e, sub_self]
  have he := hker (L y • x - L x • y) (by simp only [map_sub, map_smul, smul_eq_mul]; ring)
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at he
  rw [opp_iff, hM, hL] at hx ⊢
  constructor
  · intro hz
    rw [hz, mul_zero] at he
    exact hx.1 ((mul_eq_zero.mp he).resolve_left hy)
  · intro hz
    rw [hz, mul_comm (L x)] at he
    exact hx.2 (mul_left_cancel₀ hy he)

/-- On a set where G takes both signs, the two possible causes of a sign
change are separated without assuming that the even part changes sign. -/
theorem rel_sign_dichotomy (hg : Shallow G) (hr : Shallow (fun x => rel (G x))) (S : Set E)
    (hp : ∃ x ∈ S, 0 < G x) (hn : ∃ x ∈ S, G x < 0) :
    (∀ x, G (-x) = G x) ∨
    ∃ L : Form E, (∃ x ∈ S, L x ≠ 0) ∧ ∀ y, L y ≠ 0 → Opp (G y) (G (-y)) := by
  obtain ⟨L, hL⟩ := hg.odd
  obtain ⟨M, hM⟩ := hr.odd
  by_cases h : ∃ x ∈ S, Opp (G x) (G (-x))
  · obtain ⟨x, hx, ho⟩ := h
    have hl : L x ≠ 0 := by
      rw [← hL]
      rcases ho with ⟨h, k⟩ | ⟨h, k⟩ <;> linarith
    exact Or.inr ⟨L, ⟨x, hx, hl⟩, opp_transport hL hM ho⟩
  left
  obtain ⟨x, hx, px⟩ := hp
  obtain ⟨y, hy, ny⟩ := hn
  have nx : 0 ≤ G (-x) := le_of_not_gt (fun he => h ⟨x, hx, Or.inl ⟨px, he⟩⟩)
  have py : G (-y) ≤ 0 := le_of_not_gt (fun he => h ⟨y, hy, Or.inr ⟨ny, he⟩⟩)
  let P := (1/2 : ℝ) • L
  let K := fun u => G u - P u
  have hs : Shallow K := hg.sub (.lin P)
  have he (u : E) : K (-u) = K u := by
    simp only [K, P, map_neg, LinearMap.smul_apply, smul_eq_mul]
    linarith only [hL u]
  have ep : 0 < K x := by
    simp only [K, P, LinearMap.smul_apply, smul_eq_mul]
    linarith only [hL x, px, nx]
  have en : K y < 0 := by
    simp only [K, P, LinearMap.smul_apply, smul_eq_mul]
    linarith only [hL y, py, ny]
  have ez : P = 0 := hs.rel_linear_zero he ⟨x, ep⟩ ⟨y, en⟩
    (by simpa only [K, sub_add_cancel] using hr)
  intro u
  simpa only [K, ez, LinearMap.zero_apply, sub_zero] using he u

end
end OneHor
end MaxFive
end
end

/- OneHorPos -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive
namespace OneHor

theorem gap_bounds {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    -(2*r) ≤ gap r s t ∧ gap r s t ≤ 2*r := by
  let a := max (r + |s|) (-r + |t|)
  let b := max (-r + |s|) (r + |t|)
  have h₁ : r + |s| ≤ a := le_max_left _ _
  have h₂ : -r + |t| ≤ a := le_max_right _ _
  have h₃ : -r + |s| ≤ b := le_max_left _ _
  have h₄ : r + |t| ≤ b := le_max_right _ _
  have ha : a ≤ b + 2*r := max_le (by linarith) (by linarith)
  have hb : b ≤ a + 2*r := max_le (by linarith) (by linarith)
  change -(2*r) ≤ a-b ∧ a-b ≤ 2*r
  constructor <;> linarith

theorem gap_left {s t : ℝ} (h : |t| < |s|) :
    ∀ᶠ r : ℝ in 𝓝 0, gap r s t = 2*r := by
  filter_upwards [eventually_lt_nhds (show 0 < (|s|-|t|)/2 by linarith),
    eventually_gt_nhds (show (|t|-|s|)/2 < 0 by linarith)] with r hr hs
  rw [gap, max_eq_left (by linarith : -r+|t| ≤ r+|s|),
    max_eq_left (by linarith : r+|t| ≤ -r+|s|)]
  ring

theorem gap_right {s t : ℝ} (h : |s| < |t|) :
    ∀ᶠ r : ℝ in 𝓝 0, gap r s t = -2*r := by
  filter_upwards [gap_left h] with r hr
  rw [gap, max_comm, max_comm (-r+|s|), neg_mul, ← hr, gap, neg_sub]

def back (G : X → ℝ) (B : Form X) (x : X) :=
  rel (G (-x) + B x) - rel (G x - B x)

private theorem zone_pos {G : X → ℝ} {B : Form X} {z : X} (hg : Shallow G)
    (hz : B z = 0) (hp : 0 < G z) : ∀ᶠ x in 𝓝 z, 0 < G x ∧ 0 < G x - B x := by
  exact (hg.cont.continuousAt.eventually (eventually_gt_nhds hp)).and
    ((hg.sub (.lin B)).cont.continuousAt.eventually (eventually_gt_nhds (by simpa [hz] using hp)))

private theorem zone_neg {G : X → ℝ} {B : Form X} {z : X} (hg : Shallow G)
    (hz : B z = 0) (hn : G z < 0) : ∀ᶠ x in 𝓝 z, G x < 0 ∧ G x - B x < 0 := by
  exact (hg.cont.continuousAt.eventually (eventually_lt_nhds hn)).and
    ((hg.sub (.lin B)).cont.continuousAt.eventually (eventually_lt_nhds (by simpa [hz] using hn)))

theorem back_opp {G : X → ℝ} {B : Form X} {z : X} (hg : Shallow G)
    (hz : B z = 0) (ho : Opp (G z) (G (-z))) :
    ∀ᶠ x in 𝓝 z, back G B x = B x - relOdd G x := by
  have hn : B (-z) = 0 := by rw [map_neg, hz, neg_zero]
  have ht : Tendsto (fun x : X => -x) (𝓝 z) (𝓝 (-z)) := continuous_neg.continuousAt
  rcases ho with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · filter_upwards [zone_pos hg hz ha, ht.eventually (zone_neg hg hn hb)] with x hx hy
    rw [map_neg, sub_neg_eq_add] at hy
    rw [back, relOdd, rel_of_nonpos hy.2.le, rel_of_nonneg hx.2.le,
      rel_of_nonneg hx.1.le, rel_of_nonpos hy.1.le]
    ring
  · filter_upwards [zone_neg hg hz ha, ht.eventually (zone_pos hg hn hb)] with x hx hy
    rw [map_neg, sub_neg_eq_add] at hy
    rw [back, relOdd, rel_of_nonneg hy.2.le, rel_of_nonpos hx.2.le,
      rel_of_nonpos hx.1.le, rel_of_nonneg hy.1.le]
    ring

theorem back_pos {G : X → ℝ} {B : Form X} {z : X} (hg : Shallow G)
    (hz : B z = 0) (he : ∀ x, G (-x) = G x) (hp : 0 < G z) :
    ∀ᶠ x in 𝓝 z, back G B x = 2 * B x := by
  have hn : (-B) z = 0 := by rw [LinearMap.neg_apply, hz, neg_zero]
  filter_upwards [zone_pos hg hz hp, zone_pos hg hn hp] with x hx hy
  rw [LinearMap.neg_apply, sub_neg_eq_add] at hy
  rw [back, he, rel_of_nonneg hy.2.le, rel_of_nonneg hx.2.le]
  ring

theorem back_neg {G : X → ℝ} {B : Form X} {z : X} (hg : Shallow G)
    (hz : B z = 0) (he : ∀ x, G (-x) = G x) (hp : G z < 0) :
    ∀ᶠ x in 𝓝 z, back G B x = 0 := by
  have hn : (-B) z = 0 := by rw [LinearMap.neg_apply, hz, neg_zero]
  filter_upwards [zone_neg hg hz hp, zone_neg hg hn hp] with x hx hy
  rw [LinearMap.neg_apply, sub_neg_eq_add] at hy
  rw [back, he, rel_of_nonpos hy.2.le, rel_of_nonpos hx.2.le, sub_zero]

end OneHor
namespace OneHorizontal
open OneHor
variable {m : Single} (o : OneHorizontal m)

private theorem slope_bound {s t a : ℝ} {L : Form X}
    (h : ∀ᶠ r : ℝ in 𝓝 0, gap r s t = L (o.C.x 0 r s t 0) + a*r) :
    -2 ≤ L o.C.D + a ∧ L o.C.D + a ≤ 2 := by
  have h₀ : L (o.C.x 0 0 s t 0) = 0 := by
    simpa [gap] using h.self_of_nhds.symm
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  obtain ⟨r, hr, he⟩ := (hp.and (h.filter_mono nhdsWithin_le_nhds)).exists
  rw [o.step s t r, map_add, h₀, map_smul, smul_eq_mul] at he
  obtain ⟨ha, hb⟩ := gap_bounds hr s t
  constructor <;> apply le_of_mul_le_mul_right _ hr <;> linarith only [he, ha, hb]

theorem line_slope {s t a : ℝ} {L : Form X}
    (h : ∀ᶠ r : ℝ in 𝓝 0, a*r = L (o.C.x 0 r s t 0)) : L o.C.D = a := by
  have h₀ : L (o.C.x 0 0 s t 0) = 0 := by simpa using h.self_of_nhds.symm
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  obtain ⟨r, hr, he⟩ := (hp.and (h.filter_mono nhdsWithin_le_nhds)).exists
  rw [o.step s t r, map_add, h₀, map_smul, smul_eq_mul] at he
  apply mul_right_cancel₀ hr.ne'
  linarith only [he]

private theorem both_regions (B : Form X) (hne : ∃ s t, B (o.C.x 0 0 s t 0) ≠ 0) :
    (∃ s t : ℝ, |o.C.α*s + o.C.β*t| < max |s| |t| ∧ |t| < |s| ∧ B (o.C.x 0 0 s t 0) ≠ 0) ∧
    (∃ s t : ℝ, |o.C.α*s + o.C.β*t| < max |s| |t| ∧ |s| < |t| ∧ B (o.C.x 0 0 s t 0) ≠ 0) := by
  have h (s t : ℝ) : B (o.C.x 0 0 s t 0) = s * B o.C.S + t * B o.C.T := by
    rw [o.C.x_expand]
    simp
  obtain ⟨s, t, hst⟩ := hne
  rw [h] at hst
  have a := o.C.alpha_nonneg
  have b := o.C.beta_nonneg
  have c := o.reg
  have d := o.C.beta_le_half
  constructor
  · by_cases hs : B o.C.S = 0
    · have ht : B o.C.T ≠ 0 := by intro ht; simp [hs, ht] at hst
      refine ⟨1, -1/2, ?_, by norm_num, ?_⟩
      · norm_num [abs_lt]
        constructor <;> linarith
      · rw [h, hs]
        intro he
        exact ht (by linarith)
    · refine ⟨1, 0, ?_, by norm_num, ?_⟩
      · simpa [abs_of_nonneg a] using c
      · simpa [h] using hs
  · by_cases ht : B o.C.T = 0
    · have hs : B o.C.S ≠ 0 := by intro hs; simp [hs, ht] at hst
      refine ⟨-1/2, 1, ?_, by norm_num, ?_⟩
      · norm_num [abs_lt]
        constructor <;> linarith
      · rw [h, ht]
        intro he
        exact hs (by linarith)
    · refine ⟨0, 1, ?_, by norm_num, ?_⟩
      · simpa [abs_of_nonneg b] using (show o.C.β < 1 by linarith)
      · simpa [h] using ht

/-- A sign change in the positive germ rules out the last positive case.
If the germ has a nonzero odd part, opposite signs on the two inputs
must also occur in both strict sectors. -/
theorem not_pos_of_sign (_hk : o.k = 1/2) (hs : m.v.s = 1) (h₀ : m.u.E o.C.Z = 0)
    {F : X → ℝ} (hf : Jet m.u.E o.C.Z F)
    (hp : ∃ s t : ℝ, |o.C.α*s + o.C.β*t| < max |s| |t| ∧ 0 < F (o.C.x 0 0 s t 0))
    (hn : ∃ s t : ℝ, |o.C.α*s + o.C.β*t| < max |s| |t| ∧ F (o.C.x 0 0 s t 0) < 0) :
    False := by
  let G := fun x => F x + m.u.s * m.u.half x
  have hg : Jet m.u.g o.C.Z G := Gate.jet_of_even hf
  have hsh := m.u.sh.of_jet hg
  have hzero : m.u.g o.C.Z = 0 := by rw [m.u.g_eq, o.u_half_Z, h₀, mul_zero, add_zero]
  obtain ⟨hr, L, hl⟩ := o.lower_end hs hg hzero
  have hc (s t : ℝ) (hi : |o.C.α*s + o.C.β*t| < max |s| |t|) :
      ∀ᶠ r : ℝ in 𝓝 0, gap r s t =
        L (o.C.x 0 r s t 0) + m.u.s * back G m.u.b (o.C.x 0 r s t 0) := hl s t hi
  have hb (s t : ℝ) : m.u.b (o.C.x 0 0 s t 0) = 0 := by rw [o.u_b_x, mul_zero, mul_zero]
  have he (s t : ℝ) : G (o.C.x 0 0 s t 0) = F (o.C.x 0 0 s t 0) := by
    dsimp only [G]
    rw [o.hu, mul_zero, mul_zero, add_zero]
  obtain ⟨s, t, hi, hp⟩ := hp
  obtain ⟨p, q, hj, hn⟩ := hn
  rw [← he] at hp hn
  let S : Set X := {x | ∃ s t : ℝ, x = o.C.x 0 0 s t 0}
  rcases rel_sign_dichotomy hsh hr S ⟨_, ⟨s, t, rfl⟩, hp⟩ ⟨_, ⟨p, q, rfl⟩, hn⟩ with
    heven | ⟨B, ⟨x, hx, hx'⟩, ho⟩
  · have h₁ : ∀ᶠ r : ℝ in 𝓝 0, gap r s t = L (o.C.x 0 r s t 0) + 8*r := by
      filter_upwards [hc s t hi, (o.step_tendsto s t).eventually (back_pos hsh (hb s t) heven hp)]
        with r hr he
      rw [hr, he, o.u_b_x]
      rcases m.u.sign with h | h <;> rw [h] <;> ring
    have h₂ : ∀ᶠ r : ℝ in 𝓝 0, gap r p q = L (o.C.x 0 r p q 0) + 0*r := by
      filter_upwards [hc p q hj, (o.step_tendsto p q).eventually (back_neg hsh (hb p q) heven hn)]
        with r hr he
      rw [hr, he, mul_zero, zero_mul]
    linarith only [(o.slope_bound h₁).2, (o.slope_bound h₂).1]
  · obtain ⟨u, v, rfl⟩ := hx
    obtain ⟨⟨a, b, ha, hab, hB⟩, ⟨c, d, hd, hcd, hC⟩⟩ := o.both_regions B ⟨u, v, hx'⟩
    obtain ⟨M, hM⟩ := hr.odd
    let J := L + m.u.s • (m.u.b - M)
    have hj' (s t : ℝ) (h : |o.C.α*s + o.C.β*t| < max |s| |t|) (hne : B (o.C.x 0 0 s t 0) ≠ 0) :
        ∀ᶠ r : ℝ in 𝓝 0, gap r s t = J (o.C.x 0 r s t 0) := by
      filter_upwards [hc s t h,
        (o.step_tendsto s t).eventually (back_opp hsh (hb s t) (ho _ hne))] with r hl' hr'
      rw [hl', hr', relOdd, hM]
      rfl
    have eq₁ : J o.C.D = 2 := by
      apply o.line_slope (s := a) (t := b)
      filter_upwards [hj' a b ha hB, gap_left hab] with r h₁ h₂
      exact h₂.symm.trans h₁
    have eq₂ : J o.C.D = -2 := by
      apply o.line_slope (s := c) (t := d)
      filter_upwards [hj' c d hd hC, gap_right hcd] with r h₁ h₂
      exact h₂.symm.trans h₁
    linarith only [eq₁, eq₂]

end OneHorizontal
end MaxFive
end
end

/- HorizonPos -/
section
noncomputable section
namespace MaxFive.OneHorizontal

/-- The positive coefficient for the vertical head is impossible even on a
boundary edge of the diamond. Only one strict seam is needed. -/
theorem not_pos {m : Single} (o : OneHorizontal m) (hk : o.k = 1/2)
    (hs : m.v.s = 1) : False := by
  obtain ⟨F,hf,_⟩ := m.u.E_shallow.jet o.C.Z
  obtain ⟨h₀,hp,hn⟩ := o.pos_signs hs hf
  exact o.not_pos_of_sign hk hs h₀ hf hp hn

end MaxFive.OneHorizontal
end
end

/- OneHor -/
section
namespace MaxFive.OneHorizontal

/-- The case of exactly one horizontal axis is impossible for every regular
chart, including the edge where the two chart coefficients sum to one. -/
theorem impossible {m : Single} (o : OneHorizontal m) : False := by
  rcases m.v.sign with hs | hs
  · exact o.not_pos o.k_half hs
  · exact o.not_neg hs

end MaxFive.OneHorizontal
end

/- SingleAxis -/
section
noncomputable section
namespace MaxFive

/-- On a section with no repeated vertex, at least one of the two
    axial contradictions applies, even if the spare point lies on an edge. -/
theorem Single.no_regular {m : Single} (C : Chart m.oddData) (reg : C.α < 1) : False := by
  rcases chart_split C reg with ⟨n,⟨o⟩⟩|⟨n,s,t⟩
  · exact o.impossible
  · exact s.end_impossible t s.rigid

theorem Single.collision (m : Single) : ∃ C : Chart m.oddData, C.α = 1 := by
  obtain ⟨C⟩ := m.oddData.exists_chart
  exact ⟨C, C.alpha_le_one.eq_or_lt.resolve_right (Single.no_regular C)⟩

end MaxFive
end
end

/- DupAxis -/
section
noncomputable section
open Finset
namespace MaxFive.DupAxis

structure Axis where
  p : ℝ
  q : ℝ

namespace Axis
variable (a : Axis)

def Strict := a.p < 0 ∧ 0 < a.q
def Equal := 0 < a.p ∧ a.p = a.q
def Coord := a.p = 0 ∧ 0 < a.q
def CoordRev := 0 < a.p ∧ a.q = 0
def reflect : Axis := ⟨a.q, a.p⟩
def scale (r : ℝ) : Axis := ⟨a.p * r, a.q * r⟩

end Axis

def point (π : Equiv.Perm (Fin 5)) (s t a b : ℝ) : X :=
  fun i => ![s + 2*a,-s,t,-t,s + 2*b] (π.symm i)

def input (π : Equiv.Perm (Fin 5)) (U V : Axis) (s t u v : ℝ) : X :=
  point π s t (U.p*u + V.p*v) (U.q*u + V.q*v)

structure Frame (m : Single) where
  π : Equiv.Perm (Fin 5)
  U : Axis
  V : Axis
  det : U.p * V.q - U.q * V.p ≠ 0
  specU : ∀ s t u v, m.u.half (input π U V s t u v) = u
  specV : ∀ s t u v, m.v.half (input π U V s t u v) = v

namespace Frame
variable {m : Single} (f : Frame m)

def y (s t a b : ℝ) : X := point f.π s t a b
def x (s t u v : ℝ) : X := f.y s t (f.U.p*u + f.V.p*v) (f.U.q*u + f.V.q*v)
def α : ℝ := m.center (f.x 0 0 1 0)
def β : ℝ := m.center (f.x 0 0 0 1)

lemma hu (s t u v : ℝ) : m.u.half (f.x s t u v) = u := f.specU s t u v
lemma hv (s t u v : ℝ) : m.v.half (f.x s t u v) = v := f.specV s t u v

lemma y0 (s t a b : ℝ) : f.y s t a b (f.π 0) = s + 2*a := by simp [y, point]
lemma y1 (s t a b : ℝ) : f.y s t a b (f.π 1) = -s := by simp [y, point]
lemma y2 (s t a b : ℝ) : f.y s t a b (f.π 2) = t := by simp [y, point]
lemma y3 (s t a b : ℝ) : f.y s t a b (f.π 3) = -t := by simp [y, point]
lemma y4 (s t a b : ℝ) : f.y s t a b (f.π 4) = s + 2*b := by simp [y, point]

lemma ext {z w : X} (h0 : z (f.π 0) = w (f.π 0)) (h1 : z (f.π 1) = w (f.π 1))
    (h2 : z (f.π 2) = w (f.π 2)) (h3 : z (f.π 3) = w (f.π 3))
    (h4 : z (f.π 4) = w (f.π 4)) : z = w := by
  funext i
  obtain ⟨k,rfl⟩ := f.π.surjective i
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

lemma y_add (s t a b s' t' a' b' : ℝ) :
    f.y (s+s') (t+t') (a+a') (b+b') = f.y s t a b + f.y s' t' a' b' := by
  apply f.ext <;> simp only [Pi.add_apply,f.y0,f.y1,f.y2,f.y3,f.y4] <;> ring

lemma y_smul (r s t a b : ℝ) :
    f.y (r*s) (r*t) (r*a) (r*b) = r • f.y s t a b := by
  apply f.ext <;> simp only [Pi.smul_apply,smul_eq_mul,f.y0,f.y1,f.y2,f.y3,f.y4] <;> ring

lemma y_neg (s t a b : ℝ) : -f.y s t a b = f.y (-s) (-t) (-a) (-b) := by
  simpa using (f.y_smul (-1) s t a b).symm

lemma x_add (s t u v s' t' u' v' : ℝ) :
    f.x (s+s') (t+t') (u+u') (v+v') = f.x s t u v + f.x s' t' u' v' := by
  rw [x,x,x,← f.y_add]
  congr 1 <;> ring

lemma x_smul (r s t u v : ℝ) :
    f.x (r*s) (r*t) (r*u) (r*v) = r • f.x s t u v := by
  rw [x,x,← f.y_smul]
  congr 1 <;> ring

lemma x_neg (s t u v : ℝ) : -f.x s t u v = f.x (-s) (-t) (-u) (-v) := by
  simpa using (f.x_smul (-1) s t u v).symm

def yLin : (Fin 4 → ℝ) →ₗ[ℝ] X where
  toFun z := f.y (z 2) (z 3) (z 0) (z 1)
  map_add' z w := by simp only [Pi.add_apply,f.y_add]
  map_smul' r z := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,f.y_smul]

def xLin : (Fin 4 → ℝ) →ₗ[ℝ] X where
  toFun z := f.x (z 2) (z 3) (z 0) (z 1)
  map_add' z w := by simp only [Pi.add_apply,f.x_add]
  map_smul' r z := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,f.x_smul]

def mapU : (Fin 3 → ℝ) →ₗ[ℝ] X where
  toFun z := f.x (z 1) (z 2) (z 0) 0
  map_add' z w := by simpa only [Pi.add_apply,add_zero] using f.x_add (z 1) (z 2) (z 0) 0 (w 1) (w 2) (w 0) 0
  map_smul' r z := by simpa only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_zero] using f.x_smul r (z 1) (z 2) (z 0) 0

def mapV : (Fin 3 → ℝ) →ₗ[ℝ] X where
  toFun z := f.x (z 1) (z 2) 0 (z 0)
  map_add' z w := by simpa only [Pi.add_apply,add_zero] using f.x_add (z 1) (z 2) 0 (z 0) (w 1) (w 2) 0 (w 0)
  map_smul' r z := by simpa only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_zero] using f.x_smul r (z 1) (z 2) 0 (z 0)

lemma yLin_apply (s t a b : ℝ) : f.yLin ![a,b,s,t] = f.y s t a b := rfl
lemma xLin_apply (s t u v : ℝ) : f.xLin ![u,v,s,t] = f.x s t u v := rfl
lemma mapU_apply (s t u : ℝ) : f.mapU ![u,s,t] = f.x s t u 0 := rfl
lemma mapV_apply (s t v : ℝ) : f.mapV ![v,s,t] = f.x s t 0 v := rfl

lemma peak_y (s t a b : ℝ) :
    peak5 (f.y s t a b) = max (max (s + 2 * max a b) (-s)) |t| := by
  have h : s + 2 * max a b = max (s + 2*a) (s + 2*b) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab,max_eq_right (by linarith only [hab] : s + 2*a ≤ s + 2*b)]
    · rw [max_eq_left hba,max_eq_left (by linarith only [hba] : s + 2*b ≤ s + 2*a)]
  rw [h,abs_eq_max_neg]
  apply le_antisymm
  · apply sup'_le
    intro i _
    obtain ⟨k,rfl⟩ := f.π.surjective i
    fin_cases k <;> simp [f.y0,f.y1,f.y2,f.y3,f.y4]
  · have k (i : Fin 5) := peak5_ge (f.y s t a b) (f.π i)
    refine max_le (max_le (max_le ?_ ?_) ?_) (max_le ?_ ?_)
    · simpa only [f.y0] using k 0
    · simpa only [f.y4] using k 4
    · simpa only [f.y1] using k 1
    · simpa only [f.y2] using k 2
    · simpa only [f.y3] using k 3

lemma peak_neg_y (s t a b : ℝ) :
    peak5 (-f.y s t a b) = max (max (-s - 2 * min a b) s) |t| := by
  have h : max (-a) (-b) = -min a b := by
    rcases le_total a b with hab|hba
    · rw [min_eq_left hab,max_eq_left (neg_le_neg hab)]
    · rw [min_eq_right hba,max_eq_right (neg_le_neg hba)]
  rw [f.y_neg,f.peak_y,h,neg_neg,abs_neg,mul_neg,sub_eq_add_neg]

lemma peak (s t u v : ℝ) : peak5 (f.x s t u v) =
    max (max (s + 2 * max (f.U.p*u + f.V.p*v) (f.U.q*u + f.V.q*v)) (-s)) |t| :=
  f.peak_y _ _ _ _

lemma peak_neg (s t u v : ℝ) : peak5 (-f.x s t u v) =
    max (max (-s - 2 * min (f.U.p*u + f.V.p*v) (f.U.q*u + f.V.q*v)) s) |t| :=
  f.peak_neg_y _ _ _ _

lemma hc (s t u v : ℝ) : m.center (f.x s t u v) = f.α*u + f.β*v := by
  have h := m.odd_eq (f.x s t 0 0)
  simp only [f.hu,f.hv,psi_zero_right,add_zero,f.peak,f.peak_neg,
    mul_zero,max_self,min_self,sub_zero,max_comm (-s) s,sub_self] at h
  have e : f.x s t u v = f.x s t 0 0 + u • f.x 0 0 1 0 + v • f.x 0 0 0 1 := by
    rw [← f.x_smul,← f.x_smul,← f.x_add,← f.x_add]
    simp
  rw [e,map_add,map_add,map_smul,map_smul,← h,α,β,smul_eq_mul,smul_eq_mul]
  ring

lemma oddU (s t u : ℝ) :
    max (max (s + 2 * max (f.U.p*u) (f.U.q*u)) (-s)) |t| -
      max (max (-s - 2 * min (f.U.p*u) (f.U.q*u)) s) |t| =
      f.α*u + psi (m.u.E (f.x s t u 0)) u := by
  simpa only [f.peak,f.peak_neg,f.hc,f.hu,mul_zero,add_zero] using
    m.odd_u (f.x s t u 0) (f.hv s t u 0)

lemma oddV (s t v : ℝ) :
    max (max (s + 2 * max (f.V.p*v) (f.V.q*v)) (-s)) |t| -
      max (max (-s - 2 * min (f.V.p*v) (f.V.q*v)) s) |t| =
      f.β*v + psi (m.v.E (f.x s t 0 v)) v := by
  simpa only [f.peak,f.peak_neg,f.hc,f.hv,mul_zero,zero_add] using
    m.odd_v (f.x s t 0 v) (f.hu s t 0 v)

lemma swap_input (s t u v : ℝ) : input f.π f.V f.U s t u v = f.x s t v u := by
  rw [input,x,y,add_comm (f.V.p*u),add_comm (f.V.q*u)]

def swap : Frame (ClipChart.swap m) where
  π := f.π
  U := f.V
  V := f.U
  det := by intro h; apply f.det; linarith only [h]
  specU s t u v := by rw [f.swap_input]; exact f.hv s t v u
  specV s t u v := by rw [f.swap_input]; exact f.hu s t v u

lemma swap_x (s t u v : ℝ) : f.swap.x s t u v = f.x s t v u := f.swap_input s t u v
lemma swap_y (s t a b : ℝ) : f.swap.y s t a b = f.y s t a b := rfl
lemma swap_center (z : X) : (ClipChart.swap m).center z = m.center z := by
  have h := (ClipChart.swap m).odd_eq z
  change peak5 z - peak5 (-z) = (ClipChart.swap m).center z +
    psi (m.v.E z) (m.v.half z) + psi (m.u.E z) (m.u.half z) at h
  linarith only [h,m.odd_eq z]

lemma swap_α : f.swap.α = f.β := by rw [α,β,f.swap_x,swap_center]
lemma swap_β : f.swap.β = f.α := by rw [α,β,f.swap_x,swap_center]

def reflected : Equiv.Perm (Fin 5) := (Equiv.swap (0 : Fin 5) 4).trans f.π

lemma reflect_point (s t a b : ℝ) : point f.reflected s t a b = f.y s t b a := by
  apply f.ext <;> simp [point,reflected,y,Equiv.swap_apply_def]

lemma reflect_input (s t u v : ℝ) :
    input f.reflected f.U.reflect f.V.reflect s t u v = f.x s t u v := by
  rw [input,f.reflect_point]
  rfl

def reflect : Frame m where
  π := f.reflected
  U := f.U.reflect
  V := f.V.reflect
  det := by
    change f.U.q * f.V.p - f.U.p * f.V.q ≠ 0
    intro h
    apply f.det
    linarith only [h]
  specU s t u v := by rw [f.reflect_input]; exact f.hu s t u v
  specV s t u v := by rw [f.reflect_input]; exact f.hv s t u v

lemma reflect_x (s t u v : ℝ) : f.reflect.x s t u v = f.x s t u v := f.reflect_input s t u v
lemma reflect_y (s t a b : ℝ) : f.reflect.y s t a b = f.y s t b a := f.reflect_point s t a b
lemma reflect_α : f.reflect.α = f.α := by rw [α,α,f.reflect_x]
lemma reflect_β : f.reflect.β = f.β := by rw [β,β,f.reflect_x]

def exchange := f.swap.reflect
lemma exchange_x (s t u v : ℝ) : f.exchange.x s t u v = f.x s t v u := by
  rw [exchange,reflect_x,swap_x]
lemma exchange_y (s t a b : ℝ) : f.exchange.y s t a b = f.y s t b a := by
  rw [exchange,reflect_y,swap_y]
lemma exchange_α : f.exchange.α = f.β := by rw [exchange,reflect_α,swap_α]
lemma exchange_β : f.exchange.β = f.α := by rw [exchange,reflect_β,swap_β]

end Frame
end MaxFive.DupAxis
end
end

/- DupAxisChart -/
section
noncomputable section
namespace MaxFive.DupAxis

open ClipChart

private theorem inverse (a b c d : ℝ) (h : a*d - b*c ≠ 0) :
    ∃ U V : Axis, U.p * V.q - U.q * V.p ≠ 0 ∧
      (∀ u v, a*(U.p*u + V.p*v) + b*(U.q*u + V.q*v) = u) ∧
      (∀ u v, c*(U.p*u + V.p*v) + d*(U.q*u + V.q*v) = v) := by
  let D := a*d - b*c
  have hd : D ≠ 0 := h
  refine ⟨⟨d/D,-c/D⟩,⟨-b/D,a/D⟩,?_,?_,?_⟩
  · change d/D*(a/D) - (-c/D)*(-b/D) ≠ 0
    have e : d/D*(a/D) - (-c/D)*(-b/D) = 1/D := by
      field_simp
      dsimp [D]
      ring
    rw [e]
    exact one_div_ne_zero hd
  · intro u v
    change a*(d/D*u + -b/D*v) + b*(-c/D*u + a/D*v) = u
    field_simp
    dsimp [D]
    ring
  · intro u v
    change c*(d/D*u + -b/D*v) + d*(-c/D*u + a/D*v) = v
    field_simp
    dsimp [D]
    ring

variable {m : Single}

lemma point_chart (C : Chart m.oddData) (ha : C.α = 1) (s t a b : ℝ) :
    point C.π s t a b = C.x (a/2) (a/2) (s+a) t (2*b - 3*a/2) := by
  apply C.ext <;> simp [point,Chart.x,Chart.raw,ha,C.beta_zero ha] <;> ring

theorem of_chart (C : Chart m.oddData) (ha : C.α = 1) :
    ∃ f : Frame m, f.π = C.π := by
  let a := (m.u.half C.D - 3*m.u.half C.Z)/2
  let b := 2*m.u.half C.Z
  let c := (m.v.half C.D - 3*m.v.half C.Z)/2
  let d := 2*m.v.half C.Z
  have h : a*d - b*c ≠ 0 := by
    intro h
    apply C.half_det
    dsimp [a,b,c,d] at h
    linarith only [h]
  obtain ⟨U,V,det,hu,hv⟩ := inverse a b c d h
  refine ⟨⟨C.π,U,V,det,?_,?_⟩,rfl⟩
  · intro s t u v
    rw [input,point_chart C ha,C.halfU]
    have e := hu u v
    dsimp [a,b] at e
    linarith only [e]
  · intro s t u v
    rw [input,point_chart C ha,C.halfV]
    have e := hv u v
    dsimp [c,d] at e
    linarith only [e]

lemma dir_sq (r : ℝ) : dir r * dir r = 1 := by
  rcases dir_sign r with h|h <;> rw [h] <;> norm_num

lemma dir_ne (r : ℝ) : dir r ≠ 0 := by
  rcases dir_sign r with h|h <;> rw [h] <;> norm_num

namespace Frame
variable (f : Frame m)

lemma scale_input (r w s t u v : ℝ) :
    input f.π (f.U.scale r) (f.V.scale w) s t u v = f.x s t (r*u) (w*v) := by
  simp only [input,Axis.scale,x,y,mul_assoc]

def turn (r w : ℝ) : Frame (ClipChart.turn m r w) where
  π := f.π
  U := f.U.scale (dir r)
  V := f.V.scale (dir w)
  det := by
    have h := mul_ne_zero (mul_ne_zero f.det (dir_ne r)) (dir_ne w)
    dsimp [Axis.scale]
    intro e
    apply h
    linarith only [e]
  specU s t u v := by
    rw [f.scale_input]
    change (turnGate m.u r).half _ = _
    rw [turn_half,f.hu,← mul_assoc,dir_sq,one_mul]
  specV s t u v := by
    rw [f.scale_input]
    change (turnGate m.v w).half _ = _
    rw [turn_half,f.hv,← mul_assoc,dir_sq,one_mul]

lemma turn_x (r w s t u v : ℝ) :
    (f.turn r w).x s t u v = f.x s t (dir r*u) (dir w*v) := f.scale_input _ _ _ _ _ _

lemma turn_y (r w s t a b : ℝ) : (f.turn r w).y s t a b = f.y s t a b := rfl

end Frame
end MaxFive.DupAxis
end
end

/- DupAxisObstruction -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupAxis

abbrev Plane := Fin 3 → ℝ

def Law (p q c : ℝ) (E : Plane → ℝ) : Prop :=
  ∀ s t u, max (max (s + 2 * max (p*u) (q*u)) (-s)) |t| -
    max (max (-s - 2 * min (p*u) (q*u)) s) |t| = c*u + psi (E ![u,s,t]) u

namespace Law
variable {p q c : ℝ} {E : Plane → ℝ}

lemma reflect (h : Law p q c E) : Law q p c E := by
  intro s t u
  rw [max_comm (q*u) (p*u),min_comm (q*u) (p*u)]
  exact h s t u

private lemma three (p : ℝ) :
    ¬Shallow (fun x : Plane => max (-x 1 - (2*p)*x 0) |x 2|) := by
  intro h
  obtain ⟨l,hl⟩ := h.odd
  let a : Plane := ![0,1,0]
  let b : Plane := ![0,0,1]
  have ha := hl a
  have hb := hl b
  have hab := hl (a+b)
  rw [map_add] at hab
  norm_num [a,b] at ha hb hab
  linarith only [ha,hb,hab]

private lemma no_local {G : Plane → ℝ} (hp : 0 < p) (hg : Shallow G)
    (h : G =ᶠ[𝓝 (![1,-2*p,0] : Plane)]
      (fun x => max (max (-x 1 - (2*p)*x 0) (x 1)) |x 2|)) : False := by
  let z : Plane := ![1,-2*p,0]
  let s : Form Plane := LinearMap.proj 1
  let t : Form Plane := LinearMap.proj 2
  let d : Form Plane := -s - (2*p) • (LinearMap.proj 0 : Form Plane)
  have hz : d z = 0 := by simp [d,s,z]
  have ht : t z = 0 := rfl
  have hs : s z < d z := by rw [hz]; change -2*p < 0; linarith only [hp]
  have j := ((Jet.lin d).max_left (Jet.lin s) hs).max_eq
    ((Jet.lin t).abs_of_zero ht) (by rw [max_eq_left hs.le,hz,ht,abs_zero])
  exact three p (hg.of_jet (j.congr h.symm))

private lemma top_shallow (q : ℝ) :
    Shallow (fun x : Plane => max (x 1 + 2*(q*x 0)) (-x 1)) := by
  let s : Form Plane := LinearMap.proj 1
  let b : Form Plane := q • (LinearMap.proj 0 : Form Plane)
  convert (Shallow.ridge (s+b)).add (Shallow.lin b) using 1
  funext x
  change max (x 1 + 2*(q*x 0)) (-x 1) = |x 1 + q*x 0| + q*x 0
  rw [abs_eq_max_neg,← max_add_add_right]
  congr 1 <;> ring

private lemma center_bounds (h : Law p q c E) (hp : 0 < p) (hpq : p < q) :
    c ≤ 1 ∧ 2*q ≤ c+1 := by
  have hq := hp.trans hpq
  have h₁ := h 0 (2*q) 1
  have h₂ := h 0 0 1
  have ha : 0 ≤ 2*q := by positivity
  have hb : -(2*p) ≤ 0 := by linarith only [hp]
  simp only [mul_one,zero_add,neg_zero,max_eq_right hpq.le,min_eq_left hpq.le,
    zero_sub,max_eq_right hb,max_eq_left ha,abs_of_nonneg ha,
    abs_zero,max_self,max_eq_right ha,sub_self,sub_zero] at h₁ h₂
  have u := neg_le_psi (E ![1,0,2*q]) 1
  have v := psi_le (E ![1,0,0]) 1
  rw [abs_one] at u v
  constructor <;> linarith only [h₁,h₂,u,v]

private lemma inner (h : Law p q c E) (hp : 0 < p) (hpq : p < q) :
    |E ![1,-2*p,0]| < 1 := by
  obtain ⟨h₁,h₂⟩ := h.center_bounds hp hpq
  have e := h (-2*p) 0 1
  have a : -(-2*p) - 2*p = 0 := by ring
  have b : -2*p ≤ 0 := by linarith only [hp]
  have lo : 0 < max (-2*p+2*q) (-(-2*p)) :=
    lt_of_lt_of_le (by linarith only [hp] : 0 < -(-2*p)) (le_max_right _ _)
  have hi : max (-2*p+2*q) (-(-2*p)) < 2*q := by
    exact max_lt (by linarith only [hp]) (by linarith only [hpq])
  rw [mul_one,mul_one,mul_one,max_eq_right hpq.le,min_eq_left hpq.le,
    a,abs_zero,max_eq_left b,max_self,max_eq_left lo.le,sub_zero] at e
  have hψ : |psi (E ![1,-2*p,0]) 1| < 1 := by
    rw [abs_lt]
    constructor <;> linarith only [e,lo,hi,h₁,h₂]
  rwa [psi_inner hψ] at hψ

theorem no_ordered (h : Law p q c E) (hs : Shallow E) (hp : 0 < p)
    (hpq : p < q) : False := by
  let z : Plane := ![1,-2*p,0]
  let U : Form Plane := LinearMap.proj 0
  have hg := (top_shallow q).sub (((Shallow.lin U).mul c).add hs)
  apply no_local hp hg
  have hu : ∀ᶠ x in 𝓝 z, |E x| < x 0 :=
    hs.cont.abs.continuousAt.eventually_lt (continuous_apply 0).continuousAt (h.inner hp hpq)
  have ht : ∀ᶠ x in 𝓝 z, |x 2| < -x 1 := by
    apply (continuous_apply 2).abs.continuousAt.eventually_lt (continuous_apply 1).neg.continuousAt
    change |(0 : ℝ)| < -(-2*p)
    rw [abs_zero]
    linarith only [hp]
  filter_upwards [hu,ht] with x hx hx'
  have hpos : 0 ≤ x 0 := (abs_nonneg _).trans hx.le
  have hle := mul_le_mul_of_nonneg_right hpq.le hpos
  have hmax : |x 2| ≤ max (x 1 + 2*(q*x 0)) (-x 1) := hx'.le.trans (le_max_right _ _)
  have hw : ![x 0,x 1,x 2] = x := by funext i; fin_cases i <;> rfl
  have he := h (x 1) (x 2) (x 0)
  rw [hw,psi_of_abs_le hx.le,max_eq_right hle,min_eq_left hle,max_eq_left hmax,
    ← mul_assoc 2 p (x 0)] at he
  change max (x 1 + 2*(q*x 0)) (-x 1) - (c*x 0 + E x) = _
  linarith only [he]

theorem same_positive (h : Law p q c E) (hs : Shallow E) (hp : 0 < p)
    (hq : 0 < q) : p = q := by
  rcases lt_trichotomy p q with hlt|he|hgt
  · exact (h.no_ordered hs hp hlt).elim
  · exact he
  · exact (h.reflect.no_ordered hs hq hgt).elim

end Law

namespace Frame
variable {m : Single} (f : Frame m)

lemma lawU : Law f.U.p f.U.q f.α (fun z => m.u.E (f.mapU z)) := f.oddU
lemma lawV : Law f.V.p f.V.q f.β (fun z => m.v.E (f.mapV z)) := f.oddV

lemma same_pos_U (hp : 0 < f.U.p) (hq : 0 < f.U.q) : f.U.p = f.U.q :=
  f.lawU.same_positive (m.u.E_shallow.comp f.mapU) hp hq

lemma same_pos_V (hp : 0 < f.V.p) (hq : 0 < f.V.q) : f.V.p = f.V.q :=
  f.lawV.same_positive (m.v.E_shallow.comp f.mapV) hp hq

end Frame
end MaxFive.DupAxis
end
end

/- DupAxisClassify -/
section
noncomputable section
namespace MaxFive.DupAxis

open ClipChart

namespace Axis

def Oriented (a : Axis) := 0 < a.q ∨ a.CoordRev
def Classified (a : Axis) := a.Strict ∨ a.Equal ∨ a.Coord ∨ a.CoordRev
def pole (a : Axis) := if a.q = 0 then a.p else a.q

lemma oriented (a : Axis) (h : a.p = 0 → a.q ≠ 0) :
    (a.scale (dir a.pole)).Oriented := by
  by_cases e : a.q = 0
  · right
    have hp : a.p ≠ 0 := fun hp => h hp e
    change 0 < a.p * dir a.pole ∧ a.q * dir a.pole = 0
    rw [pole,ite_eq_left e,e,zero_mul,mul_comm]
    exact ⟨dir_pos hp,rfl⟩
  · left
    change 0 < a.q * dir a.pole
    rw [pole,ite_eq_right e,mul_comm]
    exact dir_pos e

lemma classify {a : Axis} (ho : a.Oriented) (he : 0 < a.p → 0 < a.q → a.p = a.q) :
    a.Classified := by
  rcases ho with h|h
  · rcases lt_trichotomy a.p 0 with hp|hp|hp
    · exact .inl ⟨hp,h⟩
    · exact .inr (.inr (.inl ⟨hp,h⟩))
    · exact .inr (.inl ⟨hp,he hp h⟩)
  · exact .inr (.inr (.inr h))

lemma equal_reflect {a : Axis} (h : a.Equal) : a.reflect.Equal :=
  ⟨h.1.trans_eq h.2,h.2.symm⟩

lemma coord_reflect {a : Axis} (h : a.CoordRev) : a.reflect.Coord := ⟨h.2,h.1⟩

lemma coord_reflect_pos {a : Axis} (h : a.CoordRev) :
    (a.reflect.scale (dir 1)).Coord := by
  change a.q * dir 1 = 0 ∧ 0 < a.p * dir 1
  norm_num [dir,h.2,h.1]

lemma strict_reflect_neg {a : Axis} (h : a.Strict) :
    (a.reflect.scale (dir (-1))).Strict := by
  change a.q * dir (-1) < 0 ∧ 0 < a.p * dir (-1)
  norm_num [dir,h.2,h.1]

end Axis

namespace Frame
variable {m : Single} (f : Frame m)

lemma same_neg_U (hp : f.U.p < 0) (hq : f.U.q < 0) : f.U.p = f.U.q := by
  have h := (f.turn (-1) 1).same_pos_U
  change (0 < f.U.p * dir (-1)) → (0 < f.U.q * dir (-1)) →
    f.U.p * dir (-1) = f.U.q * dir (-1) at h
  norm_num [dir,hp,hq] at h
  exact h

lemma same_neg_V (hp : f.V.p < 0) (hq : f.V.q < 0) : f.V.p = f.V.q :=
  f.swap.same_neg_U hp hq

lemma no_parallel_U (hp : f.U.p = 0) : f.U.q ≠ 0 := by
  intro hq
  apply f.det
  rw [hp,hq,zero_mul,zero_mul,sub_self]

lemma no_parallel_V (hp : f.V.p = 0) : f.V.q ≠ 0 := f.swap.no_parallel_U hp

def orient := f.turn f.U.pole f.V.pole

lemma orient_U : f.orient.U.Classified :=
  Axis.classify (f.U.oriented f.no_parallel_U) f.orient.same_pos_U

lemma orient_V : f.orient.V.Classified :=
  Axis.classify (f.V.oriented f.no_parallel_V) f.orient.same_pos_V

def Normal := (f.U.Strict ∧ f.V.Strict) ∨ (f.U.Equal ∧ f.V.Strict) ∨
    (f.U.Coord ∧ f.V.Strict) ∨ (f.U.Equal ∧ f.V.Coord) ∨ (f.U.Coord ∧ f.V.CoordRev)

private lemma reverse_strict (hu : f.U.CoordRev) (hv : f.V.Strict) :
    ∃ (n : Single) (g : Frame n), g.Normal := by
  refine ⟨_, f.reflect.turn 1 (-1),.inr (.inr (.inl ?_))⟩
  exact ⟨Axis.coord_reflect_pos hu,Axis.strict_reflect_neg hv⟩

theorem normalize_pair (hu : f.U.Classified) (hv : f.V.Classified) :
    ∃ (n : Single) (g : Frame n), g.Normal := by
  rcases hu with u|u|u|u <;> rcases hv with v|v|v|v
  · exact ⟨_,f,.inl ⟨u,v⟩⟩
  · exact ⟨_,f.swap,.inr (.inl ⟨v,u⟩)⟩
  · exact ⟨_,f.swap,.inr (.inr (.inl ⟨v,u⟩))⟩
  · exact f.swap.reverse_strict v u
  · exact ⟨_,f,.inr (.inl ⟨u,v⟩)⟩
  · exfalso
    apply f.det
    rw [u.2,v.2,sub_self]
  · exact ⟨_,f,.inr (.inr (.inr (.inl ⟨u,v⟩)))⟩
  · exact ⟨_,f.reflect,.inr (.inr (.inr (.inl ⟨Axis.equal_reflect u,Axis.coord_reflect v⟩)))⟩
  · exact ⟨_,f,.inr (.inr (.inl ⟨u,v⟩))⟩
  · exact ⟨_,f.swap,.inr (.inr (.inr (.inl ⟨v,u⟩)))⟩
  · exfalso
    apply f.det
    rw [u.1,v.1,zero_mul,mul_zero,sub_self]
  · exact ⟨_,f,.inr (.inr (.inr (.inr ⟨u,v⟩)))⟩
  · exact f.reverse_strict u v
  · exact ⟨_,f.exchange,.inr (.inr (.inr (.inl ⟨Axis.equal_reflect v,Axis.coord_reflect u⟩)))⟩
  · exact ⟨_,f.swap,.inr (.inr (.inr (.inr ⟨v,u⟩)))⟩
  · exfalso
    apply f.det
    rw [u.2,v.2,mul_zero,zero_mul,sub_self]

end Frame

theorem classify {m : Single} (C : Chart m.oddData) (ha : C.α = 1) :
    ∃ (n : Single) (f : Frame n), (f.U.Strict ∧ f.V.Strict) ∨
      (f.U.Equal ∧ f.V.Strict) ∨ (f.U.Coord ∧ f.V.Strict) ∨
      (f.U.Equal ∧ f.V.Coord) ∨ (f.U.Coord ∧ f.V.CoordRev) := by
  obtain ⟨f,_⟩ := of_chart C ha
  exact f.orient.normalize_pair f.orient_U f.orient_V

end MaxFive.DupAxis
end
end

/- DupStrictGerm -/
section
noncomputable section
open Filter Finset
open scoped Topology

namespace MaxFive.DupStrict

abbrev Space := Fin 4 → ℝ

def W : Submodule ℝ Space :=
  LinearMap.ker (LinearMap.proj (0 : Fin 4) : Form Space) ⊓
    LinearMap.ker (LinearMap.proj (1 : Fin 4) : Form Space)

def center (s t : ℝ) : Space := ![0,0,s,t]
def dir (x y : ℝ) : Space := ![x,y,0,0]

lemma inW (s t : ℝ) : center s t ∈ W := ⟨rfl,rfl⟩

lemma choose_sector (D : Finset (Form Space)) (i j : Fin 4)
    (s t : ℝ) (h : |center s t i| < center s t j) :
    ∃ s₀ t₀ : ℝ, GeneralPoint W D (center s₀ t₀) ∧ |center s₀ t₀ i| < center s₀ t₀ j := by
  have c (k : Fin 4) : Continuous (fun x : Space => x k) := continuous_apply _
  have op : IsOpen {x : Space | |x i| < x j} := isOpen_lt (c i).abs (c j)
  obtain ⟨z,hz,hg⟩ := GeneralPoint.exists_in D (inW s t)
    (mem_nhdsWithin_of_mem_nhds (op.mem_nhds h))
  have h₀ : z 0 = 0 := hg.mem.1
  have h₁ : z 1 = 0 := hg.mem.2
  have e : center (z 2) (z 3) = z := by
    funext k
    fin_cases k
    · exact h₀.symm
    · exact h₁.symm
    · rfl
    · rfl
  exact ⟨_,_,e.symm ▸ hg,by rw [e]; exact hz⟩

lemma choose_S (D : Finset (Form Space)) :
    ∃ s t : ℝ, GeneralPoint W D (center s t) ∧ |t| < s :=
  choose_sector D 3 2 1 0 (by norm_num [center])

lemma choose_T (D : Finset (Form Space)) :
    ∃ s t : ℝ, GeneralPoint W D (center s t) ∧ |s| < t :=
  choose_sector D 2 3 0 1 (by norm_num [center])

structure Core (H : ℝ → ℝ → ℝ) : Prop where
  even : ∀ x y, H (-x) (-y) = H x y
  c₁ : Continuous (H 1)
  c₂ : Continuous (fun r => H r 1)

def Germ (F : Space → ℝ) (H : ℝ → ℝ → ℝ) (s t a b : ℝ) : Prop :=
  ∀ x y : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
    F ![r*x,r*y,s,t] = F (center s t) + r * (H x y + (a*x+b*y))

variable {F : Space → ℝ} {K : Space → ℝ} {P Q : Form Space}
variable {s t a b : ℝ} {H : ℝ → ℝ → ℝ}

lemma core_pull (g : JetCore F W K P) : Core (fun x y => K (dir x y)) := by
  have H (a b : Space) : Continuous (fun r : ℝ => K (a + r • b)) :=
    g.shallow.cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  refine ⟨fun x y => ?_,?_,?_⟩
  · have e : dir (-x) (-y) = -dir x y := by funext k;fin_cases k <;> simp [dir]
    rw [e,g.even]
  · convert H (dir 1 0) (dir 0 1) using 1
    funext r
    congr 1
    funext k
    fin_cases k <;> simp [dir]
  · convert H (dir 0 1) (dir 1 0) using 1
    funext r
    congr 1
    funext k
    fin_cases k <;> simp [dir]

lemma germ_pull (g : PairJet F (center s t) K P Q) :
    ∃ a b, Germ F (fun x y => K (dir x y)) s t a b := by
  let L := P + Q
  refine ⟨L (dir 1 0),L (dir 0 1),fun x y => ?_⟩
  have h : L (dir x y) = L (dir 1 0)*x + L (dir 0 1)*y := by
    have e : dir x y = x • dir 1 0 + y • dir 0 1 := by
      funext k; fin_cases k <;> simp [dir]
    rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  filter_upwards [g.pos (dir x y)] with r hr
  have e : (![r*x,r*y,s,t] : Space) = center s t + r • dir x y := by
    funext k; fin_cases k <;> simp [dir,center]
  rw [e,hr,← h]
  simp only [L,LinearMap.add_apply]
  ring

theorem germ_set (hF : Shallow F) :
    ∃ (H : ℝ → ℝ → ℝ) (D : Finset (Form Space)), Core H ∧
      ∀ s t, GeneralPoint W D (center s t) → ∃ a b, Germ F H s t a b := by
  obtain ⟨K,P,D,T,hc,hd⟩ := hF.pair_cover W
  refine ⟨_,D,core_pull hc,fun s t g => ?_⟩
  obtain ⟨Q,_,hQ⟩ := hd _ g
  exact germ_pull hQ

theorem initial_x {H₀ : ℝ} (g : Germ F H s t a b) (hc : Core H) (z : ℝ)
    (hv : F (center s t) = 0)
    (hx : ∀ x : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, F ![r*x,0,s,t] = r*(z*x-H₀*|x|)) :
    H 1 0 = -H₀ ∧ a = z := by
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  obtain ⟨r,hr,hp,hn,h₁,h₂⟩ := (hr.and ((g 1 0).and
    ((g (-1) 0).and ((hx 1).and (hx (-1)))))).exists
  have ev : H (-1) 0 = H 1 0 := by simpa using hc.even 1 0
  simp only [hv,mul_zero,add_zero,zero_add,h₁,h₂,ev] at hp hn
  have p := mul_left_cancel₀ hr.ne' hp
  have n := mul_left_cancel₀ hr.ne' hn
  norm_num at p n
  constructor <;> linarith only [p,n]

theorem initial_y {H₀ : ℝ} (g : Germ F H s t a b) (hc : Core H) (z : ℝ)
    (hv : F (center s t) = 0)
    (hx : ∀ y : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, F ![0,r*y,s,t] = r*(z*y-H₀*|y|)) :
    H 0 1 = -H₀ ∧ b = z := by
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  obtain ⟨r,hr,hp,hn,h₁,h₂⟩ := (hr.and ((g 0 1).and
    ((g 0 (-1)).and ((hx 1).and (hx (-1)))))).exists
  have ev : H 0 (-1) = H 0 1 := by simpa using hc.even 0 1
  simp only [hv,mul_zero,zero_add,h₁,h₂,ev] at hp hn
  have p := mul_left_cancel₀ hr.ne' hp
  have n := mul_left_cancel₀ hr.ne' hn
  norm_num at p n
  constructor <;> linarith only [p,n]

end MaxFive.DupStrict
end
end

/- RidgesAux -/
section
noncomputable section
open Finset Filter
open scoped Topology

namespace MaxFive.Shallow

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f g : V → ℝ} {U : Set V}

/-- A linear form is determined by its values on any neighborhood. -/
theorem linear_eq_of_local {p q : Form V} {z : V}
    (h : ∀ᶠ x in 𝓝 z, p x = q x) : p = q := by
  ext v
  have hc : Continuous (fun t : ℝ => z + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => z + t • v) (𝓝[>] 0) (𝓝 z) := by
    simpa [ContinuousWithinAt] using (hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, he⟩ := (hp.and (ht.eventually h)).exists
  simp only [map_add, map_smul, smul_eq_mul, h.self_of_nhds] at he
  exact mul_left_cancel₀ ht.ne' (add_left_cancel he)

variable [FiniteDimensional ℝ V]

/-- A single possible fold and a zero patch on its negative side determine
the whole function up to the coefficient of one positive part. -/
theorem hinge_of_local (hf : Shallow f) (q : Form V)
    (h : ∀ l : Form V, l ≠ 0 → LinearMap.ker l ≠ LinearMap.ker q →
      ∃ z : V, l z = 0 ∧ ∃ p : Form V, ∀ᶠ y in 𝓝 z, f y = p y)
    {z : V} (hz : q z < 0) (hzero : ∀ᶠ y in 𝓝 z, f y = 0) :
    ∃ a : ℝ, ∀ x, f x = a * rel (q x) := by
  obtain ⟨p, a, hp⟩ := hf.ridges {q} fun l hl hT => h l hl (hT q (mem_singleton_self q))
  simp only [sum_singleton] at hp
  have hlin : p = a q • q := by
    apply linear_eq_of_local (z := z)
    filter_upwards [hzero, q.continuous_of_finiteDimensional.continuousAt.eventually
      (eventually_lt_nhds hz)] with x hx hq
    rw [hp, abs_of_neg hq] at hx
    rw [LinearMap.smul_apply, smul_eq_mul]
    linarith
  refine ⟨2 * a q, fun x => ?_⟩
  rw [hp, hlin, LinearMap.smul_apply, smul_eq_mul, rel_abs]
  ring

theorem hinge_of_open (hf : Shallow f) (q : Form V) (ho : IsOpen U)
    (hz : ∀ z ∈ U, f z = 0)
    (hmeet : ∀ l : Form V, l ≠ 0 → LinearMap.ker l ≠ LinearMap.ker q →
      ∃ z ∈ U, l z = 0) (hw : ∃ z ∈ U, q z < 0) :
    ∃ a : ℝ, ∀ x, f x = a * rel (q x) := by
  obtain ⟨z, hu, hq⟩ := hw
  refine hf.hinge_of_local q ?_ hq ((ho.eventually_mem hu).mono hz)
  intro l hl hne
  obtain ⟨x, hx, hxl⟩ := hmeet l hl hne
  exact ⟨x, hxl, 0, (ho.eventually_mem hx).mono hz⟩

theorem hinge_of_halfspace (hf : Shallow f) (q : Form V) (hq : q ≠ 0)
    (hz : ∀ x, q x < 0 → f x = 0) : ∃ a : ℝ, ∀ x, f x = a * rel (q x) := by
  have ho : IsOpen {x : V | q x < 0} :=
    isOpen_lt q.continuous_of_finiteDimensional continuous_const
  refine hf.hinge_of_open q ho hz ?_ ?_
  · intro l hl hne
    obtain ⟨x, hx, hqx⟩ := exists_ker_witness hl hq hne
    rcases lt_or_gt_of_ne hqx with hn | hp
    · exact ⟨x, hn, hx⟩
    · exact ⟨-x, show q (-x) < 0 by simpa using hp, by simp [hx]⟩
  · have hw : ∃ x : V, q x ≠ 0 := by
      by_contra! h
      exact hq (LinearMap.ext h)
    obtain ⟨x, hx⟩ := hw
    rcases lt_or_gt_of_ne hx with hn | hp
    · exact ⟨x, hn, hn⟩
    · have hneg : q (-x) < 0 := by simpa using hp
      exact ⟨-x, hneg, hneg⟩

theorem eq_add_hinge_of_halfspace (hf : Shallow f) (hg : Shallow g) (q : Form V)
    (hq : q ≠ 0) (hz : ∀ x, q x < 0 → f x = g x) :
    ∃ a : ℝ, ∀ x, f x = g x + a * rel (q x) := by
  obtain ⟨a, ha⟩ := (hf.sub hg).hinge_of_halfspace q hq (fun x hx => sub_eq_zero.mpr (hz x hx))
  exact ⟨a, fun x => by linarith only [ha x]⟩

/-- Two distinct halfspace boundaries cannot both support the same nonzero hinge. -/
theorem zero_of_two_halfspaces (hf : Shallow f) {p q : Form V} (hp : p ≠ 0) (hq : q ≠ 0)
    (hne : LinearMap.ker p ≠ LinearMap.ker q)
    (hz : ∀ x, p x < 0 ∨ q x < 0 → f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨a, ha⟩ := hf.hinge_of_halfspace p hp (fun x hx => hz x (Or.inl hx))
  obtain ⟨b, hb⟩ := hf.hinge_of_halfspace q hq (fun x hx => hz x (Or.inr hx))
  obtain ⟨x, hx, hqx⟩ := exists_ker_witness hp hq hne
  have hw : ∃ y : V, p y = 0 ∧ 0 < q y := by
    rcases lt_or_gt_of_ne hqx with hn | ht
    · exact ⟨-x, by simp [hx], by simpa using hn⟩
    · exact ⟨x, hx, ht⟩
  obtain ⟨y, hy, hyq⟩ := hw
  have he := (hb y).symm.trans (ha y)
  rw [hy, rel_of_nonneg hyq.le, rel_of_nonpos le_rfl, mul_zero] at he
  have hb0 := (mul_eq_zero.mp he).resolve_right hyq.ne'
  simp [hb, hb0]

/-- If every hyperplane transverse to a given direction has a locally linear
point, all remaining folds are parallel to that direction. -/
theorem affine_along_of_local (hf : Shallow f) (v : V)
    (h : ∀ l : Form V, l v ≠ 0 → ∃ z : V, l z = 0 ∧
      ∃ p : Form V, ∀ᶠ y in 𝓝 z, f y = p y) :
    ∀ x : V, ∀ t : ℝ, f (x + t • v) = f x + t * f v := by
  obtain ⟨S, p, a, hp, _, _, _, hs⟩ := hf.intrinsic_ridges
  have hv : ∀ l ∈ S, l v = 0 := by
    intro l hl
    by_contra he
    obtain ⟨z, hz, q, hq⟩ := h l he
    exact hs l hl z hz q 0 (by simpa using hq)
  have hfv : f v = p v := by
    rw [hp, Finset.sum_eq_zero (fun l hl => by simp [hv l hl]), add_zero]
  intro x t
  have hsum : (∑ l ∈ S, a l * |l (x + t • v)|) = ∑ l ∈ S, a l * |l x| := by
    exact Finset.sum_congr rfl (fun l hl => by simp [hv l hl])
  rw [hfv, hp (x + t • v), hsum, hp x, map_add, map_smul, smul_eq_mul]
  ring

/-- Local linearity along one entire line gives the slope on all parallel lines. -/
theorem affine_along_of_line (hf : Shallow f) (z v : V)
    (h : ∀ t : ℝ, ∃ p : Form V, ∀ᶠ y in 𝓝 (z + t • v), f y = p y) :
    ∀ x : V, ∀ t : ℝ, f (x + t • v) = f x + t * f v := by
  apply hf.affine_along_of_local v
  intro l hl
  refine ⟨z + (-l z / l v) • v, ?_, h _⟩
  rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hl, add_neg_cancel]

theorem invariant_of_open_line (hf : Shallow f) (z v : V) (ho : IsOpen U)
    (hz : ∀ x ∈ U, f x = 0) (hu : ∀ t : ℝ, z + t • v ∈ U) :
    ∀ x : V, ∀ t : ℝ, f (x + t • v) = f x := by
  have he := hf.affine_along_of_line z v fun t =>
    ⟨0, (ho.eventually_mem (hu t)).mono hz⟩
  have h₀ : f z = 0 := by simpa using hz _ (hu 0)
  have h₁ := hz _ (hu 1)
  rw [he, h₀, zero_add, one_mul] at h₁
  simpa [h₁] using he

theorem affine_of_open_line (hf : Shallow f) (z v : V) (p : Form V)
    (ho : IsOpen U) (hz : ∀ x ∈ U, f x = p x) (hu : ∀ t : ℝ, z + t • v ∈ U) :
    ∀ x : V, ∀ t : ℝ, f (x + t • v) = f x + t * p v := by
  intro x t
  have he := (hf.sub (lin p)).invariant_of_open_line z v ho
    (fun y hy => sub_eq_zero.mpr (hz y hy)) hu x t
  simp only [map_add, map_smul, smul_eq_mul] at he
  linarith

end MaxFive.Shallow
end
end

/- DupStrict -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.DupStrict

abbrev Plane := Fin 3 → ℝ

abbrev Fits (A B α : ℝ) (E : Plane → ℝ) : Prop :=
  ∀ s t u : ℝ, max (max (s + 2 * max (-A*u) (B*u)) (-s)) |t| -
    max (max (-s - 2 * min (-A*u) (B*u)) s) |t| = α*u + psi (E ![u,s,t]) u

def ans (A B α s t u : ℝ) :=
  max |s+2*B*u| |t| - max |s-2*A*u| |t| - α*|u|

def residual (A B α : ℝ) (E : Plane → ℝ) (x : Plane) :=
  E x - ans A B α (x 1) (x 2) (x 0)

variable {A B α : ℝ} {E : Plane → ℝ}

theorem max_abs_shallow {V : Type} [AddCommGroup V] [Module ℝ V] (l m : Form V) :
    Shallow (fun x => max |l x| |m x|) := by
  convert ((Shallow.ridge (l+m)).add (Shallow.ridge (l-m))).mul (1/2) using 1
  funext x
  rw [LinearMap.add_apply,LinearMap.sub_apply,← half_abs_add_sub]
  ring

theorem residual_shallow (hE : Shallow E) (A B α : ℝ) :
    Shallow (residual A B α E) := by
  let p : Fin 3 → Form Plane := fun i => LinearMap.proj i
  exact hE.sub (((max_abs_shallow (p 1 + (2*B) • p 0) (p 2)).sub
    (max_abs_shallow (p 1 - (2*A) • p 0) (p 2))).sub ((Shallow.ridge (p 0)).mul α))

theorem fits_pos (hA : 0 < A) (hB : 0 < B) (h : Fits A B α E)
    (s t : ℝ) {u : ℝ} (hu : 0 < u) :
    max (max (s+2*B*u) (-s)) |t| - max (max (-s+2*A*u) s) |t| =
      α*u + psi (E ![u,s,t]) u := by
  have le : -A*u ≤ B*u := (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hA.le) hu.le).trans (mul_nonneg hB.le hu.le)
  have e := h s t u
  rw [max_eq_right le,min_eq_left le] at e
  simpa only [neg_mul,mul_neg,sub_neg_eq_add,mul_assoc] using e

theorem levels (hA : 0 < A) (hB : 0 < B) (h : Fits A B α E) :
    2*B = α + psi (E ![1,2*A,0]) 1 ∧ -2*A = α + psi (E ![1,-2*B,0]) 1 := by
  have hp := fits_pos hA hB h (2*A) 0 (show (0:ℝ)<1 by norm_num)
  have hn := fits_pos hA hB h (-2*B) 0 (show (0:ℝ)<1 by norm_num)
  simp only [mul_one,abs_zero] at hp hn
  rw [max_eq_left (by linarith : -(2*A) ≤ 2*A+2*B),
      max_eq_right (by linarith : -(2*A)+2*A ≤ 2*A),
      max_eq_left (by linarith : (0:ℝ) ≤ 2*A+2*B),
      max_eq_left (by linarith : (0:ℝ) ≤ 2*A)] at hp
  rw [max_eq_right (by linarith : -2*B + 2*B ≤ -(-2*B)),
      max_eq_left (by linarith : -2*B ≤ -(-2*B)+2*A),
      max_eq_left (by linarith : (0:ℝ) ≤ -(-2*B)),
      max_eq_left (by linarith : (0:ℝ) ≤ -(-2*B)+2*A)] at hn
  constructor <;> linarith only [hp,hn]

theorem bounds (hA : 0 < A) (hB : 0 < B) (h : Fits A B α E) :
    α-1 ≤ -2*A ∧ 2*B ≤ α+1 ∧ |α| < 1 := by
  obtain ⟨hp,hn⟩ := levels hA hB h
  have ub := psi_le (E ![1,2*A,0]) 1
  have lb := neg_le_psi (E ![1,-2*B,0]) 1
  rw [abs_one] at ub lb
  rw [abs_lt]
  exact ⟨by linarith only [hn,lb],by linarith only [hp,ub],
    by linarith only [hp,ub,hB],by linarith only [hn,lb,hA]⟩

def band (A B : ℝ) : Set Plane := {x | 0 < x 0 ∧ -B * x 0 < x 1 ∧ x 1 < A * x 0}

theorem band_open (A B : ℝ) : IsOpen (band A B) := by
  have c (i : Fin 3) : Continuous (fun x : Plane => x i) := continuous_apply _
  have d (r : ℝ) : Continuous (fun _ : Plane => r) := continuous_const
  exact (isOpen_lt (d 0) (c 0)).inter
    ((isOpen_lt ((d (-B)).mul (c 0)) (c 1)).inter
      (isOpen_lt (c 1) ((d A).mul (c 0))))

theorem band_eq (hA : 0 < A) (hB : 0 < B) (h : Fits A B α E) (x : Plane)
    (hx : x ∈ band A B) : residual A B α E x = 0 := by
  obtain ⟨hu,hl,hr⟩ := hx
  obtain ⟨lower,upper,_⟩ := bounds hA hB h
  have hAu := mul_pos hA hu
  have hBu := mul_pos hB hu
  have hpos : 0 < x 1+2*B*x 0 := by linarith only [hl,hBu]
  have hneg : x 1-2*A*x 0 < 0 := by linarith only [hr,hAu]
  have eq := fits_pos hA hB h (x 1) (x 2) hu
  have mx : ![x 0,x 1,x 2] = x := by funext i; fin_cases i <;> rfl
  rw [mx,max_eq_left (by linarith only [hl] : -x 1 ≤ x 1+2*B*x 0),
    max_eq_left (by linarith only [hr] : x 1 ≤ -x 1+2*A*x 0)] at eq
  have h₁ := mul_le_mul_of_nonneg_right lower hu.le
  have h₂ := mul_le_mul_of_nonneg_right upper hu.le
  have inn : |psi (E x) (x 0)| < x 0 := by
    have l₁ := le_max_left (x 1 + 2*B*x 0) |x 2|
    have l₂ := le_max_right (x 1 + 2*B*x 0) |x 2|
    have r₁ := le_max_left (-x 1 + 2*A*x 0) |x 2|
    have r₂ := le_max_right (-x 1 + 2*A*x 0) |x 2|
    rw [abs_lt]
    constructor
    · rcases le_total |x 2| (-x 1+2*A*x 0) with e|e
      · linarith only [h₁,hl,eq,l₁,max_eq_left e]
      · linarith only [h₁,hAu,eq,l₂,max_eq_right e]
    · rcases le_total |x 2| (x 1+2*B*x 0) with e|e
      · linarith only [h₂,hr,eq,r₁,max_eq_left e]
      · linarith only [h₂,hBu,eq,r₂,max_eq_right e]
  rw [psi_inner inn] at eq
  rw [residual,ans,abs_of_pos hpos,abs_of_neg hneg,abs_of_pos hu,
    show -(x 1-2*A*x 0) = -x 1+2*A*x 0 by ring]
  linarith only [eq]

theorem third_invariant {H : Plane → ℝ} (hA : 0 < A) (hB : 0 < B)
    (hH : Shallow H) (hz : ∀ x ∈ band A B, H x = 0) (s t u r : ℝ) :
    H ![u,s,r] = H ![u,s,t] := by
  let z : Plane := ![1,0,0]
  let v : Plane := ![0,0,1]
  have line (c : ℝ) : z + c • v ∈ band A B := by
    simp [band,z,v,hA,hB]
  have h := hH.invariant_of_open_line z v (band_open A B) hz line ![u,s,t] (r-t)
  have e : (![u,s,t] : Plane) + (r-t) • v = ![u,s,r] := by
    funext i
    fin_cases i <;> simp [v]
  rwa [e] at h

theorem from_positive_axis {H : Plane → ℝ} (hH : Shallow H) (he : ∀ x, H (-x) = H x)
    (hp : ∀ s t u : ℝ, 0 < u → H ![u,s,t] = 0) (s t u : ℝ) : H ![u,s,t] = 0 := by
  rcases lt_trichotomy u 0 with hn|h₀|hu
  · have e : -(![u,s,t] : Plane) = ![-u,-s,-t] := by funext i; fin_cases i <;> rfl
    rw [← he,e]
    exact hp _ _ _ (neg_pos.mpr hn)
  · subst u
    let x : Plane := ![0,s,t]
    let v : Plane := ![1,0,0]
    have c : Continuous (fun r : ℝ => H (x + r • v)) :=
      hH.cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    have ht : Tendsto (fun r : ℝ => H (x + r • v)) (𝓝[>] 0) (𝓝 (H x)) := by
      simpa using (c.tendsto (0 : ℝ)).mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    have ha : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
    have hh : (fun r : ℝ => H (x + r • v)) =ᶠ[𝓝[>] 0] fun _ => (0 : ℝ) := by
      filter_upwards [ha] with r hr
      have e : x + r • v = ![r,s,t] := by funext i; fin_cases i <;> simp [x,v]
      rw [e,hp _ _ _ hr]
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hh.symm)
  · exact hp _ _ _ hu

theorem axis_eq_pos (hA : 0 < A) (hB : 0 < B) (hE : Shallow E)
    (h : Fits A B α E) (s t u : ℝ) (hu : 0 < u) :
    residual A B α E ![u,s,t] = 0 := by
  let r := |s| + 2*A*u + 2*B*u
  rw [← third_invariant hA hB (residual_shallow hE A B α) (band_eq hA hB h) s t u r]
  have h₁ : s + 2*B*u ≤ r := by unfold r; linarith only [le_abs_self s,mul_pos hA hu]
  have h₂ : -s ≤ r := by
    unfold r
    linarith only [neg_le_abs s,mul_pos hA hu,mul_pos hB hu]
  have h₃ : -s+2*A*u ≤ r := by unfold r; linarith only [neg_le_abs s,mul_pos hB hu]
  have h₄ : s ≤ r := by
    unfold r
    linarith only [le_abs_self s,mul_pos hA hu,mul_pos hB hu]
  have h₅ : |s+2*B*u| ≤ r :=
    abs_le.mpr ⟨by linarith only [h₂,mul_pos hB hu],h₁⟩
  have h₆ : |s-2*A*u| ≤ r :=
    abs_le.mpr ⟨by linarith only [h₃],by linarith only [h₄,mul_pos hA hu]⟩
  have hr : 0 ≤ r := (abs_nonneg _).trans h₅
  have e := fits_pos hA hB h s r hu
  rw [abs_of_nonneg hr,max_eq_right (max_le h₁ h₂),max_eq_right (max_le h₃ h₄)] at e
  have hi : |psi (E ![u,s,r]) u| < u := by
    rw [show psi (E ![u,s,r]) u = -(α*u) by linarith only [e],abs_neg,abs_mul,abs_of_pos hu]
    simpa using mul_lt_mul_of_pos_right (bounds hA hB h).2.2 hu
  rw [psi_inner hi] at e
  change E ![u,s,r] - ans A B α s r u = 0
  rw [ans,abs_of_nonneg hr,abs_of_pos hu,max_eq_right h₅,max_eq_right h₆]
  linarith only [e]

theorem axis_eq (hA : 0 < A) (hB : 0 < B) (hE : Shallow E) (he : ∀ x, E (-x) = E x)
    (h : Fits A B α E) (s t u : ℝ) : E ![u,s,t] = ans A B α s t u := by
  have ev (x : Plane) : residual A B α E (-x) = residual A B α E x := by
    simp only [residual,he,ans,Pi.neg_apply,mul_neg,abs_neg]
    rw [show -x 1 + -(2*B*x 0) = -(x 1+2*B*x 0) by ring,
      show -x 1 - -(2*A*x 0) = -(x 1-2*A*x 0) by ring,abs_neg,abs_neg]
  exact sub_eq_zero.mp
    (from_positive_axis (residual_shallow hE A B α) ev (axis_eq_pos hA hB hE h) s t u)

theorem formula (hA : 0 < A) (hB : 0 < B) (hE : Shallow E) (he : ∀ x, E (-x) = E x)
    (h : Fits A B α E) : A+B=1 ∧ α=B-A ∧ ∀ s t u : ℝ,
      E ![u,s,t] = max |s+2*B*u| |t| - max |s-2*A*u| |t| - α*|u| := by
  obtain ⟨hp,hn⟩ := levels hA hB h
  have h₁ := axis_eq hA hB hE he h (2*A) 0 1
  have h₂ := axis_eq hA hB hE he h (-2*B) 0 1
  have hm (r : ℝ) : max |r| 0 = |r| := max_eq_left (abs_nonneg r)
  simp only [ans,mul_one,abs_zero,hm,abs_one] at h₁ h₂
  rw [sub_self,abs_zero,abs_of_pos (by linarith only [hA,hB] : 0<2*A+2*B)] at h₁
  rw [show -2*B+2*B=0 by ring,abs_zero,
    abs_of_neg (by linarith only [hA,hB] : -2*B-2*A<0)] at h₂
  obtain ⟨hl,hr,_⟩ := bounds hA hB h
  have up : 2*B=α+1 := by
    by_contra ne
    have inn : |psi (E ![1,2*A,0]) 1| < 1 := by
      rw [abs_lt]; constructor <;> linarith only [hp,hl,lt_of_le_of_ne hr ne,hA,hB]
    rw [psi_inner inn] at hp
    linarith only [hp,h₁,hA]
  have dn : α-1= -2*A := by
    by_contra ne
    have inn : |psi (E ![1,-2*B,0]) 1| < 1 := by
      rw [abs_lt]; constructor <;> linarith only [hn,hr,lt_of_le_of_ne hl ne,hA,hB]
    rw [psi_inner inn] at hn
    linarith only [hn,h₂,hB]
  exact ⟨by linarith only [up,dn],by linarith only [up,dn],axis_eq hA hB hE he h⟩

end MaxFive.DupStrict
end
end

/- DupStrictFrame -/
section
noncomputable section

namespace MaxFive.DupAxis.Frame

variable {m : Single} (f : Frame m)

theorem strict_formulaU (hu : f.U.Strict) :
    f.U.q - f.U.p = 1 ∧ f.α = f.U.q + f.U.p ∧ ∀ s t u : ℝ,
      m.u.E (f.x s t u 0) = max |s+2*f.U.q*u| |t| - max |s+2*f.U.p*u| |t| - f.α*|u| := by
  have h : DupStrict.Fits (-f.U.p) f.U.q f.α (fun z => m.u.E (f.mapU z)) := by
    intro s t u
    simp only [neg_neg,f.mapU_apply]
    exact f.oddU s t u
  obtain ⟨hs,hα,he⟩ := DupStrict.formula (neg_pos.mpr hu.1) hu.2
    (m.u.E_shallow.comp f.mapU) (fun z => by rw [map_neg,m.u.E_even]) h
  refine ⟨by linarith only [hs],by linarith only [hα],fun s t u => ?_⟩
  simpa only [f.mapU_apply,mul_neg,neg_mul,sub_neg_eq_add] using he s t u

theorem strict_formulaV (hv : f.V.Strict) :
    f.V.q - f.V.p = 1 ∧ f.β = f.V.q + f.V.p ∧ ∀ s t v : ℝ,
      m.v.E (f.x s t 0 v) = max |s+2*f.V.q*v| |t| - max |s+2*f.V.p*v| |t| - f.β*|v| := by
  have h : DupStrict.Fits (-f.V.p) f.V.q f.β (fun z => m.v.E (f.mapV z)) := by
    intro s t v
    simp only [neg_neg,f.mapV_apply]
    exact f.oddV s t v
  obtain ⟨hs,hβ,he⟩ := DupStrict.formula (neg_pos.mpr hv.1) hv.2
    (m.v.E_shallow.comp f.mapV) (fun z => by rw [map_neg,m.v.E_even]) h
  refine ⟨by linarith only [hs],by linarith only [hβ],fun s t v => ?_⟩
  simpa only [f.mapV_apply,mul_neg,neg_mul,sub_neg_eq_add] using he s t v

theorem strict_boundsU (hu : f.U.Strict) : |f.α| < 1 ∧ |f.U.p| < 1 ∧ f.U.q < 1 := by
  obtain ⟨hs,hα,_⟩ := f.strict_formulaU hu
  rw [abs_lt,abs_lt]
  exact ⟨⟨by linarith only [hs,hα,hu.2],by linarith only [hs,hα,hu.1]⟩,
    ⟨by linarith only [hs,hu.2],by linarith only [hu.1]⟩,by linarith only [hs,hu.1]⟩

theorem strict_boundsV (hv : f.V.Strict) : |f.β| < 1 ∧ |f.V.p| < 1 ∧ f.V.q < 1 := by
  obtain ⟨hs,hβ,_⟩ := f.strict_formulaV hv
  rw [abs_lt,abs_lt]
  exact ⟨⟨by linarith only [hs,hβ,hv.2],by linarith only [hs,hβ,hv.1]⟩,
    ⟨by linarith only [hs,hv.2],by linarith only [hv.1]⟩,by linarith only [hs,hv.1]⟩

theorem strict_ne (hu : f.U.Strict) (hv : f.V.Strict) : f.α ≠ f.β := by
  obtain ⟨su,hα,_⟩ := f.strict_formulaU hu
  obtain ⟨sv,hβ,_⟩ := f.strict_formulaV hv
  intro h
  have a : f.U.p = f.V.p := by linarith only [su,sv,hα,hβ,h]
  have b : f.U.q = f.V.q := by linarith only [su,sv,hα,hβ,h]
  exact f.det (by rw [a,b,mul_comm,sub_self])

end MaxFive.DupAxis.Frame
end
end

/- DupStrictPeak -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.DupStrict

def Regime (s t z : ℝ) := (|t| < s ∧ z = 1) ∨ (|s| < t ∧ z = 0)

variable {s t z : ℝ}

lemma close_scalar (a d : ℝ) :
    Tendsto (fun r : ℝ => a + d*r) (𝓝[>] 0) (𝓝 a) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := d)).mul hr)

lemma reg_max_abs (g : Regime s t z) (d : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, max |s+d*r| |t| = max |s| |t| + z*d*r := by
  rcases g with ⟨h,rfl⟩|⟨h,rfl⟩
  · have hs : 0 < s := (abs_nonneg t).trans_lt h
    filter_upwards [(close_scalar s d).eventually_const_lt h] with r hr
    rw [abs_of_pos ((abs_nonneg _).trans_lt hr),abs_of_pos hs,
      max_eq_left hr.le,max_eq_left h.le,one_mul]
  · have ht : 0 < t := (abs_nonneg s).trans_lt h
    filter_upwards [(close_scalar s d).abs.eventually_lt_const h] with r hr
    rw [abs_of_pos ht,max_eq_right hr.le,max_eq_right h.le,zero_mul,zero_mul,add_zero]

lemma reg_E (g : Regime s t z) (a b α x : ℝ) (h : b-a=1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      max |s+2*b*(r*x)| |t| - max |s+2*a*(r*x)| |t| - α*|r*x| =
        r*(2*z*x - α*|x|) := by
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  filter_upwards [hr,reg_max_abs g (2*b*x),reg_max_abs g (2*a*x)] with r h₀ hu hv
  rw [show 2*b*(r*x)=2*b*x*r by ring,show 2*a*(r*x)=2*a*x*r by ring,
    hu,hv,abs_mul,abs_of_pos h₀]
  linear_combination 2*z*x*r*h

lemma reg_peak (g : Regime s t z) (a : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, max (max (s+a*r) (-s)) |t| = max |s| |t| + r*(z*a) ∧
      max (max (-s+a*r) s) |t| = max |s| |t| := by
  rcases g with ⟨h,rfl⟩|⟨h,rfl⟩
  · have hs : 0 < s := (abs_nonneg t).trans_lt h
    have h₀ : -s < s := by linarith only [hs]
    filter_upwards [(close_scalar s a).eventually_const_lt h,
      (close_scalar (-s) a).eventually_lt_const h₀] with r hr hn
    rw [max_eq_left (by linarith only [hs,hr,abs_nonneg t] : -s ≤ s+a*r),
      max_eq_left hr.le,abs_of_pos hs,max_eq_left h.le,max_eq_right hn.le,
      max_eq_left h.le,one_mul,mul_comm r a]
    exact ⟨rfl,rfl⟩
  · obtain ⟨h₀,h₁⟩ := abs_lt.mp h
    have ht : 0 < t := (abs_nonneg s).trans_lt h
    have h₂ : -s < t := by linarith only [h₀]
    filter_upwards [(close_scalar s a).eventually_lt_const h₁,
      (close_scalar (-s) a).eventually_lt_const h₂] with r hr hn
    rw [abs_of_pos ht,max_eq_right (max_le hr.le h₂.le),max_eq_right h.le,
      max_eq_right (max_le hn.le h₁.le),zero_mul,mul_zero,add_zero]
    exact ⟨rfl,rfl⟩

end MaxFive.DupStrict

namespace MaxFive.DupAxis.Frame

open DupStrict

variable {m : Single} (f : Frame m) {s t z : ℝ}

lemma strict_max (hu : f.U.Strict) (hv : f.V.Strict) (x y : ℝ) :
    2*max (f.U.p*x + f.V.p*y) (f.U.q*x + f.V.q*y) = f.α*x+f.β*y+|x+y| := by
  obtain ⟨su,au,_⟩ := f.strict_formulaU hu
  obtain ⟨sv,av,_⟩ := f.strict_formulaV hv
  have dif : f.U.q*x + f.V.q*y - (f.U.p*x + f.V.p*y) = x+y := by
    linear_combination x*su + y*sv
  rw [au,av]
  rcases le_total 0 (x+y) with h|h
  · rw [abs_of_nonneg h,max_eq_right (by linarith only [dif,h])]
    linarith only [dif]
  · rw [abs_of_nonpos h,max_eq_left (by linarith only [dif,h])]
    linarith only [dif]

lemma strict_peak (hu : f.U.Strict) (hv : f.V.Strict) (g : Regime s t z) (x y : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      peak5 (f.x s t (r*x) (r*y)) =
        max |s| |t| + r*(z*(f.α*x+f.β*y+|x+y|)) ∧
      peak5 (-(f.x s t (r*x) (r*y))) = max |s| |t| := by
  let a := f.U.p*x + f.V.p*y
  let b := f.U.q*x + f.V.q*y
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  filter_upwards [hr,reg_peak g (2*max a b),reg_peak g (-(2*min a b))] with r h₀ h₁ h₂
  have e : f.U.p*(r*x)+f.V.p*(r*y) = r*a := by unfold a;ring
  have d : f.U.q*(r*x)+f.V.q*(r*y) = r*b := by unfold b;ring
  rw [f.peak,f.peak_neg,e,d,← mul_max_of_nonneg _ _ h₀.le,
    ← mul_min_of_nonneg _ _ h₀.le,show 2*(r*max a b)=2*max a b*r by ring,
    show -s-2*(r*min a b) = -s+ -(2*min a b)*r by ring,← f.strict_max hu hv]
  exact ⟨h₁.1,h₂.2⟩

lemma base_peak (s t : ℝ) : peak5 (f.x s t 0 0) = max |s| |t| := by
  simp only [f.peak,mul_zero,add_zero,max_self,← abs_eq_max_neg]

end MaxFive.DupAxis.Frame
end
end

/- DupStrictRegion -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.DupStrict

structure Region (α β σ τ c d a b z : ℝ) (U V H : ℝ → ℝ → ℝ) : Prop where
  odd : ∀ x y : ℝ,
    α*x + β*y + psi (U x y + (2*z*x+c*y)) x + psi (V x y + (2*z*y+d*x)) y =
      z*(α*x + β*y + |x+y|)
  full : ∀ x y : ℝ,
    H x y + (a*x+b*y) + σ*rel (U x y + (2*z*x+c*y+σ*x)) +
      τ*rel (V x y + (2*z*y+d*x+τ*y)) =
        z*(α*x + β*y + |x+y|)

lemma rel_multi {r : ℝ} (hr : 0 < r) (x : ℝ) : rel (r*x) = r*rel x := by
  rw [rel_abs,rel_abs,abs_mul,abs_of_pos hr];ring

lemma Region.even {α β σ τ c d a b z : ℝ} {U V H : ℝ → ℝ → ℝ}
    (h : Region α β σ τ c d a b z U V H) (hU : Core U) (hV : Core V) (hH : Core H)
    (x y : ℝ) :
    2 * H x y + σ * (U x y + max |U x y| |2*z*x+c*y+σ*x|) +
      τ * (V x y + max |V x y| |2*z*y+d*x+τ*y|) = 2*z*|x+y| := by
  have e := h.full (-x) (-y)
  rw [hU.even,hV.even,hH.even,← neg_add,abs_neg,
    show U x y + (2*z*(-x)+c*(-y)+σ*(-x)) = U x y - (2*z*x+c*y+σ*x) by ring,
    show V x y + (2*z*(-y)+d*(-x)+τ*(-y)) = V x y - (2*z*y+d*x+τ*y) by ring] at e
  rw [← rel_even,← rel_even]
  linear_combination h.full x y + e

lemma Region.reverse {α β σ τ c d a b z : ℝ} {U V H : ℝ → ℝ → ℝ}
    (h : Region α β σ τ c d a b z U V H) (hU : Core U) (hV : Core V)
    (x y : ℝ) :
    α*x + β*y + psi (U x y - (2*z*x+c*y)) x + psi (V x y - (2*z*y+d*x)) y =
      z*(α*x + β*y - |x+y|) := by
  have e := h.odd (-x) (-y)
  rw [hU.even,hV.even,← neg_add,abs_neg,psi_neg_right,psi_neg_right,
    show U x y + (2*z*(-x)+c*(-y)) = U x y - (2*z*x+c*y) by ring,
    show V x y + (2*z*(-y)+d*(-x)) = V x y - (2*z*y+d*x) by ring] at e
  linarith only [e]

end MaxFive.DupStrict

namespace MaxFive.DupAxis.Frame

open DupStrict

variable {m : Single} (f : Frame m) {s t a b c d z : ℝ} {U V H : ℝ → ℝ → ℝ}

def pull (F : X → ℝ) (w : Space) : ℝ := F (f.xLin w)

lemma pull_apply (F : X → ℝ) (s t x y : ℝ) : f.pull F ![x,y,s,t] = F (f.x s t x y) := rfl

lemma zeroU (hu : f.U.Strict) (s t : ℝ) : m.u.E (f.x s t 0 0) = 0 := by
  rw [(f.strict_formulaU hu).2.2]
  simp

lemma zeroV (hv : f.V.Strict) (s t : ℝ) : m.v.E (f.x s t 0 0) = 0 := by
  rw [(f.strict_formulaV hv).2.2]
  simp

lemma startU (hu : f.U.Strict) (g : Regime s t z) (hU : Core U)
    (h : Germ (f.pull m.u.E) U s t a c) : U 1 0 = -f.α ∧ a = 2*z := by
  apply initial_x h hU _ (f.zeroU hu s t)
  intro x
  simp_rw [f.pull_apply,(f.strict_formulaU hu).2.2]
  exact reg_E g _ _ _ _ (f.strict_formulaU hu).1

lemma startV (hv : f.V.Strict) (g : Regime s t z) (hV : Core V)
    (h : Germ (f.pull m.v.E) V s t d b) : V 0 1 = -f.β ∧ b = 2*z := by
  apply initial_y h hV _ (f.zeroV hv s t)
  intro y
  simp_rw [f.pull_apply,(f.strict_formulaV hv).2.2]
  exact reg_E g _ _ _ _ (f.strict_formulaV hv).1

lemma base_R (hu : f.U.Strict) (hv : f.V.Strict) (s t : ℝ) :
    m.R (f.x s t 0 0) = max |s| |t| := by
  have e := m.eq (f.x s t 0 0)
  rw [f.base_peak,Gate.val,Gate.val,m.u.g_eq,m.v.g_eq,f.zeroU hu,f.zeroV hv,f.hu,f.hv] at e
  simpa only [mul_zero,add_zero,rel,max_self] using e.symm

lemma region (hu : f.U.Strict) (hv : f.V.Strict) (g : Regime s t z)
    (gu : Germ (f.pull m.u.E) U s t (2*z) c) (gv : Germ (f.pull m.v.E) V s t d (2*z))
    (gh : Germ (f.pull m.R) H s t a b) :
    Region f.α f.β m.u.s m.v.s c d a b z U V H := by
  have eqs (x y : ℝ) :
      (f.α*x + f.β*y + psi (U x y + (2*z*x+c*y)) x + psi (V x y + (2*z*y+d*x)) y =
        z*(f.α*x + f.β*y + |x+y|)) ∧
      (H x y + (a*x+b*y) + m.u.s*rel (U x y + (2*z*x+c*y+m.u.s*x)) +
        m.v.s*rel (V x y + (2*z*y+d*x+m.v.s*y)) =
          z*(f.α*x + f.β*y + |x+y|)) := by
    have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
    obtain ⟨r,hr,eu,ev,eh,ep,en⟩ := (hr.and ((gu x y).and
      ((gv x y).and ((gh x y).and (f.strict_peak hu hv g x y))))).exists
    simp only [center,f.pull_apply,f.zeroU hu,f.zeroV hv,f.base_R hu hv,zero_add] at eu ev eh
    rw [add_comm (d*x)] at ev
    have eo := m.odd_eq (f.x s t (r*x) (r*y))
    rw [f.hc,f.hu,f.hv,eu,ev,ep,en,psi_mul_of_nonneg hr.le,psi_mul_of_nonneg hr.le] at eo
    have ef := m.eq (f.x s t (r*x) (r*y))
    rw [Gate.val,Gate.val,m.u.g_eq,m.v.g_eq,f.hu,f.hv,eu,ev,ep,eh,
      show r*(U x y+(2*z*x+c*y))+m.u.s*(r*x)=r*(U x y+(2*z*x+c*y+m.u.s*x)) by ring,
      show r*(V x y+(2*z*y+d*x))+m.v.s*(r*y)=r*(V x y+(2*z*y+d*x+m.v.s*y)) by ring,
      rel_multi hr,rel_multi hr] at ef
    constructor
    · apply mul_left_cancel₀ hr.ne'
      linarith only [eo]
    · apply mul_left_cancel₀ hr.ne'
      linarith only [ef]
  exact ⟨fun x y => (eqs x y).1,fun x y => (eqs x y).2⟩

end MaxFive.DupAxis.Frame
end
end

/- DupStrictLocal -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.DupStrict

def gain (U a b : ℝ) := max |U| |a| - max |U| |b|

structure Table (α β s t c d p q : ℝ) (U V : ℝ → ℝ → ℝ) : Prop where
  sg : s = 1 ∨ s = -1
  tg : t = 1 ∨ t = -1
  contU : Continuous (U 1)
  contV : Continuous (fun r => V r 1)
  inU : |U 1 0| < 1
  inV : |V 0 1| < 1
  sp : ∀ x y : ℝ, psi (U x y + (2*x+c*y)) x + psi (V x y + (2*y+d*x)) y = |x+y|
  sn : ∀ x y : ℝ, psi (U x y - (2*x+c*y)) x + psi (V x y - (2*y+d*x)) y = -|x+y|
  tp : ∀ x y : ℝ, psi (U x y + p*y) x + psi (V x y + q*x) y = -(α*x+β*y)
  tn : ∀ x y : ℝ, psi (U x y - p*y) x + psi (V x y - q*x) y = -(α*x+β*y)
  even : ∀ x y : ℝ, s * gain (U x y) (2*x+c*y+s*x) (p*y+s*x) +
    t * gain (V x y) (2*y+d*x+t*y) (q*x+t*y) = 2*|x+y|

structure Sample (s t c d p q r w z : ℝ) : Prop where
  pos : 0 < r
  up : |w| ≤ d+r
  dn : |z| ≤ d-3*r
  tp : 2*p*r + psi (w+q) r - psi (w-q) r = 0
  tn : 2*p*r + psi (z+q) r - psi (z-q) r = 0
  even : 2 + 2*s + t * (2*d - (max |w| |q+t*r| + max |z| |q-t*r|)) = 4

variable {α β s t c d p q : ℝ} {U V : ℝ → ℝ → ℝ}

namespace Table

theorem swap (h : Table α β s t c d p q U V) :
    Table β α t s d c q p (fun x y => V y x) (fun x y => U y x) := by
  refine ⟨h.tg,h.sg,h.contV,h.contU,h.inV,h.inU,?_,?_,?_,?_,?_⟩
  · intro x y
    rw [add_comm, h.sp, add_comm y x]
  · intro x y
    rw [add_comm, h.sn, add_comm y x]
  · intro x y
    rw [add_comm, h.tp, add_comm (α*y)]
  · intro x y
    rw [add_comm, h.tn, add_comm (α*y)]
  · intro x y
    rw [add_comm, h.even, add_comm y x]

theorem small (h : Table α β s t c d p q U V) :
    ∀ᶠ y : ℝ in 𝓝 (0:ℝ), 0 < 1+y ∧ |U 1 y| < 1 + c*y ∧ |U 1 y| + |p*y| < 1 := by
  have h₁ : Continuous (fun y : ℝ => 1+y) := continuous_const.add continuous_id
  have h₂ : Continuous (fun y : ℝ => 1+c*y) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have h₃ : Continuous (fun y : ℝ => |U 1 y| + |p*y|) :=
    h.contU.abs.add (continuous_const.mul continuous_id).abs
  exact (h₁.continuousAt.eventually_const_lt (by norm_num : (0:ℝ)<1+0)).and
    ((h.contU.abs.continuousAt.eventually_lt h₂.continuousAt (by simpa using h.inU)).and
      (h₃.continuousAt.eventually_lt_const (by simpa using h.inU)))

theorem local_eq (h : Table α β s t c d p q U V) {y : ℝ} (hy : y ≠ 0)
    (hz : 0 < 1+y ∧ |U 1 y| < 1 + c*y ∧ |U 1 y| + |p*y| < 1) :
    |V 1 y| ≤ d+2*y-|y| ∧
    2*p*y + psi (V 1 y+q) y - psi (V 1 y-q) y = 0 ∧
    s * (2+c*y+s-s*(p*y+s)) +
      t * (2*y+d+t*y-max |V 1 y| |q+t*y|) = 2*(1+y) := by
  obtain ⟨h₀,h₁,h₂⟩ := hz
  obtain ⟨h₃,h₄⟩ := abs_lt.mp h₁
  have ep := h.sp 1 y
  have en := h.sn 1 y
  rw [mul_one,mul_one,abs_of_pos h₀,
    psi_of_ge (by norm_num) (by linarith only [h₃])] at ep
  rw [mul_one,mul_one,abs_of_pos h₀,
    psi_of_le (by norm_num) (by linarith only [h₄])] at en
  have a : psi (V 1 y + (2*y+d)) y = y := by linarith only [ep]
  have b : psi (V 1 y - (2*y+d)) y = -y := by linarith only [en]
  have bound : |V 1 y| ≤ d+2*y-|y| := by
    rcases lt_or_gt_of_ne hy with hn|hp
    · have ap : psi (V 1 y + (2*y+d)) (-y) = -y := by rw [psi_neg_right,a]
      have bp : psi (V 1 y - (2*y+d)) (-y) = - -y := by rw [psi_neg_right,b]
      rw [abs_of_neg hn,abs_le]
      have A := (psi_eq_top_iff (neg_pos.mpr hn)).mp ap
      have B := (psi_eq_bot_iff (neg_pos.mpr hn)).mp bp
      constructor <;> linarith only [A,B]
    rw [abs_of_pos hp,abs_le]
    have A := (psi_eq_top_iff hp).mp a
    have B := (psi_eq_bot_iff hp).mp b
    constructor <;> linarith only [A,B]
  refine ⟨bound,?_,?_⟩
  · have ep' := h.tp 1 y
    have en' := h.tn 1 y
    rw [mul_one,mul_one,psi_of_abs_le ((abs_add_le _ _).trans h₂.le)] at ep'
    have hb : |U 1 y - p*y| ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; exact h₂.le)
    rw [mul_one,mul_one,psi_of_abs_le hb] at en'
    linarith only [ep',en']
  have g₁ : gain (U 1 y) (2+c*y+s) (p*y+s) = 2+c*y+s-s*(p*y+s) := by
    have hpos : |U 1 y| ≤ 2+c*y+s := by
      rcases h.sg with e|e <;> linarith only [e,h₁]
    rw [gain,abs_of_nonneg ((abs_nonneg _).trans hpos),max_eq_right hpos]
    rcases h.sg with e|e
    · rw [e,one_mul,abs_of_nonneg (by linarith only [neg_le_abs (p*y),h₂,abs_nonneg (U 1 y)] : 0 ≤ p*y+1),
        max_eq_right (by linarith only [neg_le_abs (p*y),h₂] : |U 1 y| ≤ p*y+1)]
    · rw [e,neg_one_mul,abs_of_nonpos (by linarith only [le_abs_self (p*y),h₂,abs_nonneg (U 1 y)] : p*y+ -1 ≤ 0),
        max_eq_right (by linarith only [le_abs_self (p*y),h₂] : |U 1 y| ≤ -(p*y+ -1))]
  have g₂ : gain (V 1 y) (2*y+d+t*y) (q+t*y) = 2*y+d+t*y-max |V 1 y| |q+t*y| := by
    have hpos : |V 1 y| ≤ 2*y+d+t*y := by
      rcases h.tg with e|e
      · rw [e,one_mul]; linarith only [bound,neg_le_abs y]
      · rw [e,neg_one_mul]; linarith only [bound,le_abs_self y]
    rw [gain,abs_of_nonneg ((abs_nonneg _).trans hpos),max_eq_right hpos]
  simpa only [mul_one,g₁,g₂,abs_of_pos h₀] using h.even 1 y

theorem samples (h : Table α β s t c d p q U V) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Sample s t c d p q r (V 1 r) (V 1 (-r)) := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hn : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝 0) := by simpa using ht.neg
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  filter_upwards [hr,ht.eventually h.small,hn.eventually h.small] with r hr hplus hminus
  obtain ⟨a,b,c₁⟩ := h.local_eq hr.ne' hplus
  obtain ⟨d₁,e,f⟩ := h.local_eq (neg_ne_zero.mpr hr.ne') hminus
  rw [abs_of_pos hr] at a
  rw [abs_neg,abs_of_pos hr] at d₁
  rw [psi_neg_right,psi_neg_right] at e
  rw [mul_neg t r,← sub_eq_add_neg q] at f
  refine ⟨hr,by linarith only [a],by linarith only [d₁],b,by linarith only [e],?_⟩
  rcases h.sg with e|e <;> rw [e] at c₁ f ⊢ <;> linear_combination c₁ + f

end Table
end MaxFive.DupStrict
end
end

/- DupStrictAlgebra -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.DupStrict

private theorem abs_signed {s r : ℝ} (hs : s = 1 ∨ s = -1) (hr : 0 < r) : |s*r| = r := by
  rcases hs with e|e <;> simp [e,abs_of_pos hr]

private theorem abs_between {x y : ℝ} : |x| ≤ (|x+y| + |x-y|)/2 := by
  rw [abs_le]
  constructor
  · linarith only [neg_le_abs (x+y),neg_le_abs (x-y)]
  · linarith only [le_abs_self (x+y),le_abs_self (x-y)]

private theorem psi_bound_shift {p q r w : ℝ} (hp : p ≠ 0) (hr : 0 < r)
    (he : 2*p*r + psi (w+q) r - psi (w-q) r = 0) : |w| ≤ |q|+r := by
  have nz := mul_ne_zero (mul_ne_zero (show (2:ℝ) ≠ 0 by norm_num) hp) hr.ne'
  rw [abs_le]
  constructor
  · by_contra! lt
    rw [psi_of_le hr.le (by linarith only [lt,le_abs_self q] : w+q ≤ -r),
      psi_of_le hr.le (by linarith only [lt,neg_le_abs q] : w-q ≤ -r)] at he
    exact nz (by linarith only [he])
  · by_contra! lt
    rw [psi_of_ge hr.le (by linarith only [lt,neg_le_abs q] : r ≤ w+q),
      psi_of_ge hr.le (by linarith only [lt,le_abs_self q] : r ≤ w-q)] at he
    exact nz (by linarith only [he])

private theorem psi_mono_one {x y : ℝ} (h : x ≤ y) : psi x 1 ≤ psi y 1 := by
  rw [psi_pos_clip (by norm_num),psi_pos_clip (by norm_num)]
  exact max_le_max le_rfl (min_le_min h le_rfl)

variable {α β s t c d p q : ℝ} {U V : ℝ → ℝ → ℝ}

namespace Table

theorem small_sample (h : Table α β s t c d p q U V) {a : ℝ} (ha : 0 < a) :
    ∃ r w z, Sample s t c d p q r w z ∧ r < a := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  obtain ⟨r,hr,ra⟩ := (h.samples.and (ht.eventually_lt_const ha)).exists
  exact ⟨r,_,_,hr,ra⟩

theorem d_pos (h : Table α β s t c d p q U V) : 0 < d := by
  obtain ⟨r,w,z,hz,_⟩ := h.small_sample (show (0:ℝ)<1 by norm_num)
  linarith only [hz.pos,hz.dn,abs_nonneg z]

theorem p_bound (h : Table α β s t c d p q U V) : |p| ≤ 1 := by
  obtain ⟨r,w,z,hz,_⟩ := h.small_sample (show (0:ℝ)<1 by norm_num)
  have l := neg_le_psi (w+q) r
  have a := psi_le (w+q) r
  have b := neg_le_psi (w-q) r
  have u := psi_le (w-q) r
  rw [abs_of_pos hz.pos] at l a b u
  rw [abs_le]
  constructor
  · by_contra! lt
    linarith only [hz.tp,a,b,mul_lt_mul_of_pos_right lt hz.pos]
  · by_contra! lt
    linarith only [hz.tp,l,u,mul_lt_mul_of_pos_right lt hz.pos]

theorem sign_choice (h : Table α β s t c d p q U V) (hs : s = 1) :
    (q = d ∧ p = -1) ∨ (q = -d ∧ p = 1) := by
  have pair {r w z : ℝ} (e : Sample s t c d p q r w z) :
      max |w| |q+t*r| + max |z| |q-t*r| = 2*d := by
    have ev := e.even
    rcases h.tg with et|et <;> rw [hs] at ev <;> rw [et] at ev ⊢ <;> linarith only [ev]
  have hq : |q| = d := by
    apply le_antisymm
    · obtain ⟨r,w,z,e,_⟩ := h.small_sample (show (0:ℝ)<1 by norm_num)
      linarith only [abs_between (x := q) (y := t*r),pair e,
        le_max_right |w| |q+t*r|,le_max_right |z| |q-t*r|]
    · by_contra! lt
      obtain ⟨r,w,z,e,hr⟩ := h.small_sample (show 0 < (d-|q|)/4 by linarith only [lt])
      have e₁ := abs_add_le q (t*r)
      have e₂ := abs_add_le q (-(t*r))
      rw [abs_signed h.tg e.pos] at e₁
      rw [abs_neg,abs_signed h.tg e.pos,← sub_eq_add_neg] at e₂
      have a : max |w| |q+t*r| ≤ d+r := max_le e.up (by linarith only [e₁,lt])
      have b : max |z| |q-t*r| ≤ d-3*r := max_le e.dn (by linarith only [e₂,hr])
      linarith only [pair e,a,b,e.pos]
  obtain ⟨r,w,z,e,_⟩ := h.small_sample (show (0:ℝ)<1 by norm_num)
  have ev := e.tn
  obtain ⟨lz,uz⟩ := abs_le.mp e.dn
  rcases le_total 0 q with hpos|hneg
  · rw [abs_of_nonneg hpos] at hq
    rw [psi_of_ge e.pos.le (by linarith only [lz,hq,e.pos] : r ≤ z+q),
      psi_of_le e.pos.le (by linarith only [uz,hq,e.pos] : z-q ≤ -r)] at ev
    left
    exact ⟨hq,mul_right_cancel₀ e.pos.ne' (show p*r=(-1)*r by linarith only [ev])⟩
  · rw [abs_of_nonpos hneg] at hq
    rw [psi_of_le e.pos.le (by linarith only [uz,hq,e.pos] : z+q ≤ -r),
      psi_of_ge e.pos.le (by linarith only [lz,hq,e.pos] : r ≤ z-q)] at ev
    right
    exact ⟨by linarith only [hq],mul_right_cancel₀ e.pos.ne' (show p*r=1*r by linarith only [ev])⟩

theorem d_upper (h : Table α β s t c d p q U V) (hp : p ≠ 0) : d ≤ 3 := by
  by_contra! hd
  obtain ⟨r,w,z,e,hr⟩ := h.small_sample (show 0 < d-3 by linarith only [hd])
  have eq := h.swap.p_bound
  have hw : max |w| |q+t*r| ≤ |q|+r := by
    refine max_le (psi_bound_shift hp e.pos e.tp) ?_
    simpa only [abs_signed h.tg e.pos] using abs_add_le q (t*r)
  have hz : max |z| |q-t*r| ≤ |q|+r := by
    refine max_le (psi_bound_shift hp e.pos e.tn) ?_
    simpa only [abs_neg,abs_signed h.tg e.pos,← sub_eq_add_neg] using abs_add_le q (-(t*r))
  have ev := e.even
  rcases h.sg with es|es <;> rcases h.tg with et|et <;>
    rw [es,et] at ev <;> rw [et] at hw hz <;> linarith only [ev,hw,hz,hr,eq]

theorem not_both_neg (h : Table α β s t c d p q U V) (hs : s = -1) (ht : t = -1) : False := by
  obtain ⟨r,w,z,e,hr⟩ := h.small_sample (show (0:ℝ)<1 by norm_num)
  have eq := h.swap.p_bound
  have a := abs_add_le q (t*r)
  have b := abs_add_le q (-(t*r))
  rw [abs_signed h.tg e.pos] at a
  rw [abs_neg,abs_signed h.tg e.pos,← sub_eq_add_neg] at b
  have hw : max |w| |q+t*r| < d+2 :=
    max_lt (by linarith only [e.up,hr]) (by linarith only [a,eq,hr,h.d_pos])
  have hz : max |z| |q-t*r| < d+2 :=
    max_lt (by linarith only [e.dn,e.pos]) (by linarith only [b,eq,hr,h.d_pos])
  have ev := e.even
  rw [hs,ht] at ev
  rw [ht] at hw hz
  linarith only [ev,hw,hz]

private theorem settle_slope {a b : ℝ} (hc : c ≤ 3) (hd : d ≤ 1)
    (hsp : psi (a+(2-c)) 1 = psi (b+(d-2)) 1)
    (hsn : psi (a-(2-c)) 1 = psi (b-(d-2)) 1)
    (htp : psi (a+1) 1 - psi (b+d) 1 = β-α)
    (htn : psi (a-1) 1 - psi (b-d) 1 = β-α) : α = β := by
  have h₁ : psi (b+d) 1 ≤ psi (a+1) 1 :=
    calc
      _ ≤ psi (b-(d-2)) 1 := psi_mono_one (by linarith only [hd])
      _ = psi (a-(2-c)) 1 := hsn.symm
      _ ≤ _ := psi_mono_one (by linarith only [hc])
  have h₂ : psi (a-1) 1 ≤ psi (b-d) 1 :=
    calc
      _ ≤ psi (a+(2-c)) 1 := psi_mono_one (by linarith only [hc])
      _ = psi (b+(d-2)) 1 := hsp
      _ ≤ _ := psi_mono_one (by linarith only [hd])
  linarith only [h₁,h₂,htp,htn]

theorem eq_of_pos (h : Table α β s t c d p q U V) (hs : s = 1) : α = β := by
  have a := h.sp 1 (-1)
  have b := h.sn 1 (-1)
  have u := h.tp 1 (-1)
  have v := h.tn 1 (-1)
  simp only [mul_one,mul_neg,← sub_eq_add_neg,sub_self,abs_zero,neg_zero,
    psi_neg_right,sub_neg_eq_add] at a b u v
  have aa : psi (U 1 (-1)+(2-c)) 1 = psi (V 1 (-1)+(d-2)) 1 := by
    rw [show d-2 = -2+d by ring]
    linarith only [a]
  have bb : psi (U 1 (-1)-(2-c)) 1 = psi (V 1 (-1)-(d-2)) 1 := by
    rw [show d-2 = -2+d by ring]
    linarith only [b]
  have le := h.swap.p_bound
  rcases h.sign_choice hs with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb,sub_neg_eq_add] at u
    rw [ha,hb,← sub_eq_add_neg] at v
    rw [ha] at le
    have hc := h.swap.d_upper (ha.symm ▸ h.d_pos.ne')
    exact settle_slope hc ((le_abs_self d).trans le) aa bb
      (by linarith only [u]) (by linarith only [v])
  · rw [ha,hb,← sub_eq_add_neg] at u
    rw [ha,hb,sub_neg_eq_add] at v
    rw [ha,abs_neg] at le
    have hc := h.swap.d_upper (ha.symm ▸ neg_ne_zero.mpr h.d_pos.ne')
    exact settle_slope hc ((le_abs_self d).trans le) aa bb
      (by linarith only [v]) (by linarith only [u])

theorem eq (h : Table α β s t c d p q U V) : α = β := by
  rcases h.sg with hs|hs
  · exact h.eq_of_pos hs
  rcases h.tg with ht|ht
  · exact (h.swap.eq_of_pos ht).symm
  exact (h.not_both_neg hs ht).elim

end Table
end MaxFive.DupStrict
end
end

/- DupStrictBoth -/
section
noncomputable section
open Finset
namespace MaxFive.DupStrict

theorem table_of_regions {α β σ τ c d p q a b a' b' : ℝ} {U V H : ℝ → ℝ → ℝ}
    (hs : σ = 1 ∨ σ = -1) (ht : τ = 1 ∨ τ = -1)
    (hU : Core U) (hV : Core V) (hH : Core H) (hu : |U 1 0| < 1) (hv : |V 0 1| < 1)
    (S : Region α β σ τ c d a b 1 U V H) (T : Region α β σ τ p q a' b' 0 U V H) :
    Table α β σ τ c d p q U V := by
  refine ⟨hs,ht,hU.c₁,hV.c₂,hu,hv,?_,?_,?_,?_,?_⟩
  · intro x y
    have e := S.odd x y
    simp only [one_mul,mul_one] at e
    linarith only [e]
  · intro x y
    have e := S.reverse hU hV x y
    simp only [one_mul,mul_one] at e
    linarith only [e]
  · intro x y
    have e := T.odd x y
    simp only [zero_mul,mul_zero,zero_add] at e
    linarith only [e]
  · intro x y
    have e := T.reverse hU hV x y
    simp only [zero_mul,mul_zero,zero_add] at e
    linarith only [e]
  · intro x y
    have g := S.even hU hV hH x y
    have h := T.even hU hV hH x y
    simp only [mul_one] at g
    simp only [zero_mul,mul_zero,zero_add] at h
    rw [gain,gain]
    linear_combination g - h

end MaxFive.DupStrict

namespace MaxFive.DupAxis.Frame

open DupStrict

variable {m : Single} (f : Frame m)

theorem strict_both (hu : f.U.Strict) (hv : f.V.Strict) : False := by
  obtain ⟨U,A,hU,gu⟩ := germ_set (F := f.pull m.u.E) (m.u.E_shallow.comp f.xLin)
  obtain ⟨V,B,hV,gv⟩ := germ_set (F := f.pull m.v.E) (m.v.E_shallow.comp f.xLin)
  obtain ⟨H,C,hH,gh⟩ := germ_set (F := f.pull m.R) (m.sh.comp f.xLin)
  classical
  let D := A ∪ B ∪ C
  have local_data (z s t : ℝ) (g : Regime s t z) (hz : GeneralPoint W D (center s t)) :
      |U 1 0| < 1 ∧ |V 0 1| < 1 ∧ ∃ c d a b,
      Region f.α f.β m.u.s m.v.s c d a b z U V H := by
    obtain ⟨a₀,c,eu⟩ := gu s t ((hz.mono subset_union_left).mono subset_union_left)
    obtain ⟨d,b₀,ev⟩ := gv s t ((hz.mono subset_union_left).mono subset_union_right)
    obtain ⟨a,b,eh⟩ := gh s t (hz.mono subset_union_right)
    obtain ⟨u,rfl⟩ := f.startU hu g hU eu
    obtain ⟨v,rfl⟩ := f.startV hv g hV ev
    exact ⟨by rw [u,abs_neg];exact (f.strict_boundsU hu).1,
      by rw [v,abs_neg];exact (f.strict_boundsV hv).1,c,d,a,b,f.region hu hv g eu ev eh⟩
  obtain ⟨s,t,hz,hs⟩ := choose_S D
  obtain ⟨s',t',hz',ht⟩ := choose_T D
  obtain ⟨u,v,c,d,a,b,S⟩ := local_data 1 s t (Or.inl ⟨hs,rfl⟩) hz
  obtain ⟨_,_,p,q,a',b',T⟩ := local_data 0 s' t' (Or.inr ⟨ht,rfl⟩) hz'
  exact f.strict_ne hu hv (table_of_regions m.u.sign m.v.sign hU hV hH u v S T).eq

end MaxFive.DupAxis.Frame
end
end


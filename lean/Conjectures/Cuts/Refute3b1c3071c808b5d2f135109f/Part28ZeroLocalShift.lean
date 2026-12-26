import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part05HorizonPosAxis
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part27ParInterior

/- ZeroLocalShift -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Rect.ZeroLocal

def offset (K : Y → ℝ) (x : Y) := K x - 4 * height x
def drift (K : Y → ℝ) (x : Y) := rel (K x) - rel (offset K x)
def EvenOn (K : Y → ℝ) : Prop := ∀ x, x ∈ W → K x = K (-x)

variable {K : Y → ℝ} {x : Y}

theorem offset_sh (hk : Shallow K) : Shallow (offset K) :=
  hk.sub ((Shallow.lin height).mul 4)

theorem offset_eq (K : Y → ℝ) (hx : x ∈ W) : offset K x = K x := by
  rw [offset,show height x = 0 from hx,mul_zero,sub_zero]

theorem drift_pos (hk : Shallow K) (hx : x ∈ W) (hp : 0 < K x) :
    ∀ᶠ y in 𝓝 x, drift K y = 4 * height y := by
  have hp' : 0 < offset K x := by rwa [offset_eq K hx]
  filter_upwards [hk.cont.continuousAt.eventually (eventually_gt_nhds hp),
    (offset_sh hk).cont.continuousAt.eventually (eventually_gt_nhds hp')] with y h h'
  rw [drift,rel_of_nonneg h.le,rel_of_nonneg h'.le,offset]
  ring

theorem drift_neg (hk : Shallow K) (hx : x ∈ W) (hn : K x < 0) :
    ∀ᶠ y in 𝓝 x, drift K y = 0 * height y := by
  have hn' : offset K x < 0 := by rwa [offset_eq K hx]
  filter_upwards [hk.cont.continuousAt.eventually (eventually_lt_nhds hn),
    (offset_sh hk).cont.continuousAt.eventually (eventually_lt_nhds hn')] with y h h'
  rw [drift,rel_of_nonpos h.le,rel_of_nonpos h'.le,sub_self,zero_mul]

private theorem reflect (hk : Shallow K) (hx : x ∈ W) (hp : 0 < K x)
    (he : ∀ y, y ∈ W → rel (K y) = rel (K (-y))) : EvenOn K := by
  apply even_of_patch hk hx
  filter_upwards [hk.cont.continuousAt.eventually (eventually_gt_nhds hp)] with y h
  intro hy
  have hs := he y hy
  rw [rel_of_nonneg h.le] at hs
  rcases le_total 0 (K (-y)) with hy' | hy'
  · rwa [rel_of_nonneg hy'] at hs
  · rw [rel_of_nonpos hy'] at hs
    exact False.elim (h.ne' hs)

private theorem opposite {p n : ℝ}
    (hp : rel p ≠ rel n) (hn : rel (-p) ≠ rel (-n)) :
    (0 < p ∧ n < 0) ∨ (p < 0 ∧ 0 < n) := by
  by_cases h : 0 < p
  · left
    refine ⟨h,?_⟩
    by_contra! h'
    exact hn (by rw [rel_of_nonpos (neg_nonpos.mpr h.le),rel_of_nonpos (neg_nonpos.mpr h')])
  · have h' : 0 < n := by
      by_contra! he
      exact hp (by rw [rel_of_nonpos (le_of_not_gt h),rel_of_nonpos he])
    right
    refine ⟨?_,h'⟩
    by_contra! he
    exact hn (by rw [rel_of_nonpos (neg_nonpos.mpr he),rel_of_nonpos (neg_nonpos.mpr h'.le)])

private theorem generic_difference {P : Form Y} {S : Finset (Form Y)}
    (hk : Shallow K) (he : ¬EvenOn K) (hp : ∃ w, w ∈ W ∧ 0 < K w)
    (hl : ∀ y, y ∈ W → rel (K y) - rel (K (-y)) = P y)
    (hx : GeneralPoint W S x) (hm : P ∈ S) : rel (K x) ≠ rel (K (-x)) := by
  intro hh
  obtain ⟨w,hw,hw'⟩ := hp
  apply he
  apply reflect hk hw hw'
  intro y hy
  have ho : P x = 0 := by rw [← hl x hx.mem,hh,sub_self]
  exact sub_eq_zero.mp ((hl y hy).trans (hx.regular P hm ho y hy))

theorem drift_shift (hk : Shallow K) (hk' : Shallow (fun x => rel (offset K x)))
    (he : ¬EvenOn K) (hp : ∃ w, w ∈ W ∧ 0 < K w) (hn : ∃ w, w ∈ W ∧ K w < 0) :
    Shift (drift K) 4 := by
  classical
  obtain ⟨P,hP⟩ := hk'.odd
  obtain ⟨N,hN⟩ := (hk'.sub (offset_sh hk)).odd
  have hp' : ∀ y, y ∈ W → rel (K y) - rel (K (-y)) = P y := by
    intro y hy
    simpa only [offset_eq K hy,offset_eq K (W.neg_mem hy)] using hP y
  have hn' : ∀ y, y ∈ W → rel (-K y) - rel (-K (-y)) = N y := by
    intro y hy
    have hh := hN y
    rw [offset_eq K hy,offset_eq K (W.neg_mem hy)] at hh
    linarith only [hh,rel_sub_neg (K y),rel_sub_neg (K (-y))]
  have he' : ¬EvenOn (fun y => -K y) :=
    fun h => he (fun y hy => neg_injective (h y hy))
  obtain ⟨w,hw,hwn⟩ := hn
  refine ⟨{P,N},?_⟩
  intro y hy
  have h₁ := generic_difference hk he hp hp' hy (by simp)
  have h₂ := generic_difference hk.neg he' ⟨w,hw,neg_pos.mpr hwn⟩ hn' hy (by simp)
  rcases opposite h₁ h₂ with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact ⟨4,spike_height (drift_pos hk hy.mem hu),by
      rw [sub_self]
      exact spike_height (drift_neg hk hy.neg.mem hv)⟩
  · exact ⟨0,spike_height (drift_neg hk hy.mem hu),by
      rw [sub_zero]
      exact spike_height (drift_pos hk hy.neg.mem hv)⟩

end MaxFive.Rect.ZeroLocal
end
end

/- ZeroLocalEven -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Rect.ZeroLocal
open HorizonPos

structure Cover (R K Z : Y → ℝ) : Prop where
  shR : Shallow R
  shK : Shallow K
  shZ : Shallow Z
  eq : ∀ x, D 1 x = R x + rel (K x) + rel (Z x)
  dark : Dark Z
  nonpos : ∀ x, x ∈ W → Z x ≤ 0

variable {R K Z : Y → ℝ} {x : Y} {p : ℝ}

private theorem odd_bound (y : Y) : D 1 (-y) ≤ D 1 y + 2 * |height y| := by
  have hp : |y.1+y.2.1| + 1*height y ≤ D 1 y := le_max_left _ _
  have hn : |y.1-y.2.1| - 1*height y ≤ D 1 y := le_max_right _ _
  change max (|-y.1 + -y.2.1| + 1 * -height y)
    (|-y.1 - -y.2.1| - 1 * -height y) ≤ _
  rw [show -y.1 + -y.2.1 = -(y.1+y.2.1) by ring,
    show -y.1 - -y.2.1 = -(y.1-y.2.1) by ring,abs_neg,abs_neg]
  exact max_le (by linarith only [hp,neg_le_abs (height y)])
    (by linarith only [hn,le_abs_self (height y)])

private theorem slope (hx : x ∈ W) (hl : ∀ y, R y ≤ D 1 y)
    (ho : ∀ y, R y - R (-y) = p * height y)
    (hc : ∀ᶠ y in 𝓝 x, R y = D 1 y) : -2 ≤ p ∧ p ≤ 2 := by
  have bound (y : Y) (h : R y = D 1 y) : -2 * |height y| ≤ p * height y := by
    linarith only [hl (-y),ho y,h,odd_bound y]
  obtain ⟨t,ht,h₁,h₂⟩ := (positive_small.and
    (((ray x e).eventually hc).and ((ray x (-e)).eventually hc))).exists
  have hh := bound _ h₁
  have hh' := bound _ h₂
  simp only [map_add,map_smul,map_neg,smul_eq_mul,show height x = 0 from hx,
    show height e = 1 from rfl,mul_one,mul_neg,zero_add,abs_neg,abs_of_pos ht] at hh hh'
  exact ⟨le_of_mul_le_mul_right hh ht,le_of_mul_le_mul_right
    (by linarith only [hh'] : p*t ≤ 2*t) ht⟩

private theorem fixed_odd (hk : Shallow K) (hk' : Shallow (fun y => rel (offset K y)))
    (he : EvenOn K) (hp : ∃ w, w ∈ W ∧ 0 < K w) (hn : ∃ w, w ∈ W ∧ K w < 0) :
    ∀ y, K y - K (-y) = 8 * height y := by
  obtain ⟨P,hP⟩ := hk'.odd
  obtain ⟨Q,hQ⟩ := (offset_sh hk).odd
  have hc := (offset_sh hk).cont
  have h₁ : P = 0 := by
    obtain ⟨w,hw,hh⟩ := hn
    have hn₁ : offset K w < 0 := by rwa [offset_eq K hw]
    have hn₂ : offset K (-w) < 0 := by rwa [offset_eq K (W.neg_mem hw),← he w hw]
    apply Shallow.linear_eq_of_local (z:=w)
    filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds hn₁),
      (hc.comp continuous_neg).continuousAt.eventually (eventually_lt_nhds hn₂)] with y hy hy'
    change offset K (-y) < 0 at hy'
    rw [← hP,rel_of_nonpos hy.le,rel_of_nonpos hy'.le,sub_self,LinearMap.zero_apply]
  have h₂ : P = Q := by
    obtain ⟨w,hw,hh⟩ := hp
    have hp₁ : 0 < offset K w := by rwa [offset_eq K hw]
    have hp₂ : 0 < offset K (-w) := by rwa [offset_eq K (W.neg_mem hw),← he w hw]
    apply Shallow.linear_eq_of_local (z:=w)
    filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds hp₁),
      (hc.comp continuous_neg).continuousAt.eventually (eventually_gt_nhds hp₂)] with y hy hy'
    change 0 < offset K (-y) at hy'
    rw [← hP,← hQ,rel_of_nonneg hy.le,rel_of_nonneg hy'.le]
  intro y
  have hh := hQ y
  rw [← h₂,h₁,LinearMap.zero_apply,offset,offset,map_neg] at hh
  linarith only [hh]

private theorem choose (M : Cover R K Z) (he : EvenOn K)
    {P : ℝ → Prop} (h : ∃ w, w ∈ W ∧ P (K w)) (h₀ : ¬P 0) :
    ∃ w, w ∈ W ∧ P (K w) ∧ Z w < 0 := by
  obtain ⟨w,hw,hp⟩ := h
  have hn : w ≠ 0 := fun h => h₀ (by rwa [h,M.shK.at_zero] at hp)
  rcases M.dark.each w hw hn with hz | hz
  · exact ⟨w,hw,hp,hz⟩
  · exact ⟨-w,W.neg_mem hw,by rwa [← he w hw],hz⟩

theorem Cover.no_even (M : Cover R K Z) (hk' : Shallow (fun y => rel (offset K y)))
    (he : EvenOn K) (hp : ∃ w, w ∈ W ∧ 0 < K w) (hn : ∃ w, w ∈ W ∧ K w < 0) : False := by
  have hodd := fixed_odd M.shK hk' he hp hn
  obtain ⟨_,b,_,_,ho⟩ := spikes M.shR
  have hr : ∀ y, R y - R (-y) = 2*b*height y := by
    apply ho
    intro y hy
    have h₁ := M.eq y
    have h₂ := M.eq (-y)
    rw [rel_of_nonpos (M.nonpos y hy),he y hy,D_zero 1 hy] at h₁
    rw [rel_of_nonpos (M.nonpos (-y) (W.neg_mem hy))] at h₂
    linarith only [h₁,h₂]
  obtain ⟨u,hu,h₁,h₂⟩ := choose M he (P:=fun r => r < 0) hn (lt_irrefl _)
  obtain ⟨v,hv,h₃,h₄⟩ := choose M he (P:=fun r => 0 < r) hp (lt_irrefl _)
  have hlo : -2 ≤ 2*b := by
    refine (slope hu (fun y => by
      linarith only [M.eq y,rel_nonneg (K y),rel_nonneg (Z y)]) hr ?_).1
    filter_upwards [M.shK.cont.continuousAt.eventually (eventually_lt_nhds h₁),
      M.shZ.cont.continuousAt.eventually (eventually_lt_nhds h₂)] with y hy hy'
    rw [M.eq,rel_of_nonpos hy.le,rel_of_nonpos hy'.le,add_zero,add_zero]
  have hhi : 2*b+8 ≤ 2 := by
    refine (slope (R:=fun y => R y + K y) (p:=2*b+8) hv (fun y => by
      linarith only [M.eq y,le_rel (K y),rel_nonneg (Z y)])
      (fun y => by linarith only [hr y,hodd y]) ?_).2
    filter_upwards [M.shK.cont.continuousAt.eventually (eventually_gt_nhds h₃),
      M.shZ.cont.continuousAt.eventually (eventually_lt_nhds h₄)] with y hy hy'
    rw [M.eq,rel_of_nonneg hy.le,rel_of_nonpos hy'.le,add_zero]
  linarith only [hlo,hhi]

end MaxFive.Rect.ZeroLocal
end
end

/- ZeroLocalCore -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Rect.ZeroLocal

variable {R K Z : Y → ℝ}

theorem from_dark (hr : Shallow R) (hk : Shallow K) (hz : Shallow Z)
    (hk' : Shallow (fun y => rel (offset K y)))
    (eq : ∀ x, D 1 x = R x + rel (K x) + rel (Z x)) (hd : Dark Z) :
    Cover R K Z := by
  refine ⟨hr,hk,hz,eq,hd,hd.clear hz (hr.add hk') ?_⟩
  intro x hx
  rw [offset_eq K hx,eq]

theorem Cover.no_mixed (M : Cover R K Z) (hk' : Shallow (fun y => rel (offset K y)))
    (hp : ∃ w, w ∈ W ∧ 0 < K w) (hn : ∃ w, w ∈ W ∧ K w < 0) : False := by
  have he : ¬EvenOn K := fun he => M.no_even hk' he hp hn
  have hshift := drift_shift M.shK hk' he hp hn
  let U := fun y => R y + rel (offset K y)
  have hu : Shallow U := M.shR.add hk'
  have h₀ (y : Y) : D 1 y = U y + drift K y + rel (Z y) := by
    rw [M.eq,drift]
    dsimp only [U]
    ring
  have hl (y : Y) : U y + drift K y ≤ D 1 y := by
    rw [h₀]
    exact le_add_of_nonneg_right (rel_nonneg _)
  have hb (y : Y) (hy : y ∈ W) : U y + drift K y = D 1 y := by
    rw [h₀,rel_of_nonpos (M.nonpos y hy),add_zero]
  apply he
  apply M.dark.even M.shZ M.shK
  intro x hx hz
  have barrier {p : ℝ} (h : ∀ᶠ y in 𝓝 x, drift K y = p * height y) : False := by
    apply no_contact (p:=p) hu hshift hb hl hx
    filter_upwards [h,M.shZ.cont.continuousAt.eventually (eventually_lt_nhds hz)] with y h₁ h₂
    rw [h₀,rel_of_nonpos h₂.le,add_zero,h₁]
  rcases lt_trichotomy (K x) 0 with h | h | h
  · exact False.elim (barrier (drift_neg M.shK hx h))
  · exact h
  · exact False.elim (barrier (drift_pos M.shK hx h))

theorem Cover.to_mixed_nonpos (M : Cover R K Z) (hn : ∀ w, w ∈ W → K w ≤ 0) :
    ∃ A : Mixed 1 1, A.Z = Z := by
  have hb (x : Y) (hx : x ∈ W) : R x = D 1 x := by
    rw [M.eq,rel_of_nonpos (hn x hx),rel_of_nonpos (M.nonpos x hx),add_zero,add_zero]
  have hl (x : Y) : R x ≤ D 1 x := by
    linarith only [M.eq x,rel_nonneg (K x),rel_nonneg (Z x)]
  have hk : ∀ x, x ∈ W → K x = 0 := by
    apply M.dark.force M.shZ M.shK
    intro x hx hz
    rcases (hn x hx).eq_or_lt with h | h
    · exact h
    exfalso
    refine no_contact (p:=0) M.shR shift_zero
      (fun y hy => by simpa only [add_zero] using hb y hy)
      (fun y => by simpa only [add_zero] using hl y) hx ?_
    filter_upwards [M.shK.cont.continuousAt.eventually (eventually_lt_nhds h),
      M.shZ.cont.continuousAt.eventually (eventually_lt_nhds hz)] with y h₁ h₂
    rw [M.eq,rel_of_nonpos h₁.le,rel_of_nonpos h₂.le,zero_mul,add_zero,add_zero]
  refine ⟨⟨R,K,Z,M.shR,M.shK,M.shZ,?_,fun _ _ => hb _ rfl,fun _ _ => hk _ rfl,
    fun _ _ => M.nonpos _ rfl⟩,rfl⟩
  intro y
  simpa only [one_mul] using M.eq y

theorem Cover.to_mixed (M : Cover R K Z) (hk' : Shallow (fun y => rel (offset K y))) :
    ∃ A : Mixed 1 1, A.Z = Z := by
  by_cases hp : ∃ w, w ∈ W ∧ 0 < K w
  · have hn : ∀ w, w ∈ W → 0 ≤ K w := by
      intro w hw
      exact le_of_not_gt fun h => M.no_mixed hk' hp ⟨w,hw,h⟩
    have he : Cover (fun y => R y + K y) (fun y => -K y) Z := by
      refine ⟨M.shR.add M.shK,M.shK.neg,M.shZ,?_,M.dark,M.nonpos⟩
      intro y
      linarith only [M.eq y,rel_sub_neg (K y)]
    exact he.to_mixed_nonpos (fun y hy => neg_nonpos.mpr (hn y hy))
  · exact M.to_mixed_nonpos (fun y hy => le_of_not_gt fun h => hp ⟨y,hy,h⟩)

theorem Cover.no_bound (M : Cover R K Z) (hk' : Shallow (fun y => rel (offset K y)))
    (hb : ∀ x ∈ W, Z x + Z (-x) ≤ -2 * D 1 x) : False := by
  obtain ⟨A,hA⟩ := M.to_mixed hk'
  apply A.pos_impossible zero_lt_one
  rw [hA]
  right
  intro u v
  have h := hb (u,v,0) rfl
  simpa using h

end MaxFive.Rect.ZeroLocal
end
end

/- ZeroLocal -/
section
noncomputable section
namespace MaxFive.Rect
open ZeroLocal

/-- The two sufficient boundary conditions for the local obstruction.
In the second case the last preactivation is reversed before applying
the common reduction. -/
theorem no_local {R K Z : Y → ℝ} (hr : Shallow R) (hk : Shallow K) (hz : Shallow Z)
    (hk' : Shallow (fun x => rel (K x - 4*x.2.2)))
    (eq : ∀ x, D 1 x = R x + rel (K x) + rel (Z x))
    (cond : (∀ x ∈ W, Z x + Z (-x) ≤ -2 * D 1 x) ∨
      (∃ f : Form Y, ∀ x ∈ W, rel (Z x) = D 1 x + f x)) : False := by
  rcases cond with hb | ⟨L,hL⟩
  · exact (from_dark hr hk hz hk' eq (dark_bound hz hb)).no_bound hk' hb
  have he : ∀ x, D 1 x = R x + Z x + rel (K x) + rel (-Z x) := by
    intro x
    linarith only [eq x,rel_sub_neg (Z x)]
  have M := from_dark (hr.add hz) hk hz.neg hk' he (dark_flip L hL)
  apply M.no_bound hk'
  intro x hx
  have hp := hL x hx
  have hn := hL (-x) (W.neg_mem hx)
  rw [rel_of_nonneg (neg_nonpos.mp (M.nonpos x hx))] at hp
  rw [rel_of_nonneg (neg_nonpos.mp (M.nonpos (-x) (W.neg_mem hx))),
    map_neg,D_zero 1 (W.neg_mem hx),neg_neg] at hn
  linarith only [hp,hn]

end MaxFive.Rect
end
end

/- ParZeroChoice -/
section
noncomputable section
namespace MaxFive.Twin.Static.Poles
open Rect
variable {m : Twin} {z : X} {L : Map} {t r : ℝ} (P : Poles m z L t r)

structure Fits (v : Y → ℝ) : Prop where
  sh : Shallow v
  eq : ∃ R : Y → ℝ, Shallow R ∧ ∀ x, Rect.D 1 x = R x + rel (P.n.k.d x) + rel (v x)

namespace Fits
variable {P} {v : Y → ℝ} (F : P.Fits v)
include F

theorem flip : P.Fits (fun x => -v x) := by
  obtain ⟨R,hR,he⟩ := F.eq
  exact ⟨F.sh.neg,_,hR.add F.sh,fun x => by linarith only [he x,rel_sub_neg (v x)]⟩

theorem bound (hb : ∀ x ∈ Rect.W, v x + v (-x) ≤ -2 * Rect.D 1 x) : False := by
  obtain ⟨R,hR,he⟩ := F.eq
  exact no_local hR P.n.k.sh F.sh P.shifted he (.inl hb)

theorem affine (l : Form Y) (he : ∀ x ∈ Rect.W, rel (v x) = Rect.D 1 x + l x) : False := by
  obtain ⟨R,hR,hr⟩ := F.eq
  exact no_local hR P.n.k.sh F.sh P.shifted hr (.inr ⟨l,he⟩)

end Fits

theorem fits_p (hs : m.v.s = -1) : P.Fits P.n.p.d := by
  refine ⟨P.n.p.sh,_,P.n.A.sh.neg,fun x => ?_⟩
  have e := P.n.strong P.h P.low x
  rw [hs,P.n.h.closed P.hneg,P.n.k.fresh P.gn,P.n.p.fresh P.p0] at e
  linarith only [e]

structure Choice (f g : X → ℝ) where
  a : View z L f
  b : View z L g
  a' : View (-z) (-L) f
  b' : View (-z) (-L) g
  shf : Shallow f
  shg : Shallow g
  fa : 0 < f z
  gb : g z = 0
  negEq : ∀ x, P.n.j.out x + P.n.q.out x = a.out x + b.out x
  posEq : ∀ x, P.p.j.out x + P.p.q.out x = a'.out x + b'.out x

def first (hj : 0 < m.weakV z) (hq : m.weakZ z = 0) : P.Choice m.weakV m.weakZ :=
  ⟨P.n.j,P.n.q,P.p.j,P.p.q,m.shWeakV,m.shWeakZ,hj,hq,fun _ => rfl,fun _ => rfl⟩

def second (hq : 0 < m.weakZ z) (hj : m.weakV z = 0) : P.Choice m.weakZ m.weakV :=
  ⟨P.n.q,P.n.j,P.p.q,P.p.j,m.shWeakZ,m.shWeakV,hq,hj,fun _ => add_comm _ _,fun _ => add_comm _ _⟩

namespace Choice
variable {P} {f g : X → ℝ} (C : P.Choice f g)

theorem fits (hs : m.v.s = 1) : P.Fits C.b.d := by
  refine ⟨C.b.sh,_,P.n.B.sh.add C.a.sh,fun x => ?_⟩
  have e := P.n.weak P.h P.low x
  rw [hs,P.n.k.fresh P.gn,add_assoc,C.negEq,C.a.active C.fa,C.b.fresh C.gb] at e
  linarith only [e]

include C

theorem open_eq (h : 0 < f (-z)) :
    ∃ l : Form Y, ∀ x ∈ Rect.W, m.v.s*Rect.D 1 x = rel (C.b.d x) - C.b'.out x + l x := by
  obtain ⟨l,hl⟩ := P.weak_plane
  obtain ⟨a,ha⟩ := C.a.cmp C.a' C.shf
  refine ⟨l+a,fun x hx => ?_⟩
  have e := hl x hx
  have b := C.negEq x
  have c := C.posEq x
  rw [C.a.active C.fa,C.b.fresh C.gb] at b
  rw [C.a'.active h] at c
  rw [LinearMap.add_apply]
  linarith only [e,b,c,ha x]

theorem opens (h : 0 < f (-z)) : False := by
  obtain ⟨l,hl⟩ := C.open_eq h
  obtain ⟨a,ha⟩ := C.b.cmp C.b' C.shg
  have forbid (v : Y → ℝ) (k : Form Y)
      (he : ∀ x ∈ Rect.W, m.v.s*Rect.D 1 x = rel (v x) + k x)
      (hf : m.v.s = 1 → P.Fits v) : False := by
    rcases m.v.sign with hs|hs
    · apply (hf hs).affine (-k)
      intro x hx
      rw [LinearMap.neg_apply]
      have e := he x hx
      rw [hs] at e
      linarith only [e]
    · obtain ⟨x,hx,hp,hk⟩ := kernel_D k
      have e := he x hx
      rw [hs,hk] at e
      linarith only [e,hp,rel_nonneg (v x)]
  rcases lt_trichotomy (g (-z)) 0 with h'|h'|h'
  · refine forbid C.b.d l (fun x hx => ?_) C.fits
    simpa only [C.b'.closed h',sub_zero] using hl x hx
  · apply same_switch m.v.sign a l ha
    intro x hx
    simpa only [C.b'.fresh h'] using hl x hx
  · refine forbid (fun x => -C.b.d x) (l+a) (fun x hx => ?_) (fun hs => (C.fits hs).flip)
    have e := hl x hx
    rw [C.b'.active h'] at e
    rw [LinearMap.add_apply]
    linarith only [e,ha x,rel_sub_neg (C.b.d x)]

theorem plus (hs : m.v.s = 1) : False := by
  have h : f (-z) ≤ 0 := le_of_not_gt C.opens
  have eq : ∃ l : Form Y, ∀ x ∈ Rect.W, Rect.D 1 x ≤ -C.b'.out x + l x := by
    obtain ⟨l,hl⟩ := P.weak_plane'
    refine ⟨l,fun x hx => ?_⟩
    have e := hl x hx
    have b : 0 ≤ C.a'.out x := by
      rcases h.eq_or_lt with he|he
      · rw [C.a'.fresh he]; exact rel_nonneg _
      · rw [C.a'.closed he]
    rw [hs] at e
    linarith only [e,b,C.posEq x,rel_nonneg (P.n.p.d x)]
  obtain ⟨l,hl⟩ := eq
  have hg : 0 < g (-z) := by
    by_contra! he
    obtain ⟨x,hx,hp,he'⟩ := kernel_D l
    have e := hl x hx
    rw [he'] at e
    rcases he.eq_or_lt with he|he
    · rw [C.b'.fresh he] at e
      linarith only [e,hp,rel_nonneg (C.b'.d x)]
    · rw [C.b'.closed he] at e
      linarith only [e,hp]
  obtain ⟨a,ha⟩ := C.b.cmp C.b' C.shg
  apply (C.fits hs).bound
  intro x hx
  have e := hl x hx
  have e' := hl (-x) (Rect.W.neg_mem hx)
  have b := ha (-x)
  rw [map_neg] at b
  rw [C.b'.active hg] at e
  rw [C.b'.active hg,map_neg,← D_zero 1 hx] at e'
  linarith only [e,e',ha x,b]

end Choice

include P in
theorem minus_first (hs : m.v.s = -1) (hj : 0 < m.weakV z) (hq : m.weakZ z = 0) : False := by
  obtain ⟨l,hl⟩ := P.strong_plane
  let a : Form Y := -(l + t • m.v.b.comp L)
  have hh (x : Y) (hx : x ∈ Rect.W) : Rect.D 1 x ≤ -P.p.p.out x + a x := by
    have e := hl x hx
    have s := P.negative_sum x
    rw [hs] at e
    rw [P.n.j.active hj,P.n.q.fresh hq] at s
    change _ ≤ _ + -(l x + t*m.v.b (L x))
    linarith only [e,s,rel_nonneg (P.n.q.d x)]
  have hp : 0 < m.strongZ (-z) := by
    by_contra! he
    obtain ⟨x,hx,hb,ha⟩ := kernel_D a
    have e := hh x hx
    rw [ha] at e
    rcases he.eq_or_lt with he|he
    · rw [P.p.p.fresh he] at e
      linarith only [e,hb,rel_nonneg (P.p.p.d x)]
    · rw [P.p.p.closed he] at e
      linarith only [e,hb]
  obtain ⟨c,hc⟩ := P.n.p.cmp P.p.p m.shStrongZ
  apply (P.fits_p hs).bound
  intro x hx
  have e := hh x hx
  have e' := hh (-x) (Rect.W.neg_mem hx)
  have b := hc (-x)
  rw [map_neg] at b
  rw [P.p.p.active hp] at e
  rw [P.p.p.active hp,map_neg,← D_zero 1 hx] at e'
  linarith only [e,e',hc x,b]

end MaxFive.Twin.Static.Poles
end
end

/- ParZeroLast -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Static
open Rect

theorem rect_kernel {v : Y → ℝ} (hv : Shallow v)
    (hh : ∀ x, v x + v (-x) ≤ 0)
    (hf : Shallow (fun x => rel (v x))) (he : ¬∀ x, rel (v x) = 0) :
    ∃ x ∈ Rect.W, 0 < Rect.D 1 x ∧ v x = 0 ∧ v (-x) = 0 := by
  obtain ⟨l,hl⟩ := hf.odd
  push Not at he
  obtain ⟨y,hy⟩ := he
  have hp : 0 < v y := lt_of_not_ge fun e => hy (rel_of_nonpos e)
  have hpos : 0 < l y := by
    rw [← hl]
    simp only [rel_of_nonneg hp.le,rel_of_nonpos (show v (-y) ≤ 0 by linarith only [hp,hh y]),
      sub_zero,hp]
  have ker (x : Y) (hx : l x = 0) : v x = 0 := by
    have hn : 0 ≤ v x := by
      by_contra! he
      have hc : Continuous (fun a : ℝ => v (x + a • y)) :=
        hv.cont.comp (continuous_const.add (continuous_id.smul continuous_const))
      have ha := hc.continuousAt.eventually_lt_const (by simpa using he : v (x+(0:ℝ) • y) < 0)
      have hplus : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := eventually_mem_nhdsWithin
      obtain ⟨a,ha',ha⟩ := (hplus.and (ha.filter_mono nhdsWithin_le_nhds)).exists
      have hl' := hl (x + a • y)
      simp only [map_add,map_smul,hx,smul_eq_mul,rel_of_nonpos ha.le] at hl'
      linarith only [hl',mul_pos ha' hpos,rel_nonneg (v (-(x+a • y)))]
    have a := hl x
    simp only [hx,rel_of_nonneg hn,rel_of_nonpos (show v (-x) ≤ 0 by linarith only [hn,hh x])] at a
    linarith only [a]
  obtain ⟨x,hx,hp',hk⟩ := kernel_D l
  exact ⟨x,hx,hp',ker x hk,ker (-x) (by rw [map_neg,hk,neg_zero])⟩

namespace Poles
variable {m : Twin} {z : X} {L : Map} {t r : ℝ} (P : Poles m z L t r)
include P

theorem positive_total : Shallow (fun x => P.p.j.out x + P.p.q.out x) := by
  convert P.positive_flat.sub P.p.B.sh using 1
  funext x
  rw [Data.body,P.p.weak P.h P.high]
  ring

theorem even_switch (hj : m.weakV z = 0) (hj' : m.weakV (-z) = 0)
    (x : Y) : P.n.j.out x = P.p.j.out x := by
  have hr : 1-r = 0 :=
    (mul_eq_zero.mp (show (1-r)*m.v.b z = 0 by rw [← P.h.weakV_odd,hj,hj',sub_zero])).resolve_right
      P.neg.ne
  have he : ∀ w, m.weakV w - m.weakV (-w) = (0 : Form X) w := by
    intro w
    rw [P.h.weakV_odd,hr,zero_mul]
    rfl
  have hh := P.n.j.diff P.p.j he x
  rw [LinearMap.zero_apply] at hh
  rw [P.n.j.fresh hj,P.p.j.fresh hj',sub_eq_zero.mp hh]

theorem j_second_equal (hs : m.v.s = -1) (hj : m.weakV z = 0)
    (hq : 0 < m.weakZ z) (hj' : m.weakV (-z) = 0) : False := by
  have eq := P.even_switch hj hj'
  have hq' : m.weakZ (-z) = 0 := by
    have h := le_of_not_gt (P.disjoint hj hj')
    rcases h.eq_or_lt with e|e
    · exact e
    · exfalso
      apply P.nonflat
      apply P.n.flat_weak P.h P.low _ (P.n.q.shOut hq.ne')
      convert P.positive_total using 1
      funext x
      rw [eq,P.p.q.closed e,add_zero]
  have fit : P.Fits P.p.q.d := by
    refine ⟨P.p.q.sh,_,((P.n.B.sh.add P.n.q.sh).add P.positive_total).neg,fun x => ?_⟩
    have h := P.n.weak P.h P.low x
    rw [hs,P.n.k.fresh P.gn,P.n.q.active hq,eq] at h
    rw [P.p.q.fresh hq']
    linarith only [h]
  obtain ⟨l,hl⟩ := P.weak_plane
  obtain ⟨a,ha⟩ := P.n.q.cmp P.p.q m.shWeakZ
  apply fit.flip.affine (l+a)
  intro x hx
  have e := hl x hx
  rw [eq,P.n.q.active hq,P.p.q.fresh hq',hs] at e
  rw [LinearMap.add_apply]
  linarith only [e,ha x,rel_sub_neg (P.p.q.d x)]

theorem q_odd_bound (hj : m.weakV z = 0) (hq : 0 < m.weakZ z) (x : Y) :
    P.p.q.d x + P.p.q.d (-x) + rel (P.n.j.d x) + rel (P.n.j.d (-x)) +
    rel (P.n.p.d x) + rel (P.n.p.d (-x)) = 0 := by
  obtain ⟨a,ha⟩ := P.n.q.cmp P.p.q m.shWeakZ
  have hp := P.negative_sum x
  have hn := P.negative_sum (-x)
  have han := ha (-x)
  rw [map_neg] at han
  rw [P.n.j.fresh hj,P.n.q.active hq] at hp hn
  rw [map_neg,map_neg] at hn
  linarith only [hp,hn,ha x,han]

theorem q_closed (hs : m.v.s = -1) (hj : m.weakV z = 0)
    (hq : 0 < m.weakZ z) (hj' : m.weakV (-z) ≠ 0) : ∀ x, P.p.q.out x = 0 := by
  have hq' : m.weakZ (-z) ≤ 0 := le_of_not_gt (P.second hq hj).opens
  rcases hq'.eq_or_lt with hq'|hq'
  · suffices hv : ∀ x, rel (P.p.q.d x) = 0 by
      intro x
      rw [P.p.q.fresh hq',hv]
    by_contra hn
    have sh : Shallow (fun x => rel (P.p.q.d x)) := by
      convert P.positive_total.sub (P.p.j.shOut hj') using 1
      funext x
      rw [P.p.q.fresh hq',add_sub_cancel_left]
    have hb (x : Y) : P.p.q.d x + P.p.q.d (-x) ≤ 0 := by
      linarith only [P.q_odd_bound hj hq x,rel_nonneg (P.n.j.d x),rel_nonneg (P.n.j.d (-x)),
        rel_nonneg (P.n.p.d x),rel_nonneg (P.n.p.d (-x))]
    obtain ⟨x,hx,hp,hx',hx''⟩ := rect_kernel P.p.q.sh hb sh hn
    have h := P.q_odd_bound hj hq x
    rw [hx',hx''] at h
    obtain ⟨l,hl⟩ := P.weak_plane'
    have a := hl x hx
    have b := hl (-x) (Rect.W.neg_mem hx)
    rw [hs,P.p.q.fresh hq',hx',rel_of_nonpos le_rfl] at a
    rw [hs,P.p.q.fresh hq',hx'',rel_of_nonpos le_rfl,map_neg,← D_zero 1 hx] at b
    rcases hj'.lt_or_gt with e|e
    · rw [P.p.j.closed e] at a b
      linarith only [a,b,h,hp,rel_nonneg (P.n.j.d x),rel_nonneg (P.n.j.d (-x))]
    · obtain ⟨u,hu⟩ := P.n.j.cmp P.p.j m.shWeakV
      have c := hu (-x)
      rw [map_neg] at c
      rw [P.p.j.active e] at a b
      linarith only [a,b,h,hp,c,hu x,le_rel (P.n.j.d x),le_rel (P.n.j.d (-x))]
  · exact P.p.q.closed hq'

theorem high_active (hj' : 0 < m.weakV (-z)) (hq' : m.weakZ (-z) ≤ 0)
    (he : ∀ x, P.p.q.out x = 0) : False := by
  have hp : 0 < m.strongZ (-z) := by
    by_contra! hn
    have h := m.strong_weak_sum (-z)
    rw [rel_of_nonpos hn,rel_of_nonpos hq',P.h.static_balance,
      rel_of_nonneg P.hpos.le,rel_of_nonneg hj'.le] at h
    linarith only [h,P.h.weakV_eq (-z),mul_pos (sub_pos.mpr P.h.hi) P.pos]
  obtain ⟨a,ha⟩ := P.n.p.cmp P.p.p m.shStrongZ
  let k : Form Y := a + (r-t) • (m.v.b.comp (-L))
  have hk (x : Y) : P.n.p.d x = k x := by
    have p := P.p.strong P.h P.high x
    have q := P.p.weak P.h P.high x
    rw [P.p.h.active P.hpos,P.p.p.active hp] at p
    rw [P.p.j.active hj',he] at q
    change _ = a x + (r-t)*m.v.b ((-L) x)
    linarith only [p,q,P.p.AB P.h x,P.p.hj P.h x,ha x]
  apply P.nonflat
  apply P.n.flat_strong P.h P.low P.neg.ne
  convert Shallow.hinge k using 1
  funext x
  rw [P.n.p.fresh P.p0,hk]

theorem minus_second (hs : m.v.s = -1) (hj : m.weakV z = 0)
    (hq : 0 < m.weakZ z) : False := by
  rcases lt_trichotomy (m.weakV (-z)) 0 with e|e|e
  · obtain ⟨l,hl⟩ := P.weak_plane'
    apply (P.fits_p hs).affine l
    intro x hx
    have a := hl x hx
    rw [hs,P.p.j.closed e,P.q_closed hs hj hq e.ne] at a
    linarith only [a]
  · exact P.j_second_equal hs hj hq e
  · exact P.high_active e (le_of_not_gt (P.second hq hj).opens) (P.q_closed hs hj hq e.ne')

theorem impossible : False := by
  rcases m.v.sign with hs|hs
  · rcases P.split with ⟨hj,hq⟩|⟨hq,hj⟩
    · exact (P.first hj hq).plus hs
    · exact (P.second hq hj).plus hs
  · rcases P.split with ⟨hj,hq⟩|⟨hq,hj⟩
    · exact P.minus_first hs hj hq
    · exact P.minus_second hs hj hq

end Poles
end MaxFive.Twin.Static

namespace MaxFive.Twin.ParRange
open Static Rect
variable {m : Twin} {z : X} {L : Static.Map} {t r : ℝ} (h : m.ParRange 0 t r)
include h

private theorem aligned_neg (hz : m.v.b z < 0) (hb : m.u.b z = 0)
    (hd : ∀ x, m.u.b (L x) = 4*x.2.2) (hl : Ray z L peak5 (Rect.D 1))
    (hh : Ray (-z) (-L) peak5 (fun _ => 0)) : False := by
  obtain ⟨n⟩ := Data.get m z L
  obtain ⟨p⟩ := Data.get m (-z) (-L)
  exact (show Poles m z L t r from ⟨h,hl,hh,hz,hb,hd,n,p⟩).impossible

private theorem aligned (hz : m.v.b z ≠ 0) (hb : m.u.b z = 0)
    (hd : ∀ x, m.u.b (L x) = 4*x.2.2) (hl : Ray z L peak5 (Rect.D 1))
    (hh : Ray (-z) (-L) peak5 (fun _ => 0)) : False := by
  rcases hz.lt_or_gt with e|e
  · exact h.aligned_neg e hb hd hl hh
  · exact h.static_flipV.aligned_neg (by rw [m.flipV_b]; exact neg_neg_of_pos e) hb hd hl hh

theorem aligned_impossible (C : Chart m.oddData) (hz : m.v.b C.Z ≠ 0)
    (hb : m.u.b C.Z = 0) (hd : m.u.b C.D = 4 ∨ m.u.b C.D = -4) : False := by
  have hu (x : Y) : m.u.b (C.tri x) = x.2.2*m.u.b C.D := by
    rw [C.tri_eq,ParSlice.bu_x C h.face,hb,mul_zero,add_zero]
  have hp : Ray (- -C.Z) (-C.tri) peak5 (fun _ => 0) := by rw [neg_neg]; exact C.tri_pos
  have hn : m.v.b (-C.Z) ≠ 0 := by simpa using hz
  rcases hd with e|e
  · exact h.aligned hn (by rw [map_neg,hb,neg_zero])
      (fun x => by rw [hu,e,mul_comm]) C.tri_neg hp
  · exact h.static_flip.aligned hn (by rw [m.flip_b,map_neg,hb,neg_zero,neg_zero])
      (fun x => by rw [m.flip_b,hu,e]; ring) C.tri_neg hp

end MaxFive.Twin.ParRange
end
end


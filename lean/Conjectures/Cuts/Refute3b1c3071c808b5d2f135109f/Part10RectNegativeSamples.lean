import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part01Base
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part02HorizontalLocal
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part04SeamCoefficients
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part05HorizonPosAxis
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part08DupJumpAxis
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part09SliceForms

/- RectNegativeSamples -/
section
noncomputable section
namespace MaxFive.Rect.Neg

/-- The three fixed offsets on one side of the central plane. -/
structure Side where
  r : ℝ
  h : ℝ
  z : ℝ

def active (q x : ℝ) := if q = 0 then rel x else 0

theorem active_nonneg (q x : ℝ) : 0 ≤ active q x := by
  unfold active
  split
  · exact rel_nonneg _
  · exact le_rfl

/-- Four increments at a pair of antipodal points on the central plane.
The last head has the same base value at both points in this branch. -/
structure Sample (P N : Side) (m : ℝ) where
  u : ℝ
  v : ℝ
  w : ℝ
  q : ℝ
  pp : P.r + u = m + rel (P.h+v) + active q (P.z+w)
  pn : P.r - u = m + rel (P.h-v) + active q (P.z-w)
  np : N.r - u = -m + rel (N.h-v) + active q (N.z-w)
  nn : N.r + u = -m + rel (N.h+v) + active q (N.z+w)

def Covers (P : Side) (a : ℝ) := a ≤ P.r ∧ a ≤ P.r - P.h

namespace Sample

variable {P N : Side} {m a : ℝ} (s : Sample P N m)

include s in
theorem covers_left : Covers P m := by
  have hp := active_nonneg s.q (P.z + s.w)
  have hn := active_nonneg s.q (P.z - s.w)
  constructor
  · linarith only [s.pp,s.pn,hp,hn,rel_nonneg (P.h+s.v),rel_nonneg (P.h-s.v)]
  · linarith only [s.pp,s.pn,hp,hn,le_rel (P.h+s.v),le_rel (P.h-s.v)]

include s in
theorem covers_right : Covers N (-m) := by
  have hp := active_nonneg s.q (N.z + s.w)
  have hn := active_nonneg s.q (N.z - s.w)
  constructor
  · linarith only [s.np,s.nn,hp,hn,rel_nonneg (N.h+s.v),rel_nonneg (N.h-s.v)]
  · linarith only [s.np,s.nn,hp,hn,le_rel (N.h+s.v),le_rel (N.h-s.v)]

private theorem one_active {x y r : ℝ} (h : r = rel x + rel y)
    (hr : 0 < r) (hd : x+y < r) : x = r ∨ y = r := by
  rcases le_total 0 x with hx | hx
  · rw [rel_of_nonneg hx] at h
    rcases le_total 0 y with hy | hy
    · rw [rel_of_nonneg hy] at h
      exact (hd.ne h.symm).elim
    rw [rel_of_nonpos hy,add_zero] at h
    exact Or.inl h.symm
  rw [rel_of_nonpos hx,zero_add] at h
  rcases le_total 0 y with hy | hy
  · rw [rel_of_nonneg hy] at h
    exact Or.inr h.symm
  rw [rel_of_nonpos hy] at h
  exact (hr.ne h.symm).elim

theorem at_zero (ha : 0 < a) (hp : Covers P a) (hn : Covers N a) (he : P.h ≠ N.h) :
    s.q = 0 := by
  by_contra hq
  have h₁ := s.pp
  have h₂ := s.np
  have h₃ := s.pn
  have h₄ := s.nn
  simp only [active,ite_eq_right hq,add_zero] at h₁ h₂ h₃ h₄
  have hr : 0 < P.r + N.r := by linarith only [ha,hp.1,hn.1]
  have hd : P.h + N.h < P.r + N.r := by linarith only [ha,hp.2,hn.2]
  have h := one_active (x := P.h+s.v) (y := N.h-s.v)
    (by linarith only [h₁,h₂]) hr (by linarith only [hd])
  have h' := one_active (x := P.h-s.v) (y := N.h+s.v)
    (by linarith only [h₃,h₄]) hr (by linarith only [hd])
  rcases h with hl | hl <;> rcases h' with hh | hh
  · linarith only [hl,hh,hp.2,hn.1,ha]
  · exact he (by linarith only [hl,hh])
  · exact he (by linarith only [hl,hh])
  · linarith only [hl,hh,hp.1,hn.2,ha]

theorem sums (hz : s.q = 0) :
    imbalance P.h N.h s.v + imbalance P.z N.z s.w = 0 ∧
    total P.h s.v + total P.z s.w = 2*(P.r-m) ∧
    total N.h s.v + total N.z s.w = 2*(N.r+m) := by
  have h₁ := s.pp
  have h₂ := s.np
  have h₃ := s.pn
  have h₄ := s.nn
  simp only [active,ite_eq_left hz] at h₁ h₂ h₃ h₄
  unfold imbalance total
  refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]

theorem contradiction (ha : 0 < a) (he : P.h ≠ N.h)
    (s₁ : Sample P N a) (s₂ : Sample P N (-a)) : False := by
  have hp := s₁.covers_left
  have hn : Covers N a := by simpa using s₂.covers_right
  obtain ⟨h₁,p₁,n₁⟩ := s₁.sums (s₁.at_zero ha hp hn he)
  obtain ⟨h₂,p₂,n₂⟩ := s₂.sums (s₂.at_zero ha hp hn he)
  exact cannot_reverse h₁ h₂ (by linarith only [ha,p₁,p₂]) (by linarith only [ha,n₁,n₂])

end Sample
end MaxFive.Rect.Neg
end
end

/- RectNegativeEven -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.Rect.Neg
open Horizontal (Plane axis across value Fits)

private def chart (a : ℝ) : Plane →ₗ[ℝ] Y where
  toFun x := ((x 1 + x 2)/2,(x 1 - x 2)/2,x 0/a)
  map_add' x y := by
    ext <;> simp <;> ring
  map_smul' c x := by
    ext <;> simp <;> ring

private theorem chart_value {a : ℝ} (ha : 0 < a) (s t : ℝ) :
    value 0 0 0 s t = D a (chart a ![1,s,t]) - D a (-(chart a ![1,s,t])) := by
  have hs : (s+t)/2 + (s-t)/2 = s := by ring
  have ht : (s+t)/2 - (s-t)/2 = t := by ring
  have hn : -((s+t)/2) + -((s-t)/2) = -s := by ring
  have hm : -((s+t)/2) - -((s-t)/2) = -t := by ring
  have hp : 0 ≤ max (1+|s|) (-1+|t|) :=
    (add_nonneg zero_le_one (abs_nonneg _)).trans (le_max_left _ _)
  have hq : 0 ≤ max (-1+|s|) (1+|t|) :=
    (add_nonneg zero_le_one (abs_nonneg _)).trans (le_max_right _ _)
  unfold value
  simp only [zero_mul,zero_add,neg_zero,sub_zero,max_eq_left hp,max_eq_left hq]
  change _ = max (|(s+t)/2 + (s-t)/2| + a * (1/a)) (|(s+t)/2 - (s-t)/2| - a * (1/a))
    - max (|-((s+t)/2) + -((s-t)/2)| + a * -(1/a)) (|-((s+t)/2) - -((s-t)/2)| - a * -(1/a))
  rw [hs,ht,hn,hm,abs_neg,abs_neg,mul_neg,mul_div_cancel₀ _ ha.ne']
  simp only [sub_eq_add_neg,neg_neg,add_comm]

private theorem no_one_sign {E : Plane → ℝ} {k b : ℝ}
    (hk : 0 < k) (hf : Shallow E) (he : ∀ y, E (-y) = E y)
    (h : Fits 0 0 0 k b E)
    (hs : (∀ y : Plane, y 0 = 0 → E y ≤ 0) ∨ (∀ y : Plane, y 0 = 0 → 0 ≤ E y)) :
    False := by
  have hj := Horizontal.seam_jet_of_diff (by norm_num) (by norm_num) hk hf h he
  have hz := Horizontal.seam_zero_of_diff (by norm_num) (by norm_num) hk hf h
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,h₁,h₂⟩ := (hp.and ((hj across).and (hj (-across)))).exists
  change E (axis + t • across) = E axis + t * (0 + 1) at h₁
  change E (axis + t • -across) = E axis + t * (-0 + -1) at h₂
  rcases hs with hn | hu
  · have h₀ := hn (axis + t • across) (by simp [axis,across])
    linarith only [h₀,h₁,hz,ht]
  · have h₀ := hu (axis + t • -across) (by simp [axis,across])
    linarith only [h₀,h₂,hz,ht]

variable {a : ℝ} (M : Mixed a (-1))

/-- The vanishing horizontal odd part leaves one possibly active clipping term.
Its transverse crossing contradicts the nonpositive boundary values. -/
theorem even_impossible (ha : 0 < a) {b f : ℝ}
    (hr : ∀ x, M.R x - M.R (-x) = 2*b*x.2.2)
    (hh : ∀ x, M.H x = M.H (-x))
    (hz : ∀ x, M.Z x - M.Z (-x) = 2*f*x.2.2) : False := by
  let E : Plane → ℝ := fun y => (M.Z (chart a y) + M.Z (-chart a y))/2
  have hE : Shallow E := by
    convert ((M.shZ.comp (chart a)).add (M.shZ.comp (-chart a))).mul (1/2) using 1
    funext y
    rw [LinearMap.neg_apply]
    unfold E
    ring
  have he (y : Plane) : E (-y) = E y := by
    unfold E
    rw [map_neg,neg_neg,add_comm]
  have hn (y : Plane) (hy : y 0 = 0) : E y ≤ 0 := by
    let p := (y 1 + y 2)/2
    let q := (y 1 - y 2)/2
    change (M.Z (p,q,y 0/a) + M.Z (-p,-q,-(y 0/a)))/2 ≤ 0
    rw [hy,zero_div,neg_zero]
    exact div_nonpos_of_nonpos_of_nonneg (add_nonpos (M.z0 p q) (M.z0 (-p) (-q))) (by norm_num)
  let k := f/a
  let L := 2*b/a - k
  have ho (s t : ℝ) : value 0 0 0 s t = L - psi (E ![1,s,t]) k := by
    let x := chart a ![1,s,t]
    have ht : x.2.2 = 1/a := rfl
    have hZ : M.Z x - M.Z (-x) = 2*k := by rw [hz,ht]; unfold k; ring
    have hR : M.R x - M.R (-x) = 2*b/a := by rw [hr,ht]; ring
    have hp : M.Z x = E ![1,s,t] + k := by
      change M.Z x = (M.Z x + M.Z (-x))/2 + k
      linarith only [hZ]
    have hq : M.Z (-x) = E ![1,s,t] - k := by
      change M.Z (-x) = (M.Z x + M.Z (-x))/2 - k
      linarith only [hZ]
    rw [chart_value ha]
    change D a x - D a (-x) = _
    rw [M.eq x,M.eq (-x),hh x,hp,hq]
    unfold L
    linarith only [hR,rel_odd (E ![1,s,t]) k]
  rcases lt_trichotomy k 0 with hneg | hzero | hpos
  · refine no_one_sign (b := L) (neg_pos.mpr hneg) hE he ?_ (Or.inl hn)
    intro s t
    rw [ho,psi_neg_right,sub_eq_add_neg]
  · have h₀ := ho 0 0
    have h₁ := ho 3 0
    norm_num [value,hzero] at h₀ h₁
    linarith
  · refine no_one_sign (b := L) hpos hE.neg (fun y => by rw [he]) ?_
      (Or.inr fun y hy => neg_nonneg.mpr (hn y hy))
    intro s t
    rw [ho,psi_neg_left,sub_eq_add_neg]

end MaxFive.Rect.Neg
end
end

/- RectNegativeFlat -/
section
noncomputable section
open Finset Filter
open scoped Topology

namespace MaxFive.Rect.Neg

variable {a : ℝ} (M : Mixed a (-1))

theorem read_R {x : Y} (hx : x ∈ W) : M.R x = D a x := by
  rcases x with ⟨u,v,t⟩
  have he : t = 0 := hx
  rw [he]
  exact M.r0 _ _

theorem read_H {x : Y} (hx : x ∈ W) : M.H x = 0 := by
  rcases x with ⟨u,v,t⟩
  have he : t = 0 := hx
  rw [he]
  exact M.h0 _ _

theorem read_Z {x : Y} (hx : x ∈ W) : M.Z x ≤ 0 := by
  rcases x with ⟨u,v,t⟩
  have he : t = 0 := hx
  rw [he]
  exact M.z0 _ _

theorem R_on (x : Y) (hx : x ∈ W) : M.R x = M.R (-x) := by
  rw [read_R M hx,read_R M (W.neg_mem hx),D_zero a hx]

theorem H_on (x : Y) (hx : x ∈ W) : M.H x = M.H (-x) := by
  rw [read_H M hx,read_H M (W.neg_mem hx)]

theorem eq_R : M.R = fun x => D a x + rel (M.H x) + rel (M.Z x) := by
  funext x
  linarith only [M.eq x]

private theorem active_spike {x : Y} {p n : ℝ} (hx : x ∈ W)
    (hz : Spike M.Z x p n) :
    Spike (fun u => rel (M.Z u)) x (active (M.Z x) p) (active (M.Z x) n) := by
  rcases (read_Z M hx).eq_or_lt with hs | hs
  · simpa only [active,ite_eq_left hs] using hz.rel_of_zero hs
  · simpa only [active,ite_eq_right hs.ne] using hz.rel_of_neg hs

private theorem equations {x : Y} {p rp rn hp hn zp zn : ℝ} (hx : x ∈ W)
    (hd : Spike (D a) x p (-p)) (hr : Spike M.R x rp rn)
    (hh : Spike M.H x hp hn) (hz : Spike M.Z x zp zn) :
    rp = p + rel hp + active (M.Z x) zp ∧ rn = -p + rel hn + active (M.Z x) zn := by
  rw [eq_R M] at hr
  exact hr.unique ((hd.add (hh.rel_of_zero (read_H M hx))).add (active_spike M hx hz))

private theorem samples {r b h c z f : ℝ} {S T U : Finset (Form Y)}
    (symm : ∀ x, x ∈ W → M.Z x = M.Z (-x))
    (hr : ∀ x, GeneralPoint W S x → ∃ d, TwinSpike M.R x r b d)
    (hh : ∀ x, GeneralPoint W T x → ∃ d, TwinSpike M.H x h c d)
    (hz : ∀ x, GeneralPoint W U x → ∃ d, TwinSpike M.Z x z f d)
    (p : ℝ) (hp : p = a ∨ p = -a) :
    Nonempty (Sample ⟨r+b,h+c,z+f⟩ ⟨r-b,h-c,z-f⟩ p) := by
  classical
  obtain ⟨x,hx,hd,hnd⟩ := regularSpot a (S ∪ (T ∪ U)) p hp
  obtain ⟨u,hu⟩ := hr x (hx.mono subset_union_left)
  obtain ⟨v,hv⟩ := hh x (hx.mono (subset_union_left.trans subset_union_right))
  obtain ⟨w,hw⟩ := hz x (hx.mono (subset_union_right.trans subset_union_right))
  obtain ⟨a₁,b₁⟩ := equations M hx.mem hd hu.pos hv.pos hw.pos
  obtain ⟨a₂,b₂⟩ := equations M hx.neg.mem hnd hu.neg hv.neg hw.neg
  rw [← symm x hx.mem] at a₂ b₂
  exact ⟨⟨u,v,w,M.Z x,a₁,a₂,b₁,b₂⟩⟩

/-- Symmetry of the last head on the boundary already yields a contradiction.
Its common value may be negative at the selected directions. -/
theorem symmetric_impossible (ha : 0 < a) (symm : ∀ x, x ∈ W → M.Z x = M.Z (-x)) :
    False := by
  obtain ⟨r,b,S,hr,hro⟩ := spikes M.shR
  obtain ⟨h,c,T,hh,hho⟩ := spikes M.shH
  obtain ⟨z,f,U,hz,hzo⟩ := spikes M.shZ
  by_cases he : h+c = h-c
  · exact even_impossible M ha (hro (R_on M))
      (fun x => sub_eq_zero.mp (by rw [hho (H_on M),show c = 0 by linarith only [he],mul_zero,zero_mul]))
      (hzo symm)
  obtain ⟨s₁⟩ := samples M symm hr hh hz a (Or.inl rfl)
  obtain ⟨s₂⟩ := samples M symm hr hh hz (-a) (Or.inr rfl)
  exact Sample.contradiction ha he s₁ s₂

end MaxFive.Rect.Neg
end
end

/- RectNegativeOrder -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.Rect.Neg

def P : Form Y where
  toFun x := x.1 + x.2.1
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add]; ring
  map_smul' r x := by simp [mul_add]

def Q : Form Y where
  toFun x := x.1 - x.2.1
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add]; ring
  map_smul' r x := by simp [mul_sub]

theorem D_apply (a : ℝ) (x : Y) :
    D a x = max (|P x| + a * height x) (|Q x| - a * height x) := rfl

theorem D_neg (a : ℝ) (x : Y) :
    D a (-x) = max (|P x| - a * height x) (|Q x| + a * height x) := by
  rw [D_apply,map_neg,map_neg,map_neg,abs_neg,abs_neg,mul_neg,sub_neg_eq_add,sub_eq_add_neg]

theorem near_left {x : Y} (a : ℝ) (hx : x ∈ W) (hl : |Q x| < |P x|) :
    ∀ᶠ y in 𝓝 x, D a y = |P y| + a * height y ∧ D a (-y) = |P y| - a * height y := by
  have h : height x = 0 := hx
  have hp := P.continuous_of_finiteDimensional.abs
  have hq := Q.continuous_of_finiteDimensional.abs
  have ht := (continuous_const (y := a)).mul height.continuous_of_finiteDimensional
  filter_upwards [(isOpen_lt (hq.sub ht) (hp.add ht)).mem_nhds
      (show |Q x| - a * height x < |P x| + a * height x by simpa [h] using hl),
      (isOpen_lt (hq.add ht) (hp.sub ht)).mem_nhds
      (show |Q x| + a * height x < |P x| - a * height x by simpa [h] using hl)] with y hy hz
  rw [D_apply,D_neg]
  exact ⟨max_eq_left (le_of_lt hy),max_eq_left (le_of_lt hz)⟩

theorem near_right {x : Y} (a : ℝ) (hx : x ∈ W) (hr : |P x| < |Q x|) :
    ∃ A : Form Y, ∀ᶠ y in 𝓝 x, D a y = A y ∧ D a (-y) = A y + 2*a*height y := by
  have h : height x = 0 := hx
  have hp := P.continuous_of_finiteDimensional.abs
  have hq := Q.continuous_of_finiteDimensional.abs
  have ht := (continuous_const (y := a)).mul height.continuous_of_finiteDimensional
  have hs : ∃ B : Form Y, ∀ᶠ y in 𝓝 x, |Q y| = B y := by
    rcases lt_or_gt_of_ne (abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) hr)) with hn | hu
    · exact ⟨-Q, (Q.continuous_of_finiteDimensional.continuousAt.eventually
        (eventually_lt_nhds hn)).mono fun _ hy => abs_of_neg hy⟩
    · exact ⟨Q, (Q.continuous_of_finiteDimensional.continuousAt.eventually
        (eventually_gt_nhds hu)).mono fun _ hy => abs_of_pos hy⟩
  obtain ⟨B,hb⟩ := hs
  refine ⟨B - a • height,?_⟩
  filter_upwards [(isOpen_lt (hp.add ht) (hq.sub ht)).mem_nhds
      (show |P x| + a * height x < |Q x| - a * height x by simpa [h] using hr),
      (isOpen_lt (hp.sub ht) (hq.add ht)).mem_nhds
      (show |P x| - a * height x < |Q x| + a * height x by simpa [h] using hr),hb] with y hy hz he
  change |P y| + a * height y < |Q y| - a * height y at hy
  change |P y| - a * height y < |Q y| + a * height y at hz
  rw [D_apply,D_neg,max_eq_right (le_of_lt hy),max_eq_right (le_of_lt hz),he,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  exact ⟨rfl,by ring⟩

structure Upper (a : ℝ) (U : Y → ℝ) (p : ℝ) : Prop where
  sh : Shallow U
  base : ∀ x, x ∈ W → U x = D a x
  bound : ∀ x, D a x ≤ U x
  odd : ∀ x, U x - U (-x) = p * height x

structure Frame (a : ℝ) (Z U V : Y → ℝ) (p q : ℝ) : Prop where
  left : Upper a U p
  right : Upper a V q
  le : p ≤ q
  eq : ∀ x, min (U x) (V x) = D a x + rel (Z x)

variable {a : ℝ} (M : Mixed a (-1))

private theorem make_upper {U : Y → ℝ} (hu : Shallow U)
    (hb : ∀ x, x ∈ W → U x = D a x) (hl : ∀ x, D a x ≤ U x) : ∃ p, Upper a U p := by
  obtain ⟨_,p,_,_,ho⟩ := spikes hu
  refine ⟨2*p,hu,hb,hl,ho ?_⟩
  intro x hx
  rw [hb _ hx,hb _ (W.neg_mem hx),D_zero a hx]

theorem make_frame : ∃ U V p q, Frame a M.Z U V p q := by
  let V := fun x => M.R x - M.H x
  obtain ⟨p,hp⟩ := make_upper M.shR (fun _ h => read_R M h) (fun x => by
    rw [eq_R M]
    linarith only [rel_nonneg (M.H x),rel_nonneg (M.Z x)])
  obtain ⟨q,hq⟩ := make_upper (M.shR.sub M.shH)
    (a := a) (fun _ h => by rw [read_R M h,read_H M h,sub_zero]) (fun x => by
      rw [eq_R M]
      linarith only [le_rel (M.H x),rel_nonneg (M.Z x)])
  have hr : ∀ x, min (M.R x) (V x) = D a x + rel (M.Z x) := by
    intro x
    dsimp only [V]
    rcases le_total (M.H x) 0 with hh | hh
    · rw [min_eq_left (by linarith only [hh] : M.R x ≤ M.R x - M.H x)]
      simp only [eq_R M,rel_of_nonpos hh,add_zero]
    · rw [min_eq_right (by linarith only [hh] : M.R x - M.H x ≤ M.R x)]
      simp only [eq_R M,rel_of_nonneg hh]
      ring
  rcases le_total p q with h | h
  · exact ⟨_,_,_,_,hp,hq,h,hr⟩
  · exact ⟨_,_,_,_,hq,hp,h,fun x => (min_comm _ _).trans (hr x)⟩

theorem left_witness (d : ℝ) (hd : d ≠ 0)
    (hz : M.Z (d,-d,0) < M.Z (-(d,-d,0))) :
    ∃ x, x ∈ W ∧ |Q x| < |P x| ∧ M.Z x < 0 := by
  obtain ⟨l,hl⟩ := M.shZ.odd
  let x : Y := (3*d,d,0)
  let y : Y := (-d,-3*d,0)
  have he : x + y = (2 : ℝ) • ((d,-d,0) : Y) := by
    ext <;> simp [x,y] <;> ring
  have hn : l x + l y < 0 := by
    rw [← map_add,he,map_smul,smul_eq_mul,← hl]
    linarith only [hz]
  have hs : ∀ b, b ∈ W → l b < 0 → M.Z b < 0 := by
    intro b hb ht
    linarith only [read_Z M (W.neg_mem hb),hl b,ht]
  rcases lt_or_ge (l x) 0 with h | h
  · refine ⟨x,rfl,?_,hs x rfl h⟩
    change |3*d-d| < |3*d+d|
    rw [show 3*d-d=2*d by ring,show 3*d+d=4*d by ring,abs_mul,abs_mul]
    norm_num
    linarith only [abs_pos.mpr hd]
  · refine ⟨y,rfl,?_,hs y rfl (by linarith only [h,hn])⟩
    change |-d - -3*d| < |-d + -3*d|
    rw [show -d - -3*d=2*d by ring,show -d + -3*d= -4*d by ring,abs_mul,abs_mul]
    norm_num
    linarith only [abs_pos.mpr hd]

variable {Z U V : Y → ℝ} {p q : ℝ}

theorem Frame.large (F : Frame a Z U V p q) (hs : Shallow Z)
    {x : Y} (hx : x ∈ W) (hl : |Q x| < |P x|) (hz : Z x < 0) : 2*a ≤ q := by
  have hn := hs.cont.continuousAt.eventually (eventually_lt_nhds hz)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,h₁,h₂,h₃⟩ := (hp.and ((HorizonPos.ray x (-e)).eventually
    (hn.and (near_left a hx hl)))).exists
  let y := x + t • (-e)
  have hy : height y = -t := by
    dsimp only [y]
    rw [map_add,map_smul,map_neg,show height x = 0 from hx,
      show height e = 1 from rfl,smul_eq_mul]
    ring
  have he : min (U y) (V y) = D a y := by rw [F.eq,rel_of_nonpos h₁.le,add_zero]
  have hb : D a (-y) + q * height y ≤ D a y := by
    rw [← he]
    apply le_min
    · linarith only [F.left.odd y,F.left.bound (-y),mul_le_mul_of_nonpos_right F.le
        (show height y ≤ 0 by rw [hy]; exact neg_nonpos.mpr ht.le)]
    · linarith only [F.right.odd y,F.right.bound (-y)]
  change D a y = |P y| + a * height y at h₂
  change D a (-y) = |P y| - a * height y at h₃
  rw [h₂,h₃,hy] at hb
  exact le_of_mul_le_mul_right (by linarith only [hb] : 2*a*t ≤ q*t) ht

end MaxFive.Rect.Neg
end
end

/- RectNegativeLocal -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Rect.Neg
open Four HorizonPos

variable {a p q c : ℝ} {Z U V : Y → ℝ} {x z : Y} {A : Form Y}

theorem positive_small : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin

private theorem upper_local (hU : Upper a U p) (hz : z ∈ W)
    (h₀ : U z = A z)
    (hd : ∀ᶠ y in 𝓝 z, 0 < height y → U y = A y) :
    ∃ c : ℝ, ∀ᶠ y in 𝓝 z, U y = A y + c * rel (-height y) := by
  obtain ⟨J,hj,hs⟩ := hU.sh.jet z
  have hne : -height ≠ 0 := by
    intro he
    have hn := LinearMap.congr_fun he e
    change -(1 : ℝ) = 0 at hn
    norm_num at hn
  have he : ∀ v, (-height) v < 0 → J v = A v := by
    intro v hv
    have hv' : 0 < height v := neg_neg_iff_pos.mp hv
    obtain ⟨t,ht,hu,hw⟩ := (positive_small.and ((hj v).and ((ray z v).eventually hd))).exists
    have hw' := hw (by rw [map_add,map_smul,smul_eq_mul,show height z = 0 from hz,zero_add]
                       exact mul_pos ht hv')
    rw [hu,h₀,map_add,map_smul,smul_eq_mul] at hw'
    exact mul_left_cancel₀ ht.ne' (add_left_cancel hw')
  obtain ⟨c,hc⟩ := hs.eq_add_hinge_of_halfspace (Shallow.lin A) (-height) hne he
  refine ⟨c,?_⟩
  filter_upwards [hU.sh.jet_local hj] with y hy
  rw [hy,h₀,hc,LinearMap.neg_apply,map_sub,map_sub,show height z = 0 from hz,sub_zero]
  ring

private theorem kink_high (hU : Upper a U p) (hx : x ∈ W) (hd : D a x = |P x|)
    (t : ℝ) : (2*a-p)*t ≤ kink U x e t := by
  have hu : |P (x + t • e)| + a * height (x + t • e) ≤ U (x + t • e) :=
    (le_max_left _ _).trans (hU.bound _)
  have hv : |P (-(x + (-t) • e))| + a * height (-(x + (-t) • e)) ≤ U (-(x + (-t) • e)) :=
    (le_max_left _ _).trans (hU.bound _)
  have ho := hU.odd (x + (-t) • e)
  have hp : P e = 0 := by change (0 : ℝ) + 0 = 0; ring
  simp only [map_neg,map_add,map_smul,smul_eq_mul,hp,mul_zero,add_zero,zero_add,
    show height x = 0 from hx,show height e = 1 from rfl,mul_one,neg_neg,abs_neg] at hu hv ho
  rw [kink,hU.base x hx,hd]
  linarith only [hu,hv,ho]

private theorem kink_formula (hz : z ∈ W)
    (hl : ∀ᶠ y in 𝓝 z, U y = A y + c * rel (-height y)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, kink U z e t = c*t := by
  filter_upwards [positive_small,(ray z e).eventually hl,(ray z (-e)).eventually hl]
    with t ht hu hv
  rw [smul_neg,← neg_smul] at hv
  rw [kink,hu,hv,hl.self_of_nhds]
  simp only [map_add,map_smul,smul_eq_mul,show height z = 0 from hz,
    show height e = 1 from rfl,mul_one,zero_add,neg_neg,neg_zero,
    rel_of_nonpos (neg_nonpos.mpr ht.le),rel_of_nonneg ht.le,rel_of_nonpos (le_refl 0)]
  ring

theorem Upper.jump (hU : Upper a U p) (hz : z ∈ W)
    (hl : ∀ᶠ y in 𝓝 z, U y = A y + c * rel (-height y))
    (hx : x ∈ W) (hd : |Q x| < |P x|) : 2*a ≤ c+p := by
  obtain ⟨r,hu,hv,hw⟩ := ((kink_exchange hU.sh z x e).and
    (((ray z x).eventually hl.eventually_nhds).and
    ((ray x z).eventually (near_left a hx hd)))).exists
  have hx' : x + r • z ∈ W := W.add_mem hx (W.smul_mem r hz)
  have hz' : z + r • x ∈ W := W.add_mem hz (W.smul_mem r hx)
  obtain ⟨t,ht,hk,hj⟩ := (positive_small.and (hu.and (kink_formula hz' hv))).exists
  have h₀ := hw.1
  rw [show height (x + r • z) = 0 from hx',mul_zero,add_zero] at h₀
  have hb := kink_high hU hx' h₀ t
  rw [← hk,hj] at hb
  have hc := le_of_mul_le_mul_right hb ht
  linarith only [hc]

theorem Frame.touch (F : Frame a Z U V p q) (ha : 0 < a) (hq : 2*a ≤ q)
    (hz : z ∈ W) (hs : Shallow Z) (hn : Z z < 0)
    (hd : ∀ᶠ y in 𝓝 z, D a y = A y ∧ D a (-y) = A y + 2*a*height y) :
    p ≤ -2*a ∧ ∃ c : ℝ, ∀ᶠ y in 𝓝 z, U y = A y + c * rel (-height y) := by
  have ht : ∀ᶠ y in 𝓝 z, 0 < height y → U y = A y := by
    filter_upwards [hs.cont.continuousAt.eventually (eventually_lt_nhds hn),hd] with y hy he
    intro h
    have heq := F.eq y
    rw [rel_of_nonpos hy.le,add_zero,he.1] at heq
    have hgt : A y < V y := by
      have hu := F.right.bound (-y)
      rw [he.2] at hu
      linarith only [hu,F.right.odd y,mul_pos ha h,mul_le_mul_of_nonneg_right hq h.le]
    rcases le_total (U y) (V y) with h₁ | h₁
    · rwa [min_eq_left h₁] at heq
    · rw [min_eq_right h₁] at heq
      exact False.elim (hgt.ne' heq)
  refine ⟨?_,upper_local F.left hz ((F.left.base z hz).trans hd.self_of_nhds.1) ht⟩
  obtain ⟨r,hr,hu,hv⟩ := (positive_small.and ((ray z e).eventually (ht.and hd))).exists
  have h : height (z + r • e) = r := by
    rw [map_add,map_smul,smul_eq_mul,show height z = 0 from hz,
      show height e = 1 from rfl,mul_one,zero_add]
  have hb := F.left.bound (-(z + r • e))
  have ho := F.left.odd (z + r • e)
  rw [hv.2,h] at hb
  rw [hu (h.symm ▸ hr),h] at ho
  exact le_of_mul_le_mul_right (by linarith only [ho,hb] : p*r ≤ -2*a*r) hr

end MaxFive.Rect.Neg
end
end

/- RectNegativeFace -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Rect.Neg
open Four HorizonPos

variable {a p q c : ℝ} {Z U V : Y → ℝ} {z : Y} {A : Form Y}

def FlatAbove (f : Y → ℝ) (x : Y) : Prop :=
  ∃ L : Form Y, ∀ᶠ y in 𝓝 x, 0 < height y → f y = L y

private theorem min_affine {A b c t : ℝ} (ht : 0 < t) :
    min (A+b*t) (A+c*t) = A + min b c * t := by
  rcases le_total b c with h | h
  · rw [min_eq_left h,min_eq_left (add_le_add_right (mul_le_mul_of_nonneg_right h ht.le) _)]
  · rw [min_eq_right h,min_eq_right (add_le_add_right (mul_le_mul_of_nonneg_right h ht.le) _)]

private theorem opposite_point (F : Frame a Z U V p q) (ha : 0 < a) (hq : 2*a ≤ q)
    (hc : 0 < c) (hj : 2*a ≤ c+p)
    {y : Y} (hy : 0 < height y) (hn : Z (-y) < 0)
    (hd : D a (-y) = A (-y) ∧ D a (- -y) = A (-y) + 2*a*height (-y))
    (hu : U (-y) = A (-y) + c * rel (-height (-y))) :
    U y = (-A + (c+p) • height) y ∧ V y = (-A + q • height) y ∧
    Z y = ((min (c+p) q + 2*a) • height) y := by
  rw [map_neg,map_neg,neg_neg,rel_of_nonneg hy.le] at hu
  have hm := F.eq (-y)
  rw [rel_of_nonpos hn.le,add_zero,hd.1,map_neg] at hm
  have hv : V (-y) = -A y := by
    rcases le_total (V (-y)) (U (-y)) with h | h
    · rwa [min_eq_right h] at hm
    · rw [min_eq_left h] at hm
      linarith only [hu,hm,mul_pos hc hy]
  have hu' : U y = -A y + (c+p) * height y := by linarith only [hu,F.left.odd y]
  have hv' : V y = -A y + q * height y := by linarith only [hv,F.right.odd y]
  refine ⟨hu',hv',?_⟩
  have he := F.eq y
  have hD := hd.2
  rw [neg_neg,map_neg,map_neg] at hD
  rw [hu',hv',min_affine hy,hD] at he
  have hZ : 0 < rel (Z y) := by
    linarith only [he,mul_le_mul_of_nonneg_right (le_min hj hq) hy.le,mul_pos ha hy]
  have hz : 0 ≤ Z y := by
    by_contra! h
    rw [rel_of_nonpos h.le] at hZ
    exact lt_irrefl _ hZ
  rw [rel_of_nonneg hz] at he
  rw [LinearMap.smul_apply,smul_eq_mul]
  linarith only [he]

theorem Frame.opposite (F : Frame a Z U V p q) (ha : 0 < a) (hq : 2*a ≤ q)
    (hs : Shallow Z) (hz : z ∈ W) (hn : Z z < 0) (hr : |P z| < |Q z|)
    {x : Y} (hx : x ∈ W) (hl : |Q x| < |P x|) :
    FlatAbove U (-z) ∧ FlatAbove V (-z) ∧ FlatAbove Z (-z) := by
  obtain ⟨A,hd⟩ := near_right a hz hr
  obtain ⟨hp,c,hu⟩ := F.touch ha hq hz hs hn hd
  have hj := F.left.jump hz hu hx hl
  have hc : 0 < c := by linarith only [hj,hp,ha]
  have hn' := hs.cont.continuousAt.eventually (eventually_lt_nhds hn)
  have hneg : Tendsto (fun y : Y => -y) (𝓝 (-z)) (𝓝 z) := by
    simpa using continuous_neg.tendsto (-z)
  have he : ∀ᶠ y in 𝓝 (-z), 0 < height y →
      U y = (-A + (c+p) • height) y ∧ V y = (-A + q • height) y ∧
      Z y = ((min (c+p) q + 2*a) • height) y := by
    filter_upwards [hneg.eventually hn',hneg.eventually hd,hneg.eventually hu] with y h₁ h₂ h₃
    exact fun hy => opposite_point F ha hq hc hj hy h₁ h₂ h₃
  exact ⟨⟨_,he.mono fun _ h t => (h t).1⟩,⟨_,he.mono fun _ h t => (h t).2.1⟩,
    ⟨_,he.mono fun _ h t => (h t).2.2⟩⟩

theorem FlatAbove.transport (h : FlatAbove U z) (hu : Shallow U) (hz : z ∈ W)
    {w : Y} (hw : w ∈ W) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0, kink U (e + r • z) w t = 0 := by
  obtain ⟨L,hl⟩ := h
  filter_upwards [positive_small,kink_exchange hu e z w,
    (ray z e).eventually hl.eventually_nhds] with r hr he hd
  have hp : 0 < height (z + r • e) := by
    rw [map_add,map_smul,show height z = 0 from hz,show height e = 1 from rfl,
      smul_eq_mul,mul_one,zero_add]
    exact hr
  have ht : ∀ u : ℝ, 0 < height (z + r • e + u • w) := fun u => by
    rw [map_add,map_smul,smul_eq_mul,show height w = 0 from hw,mul_zero,add_zero]
    exact hp
  filter_upwards [he,(ray (z + r • e) w).eventually hd,
    (ray (z + r • e) (-w)).eventually hd] with t hk h₁ h₂
  rw [smul_neg,← neg_smul] at h₂
  rw [hk,kink,h₁ (ht t),h₂ (ht (-t)),hd.self_of_nhds hp]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

end MaxFive.Rect.Neg
end
end

/- RectNegativeLine -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Rect.Neg
open Four HorizonPos

variable {a p q t : ℝ} {Z U V : Y → ℝ} {x z w : Y}

private theorem convex_rel (hz : kink Z x w t = 0) :
    2 * rel (Z x) ≤ rel (Z (x+t • w)) + rel (Z (x+(-t) • w)) := by
  rw [kink] at hz
  rcases le_total (Z x) 0 with h | h
  · rw [rel_of_nonpos h]
    linarith only [rel_nonneg (Z (x+t • w)),rel_nonneg (Z (x+(-t) • w))]
  · rw [rel_of_nonneg h]
    linarith only [hz,le_rel (Z (x+t • w)),le_rel (Z (x+(-t) • w))]

theorem Frame.concave (F : Frame a Z U V p q)
    (hu : kink U x w t = 0) (hv : kink V x w t = 0) (hz : kink Z x w t = 0) :
    kink (D a) x w t ≤ 0 := by
  rw [kink] at hu hv ⊢
  have he := F.eq x
  have hp := F.eq (x+t • w)
  have hn := F.eq (x+(-t) • w)
  rcases le_total (U x) (V x) with h | h
  · rw [min_eq_left h] at he
    linarith only [hu,convex_rel hz,he,hp,hn,
      min_le_left (U (x+t • w)) (V (x+t • w)),min_le_left (U (x+(-t) • w)) (V (x+(-t) • w))]
  · rw [min_eq_right h] at he
    linarith only [hv,convex_rel hz,he,hp,hn,
      min_le_right (U (x+t • w)) (V (x+t • w)),min_le_right (U (x+(-t) • w)) (V (x+(-t) • w))]

private theorem sharp (hp : P x = 0) (hx : height x = 1) (hd : D a x = a)
    (hw : w ∈ W) (ho : P w = 1) (ht : 0 < t) : 0 < kink (D a) x w t := by
  have hb (r : ℝ) : |r| + a ≤ D a (x + r • w) := by
    rw [D_apply]
    apply le_trans _ (le_max_left _ _)
    rw [map_add,map_smul,map_add,map_smul,hp,hx,ho,show height w = 0 from hw,
      smul_eq_mul,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero,mul_one]
  have hh := hb t
  have hn := hb (-t)
  rw [abs_of_pos ht] at hh
  rw [abs_neg,abs_of_pos ht] at hn
  rw [kink,hd]
  linarith only [ht,hh,hn]

theorem Frame.no_flat (F : Frame a Z U V p q) (ha : 0 < a) (hs : Shallow Z)
    (hz : z ∈ W) (hp : P z = 0)
    (hu : FlatAbove U z) (hv : FlatAbove V z) (hn : FlatAbove Z z) : False := by
  let w : Y := (1,0,0)
  have hw : w ∈ W := rfl
  have ho : P w = 1 := by change (1 : ℝ) + 0 = 1; ring
  have he : P e = 0 := by change (0 : ℝ) + 0 = 0; ring
  have heq : Q e = 0 := by change (0 : ℝ) - 0 = 0; ring
  have hh := Q.continuous_of_finiteDimensional.abs.continuousAt.eventually
    (eventually_lt_nhds (show |Q e| < 2*a by rw [heq,abs_zero]; linarith only [ha]))
  obtain ⟨r,h₁,h₂,h₃,h₄⟩ := ((hu.transport F.left.sh hz hw).and
    ((hv.transport F.right.sh hz hw).and ((hn.transport hs hz hw).and
      ((ray e z).eventually hh)))).exists
  obtain ⟨t,ht,h₅,h₆,h₇⟩ := (positive_small.and (h₁.and (h₂.and h₃))).exists
  have hp' : P (e + r • z) = 0 := by rw [map_add,map_smul,he,hp,smul_zero,add_zero]
  have hx : height (e + r • z) = 1 := by
    rw [map_add,map_smul,show height e = 1 from rfl,show height z = 0 from hz,smul_zero,add_zero]
  have hd : D a (e + r • z) = a := by
    rw [D_apply,hp',hx,abs_zero,mul_one,zero_add]
    exact max_eq_left (by linarith only [h₄])
  exact (F.concave h₅ h₆ h₇).not_gt (sharp hp' hx hd hw ho ht)

variable (M : Mixed a (-1))

theorem line_impossible (ha : 0 < a) (d : ℝ)
    (hn : M.Z (d,-d,0) < M.Z (-(d,-d,0))) : False := by
  have hd : d ≠ 0 := by
    intro h
    rw [h] at hn
    simp at hn
  let y : Y := (d,-d,0)
  have hy : y ∈ W := rfl
  have hp : P y = 0 := add_neg_cancel d
  have hr : |P y| < |Q y| := by
    rw [hp,abs_zero,abs_pos]
    change d - -d ≠ 0
    intro he
    exact hd (by linarith only [he])
  obtain ⟨x,hx,hl,hz⟩ := left_witness M d hd hn
  obtain ⟨U,V,p,q,F⟩ := make_frame M
  have hq := F.large M.shZ hx hl hz
  have hnn : M.Z y < 0 := lt_of_lt_of_le hn (read_Z M (W.neg_mem hy))
  obtain ⟨hu,hv,hw⟩ := F.opposite ha hq M.shZ hy hnn hr hx hl
  exact F.no_flat ha M.shZ (W.neg_mem hy) (by rw [map_neg,hp,neg_zero]) hu hv hw

end MaxFive.Rect.Neg
end
end

/- RectNegative -/
section
noncomputable section

namespace MaxFive.Rect
namespace Neg

variable {a : ℝ} (M : Mixed a (-1))

private def flip : Y →ₗ[ℝ] Y where
  toFun x := (x.1,-x.2.1,-x.2.2)
  map_add' x y := by simp [add_comm]
  map_smul' r x := by simp

private theorem flip_boundary (x y : ℝ) : flip (x,y,0) = (x,-y,0) := by
  change (x,-y,-(0 : ℝ)) = _
  rw [neg_zero]

private theorem flip_D (x : Y) : D a (flip x) = D a x := by
  change max (|x.1 + -x.2.1| + a * -x.2.2) (|x.1 - -x.2.1| - a * -x.2.2) = _
  rw [D,← sub_eq_add_neg,sub_neg_eq_add,mul_neg,← sub_eq_add_neg,sub_neg_eq_add,max_comm]

private def flipped : Mixed a (-1) where
  R x := M.R (flip x)
  H x := M.H (flip x)
  Z x := M.Z (flip x)
  shR := M.shR.comp flip
  shH := M.shH.comp flip
  shZ := M.shZ.comp flip
  eq x := (flip_D x).symm.trans (M.eq _)
  r0 x y := by rw [flip_boundary,M.r0,← flip_boundary,flip_D]
  h0 x y := by rw [flip_boundary,M.h0]
  z0 x y := by rw [flip_boundary]; exact M.z0 _ _

private theorem line_eq (ha : 0 < a) (d : ℝ) :
    M.Z (d,-d,0) = M.Z (-(d,-d,0)) := by
  have h : ((-d,- -d,0) : Y) = -(d,-d,0) := by
    ext <;> simp
  refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt (line_impossible M ha d))
  intro hlt
  apply line_impossible M ha (-d)
  rwa [h,neg_neg]

theorem symmetric (ha : 0 < a) : ∀ x, x ∈ W → M.Z x = M.Z (-x) := by
  obtain ⟨l,hl⟩ := M.shZ.odd
  have h₁ (d : ℝ) : l (d,-d,0) = 0 := by
    rw [← hl,line_eq M ha d,sub_self]
  have h₂ (d : ℝ) : l (d,d,0) = 0 := by
    have h := line_eq (flipped M) ha d
    change M.Z (flip (d,-d,0)) = M.Z (flip (-(d,-d,0))) at h
    rw [map_neg,flip_boundary,neg_neg] at h
    rw [← hl,h,sub_self]
  rintro ⟨x,y,t⟩ ht
  have he : t = 0 := ht
  have hs : ((x,y,t) : Y) =
      ((x-y)/2,-((x-y)/2),0) + ((x+y)/2,(x+y)/2,0) := by
    ext <;> simp [he] <;> ring
  apply sub_eq_zero.mp
  rw [hl,hs,map_add,h₁,h₂,add_zero]

end Neg

/-- Neither of the two subtracted positive parts can supply the missing
convex crease under these boundary conditions. -/
theorem Mixed.neg_impossible {a : ℝ} (M : Mixed a (-1)) (ha : 0 < a) : False :=
  Neg.symmetric_impossible M ha (Neg.symmetric M ha)

end MaxFive.Rect
end
end

/- RectSameFinish -/
section
noncomputable section
namespace MaxFive.Twin.OneInside

theorem impossible {m : Twin} {a : ℝ} (h : m.OneInside a) : False := by
  obtain ⟨C⟩ := h.slice
  obtain ⟨M⟩ := h.remaining C
  exact M.neg_impossible C.a_pos

end MaxFive.Twin.OneInside
end
end

/- EndPointBase -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.EndPoint

def SmoothOn (l : Form X) (f : X → ℝ) : Prop :=
  ∃ z : X, l z = 0 ∧ ∃ p : Form X, ∀ᶠ y in 𝓝 z, f y = p y

/-- A face invisible from all positive coordinate axes cannot carry a ridge
of a template, except possibly on the boundary of the half-space. -/
structure Template (w : Form X) (f : X → ℝ) : Prop where
  sh : Shallow f
  smooth : ∀ l : Form X, l ≠ 0 → LinearMap.ker l ≠ LinearMap.ker w →
    (∀ j, 0 < w (e5 j) → l (e5 j) ≠ 0) → SmoothOn l f

structure Half (w : Form X) (U V : X → ℝ) : Prop where
  ne : w ≠ 0
  unit : w unit5 = 0
  su : Shallow U
  sv : Shallow V
  shiftU : ∀ x t, U (x + t • unit5) = U x + t
  shiftV : ∀ x t, V (x + t • unit5) = V x + t
  eq : ∀ x, w x ≤ 0 → peak5 x = max (U x) (V x)
  pairs : ∀ j, 0 < w (e5 j) → ∃ π : Equiv.Perm (Fin 5), π 4 = j ∧
    (∀ᶠ x in 𝓝 (-e5 j), U x = max (x (π 0)) (x (π 1))) ∧
    (∀ᶠ x in 𝓝 (-e5 j), V x = max (x (π 2)) (x (π 3)))

theorem Half.swap {w : Form X} {U V : X → ℝ} (h : Half w U V) : Half w V U := by
  refine ⟨h.ne, h.unit, h.sv, h.su, h.shiftV, h.shiftU,
    fun x hx => (h.eq x hx).trans (max_comm _ _), fun j hj => ?_⟩
  obtain ⟨π, hp, hu, hv⟩ := h.pairs j hj
  let σ := ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.swap 1 3)).trans π
  exact ⟨σ, hp, hv, hu⟩

def first4 (π : Equiv.Perm (Fin 5)) (x : X) : X4 := ![x (π 0), x (π 1), x (π 2), x (π 3)]

def wOne (π : Equiv.Perm (Fin 5)) (L : Form X4) (x : X) := x (π 4) - L (first4 π x)

def wTwo (π : Equiv.Perm (Fin 5)) (p r u v : ℝ) (x : X) :=
  p * x (π 0) + (1-p) * x (π 1) - r * x (π 4) - u * x (π 2) - v * x (π 3)

structure One (w : Form X) (D : X → ℝ) where
  π : Equiv.Perm (Fin 5)
  L : Form X4
  c : ℝ
  a : ℝ
  d : ℝ
  hc : 0 < c
  hL : ∀ x, L x ≤ fullPeak x
  hw : ∀ x, w x = c * wOne π L x
  eq : ∀ x, D x = max (max (x (π 2)) (x (π 3)) + a * rel (wOne π L x))
    (max (x (π 0)) (x (π 1)) + d * rel (wOne π L x))

structure Two (w : Form X) (D : X → ℝ) where
  π : Equiv.Perm (Fin 5)
  p : ℝ
  r : ℝ
  u : ℝ
  v : ℝ
  c : ℝ
  a : ℝ
  d : ℝ
  hc : 0 < c
  hp : 0 < p
  hp' : p < 1
  hr : max p (1-p) ≤ r
  hu : 0 ≤ u
  hv : 0 ≤ v
  sum : r + u + v = 1
  hw : ∀ x, w x = c * wTwo π p r u v x
  eq : ∀ x, D x = max (max (x (π 2)) (x (π 3)) + a * rel (wTwo π p r u v x))
    (max (max (x (π 0)) (x (π 1))) (max (x (π 4)) (x (π 0) + x (π 1) - x (π 4))) +
      d * rel (wTwo π p r u v x))

end MaxFive.EndPoint
end
end

/- EndPointTemplate -/
section
noncomputable section
open Finset Filter
open scoped Topology
namespace MaxFive.EndPoint

def coord (i : Fin 5) : Form X := LinearMap.proj i

theorem expansion (w : Form X) (x : X) : w x = ∑ i, x i * w (e5 i) := by
  have h : ∑ i, x i • e5 i = x := by
    ext j
    simp [e5, Pi.single_apply]
  calc
    w x = w (∑ i, x i • e5 i) := congrArg w h.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

theorem weight_sum (w : Form X) : ∑ i, w (e5 i) = w unit5 := by
  simpa [unit5] using (expansion w unit5).symm

theorem pos_exists {w : Form X} (hw : w ≠ 0) (hu : w unit5 = 0) :
    ∃ j, 0 < w (e5 j) := by
  by_contra! hn
  have h (j : Fin 5) : w (e5 j) = 0 :=
    (sum_eq_zero_iff_of_nonpos (fun i _ => hn i)).mp ((weight_sum w).trans hu) j (mem_univ j)
  apply hw
  apply LinearMap.ext
  intro x
  rw [expansion]
  simp [h]

variable {f g : X → ℝ} {w l : Form X}

private theorem SmoothOn.common (hf : SmoothOn l f) (hg : SmoothOn l g) (sg : Shallow g)
    (hl : l ≠ 0) :
    ∃ z : X, l z = 0 ∧ ∃ p q : Form X, ∀ᶠ y in 𝓝 z, f y = p y ∧ g y = q y := by
  obtain ⟨x, hx, p, hp⟩ := hf
  obtain ⟨u, hu, q, hq⟩ := hg
  obtain ⟨T, L, a, ht, hn, _, _, hs⟩ := sg.intrinsic_ridges
  have ha (m : Form X) (hm : m ∈ T) : m ≠ 0 ∧ LinearMap.ker l ≠ LinearMap.ker m := by
    refine ⟨hn m hm, fun h => ?_⟩
    have hmu : u ∈ LinearMap.ker m := h ▸ (show u ∈ LinearMap.ker l from hu)
    exact hs m hm u hmu q 0 (by simpa using hq)
  obtain ⟨z, hz, hf, hT⟩ := Shallow.avoid_ridges T l hl ha hx hp
  obtain ⟨R, hr⟩ := Shallow.local_ridge_sum T a hT
  refine ⟨z, hz, p, L + R, ?_⟩
  filter_upwards [hf, hr] with y hy hy'
  exact ⟨hy, by rw [ht, hy', LinearMap.add_apply]⟩

namespace Template

theorem lin (p : Form X) : Template w (fun x => p x) :=
  ⟨.lin p, fun _ _ _ _ => ⟨0, map_zero _, p, Eventually.of_forall fun _ => rfl⟩⟩

theorem add (hf : Template w f) (hg : Template w g) :
    Template w (fun x => f x + g x) := by
  refine ⟨hf.sh.add hg.sh, fun l hl hn ha => ?_⟩
  obtain ⟨z, hz, p, q, h⟩ := (hf.smooth l hl hn ha).common (hg.smooth l hl hn ha) hg.sh hl
  exact ⟨z, hz, p+q, h.mono fun _ hy => by simp only [hy.1, hy.2, LinearMap.add_apply]⟩

theorem sub (hf : Template w f) (hg : Template w g) :
    Template w (fun x => f x - g x) := by
  refine ⟨hf.sh.sub hg.sh, fun l hl hn ha => ?_⟩
  obtain ⟨z, hz, p, q, h⟩ := (hf.smooth l hl hn ha).common (hg.smooth l hl hn ha) hg.sh hl
  exact ⟨z, hz, p-q, h.mono fun _ hy => by simp only [hy.1, hy.2, LinearMap.sub_apply]⟩

theorem pair {i k : Fin 5} (hj : ∃ j, 0 < w (e5 j) ∧ j ≠ i ∧ j ≠ k) :
    Template w (fun x => max (x i) (x k)) := by
  by_cases he : i = k
  · subst k
    simp only [max_self]
    exact lin (coord i)
  obtain ⟨j, hw, hi, hk⟩ := hj
  constructor
  · convert (Shallow.lin (coord i)).add (Shallow.hinge (coord k - coord i)) using 1
    funext x
    change max (x i) (x k) = x i + rel (x k - x i)
    rcases le_total (x i) (x k) with h | h
    · rw [max_eq_right h, rel_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left h, rel_of_nonpos (sub_nonpos.mpr h), add_zero]
  intro l _ _ h
  let z := e5 i - (l (e5 i) / l (e5 j)) • e5 j
  have hz : l z = 0 := by simp [z, h j hw]
  have hlt : z k < z i := by
    simp [z, e5_same, e5_other hi.symm, e5_other hk.symm, e5_other (Ne.symm he)]
  refine ⟨z, hz, coord i, ?_⟩
  filter_upwards [((continuous_apply k).continuousAt (x := z)).eventually_lt
    ((continuous_apply i).continuousAt (x := z)) hlt] with x hx
  exact max_eq_left hx.le

theorem glue_affine (hf : Template w f) (hg : Template w g)
    (h : ∀ j, 0 < w (e5 j) → ∃ p : Form X, ∀ᶠ x in 𝓝 (-e5 j), f x = g x + p x) :
    ∃ (p : Form X) (a : ℝ), ∀ x, f x = g x + p x + a * rel (w x) := by
  classical
  have hs := hf.sub hg
  have ha : ∀ l : Form X, l ≠ 0 → (∀ L ∈ ({w} : Finset (Form X)),
      LinearMap.ker l ≠ LinearMap.ker L) → SmoothOn l (fun x => f x - g x) := by
    intro l hl hn
    by_cases he : ∀ j, 0 < w (e5 j) → l (e5 j) ≠ 0
    · exact hs.smooth l hl (hn w (mem_singleton_self w)) he
    push Not at he
    obtain ⟨j, hj, hz⟩ := he
    obtain ⟨p, hp⟩ := h j hj
    exact ⟨-e5 j, by rw [map_neg, hz, neg_zero], p, hp.mono fun y hy => by simp only [hy]; ring⟩
  obtain ⟨p, b, hb⟩ := hs.sh.ridges {w} ha
  refine ⟨p - b w • w, 2 * b w, fun x => ?_⟩
  have h' := hb x
  rw [sum_singleton] at h'
  rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, rel_abs]
  linarith only [h']

theorem glue (hf : Template w f) (hg : Template w g) (hw : w ≠ 0) (hu : w unit5 = 0)
    (h : ∀ j, 0 < w (e5 j) → ∀ᶠ x in 𝓝 (-e5 j), f x = g x) :
    ∃ a : ℝ, ∀ x, f x = g x + a * rel (w x) := by
  obtain ⟨p, a, he⟩ := hf.glue_affine hg (fun j hj => ⟨0, by simpa using h j hj⟩)
  obtain ⟨j, hj⟩ := pos_exists hw hu
  have hwj : w (-e5 j) < 0 := by simpa using hj
  have hp : (fun y => p y) =ᶠ[𝓝 (-e5 j)] (fun _ => 0) := by
    filter_upwards [h j hj, w.continuous_of_finiteDimensional.continuousAt.eventually
      (eventually_lt_nhds hwj)] with y hy hy'
    have h' := he y
    rw [hy, rel_of_nonpos hy'.le] at h'
    linarith only [h']
  have hz := ((Jet.lin p).congr hp).unique (Jet.const 0)
  refine ⟨a, fun x => ?_⟩
  have hx : p x = 0 := congrFun hz x
  rw [he, hx, add_zero]

end Template
end MaxFive.EndPoint
end
end

/- EndPointGlue -/
section
noncomputable section
open Finset Filter
open scoped Topology
namespace MaxFive.EndPoint
variable {w l : Form X} {U V A : X → ℝ}

private theorem free_pair (hl : l ≠ 0) (hw : w ≠ 0)
    (hn : LinearMap.ker l ≠ LinearMap.ker w) (a b : ℝ) :
    ∃ z, l z = a ∧ w z = b := by
  obtain ⟨x, hx, hx'⟩ := Shallow.exists_ker_witness hl hw hn
  obtain ⟨y, hy, hy'⟩ := Shallow.exists_ker_witness hw hl hn.symm
  exact ⟨(a / l y) • y + (b / w x) • x, by simp [hx, hy, hx', hy']⟩

private def comparisons : Finset (Form X) := by
  classical
  exact (univ : Finset (Fin 5 × Fin 5)).image fun p => coord p.1 - coord p.2

private lemma comparison_mem (i j : Fin 5) : coord i - coord j ∈ comparisons := by
  classical
  exact mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩

/-- If two winners remain tied on the entire hyperplane, every positive
weight is supported on those labels. This contradicts strict negativity. -/
private theorem unique_winner (hu : w unit5 = 0)
    (hm : ∀ j, 0 < w (e5 j) → l (e5 j) ≠ 0)
    {z : X} (hz : GeneralPoint (LinearMap.ker l) comparisons z) (hw : w z < 0)
    {i k : Fin 5} (hi : z i = peak5 z) (hk : z k = peak5 z) : i = k := by
  by_contra hne
  have he (j : Fin 5) (hj : 0 < w (e5 j)) : z j = peak5 z := by
    by_cases ha : j = i
    · rwa [ha]
    by_cases hb : j = k
    · rwa [hb]
    let u := l (e5 j) • e5 i - l (e5 i) • e5 j
    have hu : u ∈ LinearMap.ker l := by
      rw [LinearMap.mem_ker]
      simp only [u, map_sub, map_smul, smul_eq_mul]
      ring
    have he : u i - u k = 0 := hz.regular _ (comparison_mem i k)
      (sub_eq_zero.mpr (hi.trans hk.symm)) u hu
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e5_same,
      e5_other (Ne.symm ha), e5_other (Ne.symm hb), e5_other (Ne.symm hne),
      mul_one, mul_zero, sub_zero] at he
    exact (hm j hj he).elim
  have hn : 0 ≤ w (z - peak5 z • unit5) := by
    rw [expansion]
    apply sum_nonneg
    intro j _
    simp only [Pi.sub_apply, Pi.smul_apply, unit5, smul_eq_mul, mul_one]
    rcases le_or_gt (w (e5 j)) 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (peak5_ge z j)) h
    · rw [he j h, sub_self, zero_mul]
  rw [map_sub, map_smul, hu, smul_zero, sub_zero] at hn
  exact hw.not_ge hn

private theorem no_shallow_half (hw : w ≠ 0) (hu : w unit5 = 0)
    (hv : Shallow V) (h : ∀ x, w x < 0 → peak5 x = V x) : False := by
  obtain ⟨j, hj⟩ := pos_exists hw hu
  have hn : w (-e5 j) < 0 := by simpa using hj
  have he : peak5 =ᶠ[𝓝 (-e5 j)] V :=
    (w.continuous_of_finiteDimensional.continuousAt.eventually
      (eventually_lt_nhds hn)).mono fun x hx => h x hx
  have hs := hv.of_jet ((Jet.peak5 _).congr he)
  have h' (i : Fin 4) : (-e5 j) (j.succAbove i) = fullPeak (-e5 j) := by
    change _ = peak5 (-e5 j)
    rw [peak5_neg_e, Pi.neg_apply, e5_other (j.succAbove_ne i), neg_zero]
  exact peakJet_not_shallow (h' 0) (h' 1) (h' 2) (by simp) (by simp) (by simp) hs

namespace Half
variable (h : Half w U V)
include h

private theorem obstacle (hl : l ≠ 0) (hn : LinearMap.ker l ≠ LinearMap.ker w)
    (hm : ∀ j, 0 < w (e5 j) → l (e5 j) ≠ 0)
    (hv : ∀ x, l x = 0 → w x < 0 → peak5 x = V x) : False := by
  have hu : l unit5 = 0 := by
    by_contra hne
    apply no_shallow_half h.ne h.unit h.sv
    intro x hx
    let t := -l x / l unit5
    have hlx : l (x + t • unit5) = 0 := by simp [t, hne]
    have hwx : w (x + t • unit5) < 0 := by simpa [h.unit] using hx
    have he := hv _ hlx hwx
    rw [peak5_shift, h.shiftV] at he
    exact add_right_cancel he
  obtain ⟨C⟩ := h.sv.half_slice l w hu h.unit (free_pair hl h.ne hn) hv
  let j := C.π 4
  have hz : l (e5 j) = 0 := by
    have he := C.gap (e5 j)
    have ha := C.a_pos
    simp [j, e5] at he
    exact he.resolve_left ha.ne'
  have hw : 0 < w (e5 j) := by
    rw [C.read_v, hz, zero_mul, zero_add]
    have hs : SliceCore.spare C.π C.α C.β (e5 j) = 1 := by
      simp [SliceCore.spare_apply, j, e5]
    rw [hs, one_mul]
    exact C.kappa_pos
  exact hm j hw hz

theorem templateU : Template w U := by
  refine ⟨h.su, fun l hl hn hm => ?_⟩
  have hex : ∃ z, l z = 0 ∧ w z < 0 ∧ V z < U z := by
    by_contra! h'
    exact h.obstacle hl hn hm (fun x hx hw => (h.eq x hw.le).trans (max_eq_right (h' x hx hw)))
  obtain ⟨z, hz, hw, hu⟩ := hex
  have near (x : X) (hw : w x < 0) (hu : V x < U x) :
      ∀ᶠ y in 𝓝 x, w y < 0 ∧ V y < U y :=
    (w.continuous_of_finiteDimensional.continuousAt.eventually
      (eventually_lt_nhds hw)).and (h.sv.cont.continuousAt.eventually_lt h.su.cont.continuousAt hu)
  obtain ⟨x, hx, hg⟩ := GeneralPoint.exists_in comparisons (W := LinearMap.ker l)
    (w := z) hz (U := {y | w y < 0 ∧ V y < U y}) ((near z hw hu).filter_mono nhdsWithin_le_nhds)
  obtain ⟨i, hi⟩ := peak5_at x
  refine ⟨x, hg.mem, coord i, ?_⟩
  filter_upwards [near x hx.1 hx.2, winners_near x] with y hy hwin
  obtain ⟨k, hk⟩ := peak5_at y
  have hk' : x k = peak5 x := mem_winners.mp (hwin (mem_winners.mpr hk.symm))
  have he := unique_winner h.unit hm hg hx.1 hi.symm hk'
  have hu' := h.eq y hy.1.le
  rw [max_eq_left hy.2.le, hk, ← he] at hu'
  exact hu'.symm

theorem templateV : Template w V := h.swap.templateU

theorem glueU_affine (ha : Template w A)
    (hA : ∀ j, 0 < w (e5 j) → ∃ l : Form X, ∀ᶠ x in 𝓝 (-e5 j), U x = A x + l x) :
    ∃ (l : Form X) (a : ℝ), ∀ x, U x = A x + l x + a * rel (w x) :=
  h.templateU.glue_affine ha hA

theorem glueV_affine (ha : Template w A)
    (hA : ∀ j, 0 < w (e5 j) → ∃ l : Form X, ∀ᶠ x in 𝓝 (-e5 j), V x = A x + l x) :
    ∃ (l : Form X) (a : ℝ), ∀ x, V x = A x + l x + a * rel (w x) :=
  h.templateV.glue_affine ha hA

theorem glueU (ha : Template w A)
    (hA : ∀ j, 0 < w (e5 j) → ∀ᶠ x in 𝓝 (-e5 j), U x = A x) :
    ∃ a : ℝ, ∀ x, U x = A x + a * rel (w x) :=
  h.templateU.glue ha h.ne h.unit hA

theorem glueV (ha : Template w A)
    (hA : ∀ j, 0 < w (e5 j) → ∀ᶠ x in 𝓝 (-e5 j), V x = A x) :
    ∃ a : ℝ, ∀ x, V x = A x + a * rel (w x) :=
  h.templateV.glue ha h.ne h.unit hA

end Half
end MaxFive.EndPoint
end
end

/- Four -/
section
noncomputable section

namespace MaxFive
namespace Four

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Adding one free common translation turns a quotient section into a surjection. -/
def extend (L : E →ₗ[ℝ] Space) : E × ℝ →ₗ[ℝ] Space where
  toFun p i := L p.1 i + p.2
  map_add' x y := by
    funext i
    simp
    ring
  map_smul' a x := by
    funext i
    simp [mul_add]

theorem get_section (L : E →ₗ[ℝ] Space)
    (hs : ∀ y : Space, ∃ (x : E) (t : ℝ), ∀ i, L x i = y i + t) :
    ∃ S : Space →ₗ[ℝ] E × ℝ, ∀ y, extend L (S y) = y := by
  have h : Function.Surjective (extend L) := by
    intro y
    obtain ⟨x,t,hx⟩ := hs y
    refine ⟨(x,-t), funext fun i => ?_⟩
    change L x i + -t = y i
    rw [hx, add_neg_cancel_right]
  obtain ⟨S,hS⟩ := (extend L).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  exact ⟨S, LinearMap.ext_iff.mp hS⟩

theorem extend_peak (L : E →ₗ[ℝ] Space) (p : E × ℝ) :
    MaxSaturation.peak (extend L p) = MaxSaturation.peak (L p.1) + p.2 := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := MaxSaturation.peak_at (extend L p)
    exact hi.trans_le (add_le_add_left (MaxSaturation.peak_ge (L p.1) i) _)
  obtain ⟨i, hi⟩ := MaxSaturation.peak_at (L p.1)
  rw [hi]
  exact MaxSaturation.peak_ge (extend L p) i

theorem extend_shallow {f : E → ℝ} (hf : Shallow f) :
    Shallow (fun p : E × ℝ => f p.1 + p.2) :=
  (hf.comp (LinearMap.fst ℝ E ℝ)).add (Shallow.lin (LinearMap.snd ℝ E ℝ))

/-- Pair maxima are determined already on the slice with first coordinate zero. -/
private theorem match_section {S T : Space →ₗ[ℝ] E} {U : E → ℝ} {i j k l : Fin 4}
    (hS : ∀ y, U (S y) = max (y i) (y j))
    (hT : ∀ y, U (T y) = max (y k) (y l))
    (hST : ∀ y : Space, y 0 = 0 → S y = T y)
    (y : Space) : U (T y) = max (y i) (y j) := by
  let z : Space := fun r => y r + -y 0
  have hz : z 0 = 0 := add_neg_cancel _
  have he : max (z k) (z l) = max (z i) (z j) := by rw [← hT, ← hS, hST z hz]
  unfold z at he
  rw [max_add_add_right, max_add_add_right] at he
  exact (hT y).trans (add_right_cancel he)

/-- For a surjection the same pair assignment holds on all sections through the
first-coordinate-zero slice, even when the ambient space has extra directions. -/
private theorem section_pairs {U V : E → ℝ} (hu : Shallow U) (hv : Shallow V)
    (D : E →ₗ[ℝ] Space) (S : Space →ₗ[ℝ] E) (hs : ∀ y, D (S y) = y)
    (h : ∀ x, MaxSaturation.peak (D x) = max (U x) (V x)) :
    ∃ π : Equiv.Perm (Fin 4), ∀ x, D x 0 = 1 →
      U x = max (D x (π 0)) (D x (π 1)) ∧ V x = max (D x (π 2)) (D x (π 3)) := by
  obtain ⟨π,hU,hV⟩ := peak4_max_pairs (hu.comp S) (hv.comp S)
    (fun y => by simpa only [hs] using h (S y))
  refine ⟨π, fun x hx => ?_⟩
  let T := S + (coord 0).smulRight (x - S (D x))
  have hT (y : Space) : T y = S y + y 0 • (x - S (D x)) := rfl
  have ht (y : Space) : D (T y) = y := by
    rw [hT, map_add, map_smul, map_sub, hs, hs, sub_self, smul_zero, add_zero]
  have htx : T (D x) = x := by rw [hT, hx, one_smul, add_sub_cancel]
  have hst (y : Space) (hy : y 0 = 0) : S y = T y := by rw [hT, hy, zero_smul, add_zero]
  obtain ⟨τ,u,v⟩ := peak4_max_pairs (hu.comp T) (hv.comp T)
    (fun y => by simpa only [ht] using h (T y))
  have hu₀ := match_section hU u hst (D x)
  have hv₀ := match_section hV v hst (D x)
  rw [htx] at hu₀ hv₀
  exact ⟨hu₀,hv₀⟩

end Four

section Slice
variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {U V : E → ℝ}

/-- A linear slice reaching every four-coordinate vector modulo common translation
still forbids a representation as the minimum of two shallow functions. -/
theorem peak4_not_min_slice (L : E →ₗ[ℝ] (Fin 4 → ℝ))
    (hs : ∀ y : Fin 4 → ℝ, ∃ (x : E) (t : ℝ), ∀ i, L x i = y i + t)
    (hu : Shallow U) (hv : Shallow V)
    (h : ∀ x, MaxSaturation.peak (L x) = min (U x) (V x)) : False := by
  obtain ⟨S,hS⟩ := Four.get_section L hs
  apply peak4_not_min ((Four.extend_shallow hu).comp S) ((Four.extend_shallow hv).comp S)
  intro y
  have hy := Four.extend_peak L (S y)
  rw [hS, h, ← min_add_add_right] at hy
  exact hy

/-- The pair classification persists for all lifts of the quotient by translations.
The domain need not be finite dimensional and the slice need not be injective. -/
theorem peak4_max_pairs_slice (L : E →ₗ[ℝ] (Fin 4 → ℝ))
    (hs : ∀ y : Fin 4 → ℝ, ∃ (x : E) (t : ℝ), ∀ i, L x i = y i + t)
    (hu : Shallow U) (hv : Shallow V)
    (h : ∀ x, MaxSaturation.peak (L x) = max (U x) (V x)) :
    ∃ π : Equiv.Perm (Fin 4),
      (∀ x, U x = max (L x (π 0)) (L x (π 1))) ∧
      (∀ x, V x = max (L x (π 2)) (L x (π 3))) := by
  obtain ⟨S,hS⟩ := Four.get_section L hs
  obtain ⟨π,hπ⟩ := Four.section_pairs (Four.extend_shallow hu) (Four.extend_shallow hv)
    (Four.extend L) S hS (fun p => by rw [Four.extend_peak, h, max_add_add_right])
  have hx (x : E) : U x = max (L x (π 0)) (L x (π 1)) ∧
      V x = max (L x (π 2)) (L x (π 3)) := by
    let t := 1 - L x 0
    have ht : Four.extend L (x,t) 0 = 1 := by change L x 0 + t = 1; unfold t; ring
    have h₀ := hπ (x,t) ht
    change U x + t = max (L x (π 0) + t) (L x (π 1) + t) ∧
      V x + t = max (L x (π 2) + t) (L x (π 3) + t) at h₀
    rw [max_add_add_right, max_add_add_right] at h₀
    exact ⟨add_right_cancel h₀.1, add_right_cancel h₀.2⟩
  exact ⟨π, fun x => (hx x).1, fun x => (hx x).2⟩

end Slice
end MaxFive
end
end

/- EndPointHalf -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive
namespace EndPoint

private theorem drop_full (i : Fin 5) (y : X4) :
    ∃ (x : X) (t : ℝ), ∀ k, drop5 i x k = y k + t := by
  exact ⟨insert5 i y, 0, by simp [drop5_insert5]⟩

private theorem four_not_shallow (i : Fin 5)
    (h : Shallow (fun x => fullPeak (drop5 i x))) : False :=
  peak4_not_min_slice (drop5 i) (drop_full i) h h fun _ => (min_self _).symm

private theorem perm_five (i : Fin 5) (π : Equiv.Perm (Fin 4)) :
    ∃ ρ : Equiv.Perm (Fin 5), ρ 4 = i ∧ ∀ j : Fin 4, ρ j.castSucc = i.succAbove (π j) := by
  let f : Fin 5 → Fin 5 :=
    ![i.succAbove (π 0), i.succAbove (π 1), i.succAbove (π 2), i.succAbove (π 3), i]
  have h (j : Fin 4) : f j.castSucc = i.succAbove (π j) := by fin_cases j <;> rfl
  have hs : Function.Surjective f := by
    intro k
    rcases i.eq_self_or_eq_succAbove k with rfl | ⟨j, rfl⟩
    · exact ⟨4, rfl⟩
    obtain ⟨l, rfl⟩ := π.surjective j
    exact ⟨l.castSucc, h l⟩
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hs, rfl⟩), rfl, h⟩

private theorem near_pair {f D : X → ℝ} (hf : Shallow f) {i : Fin 5}
    (h₀ : f (-e5 i) = 0) (hd : Jet f (-e5 i) D) {a b : Fin 4}
    (he : ∀ u, D u = max (drop5 i u a) (drop5 i u b)) :
    ∀ᶠ x in 𝓝 (-e5 i), f x = max (x (i.succAbove a)) (x (i.succAbove b)) := by
  filter_upwards [hf.jet_local hd] with x hx
  rw [hx, h₀, zero_add, he, map_sub, map_neg, drop5_e, neg_zero, sub_zero]
  rfl

end EndPoint

namespace Twin
open EndPoint

def endpointD (m : Twin) (x : X) := max (m.Ap x) (m.Ap x + m.u.g x)

lemma shiftAp (m : Twin) (x : X) (t : ℝ) : m.Ap (x + t • unit5) = m.Ap x + t := by
  rw [Ap, Ap, m.invN, m.invT, m.u.shift, m.v.shift, map_add, map_smul, m.slopeN, smul_eq_mul]
  ring

namespace Parallel
variable {m : Twin} (h : m.Parallel 0 0)
include h

theorem weak_w (x : X) : m.u.w x = 0 := by rw [h.uw, zero_mul]

theorem equalA (x : X) : m.Ap x = m.Am x := by
  apply sub_eq_zero.mp
  rw [m.sub_eq, h.d, zero_smul, neg_zero, LinearMap.zero_apply]

theorem weak_val (x : X) : m.u.minus.val x = m.u.val x := by
  rw [Gate.val, Gate.val, m.u.minus_eq x (h.weak_w x)]
  rfl

theorem endpoint_left (x : X) (hx : m.v.w x ≤ 0) : peak5 x = m.Ap x + m.u.val x := by
  rcases lt_or_eq_of_le hx with hlt | he
  · have he := h.balance x
    rw [m.u.gap_zero x (h.weak_w x), zero_mul, sub_zero, zero_add] at he
    have h₀ := m.both_zero (he.trans_le (m.v.gap_le_zero hlt.le))
    have hz : m.v.gap x = 0 := by rw [← he, h₀.1, h₀.2, add_zero]
    have hneg := (m.v.off_of_gap x hlt.ne hz).1
    rw [m.plus, show m.v.val x = 0 by rw [Gate.val, rel_of_nonpos hneg, mul_zero],
      h₀.1, add_zero, sub_zero]
  · exact h.peak_on zero_lt_one he

private theorem endpoint_near {i : Fin 5} (hi : 0 < m.v.w (e5 i)) :
    peak5 =ᶠ[𝓝 (-e5 i)] (fun x => m.Ap x + m.u.val x) :=
  (m.v.w.continuous_of_finiteDimensional.continuousAt.eventually
    (eventually_lt_nhds (show m.v.w (-e5 i) < 0 by simpa using hi))).mono
      fun x hx => h.endpoint_left x hx.le

theorem weak_zero {i : Fin 5} (hi : 0 < m.v.w (e5 i)) : m.u.g (-e5 i) = 0 := by
  by_contra hn
  obtain ⟨R, hr, sr⟩ := m.shAp.jet (-e5 i)
  obtain ⟨G, hg, sg⟩ := m.u.toGate.jet_of_ne hn
  apply four_not_shallow i
  rw [((Jet.peak5_neg_e i).congr (h.endpoint_near hi)).unique (hr.add hg)]
  exact sr.add sg

theorem weak_sign : m.u.s = 1 := by
  obtain ⟨i, hi⟩ := pos_exists h.ne m.v.w_unit
  obtain ⟨R, hr, sr⟩ := m.shAp.jet (-e5 i)
  obtain ⟨G, hg, sg⟩ := m.u.sh.jet (-e5 i)
  have hj : Jet (fun x => m.Ap x + m.u.val x) (-e5 i)
      (fun y => R y + m.u.s * rel (G y)) :=
    hr.add ((hg.rel_of_zero (h.weak_zero hi)).mul m.u.s)
  have eq := ((Jet.peak5_neg_e i).congr (h.endpoint_near hi)).unique hj
  apply (peak4_one_gate (sr.comp (insert5 i)) (sg.comp (insert5 i)) m.u.sign ?_).1
  intro x
  simpa only [drop5_insert5] using congrFun eq (insert5 i x)

theorem endpoint_eq (x : X) : m.endpointD x = m.Ap x + m.u.val x := by
  rw [endpointD, Gate.val, h.weak_sign, one_mul, rel, ← max_add_add_left (m.Ap x) 0 (m.u.g x)]
  simp

theorem endpoint_pairs (i : Fin 5) (hi : 0 < m.v.w (e5 i)) :
    ∃ ρ : Equiv.Perm (Fin 5), ρ 4 = i ∧
      (∀ᶠ x in 𝓝 (-e5 i), m.Ap x = max (x (ρ 0)) (x (ρ 1))) ∧
      (∀ᶠ x in 𝓝 (-e5 i), m.Ap x + m.u.g x = max (x (ρ 2)) (x (ρ 3))) := by
  obtain ⟨R, hr, sr⟩ := m.shAp.jet (-e5 i)
  obtain ⟨G, hg, sg⟩ := m.u.sh.jet (-e5 i)
  have h₀ := h.weak_zero hi
  have hA : m.Ap (-e5 i) = 0 := by
    have he := (h.endpoint_near hi).eq_of_nhds
    rw [peak5_neg_e, Gate.val, h₀, rel_of_nonpos le_rfl, mul_zero, add_zero] at he
    exact he.symm
  have hj : Jet m.endpointD (-e5 i) (fun y => max (R y) (R y + G y)) :=
    hr.max_eq (hr.add hg) (by rw [h₀, add_zero])
  have he : peak5 =ᶠ[𝓝 (-e5 i)] m.endpointD :=
    (h.endpoint_near hi).mono fun x he => he.trans (h.endpoint_eq x).symm
  have eq := ((Jet.peak5_neg_e i).congr he).unique hj
  obtain ⟨π, hu, hv⟩ := peak4_max_pairs_slice (drop5 i) (drop_full i) sr (sr.add sg)
    (fun u => congrFun eq u)
  obtain ⟨ρ, hρ, hstep⟩ := perm_five i π
  have h₁ : ρ 0 = i.succAbove (π 0) := hstep 0
  have h₂ : ρ 1 = i.succAbove (π 1) := hstep 1
  have h₃ : ρ 2 = i.succAbove (π 2) := hstep 2
  have h₄ : ρ 3 = i.succAbove (π 3) := hstep 3
  refine ⟨ρ, hρ, ?_, ?_⟩
  · rw [h₁, h₂]
    exact near_pair m.shAp hA hr hu
  · rw [h₃, h₄]
    exact near_pair (m.shAp.add m.u.sh) (by rw [hA, h₀, add_zero]) (hr.add hg) hv

theorem endpoint_half : Half m.v.w m.Ap (fun x => m.Ap x + m.u.g x) := by
  refine ⟨h.ne, m.v.w_unit, m.shAp, m.shAp.add m.u.sh, m.shiftAp, ?_, ?_, h.endpoint_pairs⟩
  · intro x t
    rw [m.shiftAp, m.u.shift]
    ring
  · intro x hx
    exact (h.endpoint_left x hx).trans (h.endpoint_eq x).symm

end Parallel
end Twin
end MaxFive
end
end

/- EndPointRule -/
section
noncomputable section
namespace MaxFive
namespace EndPoint

structure Balance (w : Form X) (D : X → ℝ) (s : ℝ) : Prop where
  sign : s = 1 ∨ s = -1
  eq : ∃ H J K : X → ℝ, Shallow H ∧ Shallow J ∧ Shallow K ∧
    ∀ x, s * (peak5 x - D x) = rel (H x) - rel (J x) ∧
         s * (peak5 x - D x) = rel (H x - w x) + rel (K x)

def CanMin (F : X4 → ℝ) : Prop :=
  ∃ U V : X4 → ℝ, Shallow U ∧ Shallow V ∧ ∀ x, F x = min (U x) (V x)

namespace CanMin
variable {F B : X4 → ℝ}

theorem of_shallow (h : Shallow F) : CanMin F :=
  ⟨F, F, h, h, fun _ => (min_self _).symm⟩

theorem add_shallow (h : CanMin F) (hb : Shallow B) :
    CanMin (fun x => F x + B x) := by
  obtain ⟨U, V, hu, hv, he⟩ := h
  exact ⟨_, _, hu.add hb, hv.add hb, fun x => by simp only [he, min_add_add_right]⟩

theorem comp (h : CanMin F) (M : X4 →ₗ[ℝ] X4) :
    CanMin (fun x => F (M x)) := by
  obtain ⟨U, V, hu, hv, he⟩ := h
  exact ⟨_, _, hu.comp M, hv.comp M, fun x => he _⟩

theorem impossible_peak (h : CanMin fullPeak) : False := by
  obtain ⟨U, V, hu, hv, he⟩ := h
  exact peak4_not_min hu hv he

theorem not_sub_peak (h : CanMin (fun x => fullPeak x - B x)) (hb : Shallow B) : False :=
  impossible_peak (by simpa only [sub_add_cancel] using h.add_shallow hb)

theorem sub_relJet (hf : Shallow F) (hb : Shallow B) (b : ℝ) :
    CanMin (fun x => F x - relJet b (B x)) := by
  by_cases hz : b = 0
  · simp only [hz, relJet_zero]
    refine ⟨_, _, hf, hf.sub hb, fun x => ?_⟩
    dsimp only
    rcases le_total (B x) 0 with h | h
    · rw [rel_of_nonpos h, sub_zero, min_eq_left (by linarith)]
    · rw [rel_of_nonneg h, min_eq_right (by linarith)]
  exact of_shallow (hf.sub (hb.relJet_of_ne hz))

theorem neg_sum (hf : Shallow F) (hb : Shallow B) {a b : ℝ} (hp : 0 < rel a + rel b) :
    CanMin (fun x => -(relJet a (F x) + relJet b (B x))) := by
  by_cases ha : a = 0
  · have hn : b ≠ 0 := by
      intro h
      simp [h, ha, rel] at hp
    simpa only [neg_add_rev, sub_eq_add_neg] using sub_relJet (hb.relJet_of_ne hn).neg hf a
  simpa only [neg_add, sub_eq_add_neg] using sub_relJet (hf.relJet_of_ne ha).neg hb b

end CanMin

namespace Balance
variable {w : Form X} {D : X → ℝ} {s : ℝ} (h : Balance w D s)
include h

theorem nonneg (x : X) : 0 ≤ s * (peak5 x - D x) := by
  obtain ⟨H, J, K, _, _, _, he⟩ := h.eq
  rw [(he x).2]
  exact add_nonneg (rel_nonneg _) (rel_nonneg _)

theorem le_peak (hs : s = 1) (x : X) : D x ≤ peak5 x := by
  simpa only [hs, one_mul, sub_nonneg] using h.nonneg x

theorem ge_peak (hs : s = -1) (x : X) : peak5 x ≤ D x := by
  simpa only [hs, neg_one_mul, neg_sub, sub_nonneg] using h.nonneg x

theorem both {z : X} {L : X4 →ₗ[ℝ] X} {P Q : X4 → ℝ}
    (hp : 0 < s * (peak5 z - D z)) (hm : Jet (fun y => peak5 (z + L y)) 0 P)
    (hd : Jet (fun y => D (z + L y)) 0 Q) :
    CanMin (fun y => P y - Q y) ∧ CanMin (fun y => Q y - P y) := by
  obtain ⟨H, J, K, sh, sj, sk, he⟩ := h.eq
  obtain ⟨F, hf, sf⟩ := sh.jet z
  obtain ⟨G, hg, sg⟩ := sj.jet z
  obtain ⟨A, ha, sa⟩ := (sh.sub (.lin w)).jet z
  obtain ⟨B, hb, sb⟩ := sk.jet z
  have ht := (hm.sub hd).mul s
  have h₁ : CanMin (fun y => s * (P y - Q y)) := by
    have hh : 0 < H z := by
      by_contra! hn
      rw [(he z).1, rel_of_nonpos hn] at hp
      linarith only [hp, rel_nonneg (J z)]
    simp only [(he _).1] at ht
    rw [ht.unique (((hf.rel_of_pos hh).sub hg.rectify).germ_comp L)]
    exact CanMin.sub_relJet (sf.comp L) (sg.comp L) _
  have h₂ : CanMin (fun y => -(s * (P y - Q y))) := by
    simp only [(he _).2] at ht
    rw [ht.neg.unique ((ha.rectify.add hb.rectify).germ_comp L).neg]
    exact CanMin.neg_sum (sa.comp L) (sb.comp L) (hp.trans_eq (he z).2)
  rcases h.sign with hs | hs
  · simpa only [hs, one_mul, neg_sub] using And.intro h₁ h₂
  · simpa only [hs, neg_one_mul, neg_neg, neg_sub] using And.intro h₂ h₁

end Balance
end EndPoint

theorem Twin.Parallel.endpoint_balance {m : Twin} (h : m.Parallel 0 0) :
    EndPoint.Balance m.v.w m.endpointD m.v.s := by
  have hp (x : X) : peak5 x - m.endpointD x = m.v.s * rel (m.v.g x) - rel (-m.T x) := by
    simp only [m.plus, h.endpoint_eq, Gate.val, Twin.p]
    ring
  have hn (x : X) :
      peak5 x - m.endpointD x = m.v.s * rel (m.v.g x - m.v.delta x) + rel (-m.N x) := by
    rw [m.minus, ← h.equalA, h.weak_val, h.endpoint_eq]
    simp only [Gate.val, Twin.q, PairGate.minus]
    ring
  refine ⟨m.v.sign, ?_⟩
  rcases m.v.sign with hs | hs
  · refine ⟨_, _, _, m.v.sh, m.shT.neg, m.shN.neg, fun x => ?_⟩
    simp only [PairGate.w_apply, hs, one_mul] at hp hn ⊢
    exact ⟨hp x, hn x⟩
  · refine ⟨_, _, _, m.v.minus.sh, m.shN.neg, m.shT.neg, fun x => ?_⟩
    simp only [PairGate.w_apply, PairGate.minus, hs, neg_one_mul, sub_neg_eq_add,
      sub_add_cancel] at hp hn ⊢
    constructor <;> linarith only [hp x, hn x]

end MaxFive
end
end

/- EndPointZero -/
section
noncomputable section
namespace MaxFive.EndPoint

private theorem no_linear_gate (l : Form X4) {G : X4 → ℝ} (hg : Shallow G)
    (he : ∀ x, fullPeak x - l x = rel (G x)) : False := by
  have h (x : X4) : MaxSaturation.peak x = max (l x) (l x + G x) := by
    change fullPeak x = _
    rw [show fullPeak x = l x + rel (G x) by rw [← he]; ring,
      rel, ← max_add_add_left, add_zero]
  obtain ⟨π, hp, _⟩ := peak4_max_pairs (.lin l) ((Shallow.lin l).add hg) h
  have h₁ := hp (e4 (π 0))
  have h₂ := hp (-e4 (π 0))
  simp [e4_apply, π.injective.eq_iff] at h₁ h₂
  linarith

namespace Balance
variable {w : Form X} {D : X → ℝ} {s : ℝ} (h : Balance w D s)
include h

/-- A linear increment cannot accompany four independent ties
at a zero of the residual inside the positive half-space. -/
theorem zero_linear {z : X} {L : X4 →ₗ[ℝ] X} {l : Form X4}
    (hs : s = 1) (hw : 0 < w z) (heq : peak5 z = D z)
    (hm : Jet (fun y => peak5 (z + L y)) 0 fullPeak)
    (hd : Jet (fun y => D (z + L y)) 0 (fun y => l y)) : False := by
  obtain ⟨H, J, K, sh, sj, sk, he⟩ := h.eq
  simp only [hs, one_mul] at he
  have ht := hm.sub hd
  by_cases hh : 0 < H z
  · have hj : 0 < J z := by
      by_contra! hn
      have h₀ := (he z).1
      rw [heq, sub_self, rel_of_nonneg hh.le, rel_of_nonpos hn] at h₀
      linarith
    obtain ⟨F, hf, sf⟩ := sh.jet z
    obtain ⟨G, hg, sg⟩ := sj.jet z
    simp only [(he _).1] at ht
    have hcan : CanMin (fun y => fullPeak y - l y) := by
      rw [ht.unique (((hf.rel_of_pos hh).sub (hg.rel_of_pos hj)).germ_comp L)]
      exact CanMin.of_shallow ((sf.sub sg).comp L)
    exact hcan.not_sub_peak (.lin l)
  obtain ⟨A, ha, _⟩ := (sh.sub (.lin w)).jet z
  obtain ⟨B, hb, sb⟩ := sk.jet z
  have hn : H z - w z < 0 := by linarith
  simp only [(he _).2] at ht
  by_cases hk : 0 < K z
  · have h₀ := (he z).2
    rw [heq, sub_self, rel_of_nonpos hn.le, rel_of_nonneg hk.le] at h₀
    linarith
  rcases lt_or_eq_of_le (le_of_not_gt hk) with hlt | hz
  · apply no_linear_gate l Shallow.zero
    intro y
    simpa only [rel, max_self, zero_add] using
      congrFun (ht.unique (((ha.rel_of_neg hn).add (hb.rel_of_neg hlt)).germ_comp L)) y
  apply no_linear_gate l (sb.comp L)
  intro y
  simpa only [zero_add] using
    congrFun (ht.unique (((ha.rel_of_neg hn).add (hb.rel_of_zero hz)).germ_comp L)) y

end Balance
end MaxFive.EndPoint
end
end

/- EndMinCore -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.EndMin

def coord (i : Fin 4) : Form X4 := LinearMap.proj i
def W : Submodule ℝ X4 := LinearMap.ker (coord 2) ⊓ LinearMap.ker (coord 3)
def d : X4 := ![0,0,1,-1]
def plane (a b : ℝ) : X4 := ![a,b,0,0]

lemma mem (x : X4) : x ∈ W ↔ x 2 = 0 ∧ x 3 = 0 := Iff.rfl
lemma plane_mem (a b : ℝ) : plane a b ∈ W := ⟨rfl,rfl⟩
lemma plane_add (a b c e : ℝ) : plane a b + plane c e = plane (a+c) (b+e) := by
  ext i
  fin_cases i <;> simp [plane]

lemma expand {x : X4} (hx : x ∈ W) :
    x = x 0 • plane 1 0 + x 1 • plane 0 1 := by
  rw [mem] at hx
  ext i
  fin_cases i <;> simp [plane,hx.1,hx.2]

def A (x : X4) := max (x 0) (x 1)
def B (x : X4) := max (x 2) (x 3)
def gap (L : Form X4) (x : X4) := rel (B x - max (A x) (L x))

lemma peak (x : X4) : fullPeak x = max (A x) (B x) := by
  have h := max_le (max_le (fullPeak_ge x 0) (fullPeak_ge x 1))
    (max_le (fullPeak_ge x 2) (fullPeak_ge x 3))
  refine le_antisymm (sup'_le _ _ ?_) h
  intro i _
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

lemma gap_eq (L : Form X4) (x : X4) :
    gap L x = max (fullPeak x) (L x) - max (max (x 0) (x 1)) (L x) := by
  rw [peak]
  change rel (B x - max (A x) (L x)) = max (max (A x) (B x)) (L x) - max (A x) (L x)
  rw [max_right_comm]
  rcases le_total (B x) (max (A x) (L x)) with h|h
  · rw [rel_of_nonpos (sub_nonpos.mpr h),max_eq_left h,sub_self]
  · rw [rel_of_nonneg (sub_nonneg.mpr h),max_eq_right h]

lemma A_cont : Continuous A := (continuous_apply 0).max (continuous_apply 1)
lemma B_cont : Continuous B := (continuous_apply 2).max (continuous_apply 3)

lemma B_zero {x : X4} (hx : x ∈ W) : B x = 0 := by
  rw [B,(mem _).mp hx |>.1,(mem _).mp hx |>.2,max_self]

lemma quiet (L : Form X4) {x : X4} (hx : x ∈ W) (hp : 0 < A x) :
    ∀ᶠ y in 𝓝 x, gap L y = 0 := by
  have h : B x < A x := by rw [B_zero hx]; exact hp
  filter_upwards [B_cont.continuousAt.eventually_lt A_cont.continuousAt h] with y hy
  exact rel_of_nonpos (sub_nonpos.mpr (hy.le.trans (le_max_left _ _)))

lemma on_axis {x : X4} (hx : x ∈ W) (r : ℝ) :
    B (x + r • d) = |r| ∧ A (x + r • d) = A x := by
  obtain ⟨h,k⟩ := (mem _).mp hx
  simp [A,B,d,h,k,abs_eq_max_neg]

def Jump (f : X4 → ℝ) (x : X4) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, 2*f x + 2*r ≤ f (x + r • d) + f (x + r • (-d))

lemma jumping {L : Form X4} {x : X4} (hx : x ∈ W) (ha : A x < 0)
    (hl : L x ≤ 0) (hne : L x ≠ A x) : Jump (gap L) x := by
  have hz : gap L x = 0 - max (A x) (L x) := by
    rw [gap,B_zero hx,rel_of_nonneg (sub_nonneg.mpr (max_le ha.le hl))]
  have ea : ∀ᶠ r : ℝ in 𝓝[>] 0, max (A x) (L (x + r • d)) +
      max (A x) (L (x + (-r) • d)) = 2*max (A x) (L x) := by
    rcases hne.lt_or_gt with e|e
    · filter_upwards [((Jet.lin (z := x) L).tendsto d).eventually_lt_const e,
        ((Jet.lin (z := x) L).tendsto (-d)).eventually_lt_const e] with r h h'
      rw [smul_neg,← neg_smul] at h'
      rw [max_eq_left h.le,max_eq_left h'.le,max_eq_left e.le]
      ring
    · filter_upwards [((Jet.lin (z := x) L).tendsto d).eventually_const_lt e,
        ((Jet.lin (z := x) L).tendsto (-d)).eventually_const_lt e] with r h h'
      rw [smul_neg,← neg_smul] at h'
      rw [max_eq_right h.le,max_eq_right h'.le,max_eq_right e.le]
      simp only [map_add,map_smul,smul_eq_mul]
      ring
  filter_upwards [ea,eventually_mem_nhdsWithin] with r hr hp
  rw [hz,smul_neg,← neg_smul,gap,gap,(on_axis hx r).1,(on_axis hx r).2,
    (on_axis hx (-r)).1,(on_axis hx (-r)).2,abs_neg,abs_of_pos (show 0 < r from hp)]
  refine le_trans ?_ (add_le_add (le_rel _) (le_rel _))
  linarith only [hr]

end MaxFive.EndMin
end
end

/- EndMinJump -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.EndMin

variable {F U V K : X4 → ℝ} {P : Form X4} {x p q : X4}

lemma detects (h : Jump F x) (hU : ∀ y, F y ≤ U y) (eq : U x = F x)
    (j : Jet U x (fun y => K y + P y)) (he : ∀ y, K (-y) = K y) : 0 < K d := by
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  obtain ⟨r,hr,hf,hu,hv⟩ := (hp.and (h.and ((j d).and (j (-d))))).exists
  have e := hf.trans (add_le_add (hU _) (hU _))
  rw [hu,hv,eq] at e
  simp only [he,map_neg] at e
  by_contra! hn
  linarith only [e,hr,mul_nonpos_of_nonneg_of_nonpos hr.le hn]

lemma quiet_force (h : ∀ y, F y = min (U y) (V y)) (hz : ∀ᶠ y in 𝓝 x, F y = 0)
    (j : Jet U x (fun y => K y + P y)) (he : ∀ y, K (-y) = K y)
    (hk : 0 < K d) (hv : Continuous V) : V x = 0 := by
  have h₀ : 0 ≤ V x := by
    rw [← (show F =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) from hz).eq_of_nhds,h]
    exact min_le_right _ _
  by_contra hn
  have hp := lt_of_le_of_ne h₀ (Ne.symm hn)
  have hu : U =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hz,hv.continuousAt.eventually (eventually_gt_nhds hp)] with y hy hpos
    rw [h] at hy
    rcases le_total (U y) (V y) with t|t
    · exact (min_eq_left t).symm.trans hy
    · exact (hpos.ne' ((min_eq_right t).symm.trans hy)).elim
  have e := (j.congr hu).unique (Jet.const 0)
  have h₁ := congrFun e d
  have h₂ := congrFun e (-d)
  simp only [he,map_neg] at h₂
  linarith only [h₁,h₂,hk]

structure Frame (F : X4 → ℝ) (p q : X4) : Prop where
  mem : q ∈ W
  nn : ∀ y, 0 ≤ F y
  left : ∀ᶠ y in 𝓝 p, F y = 0
  right : ∀ᶠ y in 𝓝 (-p), F y = 0
  back : ∀ᶠ y in 𝓝 (-q), F y = 0
  jump : Jump F q

structure Pack (U : X4 → ℝ) (p q : X4) where
  K : X4 → ℝ
  P : Form X4
  Q : Form X4
  R : Form X4
  cont : Continuous U
  core : JetCore U W K P
  main : RegularPair U W p K P Q
  side : RegularPair U W q K P R

def EvenW (V : X4 → ℝ) : Prop := ∀ x ∈ W, V x = V (-x)

lemma Frame.other (g : Frame F p q) (u : Pack U p q) (v : Pack V p q)
    (h : ∀ y, F y = min (U y) (V y)) (eq : U q = F q) :
    V q = 0 ∧ EvenW V := by
  have jp : Jet U p (fun y => u.K y + (u.P + u.Q) y) := by
    simpa only [LinearMap.add_apply,add_assoc] using u.main.pos
  have jn : Jet U (-p) (fun y => u.K y + (u.P - u.Q) y) := by
    simpa only [LinearMap.sub_apply,add_sub_assoc] using u.main.neg
  have jq : Jet U q (fun y => u.K y + (u.P + u.R) y) := by
    simpa only [LinearMap.add_apply,add_assoc] using u.side.pos
  have jb : Jet U (-q) (fun y => u.K y + (u.P - u.R) y) := by
    simpa only [LinearMap.sub_apply,add_sub_assoc] using u.side.neg
  have hk := detects g.jump (fun y => (h y).trans_le (min_le_left _ _)) eq jq u.core.even
  have vp := quiet_force h g.left jp u.core.even hk v.cont
  have vn := quiet_force h g.right jn u.core.even hk v.cont
  have vb := quiet_force h g.back jb u.core.even hk v.cont
  have ve : EvenW V := by
    intro x hx
    linarith only [v.core.odd x,v.main.pos_zero vp x hx,v.main.neg_zero vn x hx]
  exact ⟨(ve q g.mem).trans vb,ve⟩

lemma Frame.touch (g : Frame F p q) (u : Pack U p q) (v : Pack V p q)
    (h : ∀ y, F y = min (U y) (V y)) (eq : U q = F q) :
    F q = 0 ∧ EvenW U ∧ EvenW V := by
  obtain ⟨z,hv⟩ := g.other u v h eq
  have e : F q = 0 :=
    le_antisymm (((h q).trans_le (min_le_right _ _)).trans_eq z) (g.nn q)
  have k := g.other v u (fun y => (h y).trans (min_comm _ _)) (z.trans e.symm)
  exact ⟨e,k.2,hv⟩

lemma Frame.collapse (g : Frame F p q) (u : Pack U p q) (v : Pack V p q)
    (h : ∀ y, F y = min (U y) (V y)) : F q = 0 ∧ EvenW U ∧ EvenW V := by
  rcases le_total (U q) (V q) with e|e
  · exact g.touch u v h ((min_eq_left e).symm.trans (h q).symm)
  obtain ⟨z,hv,hu⟩ := g.touch v u (fun y => (h y).trans (min_comm _ _))
    ((min_eq_right e).symm.trans (h q).symm)
  exact ⟨z,hu,hv⟩

end MaxFive.EndMin
end
end

/- EndMinFrame -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.EndMin

def Vanish (L : Form X4) : Prop := ∀ x ∈ W, L x = 0

variable {L : Form X4} {U V : X4 → ℝ}

lemma candidate (hL : 0 < L (plane 1 1)) :
    ∃ x ∈ W, A x < 0 ∧ L x < 0 ∧ L x ≠ A x := by
  by_cases e : L (plane 1 1) = 1
  · have h : L (plane (-2) (-1)) + L (plane (-1) (-2)) = -3 := by
      have q : plane (-2) (-1) + plane (-1) (-2) = (-3 : ℝ) • plane 1 1 := by
        ext i
        fin_cases i <;> norm_num [plane]
      rw [← map_add,q,map_smul,e,smul_eq_mul,mul_one]
    by_cases k : L (plane (-2) (-1)) < -1
    · refine ⟨_,plane_mem (-2) (-1),by norm_num [A,plane],by linarith only [k],?_⟩
      have h₁ : A (plane (-2) (-1)) = -1 := by norm_num [A,plane]
      exact (k.trans_eq h₁.symm).ne
    · have h₁ : A (plane (-1) (-2)) = -1 := by norm_num [A,plane]
      refine ⟨_,plane_mem (-1) (-2),by norm_num [A,plane],by linarith only [h,k],?_⟩
      rw [h₁]
      linarith only [h,k]
  · have h₁ : A (-plane 1 1) = -1 := by norm_num [A,plane]
    refine ⟨_,W.neg_mem (plane_mem 1 1),by rw [h₁]; norm_num,by rw [map_neg]; linarith,?_⟩
    rw [map_neg,h₁]
    intro k
    exact e (neg_injective k)

lemma select_pos (S : Finset (Form X4)) (hL : 0 < L (plane 1 1)) :
    ∃ x, GeneralPoint W S x ∧ A x < 0 ∧ L x < 0 ∧ L x ≠ A x := by
  obtain ⟨x,hx,ha,hl,hn⟩ := candidate hL
  have ch := L.continuous_of_finiteDimensional
  have e : {y | A y < 0 ∧ L y < 0 ∧ L y ≠ A y} ∈ 𝓝[↑W] x := by
    apply mem_nhdsWithin_of_mem_nhds
    refine ((A_cont.continuousAt.eventually (eventually_lt_nhds ha)).and
      ((ch.continuousAt.eventually (eventually_lt_nhds hl)).and ?_))
    exact (ch.sub A_cont).continuousAt.eventually_ne (sub_ne_zero.mpr hn) |>.mono
      fun y h => sub_ne_zero.mp h
  obtain ⟨y,h,k⟩ := GeneralPoint.exists_in S hx e
  exact ⟨y,k,h⟩

lemma select_neg (S : Finset (Form X4)) : ∃ x, GeneralPoint W S x ∧ A x < 0 := by
  have h : A (plane (-1) (-1)) < 0 := by norm_num [A,plane]
  have e : {x | A x < 0} ∈ 𝓝[↑W] (plane (-1) (-1)) :=
    mem_nhdsWithin_of_mem_nhds (A_cont.continuousAt.eventually (eventually_lt_nhds h))
  obtain ⟨y,h,k⟩ := GeneralPoint.exists_in S (plane_mem (-1) (-1)) e
  exact ⟨y,k,h⟩

lemma select_mixed (S : Finset (Form X4)) :
    ∃ x, GeneralPoint W S x ∧ 0 < A x ∧ 0 < A (-x) := by
  have h : 0 < A (plane 1 (-1)) := by norm_num [A,plane]
  have k : 0 < A (-plane 1 (-1)) := by norm_num [A,plane]
  have e : {x | 0 < A x ∧ 0 < A (-x)} ∈ 𝓝[↑W] (plane 1 (-1)) := by
    apply mem_nhdsWithin_of_mem_nhds
    exact (A_cont.continuousAt.eventually (eventually_gt_nhds h)).and
      ((A_cont.comp continuous_neg).continuousAt.eventually (eventually_gt_nhds k))
  obtain ⟨y,h,k⟩ := GeneralPoint.exists_in S (plane_mem 1 (-1)) e
  exact ⟨y,k,h⟩

lemma select (S : Finset (Form X4)) (hL : 0 < L (plane 1 1) ∨ Vanish L) :
    ∃ p q, GeneralPoint W S p ∧ GeneralPoint W S q ∧ Frame (gap L) p q ∧
      (gap L q = 0 → Vanish L) := by
  obtain ⟨p,gp,hp,hn⟩ := select_mixed S
  have eq : ∃ q, GeneralPoint W S q ∧ A q < 0 ∧ L q ≤ 0 ∧ L q ≠ A q ∧
      (gap L q = 0 → Vanish L) := by
    rcases hL with pos|van
    · obtain ⟨q,gq,hq,hl,ne⟩ := select_pos S pos
      refine ⟨q,gq,hq,hl.le,ne,fun h => ?_⟩
      have h₀ := (le_rel _).trans_eq h
      rw [B_zero gq.mem] at h₀
      linarith only [h₀,max_lt hq hl]
    · obtain ⟨q,gq,hq⟩ := select_neg S
      have h := van q gq.mem
      exact ⟨q,gq,hq,h.le,(hq.trans_eq h.symm).ne',fun _ => van⟩
  obtain ⟨q,gq,hq,hl,ne,h⟩ := eq
  have hback : 0 < A (-q) := by
    have t : q 0 < 0 := (le_max_left _ _).trans_lt hq
    exact (neg_pos.mpr t).trans_le (le_max_left _ _)
  exact ⟨p,q,gp,gq,⟨gq.mem,fun _ => rel_nonneg _,quiet L gp.mem hp,quiet L gp.neg.mem hn,
    quiet L gq.neg.mem hback,jumping gq.mem hq hl ne⟩,h⟩

lemma reduce (hL : 0 < L (plane 1 1) ∨ Vanish L) (hu : Shallow U) (hv : Shallow V)
    (h : ∀ y, gap L y = min (U y) (V y)) : Vanish L ∧ EvenW U ∧ EvenW V := by
  classical
  obtain ⟨K,P,S,core,aux⟩ := hu.generic_pair W
  obtain ⟨J,T,N,alt,aux'⟩ := hv.generic_pair W
  obtain ⟨p,q,hp,hq,g,e⟩ := select (S ∪ N) hL
  obtain ⟨Q,hQ⟩ := aux p (hp.mono subset_union_left)
  obtain ⟨R,hR⟩ := aux q (hq.mono subset_union_left)
  obtain ⟨Q',hQ'⟩ := aux' p (hp.mono subset_union_right)
  obtain ⟨R',hR'⟩ := aux' q (hq.mono subset_union_right)
  obtain ⟨z,w⟩ := g.collapse ⟨K,P,Q,R,hu.cont,core,hQ,hR⟩
    ⟨J,T,Q',R',hv.cont,alt,hQ',hR'⟩ h
  exact ⟨e z,w⟩

end MaxFive.EndMin
end
end

/- EndMinCorner -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.EndMin

variable {L : Form X4} {U V J : X4 → ℝ} {z : X4}

structure Corner (L : Form X4) (z : X4) : Prop where
  first : z 0 = 1
  second : z 1 = 1
  top : B z = 1
  low : L z ≤ 0

lemma Corner.a (h : Corner L z) : A z = 1 := by rw [A,h.first,h.second,max_self]

lemma Corner.zero (h : Corner L z) : gap L z = 0 := by
  rw [gap,h.top,h.a,max_eq_left (h.low.trans zero_le_one),sub_self,rel_of_nonpos le_rfl]

lemma Corner.jet (h : Corner L z) (hl : Vanish L) (hj : Jet (gap L) z J)
    {w : X4} (hw : w ∈ W) : J w = rel (-A w) := by
  have ja : Jet A z A :=
    (Jet.lin (coord 0)).max_eq (Jet.lin (coord 1)) (h.first.trans h.second.symm)
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  have ha : L z < A z := by rw [h.a]; exact h.low.trans_lt zero_lt_one
  obtain ⟨r,hr,e,ea,lt⟩ := (hp.and ((hj w).and ((ja w).and
    ((ja.tendsto w).eventually_const_lt ha)))).exists
  have hb : B (z + r • w) = 1 := by
    obtain ⟨u,v⟩ := (mem w).mp hw
    simpa [B,u,v] using h.top
  rw [h.zero,zero_add,gap,hb,map_add,map_smul,hl w hw,smul_zero,add_zero,
    max_eq_left lt.le,ea,h.a] at e
  apply mul_left_cancel₀ hr.ne'
  rw [← e,rel,rel,mul_max_of_nonneg _ _ hr.le,mul_zero]
  congr 1
  ring

lemma Corner.not_shallow (h : Corner L z) (hl : Vanish L)
    (hu : Shallow U) (eq : U =ᶠ[𝓝 z] gap L) : False := by
  obtain ⟨D,j,sh⟩ := hu.jet z
  obtain ⟨l,ho⟩ := sh.odd
  have t (a b : ℝ) : rel (-A (plane a b)) - rel (-A (-plane a b)) = l (plane a b) := by
    rw [← h.jet hl (j.congr eq) (plane_mem a b),
      ← h.jet hl (j.congr eq) (W.neg_mem (plane_mem a b)),ho]
  have p := t 1 0
  have q := t 0 1
  have r := t 1 1
  have k : l (plane 1 0) + l (plane 0 1) = l (plane 1 1) := by
    rw [← map_add,plane_add,add_zero,zero_add]
  norm_num [A,rel,plane] at p q r k
  linarith only [p,q,r,k]

lemma Corner.active (h : Corner L z) (hl : Vanish L) (hu : Shallow U) (hv : Shallow V)
    (eq : ∀ x, gap L x = min (U x) (V x)) (hp : 0 < V z) : False := by
  have hn : U z < V z := by
    by_contra! e
    have t := eq z
    rw [h.zero,min_eq_right e] at t
    exact hp.ne t
  apply h.not_shallow hl hu
  filter_upwards [hu.cont.continuousAt.eventually_lt hv.cont.continuousAt hn] with x hx
  exact (min_eq_left hx.le).symm.trans (eq x).symm

lemma transfer (hu : Shallow U) (he : EvenW U) {x y : X4} (hw : x-y ∈ W) :
    U x - U (-x) = U y - U (-y) := by
  obtain ⟨l,h⟩ := hu.odd
  have t := h (x-y)
  rw [he _ hw,sub_self,map_sub] at t
  rw [h,h]
  linarith only [t]

end MaxFive.EndMin
end
end

/- EndMin -/
section
noncomputable section
namespace MaxFive
namespace EndMin

variable {L : Form X4} {U V : X4 → ℝ}

lemma positive (hu : Shallow U) (he : EvenW U) {x z : X4} (hw : x-z ∈ W)
    (eq : ∀ x, gap L x = min (U x) (V x))
    (hp : 0 < gap L x) (hn : U (-x) = 0) : 0 < U z := by
  have h₁ := hp.trans_le ((eq x).trans_le (min_le_left _ _))
  have h₂ := (rel_nonneg _).trans ((eq (-z)).trans_le (min_le_left _ _))
  linarith only [hn,h₁,h₂,transfer hu he hw]

lemma impossible_zero (hl : Vanish L) (hu : Shallow U) (hv : Shallow V)
    (he : EvenW U) (hf : EvenW V) (eq : ∀ x, gap L x = min (U x) (V x)) : False := by
  obtain ⟨w,h₀,h₁,hb,hb',hw⟩ : ∃ w : X4, w 0 = 0 ∧ w 1 = 0 ∧ B w = 1 ∧
      B (-w) = 1 ∧ L w ≤ 0 := by
    rcases le_total (L d) 0 with h|h
    · exact ⟨d,rfl,rfl,by norm_num [B,d],by norm_num [B,d],h⟩
    · exact ⟨-d,by simp [d],by simp [d],by norm_num [B,d],by norm_num [B,d],
        by rw [map_neg]; exact neg_nonpos.mpr h⟩
  let z := w + plane 1 1
  let x := w - plane 1 1
  have hL := hl _ (plane_mem 1 1)
  have hz : Corner L z := by
    refine ⟨by change w 0 + 1 = 1; rw [h₀,zero_add],by change w 1 + 1 = 1; rw [h₁,zero_add],?_,?_⟩
    · change max (w 2 + 0) (w 3 + 0) = 1
      rw [add_zero,add_zero]
      exact hb
    · simpa [z,hL] using hw
  have hs : x-z ∈ W := by
    rw [mem]
    simp [x,z,plane]
  have hpos : 0 < gap L x := by
    have ax : A x = -1 := by
      change max (w 0-1) (w 1-1) = -1
      rw [h₀,h₁,max_self,zero_sub]
    have bx : B x = 1 := by
      change max (w 2-0) (w 3-0) = 1
      rw [sub_zero,sub_zero]
      exact hb
    have lx : L x ≤ 0 := by simpa [x,hL] using hw
    rw [gap,bx,ax]
    exact (sub_pos.mpr (max_lt (by norm_num) (lx.trans_lt zero_lt_one))).trans_le (le_rel _)
  have hneg : gap L (-x) = 0 := by
    have ax : A (-x) = 1 := by
      change max (-(w 0-1)) (-(w 1-1)) = 1
      rw [h₀,h₁,max_self,zero_sub,neg_neg]
    have bx : B (-x) = 1 := by
      change max (-(w 2-0)) (-(w 3-0)) = 1
      rw [sub_zero,sub_zero]
      exact hb'
    rw [gap,bx,ax]
    exact rel_of_nonpos (sub_nonpos.mpr (le_max_left _ _))
  have k := hneg.symm.trans (eq (-x))
  have flip : ∀ y, gap L y = min (V y) (U y) := fun y => (eq y).trans (min_comm _ _)
  rcases le_total (U (-x)) (V (-x)) with t|t
  · rw [min_eq_left t] at k
    exact hz.active hl hv hu flip (positive hu he hs eq hpos k.symm)
  · rw [min_eq_right t] at k
    exact hz.active hl hu hv eq (positive hv hf hs flip hpos k.symm)

lemma condition (hL : ∀ x, L x ≤ fullPeak x) : 0 < L (plane 1 1) ∨ Vanish L := by
  have h₀ : 0 ≤ L (plane 1 0) := by
    have h := hL (-plane 1 0)
    rw [map_neg,peak] at h
    have e : max (A (-plane 1 0)) (B (-plane 1 0)) = 0 := by norm_num [A,B,plane]
    rw [e] at h
    exact neg_nonpos.mp h
  have h₁ : 0 ≤ L (plane 0 1) := by
    have h := hL (-plane 0 1)
    rw [map_neg,peak] at h
    have e : max (A (-plane 0 1)) (B (-plane 0 1)) = 0 := by norm_num [A,B,plane]
    rw [e] at h
    exact neg_nonpos.mp h
  rcases lt_or_ge 0 (L (plane 1 1)) with e|e
  · exact Or.inl e
  right
  have t : L (plane 1 0) + L (plane 0 1) = L (plane 1 1) := by
    rw [← map_add,plane_add,add_zero,zero_add]
  have t₀ : L (plane 1 0) = 0 := by linarith only [t,h₀,h₁,e]
  have t₁ : L (plane 0 1) = 0 := by linarith only [t,h₀,h₁,e]
  intro x hx
  rw [expand hx,map_add,map_smul,map_smul,t₀,t₁,smul_zero,smul_zero,add_zero]

end EndMin

theorem endMin {L : Form X4} {U V : X4 → ℝ} (hL : ∀ x, L x ≤ fullPeak x)
    (hu : Shallow U) (hv : Shallow V)
    (h : ∀ x, fullPeak x - max (max (x 0) (x 1)) (L x) = min (U x) (V x)) : False := by
  have e : ∀ x, EndMin.gap L x = min (U x) (V x) := by
    intro x
    rw [EndMin.gap_eq,max_eq_left (hL x),h]
  obtain ⟨hl,he,hf⟩ := EndMin.reduce (EndMin.condition hL) hu hv e
  exact EndMin.impossible_zero hl hu hv he hf e

theorem endMin_edge {L : Form X4} {U V : X4 → ℝ} (hL : L ![1,1,0,0] > 1)
    (hu : Shallow U) (hv : Shallow V)
    (h : ∀ x, max (fullPeak x) (L x) - max (max (x 0) (x 1)) (L x) = min (U x) (V x)) :
    False := by
  have e : ∀ x, EndMin.gap L x = min (U x) (V x) := fun x => (EndMin.gap_eq L x).trans (h x)
  have hp : 0 < L (EndMin.plane 1 1) := zero_lt_one.trans hL
  have hz := (EndMin.reduce (Or.inl hp) hu hv e).1
  exact hp.ne' (hz _ (EndMin.plane_mem 1 1))

end MaxFive
end
end

/- EndPointChart -/
section
noncomputable section
namespace MaxFive.EndPoint.Two
variable {w : Form X} {D : X → ℝ} {s : ℝ} (o : Two w D)

lemma hr₁ : o.p ≤ o.r := (le_max_left _ _).trans o.hr
lemma hr₂ : 1-o.p ≤ o.r := (le_max_right _ _).trans o.hr
lemma hr_pos : 0 < o.r := o.hp.trans_le o.hr₁
lemma hr_le : o.r ≤ 1 := by linarith only [o.hu, o.hv, o.sum]

lemma shPair (f g : Form X4) : Shallow (fun x => max (f x) (g x)) := by
  convert (Shallow.lin f).add (Shallow.hinge (g - f)) using 1
  funext x
  rw [LinearMap.sub_apply, rel, ← max_add_add_left, add_zero, add_sub_cancel]

lemma shift_jet {F G : X4 → ℝ} (h : Jet F 0 G) (a : ℝ) :
    Jet (fun x => F x + a) 0 G := by
  simpa only [add_zero] using h.add (Jet.const a)

lemma aff_jet (a : ℝ) (l : Form X4) : Jet (fun x => a + l x) 0 (fun x => l x) := by
  simpa only [zero_add] using (Jet.const a).add (Jet.lin (z := (0 : X4)) l)

/-- Four-dimensional affine sections through points with both common labels zero.
The directions lie in the kernel of the normalized weight. -/
structure Chart where
  a : ℝ
  b : ℝ
  e : ℝ
  A : Form X4
  B : Form X4
  U : Form X4
  V : Form X4
  E : Form X4
  spot : o.p*a + (1-o.p)*b - o.r*e = 1
  ker : ∀ x, o.p*A x + (1-o.p)*B x - o.r*E x - o.u*U x - o.v*V x = 0

namespace Chart
variable {o} (P : o.Chart)

def z : X := SliceCore.tuple o.π P.a P.b 0 0 P.e
def L : X4 →ₗ[ℝ] X := LinearMap.pi fun i => ![P.A,P.B,P.U,P.V,P.E] (o.π.symm i)
def R (x : X4) := max (max (P.a + P.A x) (P.b + P.B x)) (P.e + P.E x)
def Q (x : X4) := max (P.U x) (P.V x)
def Z : Form X4 := P.A + P.B - P.E
def S (x : X4) := max (P.R x) (P.a + P.b - P.e + P.Z x)
def M (x : X4) := max (P.Q x) (P.R x)
def F (x : X4) := max (P.Q x + o.a) (P.S x + o.d)

lemma weight (x : X4) : wTwo o.π o.p o.r o.u o.v (P.z + P.L x) = 1 := by
  simp only [wTwo, z, L, SliceCore.tuple, LinearMap.pi_apply, Pi.add_apply,
    Equiv.symm_apply_apply]
  change o.p * (P.a + P.A x) + (1-o.p) * (P.b + P.B x) -
    o.r * (P.e + P.E x) - o.u * (0 + P.U x) - o.v * (0 + P.V x) = 1
  linarith only [P.spot, P.ker x]

lemma peak (x : X4) : peak5 (P.z + P.L x) = P.M x := by
  rw [SliceCore.peak_perm o.π]
  simp only [z, L, SliceCore.tuple, LinearMap.pi_apply, Pi.add_apply, Equiv.symm_apply_apply]
  change max (max (max (P.a + P.A x) (P.b + P.B x))
    (max (0 + P.U x) (0 + P.V x))) (P.e + P.E x) = max (P.Q x) (P.R x)
  rw [zero_add, zero_add, max_comm (max _ _) (max _ _), max_assoc]
  rfl

lemma value (x : X4) : D (P.z + P.L x) = P.F x := by
  rw [o.eq, P.weight, rel_of_nonneg zero_le_one, mul_one, mul_one]
  simp only [z, L, SliceCore.tuple, LinearMap.pi_apply, Pi.add_apply, Equiv.symm_apply_apply]
  change max (max (0 + P.U x) (0 + P.V x) + o.a)
    (max (max (P.a + P.A x) (P.b + P.B x))
      (max (P.e + P.E x) (P.a + P.A x + (P.b + P.B x) - (P.e + P.E x))) + o.d) = _
  rw [zero_add, zero_add, ← max_assoc, show
    P.a + P.A x + (P.b + P.B x) - (P.e + P.E x) = P.a + P.b - P.e + P.Z x by
      rw [Z, LinearMap.sub_apply, LinearMap.add_apply]; ring]
  rfl

lemma m0 : peak5 P.z = P.M 0 := by simpa only [map_zero, add_zero] using P.peak 0
lemma f0 : D P.z = P.F 0 := by simpa only [map_zero, add_zero] using P.value 0

lemma r0 : P.R 0 = max (max P.a P.b) P.e := by simp [R]
lemma q0 : P.Q 0 = 0 := by simp [Q]
lemma s0 : P.S 0 = max (P.R 0) (P.a + P.b - P.e) := by simp [S]
lemma max0 : P.M 0 = max 0 (P.R 0) := by rw [M, P.q0]
lemma val0 : P.F 0 = max o.a (P.S 0 + o.d) := by rw [F, P.q0, zero_add]

lemma jQ : Jet P.Q 0 P.Q :=
  (Jet.lin P.U).max_eq (Jet.lin P.V) (by simp)

lemma jM {G : X4 → ℝ} (hj : Jet P.M 0 G) :
    Jet (fun x => peak5 (P.z + P.L x)) 0 G := by
  simp only [P.peak]
  exact hj

lemma jF {G : X4 → ℝ} (hj : Jet P.F 0 G) :
    Jet (fun x => D (P.z + P.L x)) 0 G := by
  simp only [P.value]
  exact hj

lemma le (h : Balance w D s) (hs : s = 1) : P.F 0 ≤ P.M 0 := by
  rw [← P.f0, ← P.m0]
  exact h.le_peak hs _

lemma ge (h : Balance w D s) (hs : s = -1) : P.M 0 ≤ P.F 0 := by
  rw [← P.f0, ← P.m0]
  exact h.ge_peak hs _

lemma both {G H : X4 → ℝ} (h : Balance w D s)
    (hp : 0 < s * (P.M 0 - P.F 0)) (hm : Jet P.M 0 G) (hf : Jet P.F 0 H) :
    CanMin (fun y => G y - H y) ∧ CanMin (fun y => H y - G y) :=
  h.both (by rw [P.m0, P.f0]; exact hp) (P.jM hm) (P.jF hf)

lemma zero {l : Form X4} (h : Balance w D s) (hs : s = 1)
    (he : P.M 0 = P.F 0) (hm : Jet P.M 0 fullPeak)
    (hf : Jet P.F 0 (fun x => l x)) : False := by
  have hw : 0 < w P.z := by
    have hz := P.weight 0
    rw [map_zero, add_zero] at hz
    rw [o.hw, hz, mul_one]
    exact o.hc
  exact h.zero_linear hs hw (by rw [P.m0, P.f0]; exact he) (P.jM hm) (P.jF hf)

end Chart
end MaxFive.EndPoint.Two
end
end

/- EndPointBottom -/
section
noncomputable section
namespace MaxFive.EndPoint.Two
variable {w : Form X} {D : X → ℝ} {s : ℝ} (o : Two w D)

def standard (a b e : ℝ) (ha : o.p*a + (1-o.p)*b - o.r*e = 1)
    (A B U V : Form X4) : o.Chart where
  a := a
  b := b
  e := e
  A := A
  B := B
  U := U
  V := V
  E := o.r⁻¹ • (o.p • A + (1-o.p) • B - o.u • U - o.v • V)
  spot := ha
  ker x := by
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, smul_eq_mul,
      ← mul_assoc o.r o.r⁻¹, mul_inv_cancel₀ o.hr_pos.ne', one_mul]
    ring

theorem Chart.Z_le {o : Two w D} (P : o.Chart) (x : X4)
    (ha : P.A x ≤ fullPeak x) (hb : P.B x ≤ fullPeak x)
    (hu : P.U x ≤ fullPeak x) (hv : P.V x ≤ fullPeak x) : P.Z x ≤ fullPeak x := by
  have h₁ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr o.hr₁)
  have h₂ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr o.hr₂)
  have h₃ := mul_le_mul_of_nonneg_left hu o.hu
  have h₄ := mul_le_mul_of_nonneg_left hv o.hv
  have h₅ := congrArg (fun c => c * fullPeak x) o.sum
  apply (mul_le_mul_iff_right₀ o.hr_pos).mp
  rw [Z, LinearMap.sub_apply, LinearMap.add_apply]
  linarith only [P.ker x, h₁, h₂, h₃, h₄, h₅]

def bottom : o.Chart := o.standard 0 0 (-o.r⁻¹) (by simp [o.hr_pos.ne'])
  (EndMin.coord 2) (EndMin.coord 3) (EndMin.coord 0) (EndMin.coord 1)

theorem bottom_data :
    o.bottom.M 0 = 0 ∧ o.bottom.F 0 = max o.a (o.r⁻¹ + o.d) ∧
    Jet o.bottom.M 0 fullPeak ∧
    Jet o.bottom.S 0 (fun x => o.bottom.Z x) ∧ o.bottom.S 0 = o.r⁻¹ := by
  let P := o.bottom
  have hz : 0 < o.r⁻¹ := inv_pos.mpr o.hr_pos
  have hr : P.R 0 = 0 := by
    rw [P.r0]
    change max (max (0 : ℝ) 0) (-o.r⁻¹) = 0
    rw [max_self, max_eq_left (neg_nonpos.mpr hz.le)]
  have hs : P.S 0 = o.r⁻¹ := by
    rw [P.s0, hr]
    change max (0 : ℝ) (0+0 - -o.r⁻¹) = o.r⁻¹
    rw [zero_add, zero_sub, neg_neg, max_eq_right hz.le]
  have jj : Jet P.R 0 EndMin.B := by
    have je := (aff_jet P.a P.A).max_eq (aff_jet P.b P.B)
      (by rw [map_zero, map_zero, add_zero, add_zero]; rfl)
    exact je.max_left (aff_jet P.e P.E) (by
      rw [map_zero, map_zero, map_zero, add_zero, add_zero, add_zero]
      change -o.r⁻¹ < max (0 : ℝ) 0
      rw [max_self]
      exact neg_neg_of_pos hz)
  refine ⟨?_, ?_, ?_, ?_, hs⟩
  · rw [P.max0, hr, max_self]
  · rw [P.val0, hs]
  · rw [show (fullPeak : X4 → ℝ) = (fun x => max (EndMin.A x) (EndMin.B x)) from
      funext EndMin.peak]
    exact P.jQ.max_eq jj (P.q0.trans hr.symm)
  · exact jj.max_right (aff_jet (P.a+P.b-P.e) P.Z) (by
      rw [hr, map_zero, add_zero]
      change 0 < (0:ℝ)+0 - -o.r⁻¹
      simpa using hz)

theorem bottom_linear (ha : o.a < o.r⁻¹ + o.d) :
    Jet o.bottom.F 0 (fun x => o.bottom.Z x) := by
  obtain ⟨_, _, _, hj, he⟩ := o.bottom_data
  exact (shift_jet o.bottom.jQ o.a).max_right (shift_jet hj o.d)
    (by rw [o.bottom.q0, zero_add, he]; exact ha)

theorem bottom_not_neg (h : Balance w D s) (hs : s = -1) (hp : 0 < o.bottom.F 0) :
    False := by
  obtain ⟨hm, _, jm, js, he⟩ := o.bottom_data
  have ht : 0 < s * (o.bottom.M 0 - o.bottom.F 0) := by
    rw [hs, hm, neg_one_mul, zero_sub, neg_neg]
    exact hp
  rcases lt_trichotomy o.a (o.r⁻¹ + o.d) with ha | ha | ha
  · exact (o.bottom.both h ht jm (o.bottom_linear ha)).1.not_sub_peak (.lin _)
  · have jf := (shift_jet o.bottom.jQ o.a).max_eq (shift_jet js o.d)
      (by rw [o.bottom.q0, zero_add, he]; exact ha)
    obtain ⟨_, _, hu, hv, heq⟩ := (o.bottom.both h ht jm jf).1
    apply endMin (L := o.bottom.Z) _ hu hv heq
    intro x
    exact o.bottom.Z_le x (fullPeak_ge x 2) (fullPeak_ge x 3)
      (fullPeak_ge x 0) (fullPeak_ge x 1)
  · have jf := (shift_jet o.bottom.jQ o.a).max_left (shift_jet js o.d)
      (by rw [o.bottom.q0, zero_add, he]; exact ha)
    exact (o.bottom.both h ht jm jf).1.not_sub_peak (shPair o.bottom.U o.bottom.V)

theorem bounds (h : Balance w D s) : o.a ≤ 0 ∧ o.r⁻¹ + o.d ≤ 0 := by
  obtain ⟨hm, hf, _⟩ := o.bottom_data
  rw [← max_le_iff, ← hf]
  rcases h.sign with hs | hs
  · exact (o.bottom.le h hs).trans_eq hm
  · exact le_of_not_gt (o.bottom_not_neg h hs)

include o in
theorem pos (h : Balance w D s) : s = 1 := by
  refine h.sign.resolve_right fun hs => ?_
  have hp : 0 < o.p⁻¹ := inv_pos.mpr o.hp
  let P := o.standard o.p⁻¹ 0 0 (by simp [o.hp.ne']) (EndMin.coord 0) (EndMin.coord 1) (EndMin.coord 2) (EndMin.coord 3)
  have hr : P.R 0 = o.p⁻¹ := by
    rw [P.r0]
    change max (max o.p⁻¹ 0) 0 = o.p⁻¹
    rw [max_eq_left hp.le, max_eq_left hp.le]
  have ht : P.S 0 = o.p⁻¹ := by
    rw [P.s0, hr]
    change max o.p⁻¹ (o.p⁻¹+0-0) = o.p⁻¹
    rw [add_zero, sub_zero, max_self]
  have hge := P.ge h hs
  rw [P.max0, P.val0, hr, ht, max_eq_right hp.le] at hge
  obtain ⟨ha, hd⟩ := o.bounds h
  exact (not_lt_of_ge hge) (max_lt (ha.trans_lt hp)
    (by linarith only [hd, inv_pos.mpr o.hr_pos]))

end MaxFive.EndPoint.Two
end
end


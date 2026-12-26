import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part01Base
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part02HorizontalLocal
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part04SeamCoefficients
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part12EndJoinPairs
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part17CaseFrameModel
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part19EqualGermLine
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part23EqualSingleDupRidge
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part24VertRigid
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part25ParInteriorGap
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part26ParDupCases
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part30ParSeamsStaticEven

/- BorderTable -/
section
noncomputable section
namespace MaxFive.Twin.EdgeTable

structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def rise (r x : ℝ) := rel (x+r) - rel x

def fall (r x : ℝ) := rel (x-r) - rel x

theorem rise_interior {l r x : ℝ} (hl : 0 < l) (hr : l < r) (e : rise r x = l) :
    x = l-r := by
  unfold rise at e
  rcases le_total 0 x with hx|hx
  · rw [rel_of_nonneg hx,rel_of_nonneg (show 0 ≤ x+r by linarith)] at e
    linarith
  · rw [rel_of_nonpos hx] at e
    have hn : 0 ≤ x+r := by
      by_contra! h'
      rw [rel_of_nonpos h'.le] at e
      linarith
    rw [rel_of_nonneg hn] at e
    linarith

theorem rise_zero {r x : ℝ} (hr : 0 < r) (e : rise r x = 0) : x ≤ -r := by
  unfold rise at e
  rcases le_total 0 x with hx|hx
  · rw [rel_of_nonneg hx] at e
    linarith only [e,hr,le_rel (x+r)]
  · rw [rel_of_nonpos hx] at e
    linarith only [e,le_rel (x+r)]

theorem opposite_rise (r x : ℝ) : rise r (x-r) = -fall r x := by
  rw [rise,fall,sub_add_cancel,neg_sub]

theorem nonzero {l r : ℝ} {X : Quad} (hl : 0 < l) (hr : l < r)
    (sum : X.a+X.b = X.c+X.d)
    (a : rise r X.a - l = 0) (b : fall r X.b + l = 0)
    (c : rise r X.c = 0) (d : fall r X.d = 0) : False := by
  have ha := rise_interior hl hr (sub_eq_zero.mp a)
  have hb := rise_interior hl hr (x := X.b-r) (by rw [opposite_rise];linarith)
  have hc := rise_zero (hl.trans hr) c
  have hd := rise_zero (hl.trans hr) (x := X.d-r) (by rw [opposite_rise,d,neg_zero])
  linarith only [sum,ha,hb,hc,hd,hl]

private theorem both_off {x y : ℝ} (hne : x ≠ y) (e : rel x = rel y) : x ≤ 0 ∧ y ≤ 0 := by
  rcases le_total x 0 with hx|hx
  · exact ⟨hx,(le_rel _).trans_eq (e.symm.trans (rel_of_nonpos hx))⟩
  rcases le_total y 0 with hy|hy
  · exact ⟨(le_rel _).trans_eq (e.trans (rel_of_nonpos hy)),hy⟩
  rw [rel_of_nonneg hx,rel_of_nonneg hy] at e
  exact (hne e).elim

private theorem left_pos {x y : ℝ} (hlt : y < x) (e : rel x ≠ rel y) : 0 < x := by
  by_contra! h'
  exact e ((rel_of_nonpos h').trans (rel_of_nonpos (hlt.le.trans h')).symm)

/-- Compare four rays with the same transverse displacement in opposite pairs.
    Equality of the lower transverse sums substitutes for a limit argument. -/
theorem rigid {X Y : Quad} {s l r u v : ℝ} (hl : 0 < l) (hs : s = 1 ∨ s = -1)
    (sum : X.a+X.b = X.c+X.d)
    (a : X.a - Y.a = v) (b : X.b - Y.b = -v)
    (c : X.c - Y.c = v) (d : X.d - Y.d = -v)
    (e : u+s*(rel X.a - rel Y.a) = 0) (f : -u+s*(rel X.b - rel Y.b) = 0)
    (g : rel X.c = rel Y.c) (h : rel X.d = rel Y.d)
    (ha : 0 ≤ s*(rise r X.a-l)) (hb : 0 ≤ s*(fall r X.b+l))
    (transport : 0 < s*(fall r X.b+l) → fall r X.b = fall r Y.b → rise r X.a = rise r Y.a)
    (hr : 0 < r) : u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · have h₁ : X.a = Y.a := sub_eq_zero.mp (a.trans hv)
    rw [h₁,sub_self,mul_zero,add_zero] at e
    exact ⟨e,hv⟩
  obtain ⟨cx,cy⟩ := both_off (show X.c ≠ Y.c by intro h'; apply hv; linarith) g
  obtain ⟨dx,dy⟩ := both_off (show X.d ≠ Y.d by intro h'; apply hv; linarith) h
  have hu : u = 0 := by
    by_contra hu
    have he : rel X.a ≠ rel Y.a := by
      intro h'
      rw [h',sub_self,mul_zero,add_zero] at e
      exact hu e
    have hf : rel X.b ≠ rel Y.b := by
      intro h'
      rw [h',sub_self,mul_zero,add_zero,neg_eq_zero] at f
      exact hu f
    rcases lt_or_gt_of_ne hv with hv|hv
    · have hx := left_pos (show X.a < Y.a by linarith only [a,hv]) he.symm
      have hy := left_pos (show Y.b < X.b by linarith only [b,hv]) hf
      linarith only [sum,hx,hy,cy,dx,a,c]
    · have hx := left_pos (show Y.a < X.a by linarith only [a,hv]) he
      have hy := left_pos (show X.b < Y.b by linarith only [b,hv]) hf.symm
      linarith only [sum,hx,hy,cx,dy,b,d]
  have sn : s ≠ 0 := by rcases hs with e|e <;> simp [e]
  rw [hu,zero_add] at e
  rw [hu,neg_zero,zero_add] at f
  obtain ⟨ax,ay⟩ := both_off (show X.a ≠ Y.a by intro h';apply hv;linarith)
    (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left sn))
  obtain ⟨bx,by'⟩ := both_off (show X.b ≠ Y.b by intro h';apply hv;linarith)
    (sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left sn))
  have bot (x : ℝ) (hx : x ≤ 0) : fall r x = 0 := by
    rw [fall,rel_of_nonpos (by linarith),rel_of_nonpos hx,sub_zero]
  have hp : 0 < s*(fall r X.b+l) := by
    rw [bot _ bx,zero_add] at hb ⊢
    exact lt_of_le_of_ne hb (mul_ne_zero sn hl.ne').symm
  have hxy := transport hp ((bot _ bx).trans (bot _ by').symm)
  have hpos : 0 < rise r X.a := by
    rcases hs with hs|hs
    · rw [hs,one_mul] at ha
      exact hl.trans_le (sub_nonneg.mp ha)
    · rw [hs,neg_one_mul,bot _ bx] at hp
      linarith only [hl,hp]
  rw [rise,rel_of_nonpos ax,sub_zero] at hpos
  rw [rise,rise,rel_of_nonpos ax,rel_of_nonpos ay,sub_zero,sub_zero] at hxy
  have hx : 0 ≤ X.a+r := le_of_not_gt fun h' => hpos.ne (rel_of_nonpos h'.le).symm
  have hy : 0 ≤ Y.a+r := le_of_not_gt fun h' => hpos.ne ((rel_of_nonpos h'.le).symm.trans hxy.symm)
  rw [rel_of_nonneg hx,rel_of_nonneg hy] at hxy
  exact False.elim (hv (by linarith only [hxy,a]))

end MaxFive.Twin.EdgeTable
end
end

/- BorderValues -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {H : Submodule ℝ X} {F : m.Field H}
variable {x z w y : X} {l r L R : ℝ}
open EdgeTable

def Field.edges (F : m.Field H) (z x y : X) : Quad :=
  ⟨F.edgeY z (-x+y), F.edgeY z (-x+ -y), F.edgeY z (x+y), F.edgeY z (x+ -y)⟩

theorem Field.edges_sum (F : m.Field H) (x z y : X) (px : F.v.d z x = 0)
    (nx : F.v.d z (-x) = 0) (dx : m.v.delta x = 0) :
    (F.edges z x y).a + (F.edges z x y).b = (F.edges z x y).c + (F.edges z x y).d := by
  have h₁ : F.v.K (-x+y) = F.v.K (x+ -y) := by
    rw [show -x+y = -(x+ -y) by abel,F.v.core.even]
  have h₂ : F.v.K (-x+ -y) = F.v.K (x+y) := by
    rw [← neg_add,F.v.core.even]
  rw [F.v.d_neg] at nx
  rw [Profile.d] at px
  simp only [edges,edgeY,Profile.d,map_add,map_neg,dx,h₁,h₂]
  linarith only [nx,px]

theorem Field.edges_shift (F : m.Field H) (x z w y : X)
    (h : F.v.d z x = F.v.d w x) :
    (F.edges z x y).a - (F.edges w x y).a = F.v.d z y - F.v.d w y ∧
    (F.edges z x y).b - (F.edges w x y).b = -(F.v.d z y - F.v.d w y) ∧
    (F.edges z x y).c - (F.edges w x y).c = F.v.d z y - F.v.d w y ∧
    (F.edges z x y).d - (F.edges w x y).d = -(F.v.d z y - F.v.d w y) := by
  simp only [edges,edgeY,Profile.d,map_add,map_neg] at h ⊢
  exact ⟨by linarith only [h],by linarith only [h],by linarith only [h],by linarith only [h]⟩

structure EdgeReadout {m : Twin} {H : Submodule ℝ X}
    (F : m.Field H) (z x y : X) (L R : ℝ) : Prop where
  a : F.t.loss z (-x+y) = m.v.s * (rise R (F.edges z x y).a-L)
  b : F.t.loss z (-x+ -y) = m.v.s * (fall R (F.edges z x y).b+L)
  c : F.t.loss z (x+y) = m.v.s * rise R (F.edges z x y).c
  d : F.t.loss z (x+ -y) = m.v.s * fall R (F.edges z x y).d

theorem EdgeBlock.readout (b : EdgeBlock F z x y) (h : m.ParEdge l r) (g : F.Good z)
    (e : z ∈ m.W) (u : m.u.g z = 0) (v : m.v.g z = 0) (n : 0 < m.N z)
    (dx : m.u.delta x = 0) (dx' : m.v.delta x = 0)
    (dy : m.u.delta y = m.v.s * L) (dy' : m.v.delta y = R)
    (px : 0 < F.u.d z x) (nx : F.u.d z (-x) < 0) : EdgeReadout F z x y L R := by
  have neg (w : X) (a : EdgeSample F z (-x) w) : F.t.loss z (-x+w) =
      -m.u.delta w + m.v.s * (rel (F.edgeY z (-x+w) + m.v.delta w) - rel (F.edgeY z (-x+w))) := by
    obtain ⟨j,k⟩ := a.neg nx
    have j' : 0 ≤ F.edgeX z (-x+w) := sub_nonneg.mpr (sub_nonpos.mp k.le)
    have e' : F.edgeY z (-x+w) + m.v.delta w = F.v.d z (-x+w) := by
      rw [Field.edgeY,map_add,map_neg,dx']
      ring
    rw [Field.edge_loss h g e u v n,rel_of_nonneg (neg_nonneg.mpr j.le),rel_of_nonneg j',e',
      Field.edgeX,map_add,map_neg,dx]
    ring
  have pos (w : X) (a : EdgeSample F z x w) : F.t.loss z (x+w) =
      m.v.s * (rel (F.edgeY z (x+w) + m.v.delta w) - rel (F.edgeY z (x+w))) := by
    obtain ⟨j,k⟩ := a.sign px
    have j' : F.edgeX z (x+w) ≤ 0 := sub_nonpos.mpr (sub_nonneg.mp k.le)
    have e' : F.edgeY z (x+w) + m.v.delta w = F.v.d z (x+w) := by
      rw [Field.edgeY,map_add,dx']
      ring
    rw [Field.edge_loss h g e u v n,rel_of_nonpos (neg_nonpos.mpr j.le),rel_of_nonpos j',e',
      sub_zero,zero_add]
  constructor
  · rw [neg _ b.a,dy,dy',rise,Field.edges]
    ring
  · rw [neg _ b.b,map_neg,map_neg,dy,dy']
    simp only [fall,Field.edges,sub_eq_add_neg]
    ring
  · rw [pos _ b.c,dy',rise,Field.edges]
  · rw [pos _ b.d,map_neg,dy']
    simp only [fall,Field.edges,sub_eq_add_neg]

end MaxFive.Twin
end
end

/- BorderAnti -/
section
noncomputable section
namespace MaxFive.Twin.EdgePair

variable {m : Twin} {H : Submodule ℝ X} {F : m.Field H}
variable {x z w y : X} {l r : ℝ}
variable (e : EdgePair F x z w) (h : m.ParEdge l r)

include e h in
theorem n_equal (hu : F.u.d z y = F.u.d w y) (hv : F.v.d z y = F.v.d w y)
    (ht : F.t.d z y = F.t.d w y) : F.n.d z y = F.n.d w y := by
  have ha := e.equal_A h y
  simp only [Field.edgeA,Field.ap,hu,hv,ht] at ha
  linarith only [ha]

include e h in
theorem reverse_total (hu : F.u.d z y = F.u.d w y) (hv : F.v.d z y = F.v.d w y)
    (ht : F.t.d z y = F.t.d w y) (tz : m.T z = 0) (tw : m.T w = 0) :
    F.total (-z) y = F.total (-w) y := by
  have ht' (a : X) (ha : a ∈ H) : F.t.d z a = F.t.d w a := by
    rw [F.t.d_zero e.gz.t tz _ ha,F.t.d_zero e.gw.t tw _ ha]
  have hn' (a : X) (ha : a ∈ H) : F.n.d z a = F.n.d w a := by
    apply e.n_equal h _ _ (ht' a ha)
    · rw [F.u.d_zero e.gz.u e.uz _ ha,F.u.d_zero e.gw.u e.uw _ ha]
    · rw [F.v.d_zero e.gz.v e.vz _ ha,F.v.d_zero e.gw.v e.vw _ ha]
  obtain ⟨t₁,n₁⟩ := h.nonneg (m.W.neg_mem e.mz)
  obtain ⟨t₂,n₂⟩ := h.nonneg (m.W.neg_mem e.mw)
  have ta := F.t.matched m.shT e.gz.t e.gw.t ht'
  have na := F.n.matched m.shN e.gz.n e.gw.n hn'
  rw [Field.total,Field.total,F.t.same_loss e.gz.t e.gw.t ht t₁ t₂ ta,
    F.n.same_loss e.gz.n e.gw.n (e.n_equal h hu hv ht) n₁ n₂ na]

include e h in
theorem anti {y : X} (hy : m.u.delta y ≠ 0)
    (hu : F.u.d z y = F.u.d w y) (hv : F.v.d z y = F.v.d w y)
    (ht : F.t.d z y = F.t.d w y) (tz : m.T z = 0) (tw : m.T w = 0) : False := by
  have a := e.reverse_total h hu hv ht tz tw
  have ez := (h.v_even e.mz).trans e.vz
  have ew := (h.v_even e.mw).trans e.vw
  rw [Field.edge_total h e.gz.neg (m.W.neg_mem e.mz) ez,
    Field.edge_total h e.gw.neg (m.W.neg_mem e.mw) ew,
    relJet_pos (neg_pos.mpr e.minus),relJet_pos (neg_pos.mpr e.minus),
    relJet_neg (neg_neg_of_pos e.plus),relJet_neg (neg_neg_of_pos e.plus),
    Field.edgeX,Field.edgeY,Field.edgeY,F.v.eq_reverse e.gz.v e.gw.v hv] at a
  exact hy (by linarith only [a])

end MaxFive.Twin.EdgePair
end
end

/- BorderHinge -/
section
noncomputable section
namespace MaxFive
namespace SplitHinge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {f g : E → ℝ}

structure Signed (f : E → ℝ) : Prop where
  sh : Shallow f
  hinge : Shallow (fun x => rel (f x))
  pos : ∃ x, 0 < f x
  neg : ∃ x, f x < 0

structure Mixed (f g : E → ℝ) : Prop where
  first : Signed f
  second : Signed g
  same : ∀ x, f x + f (-x) = g x + g (-x)
  pp : ∃ x, 0 < f x ∧ 0 < g x
  pn : ∃ x, 0 < f x ∧ g x < 0

structure Split (f : E → ℝ) (P : Form E) (a : ℝ) : Prop where
  odd : ∀ x, f x - f (-x) = P x
  even : ∀ x, f x + f (-x) = a*|P x|
  pos : ∀ x, 0 < f x → 0 < P x
  neg : ∀ x, f x < 0 → P x < 0

theorem Signed.split (h : Signed f) (P : Form E)
    (hP : ∀ x, f x - f (-x) = P x) (hn : P ≠ 0) :
    ∃ a : ℝ, Split f P a := by
  obtain ⟨q,hq⟩ := h.hinge.odd
  have ker : LinearMap.ker P ≤ LinearMap.ker q := by
    intro x hx
    rw [LinearMap.mem_ker,← hq,sub_eq_zero.mp ((hP x).trans hx),sub_self]
  obtain ⟨a,ha⟩ := Shallow.smul_of_ker_le hn ker
  have eq (x : E) : rel (f x) - rel (f (-x)) = a*P x := by
    rw [hq,ha,LinearMap.smul_apply,smul_eq_mul]
  have ne0 : a ≠ 0 := by
    intro he
    obtain ⟨x,hx⟩ := h.pos
    obtain ⟨z,hz,hp⟩ := positive_off_kernel h.sh.cont hn hx
    have e := eq z
    rw [he,zero_mul,rel_of_nonneg hp.le] at e
    have hp' : 0 < f (-z) := lt_of_not_ge fun h' => by
      rw [rel_of_nonpos h'] at e
      linarith only [hp,e]
    rw [rel_of_nonneg hp'.le,hP] at e
    exact hz e
  have ne1 : a ≠ 1 := by
    intro he
    obtain ⟨x,hx⟩ := h.neg
    obtain ⟨z,hz,hp⟩ := positive_off_kernel h.sh.cont.neg hn (x := x) (neg_pos.mpr hx)
    have hp : f z < 0 := neg_pos.mp hp
    have e := eq z
    rw [he,one_mul,rel_of_nonpos hp.le] at e
    have hp' : f (-z) < 0 := lt_of_not_ge fun h' => by
      rw [rel_of_nonneg h'] at e
      linarith only [hp,e,hP z]
    rw [rel_of_nonpos hp'.le,sub_zero] at e
    exact hz e.symm
  have cross (x : E) (hx : 0 < P x) : 0 < f x ∧ f (-x) < 0 := by
    constructor
    · by_contra! h'
      have hx' : f (-x) ≤ 0 := by linarith only [hx,h',hP x]
      have e := eq x
      rw [rel_of_nonpos h',rel_of_nonpos hx',sub_zero] at e
      exact (mul_ne_zero ne0 hx.ne') e.symm
    · by_contra! h'
      have hx' : 0 ≤ f x := by linarith only [hx,h',hP x]
      have e := eq x
      rw [rel_of_nonneg hx',rel_of_nonneg h',hP] at e
      exact ne1 (mul_right_cancel₀ hx.ne' (by simpa only [one_mul] using e.symm))
  have evPos (x : E) (hx : 0 < P x) : f x + f (-x) = (2*a-1)*|P x| := by
    obtain ⟨h₁,h₂⟩ := cross x hx
    have e := eq x
    rw [rel_of_nonneg h₁.le,rel_of_nonpos h₂.le] at e
    rw [abs_of_pos hx]
    linear_combination 2*e - hP x
  have ev (x : E) : f x + f (-x) = (2*a-1)*|P x| := by
    have hc : Continuous (fun z => abs (f z + f (-z) - (2*a-1)*|P z|)) :=
      ((h.sh.cont.add (h.sh.cont.comp continuous_neg)).sub
        (continuous_const.mul P.continuous_of_finiteDimensional.abs)).abs
    by_contra he
    obtain ⟨z,hz,hb⟩ := positive_off_kernel hc hn (x := x) (abs_pos.mpr (sub_ne_zero.mpr he))
    apply (abs_pos.mp hb)
    apply sub_eq_zero.mpr
    rcases lt_or_gt_of_ne hz with hn|hp
    · simpa only [map_neg,abs_neg,neg_neg,add_comm] using evPos (-z) (by simpa using hn)
    · exact evPos z hp
  have zero (x : E) (hx : P x = 0) : f x = 0 := by
    have e := ev x
    rw [hx,abs_zero,mul_zero] at e
    linarith only [e,hP x,hx]
  refine ⟨2*a-1,hP,ev,?_,?_⟩
  · intro x hx
    rcases lt_trichotomy (P x) 0 with ht|ht|ht
    · have hd := (cross (-x) (by simpa using ht)).2
      rw [neg_neg] at hd
      exact (hd.not_ge hx.le).elim
    · exact (hx.ne' (zero x ht)).elim
    · exact ht
  · intro x hx
    rcases lt_trichotomy (P x) 0 with ht|ht|ht
    · exact ht
    · exact (hx.ne (zero x ht)).elim
    · exact ((cross x ht).1.not_ge hx.le).elim


theorem Signed.not_even (hf : Signed f) (hg : Signed g) (hev : ∀ x, f x = f (-x))
    (hs : ∀ x, f x + f (-x) = g x + g (-x)) :
    ∀ x, g x = g (-x) := by
  obtain ⟨Q,hQ⟩ := hg.sh.odd
  by_cases hn : Q = 0
  · intro x
    exact sub_eq_zero.mp (by rw [hQ,hn,LinearMap.zero_apply])
  obtain ⟨a,ha⟩ := hg.split Q hQ hn
  obtain ⟨x,hx⟩ := hf.pos
  obtain ⟨y,hy⟩ := hf.neg
  rcases le_total a 0 with e|e
  · have h := mul_nonpos_of_nonpos_of_nonneg e (abs_nonneg (Q x))
    exact False.elim (by linarith only [hx,hev x,hs x,ha.even x,h])
  · have h := mul_nonneg e (abs_nonneg (Q y))
    exact False.elim (by linarith only [hy,hev y,hs y,ha.even y,h])

theorem Mixed.linear (h : Mixed f g) :
    ∃ A B : Form E, LinearMap.ker A ≠ LinearMap.ker B ∧ A ≠ 0 ∧ B ≠ 0 ∧
      (∀ x, f x = A x) ∧ (∀ x, g x = B x) := by
  obtain ⟨P,hP⟩ := h.first.sh.odd
  obtain ⟨Q,hQ⟩ := h.second.sh.odd
  obtain ⟨x,hx,hy⟩ := h.pp
  obtain ⟨z,hz,hw⟩ := h.pn
  have np : P ≠ 0 := by
    intro e
    have ev (v : E) : f v = f (-v) := sub_eq_zero.mp (by rw [hP,e,LinearMap.zero_apply])
    have q := h.first.not_even h.second ev h.same
    linarith only [hz,hw,ev z,q z,h.same z]
  have nq : Q ≠ 0 := by
    intro e
    have ev (v : E) : g v = g (-v) := sub_eq_zero.mp (by rw [hQ,e,LinearMap.zero_apply])
    have p := h.second.not_even h.first ev (fun v => (h.same v).symm)
    linarith only [hz,hw,ev z,p z,h.same z]
  obtain ⟨a,ha⟩ := h.first.split P hP np
  obtain ⟨b,hb⟩ := h.second.split Q hQ nq
  have ne : LinearMap.ker P ≠ LinearMap.ker Q := by
    intro e
    obtain ⟨k,hk⟩ := Shallow.smul_of_ker_le np e.le
    have h₁ := hb.pos x hy
    have h₂ := hb.neg z hw
    rw [hk,LinearMap.smul_apply,smul_eq_mul] at h₁ h₂
    have hp : 0 < k := pos_of_mul_pos_left h₁ (ha.pos x hx).le
    exact h₂.not_ge (mul_pos hp (ha.pos z hz)).le
  obtain ⟨v,hv,hw⟩ := Shallow.exists_ker_witness np nq ne
  obtain ⟨v',hv',hw'⟩ := Shallow.exists_ker_witness nq np ne.symm
  have ea : a = 0 := by
    have e := (ha.even v').symm.trans ((h.same v').trans (hb.even v'))
    rw [hv',abs_zero,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (abs_pos.mpr hw').ne'
  have eb : b = 0 := by
    have e := (hb.even v).symm.trans ((h.same v).symm.trans (ha.even v))
    rw [hv,abs_zero,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (abs_pos.mpr hw).ne'
  refine ⟨(1/2:ℝ) • P,(1/2:ℝ) • Q,?_,?_,?_,?_,?_⟩
  · have k₁ : LinearMap.ker ((1/2:ℝ) • P) = LinearMap.ker P := by
      ext u
      simp [LinearMap.mem_ker]
    have k₂ : LinearMap.ker ((1/2:ℝ) • Q) = LinearMap.ker Q := by
      ext u
      simp [LinearMap.mem_ker]
    rwa [k₁,k₂]
  · exact smul_ne_zero (by norm_num) np
  · exact smul_ne_zero (by norm_num) nq
  · intro u
    have e := ha.even u
    rw [ea,zero_mul] at e
    rw [LinearMap.smul_apply,smul_eq_mul]
    linarith only [e,hP u]
  · intro u
    have e := hb.even u
    rw [eb,zero_mul] at e
    rw [LinearMap.smul_apply,smul_eq_mul]
    linarith only [e,hQ u]

end SplitHinge
end MaxFive
end
end

/- BorderLinear -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin

variable {m : Twin} {p : X}

theorem ParFace.hinge_on (h : m.ParFace) (hp : p ∈ m.W) (hz : m.u.g p = 0)
    (hj : Shallow (fun z : m.W => peakJet p z.val)) {D : X → ℝ} (hd : Jet m.u.g p D) :
    Shallow (fun z : m.W => rel (D z.val)) := by
  obtain ⟨G,hG,hsh⟩ := m.shAp.jet p
  convert hj.sub (hsh.comp m.W.subtype) using 1
  funext z
  have e := (hd.rel_of_zero hz)
  have hv : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h₁,h₂,h₃⟩ := (hv.and (((Jet.peak5 p) z.val).and
    ((hG z.val).and (e z.val)))).exists
  change rel (D z.val) = peakJet p z.val - G z.val
  change rel (m.u.g (p+t • z.val)) = rel (m.u.g p) + t*rel (D z.val) at h₃
  have k := h.peak_on (m.W.add_mem hp (m.W.smul_mem t z.property))
  apply mul_left_cancel₀ ht.ne'
  linear_combination h.peak_on hp - k + h₁ - h₂ - h₃

theorem ParFace.linear_at (h : m.ParFace) (hp : m.FourBits p)
    (hj : Shallow (fun z : m.W => peakJet p z.val))
    (hk : Shallow (fun z : m.W => peakJet (-p) z.val)) :
    ∃ A B : Form m.W, LinearMap.ker A ≠ LinearMap.ker B ∧ A ≠ 0 ∧ B ≠ 0 ∧
      (∀ᶠ z : m.W in 𝓝 0, m.u.g (p+z.val) = A z ∧ m.u.g (-(p+z.val)) = B z) := by
  obtain ⟨D,hD,d⟩ := m.u.sh.jet p
  obtain ⟨G,hG,g⟩ := m.u.sh.jet (-p)
  let f := fun z : m.W => D z.val
  let k := fun z : m.W => G (-z.val)
  have hs : Shallow f := d.comp m.W.subtype
  have ht : Shallow k := g.comp (-m.W.subtype)
  have hu : Shallow (fun z : m.W => rel (f z)) := h.hinge_on hp.mem hp.zero hj hD
  have hv : Shallow (fun z : m.W => rel (k z)) :=
    (h.hinge_on (m.W.neg_mem hp.mem) hp.neg_zero hk hG).comp (-LinearMap.id)
  have hu' : ∀ᶠ z in 𝓝 p, m.u.g z = D (z-p) ∧ m.u.g (-z) = G (-(z-p)) := by
    filter_upwards [m.u.sh.jet_local hD,
      (continuous_neg.continuousAt (x := p)).tendsto.eventually (m.u.sh.jet_local hG)]
      with z h₁ h₂
    rw [hp.zero,zero_add] at h₁
    rw [hp.neg_zero,zero_add,show -z- -p = -(z-p) by abel] at h₂
    exact ⟨h₁,h₂⟩
  have bits (B C : ℝ) (hb : B = 0 ∨ B = 1) (hc : C = 0 ∨ C = 1) :
      ∃ z : m.W, Bit (f z) B ∧ Bit (k z) C := by
    obtain ⟨z,⟨u,v⟩,hz,h₁,h₂⟩ := hp.bits hb hc (mem_nhdsWithin_of_mem_nhds hu')
    rw [u] at h₁
    rw [v] at h₂
    exact ⟨⟨z-p,m.W.sub_mem hz hp.mem⟩,h₁,h₂⟩
  obtain ⟨x,hx,hy⟩ := bits 1 1 (.inr rfl) (.inr rfl)
  obtain ⟨y,hy₁,hy₂⟩ := bits 1 0 (.inr rfl) (.inl rfl)
  obtain ⟨z,hz,hz'⟩ := bits 0 0 (.inl rfl) (.inl rfl)
  simp only [Bit,one_ne_zero,zero_ne_one,false_and,true_and,false_or,or_false] at hx hy hy₁ hy₂ hz hz'
  have mix : SplitHinge.Mixed f k := by
    refine ⟨⟨hs,hu,⟨x,hx⟩,⟨z,hz⟩⟩,⟨ht,hv,⟨x,hy⟩,⟨z,hz'⟩⟩,?_,⟨x,hx,hy⟩,⟨y,hy₁,hy₂⟩⟩
    intro a
    obtain ⟨L,hL⟩ := m.u.sh.jet_odd_eq hD hG
    have e := hL (-a.val)
    rw [map_neg] at e
    change D a.val + D (-a.val) = G (-a.val) + G (-(-a.val))
    linarith only [e,hL a.val]
  obtain ⟨A,B,hker,hA,hB,eA,eB⟩ := mix.linear
  refine ⟨A,B,hker,hA,hB,?_⟩
  have hc : Tendsto (fun z : m.W => p+z.val) (𝓝 0) (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).add
      ((continuous_subtype_val.continuousAt (x := (0 : m.W))).tendsto)
  filter_upwards [hc.eventually hu'] with a he
  rw [add_sub_cancel_left] at he
  exact ⟨he.1.trans (eA _),he.2.trans (eB _)⟩

end MaxFive.Twin
end
end

/- BorderTie -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin.EdgeTie

theorem kink_nonneg (z y : X) : 0 ≤ peakJet z y + peakJet z (-y) := by
  obtain ⟨i,hi⟩ := winners_nonempty z
  have p := peakJet_ge (mem_winners.mp hi) y
  have q := peakJet_ge (mem_winners.mp hi) (-y)
  rw [Pi.neg_apply] at q
  linarith only [p,q]

theorem kink_tie {z y : X} (e : 0 < peakJet z y + peakJet z (-y)) :
    2 ≤ (winners z).card := by
  obtain ⟨i,hi,ei⟩ := peakJet_at (z := z) (u := y)
  obtain ⟨j,hj,ej⟩ := peakJet_at (z := z) (u := -y)
  have ne : i ≠ j := by
    intro h
    rw [ei,ej,Pi.neg_apply,h,add_neg_cancel] at e
    exact lt_irrefl _ e
  have sub : ({i,j} : Finset (Fin 5)) ⊆ winners z := by
    intro k hk
    rcases mem_insert.mp hk with rfl|h
    · exact mem_winners.mpr hi
    · rw [mem_singleton.mp h]
      exact mem_winners.mpr hj
  simpa [ne] using card_le_card sub

theorem same {p z w : X} (h : 0 < peak5 p + peak5 (-p))
    (hs : z+w = (2:ℝ) • p)
    (v : winners z ⊆ winners p) (u : winners w ⊆ winners p)
    (n : 2 ≤ (winners (-p)).card)
    (k : 2 ≤ (winners z).card) (l : 2 ≤ (winners w).card) :
    winners z = winners w := by
  have hd : Disjoint (winners p) (winners (-p)) := by
    apply disjoint_left.mpr
    intro i hi hj
    change 0 < fullPeak p + fullPeak (-p) at h
    rw [← mem_winners.mp hi,← mem_winners.mp hj,Pi.neg_apply,add_neg_cancel] at h
    exact lt_irrefl _ h
  have hnd : ¬Disjoint (winners z) (winners w) := by
    intro d
    have a := card_le_univ (winners p ∪ winners (-p))
    have b := card_le_card (union_subset v u)
    rw [card_union_of_disjoint hd,Fintype.card_fin] at a
    rw [card_union_of_disjoint d] at b
    omega
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hnd
  have hz : fullPeak z + fullPeak w = 2 * fullPeak p := by
    have e := congrFun hs i
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mem_winners.mp hi,
      mem_winners.mp hj,mem_winners.mp (v hi)] at e
    exact e
  ext j
  have e := congrFun hs j
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e
  constructor
  · intro h₁
    exact mem_winners.mpr (by linarith only [e,hz,mem_winners.mp h₁,mem_winners.mp (v h₁)])
  · intro h₁
    exact mem_winners.mpr (by linarith only [e,hz,mem_winners.mp h₁,mem_winners.mp (u h₁)])

theorem same_jet {z w : X} (h : winners z = winners w) : peakJet z = peakJet w := by
  funext x
  apply le_antisymm
  · apply peakJet_le
    intro i hi
    exact peakJet_ge (mem_winners.mp (h ▸ mem_winners.mpr hi : i ∈ winners w)) x
  · apply peakJet_le
    intro i hi
    exact peakJet_ge (mem_winners.mp (h.symm ▸ mem_winners.mpr hi : i ∈ winners z)) x

end MaxFive.Twin.EdgeTie
end
end

/- BorderWindow -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin

structure EdgeWindow {m : Twin} (p : X) (A B : Form m.W) (z : m.W) : Prop where
  mem : p ∈ m.W
  near : ∀ᶠ a : m.W in 𝓝 z,
    m.u.g (p + a.val) = A a ∧ m.u.g (-(p+a.val)) = B a

namespace EdgeWindow
variable {m : Twin} {p : X} {A B : Form m.W} {z : m.W}

theorem here (w : EdgeWindow p A B z) :
    m.u.g (p+z.val) = A z ∧ m.u.g (-(p+z.val)) = B z := w.near.self_of_nhds

theorem point (w : EdgeWindow p A B z) : p+z.val ∈ m.W := m.W.add_mem w.mem z.property

theorem step (w : EdgeWindow p A B z) (y : m.W) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      m.u.g (p+z.val+t • y.val) = A z + t*A y ∧
      m.u.g (-(p+z.val+t • y.val)) = B z + t*B y := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto (fun t : ℝ => z+t • y) (𝓝[>] 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add (ht.smul (tendsto_const_nhds (x := y)))
  filter_upwards [hc.eventually w.near] with t h
  change m.u.g (p+(z.val+t • y.val)) = A (z+t • y) ∧
    m.u.g (-(p+(z.val+t • y.val))) = B (z+t • y) at h
  rw [← add_assoc,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  exact h

theorem odd_jet (w : EdgeWindow p A B z) (h : m.ParFace) (y : m.W) :
    peakJet (p+z.val) y.val - peakJet (-(p+z.val)) (-y.val) =
      m.shAp.oddForm y.val + relJet (A z) (A y) - relJet (B z) (B y) := by
  have odd (a : X) (ha : a ∈ m.W) :
      peak5 a - peak5 (-a) = m.shAp.oddForm a + rel (m.u.g a) - rel (m.u.g (-a)) := by
    rw [h.peak_on ha,h.peak_on (m.W.neg_mem ha),Shallow.oddForm_apply]
    ring
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have h₁ := (Jet.lin (z := z) A).rectify y
  have h₂ := (Jet.lin (z := z) B).rectify y
  obtain ⟨t,ht,⟨ea,eb⟩,ha,hb,hc,hd⟩ := (pos.and ((w.step y).and (h₁.and (h₂.and
    (((Jet.peak5 (p+z.val)) y.val).and ((Jet.peak5 (-(p+z.val))) (-y.val))))))).exists
  simp only [map_add,map_smul,smul_eq_mul] at ha hb
  have e := odd _ (m.W.add_mem w.point (m.W.smul_mem t y.property))
  rw [ea,eb,map_add,map_smul,smul_eq_mul,neg_add,← smul_neg] at e
  have f := odd _ w.point
  rw [w.here.1,w.here.2] at f
  apply mul_left_cancel₀ ht.ne'
  linarith only [e,f,ha,hb,hc,hd]

theorem even_jet (w : EdgeWindow p A B z) (h : m.ParFace) (y : m.W) :
    peakJet (p+z.val) y.val + peakJet (p+z.val) (-y.val) -
      (peakJet (-(p+z.val)) y.val + peakJet (-(p+z.val)) (-y.val)) =
    relJet (A z) (A y) + relJet (A z) (-(A y)) -
      (relJet (B z) (B y) + relJet (B z) (-(B y))) := by
  have e := w.odd_jet h (-y)
  change peakJet (p+z.val) (-y.val) - peakJet (-(p+z.val)) (- -y.val) =
    m.shAp.oddForm (-y.val) + relJet (A z) (A (-y)) - relJet (B z) (B (-y)) at e
  rw [map_neg,map_neg,map_neg,neg_neg] at e
  linarith only [e,w.odd_jet h y]

theorem tie (w : EdgeWindow p A B z) (h : m.ParFace) (ha : A z = 0)
    {y : m.W} (hy : A y ≠ 0) (hb : B y = 0) :
    2 ≤ (winners (p+z.val)).card := by
  have e := w.even_jet h y
  have zero : relJet (B z) 0 = 0 := by
    rcases lt_trichotomy (B z) 0 with hn|hz|hp
    · rw [relJet_neg hn]
    · rw [hz,relJet_zero,rel_of_nonneg le_rfl]
    · rw [relJet_pos hp]
  rw [ha,hb,neg_zero,zero,relJet_zero,relJet_zero,rel_abs,rel_abs,abs_neg] at e
  apply EdgeTie.kink_tie (y := y.val)
  linarith only [e,abs_pos.mpr hy,EdgeTie.kink_nonneg (-(p+z.val)) y.val]

theorem tie_rev (w : EdgeWindow p A B (0 : m.W)) (h : m.ParFace)
    {y : m.W} (hy : B y ≠ 0) (ha : A y = 0) :
    2 ≤ (winners (-p)).card := by
  have e := w.even_jet h y
  simp only [Submodule.coe_zero,add_zero,map_zero,ha,neg_zero,relJet_zero,
    rel_abs,abs_neg,abs_zero] at e
  apply EdgeTie.kink_tie (y := y.val)
  linarith only [e,abs_pos.mpr hy,EdgeTie.kink_nonneg p y.val]

end EdgeWindow
end MaxFive.Twin
end
end

/- BorderChoose -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin
namespace EdgeWindow
variable {m : Twin} {p : X} {A B : Form m.W} {z : m.W}
variable {l r : ℝ} {H : Submodule ℝ X} {F : m.Field H}

theorem slope (w : EdgeWindow p A B z) (hf : F.Good (p+z.val)) (x : m.W) :
    F.u.d (p+z.val) x.val = A x := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,⟨k,_⟩,e⟩ := (hp.and ((w.step x).and ((F.u.jet hf.u) x.val))).exists
  apply mul_left_cancel₀ ht.ne'
  linarith only [w.here.1,k,e]

theorem slope_zero (w : EdgeWindow p A B z) (h : m.ParEdge l r)
    (hf : F.Good (p+z.val)) (ha : A z = 0) {x : m.W}
    (hx : A x < 0 ∨ B z < 0) :
    m.v.g (p+z.val) = 0 ∧ F.v.d (p+z.val) x.val = 0 := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have step0 : ∀ᶠ t : ℝ in 𝓝[>] 0, m.v.g (p+z.val+t • x.val) = 0 := by
    rcases hx with hx|hx
    · filter_upwards [hp,w.step x] with t ht e
      apply h.zero_of_neg _ (m.W.add_mem w.point (m.W.smul_mem t x.property))
      rw [e.1,ha,zero_add]
      exact mul_neg_of_pos_of_neg ht hx
    · have hn : ∀ᶠ y in 𝓝 (p+z.val), m.u.g (-y) < 0 :=
        (m.u.sh.cont.comp continuous_neg).continuousAt.eventually_lt_const (w.here.2.trans_lt hx)
      have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have hc : Tendsto (fun t : ℝ => p+z.val+t • x.val) (𝓝[>] 0) (𝓝 (p+z.val)) := by
        simpa using (tendsto_const_nhds (x := p+z.val)).add
          (ht.smul (tendsto_const_nhds (x := x.val)))
      filter_upwards [hc.eventually hn] with t ht
      exact h.zero_of_neg_rev (m.W.add_mem w.point (m.W.smul_mem t x.property)) ht
  have hz := tendsto_nhds_unique ((F.v.jet hf.v).tendsto x.val)
    ((tendsto_const_nhds (x := (0:ℝ))).congr' (step0.mono (fun _ e => e.symm)))
  obtain ⟨t,ht,hv,hd⟩ := (hp.and (step0.and ((F.v.jet hf.v) x.val))).exists
  refine ⟨hz,?_⟩
  apply mul_left_cancel₀ ht.ne'
  linarith only [hv,hd,hz]

theorem pair {a b : m.W} (w : EdgeWindow p A B a) (v : EdgeWindow p A B b)
    (h : m.ParEdge l r) (hs : H ≤ m.W) (hz : F.Good (p+a.val)) (hw : F.Good (p+b.val))
    (nz : 0 < m.N (p+a.val)) (nw : 0 < m.N (p+b.val)) (ha : A a = 0) (hb : A b = 0)
    (na : B a < 0) (nb : 0 < B b)
    (peak : peakJet (p+a.val) = peakJet (p+b.val)) {x : m.W} (hx : 0 < A x) :
    EdgePair F x.val (p+a.val) (p+b.val) := by
  obtain ⟨h₁,h₂⟩ := w.slope_zero h hz ha (x := x) (.inr na)
  have h₃ := (w.slope_zero h hz ha (x := -x) (.inr na)).2
  obtain ⟨h₄,h₅⟩ := v.slope_zero h hw hb (x := -x) (.inl (by simpa using hx))
  refine ⟨hs,hz,hw,nz,nw,w.here.1.trans ha,v.here.1.trans hb,h₁,h₄,
    w.here.2.trans_lt na,nb.trans_eq v.here.2.symm,peak,x.property,
    hx.trans_eq (w.slope hz x).symm,(w.slope hz x).trans (v.slope hw x).symm,?_,h₂,h₃,?_⟩
  · exact (w.slope hz (-x)).trans (by rw [map_neg,w.slope hz x])
  · change F.v.d (p+a.val) (-x.val) = 0 at h₃
    change F.v.d (p+b.val) (-x.val) = 0 at h₅
    linarith only [F.v.d_sum (p+a.val) x.val,F.v.d_sum (p+b.val) x.val,h₂,h₃,h₅]

end EdgeWindow
end MaxFive.Twin
end
end

/- BorderRays -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin

variable {m : Twin} {l r : ℝ}

private theorem line_sub {H : Submodule ℝ X} {x : X} (hx : x ∈ H) : ℝ ∙ x ≤ H := by
  intro y hy
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact H.smul_mem t hx

private theorem ray_two (p y : X) (S : Finset (Form X)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, GeneralPoint ((ℝ ∙ p) ⊔ (ℝ ∙ y)) S (p+t • y) := by
  let H := (ℝ ∙ p) ⊔ (ℝ ∙ y)
  have hp : p ∈ H := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have hy : y ∈ H := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ L ∈ S, L (p+t • y) = 0 → ∀ z ∈ H, L z = 0 := by
    refine (eventually_all_finset S).mpr fun L _ => ?_
    by_cases hl : L p = 0
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      intro he
      rw [map_add,hl,zero_add,map_smul,smul_eq_mul] at he
      have e := (mul_eq_zero.mp he).resolve_left (show 0 < t from ht).ne'
      have hsub : H ≤ LinearMap.ker L :=
        sup_le (line_sub hl)
          (line_sub e)
      exact fun _ hz => hsub hz
    · filter_upwards [((Jet.lin (z := p) L).tendsto y).eventually_ne hl] with t ht
      exact fun he => (ht he).elim
  exact h.mono fun t e => ⟨H.add_mem hp (H.smul_mem t hy),e⟩

private theorem field_ray {p y : X} (F : m.Field ((ℝ ∙ p) ⊔ (ℝ ∙ y))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, F.Good (p+t • y) := by
  filter_upwards [ray_two p y F.n.S,ray_two p y F.t.S,
    ray_two p y F.u.S,ray_two p y F.v.S] with t h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

private theorem ray_open {p : X} {A B : Form m.W} (w : EdgeWindow p A B 0)
    (hn : 0 < m.N p) (y : m.W) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, EdgeWindow p A B (t • y) ∧
      0 < m.N (p+t • y.val) ∧ winners (p+t • y.val) ⊆ winners p := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₀ : Tendsto (fun t : ℝ => t • y) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.smul (tendsto_const_nhds (x := y))
  have h₁ : Tendsto (fun t : ℝ => p+t • y.val) (𝓝[>] 0) (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).add (ht.smul (tendsto_const_nhds (x := y.val)))
  filter_upwards [h₀.eventually w.near.eventually_nhds,h₁.eventually
    (m.shN.cont.continuousAt.eventually_const_lt hn),h₁.eventually (winners_near p)]
    with t h₁ h₂ h₃
  exact ⟨⟨w.mem,h₁⟩,h₂,h₃⟩

theorem ParEdge.from_positive (h : m.ParEdge l r) {p : X} (hp : m.FourBits p)
    (he : 0 < peak5 p + peak5 (-p)) (hn : 0 < m.N p)
    (hj : Shallow (fun z : m.W => peakJet p z.val))
    (hk : Shallow (fun z : m.W => peakJet (-p) z.val)) :
    ∃ (H : Submodule ℝ X) (F : m.Field H) (x z w : X), EdgePair F x z w := by
  obtain ⟨A,B,hne,hA,hB,hz⟩ := h.face.linear_at hp hj hk
  obtain ⟨x,xb,xa⟩ := Shallow.exists_ker_witness hB hA hne.symm
  obtain ⟨y,ya,yb⟩ := Shallow.exists_ker_witness hA hB hne
  have hx : ∃ x : m.W, B x = 0 ∧ 0 < A x := by
    rcases lt_or_gt_of_ne xa with hx|hx
    · exact ⟨-x,by simp [xb],by simpa using hx⟩
    · exact ⟨x,xb,hx⟩
  have hy : ∃ y : m.W, A y = 0 ∧ B y < 0 := by
    rcases lt_or_gt_of_ne yb with hy|hy
    · exact ⟨y,ya,hy⟩
    · exact ⟨-y,by simp [ya],by simpa using hy⟩
  obtain ⟨x,hb,ha⟩ := hx
  obtain ⟨y,ka,kb⟩ := hy
  have w : EdgeWindow p A B 0 := ⟨hp.mem,hz⟩
  let H := (ℝ ∙ p) ⊔ (ℝ ∙ y.val)
  let F := m.field H
  have hs : H ≤ m.W := sup_le (line_sub hp.mem)
    (line_sub y.property)
  have hn' : ∀ᶠ t : ℝ in 𝓝[>] 0, F.Good (p+t • (-y).val) := by
    have e : (ℝ ∙ (-y).val) = (ℝ ∙ y.val) := by
      change (ℝ ∙ (-y.val)) = (ℝ ∙ y.val)
      apply le_antisymm
      · exact line_sub ((ℝ ∙ y.val).neg_mem (Submodule.mem_span_singleton_self _))
      · apply line_sub
        simpa using (ℝ ∙ -y.val).neg_mem (Submodule.mem_span_singleton_self (-y.val))
    have h' : H = (ℝ ∙ p) ⊔ (ℝ ∙ (-y).val) := by rw [e]
    change ∀ᶠ t : ℝ in 𝓝[>] 0, (m.field H).Good (p+t • (-y).val)
    rw [h']
    exact field_ray _
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,⟨u,nu,wu⟩,⟨v,nv,wv⟩,gu,gv⟩ := (pos.and ((ray_open w hn y).and
    ((ray_open w hn (-y)).and ((field_ray (p := p) (y := y.val) F).and hn')))).exists
  have hu : A (t • y) = 0 := by simp [ka]
  have hv : A (t • -y) = 0 := by simp [ka]
  have bu : B (t • y) < 0 := by rw [map_smul,smul_eq_mul]; exact mul_neg_of_pos_of_neg ht kb
  have bv : 0 < B (t • -y) := by simpa only [smul_neg,map_neg,neg_pos] using bu
  have e : (p+t • y.val) + (p+t • (-y).val) = (2:ℝ) • p := by
    change (p+t • y.val) + (p+t • (-y.val)) = _
    rw [smul_neg,two_smul]
    abel
  have eq := EdgeTie.same he e wu wv (w.tie_rev h.face kb.ne ka)
    (u.tie h.face hu ha.ne' hb) (v.tie h.face hv ha.ne' hb)
  exact ⟨H,F,x.val,_,_,u.pair v h hs gu gv nu nv hu hv bu bv (EdgeTie.same_jet eq) ha⟩

end MaxFive.Twin
end
end

/- BorderFull -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin

private lemma plane_probe (t : ℝ) (L : Form (Fin 3 → ℝ)) (hL : L ≠ 0)
    (hne : LinearMap.ker L ≠ LinearMap.ker (LinearMap.proj 0 : Form (Fin 3 → ℝ))) :
    ∃ a b : ℝ, L ![1,a,b] = 0 ∧ |a+t| ≤ |b| := by
  have e (a b : ℝ) : L ![1,a,b] = L ![1,0,0] + a*L ![0,1,0] + b*L ![0,0,1] := by
    have he : (![1,a,b] : Fin 3 → ℝ) = ![1,0,0] + a • ![0,1,0] + b • ![0,0,1] := by
      funext i
      fin_cases i <;> simp
    rw [he,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  by_cases hb : L ![0,0,1] = 0
  · have hn : (LinearMap.proj 0 : Form (Fin 3 → ℝ)) ≠ 0 := by
      intro h
      have z := LinearMap.congr_fun h ![1,0,0]
      exact one_ne_zero z
    obtain ⟨x,hx,hx'⟩ := Shallow.exists_ker_witness hL hn hne
    change x 0 ≠ 0 at hx'
    let a := (x 0)⁻¹ * x 1
    let b := (x 0)⁻¹ * x 2
    have he : (![1,a,b] : Fin 3 → ℝ) = (x 0)⁻¹ • x := by
      funext i
      fin_cases i <;> simp [a,b,hx']
    have h : L ![1,a,b] = 0 := by rw [he,map_smul,hx,smul_zero]
    refine ⟨a,a+t,?_,le_rfl⟩
    rw [e,hb,mul_zero] at h ⊢
    exact h
  · refine ⟨-t,-(L ![1,0,0] + -t*L ![0,1,0])/L ![0,0,1],?_,?_⟩
    · rw [e,div_mul_cancel₀ _ hb,add_neg_cancel]
    · rw [neg_add_cancel,abs_zero]
      exact abs_nonneg _

theorem ParEdge.opp_zero {m : Twin} {l r : ℝ} {C : Chart m.oddData} (h : m.ParEdge l r)
    (s : ParOpp C) : ∀ x ∈ m.W, m.v.g x = 0 := by
  let U := {z : Fin 3 → ℝ | m.u.g (-(s.xLin z)) < 0}
  let q : Form (Fin 3 → ℝ) := LinearMap.proj 0
  have ho : IsOpen U := isOpen_lt
    (m.u.sh.cont.comp s.xLin.continuous_of_finiteDimensional.neg) continuous_const
  have hm (z : Fin 3 → ℝ) : s.xLin z ∈ m.W := s.mem 0 _ _ _
  have hu (a b : ℝ) (he : |a+2*s.B| ≤ |b|) : (![1,a,b] : Fin 3 → ℝ) ∈ U := by
    change m.u.g (-(s.x 0 a b 1)) < 0
    have e := h.b_on (s.mem 0 a b 1)
    rw [s.bu,s.g,abs_one,mul_one,mul_one,mul_one,mul_one,max_eq_right he] at e
    linarith only [e,s.sum,s.posB,le_max_right |a-2*s.A| |b|]
  have hv := (m.v.sh.comp s.xLin).zero_of_open_even q
    (fun z => by rw [map_neg,h.v_even (hm z)]) ho
    (fun z hz => h.zero_of_neg_rev (hm z) hz)
    (fun L hL hne => by
      obtain ⟨a,b,he,hs⟩ := plane_probe (2*s.B) L hL hne
      exact ⟨_,hu a b hs,he⟩)
    ⟨_,hu 0 (2*s.B) (by rw [zero_add]),one_ne_zero⟩
  intro x hx
  obtain ⟨c,a,b,u,rfl⟩ := s.surj hx
  rw [s.x_shift,m.v.shift]
  exact hv ![u,a,b]

end MaxFive.Twin
end
end

/- Nonalign -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive

namespace Twin.Border
variable {m : Twin} {a : ℝ} (h : m.Border a)
include h

theorem positive_edge {x : X} (hw : 0 < m.v.w x)
    (hv : m.v.g x ≤ 0) (hv' : m.v.minus.g x ≤ 0) :
    peak5 x = m.edgeS x := by
  have he := h.balance x
  rw [m.v.gap_off x hv hv',add_zero] at he
  have q := m.u.gap_upper x
  rw [h.uw,rel_of_nonneg (mul_pos h.pos hw).le] at q
  obtain ⟨hp,hq⟩ := m.both_zero (by linarith only [he,q])
  have hs := h.sign_pos h.lt
  have hu : 0 ≤ m.u.g x := by
    by_contra! hu
    rw [hp,hq,PairGate.gap,Gate.val,Gate.val,show m.u.minus.s = m.u.s from rfl,hs,
      rel_of_nonpos hu.le] at he
    linarith only [he,rel_nonneg (m.u.minus.g x),mul_pos h.pos hw]
  rw [m.plus,Gate.val,Gate.val,hs,one_mul,rel_of_nonneg hu,rel_of_nonpos hv,hp,mul_zero,add_zero,
    sub_zero,edgeS]

theorem edge_near (z : X) (hw : m.v.w z = 0) (hb : m.v.b z < 0) :
    ∀ᶠ x in 𝓝 z, 0 < m.v.w x → peak5 x = m.edgeS x := by
  have hn : m.v.w (-z) = 0 := by rw [map_neg,hw,neg_zero]
  have hneg := h.strong_off h.lt hn
  rw [m.v.b_apply,m.v.minus_eq _ hn] at hb
  have hp : m.v.g z < 0 := by linarith only [hb,hneg]
  have hm : m.v.minus.g z < 0 := by rw [m.v.minus_eq _ hw]; exact hp
  filter_upwards [m.v.sh.cont.continuousAt.eventually (eventually_lt_nhds hp),
    m.v.minus.sh.cont.continuousAt.eventually (eventually_lt_nhds hm)] with x hx hy
  exact fun h' => h.positive_edge h' hx.le hy.le

/-- Any failure of alignment would leave three tied maxima inside a
region where the five-input maximum agrees with the shallow base. -/
theorem ratio : ∃ r : ℝ, 0 < r ∧ m.v.w = r • m.v.b := by
  obtain ⟨r,hr⟩ := Nonalign.aligned m.shEdgeS h.ne m.v.w_unit m.v.b_unit h.edge_near
  apply h.ratio_of_kill
  intro x hx
  rw [hr,LinearMap.smul_apply,hx,smul_zero]

end Twin.Border

end MaxFive
end
end

/- BorderRoute -/
section
noncomputable section
namespace MaxFive.Twin.EdgePair
open EdgeTable

variable {m : Twin} {H : Submodule ℝ X} {F : m.Field H}
variable {x z w y : X} {l r L R : ℝ}
variable (e : EdgePair F x z w) (h : m.ParEdge l r)
include e h

theorem neg_row (a : EdgeSample F z (-x) y) (b : EdgeSample F w (-x) y) :
    F.u.d w y - F.u.d z y +
      m.v.s * (rel (F.edgeY z (-x+y)) - rel (F.edgeY w (-x+y))) = 0 := by
  have hn := (a.neg (e.neg.trans_lt (neg_neg_of_pos e.inc))).2
  have hn' := (b.neg (e.neg'.trans_lt (neg_neg_of_pos e.inc))).2
  have ht := e.plus_minus h (-x+y)
  rw [rel_of_nonneg (show 0 ≤ F.edgeX z (-x+y) from sub_nonneg.mpr (sub_nonpos.mp hn.le)),
    rel_of_nonneg (show 0 ≤ F.edgeX w (-x+y) from sub_nonneg.mpr (sub_nonpos.mp hn'.le)),
    Field.edgeX,Field.edgeX] at ht
  have hd := F.u.residue z w (-x+y)
  rw [map_add,map_neg,← F.u.residue,← F.u.residue] at hd
  linarith only [ht,hd,e.xeq]

theorem pos_row (a : EdgeSample F z x y) (b : EdgeSample F w x y) :
    rel (F.edgeY z (x+y)) = rel (F.edgeY w (x+y)) := by
  have hp := (a.sign e.inc).2
  have hp' := (b.sign (e.inc.trans_eq e.xeq)).2
  have ht := e.plus_minus h (x+y)
  rw [rel_of_nonpos (show F.edgeX z (x+y) ≤ 0 from sub_nonpos.mpr (sub_nonneg.mp hp.le)),
    rel_of_nonpos (show F.edgeX w (x+y) ≤ 0 from sub_nonpos.mpr (sub_nonneg.mp hp'.le)),
    sub_zero,zero_add] at ht
  have sn : m.v.s ≠ 0 := by rcases m.v.sign with hs|hs <;> simp [hs]
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left sn)

theorem rigid_jets (j : EdgeBlock F z x y) (k : EdgeBlock F w x y)
    (u : EdgeReadout F z x y L R) (v : EdgeReadout F w x y L R)
    (hp : 0 < L) (hr : L < R) :
    F.u.d z y = F.u.d w y ∧ F.v.d z y = F.v.d w y := by
  have dx : m.v.delta x = 0 := m.v.w_zero x (h.vw_zero e.mem)
  obtain ⟨ha,hb,hc,hd⟩ := F.edges_shift x z w y (e.vx.trans e.wx.symm)
  have sum := F.edges_sum x z y e.vx e.vneg dx
  have b : -(F.u.d w y - F.u.d z y) + m.v.s *
      (rel (F.edges z x y).b - rel (F.edges w x y).b) = 0 := by
    have e' := e.neg_row h j.b k.b
    rw [F.u.d_neg,F.u.d_neg] at e'
    change -(F.u.d w y - F.u.d z y) + m.v.s *
      (rel (F.edgeY z (-x+ -y)) - rel (F.edgeY w (-x+ -y))) = 0
    rw [Profile.d,Profile.d]
    linarith only [e']
  have loss (a : X) : 0 ≤ F.t.loss z a := F.t.loss_nonneg (h.nonneg e.mz).1 a
  have nn := (loss _).trans_eq u.a
  have nn' := (loss _).trans_eq u.b
  have transfer : 0 < m.v.s*(fall R (F.edges z x y).b+L) →
      fall R (F.edges z x y).b = fall R (F.edges w x y).b →
      rise R (F.edges z x y).a = rise R (F.edges w x y).a := by
    intro a be
    have pt : 0 < F.t.loss z (-x+ -y) := a.trans_eq u.b.symm
    have eq : F.t.loss z (-x+ -y) = F.t.loss w (-x+ -y) := by rw [u.b,v.b,be]
    have r := (e.transfer h j.b k.b (m.W.neg_mem e.mem) pt eq).opposite.equal
    rw [u.a,v.a] at r
    have sn : m.v.s ≠ 0 := by rcases m.v.sign with hs|hs <;> simp [hs]
    linarith only [mul_left_cancel₀ sn r]
  obtain ⟨hu,hv⟩ := EdgeTable.rigid hp m.v.sign sum ha hb hc hd
    (e.neg_row h j.a k.a) b (e.pos_row h j.c k.c) (e.pos_row h j.d k.d) nn nn' transfer (hp.trans hr)
  exact ⟨(sub_eq_zero.mp hu).symm,sub_eq_zero.mp hv⟩

end MaxFive.Twin.EdgePair
end

noncomputable section
namespace MaxFive.Twin.EdgePair
open EdgeTable

variable {m : Twin} {H : Submodule ℝ X} {F : m.Field H}
variable {x z w y : X} {l r L R : ℝ}
variable (e : EdgePair F x z w) (h : m.ParEdge l r)
include e h

theorem dry_cell (hy : m.u.delta y ≠ 0)
    (hu : F.u.d z y = F.u.d w y) (hv : F.v.d z y = F.v.d w y)
    {a b : X} (ha : a ∈ m.W) (hb : b = y ∨ b = -y)
    (j : EdgeSample F z a b) (k : EdgeSample F w a b)
    (hs : F.t.loss z (a+b) = F.t.loss w (a+b)) : F.t.loss z (a+b) = 0 := by
  apply le_antisymm _ (F.t.loss_nonneg (h.nonneg e.mz).1 _)
  by_contra! hp
  have t := e.transfer h j k ha hp hs
  apply e.anti h hy hu hv _ t.left t.right
  rcases hb with rfl|rfl
  · exact t.ey
  · exact t.opposite.ey

theorem rule_out (j : EdgeBlock F z x y) (k : EdgeBlock F w x y)
    (u : EdgeReadout F z x y L R) (v : EdgeReadout F w x y L R)
    (hp : 0 < L) (hr : L < R) (hy : m.u.delta y ≠ 0) : False := by
  obtain ⟨hu,hv⟩ := e.rigid_jets h j k u v hp hr
  have dx : m.v.delta x = 0 := m.v.w_zero x (h.vw_zero e.mem)
  have sum := F.edges_sum x z y e.vx e.vneg dx
  obtain ⟨a,b,c,d⟩ := F.edges_shift x z w y (e.vx.trans e.wx.symm)
  rw [hv,sub_self] at a c
  rw [hv,sub_self,neg_zero] at b d
  have aa := sub_eq_zero.mp a
  have bb := sub_eq_zero.mp b
  have cc := sub_eq_zero.mp c
  have dd := sub_eq_zero.mp d
  have na := e.dry_cell h hy hu hv (m.W.neg_mem e.mem) (.inl rfl) j.a k.a
    (by rw [u.a,v.a,aa])
  have nb := e.dry_cell h hy hu hv (m.W.neg_mem e.mem) (.inr rfl) j.b k.b
    (by rw [u.b,v.b,bb])
  have nc := e.dry_cell h hy hu hv e.mem (.inl rfl) j.c k.c (by rw [u.c,v.c,cc])
  have nd := e.dry_cell h hy hu hv e.mem (.inr rfl) j.d k.d (by rw [u.d,v.d,dd])
  have sn : m.v.s ≠ 0 := by rcases m.v.sign with hs|hs <;> simp [hs]
  exact EdgeTable.nonzero hp hr sum
    ((mul_eq_zero.mp (u.a.symm.trans na)).resolve_left sn)
    ((mul_eq_zero.mp (u.b.symm.trans nb)).resolve_left sn)
    ((mul_eq_zero.mp (u.c.symm.trans nc)).resolve_left sn)
    ((mul_eq_zero.mp (u.d.symm.trans nd)).resolve_left sn)

theorem impossible : False := by
  obtain ⟨y,L,R,hp,hr,dy,dy',j,k⟩ := e.probe h
  have du := m.u.w_zero x (h.uw_zero e.mem)
  have dv := m.v.w_zero x (h.vw_zero e.mem)
  have sn : m.v.s ≠ 0 := by rcases m.v.sign with hs|hs <;> simp [hs]
  have u := j.readout h e.gz e.mz e.uz e.vz e.nz du dv dy dy'
    e.inc (e.neg.trans_lt (neg_neg_of_pos e.inc))
  have v := k.readout h e.gw e.mw e.uw e.vw e.nw du dv dy dy'
    (e.inc.trans_eq e.xeq) (e.neg'.trans_lt (neg_neg_of_pos e.inc))
  exact e.rule_out h j k u v hp hr (by rw [dy];exact mul_ne_zero sn hp.ne')

end MaxFive.Twin.EdgePair
end

noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParEdge

variable {m : Twin} {l r : ℝ} {p : X}

theorem seam_zero (h : m.ParEdge l r) (hp : m.FourBits p) : m.v.g p = 0 := by
  apply le_antisymm (h.off p hp.mem)
  by_contra! he
  have hu : {x | m.v.g x < 0} ∈ 𝓝[↑m.W] p :=
    mem_nhdsWithin_of_mem_nhds (m.v.sh.cont.continuousAt.eventually_lt_const he)
  obtain ⟨z,hz,hw,hb,_⟩ := hp.bits (Or.inl (rfl : (0:ℝ) = 0)) (Or.inl rfl) hu
  have e : m.u.g z < 0 := by
    rcases hb with ⟨_,hn⟩|⟨h₁,_⟩
    · exact hn
    · exact (zero_ne_one h₁).elim
  exact (show m.v.g z < 0 from hz).ne (h.zero_of_neg z hw e)

theorem seam_pos (h : m.ParEdge l r) (hp : m.FourBits p)
    (he : 0 < peak5 p + peak5 (-p)) : 0 < m.N p ∨ 0 < m.N (-p) := by
  have ha := h.peak_on hp.mem
  have hb := h.peak_on (m.W.neg_mem hp.mem)
  have hz := h.seam_zero hp
  have hn := (h.v_even hp.mem).trans hz
  rw [Ap,hp.zero,hz,rel_of_nonneg le_rfl] at ha
  rw [Ap,hp.neg_zero,hn,map_neg,rel_of_nonneg le_rfl] at hb
  have ta := (h.nonneg hp.mem).1
  have tb := (h.nonneg (m.W.neg_mem hp.mem)).1
  rcases lt_or_ge 0 (m.N p) with h₀|h₀
  · exact .inl h₀
  · exact .inr (by linarith only [h₀,ha,hb,ta,tb,he])

theorem four (h : m.ParEdge l r) (hp : m.FourBits p) (he : 0 < peak5 p + peak5 (-p))
    (hj : Shallow (fun z : m.W => peakJet p z.val))
    (hk : Shallow (fun z : m.W => peakJet (-p) z.val)) : False := by
  rcases h.seam_pos hp he with hn|hn
  · obtain ⟨_,_,_,_,_,e⟩ := h.from_positive hp he hn hj hk
    exact e.impossible h
  · obtain ⟨_,_,_,_,_,e⟩ := h.from_positive hp.neg
      (by rw [neg_neg,add_comm];exact he) hn hk (by rw [neg_neg];exact hj)
    exact e.impossible h

theorem regular {C : Chart m.oddData} (h : m.ParEdge l r) (s : ParSlice C) : False := by
  obtain ⟨p,hp,he,hj,hk⟩ := s.strict_pair h.face
  exact h.four hp he (hj.comp m.W.subtype) (hk.comp m.W.subtype)

end MaxFive.Twin.ParEdge
end

noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {l r a : ℝ}

theorem ParEdge.vertical (h : m.ParEdge l r) : Nonempty m.Vert := by
  obtain ⟨C⟩ := m.oddData.exists_chart
  rcases ParSlice.cases C with ha|hv|hs
  · rcases h.face.dup_cases C ha with ⟨D,_,hd⟩|he|⟨D,⟨s⟩⟩
    · exact ⟨D,h.face,hd⟩
    · obtain ⟨_,hp,hn,hj,hk⟩ := h.face.equal_four C ha he
      exact (h.four hp hn hj hk).elim
    · exact (h.opp_impossible s (h.opp_zero s)).elim
  · exact ⟨C,h.face,hv⟩
  · obtain ⟨s⟩ := hs
    exact (h.regular s).elim

theorem Border.to_vert (h : m.Border a) :
    ∃ l r : ℝ, m.ParEdge l r ∧ Nonempty m.Vert := by
  obtain ⟨r,hr,e⟩ := h.ratio
  have k := h.edge hr e
  exact ⟨a*r,r,k,k.vertical⟩

end MaxFive.Twin
end
end

/- VertEdge -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert

variable {m : Twin} (v : m.Vert) {l r a b c : ℝ} (h : m.ParEdge l r)
include h

private theorem edge_inside (hp : 0 < v.k) (hd : |c| < max |a| |b|)
    (hne : c ≠ v.H a b) : m.v.g (v.pt a b c) = 0 := by
  have p := v.face.peak_on (v.pt_mem a b c)
  have q := v.face.peak_on (m.W.neg_mem (v.pt_mem a b c))
  rw [v.peak_pt,max_eq_left ((le_abs_self c).trans hd.le),v.ap_pt hp] at p
  rw [v.peak_rev,max_eq_left ((neg_le_abs c).trans hd.le),v.pt_neg,v.ap_pt hp,abs_neg,abs_neg,
    ← v.pt_neg] at q
  rcases lt_or_ge (m.u.g (v.pt a b c)) 0 with hx|hx
  · exact h.zero_of_neg _ (v.pt_mem _ _ _) hx
  rcases lt_or_ge (m.u.g (-v.pt a b c)) 0 with hy|hy
  · exact h.zero_of_neg_rev (v.pt_mem _ _ _) hy
  rw [rel_of_nonneg hx] at p
  rw [rel_of_nonneg hy] at q
  exact False.elim ((mul_ne_zero (sub_ne_zero.mpr hne) hp.ne') (by
    rw [← v.odd_g]
    linarith only [p,q]))

private theorem edge_strip (hp : 0 < v.k) (hd : |c| < max |a| |b|) :
    m.v.g (v.pt a b c) = 0 := by
  by_cases e : c = v.H a b
  · obtain ⟨D,hD,_⟩ := m.v.sh.jet (v.pt a b c)
    refine tendsto_nhds_unique (hD.tendsto (v.pt 0 0 1))
      ((tendsto_const_nhds (x := (0:ℝ))).congr' ?_)
    have ht : 0 < max |a| |b| - c := sub_pos.mpr ((le_abs_self c).trans_lt hd)
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with t ht₁ ht₂
    change 0 < t at ht₁
    simp only [v.pt_smul,v.pt_add,mul_zero,add_zero,mul_one]
    apply Eq.symm
    apply v.edge_inside h hp
    · rw [abs_lt] at hd ⊢
      constructor <;> linarith only [hd.1,ht₁,ht₂]
    · linarith only [ht₁,e]
  exact v.edge_inside h hp hd e


/-- Positive orientation forces vanishing on the entire vertical hyperplane. -/
theorem edge_zero (hp : 0 < v.k) : ∀ x, m.v.b x = 0 → m.v.g x = 0 := by
  have ho : IsOpen {u : Horizontal.Plane | |u 2| < max |u 0| |u 1|} :=
    isOpen_lt (continuous_apply 2).abs ((continuous_apply 0).abs.max (continuous_apply 1).abs)
  have hz : ∀ u, m.v.g (v.lift u) = 0 := by
    apply (m.v.sh.comp v.lift).zero_of_open ho (fun _ hu => v.edge_strip h hp hu)
    intro L _
    let p : Horizontal.Plane := ![1,0,0]
    let q : Horizontal.Plane := ![0,1,0]
    by_cases e : L p = 0
    · exact ⟨p,by change |p 2| < max |p 0| |p 1|;norm_num [p],e⟩
    refine ⟨L p • q - L q • p,?_,?_⟩
    · let z := L p • q - L q • p
      change |z 2| < max |z 0| |z 1|
      apply lt_of_lt_of_le _ (le_max_right |z 0| |z 1|)
      unfold z
      simpa [p,q] using abs_pos.mpr e
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  intro x hx
  obtain ⟨d,δ,s,t,z,rfl⟩ := v.C.x_surjective x
  have e := (v.mem_iff d δ s t z).mp hx
  rw [e,v.x_shift,m.v.shift]
  exact hz ![s,t,z+v.H s t]

theorem edge_pt_zero (hd : max |a| |b| < 1) : m.v.g (v.pt a b (-1)) = 0 := by
  rcases lt_or_gt_of_ne v.k_ne with hn|hp
  · exact h.zero_of_neg_rev (v.pt_mem _ _ _) (v.g_rev_neg hn hd)
  exact v.edge_zero h hp _ (v.pt_mem _ _ _)

theorem edge_rev_zero (hd : max |a| |b| < 1) : m.v.g (-v.pt a b (-1)) = 0 :=
  (h.v_even (v.pt_mem _ _ _)).trans (v.edge_pt_zero h hd)

theorem edge_near (hd : max |a| |b| < 1) :
    ∀ᶠ x in 𝓝[↑m.W] (v.pt a b (-1)), m.v.g x = 0 ∧ m.v.g (-x) = 0 := by
  rcases lt_or_gt_of_ne v.k_ne with hn|hp
  · have ht := (m.u.sh.cont.comp continuous_neg).continuousAt.eventually_lt_const
      (v.g_rev_neg hn hd)
    filter_upwards [eventually_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with x hx hx'
    exact ⟨h.zero_of_neg_rev hx hx',h.zero_of_neg _ (m.W.neg_mem hx) hx'⟩
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  exact ⟨v.edge_zero h hp _ hx,v.edge_zero h hp _ (m.W.neg_mem hx)⟩

end MaxFive.Twin.Vert
end
end

/- VertHigh -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} (f : v.Frame) {l t r a b : ℝ}

theorem high_active (hp : 0 < v.k) (zero : ∀ x, m.v.b x = 0 → m.v.g x = 0)
    (e : f.Regular a b) : f.F.AtBit (-(v.low a b)) 1 :=
  ⟨e.2.1.neg,.inr ⟨rfl,v.g_rev_pos hp (f.reg_lt e)⟩,zero _ e.2.1.neg.mem⟩

theorem high_total_base (h : m.ParBase l t r) (hp : 0 < v.k)
    (zero : ∀ x, m.v.b x = 0 → m.v.g x = 0) (lo : 0 < t) (hi : t < r) (ne : l ≠ 0)
    (e : f.Regular a b) (hk : f.F.v.K v.y = t-r/2) :
    0 < f.F.total (-(v.low a b)) v.y ∨ 0 < f.F.total (-(v.low a b)) (-v.y) :=
  f.F.high_total h (f.high_active hp zero e) v.y_b lo hi ne hk

theorem high_total (h : m.ParEdge l r) (hp : 0 < v.k) (e : f.Regular a b)
    (hk : f.F.v.K v.y = l-r/2) :
    0 < f.F.total (-(v.low a b)) v.y ∨ 0 < f.F.total (-(v.low a b)) (-v.y) :=
  f.high_total_base h.toParBase hp (v.edge_zero h hp) h.lo h.hi h.lo.ne' e hk

end MaxFive.Twin.Vert.Frame
end
end

/- BorderEven -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} (f : v.Frame) {a b c d l r : ℝ}

lemma edge_flat_extend {U : X → ℝ} (hc : Continuous U)
    (h0 : U (v.low 0 0) = 0)
    (hz : ∀ {i j}, f.Regular i j → |i| ≠ |j| → U (v.low i j) = 0)
    (hp : f.Regular a b) : U (v.low a b) = 0 := by
  by_cases eq : |a| = |b|
  · by_cases hb : b = 0
    · rw [hb,abs_zero,abs_eq_zero] at eq
      rwa [eq,hb]
    by_contra hn
    have ch : Continuous (fun x : ℝ × ℝ => U (v.low x.1 x.2)) := hc.comp v.low_cont
    have nh : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), U (v.low z.1 z.2) ≠ 0 :=
      ch.continuousAt (x := (a,b)) (isOpen_compl_singleton.mem_nhds hn)
    have ct : Continuous (fun t : ℝ => (a,(1+t)*b)) :=
      continuous_const.prodMk ((continuous_const.add continuous_id).mul continuous_const)
    have ht : Tendsto (fun t : ℝ => (a,(1+t)*b)) (𝓝[>] 0) (𝓝 (a,b)) := by
      simpa only [add_zero,one_mul] using (ct.continuousAt (x := 0)).tendsto.mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,pt,st,nt⟩ := (pos.and (ht.eventually ((f.small_near hp.1).and nh))).exists
    have hq : |a| < |(1+t)*b| := by
      rw [eq,abs_mul,abs_of_pos (add_pos zero_lt_one pt)]
      linarith only [mul_pos pt (abs_pos.mpr hb)]
    have nq : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,(1+t)*b), |z.1| < |z.2| :=
      continuous_fst.abs.continuousAt.eventually_lt continuous_snd.abs.continuousAt hq
    have nn : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,(1+t)*b), U (v.low z.1 z.2) ≠ 0 :=
      ch.continuousAt (x := (a,(1+t)*b)) (isOpen_compl_singleton.mem_nhds nt)
    obtain ⟨i,j,⟨q,n⟩,rg⟩ := f.dense st (inter_mem nq nn)
    exact n (hz rg q.ne)
  exact hz hp eq

structure EvenN (f : v.Frame) (l r : ℝ) : Prop where
  h : m.ParEdge l r
  hk : v.k = 1
  zero : m.N (v.low 0 0) = 0
  qzero : ∀ {i j}, f.Regular i j → |i| < |j| → m.N (v.low i j) = 0

namespace EvenN

variable {f : v.Frame} (e : EvenN f l r)
include e

lemma kp : 0 < v.k := by rw [e.hk]; exact zero_lt_one

lemma carrier {x : X} (hx : x ∈ m.W) :
    m.N x - m.T x = m.Ap x - m.α x + m.e * m.u.g x := by
  rw [Twin.Ap,e.h.sign,v.edge_zero e.h e.kp _ hx]
  ring

lemma center : m.α (v.low 0 0) = m.T (v.low 0 0) := by
  have eq := e.carrier (v.low_mem 0 0)
  rw [e.zero,low,v.ap_pt e.kp,v.pt_minus,v.g_neg_Z e.kp,e.hk] at eq
  rw [v.low_zero,map_neg]
  norm_num at eq
  linarith only [eq]

lemma lower (h : f.Small a b) :
    m.N (v.low a b) - m.T (v.low a b) =
      (1-m.e)*max |a| |b| + offset m (v.tan a b) - m.T (v.low 0 0) := by
  have eq : m.α (v.low a b) = m.T (v.low 0 0) + m.α (v.tan a b) := by
    rw [v.low_lin,map_add,e.center]
  rw [e.carrier (v.low_mem a b),eq,offset,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,tan,v.pt_b,low,v.ap_pt e.kp,v.g_lo e.kp (f.small_lt h),e.hk]
  ring

lemma paired (h : f.Small a b) :
    m.N (v.low a b) + m.N (v.low (-a) (-b)) -
      (m.T (v.low a b) + m.T (v.low (-a) (-b))) =
      2 * (1-m.e)*max |a| |b| - 2*m.T (v.low 0 0) := by
  have H := e.lower (f.small_neg h)
  rw [← v.tan_neg,map_neg,abs_neg,abs_neg] at H
  linarith only [e.lower h,H]

lemma high_center :
    m.N (-v.low 0 0) - m.T (-v.low 0 0) = m.T (v.low 0 0) + m.e := by
  have eq := e.carrier (m.W.neg_mem (v.low_mem 0 0))
  rw [map_neg,e.center,v.low_zero,neg_neg,v.g_Z e.kp] at eq
  have ha : m.Ap v.C.Z = 0 := by simpa [v.pt_pos] using v.ap_pt e.kp 0 0 1
  rw [v.low_zero,neg_neg]
  linarith only [eq,ha]

lemma to_tangent (ct : m.T (v.low 0 0) = 0) :
    m.e = 1 ∧ ∀ {i j}, f.Small i j → m.N (v.low i j) = m.T (v.low i j) := by
  obtain ⟨c,d,hq,q⟩ := f.sample_Q
  have ep : m.e = 1 := by
    rcases m.he with ee | ee
    · have j := e.paired hq.1
      rw [ct,ee,e.qzero hq q,e.qzero (f.regular_neg hq) (by simpa only [abs_neg] using q),
        max_eq_right q.le] at j
      linarith only [j,(e.h.nonneg (v.low_mem c d)).1,(e.h.nonneg (v.low_mem (-c) (-d))).1,
        (abs_nonneg c).trans_lt q]
    exact ee
  have nh : ∀ᶠ z : ℝ × ℝ in 𝓝 (c,d), |z.1| < |z.2| :=
    continuous_fst.abs.continuousAt.eventually_lt continuous_snd.abs.continuousAt q
  have yz : ∀ᶠ z : ℝ × ℝ in 𝓝 (c,d), f.Regular z.1 z.2 → offset m (v.tan z.1 z.2) = 0 := by
    filter_upwards [nh] with z h rg
    have i := e.lower rg.1
    have j := e.lower (f.small_neg rg.1)
    rw [ct,ep,e.qzero rg h] at i
    rw [ct,ep,e.qzero (f.regular_neg rg) (by simpa only [abs_neg] using h),
      ← v.tan_neg,map_neg,abs_neg,abs_neg] at j
    linarith only [i,j,(e.h.nonneg (v.low_mem z.1 z.2)).1,
      (e.h.nonneg (v.low_mem (-z.1) (-z.2))).1]
  refine ⟨ep,?_⟩
  intro i j sm
  have h := e.lower sm
  rw [ep,ct,sample_vanish hq (offset m) yz i j] at h
  linarith only [h]

lemma high_pos (hp : f.Regular a b) : 0 < m.N (-v.low a b) := by
  apply lt_of_le_of_ne (e.h.nonneg (m.W.neg_mem (v.low_mem a b))).2
  intro n
  have eq := e.high_center
  have hg := f.n_rev_center hp.1 n.symm
  have hi := (e.h.nonneg (m.W.neg_mem (v.low_mem 0 0))).1
  rcases (e.h.nonneg (v.low_mem 0 0)).1.eq_or_lt with z|z
  · linarith only [eq,hg,hi,z,(e.to_tangent z.symm).1]
  rcases m.he with j|j <;> linarith only [eq,hg,hi,z,j]

lemma reverse_zero (k : f.F.v.K v.y = l-r/2) (hp : f.Regular a b) :
    m.T (-v.low a b) = 0 := by
  refine le_antisymm (le_of_not_gt fun p => ?_) (e.h.nonneg (m.W.neg_mem (v.low_mem a b))).1
  have hi := f.high_total e.h e.kp hp k
  simp only [Field.total,f.F.n.loss_zero (e.high_pos hp),f.F.t.loss_zero p,zero_add,
    lt_self_iff_false,or_self] at hi

lemma total_pair (k : f.F.v.K v.y = l-r/2) (hp : f.Regular a b) :
    m.N (v.low a b) + m.N (v.low (-a) (-b)) = 2 * (1-m.e)*max |a| |b| := by
  have ht := v.even_pair m.shT a b
  rw [e.reverse_zero k hp,e.reverse_zero k (f.regular_neg hp),
    f.t_rev_center hp.1 (e.reverse_zero k hp)] at ht
  linarith only [e.paired hp.1,ht]

lemma vanish (hp : f.Regular a b) (p : |b| < a) : m.N (v.low a b) = 0 := by
  refine le_antisymm (le_of_not_gt fun n => ?_) (e.h.nonneg (v.low_mem a b)).2
  have hT : 0 < m.T (v.low a b) := by
    rcases (e.h.nonneg (v.low_mem 0 0)).1.eq_or_lt with z|z
    · rwa [← (e.to_tangent z.symm).2 hp.1]
    exact lt_of_le_of_ne (e.h.nonneg (v.low_mem a b)).1
      (fun e₀ => z.ne (f.t_center hp.1 e₀.symm).symm)
  have ng : m.u.g (v.low a b) < 0 :=
    v.g_lo_neg e.kp (f.reg_lt hp) (p.trans_le (le_abs_self a)).ne'
      (Or.inr (Or.inr (Or.inl ((abs_nonneg b).trans p.le))))
  have hk : f.F.v.K v.y = l-r/2 := by
    have hl : 0 < l-l*0 := by simpa using e.h.lo
    have hr : l-l*0 < r := by simpa using e.h.hi
    simpa only [mul_zero,sub_zero] using
      (f.F.dry_of_both e.h.toParBase (e.h.bit0 hp.2.1 ng) v.y_b hl hr n hT).1
  obtain ⟨c,d,hq,q⟩ := f.sample_Q
  have i := e.total_pair hk hq
  rw [e.qzero hq q,e.qzero (f.regular_neg hq) (by simpa only [abs_neg] using q),
    max_eq_right q.le] at i
  rcases m.he with z|z
  · rw [z] at i
    linarith only [i,(abs_nonneg c).trans_lt q]
  have j := e.total_pair hk hp
  rw [z] at j
  linarith only [j,n,(e.h.nonneg (v.low_mem (-a) (-b))).2]

lemma flat (ev : ∀ i j, f.Small i j → m.N (v.low i j) = m.N (v.low (-i) (-j)))
    (hp : f.Regular a b) : m.N (v.low a b) = 0 := by
  refine f.edge_flat_extend m.shN.cont e.zero ?_ hp
  intro i j rg ne
  rcases ne.lt_or_gt with q|p
  · exact e.qzero rg q
  rcases lt_abs.mp p with p|p
  · exact e.vanish rg p
  rw [ev i j rg.1]
  exact e.vanish (f.regular_neg rg) (by rw [abs_neg]; linarith only [p])

end EvenN

end MaxFive.Twin.Vert.Frame
end
end

/- ParVertIncPosData -/
section
noncomputable section
namespace MaxFive.Twin.Vert

variable {m : Twin} {v : m.Vert} {a b c d : ℝ}

def PQPlus (v : m.Vert) (F : m.Field m.W) (a b c d : ℝ) :=
  0 < v.diffSum (fun z => F.t.loss z v.y) a b c d ∧
    v.diffSum (fun z => F.n.loss z v.y) a b c d < 0

namespace Frame
variable (f : v.Frame)

def posShift (r : ℝ) (z : X) := rel (f.F.parX r z v.y - r)
def posT (z : X) := f.F.t.loss z v.y
def posN (z : X) := f.F.n.loss z v.y

lemma parX_pair (r : ℝ) (hp : f.Regular a b) (hq : f.Regular c d) :
    f.F.parX r (v.low a b) v.y + f.F.parX r (v.low (-a) (-b)) v.y =
    f.F.parX r (v.low c d) v.y + f.F.parX r (v.low (-c) (-d)) v.y := by
  have i := f.v_sum hp
  have j := f.v_sum hq
  unfold Profile.d at i j
  unfold Field.parX
  linarith only [i,j]

lemma pos_ap_equal (hp : f.Regular a b) (hq : f.Regular c d) :
    f.F.ap (v.low a b) v.y + f.F.ap (v.low (-a) (-b)) v.y =
    f.F.ap (v.low c d) v.y + f.F.ap (v.low (-c) (-d)) v.y := by
  linarith only [f.ap_equal hp hq,f.F.par_ap_sum (v.low a b) v.y,
    f.F.par_ap_sum (v.low (-a) (-b)) v.y,f.F.par_ap_sum (v.low c d) v.y,
    f.F.par_ap_sum (v.low (-c) (-d)) v.y]

lemma pos_am_equal (hp : f.Regular a b) (hq : f.Regular c d) :
    f.F.am (v.low a b) v.y + f.F.am (v.low (-a) (-b)) v.y =
    f.F.am (v.low c d) v.y + f.F.am (v.low (-c) (-d)) v.y := by
  linarith only [f.am_equal hp hq,f.F.par_am_sum (v.low a b) v.y,
    f.F.par_am_sum (v.low (-a) (-b)) v.y,f.F.par_am_sum (v.low c d) v.y,
    f.F.par_am_sum (v.low (-c) (-d)) v.y]

end Frame
end MaxFive.Twin.Vert
end
end

/- ParVertIncPosCore -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {a b c d l r : ℝ} (f : v.Frame)

def posUpper (z : X) := rel (f.F.v.d z v.y)
def posLower (z : X) := rel (f.F.v.d z v.y - m.v.delta v.y)
def posRise (r : ℝ) (z : X) := rel (f.F.parX r z v.y)

lemma select_t (h : m.ParEdge l r) (s : m.v.s=1) (z : X) :
    f.F.v.d z v.y = f.F.parX r z v.y ∧
    f.F.v.d z v.y - m.v.delta v.y = f.F.parX r z v.y-r := by
  rw [Field.parX,f.F.par_vd h.toParBase v.y_b,h.delta_v,v.y_b,s]
  constructor <;> ring

lemma select_n (h : m.ParEdge l r) (s : m.v.s= -1) (z : X) :
    f.F.v.d z v.y = f.F.parX r z v.y-r ∧
    f.F.v.d z v.y - m.v.delta v.y = f.F.parX r z v.y := by
  rw [Field.parX,f.F.par_vd h.toParBase v.y_b,h.delta_v,v.y_b,s]
  constructor <;> ring

lemma pos_p (h : m.ParEdge l r) (hk : 0 < v.k) (hp : f.Regular a b) (p : |b| < |a|) :
    f.F.ap (v.low a b) v.y + m.v.s * f.posUpper (v.low a b) - v.d ≤ f.posT (v.low a b) ∧
    f.F.am (v.low a b) v.y + m.v.s * f.posLower (v.low a b) + f.posN (v.low a b) ≤ v.d := by
  have g := v.low_nonpos hk (f.reg_lt hp)
  have z := v.edge_zero h hk _ hp.2.1.mem
  have e := f.F.par_plus h.toParBase hp.2.1 z v.y
  have j := f.F.par_minus h.toParBase hp.2.1 z v.y
  have m₀ : peakJet (v.low a b) v.y = v.d := v.peak_P p
  unfold posUpper posLower posT posN
  constructor
  · linarith only [e,m₀,relJet_nonneg g (f.F.u.d (v.low a b) v.y)]
  · linarith only [j,m₀,relJet_nonneg g (f.F.u.d (v.low a b) v.y-m.u.delta v.y)]

lemma pos_q (h : m.ParEdge l r) (hk : 0 < v.k) (hq : f.Regular c d) (q : |c| < |d|) :
    f.F.ap (v.low c d) v.y + m.v.s * f.posUpper (v.low c d) = f.posT (v.low c d) ∧
    f.F.am (v.low c d) v.y + m.v.s * f.posLower (v.low c d) + f.posN (v.low c d) = 0 := by
  have g := v.low_Q hk (f.reg_lt hq) q
  have z := v.edge_zero h hk _ hq.2.1.mem
  have e := f.F.par_plus h.toParBase hq.2.1 z v.y
  have j := f.F.par_minus h.toParBase hq.2.1 z v.y
  rw [relJet_neg g] at e j
  have m₀ : peakJet (v.low c d) v.y = 0 := v.peak_Q q
  unfold posUpper posLower posT posN
  constructor <;> linarith only [e,j,m₀]

lemma pos_compare (h : m.ParEdge l r) (hk : 0 < v.k) (hp : f.Regular a b) (hq : f.Regular c d)
    (p : |b| < |a|) (q : |c| < |d|) :
    -2*v.d + m.v.s * v.diffSum f.posUpper a b c d ≤ v.diffSum f.posT a b c d ∧
    v.diffSum f.posN a b c d ≤ 2*v.d - m.v.s * v.diffSum f.posLower a b c d := by
  obtain ⟨p₁,p₂⟩ := f.pos_p h hk hp p
  obtain ⟨j₁,j₂⟩ := f.pos_p h hk (f.regular_neg hp) (by simpa only [abs_neg] using p)
  obtain ⟨q₁,q₂⟩ := f.pos_q h hk hq q
  obtain ⟨k₁,k₂⟩ := f.pos_q h hk (f.regular_neg hq) (by simpa only [abs_neg] using q)
  change -2*v.d + m.v.s * ((f.posUpper (v.low a b)+f.posUpper (v.low (-a) (-b))) -
      (f.posUpper (v.low c d)+f.posUpper (v.low (-c) (-d)))) ≤
      f.posT (v.low a b)+f.posT (v.low (-a) (-b)) -
      (f.posT (v.low c d)+f.posT (v.low (-c) (-d))) ∧
    f.posN (v.low a b)+f.posN (v.low (-a) (-b)) -
      (f.posN (v.low c d)+f.posN (v.low (-c) (-d))) ≤
      2*v.d - m.v.s * ((f.posLower (v.low a b)+f.posLower (v.low (-a) (-b))) -
      (f.posLower (v.low c d)+f.posLower (v.low (-c) (-d))))
  constructor
  · linarith only [p₁,j₁,q₁,k₁,f.pos_ap_equal hp hq]
  · linarith only [p₂,j₂,q₂,k₂,f.pos_am_equal hp hq]

lemma pos_compare_t (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s=1)
    (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < |a|) (q : |c| < |d|) :
    -2*v.d + v.diffSum (f.posRise r) a b c d ≤ v.diffSum f.posT a b c d ∧
    v.diffSum f.posN a b c d ≤ 2*v.d - v.diffSum (f.posShift r) a b c d := by
  have i : f.posUpper = f.posRise r := funext fun z => congrArg rel (f.select_t h s z).1
  have j : f.posLower = f.posShift r := funext fun z => congrArg rel (f.select_t h s z).2
  simpa only [s,i,j,one_mul] using f.pos_compare h hk hp hq p q

lemma pos_compare_n (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s= -1)
    (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < |a|) (q : |c| < |d|) :
    -2*v.d - v.diffSum (f.posShift r) a b c d ≤ v.diffSum f.posT a b c d ∧
    v.diffSum f.posN a b c d ≤ 2*v.d + v.diffSum (f.posRise r) a b c d := by
  have i : f.posUpper = f.posShift r := funext fun z => congrArg rel (f.select_n h s z).1
  have j : f.posLower = f.posRise r := funext fun z => congrArg rel (f.select_n h s z).2
  simpa only [s,i,j,neg_one_mul,sub_neg_eq_add,sub_eq_add_neg,neg_neg] using
    f.pos_compare h hk hp hq p q

end MaxFive.Twin.Vert.Frame
end
end

/- ParVertIncSwitch -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame

open ParSlope
variable {m : Twin} {v : m.Vert} (f : v.Frame) {l r a b c d : ℝ} {z : X}

lemma edge_fall (h : m.ParEdge l r) (hk : 0 < v.k) (g : f.F.Good z) :
    f.F.parY r z v.y < r := by
  have n := f.F.par_nonneg h.toParBase g (-v.y)
  rw [f.F.par_balance h.toParBase g (v.edge_zero h hk _ g.mem),f.F.par_fall h.toParBase v.y_b,
    h.delta_u,map_neg,v.y_b,mul_neg_one] at n
  have e := weak_bound (m.u.g z) (f.F.u.d z (-v.y)) (-l)
  rw [rel_of_nonpos (neg_nonpos.mpr h.lo.le)] at e
  exact rise_lt h.pos (by linarith only [e,n,h.hi])

lemma edge_t_off (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s=1) (g : f.F.Good z) :
    f.F.v.d z (-v.y) ≤ 0 := by
  have e := f.edge_fall h hk g
  rw [Field.parY] at e
  rw [f.F.par_vd_neg h.toParBase v.y_b,s,one_mul]
  linarith only [e]

lemma edge_n_off (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s= -1) (g : f.F.Good z) :
    f.F.v.d z (-v.y) - m.v.delta (-v.y) ≤ 0 := by
  have e := f.edge_fall h hk g
  rw [Field.parY] at e
  rw [f.F.par_vminus_neg h.toParBase v.y_b,s,neg_one_mul]
  linarith only [e]

lemma edge_rise (h : m.ParEdge l r) (g : f.F.Good z) (e : m.u.g z < 0) :
    0 < f.F.parX r z v.y := by
  have n := f.F.par_nonneg h.toParBase g v.y
  rw [f.F.bit_balance h.toParBase (h.bit0 g e),f.F.par_rise h.toParBase v.y_b,
    v.y_b,mul_zero,sub_zero,mul_one] at n
  exact rise_pos (by linarith only [n,h.lo])

lemma edge_rev_off (h : m.ParEdge l r) (hk : 0 < v.k) (hp : f.Regular a b) :
    f.F.t.loss (-(v.low a b)) (-v.y) = 0 ∧ f.F.n.loss (-(v.low a b)) (-v.y) = 0 := by
  have e := f.reg_lt hp
  have k : f.F.AtBit (-(v.low a b)) 1 :=
    ⟨hp.2.1.neg,.inr ⟨rfl,v.g_rev_pos hk e⟩,v.edge_rev_zero h e⟩
  have b₀ := f.F.bit_balance h.toParBase k (-v.y)
  rw [f.F.par_fall h.toParBase v.y_b,mul_one,sub_self,neg_zero,zero_mul,zero_add] at b₀
  have u := f.edge_fall h hk k.good
  rw [rise_rel u,Field.total] at b₀
  have nt := f.F.par_p_nonneg h.toParBase k.good (-v.y)
  have nn := f.F.par_q_nonneg h.toParBase k.good (-v.y)
  constructor <;> linarith only [nt,nn,b₀,rel_nonneg (f.F.parY r (-(v.low a b)) v.y)]

lemma low_peak (_hp : f.Regular a b) (p : |b| < |a| ∨ |a| < |b|) :
    peakJet (v.low a b) v.y + peakJet (v.low a b) (-v.y) = 0 := by
  rcases p with p|p
  · rw [low,v.peak_P p,v.peak_P_neg p,add_neg_cancel]
  · rw [low,v.peak_Q p,v.peak_Q_neg p,zero_add]

lemma edge_t_p (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s=1)
    (hp : f.Regular a b) (p : |b| < |a|) (pos : 0 < m.T (v.low a b)) :
    rel (f.F.v.d (v.low a b) v.y) ≤ -2*f.F.parK v.y := by
  have z := v.edge_pt_zero h (f.reg_lt hp)
  have i := f.F.par_plus h.toParBase hp.2.1 z v.y
  have j := f.F.par_plus h.toParBase hp.2.1 z (-v.y)
  rw [s,one_mul,f.F.t.loss_zero pos] at i j
  rw [rel_of_nonpos (f.edge_t_off h hk s hp.2.1)] at j
  have e := v.low_nonpos hk (f.reg_lt hp)
  linarith only [i,j,f.low_peak hp (.inl p),f.F.par_ap_sum (v.low a b) v.y,
    relJet_nonneg e (f.F.u.d (v.low a b) v.y),relJet_nonneg e (f.F.u.d (v.low a b) (-v.y))]

lemma edge_n_p (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s= -1)
    (hp : f.Regular a b) (p : |b| < |a|) (pos : 0 < m.N (v.low a b)) :
    2*f.F.parK v.y ≤ rel (f.F.v.d (v.low a b) v.y-m.v.delta v.y) := by
  have z := v.edge_pt_zero h (f.reg_lt hp)
  have i := f.F.par_minus h.toParBase hp.2.1 z v.y
  have j := f.F.par_minus h.toParBase hp.2.1 z (-v.y)
  rw [s,neg_one_mul,f.F.n.loss_zero pos] at i j
  rw [rel_of_nonpos (f.edge_n_off h hk s hp.2.1)] at j
  have e := v.low_nonpos hk (f.reg_lt hp)
  linarith only [i,j,f.low_peak hp (.inl p),f.F.par_am_sum (v.low a b) v.y,
    relJet_nonneg e (f.F.u.d (v.low a b) v.y-m.u.delta v.y),
    relJet_nonneg e (f.F.u.d (v.low a b) (-v.y)-m.u.delta (-v.y))]

lemma edge_t_q (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s=1)
    (hp : f.Regular a b) (p : |a| < |b|) (pos : 0 < m.T (v.low a b)) :
    f.F.v.d (v.low a b) v.y = -2*f.F.parK v.y := by
  have z := v.low_Q hk (f.reg_lt hp) p
  have g := f.edge_rise h hp.2.1 z
  rw [Field.parX] at g
  have t : 0 < f.F.v.d (v.low a b) v.y := by
    rw [f.F.par_vd h.toParBase v.y_b,s,one_mul]; linarith only [g]
  have e := f.F.bit_plus_sum h.toParBase (h.bit0 hp.2.1 z) v.y
  rw [f.low_peak hp (.inr p),s,f.F.t.loss_zero pos,f.F.t.loss_zero pos,
    rel_of_nonneg t.le,rel_of_nonpos (f.edge_t_off h hk s hp.2.1)] at e
  linarith only [e]

lemma edge_n_q (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s= -1)
    (hp : f.Regular a b) (p : |a| < |b|) (pos : 0 < m.N (v.low a b)) :
    f.F.v.d (v.low a b) v.y - m.v.delta v.y = 2*f.F.parK v.y ∧ 0 < 2*f.F.parK v.y := by
  have z := v.low_Q hk (f.reg_lt hp) p
  have g := f.edge_rise h hp.2.1 z
  rw [Field.parX] at g
  have t : 0 < f.F.v.d (v.low a b) v.y - m.v.delta v.y := by
    rw [f.F.par_vminus h.toParBase v.y_b,s,neg_one_mul]; linarith only [g]
  have e := f.F.bit_minus_sum h.toParBase (h.bit0 hp.2.1 z) v.y
  rw [f.low_peak hp (.inr p),s,f.F.n.loss_zero pos,f.F.n.loss_zero pos,
    rel_of_nonneg t.le,rel_of_nonpos (f.edge_n_off h hk s hp.2.1)] at e
  constructor <;> linarith only [e,t]

end MaxFive.Twin.Vert.Frame
end
end

/- ParVertIncPos -/
section
noncomputable section
namespace MaxFive.Twin.Vert

variable {m : Twin} {v : m.Vert} {a b c d l r : ℝ}

lemma Inc.Carrier.pos_hit {f : v.Frame} {g : X → ℝ} {p : Profile m.W g}
    (C : Inc.Carrier f p) (hp : f.Regular a b) (hq : f.Regular c d)
    (e : 0 < v.diffSum (fun z => p.loss z v.y) a b c d) : g (v.low 0 0)=0 := by
  change 0 < p.loss (v.low a b) v.y + p.loss (v.low (-a) (-b)) v.y -
    (p.loss (v.low c d) v.y + p.loss (v.low (-c) (-d)) v.y) at e
  by_contra bad
  have i := (C.pos hp.2.1.mem).lt_of_ne (fun z => bad (C.germ.center hp.1 z.symm))
  have j := (C.pos hp.2.2.mem).lt_of_ne
    (fun z => bad (C.germ.center (f.small_neg hp.1) z.symm))
  rw [p.loss_zero i,p.loss_zero j] at e
  linarith only [e,p.loss_nonneg (C.pos hq.2.1.mem) v.y,p.loss_nonneg (C.pos hq.2.2.mem) v.y]

namespace Frame
variable (f : v.Frame)

lemma pos_rise_q (h : m.ParEdge l r) (hk : 0 < v.k) (hq : f.Regular c d)
    (q : |c| < |d|) :
    v.pairSum (f.posRise r) c d =
    f.F.parX r (v.low c d) v.y + f.F.parX r (v.low (-c) (-d)) v.y := by
  have i := f.edge_rise h hq.2.1 (v.low_Q hk (f.reg_lt hq) q)
  have j := f.edge_rise h hq.2.2 (v.low_Q hk (f.reg_lt (f.regular_neg hq))
    (by simpa only [abs_neg] using q))
  exact congrArg₂ (· + ·) (rel_of_nonneg i.le) (rel_of_nonneg j.le)

lemma pos_rise_ge (h : m.ParEdge l r) (hk : 0 < v.k) (hp : f.Regular a b) (hq : f.Regular c d)
    (q : |c| < |d|) : 0 ≤ v.diffSum (f.posRise r) a b c d := by
  rw [diffSum,f.pos_rise_q h hk hq q,← f.parX_pair r hp hq]
  exact sub_nonneg.mpr (add_le_add (le_rel _) (le_rel _))

lemma pos_rise_eq (h : m.ParEdge l r) (hk : 0 < v.k) (hp : f.Regular a b) (hq : f.Regular c d)
    (q : |c| < |d|)
    (rp : 0 < f.F.parX r (v.low a b) v.y ∧ 0 < f.F.parX r (v.low (-a) (-b)) v.y) :
    v.diffSum (f.posRise r) a b c d = 0 := by
  rw [diffSum,f.pos_rise_q h hk hq q,← f.parX_pair r hp hq]
  exact sub_eq_zero.mpr (congrArg₂ (· + ·) (rel_of_nonneg rp.1.le) (rel_of_nonneg rp.2.le))

lemma edge_t_gain (h : m.ParEdge l r) (hk : 0 < v.k) (hd : v.d < 0) (s : m.v.s=1)
    (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < |a|) (q : |c| < |d|) :
    -2*v.d ≤ v.diffSum f.posT a b c d ∧ m.T (v.low 0 0) = 0 := by
  have z := (le_add_of_nonneg_right (f.pos_rise_ge h hk hp hq q)).trans
    (f.pos_compare_t h hk s hp hq p q).1
  exact ⟨z,(Inc.Carrier.T f h.toParBase).pos_hit hp hq
    ((show 0 < -2*v.d by linarith only [hd]).trans_le z)⟩

lemma edge_n_gain (h : m.ParEdge l r) (hk : 0 < v.k) (hd : v.d < 0) (s : m.v.s= -1)
    (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < |a|) (q : |c| < |d|)
    (rp : 0 < f.F.parX r (v.low a b) v.y ∧ 0 < f.F.parX r (v.low (-a) (-b)) v.y) :
    v.diffSum f.posN a b c d ≤ 2*v.d ∧ m.N (v.low 0 0) = 0 := by
  have z := (f.pos_compare_n h hk s hp hq p q).2
  rw [f.pos_rise_eq h hk hp hq q rp,add_zero] at z
  refine ⟨z,(Inc.Carrier.N f h.toParBase).pos_hit hq hp ?_⟩
  change 0 < v.diffSum f.posN c d a b
  rw [v.diffSum_swap]
  linarith only [hd,z]

theorem edge_t_sign (h : m.ParEdge l r) (hk : 0 < v.k) (hd : v.d < 0) (s : m.v.s=1)
    (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < |a|) (q : |c| < |d|)
    (cmp : 0 ≤ v.diffSum (f.posShift r) a b c d) : v.PQPlus f.F a b c d := by
  have i := (f.edge_t_gain h hk hd s hp hq p q).1
  have j := (f.pos_compare_t h hk s hp hq p q).2
  change 0 < v.diffSum f.posT a b c d ∧ v.diffSum f.posN a b c d < 0
  constructor <;> linarith only [hd,i,j,cmp]

theorem edge_n_sign (h : m.ParEdge l r) (hk : 0 < v.k) (hd : v.d < 0) (s : m.v.s= -1)
    (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < |a|) (q : |c| < |d|)
    (rp : 0 < f.F.parX r (v.low a b) v.y ∧ 0 < f.F.parX r (v.low (-a) (-b)) v.y)
    (cmp : v.diffSum (f.posShift r) a b c d ≤ 0) : v.PQPlus f.F a b c d := by
  have i := (f.pos_compare_n h hk s hp hq p q).1
  have j := (f.edge_n_gain h hk hd s hp hq p q rp).1
  change 0 < v.diffSum f.posT a b c d ∧ v.diffSum f.posN a b c d < 0
  constructor <;> linarith only [hd,i,j,cmp]

end Frame
end MaxFive.Twin.Vert
end
end

/- ParVertIncPosSum -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {a b l r : ℝ} (f : v.Frame)

lemma edge_front (hk : 0 < v.k) (hp : f.Regular a b) (p : |b| < a ∨ |a| < |b|) :
    m.u.g (v.low a b) < 0 ∧ (|b| < |a| ∨ |a| < |b|) := by
  rcases p with p|p
  · have i := p.trans_le (le_abs_self a)
    exact ⟨v.g_lo_neg hk (f.reg_lt hp) i.ne' (.inr (.inr (.inl ((abs_nonneg b).trans p.le)))),
      .inl i⟩
  exact ⟨v.low_Q hk (f.reg_lt hp) p,.inr p⟩

lemma edge_front_pos (h : m.ParEdge l r) (hk : 0 < v.k) (hp : f.Regular a b)
    (p : |b| < a ∨ |a| < |b|) : 0 < f.F.parX r (v.low a b) v.y :=
  f.edge_rise h hp.2.1 (f.edge_front hk hp p).1

lemma edge_t_sum (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s=1)
    (hp : f.Regular a b) (p : |b| < a ∨ |a| < |b|) :
    f.F.parX r (v.low a b) v.y = -2*f.F.parK v.y +
      (f.F.t.loss (v.low a b) v.y + f.F.t.loss (v.low a b) (-v.y)) := by
  have ⟨g,j⟩ := f.edge_front hk hp p
  have e := f.F.bit_plus_sum h.toParBase (h.bit0 hp.2.1 g) v.y
  have z : f.F.v.d (v.low a b) v.y = f.F.parX r (v.low a b) v.y := by
    rw [f.F.par_vd h.toParBase v.y_b,s,Field.parX]
    ring
  rw [f.low_peak hp j,s,rel_of_nonpos (f.edge_t_off h hk s hp.2.1),
    z,rel_of_nonneg (f.edge_front_pos h hk hp p).le] at e
  linarith only [e]

lemma edge_n_sum (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s= -1)
    (hp : f.Regular a b) (p : |b| < a ∨ |a| < |b|) :
    f.F.parX r (v.low a b) v.y = 2*f.F.parK v.y +
      (f.F.n.loss (v.low a b) v.y + f.F.n.loss (v.low a b) (-v.y)) := by
  have ⟨g,j⟩ := f.edge_front hk hp p
  have e := f.F.bit_minus_sum h.toParBase (h.bit0 hp.2.1 g) v.y
  have z : f.F.v.d (v.low a b) v.y - m.v.delta v.y = f.F.parX r (v.low a b) v.y := by
    rw [f.F.par_vminus h.toParBase v.y_b,s,Field.parX]
    ring
  rw [f.low_peak hp j,s,rel_of_nonpos (f.edge_n_off h hk s hp.2.1),
    z,rel_of_nonneg (f.edge_front_pos h hk hp p).le] at e
  linarith only [e]

lemma edge_t_min (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s=1)
    (hp : f.Regular a b) (p : |b| < a ∨ |a| < |b|) :
    -2*f.F.parK v.y ≤ f.F.parX r (v.low a b) v.y := by
  rw [f.edge_t_sum h hk s hp p]
  exact le_add_of_nonneg_right (add_nonneg
    (f.F.par_p_nonneg h.toParBase hp.2.1 _) (f.F.par_p_nonneg h.toParBase hp.2.1 _))

lemma edge_n_min (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s= -1)
    (hp : f.Regular a b) (p : |b| < a ∨ |a| < |b|) :
    2*f.F.parK v.y ≤ f.F.parX r (v.low a b) v.y := by
  rw [f.edge_n_sum h hk s hp p]
  exact le_add_of_nonneg_right (add_nonneg
    (f.F.par_q_nonneg h.toParBase hp.2.1 _) (f.F.par_q_nonneg h.toParBase hp.2.1 _))

lemma edge_t_at (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s=1)
    (hp : f.Regular a b) (p : |b| < |a| ∨ |a| < |b|) (u : 0 < m.T (v.low a b)) :
    f.F.parX r (v.low a b) v.y ≤ -2*f.F.parK v.y := by
  have z : f.F.v.d (v.low a b) v.y = f.F.parX r (v.low a b) v.y := by
    rw [f.F.par_vd h.toParBase v.y_b,s,Field.parX]
    ring
  rw [← z]
  rcases p with p|p
  · exact (le_rel _).trans (f.edge_t_p h hk s hp p u)
  exact (f.edge_t_q h hk s hp p u).le

lemma edge_n_at (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s= -1)
    (hp : f.Regular a b) (p : |b| < |a|) (u : 0 < m.N (v.low a b))
    (rp : 0 < f.F.parX r (v.low a b) v.y) : 2*f.F.parK v.y ≤ f.F.parX r (v.low a b) v.y := by
  have z : f.F.v.d (v.low a b) v.y - m.v.delta v.y = f.F.parX r (v.low a b) v.y := by
    rw [f.F.par_vminus h.toParBase v.y_b,s,Field.parX]
    ring
  have e := f.edge_n_p h hk s hp p u
  rwa [z,rel_of_nonneg rp.le] at e

end MaxFive.Twin.Vert.Frame
end
end

/- ParVertIncPosOdd -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert

variable {m : Twin} {v : m.Vert} {a b c d l r : ℝ}

lemma Inc.min_transfer {x y u w k : ℝ} (e : x+y=u+w)
    (h : x ≤ k ∨ y ≤ k) (hu : k ≤ u) (hw : k ≤ w) (r : ℝ) :
    rel (u-r)+rel (w-r) ≤ rel (x-r)+rel (y-r) := by
  apply Inc.rel_compare e.symm _ r
  apply max_le <;> rcases h with h|h <;>
    linarith only [e,h,hu,hw,le_max_left x y,le_max_right x y]

lemma Inc.Carrier.odd_pos {f : v.Frame} {g : X → ℝ} {p : Profile m.W g}
    (C : Inc.Carrier f p) (hp : f.Regular a b)
    (odd : ∃ i j, f.Small i j ∧ g (v.low i j) ≠ g (v.low (-i) (-j))) :
    0 < g (v.low a b) ∨ 0 < g (v.low (-a) (-b)) := by
  obtain ⟨i,j,k,e⟩ := odd
  have ct : Continuous (fun z : ℝ × ℝ => g (v.low z.1 z.2) - g (v.low (-z.1) (-z.2))) :=
    (C.sh.cont.comp v.low_cont).sub ((C.sh.cont.comp v.low_cont).comp continuous_neg)
  have ne : {z : ℝ × ℝ | g (v.low z.1 z.2) - g (v.low (-z.1) (-z.2)) ≠ 0} ∈ 𝓝 (i,j) :=
    ct.continuousAt.eventually_ne (sub_ne_zero.mpr e)
  obtain ⟨x,y,t,q⟩ := f.dense k ne
  rcases (C.pos hp.2.1.mem).eq_or_lt with h|h
  · exact .inr ((C.pos hp.2.2.mem).lt_of_ne (fun z => t
      (sub_eq_zero.mpr (C.flat_pair hp q h.symm z.symm))))
  exact .inl h

namespace Frame
variable (f : v.Frame)

lemma edge_t_odd (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s=1)
    (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < |a|) (q : |c| < |d|)
    (odd : ∃ i j, f.Small i j ∧ m.T (v.low i j) ≠ m.T (v.low (-i) (-j))) :
    0 ≤ v.diffSum (f.posShift r) a b c d := by
  have z := (Inc.Carrier.T f h.toParBase).odd_pos hp odd
  apply sub_nonneg.mpr
  apply Inc.min_transfer (f.parX_pair r hp hq) _ (f.edge_t_min h hk s hq (.inr q))
    (f.edge_t_min h hk s (f.regular_neg hq) (.inr (by simpa only [abs_neg] using q))) r
  rcases z with z|z
  · exact .inl (f.edge_t_at h hk s hp (.inl p) z)
  exact .inr (f.edge_t_at h hk s (f.regular_neg hp) (.inl (by simpa only [abs_neg] using p)) z)

lemma edge_n_min_p (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s= -1)
    (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < |a|) (q : |c| < |d|)
    (rp : 0 < f.F.parX r (v.low a b) v.y)
    (odd : ∃ i j, f.Small i j ∧ m.N (v.low i j) ≠ m.N (v.low (-i) (-j))) :
    2*f.F.parK v.y ≤ f.F.parX r (v.low a b) v.y := by
  rcases le_total 0 a with i|i
  · rw [abs_of_nonneg i] at p
    exact f.edge_n_min h hk s hp (.inl p)
  rcases (Inc.Carrier.N f h.toParBase).odd_pos hp odd with z|z
  · exact f.edge_n_at h hk s hp p z rp
  have w : |-b| < -a := by rwa [abs_neg,← abs_of_nonpos i]
  have n := f.edge_n_sum h hk s (f.regular_neg hp) (.inl w)
  rw [f.F.n.loss_zero z,f.F.n.loss_zero z] at n
  linarith only [n,f.parX_pair r hp hq,f.edge_n_min h hk s hq (.inr q),
    f.edge_n_min h hk s (f.regular_neg hq) (.inr (by simpa only [abs_neg] using q))]

lemma edge_n_odd (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s= -1)
    (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < |a|) (q : |c| < |d|)
    (rp : 0 < f.F.parX r (v.low a b) v.y ∧ 0 < f.F.parX r (v.low (-a) (-b)) v.y)
    (odd : ∃ i j, f.Small i j ∧ m.N (v.low i j) ≠ m.N (v.low (-i) (-j))) :
    v.diffSum (f.posShift r) a b c d ≤ 0 := by
  have z := (Inc.Carrier.N f h.toParBase).odd_pos hq odd
  apply sub_nonpos.mpr
  apply Inc.min_transfer (f.parX_pair r hq hp) _ (f.edge_n_min_p h hk s hp hq p q rp.1 odd)
    (f.edge_n_min_p h hk s (f.regular_neg hp) hq
      (by simpa only [abs_neg] using p) q rp.2 odd) r
  rcases z with z|z
  · left
    rw [f.edge_n_sum h hk s hq (.inr q),f.F.n.loss_zero z,f.F.n.loss_zero z,zero_add,add_zero]
  right
  rw [f.edge_n_sum h hk s (f.regular_neg hq) (.inr (by simpa only [abs_neg] using q)),
    f.F.n.loss_zero z,f.F.n.loss_zero z,zero_add,add_zero]

end Frame
end MaxFive.Twin.Vert
end
end

/- BorderGain -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} (f : v.Frame) {a b c d l r : ℝ}

lemma edge_even_low {U : X → ℝ} {P : Profile m.W U} (C : Inc.Carrier f P)
    (ev : ∀ i j, f.Small i j → U (v.low i j) = U (v.low (-i) (-j)))
    (hp : f.Regular a b) (hq : f.Regular c d)
    (gain : 0 < v.diffSum (fun z => P.loss z v.y) a b c d) : U (v.low a b) = 0 := by
  change 0 < P.loss (v.low a b) v.y + P.loss (v.low (-a) (-b)) v.y -
    (P.loss (v.low c d) v.y + P.loss (v.low (-c) (-d)) v.y) at gain
  by_contra hn
  have i := (C.pos hp.2.1.mem).lt_of_ne (fun z => hn z.symm)
  have j := i.trans_eq (ev a b hp.1)
  rw [P.loss_zero i,P.loss_zero j] at gain
  linarith only [gain,P.loss_nonneg (C.pos hq.2.1.mem) v.y,P.loss_nonneg (C.pos hq.2.2.mem) v.y]

lemma edge_t_even (h : m.ParEdge l r) (hk : 0 < v.k) (hd : v.d < 0) (s : m.v.s = 1)
    (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < |a|) (q : |c| < |d|)
    (ev : ∀ i j, f.Small i j → m.T (v.low i j) = m.T (v.low (-i) (-j))) :
    0 ≤ v.diffSum (f.posShift r) a b c d ∨
      ∀ {i j}, f.Regular i j → m.T (v.low i j) = 0 := by
  by_cases z : ∀ {i j}, f.Regular i j → |i| < |j| → m.T (v.low i j) = 0
  · right
    intro i j rg
    refine f.edge_flat_extend m.shT.cont (f.edge_t_gain h hk hd s hp hq p q).2 ?_ rg
    intro u w e ne
    rcases ne.lt_or_gt with k|k
    · exact z e k
    have g := (f.edge_t_gain h hk hd s e hq k q).1
    exact f.edge_even_low (Inc.Carrier.T f h.toParBase) ev e hq
      ((show 0 < -2*v.d by linarith only [hd]).trans_le g)
  left
  push Not at z
  obtain ⟨u,w,rg,e,ne⟩ := z
  have t := (h.nonneg (v.low_mem u w)).1.lt_of_ne ne.symm
  have i := f.edge_t_at h hk s rg (.inr e) t
  have j := f.edge_t_at h hk s (f.regular_neg rg) (.inr (by simpa only [abs_neg] using e))
    (t.trans_eq (ev u w rg.1))
  apply sub_nonneg.mpr
  apply Inc.min_transfer (f.parX_pair r hp hq) _ (f.edge_t_min h hk s hq (.inr q))
    (f.edge_t_min h hk s (f.regular_neg hq) (.inr (by simpa only [abs_neg] using q))) r
  by_contra! bad
  linarith only [i,j,bad.1,bad.2,f.parX_pair r hp rg]

lemma edge_n_even (h : m.ParEdge l r) (hk : v.k = 1) (hd : v.d < 0) (s : m.v.s = -1)
    (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < |a|) (q : |c| < |d|)
    (rp : 0 < f.F.parX r (v.low a b) v.y ∧ 0 < f.F.parX r (v.low (-a) (-b)) v.y)
    (ev : ∀ i j, f.Small i j → m.N (v.low i j) = m.N (v.low (-i) (-j))) :
    ∀ {i j}, f.Regular i j → m.N (v.low i j) = 0 := by
  have kp : 0 < v.k := by rw [hk]; exact zero_lt_one
  have e : EvenN f l r := by
    refine ⟨h,hk,(f.edge_n_gain h kp hd s hp hq p q rp).2,?_⟩
    intro u w rg sec
    have g := (f.edge_n_gain h kp hd s hp rg p sec rp).1
    apply f.edge_even_low (Inc.Carrier.N f h.toParBase) ev rg hp
    change 0 < v.diffSum f.posN u w a b
    rw [v.diffSum_swap]
    linarith only [hd,g]
  exact fun {_i _j} rg => e.flat ev rg


end MaxFive.Twin.Vert.Frame
end
end

/- EqualOddEdgeSlope -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} (f : v.Frame) {l r : ℝ}

private lemma edge_rev_slope (h : m.ParEdge l r) (k : 0 < v.k)
    {a b : ℝ} (p : f.Regular a b) : f.F.edgeA (-(v.low a b)) (-v.y) = 0 := by
  have gu : 0 < m.u.g (-(v.low a b)) := v.g_rev_pos k (f.reg_lt p)
  have gv := v.edge_zero h k _ p.2.1.neg.mem
  have e : peakJet (-(v.low a b)) (-v.y) = 0 := v.peak_rev_zero_neg (f.reg_lt p)
  obtain ⟨pt,pn⟩ := f.edge_rev_off h k p
  rw [Field.edgeA]
  rcases m.v.sign with s|s
  · rw [f.F.par_plus h.toParBase p.2.1.neg gv,relJet_pos gu,
      rel_of_nonpos (f.edge_t_off h k s p.2.1.neg),pt,mul_zero,add_zero,sub_zero] at e
    exact e
  rw [f.F.par_minus h.toParBase p.2.1.neg gv,relJet_pos gu,
    rel_of_nonpos (f.edge_n_off h k s p.2.1.neg),pn,mul_zero] at e
  have d := f.F.par_ap_sub p.2.1.neg (-v.y)
  rw [h.D] at d
  linarith only [e,d,h.delta_u (-v.y)]

theorem edge_slope (h : m.ParEdge l r) (hk : v.k = 1)
    {i j u w : ℝ} (p : f.Regular i j) (q : f.Regular u w) :
    f.F.edgeA (v.low i j) v.y = f.F.edgeA (v.low u w) v.y := by
  have k : 0 < v.k := by rw [hk]; exact zero_lt_one
  obtain ⟨L,hL⟩ := m.shEdgeS.odd
  have eq {a b : ℝ} (hp : f.Regular a b) : f.F.edgeA (v.low a b) v.y = L v.y := by
    have j : Jet (fun x => m.edgeS x - m.edgeS (-x)) (v.low a b)
        (fun y => f.F.edgeA (v.low a b) y - f.F.edgeA (-(v.low a b)) (-y)) :=
      (Field.edgeA_jet hp.2.1).sub ((Field.edgeA_jet hp.2.1.neg).comp_neg)
    rw [show (fun x => m.edgeS x - m.edgeS (-x)) = (fun x => L x) from funext hL] at j
    have e : f.F.edgeA (v.low a b) v.y - f.F.edgeA (-(v.low a b)) (-v.y) = L v.y :=
      congrFun (j.unique (.lin L)) v.y
    rwa [f.edge_rev_slope h k hp,sub_zero] at e
  exact (eq p).trans (eq q).symm

end MaxFive.Twin.Vert.Frame
end
end

/- EqualOddEdge -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} (f : v.Frame) {l r a b c d : ℝ} {z y : X}

private lemma edge_neg_upper (h : m.ParEdge l r) (hs : m.v.s = -1)
    (g : f.F.Good z) (u : m.u.g z < 0) (y : X) :
    peakJet z y ≤ f.F.ap z y := by
  have e := f.F.bit_plus h.toParBase (h.bit0 g u) y
  rw [zero_mul,hs,neg_one_mul] at e
  linarith only [e,rel_nonneg (f.F.v.d z y),f.F.par_p_nonneg h.toParBase g y]

private lemma edge_neg_lower (h : m.ParEdge l r) (k : 0 < v.k) (g : f.F.Good z)
    (u : m.u.g z ≤ 0) (w : f.F.v.d z y - m.v.delta y ≤ 0) :
    f.F.am z y ≤ peakJet z y := by
  have e := f.F.par_minus h.toParBase g (v.edge_zero h k _ g.mem) y
  rw [rel_of_nonpos w,mul_zero] at e
  linarith only [e,relJet_nonneg u (f.F.u.d z y - m.u.delta y),f.F.par_q_nonneg h.toParBase g y]

private lemma edge_opposite (hp : f.Regular a b) (hq : f.Regular c d) :
    f.F.am (v.low a b) v.y - f.F.ap (v.low (-a) (-b)) (-v.y) =
    f.F.ap (v.low c d) v.y - f.F.am (v.low (-c) (-d)) (-v.y) := by
  have e := f.F.par_ap_sub hq.2.2 (-v.y)
  rw [map_neg] at e
  linarith only [e,f.F.par_ap_sub hp.2.1 v.y,f.ap_equal hp hq,
    f.F.par_ap_sum (v.low a b) v.y,f.F.par_ap_sum (v.low c d) v.y]

/-- At the exceptional negative direction, a nonpositive second response would
bound the common opposite difference above by twice the negative slope. -/
theorem edge_rpos (h : m.ParEdge l r) (hk : v.k = 1) (_ha : v.C.α = 1)
    (hd : v.d < 0) (hs : m.v.s = -1) {a b : ℝ} (hp : f.Regular a b) (p : |b| < |a|) :
    0 < f.F.parX r (v.low a b) v.y := by
  have k : 0 < v.k := by rw [hk]; exact zero_lt_one
  rcases le_total 0 a with ha|ha
  · exact f.edge_rise h hp.2.1 (v.g_lo_neg k (f.reg_lt hp) p.ne' (.inr (.inr (.inl ha))))
  by_contra! hr
  have w : f.F.v.d (v.low a b) v.y - m.v.delta v.y ≤ 0 := by
    rw [f.F.par_vminus h.toParBase v.y_b,hs,neg_one_mul]
    rw [Field.parX] at hr
    linarith only [hr]
  have pp : |-b| < |-a| := by simpa only [abs_neg] using p
  have up : m.u.g (v.low (-a) (-b)) < 0 :=
    v.g_lo_neg k (f.reg_lt (f.regular_neg hp)) pp.ne' (.inr (.inr (.inl (neg_nonneg.mpr ha))))
  have lo := f.edge_neg_lower h k hp.2.1 (v.low_nonpos k (f.reg_lt hp)) w
  have hi := f.edge_neg_upper h hs hp.2.2 up (-v.y)
  have mp : peakJet (v.low a b) v.y = v.d := v.peak_P p
  have np : peakJet (v.low (-a) (-b)) (-v.y) = -v.d := v.peak_P_neg pp
  have sm : f.Small b a := by simpa only [Small,max_comm] using hp.1
  have op : IsOpen {x : ℝ × ℝ | |x.1| < |x.2|} := isOpen_lt continuous_fst.abs continuous_snd.abs
  have point : (b,a) ∈ {x : ℝ × ℝ | |x.1| < |x.2|} := p
  obtain ⟨c,d,q,hq⟩ := f.dense sm (op.mem_nhds point)
  change |c| < |d| at q
  have qq : |-c| < |-d| := by simpa only [abs_neg] using q
  have hiq := f.edge_neg_upper h hs hq.2.1 (v.low_Q k (f.reg_lt hq) q) v.y
  have loq := f.edge_neg_lower h k hq.2.2 (v.low_nonpos k (f.reg_lt (f.regular_neg hq)))
    (f.edge_n_off h k hs hq.2.2)
  have mq : peakJet (v.low c d) v.y = 0 := v.peak_Q q
  have nq : peakJet (v.low (-c) (-d)) (-v.y) = 0 := v.peak_Q_neg qq
  linarith only [lo,hi,mp,np,loq,hiq,mq,nq,hd,f.edge_opposite hp hq]

end MaxFive.Twin.Vert.Frame
end
end


import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part23EqualSingleDupRidge
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part24VertRigid
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part26ParDupCases
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part30ParSeamsStaticEven
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part31BorderTable

/- ParSeamsEdgeBase -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {f : v.Frame} {a b c d l r : ℝ}

structure FlatPt (f : v.Frame) (a b : ℝ) : Prop where
  rg : f.Regular a b
  neg : m.u.g (v.low a b) < 0
  peak : peakJet (v.low a b) v.y + peakJet (v.low a b) (-v.y) = 0

lemma flatPt (hk : v.k = 1) (hp : f.Regular a b) (h : |b| < a ∨ |a| < |b|) : f.FlatPt a b := by
  have k : 0 < v.k := by rw [hk]; exact zero_lt_one
  rcases h with e|e
  · have t := e.trans_le (le_abs_self a)
    exact ⟨hp,v.g_lo_neg k (f.reg_lt hp) t.ne' (.inr (.inr (.inl ((abs_nonneg b).trans e.le)))),
      f.low_peak hp (.inl t)⟩
  exact ⟨hp,v.low_Q k (f.reg_lt hp) e,f.low_peak hp (.inr e)⟩

lemma flat_sum (f : v.Frame) (hp : f.Regular a b) (hq : f.Regular c d) (r : ℝ) :
    f.F.parX r (v.low a b) v.y + f.F.parX r (v.low (-a) (-b)) v.y =
      f.F.parX r (v.low c d) v.y + f.F.parX r (v.low (-c) (-d)) v.y := by
  have e := (f.v_sum hp).trans (f.v_sum hq).symm
  unfold Profile.d at e
  unfold Field.parX
  linarith only [e]

lemma FlatPt.share_N (u : f.FlatPt a b) (w : f.FlatPt c d) (h : m.ParEdge l r)
    (n : 0 < m.N (v.low a b)) (t : m.T (v.low a b) = 0)
    (n' : 0 < m.N (v.low c d)) (t' : m.T (v.low c d) = 0) :
    f.F.parX r (v.low a b) v.y = f.F.parX r (v.low c d) v.y := by
  have e := f.F.fixed_Q_of_N h.toParBase (h.bit0 u.rg.2.1 u.neg) (h.bit0 w.rg.2.1 w.neg)
    v.y_b (by simpa using h.lo) (by simpa using h.hi) n t n' t' (u.peak.trans w.peak.symm)
  rw [Field.parX,Field.parX,e]

lemma FlatPt.share_T (u : f.FlatPt a b) (w : f.FlatPt c d) (h : m.ParEdge l r)
    (t : 0 < m.T (v.low a b)) (n : m.N (v.low a b) = 0)
    (t' : 0 < m.T (v.low c d)) (n' : m.N (v.low c d) = 0) :
    f.F.parX r (v.low a b) v.y = f.F.parX r (v.low c d) v.y := by
  have e := f.F.fixed_Q_of_T h.toParBase (h.bit0 u.rg.2.1 u.neg) (h.bit0 w.rg.2.1 w.neg)
    v.y_b (by simpa using h.lo) (by simpa using h.hi) t n t' n' (u.peak.trans w.peak.symm)
  rw [Field.parX,Field.parX,e]

structure FlatCenter (v : m.Vert) (l r : ℝ) : Prop where
  edge : m.ParEdge l r
  hk : v.k = 1
  n : m.N (v.low 0 0) = 0
  t : m.T (v.low 0 0) = 0

namespace FlatCenter
variable (g : FlatCenter v l r)
include g

lemma carrier (a b : ℝ) :
    m.N (v.low a b) - m.T (v.low a b) =
    max |a| |b| - m.α (v.low a b) + m.e*m.u.g (v.low a b) := by
  have kp : 0 < v.k := by rw [g.hk]; exact zero_lt_one
  have e : m.N (v.low a b) - m.T (v.low a b) =
      m.Ap (v.low a b) - m.α (v.low a b) + m.e*m.u.g (v.low a b) := by
    rw [Twin.Ap,g.edge.sign,v.edge_zero g.edge kp _ (v.low_mem a b)]
    ring
  rw [e,low,v.ap_pt kp]

lemma alpha : m.α (v.low 0 0) = 0 := by
  have kp : 0 < v.k := by rw [g.hk]; exact zero_lt_one
  have e := g.carrier 0 0
  rw [g.n,g.t,v.low_zero,v.g_neg_Z kp,g.hk] at e
  rw [v.low_zero,map_neg]
  norm_num at e
  linarith only [e]

lemma gap (p : f.Regular a b) :
    m.N (v.low a b) - m.T (v.low a b) +
      (m.N (v.low (-a) (-b)) - m.T (v.low (-a) (-b))) =
    2*(1-m.e)*max |a| |b| := by
  have kp : 0 < v.k := by rw [g.hk]; exact zero_lt_one
  have e : m.α (v.low a b) + m.α (v.low (-a) (-b)) = 0 := by
    rw [v.low_lin_neg,v.low_lin a b,map_add,map_sub,g.alpha]
    ring
  rw [g.carrier,g.carrier]
  rw [low,low,v.g_lo kp (f.reg_lt p),v.g_lo kp (f.reg_lt (f.regular_neg p)),
    H,H,abs_neg,abs_neg,g.hk]
  unfold low at e
  linear_combination -e

lemma empty_N (he : m.e = 1) (hz : ∀ {i j}, f.Regular i j → m.T (v.low i j) = 0)
    (p : f.Regular a b) : m.N (v.low a b) = 0 := by
  have e := g.gap p
  rw [he,hz p,hz (f.regular_neg p)] at e
  linarith only [e,(g.edge.nonneg p.2.1.mem).2,(g.edge.nonneg p.2.2.mem).2]

lemma empty_T (he : m.e = 1) (hz : ∀ {i j}, f.Regular i j → m.N (v.low i j) = 0)
    (p : f.Regular a b) : m.T (v.low a b) = 0 := by
  have e := g.gap p
  rw [he,hz p,hz (f.regular_neg p)] at e
  linarith only [e,(g.edge.nonneg p.2.1.mem).1,(g.edge.nonneg p.2.2.mem).1]

/-- A zero on the positive sector determines the tangential form
in every direction, so both points in the other sector are positive. -/
lemma lead (he : m.e = 0) (hp : f.Regular a b) (p : |b| < a)
    (n : m.N (v.low a b) = 0) (t : m.T (v.low a b) = 0) (c d : ℝ) :
    m.α (v.tan c d) = c := by
  have n₁ := f.F.n.jet hp.2.1.n (v.tan c d)
  have t₁ := f.F.t.jet hp.2.1.t (v.tan c d)
  rw [f.F.n.d_zero hp.2.1.n n _ (v.tan_mem c d),n] at n₁
  rw [f.F.t.d_zero hp.2.1.t t _ (v.tan_mem c d),t] at t₁
  have hc : Continuous (fun s : ℝ => |b+s*d|) := by fun_prop
  have hd : Continuous (fun s : ℝ => a+s*c) := by fun_prop
  have ep : ∀ᶠ s : ℝ in 𝓝[>] 0, |b+s*d| < a+s*c :=
    (hc.continuousAt.eventually_lt hd.continuousAt (by simpa using p)).filter_mono
      nhdsWithin_le_nhds
  have pos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := eventually_mem_nhdsWithin
  obtain ⟨s,hs,e,i,j⟩ := (pos.and (ep.and (n₁.and t₁))).exists
  have x : v.low (a+s*c) (b+s*d) = v.low a b + s • v.tan c d := by
    rw [v.low_lin,v.low_lin a b,v.tan_smul,← v.tan_add,add_assoc]
  have y := g.carrier (a+s*c) (b+s*d)
  have z := g.carrier a b
  rw [x,i,j,he,map_add,map_smul,smul_eq_mul,
    abs_of_pos ((abs_nonneg _).trans_lt e),max_eq_left e.le] at y
  rw [n,t,he,abs_of_pos ((abs_nonneg _).trans_lt p),max_eq_left p.le] at z
  apply mul_left_cancel₀ hs.ne'
  linarith only [y,z]

lemma cross_pos (he : m.e = 0) (hp : f.Regular a b) (p : |b| < a)
    (n : m.N (v.low a b) = 0) (t : m.T (v.low a b) = 0) (q : |c| < |d|) :
    0 < m.N (v.low c d) := by
  have e := g.carrier c d
  have e' : m.α (v.low c d) = c := by rw [v.low_lin,map_add,g.alpha,g.lead he hp p n t,zero_add]
  rw [max_eq_right q.le,e',he] at e
  linarith only [e,(g.edge.nonneg (v.low_mem c d)).1,le_abs_self c,q]

end FlatCenter
end MaxFive.Twin.Vert.Frame
end
end

/- ParSeamsEdgeAlgebra -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Flat

/-- Two nonnegative compensation terms in each direction, with a
common affine correction in the other carrier. -/
structure Law where
  L : ℝ
  K : ℝ
  A : ℝ
  B : ℝ
  f : ℝ
  l : ℝ
  r : ℝ
  M : ℝ

def Law.other (D : Law) (x u : ℝ) := x - D.f*u + D.B

structure Row (D : Law) (x u : ℝ) : Prop where
  bit : D.f = 0 ∨ D.f = 1
  bend : u = rel x + rel (D.L-x) + D.A
  up : rel x + rel (D.other x u) = min D.r u - D.l
  dn : rel (D.L-x) + rel (D.K-D.other x u) = min 0 (u-D.M) + D.l

variable {D : Law} {x y z u v w : ℝ}

private lemma positive_mono (h : x ≤ y) : rel x ≤ rel y := max_le_max le_rfl h

private lemma other_mono (p : Row D x u) (q : Row D y v) (h : x ≤ y) :
    D.other x u ≤ D.other y v := by
  unfold Law.other
  rcases p.bit with e|e
  · rw [e,zero_mul,zero_mul]
    linarith only [h]
  rw [e,one_mul,one_mul]
  linarith only [p.bend,q.bend,rel_sub_neg x,rel_sub_neg y,positive_mono (neg_le_neg h),
    positive_mono (sub_le_sub_left h D.L)]

/-- Only the outer points need to be compared. Equal losses there
make one branch constant throughout the interval. -/
lemma between (p : Row D x u) (q : Row D y v) (s : Row D z w)
    (h : x ≤ y) (k : y ≤ z) : u ≤ v ∧ v ≤ w ∨ w ≤ v ∧ v ≤ u := by
  have g := other_mono p s (h.trans k)
  have a := positive_mono (sub_le_sub_left h D.L)
  have b := positive_mono (sub_le_sub_left k D.L)
  have c := positive_mono h
  have d := positive_mono k
  rcases le_total u w with e|e
  · have j : min 0 (u-D.M) ≤ min 0 (w-D.M) := min_le_min le_rfl (show u-D.M ≤ w-D.M by linarith only [e])
    have t : rel (D.L-x) ≤ rel (D.L-z) := by
      linarith only [j,p.dn,s.dn,positive_mono (sub_le_sub_left g D.K)]
    exact Or.inl ⟨by linarith only [p.bend,q.bend,c,b,t],
      by linarith only [q.bend,s.bend,d,a,t]⟩
  have j : min D.r w ≤ min D.r u := min_le_min le_rfl e
  have t : rel z ≤ rel x := by linarith only [j,p.up,s.up,positive_mono g]
  exact Or.inr ⟨by linarith only [q.bend,s.bend,c,b,t],
    by linarith only [p.bend,q.bend,d,a,t]⟩

private lemma inner_max {a b c d : ℝ} (h : a+b=c+d)
    (e : c ≤ a ∧ a ≤ d ∨ d ≤ a ∧ a ≤ c) : max a b ≤ max c d := by
  rcases e with e|e
  · exact (max_le e.2 (by linarith only [h,e.1])).trans (le_max_right c d)
  · exact (max_le e.2 (by linarith only [h,e.1])).trans (le_max_left c d)

private lemma outer_max {a b c d : ℝ} (h : a+b=c+d)
    (e : a ≤ c ∧ a ≤ d ∨ c ≤ a ∧ d ≤ a) : max c d ≤ max a b := by
  rcases e with e|e
  · exact (max_le (by linarith only [h,e.2]) (by linarith only [h,e.1])).trans (le_max_right a b)
  · exact (max_le e.1 e.2).trans (le_max_left a b)

lemma wider (p : Row D x u) (q : Row D y v) (s : Row D z w) {a b : ℝ}
    (e : x+a=y+z) (k : u+b=v+w) (h : rel y + rel z < rel x + rel a) (r : ℝ) :
    rel (v-r) + rel (w-r) ≤ rel (u-r) + rel (b-r) := by
  apply Inc.rel_compare k.symm _ r
  apply outer_max k
  have t := Inc.rel_force e.symm h
  rcases le_total y z with hy|hy
  · rcases le_total x y with hx|hx
    · rcases between p q s hx hy with i|i
      · exact .inl ⟨i.1,i.1.trans i.2⟩
      · exact .inr ⟨i.2,i.1.trans i.2⟩
    have hz : z ≤ x := le_of_not_ge fun f => t.not_ge (inner_max e (.inl ⟨hx,f⟩))
    rcases between q s p hy hz with i|i
    · exact .inr ⟨i.1.trans i.2,i.2⟩
    · exact .inl ⟨i.1.trans i.2,i.1⟩
  rcases le_total x z with hx|hx
  · rcases between p s q hx hy with i|i
    · exact .inl ⟨i.1.trans i.2,i.1⟩
    · exact .inr ⟨i.1.trans i.2,i.2⟩
  have hz : y ≤ x := le_of_not_ge fun f => t.not_ge (inner_max e (.inr ⟨hx,f⟩))
  rcases between s q p hy hz with i|i
  · exact .inr ⟨i.2,i.1.trans i.2⟩
  · exact .inl ⟨i.1,i.1.trans i.2⟩

lemma narrower (p : Row D x u) (q : Row D y v) (s : Row D z w) {a b : ℝ}
    (e : x+a=y+z) (k : u+b=v+w) (h : rel x + rel a < rel y + rel z) (r : ℝ) :
    rel (u-r) + rel (b-r) ≤ rel (v-r) + rel (w-r) := by
  apply Inc.rel_compare k _ r
  apply inner_max k
  have t := Inc.rel_force e h
  rcases le_total y z with hy|hy
  · exact between q p s (le_of_not_ge fun j => t.not_ge (outer_max e (.inl ⟨j,j.trans hy⟩)))
      (le_of_not_ge fun j => t.not_ge (outer_max e (.inr ⟨hy.trans j,j⟩)))
  exact (between s p q (le_of_not_ge fun j => t.not_ge (outer_max e (.inl ⟨j.trans hy,j⟩)))
    (le_of_not_ge fun j => t.not_ge (outer_max e (.inr ⟨j,hy.trans j⟩)))).symm

lemma balanced {a b c d : ℝ} (h : a+b=c+d) (e : c=d) (r : ℝ) :
    rel (c-r) + rel (d-r) ≤ rel (a-r) + rel (b-r) := by
  apply Inc.rel_compare h.symm _ r
  rw [e,max_self]
  linarith only [h,e,le_max_left a b,le_max_right a b]

lemma shared {a b c d : ℝ} (h : a+b=c+d) (e : a=c ∨ a=d) (r : ℝ) :
    rel (c-r) + rel (d-r) = rel (a-r) + rel (b-r) := by
  rcases e with e|e
  · rw [e,show b=d by linarith only [h,e]]
  · rw [e,show b=c by linarith only [h,e],add_comm]

end MaxFive.Twin.Vert.Flat
end
end

/- ParSeamsEdge -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {l r : ℝ}

def lawT (f : v.Frame) (l r A : ℝ) : Flat.Law :=
  ⟨-2*f.F.t.K v.y,-2*f.F.n.K v.y,-2*f.F.parK v.y,m.α v.y - A,
    m.f,l,r,2*f.F.v.K v.y+r⟩

def lawN (f : v.Frame) (l r A : ℝ) : Flat.Law :=
  ⟨-2*f.F.n.K v.y,-2*f.F.t.K v.y,2*f.F.parK v.y,A - m.α v.y - m.f*m.v.delta v.y,
    m.f,l,r,2*f.F.v.K v.y+r⟩

namespace FlatPt
variable {f : v.Frame} {a b : ℝ} (u : f.FlatPt a b)
include u

private lemma totals (h : m.ParEdge l r) (t : m.T (v.low a b) = 0)
    (n : m.N (v.low a b) = 0) :
    rel (-f.F.t.d (v.low a b) v.y) + rel (-f.F.n.d (v.low a b) v.y) =
      min r (f.F.parX r (v.low a b) v.y) - l ∧
    rel (-2*f.F.t.K v.y - -f.F.t.d (v.low a b) v.y) +
      rel (-2*f.F.n.K v.y - -f.F.n.d (v.low a b) v.y) =
      min 0 (f.F.parX r (v.low a b) v.y - (2*f.F.v.K v.y + r)) + l := by
  have k := f.F.par_report h.toParBase (h.bit0 u.rg.2.1 u.neg) v.y_b
    (by simpa using h.lo) (by simpa using h.hi)
  have p := k.up
  have q := k.dn
  rw [Field.total,f.F.t.loss_at t,f.F.n.loss_at n,mul_zero,sub_zero] at p q
  have e : -f.F.t.d (v.low a b) (-v.y) =
      -2*f.F.t.K v.y - -f.F.t.d (v.low a b) v.y := by
    linarith only [f.F.t.d_sum (v.low a b) v.y]
  have j : -f.F.n.d (v.low a b) (-v.y) =
      -2*f.F.n.K v.y - -f.F.n.d (v.low a b) v.y := by
    linarith only [f.F.n.d_sum (v.low a b) v.y]
  rw [e,j,show 1/2-r/2-f.F.v.K v.y+f.F.v.Q (v.low a b) v.y =
    f.F.parX r (v.low a b) v.y - (2*f.F.v.K v.y + r) by rw [Field.parX];ring] at q
  exact ⟨p,q⟩

lemma row_t (h : m.ParEdge l r) (hk : v.k = 1) (s : m.v.s = 1) (he : m.e = 1)
    (t : m.T (v.low a b) = 0) (n : m.N (v.low a b) = 0) {A : ℝ}
    (hs : f.F.edgeA (v.low a b) v.y = A) :
    Flat.Row (f.lawT l r A) (-f.F.t.d (v.low a b) v.y) (f.F.parX r (v.low a b) v.y) := by
  have kp : 0 < v.k := by rw [hk]; exact zero_lt_one
  have eq : f.F.v.d (v.low a b) v.y = f.F.parX r (v.low a b) v.y := by
    rw [f.F.par_vd h.toParBase v.y_b,s,Field.parX]
    ring
  have other : (f.lawT l r A).other (-f.F.t.d (v.low a b) v.y)
      (f.F.parX r (v.low a b) v.y) = -f.F.n.d (v.low a b) v.y := by
    rw [Field.edgeA,Field.ap,h.sign,he,s,eq] at hs
    simp only [Flat.Law.other,lawT]
    linarith only [hs]
  have k := u.totals h t n
  refine ⟨m.hf,?_,?_,?_⟩
  · have g := f.F.bit_plus_sum h.toParBase (h.bit0 u.rg.2.1 u.neg) v.y
    have w : -f.F.t.d (v.low a b) (-v.y) =
        -2*f.F.t.K v.y - -f.F.t.d (v.low a b) v.y := by
      linarith only [f.F.t.d_sum (v.low a b) v.y]
    rw [u.peak,s,eq,rel_of_nonneg (f.edge_rise h u.rg.2.1 u.neg).le,
      rel_of_nonpos (f.edge_t_off h kp s u.rg.2.1),f.F.t.loss_at t,f.F.t.loss_at t,w] at g
    simp only [lawT]
    linarith only [g]
  · rw [other]
    exact k.1
  · rw [other]
    exact k.2

lemma row_n (h : m.ParEdge l r) (hk : v.k = 1) (s : m.v.s = -1) (he : m.e = 1)
    (t : m.T (v.low a b) = 0) (n : m.N (v.low a b) = 0) {A : ℝ}
    (hs : f.F.edgeA (v.low a b) v.y = A) :
    Flat.Row (f.lawN l r A) (-f.F.n.d (v.low a b) v.y) (f.F.parX r (v.low a b) v.y) := by
  have kp : 0 < v.k := by rw [hk]; exact zero_lt_one
  have eq : f.F.v.d (v.low a b) v.y - m.v.delta v.y = f.F.parX r (v.low a b) v.y := by
    rw [f.F.par_vminus h.toParBase v.y_b,s,Field.parX]
    ring
  have other : (f.lawN l r A).other (-f.F.n.d (v.low a b) v.y)
      (f.F.parX r (v.low a b) v.y) = -f.F.t.d (v.low a b) v.y := by
    rw [Field.edgeA,Field.ap,h.sign,he,s] at hs
    simp only [Flat.Law.other,lawN]
    linear_combination -hs + m.f * eq
  have k := u.totals h t n
  refine ⟨m.hf,?_,?_,?_⟩
  · have g := f.F.bit_minus_sum h.toParBase (h.bit0 u.rg.2.1 u.neg) v.y
    have w : -f.F.n.d (v.low a b) (-v.y) =
        -2*f.F.n.K v.y - -f.F.n.d (v.low a b) v.y := by
      linarith only [f.F.n.d_sum (v.low a b) v.y]
    rw [u.peak,s,eq,rel_of_nonneg (f.edge_rise h u.rg.2.1 u.neg).le,
      rel_of_nonpos (f.edge_n_off h kp s u.rg.2.1),f.F.n.loss_at n,f.F.n.loss_at n,w] at g
    simp only [lawN]
    linarith only [g]
  · rw [other,add_comm]
    exact k.1
  · rw [other,add_comm]
    exact k.2

end FlatPt

/-- A larger positive loss for the first pair forces at least as much
excess above the common threshold when the selected carrier is T. -/
theorem edge_flat_t (f : v.Frame) (h : m.ParEdge l r) (hk : v.k = 1) (_ha : v.C.α = 1)
    (s : m.v.s = 1)
    (hs : ∀ {i j u w}, f.Regular i j → f.Regular u w →
      f.F.edgeA (v.low i j) v.y = f.F.edgeA (v.low u w) v.y)
    (hz : ∀ {i j}, f.Regular i j → m.T (v.low i j) = 0)
    {a b c d : ℝ} (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < a) (q : |c| < |d|)
    (he : 0 < v.diffSum (fun z => f.F.t.loss z v.y) a b c d) :
    0 ≤ v.diffSum (fun z => rel (f.F.parX r z v.y - r)) a b c d := by
  have hq' := f.regular_neg hq
  have q' : |-c| < |-d| := by simpa only [abs_neg] using q
  have P := flatPt hk hp (.inl p)
  have Q := flatPt hk hq (.inr q)
  have U := flatPt hk hq' (.inr q')
  have e := f.flat_sum hp hq r
  apply sub_nonneg.mpr
  by_cases hn : m.N (v.low 0 0) = 0
  · let g : FlatCenter v l r := ⟨h,hk,hn,f.t_center hp.1 (hz hp)⟩
    rcases m.he with j|j
    · rcases (h.nonneg hp.2.1.mem).2.eq_or_lt with n|n
      · have u := g.cross_pos j hp p n.symm (hz hp) q
        have w := g.cross_pos j hp p n.symm (hz hp) q'
        exact Flat.balanced e (Q.share_N U h u (hz hq) w (hz hq')) r
      have k : 0 < m.N (v.low c d) ∨ 0 < m.N (v.low (-c) (-d)) := by
        have i := g.gap hq
        rw [j,hz hq,hz hq',max_eq_right q.le] at i
        by_contra! b
        linarith only [i,b.1,b.2,abs_nonneg c,q]
      have u := k.imp (fun w => P.share_N Q h n (hz hp) w (hz hq))
        (fun w => P.share_N U h n (hz hp) w (hz hq'))
      exact (Flat.shared e u r).le
    have y := P.row_t h hk s j (hz hp) (g.empty_N j hz hp) (hs hp hp)
    have z := Q.row_t h hk s j (hz hq) (g.empty_N j hz hq) (hs hq hp)
    have w := U.row_t h hk s j (hz hq') (g.empty_N j hz hq') (hs hq' hp)
    have k := sub_pos.mp he
    change f.F.t.loss (v.low c d) v.y + f.F.t.loss (v.low (-c) (-d)) v.y <
      f.F.t.loss (v.low a b) v.y + f.F.t.loss (v.low (-a) (-b)) v.y at k
    rw [f.F.t.loss_at (hz hq),f.F.t.loss_at (hz hq'),f.F.t.loss_at (hz hp),
      f.F.t.loss_at (hz (f.regular_neg hp))] at k
    exact Flat.wider y z w (a := -f.F.t.d (v.low (-a) (-b)) v.y)
      (by linarith only [f.t_sum hp,f.t_sum hq]) e k r
  have pos {i j : ℝ} (t : f.Regular i j) : 0 < m.N (v.low i j) :=
    (h.nonneg t.2.1.mem).2.lt_of_ne (fun w => hn (f.n_center t.1 w.symm))
  exact Flat.balanced e (Q.share_N U h (pos hq) (hz hq) (pos hq') (hz hq')) r

/-- For the N carrier a smaller positive loss forces a smaller or equal excess. -/
theorem edge_flat_n (f : v.Frame) (h : m.ParEdge l r) (hk : v.k = 1) (_ha : v.C.α = 1)
    (s : m.v.s = -1)
    (hs : ∀ {i j u w}, f.Regular i j → f.Regular u w →
      f.F.edgeA (v.low i j) v.y = f.F.edgeA (v.low u w) v.y)
    (hz : ∀ {i j}, f.Regular i j → m.N (v.low i j) = 0)
    {a b c d : ℝ} (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < a) (q : |c| < |d|)
    (he : v.diffSum (fun z => f.F.n.loss z v.y) a b c d < 0) :
    v.diffSum (fun z => rel (f.F.parX r z v.y - r)) a b c d ≤ 0 := by
  have hq' := f.regular_neg hq
  have q' : |-c| < |-d| := by simpa only [abs_neg] using q
  have P := flatPt hk hp (.inl p)
  have Q := flatPt hk hq (.inr q)
  have U := flatPt hk hq' (.inr q')
  have e := f.flat_sum hp hq r
  apply sub_nonpos.mpr
  by_cases ht : m.T (v.low 0 0) = 0
  · let g : FlatCenter v l r := ⟨h,hk,f.n_center hp.1 (hz hp),ht⟩
    have j : m.e = 1 := by
      rcases m.he with j|j
      · have i := g.gap hq
        rw [j,hz hq,hz hq',max_eq_right q.le] at i
        linarith only [i,(h.nonneg hq.2.1.mem).1,(h.nonneg hq.2.2.mem).1,abs_nonneg c,q]
      exact j
    have y := P.row_n h hk s j (g.empty_T j hz hp) (hz hp) (hs hp hp)
    have z := Q.row_n h hk s j (g.empty_T j hz hq) (hz hq) (hs hq hp)
    have w := U.row_n h hk s j (g.empty_T j hz hq') (hz hq') (hs hq' hp)
    have k := sub_neg.mp he
    change f.F.n.loss (v.low a b) v.y + f.F.n.loss (v.low (-a) (-b)) v.y <
      f.F.n.loss (v.low c d) v.y + f.F.n.loss (v.low (-c) (-d)) v.y at k
    rw [f.F.n.loss_at (hz hq),f.F.n.loss_at (hz hq'),f.F.n.loss_at (hz hp),
      f.F.n.loss_at (hz (f.regular_neg hp))] at k
    exact Flat.narrower y z w (a := -f.F.n.d (v.low (-a) (-b)) v.y)
      (by linarith only [f.n_sum hp,f.n_sum hq]) e k r
  have pos {i j : ℝ} (t : f.Regular i j) : 0 < m.T (v.low i j) :=
    (h.nonneg t.2.1.mem).1.lt_of_ne (fun w => ht (f.t_center t.1 w.symm))
  have i := P.share_T Q h (pos hp) (hz hp) (pos hq) (hz hq)
  exact (Flat.shared e (.inl i) r).ge

end MaxFive.Twin.Vert.Frame
end
end

/- BorderJoin -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} (f : v.Frame) {a b c d l r : ℝ}

lemma edge_pos_front (h : m.ParEdge l r) (hk : v.k = 1) (ha : v.C.α = 1) (hd : v.d < 0)
    (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < a) (q : |c| < |d|) :
    v.PQPlus f.F a b c d := by
  have kp : 0 < v.k := by rw [hk]; exact zero_lt_one
  have p' := p.trans_le (le_abs_self a)
  have sh : ∀ {i j u w}, f.Regular i j → f.Regular u w →
      f.F.edgeA (v.low i j) v.y = f.F.edgeA (v.low u w) v.y :=
    fun {_i _j _u _w} i j => f.edge_slope h hk i j
  rcases m.v.sign with s|s
  · apply f.edge_t_sign h kp hd s hp hq p' q
    by_cases odd : ∃ i j, f.Small i j ∧ m.T (v.low i j) ≠ m.T (v.low (-i) (-j))
    · exact f.edge_t_odd h kp s hp hq p' q odd
    have ev : ∀ i j, f.Small i j → m.T (v.low i j) = m.T (v.low (-i) (-j)) :=
      fun i j sm => Classical.byContradiction (fun ne => odd ⟨i,j,sm,ne⟩)
    rcases f.edge_t_even h kp hd s hp hq p' q ev with ok|hz
    · exact ok
    have gn := (f.edge_t_gain h kp hd s hp hq p' q).1
    exact f.edge_flat_t h hk ha s sh hz hp hq p q
      ((show 0 < -2*v.d by linarith only [hd]).trans_le gn)
  have rp : 0 < f.F.parX r (v.low a b) v.y ∧ 0 < f.F.parX r (v.low (-a) (-b)) v.y :=
    ⟨f.edge_rpos h hk ha hd s hp p',
      f.edge_rpos h hk ha hd s (f.regular_neg hp) (by simpa only [abs_neg] using p')⟩
  apply f.edge_n_sign h kp hd s hp hq p' q rp
  by_cases odd : ∃ i j, f.Small i j ∧ m.N (v.low i j) ≠ m.N (v.low (-i) (-j))
  · exact f.edge_n_odd h kp s hp hq p' q rp odd
  have ev : ∀ i j, f.Small i j → m.N (v.low i j) = m.N (v.low (-i) (-j)) :=
    fun i j sm => Classical.byContradiction (fun ne => odd ⟨i,j,sm,ne⟩)
  have hz : ∀ {i j}, f.Regular i j → m.N (v.low i j) = 0 :=
    fun {_i _j} rg => f.edge_n_even h hk hd s hp hq p' q rp ev rg
  have gn := (f.edge_n_gain h kp hd s hp hq p' q rp).1
  exact f.edge_flat_n h hk ha s sh hz hp hq p q
    (gn.trans_lt (show 2*v.d < 0 by linarith only [hd]))

theorem edge_pos_inc (h : m.ParEdge l r) (hk : v.k = 1) (ha : v.C.α = 1) (hd : v.d < 0)
    (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < |a|) (q : |c| < |d|) :
    v.PQPlus f.F a b c d := by
  rcases lt_abs.mp p with t|t
  · exact f.edge_pos_front h hk ha hd hp hq t q
  have hx : |-b| < -a := by rw [abs_neg]; linarith only [t]
  have e := f.edge_pos_front h hk ha hd (f.regular_neg hp) hq hx q
  simpa only [PQPlus,diffSum,v.pairSum_neg] using e

end MaxFive.Twin.Vert.Frame
end
end

/- VertEdgeRay -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert

variable {m : Twin} (v : m.Vert) {l r a b : ℝ} {D : X → ℝ}

private lemma approach (z u : X) : Tendsto (fun t : ℝ => z + t • u) (𝓝[>] 0) (𝓝 z) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := z)).add (ht.smul_const u)

private lemma step_low (s a b : ℝ) :
    v.pt 0 0 (-1) + s • v.pt a b 0 = v.pt (s*a) (s*b) (-1) := by
  rw [v.pt_smul,v.pt_add,zero_add,zero_add,mul_zero,add_zero]

/-- Pass from a one-sided equality near a point of the hyperplane to the
directional increment of the common shallow germ at the pole. -/
theorem edge_transfer (h : m.ParEdge l r) (hd : Jet m.edgeS (v.pt 0 0 (-1)) D)
    {p : ℝ} {s : ℝ} (hs : 0 < s)
    (hl : ∀ᶠ u in 𝓝 (s • v.pt a b 0), m.edgeS (v.pt 0 0 (-1) + u) =
      m.edgeS (v.pt 0 0 (-1)) + D u)
    (hg : 0 < m.u.g (v.pt (s*a) (s*b) (-1)))
    (he : peakJet (v.pt (s*a) (s*b) (-1)) (-v.y) = p) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D (v.pt a b 0 + t • (-v.y)) = D (v.pt a b 0) + t*p := by
  let z := v.pt (s*a) (s*b) (-1)
  let w := s • (-v.y)
  have hD := m.shEdgeS.of_jet hd
  have h₀ := hl.self_of_nhds
  rw [v.step_low,hD.hom hs.le] at h₀
  have e₀ : peak5 z = m.edgeS z := by
    change peak5 (v.pt (s*a) (s*b) (-1)) =
      m.Ap (v.pt (s*a) (s*b) (-1)) + m.u.g (v.pt (s*a) (s*b) (-1))
    rw [v.face.peak_on (v.pt_mem _ _ _),rel_of_nonneg hg.le]
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0,
      peak5 (z + t • w) = peak5 z + t * (s*p) := by
    have e := Jet.full_peak z w
    rw [show peakJet z w = s*p from (peakJet_hom z (-v.y) hs.le).trans (congrArg (s*·) he)] at e
    exact e
  have hc := ((m.u.sh.cont.tendsto z).comp (approach z w)).eventually_const_lt hg
  filter_upwards [(approach (s • v.pt a b 0) w).eventually hl,hm,hc,
    eventually_mem_nhdsWithin] with t ht em eg pos
  change 0 < t at pos
  have hw : m.v.b (z + t • w) < 0 := by
    have hz : m.v.b z = 0 := v.pt_mem _ _ _
    rw [map_add,hz,zero_add,map_smul,smul_eq_mul]
    apply mul_neg_of_pos_of_neg pos
    rw [show w = s • (-v.y) from rfl,map_smul,smul_eq_mul,map_neg,v.y_b]
    exact mul_neg_of_pos_of_neg hs (by norm_num)
  rw [h.peak_neg hw (show 0 < m.u.g (z + t • w) from eg).le,e₀] at em
  rw [← add_assoc,v.step_low,show t • w = s • (t • (-v.y)) from smul_comm _ _ _,
    ← smul_add,hD.hom hs.le] at ht
  change m.edgeS (z + t • w) = _ at em
  apply mul_left_cancel₀ hs.ne'
  unfold z w at em
  rw [smul_comm t s] at em
  linarith only [h₀,ht,em]

theorem edge_ray (h : m.ParEdge l r) (hd : Jet m.edgeS (v.pt 0 0 (-1)) D)
    (hn : v.k < 0) (hs : v.k < -1 ∨ v.C.α < 1) (hne : |a| ≠ |b|) {p : ℝ}
    (he : ∀ s : ℝ, 0 < s → peakJet (v.pt (s*a) (s*b) (-1)) (-v.y) = p) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D (v.pt a b 0 + t • (-v.y)) = D (v.pt a b 0) + t*p := by
  have ht : Tendsto (fun s : ℝ => s • v.pt a b 0) (𝓝[>] 0) (𝓝 (0:X)) := by
    simpa using approach 0 (v.pt a b 0)
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, max |s*a| |s*b| < 1 := by
    have hc : Continuous (fun s : ℝ => max |s*a| |s*b|) :=
      (continuous_id.mul continuous_const).abs.max (continuous_id.mul continuous_const).abs
    exact (hc.continuousAt.eventually_lt_const
      (show max |0*a| |0*b| < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := eventually_mem_nhdsWithin
  obtain ⟨s,hp',hl,hx⟩ := (hp.and ((ht.eventually
    (eventually_eventually_nhds.mpr (m.shEdgeS.jet_local_zero hd))).and hsmall)).exists
  refine v.edge_transfer h hd hp' hl (v.g_lo_pos hn hx ?_ ?_) (he s hp')
  · rw [abs_mul,abs_mul,abs_of_pos hp']
    exact fun e => hne (mul_left_cancel₀ hp'.ne' e)
  exact hs.imp_right Or.inl

end MaxFive.Twin.Vert
end
end

/- VertEdgeNeg -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert

variable {m : Twin} (v : m.Vert) {l r a b : ℝ} {D : X → ℝ}

/-- The sum of two increments in the same direction at opposite points is a
symmetric increment plus the value of the odd part on that direction. -/
lemma kink_pair (hD : Shallow D) {x u : X} {t p : ℝ}
    (hp : D (x + t • u) = D x + t*p)
    (hm : D (-x + t • u) = D (-x) + t*p) :
    Four.kink D x u t = t*(2*p-hD.oddForm u) := by
  have h := hD.oddForm_apply (x + (-t) • u)
  rw [map_add,map_smul,smul_eq_mul,hD.oddForm_apply,neg_add,neg_smul,neg_neg] at h
  rw [Four.kink,neg_smul]
  linarith only [hp,hm,h]

theorem edge_neg_gap (h : m.ParEdge l r) (hn : v.k < 0)
    (hs : v.k < -1 ∨ v.C.α < 1) : False := by
  obtain ⟨D,hd,hD⟩ := m.shEdgeS.jet (v.pt 0 0 (-1))
  have step (a b p : ℝ) (hne : |a| ≠ |b|)
      (he : ∀ s : ℝ, 0 < s → peakJet (v.pt (s*a) (s*b) (-1)) (-v.y) = p)
      (he' : ∀ s : ℝ, 0 < s → peakJet (v.pt (s*(-a)) (s*(-b)) (-1)) (-v.y) = p) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, Four.kink D (v.pt a b 0) (-v.y) t =
        t*(2*p-hD.oddForm (-v.y)) := by
    have hn' : |-a| ≠ |-b| := by simpa only [abs_neg] using hne
    filter_upwards [v.edge_ray h hd hn hs hne he,v.edge_ray h hd hn hs hn' he'] with t q e
    apply kink_pair hD q
    rw [v.pt_neg,neg_zero]
    exact e
  have hp : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := eventually_mem_nhdsWithin
  have hc := (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hh := Four.kink_exchange hD (v.pt 1 0 0) (v.pt 0 1 0) (-v.y)
  obtain ⟨c,hc₀,hc₁,hk⟩ := (hp.and (hc.and hh)).exists
  simp only [v.pt_smul,v.pt_add,mul_one,mul_zero,add_zero,zero_add] at hk
  have hn' : |c| < |(1:ℝ)| := by rw [abs_of_pos hc₀,abs_one];exact hc₁
  have hP := step 1 c (-v.d) hn'.ne' (by
      intro s e
      apply v.peak_P_neg
      rw [abs_mul,abs_mul,abs_of_pos e]
      exact mul_lt_mul_of_pos_left hn' e) (by
      intro s e
      apply v.peak_P_neg
      rw [abs_mul,abs_mul,abs_neg,abs_neg,abs_of_pos e]
      exact mul_lt_mul_of_pos_left hn' e)
  have hQ := step c 1 0 hn'.ne (by
      intro s e
      apply v.peak_Q_neg
      rw [abs_mul,abs_mul,abs_of_pos e]
      exact mul_lt_mul_of_pos_left hn' e) (by
      intro s e
      apply v.peak_Q_neg
      rw [abs_mul,abs_mul,abs_neg,abs_neg,abs_of_pos e]
      exact mul_lt_mul_of_pos_left hn' e)
  obtain ⟨t,ht,e,p,q⟩ := (hp.and (hk.and (hP.and hQ))).exists
  rw [p,q] at e
  exact v.d_ne (by linarith only [mul_left_cancel₀ ht.ne' e])

theorem edge_neg_dup (h : m.ParEdge l r) (hn : v.k < 0) : v.k = -1 ∧ v.C.α = 1 := by
  have hk := v.k_bound
  rw [abs_of_neg hn] at hk
  exact ⟨le_antisymm (by linarith only [hk])
    (le_of_not_gt (fun e => v.edge_neg_gap h hn (.inl e))),
    le_antisymm v.C.alpha_le_one (le_of_not_gt (fun e => v.edge_neg_gap h hn (.inr e)))⟩

end MaxFive.Twin.Vert
end
end

/- VertEdgeDup -/
section
noncomputable section
namespace MaxFive.Twin.Vert

variable {m : Twin} (v : m.Vert) {l r : ℝ}

theorem edge_pos_dup (h : m.ParEdge l r) (hp : 0 < v.k) : v.k = 1 ∧ v.C.α = 1 := by
  have e := v.nondup h.toParBase h.lo h.hi h.lo.ne' (v.edge_zero h hp) hp
  exact ⟨le_antisymm (le_of_not_gt (fun q => e (.inl q))) (v.one_le_k hp),
    le_antisymm v.C.alpha_le_one (le_of_not_gt (fun q => e (.inr q)))⟩

theorem edge_dup (h : m.ParEdge l r) : (v.k = 1 ∨ v.k = -1) ∧ v.C.α = 1 := by
  rcases lt_or_gt_of_ne v.k_ne with hn|hp
  · obtain ⟨q,w⟩ := v.edge_neg_dup h hn
    exact ⟨.inr q,w⟩
  obtain ⟨q,w⟩ := v.edge_pos_dup h hp
  exact ⟨.inl q,w⟩

end MaxFive.Twin.Vert
end
end

/- ParVertIncEdgeOne -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Inc

variable {m : Twin} {v : m.Vert} {f : v.Frame} {a b c d : ℝ}
variable {g : X → ℝ} {p : Profile m.W g}

lemma clipped_order {x y u w : ℝ} (e : x+y=u+w)
    (h : max (rel x) (rel y) ≤ max (rel u) (rel w)) :
    rel (x-1) + rel (y-1) ≤ rel (u-1) + rel (w-1) := by
  rcases le_total (max x y) 0 with l|l
  · rw [rel_of_nonpos (by linarith only [l,le_max_left x y] : x-1 ≤ 0),
      rel_of_nonpos (by linarith only [l,le_max_right x y] : y-1 ≤ 0),zero_add]
    exact add_nonneg (rel_nonneg _) (rel_nonneg _)
  by_cases r : max x y = 0
  · rw [rel_of_nonpos (by linarith only [r,le_max_left x y] : x-1 ≤ 0),
      rel_of_nonpos (by linarith only [r,le_max_right x y] : y-1 ≤ 0),zero_add]
    exact add_nonneg (rel_nonneg _) (rel_nonneg _)
  apply rel_compare e _ 1
  have s := (max_le_max (le_rel x) (le_rel y)).trans h
  have n : ¬ max x y ≤ 0 := (l.lt_of_ne (Ne.symm r)).not_ge
  rcases (le_max_iff.mp s) with h|h
  · exact ((le_max_iff.mp h).resolve_left n).trans (le_max_left _ _)
  · exact ((le_max_iff.mp h).resolve_left n).trans (le_max_right _ _)

namespace Carrier
variable (C : Carrier f p)
include C

lemma edge_mono (hx : f.Regular a b) (hy : f.Regular c d)
    (x : g (v.low a b) = 0) (y : g (v.low c d) = 0)
    (u : g (-(v.low a b))=0) (w : g (-(v.low c d))=0)
    (off : ∀ {i j}, f.Regular i j → p.loss (-(v.low i j)) (-v.y) = 0)
    (h : p.loss (v.low c d) (-v.y) < p.loss (v.low a b) (-v.y)) :
    revCost p v.y (v.low c d) ≤ revCost p v.y (v.low a b) := by
  rw [p.loss_at y,p.loss_at x] at h
  have t : -p.d (v.low c d) (-v.y) < -p.d (v.low a b) (-v.y) :=
    lt_of_not_ge fun bad => h.not_ge (max_le_max le_rfl bad)
  have i := p.d_cross (C.gen hx.2.1.neg) v.y
  have j := p.d_cross (C.gen hy.2.1.neg) v.y
  rw [neg_neg] at i j
  rw [revCost,revCost,off hx,off hy,p.loss_at w,p.loss_at u,add_zero,add_zero]
  exact max_le_max le_rfl (by linarith only [i,j,t])

lemma edge_even (hp : f.Regular a b) (hq : f.Regular c d)
    (e : v.pairSum (fun z => p.loss z (-v.y)) c d <
      v.pairSum (fun z => p.loss z (-v.y)) a b)
    (off : ∀ {i j}, f.Regular i j → p.loss (-(v.low i j)) (-v.y) = 0)
    (q : g (v.low c d)=0) (q' : g (-(v.low c d))=0)
    (pos : 0 < g (-(v.low a b)) ∨ 0 < g (-(v.low (-a) (-b)))) :
    revCost p v.y (v.low c d) ≤
      max (revCost p v.y (v.low a b)) (revCost p v.y (v.low (-a) (-b))) := by
  have sym : ∀ {x : X}, x ∈ m.W → g x = g (-x) :=
    fun hx => C.even_of_zero hq.2.1 q q' hx
  have z := C.hit hp hq e
  change p.loss (v.low c d) (-v.y) + p.loss (v.low (-c) (-d)) (-v.y) <
    p.loss (v.low a b) (-v.y) + p.loss (v.low (-a) (-b)) (-v.y) at e
  have l := (C.both hq).2
  rcases pos with m₁|m₂
  · have k := m₁.trans_eq (sym hp.2.1.mem).symm
    have x := z.resolve_left k.ne'
    rw [p.loss_zero k] at e
    exact (C.edge_mono (f.regular_neg hp) hq x q ((sym hp.2.2.mem).symm.trans x) q'
      (fun i => off i) (by linarith only [e,l])).trans (le_max_right _ _)
  · have k := m₂.trans_eq (sym hp.2.2.mem).symm
    have x := z.resolve_right k.ne'
    rw [p.loss_zero k] at e
    exact (C.edge_mono hp hq x q ((sym hp.2.1.mem).symm.trans x) q'
      (fun i => off i) (by linarith only [e,l])).trans (le_max_left _ _)

lemma edge_active (hp : f.Regular a b) (hq : f.Regular c d)
    (q' : g (-(v.low c d))=0)
    (pos : 0 < g (-(v.low a b)) ∨ 0 < g (-(v.low (-a) (-b)))) :
    0 < g (v.low a b) ∨ 0 < g (v.low (-a) (-b)) := by
  have z := C.germ.rev_center hq.1 q'
  have t := v.even_pair C.sh a b
  have l := C.pos (v.low_mem 0 0)
  have p₁ := C.pos hp.2.1.neg.mem
  have p₂ := C.pos hp.2.2.neg.mem
  by_contra! bad
  rcases pos with h|h <;> linarith only [t,z,h,l,p₁,p₂,bad.1,bad.2]

end Carrier
end MaxFive.Twin.Vert.Inc
end
end

/- ParVertIncEdgeCompare -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Inc.Carrier

variable {m : Twin} {v : m.Vert} {f : v.Frame} {a b c d : ℝ}
variable {g : X → ℝ} {p : Profile m.W g} (C : Carrier f p)
include C

lemma edge_cap (hp : f.Regular a b) (hq : f.Regular c d)
    (e : v.pairSum (fun z => p.loss z (-v.y)) c d <
      v.pairSum (fun z => p.loss z (-v.y)) a b)
    (off : ∀ {i j}, f.Regular i j → p.loss (-(v.low i j)) (-v.y) = 0)
    (h k : ℝ)
    (rule : ∀ {i j}, f.Regular i j → rel (f.raw h (v.low i j)) = k + revCost p v.y (v.low i j))
    (pos : 0 < g (-(v.low a b)) ∨ 0 < g (-(v.low (-a) (-b))))
    (ord : 0 < g (v.low c d) →
      (0 < g (v.low a b) → f.raw h (v.low c d) ≤ f.raw h (v.low a b)) ∧
      (0 < g (v.low (-a) (-b)) → f.raw h (v.low c d) ≤ f.raw h (v.low (-a) (-b)))) :
    revCost p v.y (v.low c d) ≤
      max (revCost p v.y (v.low a b)) (revCost p v.y (v.low (-a) (-b))) := by
  rcases (C.pos hq.2.1.neg.mem).eq_or_lt with q'|q'
  · rcases (C.pos hq.2.1.mem).eq_or_lt with q|q
    · exact C.edge_even hp hq e (fun z => off z) q.symm q'.symm pos
    rcases C.edge_active hp hq q'.symm pos with i|i
    · have w : rel (f.raw h (v.low c d)) ≤ rel (f.raw h (v.low a b)) :=
        max_le_max le_rfl ((ord q).1 i)
      rw [rule hq,rule hp] at w
      exact (le_of_add_le_add_left w).trans (le_max_left _ _)
    · have w : rel (f.raw h (v.low c d)) ≤ rel (f.raw h (v.low (-a) (-b))) :=
        max_le_max le_rfl ((ord q).2 i)
      rw [rule hq,rule (f.regular_neg hp)] at w
      exact (le_of_add_le_add_left w).trans (le_max_right _ _)
  · rw [revCost,p.loss_zero q',p.loss_zero q',zero_add]
    exact (C.rev_nonneg hp.2.1.mem).trans (le_max_left _ _)

lemma edge_compare (hp : f.Regular a b) (hq : f.Regular c d)
    (e : v.pairSum (fun z => p.loss z (-v.y)) c d <
      v.pairSum (fun z => p.loss z (-v.y)) a b)
    (off : ∀ {i j}, f.Regular i j → p.loss (-(v.low i j)) (-v.y) = 0)
    (h k : ℝ)
    (rule : ∀ {i j}, f.Regular i j → rel (f.raw h (v.low i j)) = k + revCost p v.y (v.low i j))
    (ord : ∀ {i j x y}, f.Regular i j → f.Regular x y →
      |i|=|a| → |j|=|b| → |x|=|c| → |y|=|d| →
      0 < g (v.low i j) → 0 < g (v.low x y) → f.raw h (v.low x y) ≤ f.raw h (v.low i j)) :
    v.pairSum (f.transfer h) c d ≤ v.pairSum (f.transfer h) a b := by
  have w : max (revCost p v.y (v.low c d)) (revCost p v.y (v.low (-c) (-d))) ≤
      max (revCost p v.y (v.low a b)) (revCost p v.y (v.low (-a) (-b))) := by
    by_cases z : g (-(v.low a b))=0 ∧ g (-(v.low (-a) (-b)))=0
    · exact C.closed hp hq e z.1 z.2
    have pos : 0 < g (-(v.low a b)) ∨ 0 < g (-(v.low (-a) (-b))) := by
      rcases (C.pos hp.2.1.neg.mem).eq_or_lt with t|t
      · exact .inr ((C.pos hp.2.2.neg.mem).lt_of_ne (fun r => z ⟨t.symm,r.symm⟩))
      exact .inl t
    apply max_le
    · apply C.edge_cap hp hq e (fun z => off z) h k (fun z => rule z) pos
      intro t
      exact ⟨fun i => ord hp hq rfl rfl rfl rfl i t,
        fun i => ord (f.regular_neg hp) hq (abs_neg _) (abs_neg _) rfl rfl i t⟩
    · apply C.edge_cap hp (f.regular_neg hq) (by rw [v.pairSum_neg];exact e)
        (fun z => off z) h k (fun z => rule z) pos
      intro t
      exact ⟨fun i => ord hp (f.regular_neg hq) rfl rfl (abs_neg _) (abs_neg _) i t,
        fun i => ord (f.regular_neg hp) (f.regular_neg hq)
          (abs_neg _) (abs_neg _) (abs_neg _) (abs_neg _) i t⟩
  apply clipped_order (f.raw_pair h hq hp)
  rw [rule hq,rule (f.regular_neg hq),rule hp,rule (f.regular_neg hp),
    max_add_add_left,max_add_add_left]
  exact add_le_add_right w k

end MaxFive.Twin.Vert.Inc.Carrier
end
end

/- ParVertIncEdge -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {a b c d l r : ℝ} (f : v.Frame)

lemma edge_t_order (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s=1)
    (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < |a|) (q : |c| < |d|)
    (pt : 0 < m.T (v.low a b)) (qt : 0 < m.T (v.low c d)) :
    f.raw 0 (v.low c d) ≤ f.raw 0 (v.low a b) := by
  have s₁ := f.edge_t_p h hk s hp p pt
  have s₂ := f.edge_t_q h hk s hq q qt
  unfold raw
  linarith only [s₁,s₂,le_rel (f.F.v.d (v.low a b) v.y),
    f.F.v.d_pair hp.2.1.v v.y,f.F.v.d_pair hq.2.1.v v.y]

lemma edge_n_order (h : m.ParEdge l r) (hk : 0 < v.k) (s : m.v.s= -1)
    (hp : f.Regular a b) (hq : f.Regular c d) (p : |b| < |a|) (q : |c| < |d|)
    (pn : 0 < m.N (v.low a b)) (qn : 0 < m.N (v.low c d)) :
    f.raw (m.v.delta v.y) (v.low a b) ≤ f.raw (m.v.delta v.y) (v.low c d) := by
  have s₁ := f.edge_n_p h hk s hp p pn
  have s₂ := f.edge_n_q h hk s hq q qn
  have z : 2*f.F.parK v.y ≤ f.F.v.d (v.low a b) v.y-m.v.delta v.y :=
    (le_max_iff.mp s₁).resolve_left s₂.2.not_ge
  unfold raw
  linarith only [z,s₂.1,f.F.v.d_pair hp.2.1.v v.y,f.F.v.d_pair hq.2.1.v v.y]

theorem inc_edge_bound (h : m.ParEdge l r) (hk : 0 < v.k) (hd : 0 < v.d)
    {a b c d : ℝ} (hp : f.Regular a b) (hq : f.Regular c d)
    (p : |b| < |a|) (q : |c| < |d|) : v.PQBound f.F a b c d := by
  rcases m.v.sign with s|s
  · apply f.finish_t h.toParBase (v.edge_zero h hk) hk hd hp hq p q s
      (fun g => f.edge_t_off h hk s g)
    intro e
    apply (Inc.Carrier.T f h.toParBase).edge_compare hp hq e
      (fun k => (f.edge_rev_off h hk k).1) 0 (-2*(f.F.parK v.y+f.F.u.K v.y))
      (fun k => f.rev_t h.toParBase hk s k (v.edge_rev_zero h (f.reg_lt k))
        (f.edge_t_off h hk s k.2.1.neg))
    intro i j x y hi hj ai bj cx dy pi pj
    exact f.edge_t_order h hk s hi hj (by rw [ai,bj];exact p) (by rw [cx,dy];exact q) pi pj
  · apply f.finish_n h.toParBase (v.edge_zero h hk) hk hd hp hq p q s
      (fun g => f.edge_n_off h hk s g)
    intro e
    apply (Inc.Carrier.N f h.toParBase).edge_compare hq hp e
      (fun k => (f.edge_rev_off h hk k).2) (m.v.delta v.y) (2*(f.F.parK v.y+f.F.u.K v.y))
      (fun k => f.rev_n h.toParBase hk s k (v.edge_rev_zero h (f.reg_lt k))
        (f.edge_n_off h hk s k.2.1.neg))
    intro i j x y hi hj ci dj ax by' qi qj
    exact f.edge_n_order h hk s hj hi (by rw [ax,by'];exact p) (by rw [ci,dj];exact q) qj qi

theorem inc_edge (h : m.ParEdge l r) (hk : 0 < v.k) (hd : 0 < v.d)
    {a b c d : ℝ} (hp : f.Regular a b) (hq : f.Regular c d)
    (p : |b| < |a|) (q : |c| < |d|) : v.PQ f.F a b c d :=
  (f.inc_edge_bound h hk hd hp hq p q).sign hd

end MaxFive.Twin.Vert.Frame
end
end

/- ParSliceDryOrder -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Dry

def pulse (k x : ℝ) := rel (-x) + rel (x-2*k)

private theorem lip (k : ℝ) {a b : ℝ} (h : a ≤ b) :
    pulse k a - pulse k b ≤ b-a := by
  have u := rel_sub_le_rel_sub (-a) (-b)
  have v := rel_sub_le_rel_sub (a-2*k) (b-2*k)
  rw [rel_of_nonneg (show 0 ≤ -a - -b by linarith only [h])] at u
  rw [rel_of_nonpos (show a-2*k-(b-2*k) ≤ 0 by linarith only [h])] at v
  unfold pulse
  linarith only [u,v]

theorem align {x y u v s e n t g h : ℝ} (se : s = 1 ∨ s = -1) (ee : e = 0 ∨ e = 1)
    (base : x-y-(u-v) = e*s*(g-h))
    (p : s = 1 → pulse t y - pulse t v = g-h)
    (q : s = -1 → pulse n x - pulse n u = g-h) (hx : x < u) : y ≤ v := by
  by_contra! hy
  rcases ee with rfl|rfl
  · linarith only [base,hx,hy]
  rcases se with a|a
  · specialize p a
    rw [a] at base
    linarith only [base,hx,p,lip t hy.le]
  · specialize q a
    rw [a] at base
    linarith only [base,hy,q,lip n hx.le]

private theorem inside {a b c d k : ℝ} (h : a+b = c+d)
    (l : rel (a-k) + rel (b-k) < rel (c-k) + rel (d-k)) :
    (c < a ∧ c < b ∧ a < d ∧ b < d) ∨ (d < a ∧ d < b ∧ a < c ∧ b < c) := by
  rcases le_total c k with hc|hc <;> rcases le_total d k with hd|hd
  · rw [rel_of_nonpos (sub_nonpos.mpr hc),rel_of_nonpos (sub_nonpos.mpr hd)] at l
    linarith only [l,rel_nonneg (a-k),rel_nonneg (b-k)]
  · rw [rel_of_nonpos (sub_nonpos.mpr hc),rel_of_nonneg (sub_nonneg.mpr hd)] at l
    left
    refine ⟨?_,?_,?_,?_⟩ <;>
      linarith only [l,h,le_rel (a-k),le_rel (b-k),rel_nonneg (a-k),rel_nonneg (b-k)]
  · rw [rel_of_nonneg (sub_nonneg.mpr hc),rel_of_nonpos (sub_nonpos.mpr hd)] at l
    right
    refine ⟨?_,?_,?_,?_⟩ <;>
      linarith only [l,h,le_rel (a-k),le_rel (b-k),rel_nonneg (a-k),rel_nonneg (b-k)]
  · rw [rel_of_nonneg (sub_nonneg.mpr hc),rel_of_nonneg (sub_nonneg.mpr hd)] at l
    linarith only [l,h,le_rel (a-k),le_rel (b-k)]

theorem incompatible {x x' y y' u u' v v' a b : ℝ}
    (hu : x+x' = u+u') (hv : y+y' = v+v')
    (hx : rel (x-a) + rel (x'-a) < rel (u-a) + rel (u'-a))
    (hy : rel (v-b) + rel (v'-b) < rel (y-b) + rel (y'-b))
    (h₁ : x < u → y ≤ v) (h₂ : u < x → v ≤ y)
    (h₃ : x < u' → y ≤ v') (h₄ : u' < x → v' ≤ y) : False := by
  rcases inside hu hx with ⟨i,_,j,_⟩|⟨i,_,j,_⟩
  · rcases inside hv.symm hy with ⟨k,_,_,_⟩|⟨_,_,_,k⟩
    · exact k.not_ge (h₂ i)
    · exact k.not_ge (h₃ j)
  · rcases inside hv.symm hy with ⟨_,k,_,_⟩|⟨_,_,k,_⟩
    · exact k.not_ge (h₄ i)
    · exact k.not_ge (h₁ j)

end MaxFive.Twin.Vert.Dry
end
end


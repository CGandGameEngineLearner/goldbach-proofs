import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part09SliceForms
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part10RectNegativeSamples
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part23EqualSingleDupRidge
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part24VertRigid
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part25ParInteriorGap
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part26ParDupCases
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part27ParInterior

/- ParZeroVertBase -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {f : v.Frame} {a b c d t r : ℝ}

structure StaticEnd (f : v.Frame) (t r : ℝ) : Prop where
  h : m.ParRange 0 t r
  hk : v.k = 1
  hd : 0 < v.d
  inc_bound : ∀ {a b c d : ℝ}, f.Regular a b → f.Regular c d → |b| < |a| → |c| < |d| →
    v.PQBound f.F a b c d

namespace StaticEnd
variable (g : StaticEnd f t r)
include g

lemma kp : 0 < v.k := by rw [g.hk]; exact zero_lt_one

lemma inc (p : f.Regular a b) (q : f.Regular c d) (u : |b| < |a|) (w : |c| < |d|) :
    v.PQ f.F a b c d := (g.inc_bound p q u w).sign g.hd

lemma implies_end (high : ∀ {a b : ℝ}, f.Regular a b → f.F.v.K v.y = t-r/2 →
    0 < f.F.total (-(v.low a b)) v.y ∨ 0 < f.F.total (-(v.low a b)) (-v.y)) :
    EndData f 0 t r :=
  ⟨g.h.toParBase,g.h.lo,g.h.hi,g.h.zero,g.hk,fun p q => g.inc p q,high⟩

lemma high_bit (h : f.Regular a b) : f.F.AtBit (-(v.low a b)) 1 :=
  ⟨h.2.1.neg,Or.inr ⟨rfl,v.g_rev_pos g.kp (f.reg_lt h)⟩,g.h.zero _ h.2.1.neg.mem⟩

lemma low_bit (h : f.Regular a b) (e : |b| < a ∨ |a| < |b|) :
    f.F.AtBit (v.low a b) 0 := by
  refine ⟨h.2.1, Or.inl ⟨rfl,?_⟩, g.h.zero _ h.2.1.mem⟩
  rcases e with p | q
  · exact v.g_lo_neg g.kp (f.reg_lt h) (p.trans_le (le_abs_self a)).ne'
      (Or.inr (Or.inr (Or.inl ((abs_nonneg b).trans p.le))))
  · exact v.g_lo_neg g.kp (f.reg_lt h) q.ne (Or.inr (Or.inr (Or.inr q)))

lemma low_nonneg (a b : ℝ) : 0 ≤ m.T (v.low a b) ∧ 0 ≤ m.N (v.low a b) :=
  g.h.nonneg (v.low_mem a b)

lemma high_nonneg (a b : ℝ) : 0 ≤ m.T (-v.low a b) ∧ 0 ≤ m.N (-v.low a b) :=
  g.h.nonneg (m.W.neg_mem (v.low_mem a b))

lemma losses (h : f.Regular a b) (k : f.Regular c d) (hp : |b| < |a|) (hq : |c| < |d|) :
    f.p c d + f.p (-c) (-d) < f.p a b + f.p (-a) (-b) ∧
    f.q a b + f.q (-a) (-b) < f.q c d + f.q (-c) (-d) :=
  ⟨sub_pos.mp (g.inc h k hp hq).1,sub_neg.mp (g.inc h k hp hq).2⟩

lemma paired_T (h : f.Regular a b) (p : |b| < |a|) :
    m.T (v.low a b) = 0 ∨ m.T (v.low (-a) (-b)) = 0 := by
  obtain ⟨c,d,k,q⟩ := f.sample_Q
  have l := (g.losses h k p q).1
  by_contra! e
  have t₁ := (g.low_nonneg a b).1.lt_of_ne e.1.symm
  have t₂ := (g.low_nonneg (-a) (-b)).1.lt_of_ne e.2.symm
  have p₁ : 0 ≤ f.p c d := f.F.t.loss_nonneg (g.low_nonneg c d).1 _
  have p₂ : 0 ≤ f.p (-c) (-d) := f.F.t.loss_nonneg (g.low_nonneg (-c) (-d)).1 _
  unfold Frame.p at l
  rw [f.F.t.loss_zero t₁,f.F.t.loss_zero t₂] at l
  exact (not_lt_of_ge (show (0:ℝ)+0 ≤ f.p c d + f.p (-c) (-d) from add_le_add p₁ p₂)) l

lemma paired_N (h : f.Regular c d) (q : |c| < |d|) :
    m.N (v.low c d) = 0 ∨ m.N (v.low (-c) (-d)) = 0 := by
  obtain ⟨a,b,k,p⟩ := f.sample_P
  have l := (g.losses k h (p.trans_le (le_abs_self a)) q).2
  by_contra! e
  have n₁ := (g.low_nonneg c d).2.lt_of_ne e.1.symm
  have n₂ := (g.low_nonneg (-c) (-d)).2.lt_of_ne e.2.symm
  have q₁ : 0 ≤ f.q a b := f.F.n.loss_nonneg (g.low_nonneg a b).2 _
  have q₂ : 0 ≤ f.q (-a) (-b) := f.F.n.loss_nonneg (g.low_nonneg (-a) (-b)).2 _
  unfold Frame.q at l
  rw [f.F.n.loss_zero n₁,f.F.n.loss_zero n₂] at l
  exact (not_lt_of_ge (show (0:ℝ)+0 ≤ f.q a b + f.q (-a) (-b) from add_le_add q₁ q₂)) l

lemma center : m.N (v.low 0 0) = 0 ∧ m.T (v.low 0 0) = 0 := by
  obtain ⟨a,b,p,hp⟩ := f.sample_P
  obtain ⟨c,d,q,hq⟩ := f.sample_Q
  exact ⟨(g.paired_N q hq).elim (f.n_center q.1) (f.n_center (f.small_neg q.1)),
    (g.paired_T p (hp.trans_le (le_abs_self a))).elim
      (f.t_center p.1) (f.t_center (f.small_neg p.1))⟩

lemma carrier {x : X} (h : x ∈ m.W) :
    m.N x - m.T x = m.Ap x - m.α x + m.e * m.u.g x := by
  rw [Twin.Ap,g.h.sign,g.h.zero _ h]
  ring

lemma alpha_center : m.α (v.low 0 0) = 0 := by
  have h := g.carrier (v.low_mem 0 0)
  rw [g.center.1,g.center.2,low,v.ap_pt g.kp,v.pt_minus,v.g_neg_Z g.kp,g.hk] at h
  rw [v.low_zero,map_neg]
  norm_num at h
  linarith only [h]

lemma alpha_low (a b : ℝ) : m.α (v.low a b) = m.α (v.tan a b) := by
  rw [v.low_lin,map_add,g.alpha_center,zero_add]

lemma lower (h : f.Small a b) :
    m.N (v.low a b) - m.T (v.low a b) =
      (1-m.e)*max |a| |b| + offset m (v.tan a b) := by
  rw [g.carrier (v.low_mem a b),g.alpha_low,offset,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,tan,v.pt_b,low,v.ap_pt g.kp,
    v.g_lo g.kp (f.small_lt h),g.hk]
  ring

lemma upper (h : f.Small a b) :
    m.N (-(v.low a b)) - m.T (-(v.low a b)) =
      (1-m.e)*max |a| |b| + m.α (v.tan a b) + m.e := by
  have e : m.Ap (-(v.low a b)) = max |a| |b| := by
    rw [low,v.pt_neg,v.ap_pt g.kp,abs_neg,abs_neg]
  rw [g.carrier (m.W.neg_mem (v.low_mem a b)),e,map_neg,g.alpha_low,low,
    v.g_rev g.kp (f.small_lt h)]
  ring

lemma high_N (he : m.e = 1) (s : f.Small a b) : 0 < m.N (-(v.low a b)) := by
  apply lt_of_le_of_ne (g.high_nonneg a b).2
  intro e
  have h := g.upper f.small_zero
  rw [he,v.tan_zero,map_zero,f.n_rev_center s e.symm] at h
  linarith only [h,(g.high_nonneg 0 0).1]

lemma opposite (he : m.e = 0) (s : f.Small a b) :
    m.N (-(v.low a b)) - m.T (-(v.low a b)) =
      m.N (v.low (-a) (-b)) - m.T (v.low (-a) (-b)) := by
  rw [g.upper s,g.lower (f.small_neg s),he,offset,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,he,← v.tan_neg,map_neg,map_neg,abs_neg,abs_neg]
  ring

lemma not_all {x : X} (w : x ∈ m.W) (hn : 0 < m.N x) (ht : 0 < m.T x)
    (hn' : 0 < m.N (-x)) (ht' : 0 < m.T (-x)) : False := by
  have op : {z : X | 0 < m.N z ∧ 0 < m.T z ∧ 0 < m.N (-z) ∧ 0 < m.T (-z)} ∈ 𝓝[↑m.W] x :=
    mem_nhdsWithin_of_mem_nhds ((m.shN.cont.continuousAt.eventually_const_lt hn).and
      ((m.shT.cont.continuousAt.eventually_const_lt ht).and
        (((m.shN.cont.comp continuous_neg).continuousAt.eventually_const_lt hn').and
          ((m.shT.cont.comp continuous_neg).continuousAt.eventually_const_lt ht'))))
  obtain ⟨z,⟨a,b,c,d⟩,k,_⟩ := f.F.exists_good ∅ w op
  have u := (f.F.par_report0 g.h k v.y_b).dry
    (by rw [Field.total,f.F.t.loss_zero b,f.F.n.loss_zero a,zero_add])
    (by rw [Field.total,f.F.t.loss_zero b,f.F.n.loss_zero a,zero_add])
  have v' := (f.F.par_report0 g.h k.neg v.y_b).dry
    (by rw [Field.total,f.F.t.loss_zero d,f.F.n.loss_zero c,zero_add])
    (by rw [Field.total,f.F.t.loss_zero d,f.F.n.loss_zero c,zero_add])
  linarith only [u.2,v'.2,f.F.v.Q_neg k.v v.y]

end StaticEnd
end MaxFive.Twin.Vert.Frame
end
end

/- ParZeroVertical -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin
open Static Rect
variable {m : Twin} {z : X} {L : Static.Map} {f : X → ℝ} {t r c : ℝ}

private theorem on_plane (hz : z ∈ m.W) (hL : ∀ y, m.v.b (L y) = c*y.2.2)
    (u v a : ℝ) : z + a • L (u,v,0) ∈ m.W := by
  rw [LinearMap.mem_ker,map_add,map_smul,hL,LinearMap.mem_ker.mp hz]
  simp

private theorem zero_plane (e : View z L f) (hz : z ∈ m.W)
    (hL : ∀ y, m.v.b (L y) = c*y.2.2) (hf : ∀ x ∈ m.W, f x = 0)
    (u v : ℝ) : e.d (u,v,0) = 0 :=
  le_antisymm (e.sign_at (hf _ hz) (.of_forall fun a => (hf _ (on_plane hz hL u v a)).le))
    (e.sign_at' (hf _ hz) (.of_forall fun a => (hf _ (on_plane hz hL u v a)).ge))

private theorem inactive (e : View z L f) (hz : z ∈ m.W)
    (hL : ∀ y, m.v.b (L y) = c*y.2.2) (hf : ∀ x ∈ m.W, f x ≤ 0) :
    ∃ Z : Y → ℝ, Shallow Z ∧ (∀ u v, Z (u,v,0) ≤ 0) ∧ ∀ y, e.out y = rel (Z y) := by
  rcases (hf _ hz).eq_or_lt with h|h
  · exact ⟨e.d,e.sh,fun u v => e.sign_at h (.of_forall fun a => hf _ (on_plane hz hL u v a)),
      e.fresh h⟩
  · exact ⟨fun _ => 0,Shallow.zero,fun _ _ => le_rfl,fun y => by
      rw [e.closed h,rel_of_nonpos le_rfl]⟩

namespace ParRange
variable (h : m.ParRange 0 t r)
include h

private theorem vanishes (hz : z ∈ m.W) (hL : ∀ y, m.v.b (L y) = c*y.2.2)
    (hc : 0 < c) (hm : Ray z L peak5 (Rect.D 1)) : m.u.g z = 0 := by
  by_contra hn
  obtain ⟨d⟩ := Data.get m z L
  have hk := d.k.shOut hn
  have ha : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := eventually_mem_nhdsWithin
  rcases m.v.sign with hs|hs
  · obtain ⟨Z,hZ,hZ0,hZout⟩ := inactive d.p hz hL (by
      intro x hx
      simpa [strongZ,hs] using (h.nonneg hx).1)
    have hH0 := zero_plane d.h hz hL (fun _ hx => h.strongV_zero hx)
    have eq (y : Y) : Rect.D 1 y = d.A.d y + d.k.out y + 1*rel (d.h.d y) - 1*rel (Z y) := by
      have he := d.strong h hm y
      rw [hs,d.h.fresh (h.strongV_zero hz),hZout] at he
      linarith only [he]
    refine Same.pos_impossible (a := 1)
      ⟨_,_,_,d.A.sh.add hk,d.h.sh,hZ,eq,?_,hH0,hZ0,?_,?_⟩ one_pos
    · intro u v
      have e := eq (u,v,0)
      rw [hH0,rel_of_nonpos le_rfl,rel_of_nonpos (hZ0 _ _)] at e
      linarith only [e]
    · intro u v
      obtain ⟨a,ha',he⟩ := (ha.and (d.h.along (u,v,1))).exists
      have e := h.strongV_pos (x := z + a • L (u,v,1)) (by
        rw [map_add,map_smul,smul_eq_mul,hL,LinearMap.mem_ker.mp hz,zero_add,mul_one]
        exact mul_pos ha' hc)
      rw [he,h.strongV_zero hz,zero_add] at e
      exact pos_of_mul_pos_right e ha'.le
    · intro u v
      obtain ⟨a,ha',he⟩ := (ha.and (d.h.along (u,v,-1))).exists
      have e := h.strongV_neg (x := z + a • L (u,v,-1)) (by
        rw [map_add,map_smul,smul_eq_mul,hL,LinearMap.mem_ker.mp hz,zero_add,mul_neg_one]
        exact mul_neg_of_pos_of_neg ha' (neg_lt_zero.mpr hc))
      rw [he,h.strongV_zero hz,zero_add] at e
      exact neg_of_mul_neg_right e ha'.le
  · obtain ⟨Z,hZ,hZ0,hZout⟩ := inactive d.q hz hL (by
      intro x hx
      simpa [weakZ,hs,show (-1 : ℝ) ≠ 1 by norm_num] using (h.nonneg hx).1)
    have hH0 := zero_plane d.j hz hL (fun _ hx => h.weakV_zero hx)
    have eq (y : Y) : Rect.D 1 y = d.k.out y - d.B.d y + (-1)*rel (d.j.d y) + (-1)*rel (Z y) := by
      have he := d.weak h hm y
      rw [hs,d.j.fresh (h.weakV_zero hz),hZout] at he
      linarith only [he]
    refine Mixed.neg_impossible (a := 1)
      ⟨_,_,_,hk.sub d.B.sh,d.j.sh,hZ,eq,?_,hH0,hZ0⟩ one_pos
    intro u v
    have e := eq (u,v,0)
    rw [hH0,rel_of_nonpos le_rfl,rel_of_nonpos (hZ0 _ _)] at e
    linarith only [e]

theorem spare_zero (C : Chart m.oddData) (hz : m.v.b C.Z = 0) : m.u.g (-C.Z) = 0 := by
  have hv : m.v.b C.D ≠ 0 := fun hD =>
    C.v_D_ne_zero ((ParSlice.signed_zero _).mpr hz) ((ParSlice.signed_zero _).mpr hD)
  have hb (x : Y) : m.v.b (C.tri x) = m.v.b C.D * x.2.2 := by
    rw [C.tri_eq,ParSlice.bv_x,hz,mul_zero,add_zero,mul_comm]
  rcases hv.lt_or_gt with hD|hD
  · exact h.static_flipV.vanishes (by rw [LinearMap.mem_ker,m.flipV_b,map_neg,hz,neg_zero,neg_zero])
      (fun x => by rw [m.flipV_b,hb,neg_mul]) (neg_pos.mpr hD) C.tri_neg
  · exact h.vanishes (by rw [LinearMap.mem_ker,map_neg,hz,neg_zero]) hb hD C.tri_neg

end ParRange
end MaxFive.Twin
end
end

/- ParZeroVert -/
section
noncomputable section
namespace MaxFive.Twin.ParRange

variable {m : Twin} {t r : ℝ}

def StaticVertical : Prop :=
  ∃ (n : Twin) (v : n.Vert) (f : v.Frame) (a b : ℝ), f.StaticEnd a b

variable (h : m.ParRange 0 t r)
include h

private theorem vert_positive (v : m.Vert) (hk : 0 < v.k) (hd : 0 < v.d) : StaticVertical := by
  obtain ⟨F,j⟩ := v.dense_field
  obtain ⟨f⟩ := v.frame_of_dense F j
  refine ⟨m,v,f,t,r,h,v.k_one hk (h.spare_zero v.C v.zero),hd,?_⟩
  intro a b c d p q i j
  exact f.inc_bound h hk hd p q i j

private theorem vert_first (v : m.Vert) (hk : 0 < v.k) : StaticVertical := by
  rcases v.d_ne.lt_or_gt with hd|hd
  · exact h.static_flipV.vert_positive (v.flipV h.zero) hk
      (by rw [v.flipV_d]; exact neg_pos.mpr hd)
  · exact h.vert_positive v hk hd

theorem static_vertical (v : m.Vert) : StaticVertical := by
  rcases v.k_ne.lt_or_gt with hk|hk
  · exact h.static_flip.vert_first v.flip (by rw [v.flip_k]; exact neg_pos.mpr hk)
  · exact h.vert_first v hk

end MaxFive.Twin.ParRange
end
end

/- ParZeroEqualJet -/
section
noncomputable section
namespace MaxFive.Twin.Static

def Apart (m : Twin) (x : X) :=
  (0 < m.N x → m.T (-x) = 0) ∧ (0 < m.N (-x) → m.T x = 0)

structure Clear (m : Twin) : Prop where
  seam : ∀ (E : m.EqualAxis) {x}, E.Seam x → Apart m x
  tripI : ∀ (E : m.EqualAxis) {x}, x ∈ m.W → E.d = E.i →
    x E.i = x E.j → x E.k < x E.i → x E.l < x E.k → Apart m x
  tripK : ∀ (E : m.EqualAxis) {x}, x ∈ m.W → E.d = E.k →
    x E.k = x E.l → x E.i < x E.k → x E.j < x E.i → Apart m x

end MaxFive.Twin.Static

namespace MaxFive.Twin.Field
variable {m : Twin} (F : m.Field m.W) {B C b c t r : ℝ} {z x y : X}

/-- The two transverse increments with the contribution of the stationary gate removed. -/
def rest (z y : X) (B : ℝ) :=
  peakJet z y + peakJet z (-y) - 2*B*F.u.K y

def Dry (z y : X) := F.total z y = 0 ∧ F.total z (-y) = 0

def Full (z y : X) (t r : ℝ) := F.total z y = r-t ∧ F.total z (-y) = t

def SameN (m : Twin) (z x : X) :=
  (0 < m.N z ∧ 0 < m.N x) ∨ (m.N z = 0 ∧ m.N x = 0)

theorem zero_rest_p (h : m.ParRange 0 t r) (k : F.AtBit z B) (k' : F.AtBit x C)
    (hq : F.v.Q z y = F.v.Q x y) (hp : F.t.loss z y = F.t.loss x y)
    (hn : F.t.loss z (-y) = F.t.loss x (-y)) : F.rest z y B = F.rest x y C := by
  have e := F.vd_eq hq
  rw [rest,rest,F.bit_plus_sum h.toParBase k,F.bit_plus_sum h.toParBase k',
    hp,hn,e,F.v.d_opposite_eq e]
  ring

theorem zero_rest_n (h : m.ParRange 0 t r) (k : F.AtBit z B) (k' : F.AtBit x C)
    (hq : F.v.Q z y = F.v.Q x y) (hn : 0 < m.N z) (hn' : 0 < m.N x) :
    F.rest z y B = F.rest x y C := by
  have e := F.vd_eq hq
  rw [rest,rest,F.bit_minus_sum h.toParBase k,F.bit_minus_sum h.toParBase k',
    F.n.loss_zero hn,F.n.loss_zero hn,F.n.loss_zero hn',F.n.loss_zero hn',e,F.v.d_opposite_eq e]
  ring

theorem zero_total_eq (h : m.ParRange 0 t r) (k : F.Good z) (k' : F.Good x)
    (hy : m.v.b y = 1) (hq : F.v.Q z y = F.v.Q x y) :
    F.total z y = F.total x y ∧ F.total z (-y) = F.total x (-y) := by
  rw [(F.par_total0 h k hy).1,(F.par_total0 h k hy).2,
    (F.par_total0 h k' hy).1,(F.par_total0 h k' hy).2,hq]
  exact ⟨rfl,rfl⟩

theorem both_dry (hn : 0 < m.N z) (ht : 0 < m.T z) (y : X) : F.Dry z y := by
  constructor <;> rw [total,F.t.loss_zero ht,F.n.loss_zero hn,add_zero]

theorem dry_Q (h : m.ParRange 0 t r) (k : F.Good z) (hy : m.v.b y = 1)
    (d : F.Dry z y) : F.v.Q z y = -1/2 := ((F.par_report0 h k hy).dry d.1 d.2).2

theorem dry_p (h : m.ParRange 0 t r) (k : F.Good z) (d : F.Dry z y) :
    F.t.loss z y = 0 ∧ F.t.loss z (-y) = 0 := by
  rw [Dry,total,total] at d
  constructor
  · linarith only [d.1,F.par_p_nonneg h.toParBase k y,F.par_q_nonneg h.toParBase k y]
  · linarith only [d.2,F.par_p_nonneg h.toParBase k (-y),F.par_q_nonneg h.toParBase k (-y)]

theorem dry_rest (h : m.ParRange 0 t r) (k : F.AtBit z B) (k' : F.AtBit x C)
    (hy : m.v.b y = 1) (d : F.Dry z y) (d' : F.Dry x y) : F.rest z y B = F.rest x y C := by
  obtain ⟨p,q⟩ := F.dry_p h k.good d
  obtain ⟨p',q'⟩ := F.dry_p h k'.good d'
  exact F.zero_rest_p h k k' ((F.dry_Q h k.good hy d).trans (F.dry_Q h k'.good hy d').symm)
    (p.trans p'.symm) (q.trans q'.symm)

theorem dry_lift (h : m.ParRange 0 t r) (k : F.AtBit z 0) (k' : F.AtBit x 0)
    (hy : m.v.b y = 1) (he : m.e = 0) (d : F.Dry z y) (d' : F.Dry x y)
    (hm : peakJet z y = peakJet x y) :
    F.n.d (-z) y - F.t.d (-z) y = F.n.d (-x) y - F.t.d (-x) y := by
  have e := F.vd_eq ((F.dry_Q h k.good hy d).trans (F.dry_Q h k'.good hy d').symm)
  rw [F.bit_plus h.toParBase k,F.bit_plus h.toParBase k',ap,ap,he,e,
    (F.dry_p h k.good d).1,(F.dry_p h k'.good d').1] at hm
  linarith only [hm,F.n.d_pair k.good.n y,F.n.d_pair k'.good.n y,
    F.t.d_pair k.good.t y,F.t.d_pair k'.good.t y]

private theorem sink (a b c d : ℝ) (he : a-b = c-d)
    (hs : rel (-b) + rel (-a) = rel (-d) + rel (-c)) : rel (-b) = rel (-d) := by
  rcases le_total b d with h|h
  · have e : a ≤ c := by linarith only [h,he]
    exact le_antisymm (by linarith only [hs,show rel (-c) ≤ rel (-a) from max_le_max_left _ (neg_le_neg e)])
      (max_le_max_left _ (neg_le_neg h))
  · have e : c ≤ a := by linarith only [h,he]
    exact le_antisymm (max_le_max_left _ (neg_le_neg h))
      (by linarith only [hs,show rel (-a) ≤ rel (-c) from max_le_max_left _ (neg_le_neg e)])

theorem lift_loss (hn : SameN m z x) (ht : m.T z = 0) (ht' : m.T x = 0)
    (he : F.n.d z y - F.t.d z y = F.n.d x y - F.t.d x y)
    (hs : F.total z y = F.total x y) : F.t.loss z y = F.t.loss x y := by
  rw [total,total] at hs
  rcases hn with ⟨a,b⟩|⟨a,b⟩
  · simpa only [F.n.loss_zero a,F.n.loss_zero b,add_zero] using hs
  · rw [F.t.loss_at ht,F.t.loss_at ht',F.n.loss_at a,F.n.loss_at b] at hs
    rw [F.t.loss_at ht,F.t.loss_at ht']
    exact sink _ _ _ _ he hs

theorem dry_transfer (h : m.ParRange 0 t r) (k : F.AtBit z 0) (k' : F.AtBit x 0)
    (l : F.AtBit (-z) B) (l' : F.AtBit (-x) C) (hy : m.v.b y = 1) (he : m.e = 0)
    (d : F.Dry z y) (d' : F.Dry x y) (hm : peakJet z y = peakJet x y)
    (hn : SameN m (-z) (-x)) (ht : m.T (-z) = 0) (ht' : m.T (-x) = 0) :
    F.rest (-z) y B = F.rest (-x) y C := by
  have q := F.Q_reverse k.good k'.good
    ((F.dry_Q h k.good hy d).trans (F.dry_Q h k'.good hy d').symm)
  obtain ⟨p,n⟩ := F.zero_total_eq h l.good l'.good hy q
  have e := F.dry_lift h k k' hy he d d' hm
  apply F.zero_rest_p h l l' q (F.lift_loss hn ht ht' e p)
  apply F.lift_loss hn ht ht' _ n
  linarith only [e,F.n.d_sum (-z) y,F.t.d_sum (-z) y,F.n.d_sum (-x) y,F.t.d_sum (-x) y]

theorem saturate (h : m.ParRange 0 t r) (k' : F.Good x)
    (ht : m.T z = 0) (ht' : m.T x = 0) (hn : 0 < m.N z)
    (p : 0 < F.total z y) (n : 0 < F.total z (-y))
    (he : F.total z y = F.total x y) (he' : F.total z (-y) = F.total x (-y)) :
    F.t.loss x y = F.total x y ∧ F.t.loss x (-y) = F.total x (-y) := by
  simp only [total,F.n.loss_zero hn,add_zero] at p n
  have a := F.t.loss_pair_eq ht.ge p n
  have b := F.t.loss_pair_min ht' y
  simp only [total,F.n.loss_zero hn,add_zero] at he he'
  have c := F.par_q_nonneg h.toParBase k' y
  have d := F.par_q_nonneg h.toParBase k' (-y)
  rw [total,total]
  constructor <;> linarith only [a,b,c,d,he,he']

end MaxFive.Twin.Field
end
end

/- ParZeroEqualTriple -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin
variable {m : Twin} {x y z p : X} {t r B C : ℝ}

namespace Field
variable (F : m.Field m.W) (h : m.ParRange 0 t r)
include h

theorem no_all (k : F.Good z) (hy : m.v.b y = 1) (a : 0 < m.N z)
    (b : 0 < m.N (-z)) (c : 0 < m.T z) (d : 0 < m.T (-z)) : False := by
  have u := F.dry_Q h k hy (F.both_dry a c y)
  have v := F.dry_Q h k.neg hy (F.both_dry b d y)
  rw [F.v.Q_neg k.v] at v
  linarith only [u,v]

theorem positive_swap (k : F.Good z) (hy : m.v.b y = 1)
    (a : 0 < m.N z) (b : 0 < m.N (-z))
    (e : ∃ w ∈ m.W, m.T w ≠ m.T (-w)) : F.v.Q z y = -1/2 ∨ F.v.Q z y = 1/2 := by
  rcases (h.nonneg k.mem).1.eq_or_lt with c|c
  · rcases (h.nonneg k.neg.mem).1.eq_or_lt with d|d
    · obtain ⟨w,hw,he⟩ := e
      have u := F.t.d_cross k.t w
      rw [F.t.d_zero k.t c.symm w hw,F.t.d_zero k.neg.t d.symm (-w) (m.W.neg_mem hw)] at u
      exact (he (by linarith only [u])).elim
    · have hv := F.dry_Q h k.neg hy (F.both_dry b d y)
      rw [F.v.Q_neg k.v] at hv
      exact .inr (by linarith only [hv])
  · exact .inl (F.dry_Q h k hy (F.both_dry a c y))

theorem positive_pair (k : F.AtBit z B) (k' : F.AtBit x B)
    (j : F.AtBit (-z) C) (j' : F.AtBit (-x) C) (hy : m.v.b y = 1)
    (a : 0 < m.N z) (b : 0 < m.N (-z)) (a' : 0 < m.N x) (b' : 0 < m.N (-x))
    (hm : peakJet (-z) y + peakJet (-z) (-y) = peakJet (-x) y + peakJet (-x) (-y)) :
    F.rest z y B = F.rest x y B := by
  by_cases e : ∃ w ∈ m.W, m.T w ≠ m.T (-w)
  · have hv : F.v.Q z y = F.v.Q x y ∨ F.v.Q z y = F.v.Q (-x) y := by
      rw [F.v.Q_neg k'.good.v]
      rcases F.positive_swap h k.good hy a b e with i|i <;>
        rcases F.positive_swap h k'.good hy a' b' e with l|l
      · exact .inl (i.trans l.symm)
      · exact .inr (by linarith only [i,l])
      · exact .inr (by linarith only [i,l])
      · exact .inl (i.trans l.symm)
    rcases hv with eq|eq
    · exact F.zero_rest_n h k k' eq a a'
    · have eq' : F.v.Q (-z) y = F.v.Q x y := by
        rw [F.v.Q_neg k'.good.v] at eq
        rw [F.v.Q_neg k.good.v,eq,neg_neg]
      have h₁ := F.zero_rest_n h k j' eq a b'
      have h₂ := F.zero_rest_n h j k' eq' b a'
      rw [h₁,← h₂,rest,rest,hm]
  push Not at e
  have c : m.T (-z) = 0 := by
    rw [← e z k.mem]
    exact le_antisymm (le_of_not_gt fun hc => F.no_all h k.good hy a b hc
      (hc.trans_eq (e z k.mem))) (h.nonneg k.mem).1
  have c' : m.T (-x) = 0 := by
    rw [← e x k'.mem]
    exact le_antisymm (le_of_not_gt fun hc => F.no_all h k'.good hy a' b' hc
      (hc.trans_eq (e x k'.mem))) (h.nonneg k'.mem).1
  have q := F.fixed_Q_of_N h.toParBase j j' hy (h.threshold j.bit).1 (h.threshold j.bit).2
    b c b' c' hm
  exact F.zero_rest_n h k k' (F.Q_of_reverse k.good k'.good q) a a'

end Field

namespace EqualAxis
variable {E : EqualAxis m} {F : m.Field m.W}

theorem sum_dup (k : E.Quad F z B C) :
    peakJet z E.y + peakJet z (-E.y) = E.dupBit B * |E.y E.o| := by
  rw [k.pos,k.neg,← mul_add,rel_abs,rel_abs,abs_neg]
  ring

theorem changeI (a : E.d = E.i) (k : E.Quad F z 1 0) (k' : E.swapI.Quad F x 1 0) :
    F.rest z E.y 1 ≠ F.rest x E.y 1 ∧ peakJet (-z) E.y = 0 ∧ peakJet (-z) (-E.y) = 0 ∧
    peakJet (-x) E.y = 0 ∧ peakJet (-x) (-E.y) = 0 := by
  have hp : 0 < |E.y E.o| := abs_pos.mpr E.yo
  have eq : peakJet x E.y + peakJet x (-E.y) = E.swapI.dupBit 1 * |E.y E.o| := sum_dup k'
  have h₁ : peakJet (-x) E.y = E.swapI.reverse.dupBit 0 * rel (E.y E.o) := k'.bpos
  have h₂ : peakJet (-x) (-E.y) = E.swapI.reverse.dupBit 0 * rel (-(E.y E.o)) := k'.bneg
  rw [Field.rest,Field.rest,sum_dup k,eq,k.bpos,k.bneg,h₁,h₂]
  simp [dupBit,swapI,swapK,reverse,a,E.ij,E.ik,E.il,hp.ne',E.yo]

theorem changeK (a : E.d = E.k) (k : E.Quad F z 0 1) (k' : E.swapK.Quad F x 0 1) :
    F.rest z E.y 0 ≠ F.rest x E.y 0 ∧ peakJet (-z) E.y = 0 ∧ peakJet (-z) (-E.y) = 0 ∧
    peakJet (-x) E.y = 0 ∧ peakJet (-x) (-E.y) = 0 := by
  have hp : 0 < |E.y E.o| := abs_pos.mpr E.yo
  have eq : peakJet x E.y + peakJet x (-E.y) = E.swapK.dupBit 0 * |E.y E.o| := sum_dup k'
  have h₁ : peakJet (-x) E.y = E.swapK.reverse.dupBit 1 * rel (E.y E.o) := k'.bpos
  have h₂ : peakJet (-x) (-E.y) = E.swapK.reverse.dupBit 1 * rel (-(E.y E.o)) := k'.bneg
  rw [Field.rest,Field.rest,sum_dup k,eq,k.bpos,k.bneg,h₁,h₂]
  simp [dupBit,swapI,swapK,reverse,a,E.kl,E.ik.symm,E.jk.symm,hp.ne',E.yo]

theorem no_positive_triple (E : EqualAxis m) (h : m.ParRange 0 t r)
    (hd : E.d = E.i) (w : p ∈ m.W) (hi : p E.i = p E.j) (hk : p E.k < p E.i)
    (hl : p E.l < p E.k) (ha : 0 < m.N p) (hb : 0 < m.N (-p)) : False := by
  let F := m.field m.W
  have ho : {z : X | 0 < m.N z ∧ 0 < m.N (-z)} ∈ 𝓝[↑m.W] p :=
    mem_nhdsWithin_of_mem_nhds ((m.shN.cont.continuousAt.eventually_const_lt ha).and
      ((m.shN.cont.comp continuous_neg).continuousAt.eventually_const_lt hb))
  obtain ⟨z,⟨a,b⟩,k⟩ := E.genericI F h w hi hk hl ho
  obtain ⟨x,⟨a',b'⟩,k'⟩ := E.swapI.genericI F h w hi.symm (hk.trans_eq hi) hl ho
  obtain ⟨hne,u,v,u',v'⟩ := changeI hd k k'
  exact hne (F.positive_pair h k.first k'.first k.back k'.back E.normal a b a' b'
    (by rw [u,v,u',v']))

end EqualAxis
end MaxFive.Twin
end
end

/- ParZeroEqualWeights -/
section
noncomputable section
namespace MaxFive.Twin.EqualAxis
open Static
variable {m : Twin} (E : EqualAxis m) {z x p : X} {t r : ℝ}

/-- Three independent directions modulo the diagonal. -/
def point (a b c d : ℝ) := (E.onto a b c d).choose
theorem point_mem (a b c d : ℝ) : E.point a b c d ∈ m.W := (E.onto a b c d).choose_spec.1
theorem point_i (a b c d : ℝ) : E.point a b c d E.i = a := (E.onto a b c d).choose_spec.2.1
theorem point_j (a b c d : ℝ) : E.point a b c d E.j = b := (E.onto a b c d).choose_spec.2.2.1
theorem point_k (a b c d : ℝ) : E.point a b c d E.k = c := (E.onto a b c d).choose_spec.2.2.2.1
theorem point_l (a b c d : ℝ) : E.point a b c d E.l = d := (E.onto a b c d).choose_spec.2.2.2.2
def U := E.point 1 1 0 0
def V := E.point 1 (-1) 0 0
def H := E.point 0 0 1 (-1)
theorem U_mem : E.U ∈ m.W := E.point_mem _ _ _ _
theorem V_mem : E.V ∈ m.W := E.point_mem _ _ _ _
theorem H_mem : E.H ∈ m.W := E.point_mem _ _ _ _

theorem seam_plus : E.Seam (E.H + E.V) := by
  refine ⟨m.W.add_mem E.H_mem E.V_mem,?_,?_,?_,?_⟩ <;>
    norm_num [H,V,E.point_i,E.point_j,E.point_k,E.point_l]

theorem seam_minus : E.swapI.Seam (E.H - E.V) := by
  refine ⟨m.W.sub_mem E.H_mem E.V_mem,?_,?_,?_,?_⟩ <;>
    norm_num [swapI,H,V,E.point_i,E.point_j,E.point_k,E.point_l]

theorem decomp (w : x ∈ m.W) (f : Form X) :
    f x = (x E.k + x E.l)/2*f unit5 + (x E.i+x E.j-x E.k-x E.l)/2*f E.U +
      (x E.i-x E.j)/2*f E.V + (x E.k-x E.l)/2*f E.H := by
  have e : x = ((x E.k + x E.l)/2) • unit5 + ((x E.i+x E.j-x E.k-x E.l)/2) • E.U +
      ((x E.i-x E.j)/2) • E.V + ((x E.k-x E.l)/2) • E.H := by
    refine E.ext w (m.W.add_mem (m.W.add_mem (m.W.add_mem
      (m.W.smul_mem _ (LinearMap.mem_ker.mpr m.v.b_unit)) (m.W.smul_mem _ E.U_mem))
        (m.W.smul_mem _ E.V_mem)) (m.W.smul_mem _ E.H_mem)) ?_ ?_ ?_ ?_ <;>
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,U,V,H,unit5,E.point_i,E.point_j,
        E.point_k,E.point_l] <;> ring
  simpa only [map_add,map_smul,smul_eq_mul] using congrArg f e

theorem close_alpha (h : m.ParRange 0 t r) (he : m.e = 0)
    (w : x ∈ m.W) : m.N x - m.T x = max (x E.k) (x E.l) - m.α x := by
  have e := E.base w
  rw [Ap,he,h.zero x w] at e
  linarith only [e]

theorem alpha_bounds (h : m.ParRange 0 t r) (he : m.e = 0)
    (w : x ∈ m.W) (ha : Apart m x) : min (x E.k) (x E.l) ≤ m.α x ∧
      m.α x ≤ max (x E.k) (x E.l) := by
  have a := E.close_alpha h he w
  have b := E.close_alpha h he (m.W.neg_mem w)
  have n : max (-(x E.k)) (-(x E.l)) = -min (x E.k) (x E.l) := by
    rcases le_total (x E.k) (x E.l) with e|e
    · rw [max_eq_left (neg_le_neg e),min_eq_left e]
    · rw [max_eq_right (neg_le_neg e),min_eq_right e]
  rw [Pi.neg_apply,Pi.neg_apply,n,map_neg] at b
  have u : min (x E.k) (x E.l) ≤ max (x E.k) (x E.l) :=
    (min_le_left _ _).trans (le_max_left _ _)
  constructor
  · by_contra! e
    have hn : 0 < m.N x := by linarith only [a,u,e,(h.nonneg w).1]
    linarith only [b,e,ha.1 hn,(h.nonneg (m.W.neg_mem w)).2]
  · by_contra! e
    have hn : 0 < m.N (-x) := by linarith only [b,u,e,(h.nonneg (m.W.neg_mem w)).1]
    linarith only [a,e,ha.2 hn,(h.nonneg w).2]

theorem seam_bounds (h : m.ParRange 0 t r) (he : m.e = 0) (hc : Static.Clear m)
    (hp : E.Seam p) : -1 ≤ m.α p ∧ m.α p ≤ 1 := by
  have b := E.alpha_bounds h he hp.mem (hc.seam E hp)
  rw [hp.k,hp.l] at b
  norm_num at b
  exact b

theorem alpha_I (h : m.ParRange 0 t r) (he : m.e = 0) (hc : Static.Clear m)
    (hi : E.d = E.i) : m.α E.U = 0 ∧ m.α E.V = 0 := by
  have tri (a : ℝ) (ha : 1 < a) :
      -1 ≤ a*m.α E.U + m.α E.H ∧ a*m.α E.U + m.α E.H ≤ 1 ∧
      (a*m.α E.U + m.α E.H = 1 ∨ a*m.α E.U + m.α E.H = -1) := by
    let x := a • E.U + E.H
    have w : x ∈ m.W := m.W.add_mem (m.W.smul_mem _ E.U_mem) E.H_mem
    have i : x E.i = a := by simp [x,U,H,E.point_i]
    have j : x E.j = a := by simp [x,U,H,E.point_j]
    have k : x E.k = 1 := by simp [x,U,H,E.point_k]
    have l : x E.l = -1 := by simp [x,U,H,E.point_l]
    have ij := i.trans j.symm
    have ki := k.trans_lt (ha.trans_eq i.symm)
    have lk : x E.l < x E.k := by rw [k,l]; norm_num
    have b := E.alpha_bounds h he w (hc.tripI E w hi ij ki lk)
    rw [min_eq_right lk.le,max_eq_left lk.le,k,l] at b
    have a' := E.close_alpha h he w
    have b' := E.close_alpha h he (m.W.neg_mem w)
    rw [max_eq_left lk.le,k] at a'
    rw [Pi.neg_apply,Pi.neg_apply,max_eq_right (neg_le_neg lk.le),l,map_neg] at b'
    rw [show a*m.α E.U + m.α E.H = m.α x by simp only [x,map_add,map_smul,smul_eq_mul]]
    refine ⟨b.1,b.2,?_⟩
    by_contra! n
    apply E.no_positive_triple h hi w ij ki lk
    · linarith only [a',lt_of_le_of_ne b.2 n.1,(h.nonneg w).1]
    · linarith only [b',lt_of_le_of_ne b.1 n.2.symm,(h.nonneg (m.W.neg_mem w)).1]
  have a := tri 2 (by norm_num)
  have b := tri (3/2) (by norm_num)
  have c := tri 3 (by norm_num)
  have p := E.seam_bounds h he hc E.seam_plus
  have q := E.swapI.seam_bounds h he hc E.seam_minus
  rw [map_add] at p
  rw [map_sub] at q
  rcases a.2.2 with e|e <;> constructor <;> linarith only [b.1,b.2.1,c.1,c.2.1,e,p.1,p.2,q.1,q.2]

theorem alpha_K (h : m.ParRange 0 t r) (he : m.e = 0) (hc : Static.Clear m)
    (hk : E.d = E.k) : m.α E.U = 0 ∧ m.α E.V = 0 := by
  have w := m.W.add_mem (m.W.smul_mem (-2 : ℝ) E.U_mem) E.V_mem
  have w' := m.W.sub_mem (m.W.smul_mem (-2 : ℝ) E.U_mem) E.V_mem
  have a := E.alpha_bounds h he w (hc.tripK E w hk (by simp [U,V,E.point_k,E.point_l])
    (by norm_num [U,V,E.point_k,E.point_i]) (by norm_num [U,V,E.point_i,E.point_j]))
  have b := E.swapI.alpha_bounds h he w' (hc.tripK E.swapI w' hk
    (by simp [swapI,U,V,E.point_k,E.point_l]) (by norm_num [swapI,U,V,E.point_k,E.point_j])
    (by norm_num [swapI,U,V,E.point_i,E.point_j]))
  simp only [swapI,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,map_add,map_sub,map_smul,smul_eq_mul,
    U,V,E.point_k,E.point_l,mul_zero,add_zero,sub_zero,min_self,max_self] at a b
  unfold U V
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

structure Weights where
  c : ℝ
  lo : -1 ≤ c
  hi : c ≤ 1
  eq : ∀ x ∈ m.W, m.N x - m.T x =
    max (x E.k) (x E.l) - ((x E.k + x E.l)/2 + (x E.k - x E.l)/2*c)

theorem weights (h : m.ParRange 0 t r) (he : m.e = 0) (hc : Static.Clear m)
    (hd : E.d = E.i ∨ E.d = E.k) : Nonempty E.Weights := by
  obtain ⟨u,v⟩ := hd.elim (E.alpha_I h he hc) (E.alpha_K h he hc)
  have b := E.seam_bounds h he hc E.seam_plus
  rw [map_add,v,add_zero] at b
  refine ⟨m.α E.H,b.1,b.2,fun x w => ?_⟩
  rw [E.close_alpha h he w,E.decomp w m.α,u,v,m.slopeN,mul_zero,mul_zero,mul_one,add_zero,add_zero]

namespace Weights
variable {E} (A : E.Weights)
include A

theorem forward (w : z ∈ m.W) (hk : z E.l < z E.k) :
    m.N z - m.T z = (1-A.c)*(z E.k-z E.l)/2 := by
  rw [A.eq z w,max_eq_left hk.le]
  ring

theorem back (w : z ∈ m.W) (hk : z E.l < z E.k) :
    m.N (-z) - m.T (-z) = (1+A.c)*(z E.k-z E.l)/2 := by
  rw [A.eq (-z) (m.W.neg_mem w),Pi.neg_apply,Pi.neg_apply,max_eq_right (neg_le_neg hk.le)]
  ring

theorem le (w : z ∈ m.W) : m.T z ≤ m.N z := by
  rcases lt_trichotomy (z E.l) (z E.k) with e|e|e
  · have u := mul_nonneg (sub_nonneg.mpr A.hi) (sub_nonneg.mpr e.le)
    linarith only [u,A.forward w e]
  · have u := A.eq z w
    rw [e,max_self,sub_self,zero_div,zero_mul] at u
    linarith only [u]
  · have a := A.back (m.W.neg_mem w) (show (-z) E.l < (-z) E.k from neg_lt_neg e)
    rw [neg_neg,Pi.neg_apply,Pi.neg_apply] at a
    have u := mul_nonneg (show 0 ≤ 1 + A.c by linarith only [A.lo]) (sub_nonneg.mpr e.le)
    linarith only [u,a]

theorem same_back (w : z ∈ m.W) (w' : x ∈ m.W) (hk : z E.l < z E.k) (hk' : x E.l < x E.k)
    (ht : m.T (-z) = 0) (ht' : m.T (-x) = 0) : Field.SameN m (-z) (-x) := by
  have u := A.back w hk
  have v := A.back w' hk'
  rcases A.lo.eq_or_lt with a|a
  · right
    rw [← a] at u v
    constructor <;> linarith only [u,v,ht,ht']
  · left
    have b : 0 < 1 + A.c := by linarith only [a]
    constructor <;> linarith only [u,v,ht,ht',mul_pos b (sub_pos.mpr hk),mul_pos b (sub_pos.mpr hk')]

end Weights
end MaxFive.Twin.EqualAxis
end
end

/- ParZeroEqualSeam -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin
variable {m : Twin} {F : m.Field m.W} {E : m.EqualAxis} {x y z w p : X} {t r B C : ℝ}

namespace Field
variable (F : m.Field m.W) (h : m.ParRange 0 t r)
include h

theorem back_wet (k : F.Good z) (hy : m.v.b y = 1) (hd : F.Dry (-z) y) :
    0 < F.total z y ∧ 0 < F.total z (-y) := by
  have b := F.dry_Q h k.neg hy hd
  rw [F.v.Q_neg k.v] at b
  exact (F.par_report0 h k.neg hy).larger (F.par_report0 h k hy)
    (by rw [F.v.Q_neg k.v]; linarith only [b])

theorem full_spread (k : F.Good z) (k' : F.AtBit x B) (hy : m.v.b y = 1)
    (ht : m.T z = 0) (ht' : m.T x = 0) (hn : 0 < m.N z) (hf : F.Full z y t r) :
    F.rest x y B = 2*F.parK y + m.v.s*(F.v.K y + (1-m.v.s*r)/2 + F.v.Q x y) := by
  have p := hf.1
  have n := hf.2
  simp only [total,F.n.loss_zero hn,add_zero] at p n
  have e := F.t.loss_pair_eq ht.ge (show 0 < F.t.loss z y by linarith only [p,h.hi])
    (show 0 < F.t.loss z (-y) by linarith only [n,h.lo])
  have a := F.t.loss_pair_min ht' y
  have rep := F.par_report0 h k'.good hy
  obtain ⟨u,v,_⟩ := rep.bounds
  rw [total] at u v
  have u' := F.par_q_nonneg h.toParBase k'.good y
  have v' := F.par_q_nonneg h.toParBase k'.good (-y)
  have eq : F.total x y = r-t ∧ F.total x (-y) = t ∧
      F.n.loss x y = 0 ∧ F.n.loss x (-y) = 0 := by
    rw [total,total]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [u,v,u',v',p,n,e,a]
  obtain ⟨_,_,i,j⟩ := F.full_linear h.toParBase hy (rep.full eq.1 eq.2.1)
  rw [rest,F.bit_minus_sum h.toParBase k',rel_of_nonneg i,rel_of_nonpos j,eq.2.2.1,eq.2.2.2,
    F.par_vminus h.toParBase hy]
  ring

theorem full_rest_pair (k : F.Good z) (k' : F.AtBit x B) (l : F.AtBit (-x) C)
    (hy : m.v.b y = 1) (ht : m.T z = 0) (ht' : m.T x = 0) (ht'' : m.T (-x) = 0)
    (hn : 0 < m.N z) (hf : F.Full z y t r) :
    F.rest x y B + F.rest (-x) y C =
      4*F.parK y + 2*m.v.s*(F.v.K y + (1-m.v.s*r)/2) := by
  rw [F.full_spread h k k' hy ht ht' hn hf,F.full_spread h k l hy ht ht'' hn hf,F.v.Q_neg k'.good.v]
  ring

theorem fixed_front (k : F.Good z) (k' : F.Good x) (hy : m.v.b y = 1)
    (ht : m.T z = 0) (ht' : m.T x = 0) (hn : 0 < m.N z) (hn' : 0 < m.N x)
    (hf : ¬ F.Full z y t r) :
    F.v.Q z y = F.v.Q x y ∧ (F.Dry z y → F.Dry x y) ∧
      (¬ F.Dry z y → F.t.d (-z) y = F.t.d (-x) y) := by
  obtain ⟨a,b⟩ := F.fixed_p0 h k hy k' hn ht hn' ht'
  have pos := F.par_report_p (F.par_report0 h k hy) hn
  have neg := F.par_report_p (F.par_report0 h k' hy) hn'
  have q : F.v.Q z y = F.v.Q x y := by
    refine (pos.eq_or_full neg a b).resolve_right fun e => hf ?_
    simpa only [Full,total,F.n.loss_zero hn,add_zero] using e
  refine ⟨q,fun d => ?_,fun d => ?_⟩
  · obtain ⟨u,v⟩ := F.zero_total_eq h k k' hy q
    exact ⟨u.symm.trans d.1,v.symm.trans d.2⟩
  · apply F.t.d_reverse_eq k.t k'.t
    apply F.t.d_of_loss ht.ge ht'.ge a b
    by_contra! e
    apply d
    simp only [Dry,total,F.n.loss_zero hn,add_zero]
    exact ⟨e.1.antisymm pos.pos,e.2.antisymm pos.neg⟩

end Field
namespace EqualAxis

theorem no_rest (u : E.Quad F z 0 0) (v : E.Quad F x 1 0) (a : E.Quad F w 0 1)
    (e : F.rest z E.y 0 = F.rest x E.y 1)
    (b : F.rest (-z) E.y 0 = F.rest (-w) E.y 1) : False := by
  rw [Field.rest,Field.rest,u.sum,v.sum] at e
  rw [Field.rest,Field.rest,u.back_sum,a.back_sum] at b
  exact E.slope_ne (by linarith only [e,b])

namespace Weights
variable (A : E.Weights) (h : m.ParRange 0 t r)
include A h

theorem back_zero (k : F.Good z) (ht : 0 < m.T z) : m.T (-z) = 0 := by
  exact (le_of_not_gt fun u => F.no_all h k E.normal (ht.trans_le (A.le k.mem))
    (u.trans_le (A.le k.neg.mem)) ht u).antisymm (h.nonneg k.neg.mem).1

theorem both (k : F.Good z) (ht : 0 < m.T z) : F.Dry z E.y :=
  F.both_dry (ht.trans_le (A.le k.mem)) ht _

theorem no_dry_seam (he : m.e = 0) (u : E.Quad F z 0 0) (v : E.Quad F x 1 0)
    (a : E.Quad F w 0 1) (d : F.Dry z E.y) (d' : F.Dry x E.y) (d'' : F.Dry w E.y)
    (ht : m.T (-z) = 0) (ht' : m.T (-w) = 0) : False := by
  exact no_rest u v a (F.dry_rest h u.first v.first E.normal d d')
    (F.dry_transfer h u.first a.first u.back a.back E.normal he d d''
      (u.pos.trans a.pos.symm) (A.same_back u.first.mem a.first.mem u.k a.k ht ht') ht ht')

theorem seam_zero (he : m.e = 0) (hp : E.Seam p) : m.T p = 0 := by
  let F := m.field m.W
  rcases (h.nonneg hp.mem).1.eq_or_lt with e|e
  · exact e.symm
  have U : {x : X | 0 < m.T x} ∈ 𝓝[↑m.W] p :=
    mem_nhdsWithin_of_mem_nhds (m.shT.cont.continuousAt.eventually_const_lt e)
  obtain ⟨z,hz,u⟩ := hp.generic F h (B := 0) (C := 0) (.inl rfl) (.inl rfl) U
  obtain ⟨x,hx,v⟩ := hp.generic F h (B := 1) (C := 0) (.inr rfl) (.inl rfl) U
  obtain ⟨w,hw,a⟩ := hp.generic F h (B := 0) (C := 1) (.inl rfl) (.inr rfl) U
  exact (A.no_dry_seam h he u v a (A.both h u.first.good hz) (A.both h v.first.good hx)
    (A.both h a.first.good hw) (A.back_zero h u.first.good hz) (A.back_zero h a.first.good hw)).elim

omit h in
def reverse : E.reverse.Weights where
  c := -A.c
  lo := by linarith only [A.hi]
  hi := by linarith only [A.lo]
  eq x w := by
    change _ = max (x E.l) (x E.k) - ((x E.l + x E.k)/2 + (x E.l - x E.k)/2*(-A.c))
    rw [A.eq x w,max_comm (x E.l)]
    ring

omit h in
def swapI : E.swapI.Weights := ⟨A.c,A.lo,A.hi,A.eq⟩

theorem tau (he : m.e = 0) (x : X) (w : x ∈ m.W) :
    m.shT.oddForm x = (x E.i+x E.j-x E.k-x E.l)/2 * m.shT.oddForm E.U := by
  have v (D : EqualAxis m) (a : D.Weights) {p : X} (hp : D.Seam p) :
      m.shT.oddForm p = 0 := by
    rw [Shallow.oddForm_apply,a.seam_zero h he hp,a.reverse.seam_zero h he hp.neg,sub_zero]
  have p := v E A E.seam_plus
  have n := v E.swapI A.swapI E.seam_minus
  rw [map_add] at p
  rw [map_sub] at n
  have hv : m.shT.oddForm E.V = 0 := by linarith only [p,n]
  have hh : m.shT.oddForm E.H = 0 := by linarith only [p,n]
  rw [E.decomp w m.shT.oddForm,hv,hh,m.shT.oddForm_unit m.invT]
  ring

theorem even_seam (he : m.e = 0) (hp : E.Seam p) (hc : A.c < 1)
    (hev : ∀ x ∈ m.W, m.T x = m.T (-x)) : False := by
  let F := m.field m.W
  have ht {x : X} (k : F.Good x) : m.T x = 0 := by
    rcases (h.nonneg k.mem).1.eq_or_lt with e|e
    · exact e.symm
    exact (hev x k.mem).trans (A.back_zero h k e)
  have hn {x : X} (k : F.Good x) (a : x E.l < x E.k) : 0 < m.N x := by
    linarith only [A.forward k.mem a,ht k,mul_pos (sub_pos.mpr hc) (sub_pos.mpr a)]
  obtain ⟨z,_,u⟩ := hp.generic F h (B := 0) (C := 0) (.inl rfl) (.inl rfl) univ_mem
  obtain ⟨x,_,v⟩ := hp.generic F h (B := 1) (C := 0) (.inr rfl) (.inl rfl) univ_mem
  obtain ⟨w,_,a⟩ := hp.generic F h (B := 0) (C := 1) (.inl rfl) (.inr rfl) univ_mem
  have uz := hn u.first.good u.k
  have vx := hn v.first.good v.k
  have aw := hn a.first.good a.k
  by_cases hf : F.Full z E.y t r
  · have f {B C : ℝ} {j : X} (k : E.Quad F j B C) :=
      F.full_rest_pair h u.first.good k.first k.back E.normal (ht u.first.good)
        (ht k.first.good) (ht k.back.good) uz hf
    apply no_rest u v a
    · have e := (f u).trans (f v).symm
      have eq : F.rest (-z) E.y 0 = F.rest (-x) E.y 0 := by
        rw [Field.rest,Field.rest,u.back_sum,v.back_sum]
      linarith only [e,eq]
    · have e := (f u).trans (f a).symm
      have eq : F.rest z E.y 0 = F.rest w E.y 0 := by
        rw [Field.rest,Field.rest,u.sum,a.sum]
      linarith only [e,eq]
  obtain ⟨q,d,_⟩ := F.fixed_front h u.first.good v.first.good E.normal
    (ht u.first.good) (ht v.first.good) uz vx hf
  obtain ⟨q',d',e⟩ := F.fixed_front h u.first.good a.first.good E.normal
    (ht u.first.good) (ht a.first.good) uz aw hf
  by_cases hd : F.Dry z E.y
  · exact A.no_dry_seam h he u v a hd (d hd) (d' hd) (ht u.back.good) (ht a.back.good)
  obtain ⟨i,j⟩ := F.t.loss_of_d (ht u.back.good) (ht a.back.good) (e hd)
  exact no_rest u v a (F.zero_rest_n h u.first v.first q uz vx)
    (F.zero_rest_p h u.back a.back (F.Q_reverse u.first.good a.first.good q') i j)

theorem nonzero (he : m.e = 0) : m.shT.oddForm E.U ≠ 0 := by
  intro e
  have hev (x : X) (w : x ∈ m.W) : m.T x = m.T (-x) := by
    have q := A.tau h he x w
    rw [Shallow.oddForm_apply,e,mul_zero] at q
    exact sub_eq_zero.mp q
  obtain ⟨p,hp⟩ := E.exists_seam
  rcases A.hi.eq_or_lt with f|f
  · exact A.reverse.even_seam h he hp.neg (show -A.c < 1 by rw [f]; norm_num) hev
  · exact A.even_seam h he hp f hev

end Weights
end EqualAxis
end MaxFive.Twin
end
end

/- ParZeroEqualEnd -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin
variable {m : Twin} {F : m.Field m.W} {E : m.EqualAxis} {x y z p : X} {t r B : ℝ}

namespace Field
variable (F : m.Field m.W) (h : m.ParRange 0 t r)
include h

private theorem match_first (a : F.AtBit z B) (b : F.AtBit x B) (hy : m.v.b y = 1)
    (d : F.Dry (-z) y) (d' : F.Dry (-x) y)
    (ht : m.T z = 0) (ht' : m.T x = 0) (hn : 0 < m.N z) :
    F.rest z y B = F.rest x y B := by
  have q := F.Q_of_reverse a.good b.good
    ((F.dry_Q h a.good.neg hy d).trans (F.dry_Q h b.good.neg hy d').symm)
  obtain ⟨u,v⟩ := F.zero_total_eq h a.good b.good hy q
  obtain ⟨i,j⟩ := F.back_wet h a.good hy d
  obtain ⟨s,l⟩ := F.saturate h b.good ht ht' hn i j u v
  rw [total,F.n.loss_zero hn,add_zero] at u v
  exact F.zero_rest_p h a b q (u.trans s.symm) (v.trans l.symm)

theorem match_dry (a : F.AtBit z B) (b : F.AtBit x B) (hy : m.v.b y = 1)
    (d : F.Dry (-z) y) (d' : F.Dry (-x) y)
    (ht : m.T z = 0) (ht' : m.T x = 0) (hn : 0 < m.N z ∨ 0 < m.N x) :
    F.rest z y B = F.rest x y B :=
  hn.elim (F.match_first h a b hy d d' ht ht')
    (fun e => (F.match_first h b a hy d' d ht' ht e).symm)

end Field

namespace EqualAxis.Weights
variable (A : E.Weights)
include A

theorem same_front (w : z ∈ m.W) (w' : x ∈ m.W) (hk : z E.l < z E.k) (hk' : x E.l < x E.k)
    (ht : m.T z = 0) (ht' : m.T x = 0) : Field.SameN m z x := by
  have u := A.forward w hk
  have v := A.forward w' hk'
  rcases A.hi.eq_or_lt with a|a
  · right
    rw [a] at u v
    constructor <;> linarith only [u,v,ht,ht']
  · left
    have b := sub_pos.mpr a
    constructor <;> linarith only [u,v,ht,ht',mul_pos b (sub_pos.mpr hk),mul_pos b (sub_pos.mpr hk')]

variable (h : m.ParRange 0 t r) (he : m.e = 0)
include h he

theorem one_side (w : p ∈ m.W) (hδ : p E.i+p E.j-p E.k-p E.l ≠ 0) :
    0 < m.T p ∨ 0 < m.T (-p) := by
  have e := A.tau h he p w
  rw [Shallow.oddForm_apply] at e
  have hn := mul_ne_zero (div_ne_zero hδ (by norm_num : (2:ℝ) ≠ 0)) (A.nonzero h he)
  by_contra! n
  exact hn (by linarith only [e,n.1,n.2,(h.nonneg w).1,(h.nonneg (m.W.neg_mem w)).1])

theorem no_I (hd : E.d = E.i) : False := by
  let F := m.field m.W
  obtain ⟨p,w,i,j,k,l⟩ := E.onto 2 2 1 (-1)
  have ij := i.trans j.symm
  have ki : p E.k < p E.i := by rw [i,k]; norm_num
  have lk : p E.l < p E.k := by rw [k,l]; norm_num
  rcases A.one_side h he w (by rw [i,j,k,l]; norm_num) with e|e
  · have U : {z : X | 0 < m.T z} ∈ 𝓝[↑m.W] p :=
      mem_nhdsWithin_of_mem_nhds (m.shT.cont.continuousAt.eventually_const_lt e)
    obtain ⟨z,a,u⟩ := E.genericI F h w ij ki lk U
    obtain ⟨x,b,v⟩ := E.swapI.genericI F h w ij.symm (ki.trans_eq ij) lk U
    exact (changeI hd u v).1 (F.dry_rest h u.first v.first E.normal
      (A.both h u.first.good a) (A.both h v.first.good b))
  have U : {z : X | 0 < m.T (-z)} ∈ 𝓝[↑m.W] p :=
    mem_nhdsWithin_of_mem_nhds ((m.shT.cont.comp continuous_neg).continuousAt.eventually_const_lt e)
  obtain ⟨z,a,u⟩ := E.genericI F h w ij ki lk U
  obtain ⟨x,b,v⟩ := E.swapI.genericI F h w ij.symm (ki.trans_eq ij) lk U
  obtain ⟨hne,i,_,j,_⟩ := changeI hd u v
  have ha := A.back_zero h u.back.good a
  have hb := A.back_zero h v.back.good b
  have hs : Field.SameN m (- -z) (- -x) := by
    rw [neg_neg,neg_neg]
    exact A.same_front u.first.mem v.first.mem u.k v.k (by simpa using ha) (by simpa using hb)
  have e := F.dry_transfer h u.back v.back (B := 1) (C := 1)
    (by rw [neg_neg]; exact u.first) (by rw [neg_neg]; exact v.first)
    E.normal he (A.both h u.back.good a) (A.both h v.back.good b) (i.trans j.symm) hs ha hb
  rw [neg_neg,neg_neg] at e
  exact hne e

theorem no_K (hd : E.d = E.k) : False := by
  let F := m.field m.W
  obtain ⟨p,w,i,j,k,l⟩ := E.onto 1 (-1) 2 2
  have kl := k.trans l.symm
  have ik : p E.i < p E.k := by rw [i,k]; norm_num
  have ji : p E.j < p E.i := by rw [i,j]; norm_num
  rcases A.one_side h he w (by rw [i,j,k,l]; norm_num) with e|e
  · have U : {z : X | 0 < m.T z} ∈ 𝓝[↑m.W] p :=
      mem_nhdsWithin_of_mem_nhds (m.shT.cont.continuousAt.eventually_const_lt e)
    obtain ⟨z,a,u⟩ := E.genericK F h w kl ik ji U
    obtain ⟨x,b,v⟩ := E.swapK.genericK F h w kl.symm (ik.trans_eq kl) ji U
    exact (changeK hd u v).1 (F.dry_rest h u.first v.first E.normal
      (A.both h u.first.good a) (A.both h v.first.good b))
  have U : {z : X | 0 < m.T (-z)} ∈ 𝓝[↑m.W] p :=
    mem_nhdsWithin_of_mem_nhds ((m.shT.cont.comp continuous_neg).continuousAt.eventually_const_lt e)
  obtain ⟨z,a,u⟩ := E.genericK F h w kl ik ji U
  obtain ⟨x,b,v⟩ := E.swapK.genericK F h w kl.symm (ik.trans_eq kl) ji U
  have ha := A.back_zero h u.back.good a
  have hb := A.back_zero h v.back.good b
  rw [neg_neg] at ha hb
  apply (changeK hd u v).1
  apply F.match_dry h u.first v.first E.normal (A.both h u.back.good a)
    (A.both h v.back.good b) ha hb
  rcases A.hi.eq_or_lt with c|c
  · right
    have f := A.reverse.forward v.first.mem (show x E.reverse.l < x E.reverse.k from v.k)
    change m.N x - m.T x = (1- -A.c)*(x E.l - x E.k)/2 at f
    rw [c] at f
    have kx : x E.k < x E.l := v.k
    linarith only [f,hb,kx]
  · left
    linarith only [A.forward u.first.mem u.k,ha,mul_pos (sub_pos.mpr c) (sub_pos.mpr u.k)]

end EqualAxis.Weights

namespace ParRange
variable (h : m.ParRange 0 t r) (he : m.e = 0) (hc : Static.Clear m)
include h he hc

private theorem equal_oriented (E : m.EqualAxis) (hd : E.d = E.i ∨ E.d = E.k) : False := by
  obtain ⟨A⟩ := E.weights h he hc hd
  exact hd.elim (A.no_I h he) (A.no_K h he)

theorem equal_clear_impossible (E : m.EqualAxis) : False := by
  rcases E.dup with hd|hd|hd|hd
  · exact h.equal_oriented he hc E (.inl hd)
  · exact h.equal_oriented he hc E.swapI (.inl hd)
  · exact h.equal_oriented he hc E (.inr hd)
  · exact h.equal_oriented he hc E.swapK (.inr hd)

end ParRange
end MaxFive.Twin
end
end

/- ParEqualGeomValue -/
section
noncomputable section
namespace MaxFive.Twin.Static

/-- The two ends at a site where one carrier is strictly positive.
N denotes the common even slope of the other carrier. -/
structure Slot (r t K N : ℝ) where
  q : ℝ
  u : ℝ
  v : ℝ
  report : ParSlope.Report r t K q u v
  bound : 0 < u ∨ 0 < v → -2*N ≤ u+v
  exact_sum : 0 < u → 0 < v → u+v = -2*N

def mass (K d : ℝ) : ℝ := rel (K+d) + rel (K-d)
def weak (r K q : ℝ) : ℝ := mass K ((1-r)/2+q)
def strong (r K q : ℝ) : ℝ := mass K ((1+r)/2+q)

namespace Slot
variable {r t K N M : ℝ} (a b : Slot r t K N) (c d : Slot r t K M)

theorem strong_eq : strong r K a.q = K + ((1+r)/2+a.q) := by
  obtain ⟨u,v⟩ := a.report.strict
  rw [strong,mass,rel_of_nonneg (by linarith only [u] : 0 ≤ K + ((1+r)/2+a.q)),
    rel_of_nonpos (by linarith only [v] : K - ((1+r)/2+a.q) ≤ 0),add_zero]

theorem weak_full (hu : a.u = r-t) (hv : a.v = t) :
    weak r K a.q = K + ((1-r)/2+a.q) := by
  obtain ⟨u,v⟩ := a.report.full hu hv
  rw [weak,mass,rel_of_nonneg (by linarith only [u] : 0 ≤ K + ((1-r)/2+a.q)),
    rel_of_nonpos (by linarith only [v] : K - ((1-r)/2+a.q) ≤ 0),add_zero]

theorem full (hk : K = t-r/2) (hq : r-1/2 ≤ a.q) : -2*N = r := by
  have u := a.report.up
  have v := a.report.dn
  rw [min_eq_left (by linarith only [hk,hq,a.report.lo] :
      r ≤ 1/2+r/2+K+a.q)] at u
  rw [min_eq_left (by linarith only [hk,hq,a.report.hi] :
      0 ≤ 1/2-r/2-K+a.q)] at v
  have e := a.exact_sum (by linarith only [u,a.report.hi]) (by linarith only [v,a.report.lo])
  linarith only [e,u,v]

theorem low (hk : K = t-r/2) : -1/2 ≤ a.q ∧ t ≤ strong r K a.q := by
  rw [a.strong_eq]
  constructor <;> linarith only [hk,a.report.bounds.2.2.1]

private theorem right_value (h : a.q < b.q) (hk : K = t-r/2) (ha : a.q = -1/2)
    (e : weak r K a.q = weak r K b.q) : b.q = r-1/2 ∧ weak r K a.q = t := by
  have ea : weak r K a.q = t := by
    rw [weak,mass,rel_of_nonpos (by linarith only [hk,ha,a.report.hi] :
      K + ((1-r)/2+a.q) ≤ 0),rel_of_nonneg (by linarith only [hk,ha,a.report.lo] :
      0 ≤ K - ((1-r)/2+a.q))]
    linarith only [hk,ha]
  refine ⟨?_,ea⟩
  have eb := e.symm.trans ea
  unfold weak mass rel at eb
  rcases le_total 0 (K+((1-r)/2+b.q)) with i|i <;>
    rcases le_total 0 (K-((1-r)/2+b.q)) with j|j <;>
    first
    | (rw [max_eq_right i,max_eq_right j] at eb; linarith only [hk,eb,a.report.hi])
    | (rw [max_eq_right i,max_eq_left j] at eb; linarith only [hk,eb])
    | (rw [max_eq_left i,max_eq_right j] at eb; linarith only [hk,ha,h,eb])
    | (rw [max_eq_left i,max_eq_left j] at eb; linarith only [eb,a.report.lo])

private theorem smaller (h : a.q < b.q) (e : weak r K a.q = weak r K b.q) :
    K = t-r/2 ∧ a.q = -1/2 ∧ b.q = r-1/2 ∧ weak r K a.q = t := by
  have k : a.u = 0 ∧ a.v = 0 := by
    by_contra! f
    have pa : 0 < a.u ∨ 0 < a.v := by
      rcases a.report.pos.eq_or_lt with x|x
      · exact .inr (lt_of_le_of_ne a.report.neg (f x.symm).symm)
      exact .inl x
    obtain ⟨u,v⟩ := a.report.larger b.report h
    obtain ⟨i,j⟩ := a.report.fixed b.report (a.bound pa) a.exact_sum
      (b.bound (.inl u)) b.exact_sum
    obtain ⟨i',j'⟩ := a.report.full_of_lt b.report h i j
    rw [a.weak_full i' j',b.weak_full (i.symm.trans i') (j.symm.trans j')] at e
    linarith only [h,e]
  obtain ⟨hk,ha⟩ := a.report.dry k.1 k.2
  exact ⟨hk,ha,a.right_value b h hk ha e⟩

private theorem ordered (u : c.q = -a.q) (v : d.q = -b.q)
    (h : a.q < b.q) (e : weak r K a.q = weak r K b.q) :
    K = t-r/2 ∧ -2*N = r ∧ -2*M = r ∧ weak r K a.q = t := by
  obtain ⟨hk,ha,hb,m⟩ := a.smaller b h e
  refine ⟨hk,b.full hk hb.ge,c.full hk ?_,m⟩
  linarith only [ha,hb,u,v,(d.low hk).1]

theorem params (u : c.q = -a.q) (v : d.q = -b.q) (ne : a.q ≠ b.q)
    (e : weak r K a.q = weak r K b.q ∨ strong r K c.q = strong r K d.q) :
    K = t-r/2 ∧ -2*N = r ∧ -2*M = r ∧ weak r K a.q = t ∧ t ≤ strong r K c.q := by
  have eq : weak r K a.q = weak r K b.q := by
    rcases e with h|h
    · exact h
    rw [c.strong_eq,d.strong_eq] at h
    exact (ne (by linarith only [h,u,v])).elim
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨k,n,m,f⟩ := a.ordered b c d u v h eq
    exact ⟨k,n,m,f,(c.low k).2⟩
  obtain ⟨k,n,m,f⟩ := b.ordered a d c v u h eq.symm
  exact ⟨k,n,m,eq.trans f,(c.low k).2⟩

end Slot
end MaxFive.Twin.Static
end
end

/- ParEqualGeomStatic -/
section
noncomputable section
namespace MaxFive.Twin.Static

variable {m : Twin} {F : m.Field m.W} {t r B C b c : ℝ} {x y z : X}

/-- An observation records the two rest terms without fixing their bit labels. -/
def EqualView (F : m.Field m.W) (y z : X) (a b : ℝ) : Prop :=
  ∃ B C, F.AtBit z B ∧ F.AtBit (-z) C ∧ F.rest z y B = a ∧ F.rest (-z) y C = b

theorem EqualView.back {a b : ℝ} (v : EqualView F y z a b) : EqualView F y (-z) b a := by
  obtain ⟨B,C,h,k,e,f⟩ := v
  exact ⟨C,B,k,by rw [neg_neg]; exact h,f,by rw [neg_neg]; exact e⟩

private def slot {f : X → ℝ} (p : Profile m.W f)
    (rep : ParSlope.Report r t (F.v.K y) (F.v.Q z y) (F.total z y) (F.total z (-y)))
    (hz : 0 ≤ f z) (e : ∀ d, F.total z d = p.loss z d) :
    Slot r t (F.v.K y) (p.K y) where
  q := F.v.Q z y
  u := F.total z y
  v := F.total z (-y)
  report := rep
  bound := by
    intro a
    rw [e,e] at a ⊢
    exact p.loss_pair_min (a.elim (fun h => (p.loss_pos hz h).1)
      (fun h => (p.loss_pos hz h).1)) _
  exact_sum := by
    intro a b
    rw [e] at a b
    rw [e,e]
    exact p.loss_pair_eq hz a b

private theorem group_sub (a b c : ℝ) : a-b-c = a-(b+c) := by ring

theorem front (h : m.ParRange 0 t r) (hy : m.v.b y = 1)
    (k : F.AtBit z B) (n : 0 < m.N z) :
    F.rest z y B = 2*F.parK y + m.v.s *
      mass (F.v.K y) ((1 - m.v.s*r)/2 + F.v.Q z y) := by
  rw [Field.rest,F.bit_minus_sum h.toParBase k,F.n.loss_zero n,F.n.loss_zero n,
    F.par_vminus h.toParBase hy,F.par_vminus_neg h.toParBase hy,mass]
  rw [group_sub (F.v.K y),add_assoc (F.v.K y)]
  ring

theorem back (h : m.ParRange 0 t r) (hy : m.v.b y = 1)
    (k : F.AtBit z B) (n : 0 < m.T z) :
    F.rest z y B = 2*F.parK y + m.v.s *
      mass (F.v.K y) ((1 + m.v.s*r)/2 + F.v.Q z y) := by
  rw [Field.rest,F.bit_plus_sum h.toParBase k,F.t.loss_zero n,F.t.loss_zero n,
    F.par_vd h.toParBase hy,F.par_vd_neg h.toParBase hy,mass]
  rw [group_sub (F.v.K y),add_assoc (F.v.K y)]
  ring

private theorem rest_zero (h : m.ParRange 0 t r) (he : m.e = 0)
    (hk : F.v.K y = t-r/2) (hn : -2*F.n.K y = r) (ht : -2*F.t.K y = r)
    {u : ℝ} (hu : t ≤ u) (e : 2*F.parK y + m.v.s * u = 0) : False := by
  rw [Field.parK,he,hk] at e
  rcases m.v.sign with a|a <;> rcases m.hf with b|b <;>
    rw [a,b] at e <;> linarith only [h.lo,h.hi,hn,ht,hu,e]

private theorem compare (h : m.ParRange 0 t r) (hy : m.v.b y = 1) (he : m.e = 0)
    (p : F.Paired z B C) (q : F.Paired x b c)
    (same : F.rest z y B = F.rest x y b ∨ F.rest (-z) y C = F.rest (-x) y c)
    (diff : F.rest z y B ≠ F.rest x y b ∨ F.rest (-z) y C ≠ F.rest (-x) y c)
    (zero : F.rest z y B = 0 ∨ F.rest (-z) y C = 0) : False := by
  have u := front h hy p.first p.posN
  have v := front h hy q.first q.posN
  have w := back h hy p.back p.posT
  have a := back h hy q.back q.posT
  rw [u,v,w,a] at same diff
  rw [u,w] at zero
  have zq := F.v.Q_neg p.first.good.v y
  have xq := F.v.Q_neg q.first.good.v y
  have ne : F.v.Q z y ≠ F.v.Q x y := by
    intro e
    rw [zq,xq,e] at diff
    exact diff.elim (fun i => i rfl) (fun i => i rfl)
  let i := slot F.t (F.par_report0 h p.first.good hy) (h.nonneg p.first.mem).1 (F.t_loss_eq p.posN)
  let j := slot F.t (F.par_report0 h q.first.good hy) (h.nonneg q.first.mem).1 (F.t_loss_eq q.posN)
  let k := slot F.n (F.par_report0 h p.back.good hy) (h.nonneg p.back.mem).2 (F.n_loss_eq p.posT)
  let l := slot F.n (F.par_report0 h q.back.good hy) (h.nonneg q.back.mem).2 (F.n_loss_eq q.posT)
  rcases m.v.sign with hs|hs
  · simp only [hs,one_mul] at same zero
    have eq : weak r (F.v.K y) i.q = weak r (F.v.K y) j.q ∨
        strong r (F.v.K y) k.q = strong r (F.v.K y) l.q := by
      simp only [add_right_inj] at same
      exact same
    obtain ⟨hk,ht,hn,ew,le⟩ := i.params j k l zq xq ne eq
    rcases zero with f|f
    · exact rest_zero h he hk hn ht ew.ge (by rw [hs,one_mul]; exact f)
    · exact rest_zero h he hk hn ht le (by rw [hs,one_mul]; exact f)
  · simp only [hs,neg_one_mul,sub_neg_eq_add,← sub_eq_add_neg] at same zero
    have eq : weak r (F.v.K y) k.q = weak r (F.v.K y) l.q ∨
        strong r (F.v.K y) i.q = strong r (F.v.K y) j.q := by
      simp only [sub_right_inj] at same
      exact same.symm
    have ne' : k.q ≠ l.q := fun e => ne (F.Q_of_reverse p.first.good q.first.good e)
    obtain ⟨hk,hn,ht,ew,le⟩ := k.params l i j
      (by change F.v.Q z y = -F.v.Q (-z) y; rw [zq,neg_neg])
      (by change F.v.Q x y = -F.v.Q (-x) y; rw [xq,neg_neg]) ne' eq
    rcases zero with f|f
    · exact rest_zero h he hk hn ht le (by rw [hs,neg_one_mul,← sub_eq_add_neg]; exact f)
    · exact rest_zero h he hk hn ht ew.ge (by rw [hs,neg_one_mul,← sub_eq_add_neg]; exact f)

theorem EqualView.conflict {a b c d : ℝ} (h : m.ParRange 0 t r) (hy : m.v.b y = 1)
    (he : m.e = 0) (p : EqualView F y z a b) (q : EqualView F y x c d)
    (same : a = c ∨ b = d) (diff : a ≠ c ∨ b ≠ d) (zero : a = 0 ∨ b = 0)
    (nz : 0 < m.N z) (tz : 0 < m.T (-z)) (nx : 0 < m.N x) (tx : 0 < m.T (-x)) : False := by
  obtain ⟨B,C,k,l,rfl,rfl⟩ := p
  obtain ⟨b,c,u,v,rfl,rfl⟩ := q
  exact compare h hy he ⟨k,l,nz,tz⟩ ⟨u,v,nx,tx⟩ same diff zero

end MaxFive.Twin.Static
end

noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin

variable {m : Twin} {t r B C : ℝ} {p z y : X}

namespace Static

def Variation (F : m.Field m.W) (y : X) (U : Set X) : Prop :=
  ∃ z ∈ U, ∃ x ∈ U, ∃ a b c d : ℝ, EqualView F y z a b ∧ EqualView F y x c d ∧
    (a = c ∨ b = d) ∧ (a ≠ c ∨ b ≠ d) ∧ (a = 0 ∨ b = 0)

theorem apart_of_variation (F : m.Field m.W) (h : m.ParRange 0 t r) (he : m.e = 0)
    (hy : m.v.b y = 1) (hp : p ∈ m.W)
    (v : ∀ {U : Set X}, U ∈ 𝓝[↑m.W] p → Variation F y U) : Apart m p := by
  refine ⟨fun hn => ?_,fun hn => ?_⟩
  · rcases (h.nonneg (m.W.neg_mem hp)).1.eq_or_lt with a|ht
    · exact a.symm
    have u : {z : X | 0 < m.N z ∧ 0 < m.T (-z)} ∈ 𝓝[↑m.W] p :=
      mem_nhdsWithin_of_mem_nhds ((m.shN.cont.continuousAt.eventually_const_lt hn).and
        ((m.shT.cont.comp continuous_neg).continuousAt.eventually_const_lt ht))
    obtain ⟨z,⟨nz,tz⟩,x,⟨nx,tx⟩,_,_,_,_,a,b,c,d,e⟩ := v u
    exact (EqualView.conflict h hy he a b c d e nz tz nx tx).elim
  · rcases (h.nonneg hp).1.eq_or_lt with a|ht
    · exact a.symm
    have u : {z : X | 0 < m.N (-z) ∧ 0 < m.T z} ∈ 𝓝[↑m.W] p :=
      mem_nhdsWithin_of_mem_nhds (((m.shN.cont.comp continuous_neg).continuousAt.eventually_const_lt hn).and
        (m.shT.cont.continuousAt.eventually_const_lt ht))
    obtain ⟨z,⟨nz,tz⟩,x,⟨nx,tx⟩,_,_,_,_,a,b,c,d,e⟩ := v u
    exfalso
    exact EqualView.conflict h hy he a.back b.back c.symm d.symm e.symm nz
      (by rw [neg_neg]; exact tz) nx (by rw [neg_neg]; exact tx)

end Static

namespace EqualAxis

variable (E : m.EqualAxis) (F : m.Field m.W)

def level (b : ℝ) := E.slope * b + E.off - 2*b*F.u.K E.y

theorem level0 : E.level F 0 = E.dupBit 0 * |E.y E.o| := by
  rw [level,off]
  ring

theorem level1 : E.level F 1 = E.dupBit 1 * |E.y E.o| - 2*F.u.K E.y := by
  rw [level,slope,off]
  ring

theorem level0_off (e : E.d ≠ E.k) : E.level F 0 = 0 := by simp [E.level0,dupBit,e]

theorem level0_on (e : E.d = E.k) : E.level F 0 = |E.y E.o| := by simp [E.level0,dupBit,e]

theorem level1_off (e : E.d ≠ E.i) : E.level F 1 = -(2*F.u.K E.y) := by
  simp [E.level1,dupBit,e]

theorem level1_on (e : E.d = E.i) : E.level F 1 = |E.y E.o| - 2*F.u.K E.y := by
  simp [E.level1,dupBit,e]

theorem Quad.view {E : m.EqualAxis} {F : m.Field m.W} (q : E.Quad F z B C) :
    Static.EqualView F E.y z (E.level F B) (E.reverse.level F C) := by
  refine ⟨B,C,q.first,q.back,?_,?_⟩
  · rw [Field.rest,q.sum]; rfl
  · rw [Field.rest,q.back_sum]; rfl

theorem Seam.variation {E : m.EqualAxis} (hp : E.Seam p) (h : m.ParRange 0 t r)
    {U : Set X} (hu : U ∈ 𝓝[↑m.W] p) : Static.Variation F E.y U := by
  obtain ⟨z,hz,q⟩ := hp.generic F h (B := 0) (C := 0) (.inl rfl) (.inl rfl) hu
  have zero : E.level F 0 = 0 ∨ E.reverse.level F 0 = 0 := by
    by_cases e : E.d = E.k
    · exact .inr (E.reverse.level0_off F (show E.d ≠ E.l by rw [e]; exact E.kl))
    exact .inl (E.level0_off F e)
  by_cases e : E.level F 0 = E.level F 1
  · obtain ⟨x,hx,k⟩ := hp.generic F h (B := 0) (C := 1) (.inl rfl) (.inr rfl) hu
    refine ⟨z,hz,x,hx,_,_,_,_,q.view,k.view,.inl rfl,.inr ?_,zero⟩
    intro a
    unfold level at e a
    change E.reverse.slope * 0 + E.reverse.off - 2*0*F.u.K E.y =
      E.reverse.slope * 1 + E.reverse.off - 2*1*F.u.K E.y at a
    exact E.slope_ne (by linarith only [a,e])
  obtain ⟨x,hx,k⟩ := hp.generic F h (B := 1) (C := 0) (.inr rfl) (.inl rfl) hu
  exact ⟨z,hz,x,hx,_,_,_,_,q.view,k.view,.inr rfl,.inl e,zero⟩

theorem variationI (h : m.ParRange 0 t r) (hp : p ∈ m.W) (hd : E.d = E.i)
    (hi : p E.i = p E.j) (h₁ : p E.k < p E.i) (hk : p E.l < p E.k)
    {U : Set X} (hu : U ∈ 𝓝[↑m.W] p) : Static.Variation F E.y U := by
  obtain ⟨z,hz,q⟩ := E.genericI F h hp hi h₁ hk hu
  obtain ⟨x,hx,j⟩ := E.swapI.genericI F h hp hi.symm (h₁.trans_eq hi) hk hu
  have d : E.d ≠ E.l := by rw [hd]; exact E.il
  have e : E.d ≠ E.j := by rw [hd]; exact E.ij
  refine ⟨z,hz,x,hx,_,_,_,_,q.view,j.view,.inr ?_,.inl ?_,.inr (E.reverse.level0_off F d)⟩
  · rw [E.reverse.level0_off F d,E.swapI.reverse.level0_off F d]
  · rw [E.level1_on F hd,E.swapI.level1_off F e]
    change |E.y E.o| - 2*F.u.K E.y ≠ -(2*F.u.K E.y)
    exact fun a => (abs_pos.mpr E.yo).ne' (by linarith only [a])

theorem variationK (h : m.ParRange 0 t r) (hp : p ∈ m.W) (hd : E.d = E.k)
    (hk : p E.k = p E.l) (h₁ : p E.i < p E.k) (hi : p E.j < p E.i)
    {U : Set X} (hu : U ∈ 𝓝[↑m.W] p) : Static.Variation F E.y U := by
  obtain ⟨z,hz,q⟩ := E.genericK F h hp hk h₁ hi hu
  obtain ⟨x,hx,j⟩ := E.swapK.genericK F h hp hk.symm (h₁.trans_eq hk) hi hu
  have d : E.d ≠ E.j := by rw [hd]; exact E.jk.symm
  have e : E.d ≠ E.l := by rw [hd]; exact E.kl
  refine ⟨x,hx,z,hz,_,_,_,_,j.view,q.view,.inr ?_,.inl ?_,.inl (E.swapK.level0_off F e)⟩
  · rw [E.swapK.reverse.level1_off F d,E.reverse.level1_off F d]
    rfl
  · rw [E.swapK.level0_off F e,E.level0_on F hd]
    exact (abs_pos.mpr E.yo).ne

end EqualAxis

theorem ParRange.equal_clear (h : m.ParRange 0 t r) (he : m.e = 0) : Static.Clear m := by
  let F := m.field m.W
  refine ⟨?_,?_,?_⟩
  · intro E p hp
    exact Static.apart_of_variation F h he E.normal hp.mem (hp.variation F h)
  · intro E p hp hd hi h₁ hk
    exact Static.apart_of_variation F h he E.normal hp (E.variationI F h hp hd hi h₁ hk)
  · intro E p hp hd hk h₁ hi
    exact Static.apart_of_variation F h he E.normal hp (E.variationK F h hp hd hk h₁ hi)

end MaxFive.Twin
end
end

/- ParSeamsStaticBase -/
section
noncomputable section
namespace MaxFive.Twin.Field
open ParSlope
variable {m : Twin} {t r B C : ℝ} {z x y : X} {F : m.Field m.W}

def tilt (m : Twin) (y : X) (B : ℝ) := -m.L y - B*m.u.b y

def leftSlope (F : m.Field m.W) (r : ℝ) (z y : X) :=
  F.v.K y + (1 - m.v.s*r)/2 + F.v.Q z y

def rightSlope (F : m.Field m.W) (r : ℝ) (z y : X) :=
  F.v.K y + (1 + m.v.s*r)/2 - F.v.Q z y

lemma SeamPoint.reverse (k : F.SeamPoint y z B C) (hn : 0 < m.N (-z)) :
    F.SeamPoint y (-z) C B := by
  refine ⟨k.back,?_,hn,k.neg_up,k.neg_dn,?_,?_⟩ <;> rw [neg_neg]
  · exact k.first
  · exact k.up
  · exact k.dn

lemma SeamPoint.dry (k : F.SeamPoint y z B C) (h : m.ParRange 0 t r)
    (hy : m.v.b y = 1) (ht : 0 < m.T z) :
    F.v.K y = t-r/2 ∧ F.v.Q z y = -1/2 := by
  apply (F.par_report0 h k.first.good hy).dry <;>
    rw [total,F.n.loss_zero k.pos,F.t.loss_zero ht,add_zero]

lemma SeamPoint.tilt_eq (k : F.SeamPoint y z B B) (h : m.ParRange 0 t r)
    (hy : m.v.b y = 1) :
    tilt m y B = m.v.s * rise 1 (F.leftSlope r z y) + F.t.loss (-z) (-y) ∧
    tilt m y B = m.v.s * rise 1 (F.rightSlope r z y) - F.t.loss (-z) y := by
  have a := F.am_ap_cross k.back.good (-y)
  have b := F.am_ap_cross k.back.good y
  rw [neg_neg,neg_neg,map_neg] at a
  rw [neg_neg] at b
  have u := F.u.d_cross k.first.good.u y
  have v := F.u.d_cross k.first.good.u (-y)
  rw [h.u_odd] at u
  rw [h.u_odd (-y),neg_neg,map_neg] at v
  have e : m.u.delta y = 0 := by rw [h.delta_u,zero_mul]
  have p := F.bit_minus h.toParBase k.first y
  have n := F.bit_minus h.toParBase k.first (-y)
  have p' := F.bit_plus h.toParBase k.back (-y)
  have n' := F.bit_plus h.toParBase k.back y
  have h₁ : F.v.d (-z) (-y) = F.leftSlope r z y - 1 := by
    rw [F.par_vd_neg h.toParBase hy,F.v.Q_neg k.first.good.v,leftSlope]
    ring
  have h₂ : F.v.d z (-y) - m.v.delta (-y) = F.rightSlope r z y - 1 := by
    rw [F.par_vminus_neg h.toParBase hy,rightSlope]
    ring
  have h₃ : F.v.d (-z) y = F.rightSlope r z y := by
    rw [F.par_vd h.toParBase hy,F.v.Q_neg k.first.good.v,rightSlope]
    ring
  have h₀ : F.v.d z y - m.v.delta y = F.leftSlope r z y := F.par_vminus h.toParBase hy z
  rw [k.up,F.n.loss_zero k.pos,h₀,e,sub_zero] at p
  rw [k.dn,F.n.loss_zero k.pos,h₂,map_neg,e,neg_zero,sub_zero] at n
  rw [k.neg_dn,h₁] at p'
  rw [k.neg_up,h₃] at n'
  unfold tilt rise
  constructor
  · linear_combination p - p' - a + B*u
  · linear_combination n' - n + b - B*v

private lemma rise_inner {u v : ℝ} (hu : 0 < u) (hv : v < 1)
    (he : rise 1 u = rise 1 v) : u = v ∧ rise 1 u = u := by
  have hv' : 0 < v := rise_pos (by rw [← he,rise_min hu]; exact lt_min zero_lt_one hu)
  rw [rise_rel hv,rel_of_nonneg hv'.le] at he
  have hu' := rise_lt zero_lt_one (he.trans_lt hv)
  have e : rise 1 u = u := by rw [rise_rel hu',rel_of_nonneg hu.le]
  exact ⟨e.symm.trans he,e⟩

lemma SeamPoint.cross (k : F.SeamPoint y z B B) (h : m.ParRange 0 t r)
    (hy : m.v.b y = 1) (ht : 0 < m.T (-z)) :
    F.v.Q z y = m.v.s*r/2 ∧ tilt m y B = m.v.s * (F.v.K y + 1/2) := by
  obtain ⟨p,n⟩ := k.tilt_eq h hy
  rw [F.t.loss_zero ht,add_zero] at p
  rw [F.t.loss_zero ht,sub_zero] at n
  have hs : m.v.s ≠ 0 := by rcases m.v.sign with s|s <;> rw [s] <;> norm_num
  have he := mul_left_cancel₀ hs (p.symm.trans n)
  have e : F.leftSlope r z y = F.rightSlope r z y ∧
      rise 1 (F.leftSlope r z y) = F.leftSlope r z y := by
    rcases m.v.sign with s|s
    · obtain ⟨a,b⟩ := F.par_switch_plus h k.back.good hy s
      rw [F.par_vd h.toParBase hy,F.v.Q_neg k.first.good.v] at a
      rw [F.par_vd_neg h.toParBase hy,F.v.Q_neg k.first.good.v] at b
      have hi : F.leftSlope r z y < 1 := by unfold leftSlope; linarith only [b]
      have lo : 0 < F.rightSlope r z y := by unfold rightSlope; linarith only [a]
      obtain ⟨h₁,h₂⟩ := rise_inner lo hi he.symm
      exact ⟨h₁.symm,by rw [← h₁,h₂]⟩
    · obtain ⟨a,b⟩ := F.par_switch_minus h k.first.good hy s
      rw [F.par_vminus h.toParBase hy] at a
      rw [F.par_vminus_neg h.toParBase hy] at b
      exact rise_inner a (by unfold rightSlope; linarith only [b]) he
  have hq := e.1
  unfold leftSlope rightSlope at hq
  have hu : F.leftSlope r z y = F.v.K y + 1/2 := by unfold leftSlope; linarith only [hq]
  exact ⟨by linarith only [hq],by rw [p,e.2,hu]⟩

end MaxFive.Twin.Field
end
end


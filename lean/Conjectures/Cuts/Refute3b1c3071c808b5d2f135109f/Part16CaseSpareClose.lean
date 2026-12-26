import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part13TwoSamples
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part14CaseBoth
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part15CaseSeam

/- CaseSpareClose -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup


variable {D : Model} {u v w r : Site}

def spend (k d e w r : ℝ) := rel (k+e) + rel (k+r) - rel (k+d) - rel (k+w)

private lemma interval_clear {k w r : ℝ} (gap : 2*|k| < w-r)
    (p : 0 < k+w → 0 ≤ k+r) (n : k-w < 0 → k-r ≤ 0) :
    w ≤ -|k| ∨ |k| ≤ r := by
  by_cases e : w ≤ -|k|
  · exact .inl e
  right
  push Not at e
  rcases le_total 0 k with h|h
  · rw [abs_of_nonneg h] at e gap ⊢
    have a := p (by linarith only [e])
    have b := n (by linarith only [a,gap])
    linarith only [b]
  · rw [abs_of_nonpos h] at e gap ⊢
    have a := n (by linarith only [e])
    have b := p (by linarith only [a,gap])
    linarith only [b]

private lemma spend_pair {k d e w r x y : ℝ} (l : |k| ≤ -d) (g : |k| < e)
    (hd : d < 0) (t : w-r=e-d) (p : 0 < k+w → 0 ≤ k+r) (n : k-w < 0 → k-r ≤ 0)
    (xp : x = spend k d e w r) (ym : y = spend k (-d) (-e) (-w) (-r))
    (pos : 0 < x ∨ 0 < y) :
    0 < x ∧ 0 < y ∧ w+d < 0 := by
  have h := le_abs_self k
  have m := neg_le_abs k
  have b := abs_nonneg k
  have sep : 2*|k| < w-r := by linarith only [t,l,g]
  unfold spend at xp ym
  rw [rel_of_nonneg (by linarith only [m,g] : 0 ≤ k+e),
    rel_of_nonpos (by linarith only [l,h] : k+d ≤ 0)] at xp
  rw [rel_of_nonpos (by linarith only [h,g] : k+ -e ≤ 0),
    rel_of_nonneg (by linarith only [l,m] : 0 ≤ k+ -d)] at ym
  rcases interval_clear sep p n with a|a
  · rw [rel_of_nonpos (by linarith only [a,h,sep,b] : k+r ≤ 0),
      rel_of_nonpos (by linarith only [a,h] : k+w ≤ 0)] at xp
    rw [rel_of_nonneg (by linarith only [a,m,sep,b] : 0 ≤ k+ -r),
      rel_of_nonneg (by linarith only [a,m] : 0 ≤ k+ -w)] at ym
    exact ⟨by linarith only [xp,m,g],by linarith only [ym,h,g,t],by linarith only [a,b,hd]⟩
  · rw [rel_of_nonneg (by linarith only [a,m] : 0 ≤ k+r),
      rel_of_nonneg (by linarith only [a,m,sep,b] : 0 ≤ k+w)] at xp
    rw [rel_of_nonpos (by linarith only [a,h] : k+ -r ≤ 0),
      rel_of_nonpos (by linarith only [a,h,sep,b] : k+ -w ≤ 0)] at ym
    rcases pos with c|c
    · exact False.elim (by linarith only [c,xp,t,l,h])
    · exact False.elim (by linarith only [c,ym,l,m])

namespace Quartet
variable (q : Quartet D u v w r 0 0 D.L 0)
include q

private lemma clear_ends (chg : Changes u v) (cx : 0 < v.u.x) :
    (0 < D.v.K 1 0 + w.v.x → 0 ≤ D.v.K 1 0 + r.v.x) ∧
    (D.v.K 1 0 - w.v.x < 0 → D.v.K 1 0 - r.v.x ≤ 0) ∧
    (0 < D.v.K 1 0 - w.v.x → 0 ≤ D.v.K 1 0 - r.v.x) ∧
    (D.v.K 1 0 + w.v.x < 0 → D.v.K 1 0 + r.v.x ≤ 0) := by
  obtain ⟨y,e,a,b,c⟩ := q.pick chg (((q.sat_reverse cx).filter_mono nhdsWithin_le_nhds).and
    ((D.v.ends w.v).and (D.v.ends r.v)))
  obtain ⟨h,g,_⟩ := a e
  refine ⟨fun p => le_of_not_gt fun n => ?_,fun p => le_of_not_gt fun n => ?_,
    fun p => le_of_not_gt fun n => ?_,fun p => le_of_not_gt fun n => ?_⟩
  · rw [b.1 p,c.2.1 n] at h
    exact one_ne_zero h
  · rw [b.2.2.2 p,c.2.2.1 n] at g
    exact zero_ne_one g
  · rw [b.2.2.1 p,c.2.2.2 n] at g
    exact one_ne_zero g
  · rw [b.2.1 p,c.1 n] at h
    exact zero_ne_one h

private lemma spend_axis (su : D.u.s=1) (sv : D.v.s= -1)
    (e : ℝ) (he : CaseZero.UnitDir e) :
    D.L e 0 = spend (D.v.K e 0) (u.v.at2 e 0) (v.v.at2 e 0) (w.v.at2 e 0) (r.v.at2 e 0) := by
  have j := q.joint e 0
  rw [q.balanced (.inr su) e he] at j
  simp only [Pi.zero_apply,Arm.pos,Arm.neg,Arm.center,sv,mul_zero,zero_div,add_zero,sub_zero] at j
  unfold spend
  linarith only [j]

theorem close_negative (chg : Changes u v) (j : Junction D u v (-1))
    (su : D.u.s = 1) (sv : D.v.s = -1) (cx : 0 < v.u.x) (dne : u.v.x ≠ 0)
    (opp : u.v.x * v.v.x < 0) (sizes : |v.v.x| = |u.v.x| + v.u.x) : False := by
  have l := (q.du.dry D).off_large q.hu dne
  have g : |D.v.K 1 0| < |v.v.x| := by linarith only [l,sizes,cx]
  have t : w.v.x-r.v.x=v.v.x-u.v.x := by rw [q.wv,q.rv];ring
  obtain ⟨a,b,c,d⟩ := q.clear_ends chg cx
  have p := q.spend_axis su sv 1 (.inl rfl)
  have n := q.spend_axis su sv (-1) (.inr rfl)
  simp only [Row.at2_x] at p
  rw [show D.v.K (-1) 0 = D.v.K 1 0 by simpa only [neg_zero] using D.v.even 1 0] at n
  simp only [Row.at2,mul_neg,mul_one,mul_zero,add_zero] at n
  have pos : 0 < D.L 1 0 ∨ 0 < D.L (-1) 0 := by
    rcases CaseZero.axis_nonzero D with h|h
    · exact h
    rcases h with h|h
    · right;linarith only [CaseZero.axis_ge D,h]
    · left;linarith only [CaseZero.axis_ge D,h]
  rcases mul_neg_iff.mp opp with ⟨hd,he⟩|⟨hd,he⟩
  · rw [abs_of_pos hd] at l sizes
    rw [abs_of_neg he] at g sizes
    have a' : 0 < D.v.K 1 0 + -w.v.x → 0 ≤ D.v.K 1 0 + -r.v.x := c
    have b' : D.v.K 1 0 - -w.v.x < 0 → D.v.K 1 0 - -r.v.x ≤ 0 := by
      rw [sub_neg_eq_add,sub_neg_eq_add]
      exact d
    obtain ⟨u₁,u₂,u₃⟩ := spend_pair (d := -u.v.x) (by rw [neg_neg];exact l)
      g (neg_neg_of_pos hd) (by linarith only [t]) a' b' n (by simpa only [neg_neg] using p) pos.symm
    have e := j.join su sv q.ux (q.floor cx).1 u₂ u₁
    linarith only [e,u₃,q.wv,cx,sizes]
  · rw [abs_of_neg hd] at l sizes
    rw [abs_of_pos he] at g sizes
    obtain ⟨u₁,u₂,u₃⟩ := spend_pair l g hd t a b p n pos
    have e := j.join su sv q.ux (q.floor cx).1 u₁ u₂
    linarith only [e,u₃,q.wv,cx,sizes]

end Quartet

end MaxFive.TwinDup
end
end

/- TwinDupTail -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup


variable {D : Model} {u v w r : Site}

theorem Quartet.last (q : Quartet D u v w r 0 0 D.L 0) (ex : D.Exact)
    (j : Junction D u v (-1)) : False := by
  have chg := q.changes (by
    intro x y
    right
    simp)
  obtain ⟨cx,cy⟩ := q.tail_pos ex
  obtain ⟨signs,d,a⟩ := q.mixed ex cx cy
  rcases signs with ⟨p,n⟩|⟨n,p⟩
  · obtain ⟨l,g⟩ := q.tilt chg p n cx d
    exact q.close_negative chg j p n cx d l g
  · obtain ⟨l,g⟩ := q.mixed_swap.tilt chg.swap p n cy a
    exact q.mixed_swap.close_negative chg.swap j.swap p n cy a l g


end MaxFive.TwinDup
end
end

/- CaseSpareHook -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup


def SpareHook (D : Model) (u v : Site) : Prop :=
  D.u.s = 1 → D.v.s = -1 → D.u.b.x - v.u.x > 1 → 2*D.v.b.x = u.v.x + v.v.x

def SpareSeams (D : Model) (u v : Site) : Prop :=
  SpareHook D u v ∧ SpareHook D.swap u.swap v.swap

end MaxFive.TwinDup
end
end

/- CaseSpare -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

variable {D : Model} {u v w r : Site} {U V W R : Bi}

lemma spare_distance {d e a : ℝ} (h : 0 ≤ a) (l : |e| = |d| + a) (g : a < |e-d|) :
    |e-d| = |e| + |d| := by
  rcases le_total 0 d with hd|hd <;> rcases le_total 0 e with he|he
  · rw [abs_of_nonneg hd,abs_of_nonneg he] at l
    rw [show e-d = a by linarith only [l],abs_of_nonneg h] at g
    exact (lt_irrefl _ g).elim
  · rw [abs_of_nonpos (sub_nonpos.mpr (he.trans hd)),abs_of_nonpos he,abs_of_nonneg hd]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (hd.trans he)),abs_of_nonneg he,abs_of_nonpos hd]
    ring
  · rw [abs_of_nonpos hd,abs_of_nonpos he] at l
    rw [show e-d = -a by linarith only [l],abs_neg,abs_of_nonneg h] at g
    exact (lt_irrefl _ g).elim

lemma spare_radius {a b d e : ℝ} (D : Model) (ha : 0 ≤ a)
    (m : radius D e = radius D d + a) (n : radius D (b-e) + a < radius D (b-d)) :
    radius D d + a < radius D (b-d) := by
  by_contra! bad
  have t : radius D (b-e) < radius D d := by linarith only [n,bad]
  have x : |D.v.K 1 0| < radius D d := (radius_ge _ _).trans_lt t
  have y : |D.v.K 1 0| < radius D e := by linarith only [x,ha,m]
  have z : |D.v.K 1 0| < radius D (b-d) := by linarith only [radius_ge D (b-e),ha,n]
  have cut (r : ℝ) (u : |D.v.K 1 0| < radius D r) : radius D r = |r| :=
    max_eq_right ((lt_max_iff.mp u).resolve_left (lt_irrefl _)).le
  rw [cut _ x,cut _ y] at m
  rw [cut _ x,cut _ z] at bad
  rw [cut _ z] at n
  have l : a < |e-d| := by
    linarith only [n,radius_ge_abs D (b-e),abs_sub_le b e d]
  have h := abs_sub_le e b d
  rw [abs_sub_comm e b,spare_distance ha m l] at h
  linarith only [h,n,m,bad,radius_ge_abs D (b-e)]

namespace Quartet
variable (q : Quartet D u v w r 0 0 0 D.L)
include q

lemma minus_swap : Quartet D.swap u.swap v.swap w.swap r.swap 0 0 0 D.swap.L := by
  rw [← D.L_swap]
  exact q.swap

lemma minus_target : SpareTarget D 0 0 0 D.L := by intro x y;simp

lemma minus_equal (ex : D.Exact) (s : D.u.s = D.v.s) : False := by
  have c := q.same_small rfl rfl ex s
  have d : v.v.y = 0 := q.minus_swap.same_small rfl rfl ex.swap s.symm
  obtain ⟨e,f⟩ := q.flip_off (q.changes q.minus_target.gap) c rfl rfl
  have du := q.du.dry D
  have dv := spare_dry_opp q.hv q.hu du (by rw [q.ux,c,neg_zero]) f e
    (by rw [du.vy q.hu,d,neg_zero])
  exact case_zero_dry_pair ex q.hu q.hv q.hw q.hr q.huw q.hvr du dv
    q.tw q.tr (.inl q.nw) (.inr (.inl q.nv))

lemma minus_mixed (s : D.u.s=1) (t : D.v.s= -1) (hook : SpareHook D u v) : False := by
  have g := q.slope q.minus_target (.inr s)
  have p := q.sum_v s
  have n := q.sum_neg q.hr q.nr
  have e := q.sum_w rfl rfl
  simp only [Pi.zero_apply,add_zero,sub_zero,t] at p n e
  have m : radius D v.v.x = radius D u.v.x + v.u.x := by linarith only [p]
  have h : radius D r.v.x + v.u.x < radius D w.v.x := by
    linarith only [g,n,e,q.charge_delta s]
  have z := h
  rw [q.rv,q.wv] at z
  have u₁ := spare_radius D q.hv.u_nonneg m z
  rw [← q.wv] at u₁
  have l : v.u.x < charge D D.u.b.x := by linarith only [u₁,e]
  have a := q.big_of_charge s (q.hv.u_nonneg.trans_lt l)
  have b := hook s t (by linarith only [a,l])
  have o : w.v.x = -r.v.x := by rw [q.wv,q.rv];linarith only [b]
  rw [o,radius,radius,abs_neg] at h
  linarith only [h,q.hv.u_nonneg]

theorem spare_minus (ex : D.Exact) (seam : SpareSeams D u v) : False := by
  rcases D.u.sign with a|a <;> rcases D.v.sign with b|b
  · exact q.minus_equal ex (a.trans b.symm)
  · exact q.minus_mixed a b seam.1
  · exact q.minus_swap.minus_mixed b a seam.2
  · exact q.minus_equal ex (a.trans b.symm)

end Quartet

theorem case_spare {M P : Bi} (ex : D.Exact) (hu : Fit D u 0) (hv : Fit D v M)
    (hw : Fit D w 0) (hr : Fit D r P) (shape : (M=D.L ∧ P=0) ∨ (M=0 ∧ P=D.L))
    (huw : Pair D u w) (hvr : Pair D v r) (du : Dual u) (tv : 0<v.T) (nv : v.N=0)
    (tw : w.T=0) (nw : 0<w.N) (tr : r.T=0) (nr : 0<r.N)
    (seam : P = D.L → SpareSeams D u v) : False := by
  have q : Quartet D u v w r 0 M 0 P := ⟨hu,hv,hw,hr,huw,hvr,du,tv,nv,tw,nw,tr,nr⟩
  rcases shape with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b] at q
    exact q.spare_plus ex
  · rw [a,b] at q
    exact q.spare_minus ex (seam b)

end MaxFive.TwinDup
end
end

/- CaseGammaOrder -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

namespace Gamma

private lemma down {k t a b : ℝ} (h : k ≤ t) (e : a ≤ b) :
    rel (t+a) - rel (t+b) ≤ rel (k+a) - rel (k+b) := by
  have g (z : ℝ) : rel (z+b) - rel (z+a) =
      (b-a) * clip ((z+(a+b)/2)/|b-a|) := by
    rw [← step_eq,step,show z+(a+b)/2+(b-a)/2=z+b by ring,
      show z+(a+b)/2-(b-a)/2=z+a by ring]
  have q := mul_le_mul_of_nonneg_left (clip_mono
    (div_le_div_of_nonneg_right (show k+(a+b)/2 ≤ t+(a+b)/2 by linarith only [h])
      (abs_nonneg (b-a)))) (sub_nonneg.mpr e)
  rw [← g k,← g t] at q
  linarith only [q]

private lemma opposite {k t a b : ℝ}
    (p : rel (k+a)-rel (k+b) < rel (t+a)-rel (t+b))
    (q : rel (k+ -a)-rel (k+ -b) < rel (t+ -a)-rel (t+ -b)) : False := by
  rcases le_total k t with h|h <;> rcases le_total a b with e|e
  · exact p.not_ge (down h e)
  · exact q.not_ge (down h (neg_le_neg e))
  · linarith only [q,down h (neg_le_neg e)]
  · linarith only [p,down h e]

private lemma ramp_pos {l : ℝ} (h : 0 < l) :
    rel (-1+l) - rel (-1) < rel (0+l) - rel 0 := by
  rw [zero_add,rel_of_nonneg h.le,rel_of_nonpos (by norm_num : (-1:ℝ) ≤ 0),
    rel_of_nonpos (le_refl 0),sub_zero,sub_zero]
  exact max_lt h (by linarith only)

/-- A pair of opposite shifts cannot produce two simultaneous strict rises. -/
lemma ramps {l m c d a b : ℝ} {K : ℝ → ℝ} (h : ∀ r : ℝ,
    rel (r+l) - rel r = c + (rel (K r+a) - rel (K r+b)) ∧
    rel (-r+m) - rel (-r) = d + (rel (K r+ -a) - rel (K r+ -b))) :
    0 ≤ l*m := by
  have neg {z : ℝ} (hz : z < 0) : rel (1+z) - rel 1 < rel (0+z) - rel 0 := by
    rw [zero_add,rel_of_nonpos hz.le,rel_of_nonneg zero_le_one,
      rel_of_nonpos (le_refl 0),sub_zero,sub_neg]
    exact max_lt zero_lt_one (by linarith only [hz])
  have no (r s : ℝ) (p : rel (r+l) - rel r < rel (s+l) - rel s)
      (q : rel (-r+m) - rel (-r) < rel (-s+m) - rel (-s)) : False := by
    rw [(h r).1,(h s).1] at p
    rw [(h r).2,(h s).2] at q
    exact opposite (lt_of_add_lt_add_left p) (lt_of_add_lt_add_left q)
  by_contra! e
  rcases mul_neg_iff.mp e with ⟨p,q⟩ | ⟨p,q⟩
  · exact no (-1) 0 (ramp_pos p) (by simpa only [neg_neg,neg_zero] using neg q)
  · exact no 1 0 (neg p) (by simpa only [neg_zero] using ramp_pos q)

lemma signs {D : Model} {y : ℝ} (e : 0 ≤ D.L 1 y * D.L (-1) (-y)) :
    D.X.at2 1 y * D.Z.at2 1 y ≤ 0 := by
  rw [Model.L,Model.L,Row.at2_neg,Row.at2_neg] at e
  have two : (0:ℝ) < 2 := by norm_num
  by_contra! f
  rcases mul_pos_iff.mp f with ⟨p,q⟩ | ⟨p,q⟩
  · exact (mul_neg_of_pos_of_neg
      (mul_pos two (p.trans_le (le_max_left _ _)))
      (mul_neg_of_pos_of_neg two (max_lt (neg_lt_zero.mpr p) (neg_lt_zero.mpr q)))).not_ge e
  · exact (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg two (max_lt p q))
      (mul_pos two ((neg_pos.mpr p).trans_le (le_max_left _ _)))).not_ge e

private lemma not_zero {p q : Row} (ind : p.det q ≠ 0)
    (h : ∀ᶠ y : ℝ in 𝓝 0, p.at2 1 y * q.at2 1 y ≤ 0) : p.x ≠ 0 := by
  intro ex
  have nz : p.y * q.at2 1 0 ≠ 0 := by
    rw [Row.at2_x]
    intro e
    apply ind
    rw [Row.det,ex,zero_mul,e,sub_self]
  have g : ∀ᶠ y : ℝ in 𝓝 0, y*(p.y*q.at2 1 y) ≤ 0 := by
    filter_upwards [h] with y hy
    rw [show p.at2 1 y = y*p.y by unfold Row.at2;rw [ex];ring,mul_assoc] at hy
    exact hy
  have c : Continuous (fun y : ℝ => p.y*q.at2 1 y) := by unfold Row.at2;fun_prop
  rcases nz.lt_or_gt with e|e
  · have ep : ∀ᶠ y : ℝ in 𝓝[<] 0, y < 0 := eventually_mem_nhdsWithin
    obtain ⟨y,hy,ys,yg⟩ := (ep.and
      (((c.continuousAt.eventually_lt_const e).and g).filter_mono nhdsWithin_le_nhds)).exists
    exact (mul_pos_of_neg_of_neg hy ys).not_ge yg
  · have ep : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := eventually_mem_nhdsWithin
    obtain ⟨y,hy,ys,yg⟩ := (ep.and
      (((c.continuousAt.eventually_const_lt e).and g).filter_mono nhdsWithin_le_nhds)).exists
    exact (mul_pos hy ys).not_ge yg

lemma strict {D : Model} (h : ∀ᶠ y : ℝ in 𝓝 0, D.X.at2 1 y * D.Z.at2 1 y ≤ 0) :
    0 < D.L 1 0 ∧ 0 < D.L (-1) 0 := by
  have hx := not_zero D.ind h
  have hz : D.Z.x ≠ 0 := by
    apply not_zero (q := D.X)
    · intro e
      apply D.ind
      unfold Row.det at *
      linarith only [e]
    · filter_upwards [h] with y hy
      rwa [mul_comm]
  have e := h.self_of_nhds
  rw [Row.at2_x,Row.at2_x] at e
  have j : D.L (-1) 0 = 2*max (-D.X.x) (-D.Z.x) := by
    simp [Model.L,Row.at2]
  rw [j,Model.L,Row.at2_x,Row.at2_x]
  have two : (0:ℝ) < 2 := by norm_num
  rcases hx.lt_or_gt with p|p <;> rcases hz.lt_or_gt with q|q
  · exact ((mul_pos_of_neg_of_neg p q).not_ge e).elim
  · exact ⟨mul_pos two (q.trans_le (le_max_right _ _)),
      mul_pos two ((neg_pos.mpr p).trans_le (le_max_left _ _))⟩
  · exact ⟨mul_pos two (p.trans_le (le_max_left _ _)),
      mul_pos two ((neg_pos.mpr q).trans_le (le_max_right _ _))⟩
  · exact ((mul_pos p q).not_ge e).elim

end Gamma

end MaxFive.TwinDup
end
end

/- CaseGammaNear -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

namespace Gamma

private lemma bound (x k : ℝ) : step x k ≤ |x| := by
  rw [step_eq]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (clip_nonneg _)).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (clip_le (k/|x|)) (abs_nonneg x))

variable {D : Model} {u v : Site}

private lemma front {i : Arm} (s : i.s = 1) {a b k : ℝ}
    (e : 1 < b-2*a) (lo : -1/2 < k+a) (hi : k+ -a < 1/2) :
    swing i (-1) k b a 1 = b-2*a-1 ∧ swing i (-1) k (-b) (-a) (-1) = 0 := by
  unfold swing
  rw [s]
  constructor
  · rw [rel_of_nonneg (by linarith only [lo,e]),rel_of_nonneg (by linarith only [lo])]
    ring
  · rw [rel_of_nonpos (by linarith only [hi,e]),rel_of_nonpos (by linarith only [hi])]
    ring

private lemma back {i : Arm} (s : i.s = -1) (a b k y : ℝ) :
    swing i (-1) k b a y = rel (k+(a-y/2)) - rel (k+(b-a+y/2)) ∧
    swing i (-1) k (-b) (-a) (-y) =
      rel (k+ -(a-y/2)) - rel (k+ -(b-a+y/2)) := by
  unfold swing
  rw [s]
  constructor <;> ring_nf

/-- The lower bound on the two directions keeps the first pair strictly
active on one side and strictly inactive on the other, uniformly in r. -/
private lemma limits (j : Junction D u v (-1)) (r y : ℝ)
    (p : |y| < D.u.θ + D.v.θ*y) (n : |y| < 1 - (D.u.θ + D.v.θ*y)) :
    -1/2 < j.J r 1 y + mid u.u v.u 1 y ∧ j.J r 1 y + -mid u.u v.u 1 y < 1/2 := by
  have e := j.low r 1 y
  have f := j.low (-r) (-1) (-y)
  rw [j.eu,mid_neg] at f
  constructor
  · have a : 0 < step 1 (j.J r 1 y + mid u.u v.u 1 y) := by
      linarith only [p,e,bound y (j.K r 1 y + mid u.v v.v 1 y)]
    by_contra! t
    rw [step_eq,abs_one,div_one,clip_bot t,mul_zero] at a
    exact lt_irrefl _ a
  · have z := bound (-y) (j.K (-r) (-1) (-y) + mid u.v v.v (-1) (-y))
    rw [abs_neg] at z
    have a : -1 < step (-1) (j.J r 1 y + -mid u.u v.u 1 y) := by
      linarith only [n,f,z]
    by_contra! t
    rw [step_eq,abs_neg,abs_one,div_one,clip_top t,mul_one] at a
    exact lt_irrefl _ a

private lemma pair (j : Junction D u v (-1)) (su : D.u.s = 1) (sv : D.v.s = -1)
    (y : ℝ) (p : |y| < D.u.θ + D.v.θ*y) (n : |y| < 1-(D.u.θ + D.v.θ*y))
    (wide : 1 < D.u.b.at2 1 y - 2*mid u.u v.u 1 y) : 0 ≤ D.L 1 y * D.L (-1) (-y) := by
  apply ramps (K := fun r => j.K r 1 y)
    (c := j.C 1 y + (D.u.b.at2 1 y - 2*mid u.u v.u 1 y - 1)) (d := j.C (-1) (-y))
    (a := mid u.v v.v 1 y - y/2) (b := D.v.b.at2 1 y - mid u.v v.v 1 y + y/2)
  intro r
  obtain ⟨lo,hi⟩ := limits j r y p n
  obtain ⟨e,f⟩ := front su wide lo hi
  obtain ⟨g,h⟩ := back sv (mid u.v v.v 1 y) (D.v.b.at2 1 y) (j.K r 1 y) y
  constructor
  · rw [j.rise,e,g]
  · rw [j.rise,j.eu,j.ev,Row.at2_neg,Row.at2_neg,mid_neg,mid_neg,f,h,add_zero]

lemma both (j : Junction D u v (-1)) (su : D.u.s = 1) (sv : D.v.s = -1)
    (ux : u.u.x = 0) (wide : 1 < D.u.b.x-v.u.x) :
    0 < D.L 1 0 ∧ 0 < D.L (-1) 0 := by
  have c : Continuous (fun y : ℝ => D.u.θ + D.v.θ*y - |y|) := by fun_prop
  have d : Continuous (fun y : ℝ => 1 - (D.u.θ + D.v.θ*y) - |y|) := by fun_prop
  have e : Continuous (fun y : ℝ => D.u.b.at2 1 y - 2*mid u.u v.u 1 y) := by
    unfold mid Row.at2
    fun_prop
  have cp : 0 < D.u.θ + D.v.θ*0 - |(0:ℝ)| := by simpa using D.u.lo
  have dp : 0 < 1 - (D.u.θ + D.v.θ*0) - |(0:ℝ)| := by simpa using sub_pos.mpr D.u.hi
  have ep : 1 < D.u.b.at2 1 0 - 2*mid u.u v.u 1 0 := by
    rw [Row.at2_x,mid_x,ux]
    linarith only [wide]
  apply strict
  filter_upwards [c.continuousAt.eventually_const_lt cp,d.continuousAt.eventually_const_lt dp,
    e.continuousAt.eventually_const_lt ep] with y h k l
  exact signs (pair j su sv y (sub_pos.mp h) (sub_pos.mp k) l)

end Gamma

end MaxFive.TwinDup
end
end

/- CaseGamma -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

variable {D : Model} {u v w r : Site}

theorem Junction.spare (j : Junction D u v (-1)) (ux : u.u.x = 0) : SpareHook D u v := by
  intro su sv wide
  obtain ⟨pl,pr⟩ := Gamma.both j su sv ux wide
  exact j.join su sv ux (max_le (D.u.hi.le.trans wide.le)
    (by linarith only [D.u.lo,wide])) pl pr

/-- Both choices of the positive arm give the seam relation. -/
theorem case_gamma (q : Quartet D u v w r 0 0 0 D.L) (j : Junction D u v (-1)) :
    SpareSeams D u v :=
  ⟨j.spare q.ux,j.swap.spare q.swap.ux⟩

end MaxFive.TwinDup
end
end

/- CaseCrossBlank -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

namespace Cross
variable {D : Model} {z w : Site}

lemma blank_axis (hz : Fit D z D.L) (hw : Fit D w 0) (dz : Dry D z)
    (ez : z.v.x=0) (ew : w.u.x=0) :
    D.L 1 0 + D.L (-1) 0 =
      D.v.s * (|D.v.K 1 0| - max |D.v.K 1 0| |w.v.x|) := by
  obtain ⟨a,b⟩ := hw.axis
  rw [ew,(dz.axis hz).2,show D.u.θ-1/2+1/2-D.u.θ=0 by ring,zero_add,
    min_eq_right (sub_pos.mpr D.u.hi).le,Model.f] at a
  rw [ew,(dz.axis hz).2,show D.u.θ-1/2+1/2-D.u.θ=0 by ring,sub_zero,
    min_eq_right D.u.lo.le,Model.f] at b
  have p : D.A w 1 0=0 := by linarith only [a,D.A_nonneg w 1 0,D.B_nonneg w 1 0]
  have n : D.A w (-1) 0=0 := by linarith only [b,D.A_nonneg w (-1) 0,D.B_nonneg w (-1) 0]
  have u := hz.sum_pos 1 0
  have v := hw.sum_pos 1 0
  simp only [Row.at2_x,(dz.axis hz).1,ew,neg_zero,dz.A,p,n,mul_zero,zero_div,add_zero,
    Pi.zero_apply,ez,abs_zero,max_eq_left (abs_nonneg (D.v.K 1 0))] at u v
  linarith only [u,v]

lemma blank_local (hz : Fit D z D.L) (hw : Fit D w 0) (dz : Dry D z)
    (ez : z.v.x=0) (ew : w.u.x=0) (l : |D.v.K 1 0| < |w.v.x|) :
    ∀ᶠ y : ℝ in 𝓝[≠] 0, D.v.K 1 y = 0 ∧ D.A w 1 y = 0 ∧ D.A w (-1) (-y) = 0 := by
  obtain ⟨a,b,h⟩ : ∃ a b : ℝ, a+b=1 ∧ ∀ᶠ y : ℝ in 𝓝[≠] 0,
      D.v.rho w.v 1 y y = a ∧ D.v.rho w.v (-1) (-y) (-y) = b := by
    rcases lt_abs.mp l with p|p
    · refine ⟨1,0,by norm_num,?_⟩
      filter_upwards [D.v.ends w.v] with y e
      exact ⟨e.1 (by linarith only [p,neg_le_abs (D.v.K 1 0)]),
        e.2.2.2 (by linarith only [p,le_abs_self (D.v.K 1 0)])⟩
    · refine ⟨0,1,by norm_num,?_⟩
      filter_upwards [D.v.ends w.v] with y e
      exact ⟨e.2.1 (by linarith only [p,le_abs_self (D.v.K 1 0)]),
        e.2.2.1 (by linarith only [p,neg_le_abs (D.v.K 1 0)])⟩
  have v := (hw.near ew (dz.axis hz).2).filter_mono
    (show 𝓝[≠] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  have s : ∀ᶠ y : ℝ in 𝓝[≠] 0,
      D.f w 1 y + D.f w (-1) (-y) = (2*w.u.y+a-b)*y := by
    filter_upwards [v,h.2] with y e q
    rw [e.1,e.2,q.1,q.2];ring
  have m : 2*w.u.y+a-b = 0 := linear_zero (by
    filter_upwards [s] with y e
    rw [← e];exact add_nonneg (D.f_nonneg _ _ _) (D.f_nonneg _ _ _))
  have n : ∀ᶠ y : ℝ in 𝓝[≠] 0, y ≠ 0 := eventually_mem_nhdsWithin
  filter_upwards [n,s,v,h.2,dz.near hz] with y hy e t q o
  rw [m,zero_mul] at e
  have p : D.f w 1 y=0 := by linarith only [e,D.f_nonneg w 1 y,D.f_nonneg w (-1) (-y)]
  have f : D.f w (-1) (-y)=0 := by linarith only [e,p]
  have u := t.1
  have g := t.2
  rw [p,q.1] at u
  rw [f,q.2] at g
  have r := o.2
  rw [rho_symm _ ez (dz.vy hz)] at r
  have k : D.v.rho z.v 1 y y = 1/2 := by
    apply mul_left_cancel₀ hy
    linarith only [u,g,r,congrArg (fun x => y*x) h.1]
  simp only [Arm.rho,Arm.center,Row.at2,ez,dz.vy hz,zero_mul,add_zero] at k
  rw [Model.f] at p f
  exact ⟨(div_eq_zero_iff.mp (clip_half k)).resolve_right (abs_ne_zero.mpr hy),
    by linarith only [p,D.A_nonneg w 1 y,D.B_nonneg w 1 y],
    by linarith only [f,D.A_nonneg w (-1) (-y),D.B_nonneg w (-1) (-y)]⟩

lemma blank_head (i : Arm) (p : Row) (e : p.x=0) (k : i.K 1 0=i.θ-1/2) :
    ∀ᶠ y : ℝ in 𝓝 0,
      max |i.K 1 y| |p.at2 1 y+i.s*1/2| = 1/2+i.s*p.y*y := by
  filter_upwards [i.near_mid p k] with y h
  obtain ⟨a,b⟩ := abs_lt.mp h.1
  obtain ⟨c,d⟩ := abs_lt.mp h.2
  simp only [Row.at2,e,zero_add,mul_one]
  rcases i.sign with s|s
  · have t : |i.K 1 y| ≤ p.y*y+1/2 := abs_le.mpr (by constructor <;> linarith only [a,d])
    rw [s,abs_of_nonneg ((abs_nonneg _).trans t),max_eq_right t];ring
  · have t : |i.K 1 y| ≤ -(p.y*y+ -1/2) := abs_le.mpr (by constructor <;> linarith only [b,c])
    rw [s,abs_of_nonpos (neg_nonneg.mp ((abs_nonneg _).trans t)),max_eq_right t];ring

lemma blank_radial (hz : Fit D z D.L) (hw : Fit D w 0) (dz : Dry D z)
    (ez : z.v.x=0) (ew : w.u.x=0) (l : |D.v.K 1 0| < |w.v.x|) :
    ∀ᶠ y : ℝ in 𝓝[≠] 0,
      D.L 1 y + D.L (-1) (-y) =
        D.u.s * (D.u.s*z.u.y*y-D.u.s*w.u.y*y) +
        D.v.s * (|D.v.s/2*y| - |w.v.x+(w.v.y+D.v.s/2)*y|) := by
  obtain ⟨a,k⟩ := dz.axis hz
  filter_upwards [blank_local hz hw dz ez ew l,
    (blank_head D.u z.u a k).filter_mono nhdsWithin_le_nhds,
    (blank_head D.u w.u ew k).filter_mono nhdsWithin_le_nhds] with y e p q
  have u := hz.sum_pos 1 y
  have v := hw.sum_pos 1 y
  rw [p,dz.A,dz.A,e.1,abs_zero,max_eq_right (abs_nonneg _),
    show z.v.at2 1 y+D.v.s*y/2=D.v.s/2*y by rw [Row.at2,ez,dz.vy hz];ring] at u
  rw [q,e.2.1,e.2.2,e.1,abs_zero,max_eq_right (abs_nonneg _),
    show w.v.at2 1 y+D.v.s*y/2=w.v.x+(w.v.y+D.v.s/2)*y by rw [Row.at2];ring] at v
  simp only [Pi.zero_apply] at v
  linarith only [u,v]

end Cross

theorem cross_blank {D : Model} {z w : Site} (hz : Fit D z D.L) (hw : Fit D w 0)
    (dz : Dry D z) (ez : z.v.x=0) (ew : w.u.x=0)
    (e : D.L 1 0 + D.L (-1) 0 ≠ 0) : False := by
  have m := Cross.blank_axis hz hw dz ez ew
  have l : |D.v.K 1 0| < |w.v.x| := by
    by_contra! t
    rw [max_eq_left t,sub_self,mul_zero] at m
    exact e m
  have q := Cross.blank_local hz hw dz ez ew l
  have kz : D.v.K 1 0 = 0 := by
    by_contra n
    have t : ∀ᶠ y in 𝓝 (0:ℝ), D.v.K 1 y ≠ 0 :=
      D.v.cont.slope.continuousAt.eventually_ne n
    obtain ⟨y,a,b⟩ := (q.and (t.filter_mono nhdsWithin_le_nhds)).exists
    exact b a.1
  rw [max_eq_right l.le,kz,abs_zero] at m
  have n : w.v.x ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt l)
  have dn : Tendsto (fun y : ℝ => -y) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left
        (show 𝓝[≠] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    · filter_upwards [eventually_mem_nhdsWithin] with y hy
      exact neg_ne_zero.mpr (show y ≠ 0 from hy)
  have hn : ∀ᶠ y : ℝ in 𝓝[≠] 0, y ≠ 0 := eventually_mem_nhdsWithin
  have h := Cross.blank_radial hz hw dz ez ew l
  have g := ((flat_L e).and (small_abs n (w.v.y+D.v.s/2))).filter_mono
    (show 𝓝[≠] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  obtain ⟨y,hy,a,b,f,t⟩ := (hn.and (h.and ((dn.eventually h).and g))).exists
  rw [neg_neg,mul_neg (D.v.s/2),abs_neg] at b
  have r : D.v.s * |D.v.s/2*y| = 0 := by
    linarith only [a,b,m,f,congrArg (fun x => D.v.s*x) t]
  exact mul_ne_zero D.v.s_ne (abs_ne_zero.mpr
    (mul_ne_zero (div_ne_zero D.v.s_ne (by norm_num)) hy)) r

end MaxFive.TwinDup
end
end

/- CaseCrossFolded -/
section
noncomputable section
namespace MaxFive.TwinDup.Quartet

variable {D : Model} {u v w r : Site} (q : Quartet D u v w r D.L 0 0 0)
include q

lemma folded_swap : Quartet D.swap u.swap v.swap w.swap r.swap D.swap.L 0 0 0 := by
  rw [← D.L_swap]
  exact q.swap

lemma folded_changes : Changes u v := by
  apply q.changes
  intro x y
  right
  simp

lemma folded_c : v.u.x=0 := q.anti q.folded_changes rfl rfl

lemma folded_sum : 0 < D.L 1 0 + D.L (-1) 0 := by
  have c := q.folded_c
  have h : CaseZero.Frame D u w v r := ⟨q.hu,q.hw,q.hv,q.hr,q.huw,q.hvr⟩
  have a : CaseZero.AxisSum D u w v r := by
    intro x _
    have e : r.u.x = w.u.x := by rw [q.rx,q.wx0,c,sub_zero]
    simp only [Arm.neg,Arm.center,Row.at2,q.ux,c,e,mul_zero]
  have b : CaseZero.AxisB D v := by
    obtain ⟨p,n⟩ := q.hv.axis_mid q.ku
    rw [c,min_eq_right (sub_pos.mpr D.u.hi).le,Model.f,D.A_zero q.tv,zero_add] at p
    rw [c,min_eq_right D.u.lo.le,Model.f,D.A_zero q.tv,zero_add] at n
    rintro x (rfl|rfl)
    · exact p
    · exact n
  exact (CaseZero.slope h a (fun e _ => D.B_zero q.du.2 e 0)
    (fun e _ => D.B_zero q.nw e 0) b (fun e _ => D.B_zero q.nr e 0)).2.2

lemma folded_off : v.v.x = 0 := by
  have a : u.v.x ≠ 0 := fun e =>
    cross_blank q.hu q.hv (q.du.dry D) e q.folded_c q.folded_sum.ne'
  by_contra e
  have b := q.opp_off q.folded_changes q.folded_c a e
  have p := q.folded_swap.axis_zero q.folded_swap.folded_c
  have z : v.swap.v.x = -u.swap.v.x := b
  rw [z,abs_neg,sub_self,mul_zero] at p
  simp only [Pi.zero_apply,add_zero,zero_sub,neg_eq_zero] at p
  exact q.folded_swap.folded_sum.ne' p

theorem folded_direct : False := by
  have x : v.u.y = 0 := q.folded_swap.folded_off
  have y : v.v.y = 0 := q.folded_swap.folded_c
  exact dry_gap q.hu q.hv (q.du.dry D) (spare_dry_flat q.hv q.folded_c x q.folded_off y)

theorem folded (_ex : D.Exact) : False := q.folded_direct

end MaxFive.TwinDup.Quartet
end
end

/- TwinDupActive -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup


namespace Square
variable {D : Model} {y s w r : Site} (q : Square D y s w r)
include q

theorem active_pos (a : Carries y w) (b : Carries s r) (u : 0 < y.T) (v : 0 < s.T)
    (k : 0 < y.N ∨ 0 < s.N) : False := by
  obtain ⟨tw,nw⟩ := a.active q.first u q.hw.ht
  obtain ⟨tr,nr⟩ := b.active q.second v q.hr.ht
  rcases q.hy.hn.eq_or_lt with f|p
  · have d : Dual s := ⟨v,k.resolve_left fun l => l.ne f⟩
    have x : Quartet D s y r w D.L 0 0 0 :=
      ⟨q.hs,q.hy,q.hr,q.hw,q.sr,q.yw,d,u,f.symm,tr,nr,tw,nw⟩
    exact x.folded_direct
  rcases q.hs.hn.eq_or_lt with g|n
  · have x : Quartet D y s w r 0 D.L 0 0 :=
      ⟨q.hy,q.hs,q.hw,q.hr,q.yw,q.sr,⟨u,p⟩,v,g.symm,tw,nw,tr,nr⟩
    exact x.spare_plus q.ex
  exact q.positive ⟨u,p⟩ ⟨v,n⟩

theorem active_neg (a : Carries y w) (b : Carries r s) (u : 0 < y.T) (v : 0 < r.T)
    (k : 0 < y.N ∨ 0 < r.N) (j : Junction D y r (-1)) : False := by
  obtain ⟨tw,nw⟩ := a.active q.first u q.hw.ht
  obtain ⟨ts,ns⟩ := b.active (fun dr ds => q.second ds dr) v q.hs.ht
  rcases q.hy.hn.eq_or_lt with f|p
  · have d : Dual r := ⟨v,k.resolve_left fun l => l.ne f⟩
    have x : Quartet D r y s w 0 0 D.L 0 :=
      ⟨q.hr,q.hy,q.hs,q.hw,q.sr.symm,q.yw,d,u,f.symm,ts,ns,tw,nw⟩
    exact x.last q.ex j.symm
  rcases q.hr.hn.eq_or_lt with g|n
  · have x : Quartet D y r w s 0 0 0 D.L :=
      ⟨q.hy,q.hr,q.hw,q.hs,q.yw,q.sr.symm,⟨u,p⟩,v,g.symm,tw,nw,ts,ns⟩
    exact x.spare_minus q.ex (case_gamma x j)
  exact q.negative ⟨u,p⟩ ⟨v,n⟩ (.inl nw)

end Square

end MaxFive.TwinDup
end
end

/- CaseFramePlane -/
section
noncomputable section
namespace MaxFive.TwinDup

variable {m : Twin} {a b : ℝ} {C : Chart m.oddData}

/-- Coordinates on the transverse plane normalized by the two shifts. -/
structure Transverse {m : Twin} (C : Chart m.oddData) where
  I : Row
  J : Row
  wu : ∀ x y, m.u.w (C.y 0 0 (I.at2 x y) (J.at2 x y)) = x
  wv : ∀ x y, m.v.w (C.y 0 0 (I.at2 x y) (J.at2 x y)) = y

namespace Transverse

private theorem values (h : m.TwoInside a b) (ha : C.α = 1) (x y : ℝ) :
    ∃ p q : ℝ, p*m.u.w C.A + q*m.u.w C.B = x ∧ p*m.v.w C.A + q*m.v.w C.B = y := by
  obtain ⟨z,hu,hv⟩ := h.free x y
  obtain ⟨c,s,t,p,q,rfl⟩ := C.y_surjective z
  obtain ⟨eu,ev⟩ := (h.ker_iff _).mp ((C.y_mem ha s t 0 0).mpr ⟨rfl,rfl⟩)
  rw [C.y_decomp] at hu hv
  refine ⟨p,q,?_,?_⟩
  · simpa [m.u.w_unit,eu] using hu
  · simpa [m.v.w_unit,ev] using hv

theorem exists_of_two (h : m.TwoInside a b) (ha : C.α = 1) :
    Nonempty (Transverse C) := by
  obtain ⟨p,q,hu,hv⟩ := values h ha 1 0
  obtain ⟨r,s,ku,kv⟩ := values h ha 0 1
  refine ⟨⟨⟨p,r⟩,⟨q,s⟩,?_,?_⟩⟩
  · intro x y
    rw [C.y_decomp,C.y_zero]
    simp only [Row.at2,map_add,zero_add,map_smul,smul_eq_mul]
    linear_combination x*hu + y*ku
  · intro x y
    rw [C.y_decomp,C.y_zero]
    simp only [Row.at2,map_add,zero_add,map_smul,smul_eq_mul]
    linear_combination x*hv + y*kv

variable (P : Transverse C)

def vec (x y : ℝ) : X := C.y 0 0 (P.I.at2 x y) (P.J.at2 x y)

def row (l : Form X) : Row :=
  ⟨P.I.x*l C.A + P.J.x*l C.B, P.I.y*l C.A + P.J.y*l C.B⟩

theorem row_at (l : Form X) (x y : ℝ) : (P.row l).at2 x y = l (P.vec x y) := by
  rw [vec,C.y_decomp,C.y_zero]
  simp [row,Row.at2]
  ring

theorem u_at (x y : ℝ) : m.u.w (P.vec x y) = x := P.wu x y
theorem v_at (x y : ℝ) : m.v.w (P.vec x y) = y := P.wv x y

theorem d_at (h : m.TwoInside a b) (x y : ℝ) : m.D (P.vec x y) = -a*x-b*y := by
  rw [h.d,LinearMap.neg_apply,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,P.u_at,P.v_at,smul_eq_mul,smul_eq_mul]
  ring

theorem vec_neg (x y : ℝ) : P.vec (-x) (-y) = -P.vec x y := by
  simp only [vec,C.y_neg,neg_zero,Row.at2,mul_neg,← neg_add]

theorem continuous : Continuous (fun t : ℝ × ℝ => P.vec t.1 t.2) := by
  have e (x y : ℝ) : P.vec x y = P.I.at2 x y • C.A + P.J.at2 x y • C.B := by
    rw [vec,C.y_decomp,C.y_zero,zero_add]
  simp only [e,Row.at2]
  fun_prop

private theorem det_ne (r s : Row)
    (h : ∀ x y : ℝ, r.at2 x y = 0 → s.at2 x y = 0 → x = 0 ∧ y = 0) :
    r.det s ≠ 0 := by
  intro d
  rw [Row.det] at d
  have a := h r.y (-r.x) (by unfold Row.at2; ring)
    (by unfold Row.at2; linear_combination -d)
  have b := h s.y (-s.x) (by unfold Row.at2; linear_combination d)
    (by unfold Row.at2; ring)
  exact one_ne_zero (h 1 0 (by simp [Row.at2,neg_eq_zero.mp a.2])
    (by simp [Row.at2,neg_eq_zero.mp b.2])).1

theorem ind : P.I.det P.J ≠ 0 := by
  apply det_ne
  intro x y hi hj
  have e : P.vec x y = 0 := by rw [vec,hi,hj,C.y_zero]
  exact ⟨by rw [← P.u_at x y,e,map_zero],by rw [← P.v_at x y,e,map_zero]⟩

theorem free (h : m.TwoInside a b) : (P.row m.u.b).det (P.row m.v.b) ≠ 0 := by
  apply det_ne
  intro x y hu hv
  rw [P.row_at] at hu hv
  have e : P.vec x y ∈ m.oddData.V := by
    rw [m.oddData.mem_V]
    change m.u.signedB _ = 0 ∧ m.v.signedB _ = 0
    rw [m.u.signedB_apply,m.v.signedB_apply,hu,hv,mul_zero,mul_zero]
    exact ⟨rfl,rfl⟩
  simpa only [P.u_at,P.v_at] using (h.ker_iff _).mp e

theorem peakL {s t : ℝ} (hst : |t| < s) (x y : ℝ) :
    peakJet (C.y s t 0 0) (P.vec x y) = 2 * max (P.I.at2 x y) (P.J.at2 x y) := by
  have e : C.y s t 0 0 (C.π 0) = C.y s t 0 0 (C.π 4) := by rw [C.y0,C.y4]
  have g (i : Fin 5) (h0 : i ≠ C.π 0) (h4 : i ≠ C.π 4) :
      C.y s t 0 0 i < C.y s t 0 0 (C.π 0) := by
    obtain ⟨j,rfl⟩ := C.π.surjective i
    fin_cases j <;> simp [Chart.y,Chart.raw] at h0 h4 ⊢ <;>
      linarith only [hst,le_abs_self t,neg_le_abs t]
  simp only [peakJet_two e g,vec,C.y0,C.y4,zero_add,
    mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]

theorem peak0 {s t : ℝ} (hst : s < |t|) (x y : ℝ) :
    peakJet (C.y s t 0 0) (P.vec x y) = 0 := by
  obtain ⟨i,hi,ei⟩ := peakJet_at (C.y s t 0 0) (P.vec x y)
  have e : s < peak5 (C.y s t 0 0) := by
    rw [C.peak_y]
    exact hst.trans_le (le_max_right _ _)
  have k : s < C.y s t 0 0 i := e.trans_eq hi.symm
  rw [ei,vec]
  obtain ⟨j,rfl⟩ := C.π.surjective i
  fin_cases j <;> simp [Chart.y,Chart.raw] at k ⊢

end Transverse
end MaxFive.TwinDup
end
end


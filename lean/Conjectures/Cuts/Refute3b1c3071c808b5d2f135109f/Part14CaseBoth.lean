import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part13TwoSamples

/- CaseBoth -/
section
noncomputable section
namespace MaxFive.TwinDup

namespace Both

variable {D : Model} {u v w r : Site}

private lemma agree (i : Arm) (p q : Row) (x y z : ℝ)
    (hx : p.at2 x y - q.at2 x y = i.s*z) :
    i.neg p x y z = i.pos q x y z := by
  rw [Arm.neg,Arm.pos,Arm.center,Arm.center]
  congr 2
  linarith only [hx]

namespace Data

variable (h : Data D u v w r)
include h

lemma orientation : (u.u.y = 1/2 ∧ u.v.x = -(1/2)) ∨
    (u.u.y = -(1/2) ∧ u.v.x = 1/2) := by
  have a := h.du.off_strict h.hu h.small
  have n : u.u.y ≠ 0 := fun e => h.dn ((h.du.off_zero h.hu).mpr e)
  have d : |u.v.x| = 1/2 :=
    h.du.swap.opposite_half h.hu.swap h.dv.swap h.hv.swap h.opposite.1 n
  rcases le_total 0 u.v.x with e | e
  · rw [abs_of_nonneg e] at d
    rw [abs_of_nonpos ((h.du.off_sign h.hu).1 e)] at a
    exact Or.inr ⟨by linarith only [a],d⟩
  · rw [abs_of_nonpos e] at d
    rw [abs_of_nonneg ((h.du.off_sign h.hu).2 e)] at a
    exact Or.inl ⟨a,by linarith only [d]⟩

lemma diagonal {σ : ℝ} (hs : σ=1 ∨ σ= -1) :
    ∃ y : ℝ, u.u.at2 1 y - v.u.at2 1 y = σ*(D.u.s*1) ∧
      u.v.at2 1 y - v.v.at2 1 y = σ*(D.v.s*y) := by
  refine ⟨2*u.u.y*σ*D.u.s,?_⟩
  simp only [Row.at2,h.ux,h.vx,h.du.vy h.hu,h.dv.vy h.hv,h.opposite.1,
    h.opposite.2,h.signs]
  rcases h.orientation with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases hs with c | c <;>
    rcases D.u.sign with d | d <;> norm_num [a,b,c,d]

lemma zero_forward (tw : 0 < w.T) (nr : 0 < r.N) (x y : ℝ)
    (a : u.u.at2 x y - v.u.at2 x y = D.u.s*x)
    (b : u.v.at2 x y - v.v.at2 x y = D.v.s*y) : D.L x y = 0 := by
  have p := h.hu.minus x y
  have q := h.hv.plus x y
  have g := h.hw.plus x y
  have j := h.hr.minus x y
  rw [h.du.B,agree D.u u.u v.u x y x a,agree D.v u.v v.v x y y b] at p
  rw [h.dv.A] at q
  rw [D.A_zero tw] at g
  rw [D.B_zero nr,
    agree D.u r.u w.u x y x (by linarith only [h.uw.u x y,h.vr.u x y,a]),
    agree D.v r.v w.v x y y (by linarith only [h.uw.v x y,h.vr.v x y,b])] at j
  simp only [Pi.zero_apply] at p q g
  linarith only [p,q,g,j,h.uw.r x y,h.vr.r x y]

lemma zero_reverse (nw : 0 < w.N) (tr : 0 < r.T) (x y : ℝ)
    (a : v.u.at2 x y - u.u.at2 x y = D.u.s*x)
    (b : v.v.at2 x y - u.v.at2 x y = D.v.s*y) : D.L x y = 0 := by
  have p := h.hu.plus x y
  have q := h.hv.minus x y
  have g := h.hw.minus x y
  have j := h.hr.plus x y
  rw [h.du.A] at p
  rw [h.dv.B,agree D.u v.u u.u x y x a,agree D.v v.v u.v x y y b] at q
  rw [D.B_zero nw,
    agree D.u w.u r.u x y x (by linarith only [h.uw.u x y,h.vr.u x y,a]),
    agree D.v w.v r.v x y y (by linarith only [h.uw.v x y,h.vr.v x y,b])] at g
  rw [D.A_zero tr] at j
  simp only [Pi.zero_apply] at p q g
  linarith only [p,q,g,j,h.uw.r x y,h.vr.r x y]

lemma impossible : False := by
  rcases h.fork with ⟨tw,_,_,nr⟩ | ⟨_,nw,tr,_⟩
  · obtain ⟨y,a,b⟩ := h.diagonal (Or.inl rfl)
    rw [one_mul] at a b
    have p := h.zero_forward tw nr 1 y a b
    have n := h.zero_forward tw nr (-1) (-y)
      (by rw [Row.at2_neg,Row.at2_neg]; linarith only [a])
      (by rw [Row.at2_neg,Row.at2_neg]; linarith only [b])
    exact one_ne_zero (D.both_zeros p n).1
  · obtain ⟨y,a,b⟩ := h.diagonal (Or.inr rfl)
    have p := h.zero_reverse nw tr 1 y (by linarith only [a]) (by linarith only [b])
    have n := h.zero_reverse nw tr (-1) (-y)
      (by rw [Row.at2_neg,Row.at2_neg]; linarith only [a])
      (by rw [Row.at2_neg,Row.at2_neg]; linarith only [b])
    exact one_ne_zero (D.both_zeros p n).1

end Data
end Both

theorem case_both {D : Model} {u v w r : Site}
    (ex : D.Exact) (hu : Fit D u 0) (hv : Fit D v 0) (hw : Fit D w 0) (hr : Fit D r D.L)
    (huw : Pair D u w) (hvr : Pair D v r) (du : Dual u) (dv : Dual v)
    (fork : (0<w.T ∧ w.N=0 ∧ r.T=0 ∧ 0<r.N) ∨ (w.T=0 ∧ 0<w.N ∧ 0<r.T ∧ r.N=0)) :
    False :=
  Both.Data.impossible ⟨ex,hu,hv,hw,hr,huw,hvr,du.dry D,dv.dry D,fork⟩

end MaxFive.TwinDup
end
end

/- CaseCrossWidth -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.Cross

variable {D : Model} {u v w r : Site}

def Width (i : Arm) (p : Row) (x y z : ℝ) :=
  i.neg p x y z + i.neg p (-x) (-y) (-z)

lemma width_val (i : Arm) (p : Row) (x y z : ℝ) :
    Width i p x y z = i.s * (i.K x y + max |i.K x y| |p.at2 x y - i.s*z/2|) := by
  simp only [Width,Arm.neg,Arm.center,i.even x y,Row.at2_neg,← mul_add]
  rw [← rel_even,show i.K x y + -p.at2 x y - i.s * -z / 2 =
    i.K x y - (p.at2 x y - i.s*z/2) by ring,
    show i.K x y + p.at2 x y - i.s*z/2 = i.K x y + (p.at2 x y - i.s*z/2) by ring]

lemma even_width {M : Bi} (hu : Fit D u M) (hz : ∀ x y, D.B u x y = 0) (x y : ℝ) :
    M x y + M (-x) (-y) = 2*D.H x y + Width D.u u.u x y x + Width D.v u.v x y y := by
  rw [hu.minus,hu.minus,hz,hz,D.h_even,Row.at2_neg,Row.at2_neg,Width,Width]
  ring

lemma radial (D : Model) (x y : ℝ) :
    D.L x y + D.L (-x) (-y) = 2*|D.X.at2 x y - D.Z.at2 x y| := by
  simp only [Model.L,Row.at2_neg]
  rcases le_total (D.X.at2 x y) (D.Z.at2 x y) with e|e
  · rw [max_eq_right e,max_eq_left (neg_le_neg e),abs_of_nonpos (sub_nonpos.mpr e)]
    ring
  · rw [max_eq_left e,max_eq_right (neg_le_neg e),abs_of_nonneg (sub_nonneg.mpr e)]
    ring

def charge (D : Model) :=
  D.u.s * (max |D.u.K 1 0| |D.u.b.x - D.u.s/2| - 1/2)

namespace Block

lemma compare_width (h : Block D u v w r) (x y : ℝ) :
    2*|D.X.at2 x y - D.Z.at2 x y| =
     (Width D.u r.u x y x - Width D.u w.u x y x) +
     (Width D.v r.v x y y - Width D.v w.v x y y) := by
  have a := even_width h.hw (D.B_zero h.nw) x y
  have b := even_width h.hr (D.B_zero h.nr) x y
  change (0:ℝ)+0 = _ at a
  rw [radial] at b
  linarith only [a,b]

lemma coupled (h : Block D u v w r) :
    charge D + D.v.s * (max |D.v.K 1 0| |D.v.b.x - u.v.x| - |u.v.x|) = 0 := by
  have a := even_width h.hw (D.B_zero h.nw) 1 0
  have b := even_width h.hu h.du.B 1 0
  have e : Width D.u w.u 1 0 1 + Width D.v w.v 1 0 0 =
      Width D.u u.u 1 0 1 + Width D.v u.v 1 0 0 := by
    linarith only [a,b]
  simp only [width_val,Row.at2_x,mul_one,mul_zero,zero_div,sub_zero,h.wx,h.wz,h.ux,
    zero_sub,abs_neg,max_eq_right h.k_bound] at e
  have t : |D.u.s/2| = 1/2 := by rcases D.u.sign with l|l <;> rw [l] <;> norm_num
  rw [t,max_eq_right h.ksmall.le] at e
  unfold charge
  linarith only [e]

lemma charge_neg (h : Block D u v w r) (s : D.u.s = -1) : charge D = -D.u.b.x := by
  have q : 1/2 < D.u.b.x - (-1)/2 := by linarith only [h.pos]
  rw [charge,s,abs_of_pos (show 0 < D.u.b.x - (-1)/2 by linarith only [q]),
    max_eq_right (h.ksmall.trans q).le]
  ring

lemma small_charge (h : Block D u v w r) (e : D.u.b.x < 1) : charge D < 0 := by
  rcases D.u.sign with s|s
  · rw [charge,s,one_mul,sub_neg]
    exact max_lt h.ksmall (abs_lt.mpr (by constructor <;> linarith only [h.pos,e]))
  · rw [h.charge_neg s]; exact neg_neg_of_pos h.pos

lemma large_charge (h : Block D u v w r) (c : 0 < charge D) :
    D.u.s = 1 ∧ D.u.b.x = 1 + charge D := by
  have e := le_of_not_gt fun l => (h.small_charge l).not_ge c.le
  rcases D.u.sign with s|s
  · refine ⟨s,?_⟩
    have l : 1/2 ≤ D.u.b.x - 1/2 := by linarith only [e]
    rw [charge,s,abs_of_pos (show 0 < D.u.b.x - 1/2 by linarith only [l]),
      max_eq_right (h.ksmall.le.trans l)]
    ring
  · rw [h.charge_neg s] at c
    linarith only [h.pos,c]

lemma d_of_pos (h : Block D u v w r) (hb : 0 < D.v.b.x) (s : D.v.s=1) :
    0 < u.v.x := by
  have p := h.sign
  rw [s,one_mul] at p
  exact pos_of_mul_pos_right p hb.le

lemma d_of_neg (h : Block D u v w r) (hb : 0 < D.v.b.x) (s : D.v.s= -1) :
    u.v.x < 0 := by
  have p := h.sign
  rw [s,neg_one_mul,neg_mul,← mul_neg] at p
  exact neg_pos.mp (pos_of_mul_pos_right p hb.le)

lemma opp_charge (h : Block D u v w r) (hb : 0 < D.v.b.x) (s : D.v.s= -1) :
    charge D = D.v.b.x := by
  have d := h.d_of_neg hb s
  have g := h.k_bound
  rw [abs_of_neg d] at g
  have e := h.coupled
  rw [s,abs_of_neg d,abs_of_pos (show 0 < D.v.b.x-u.v.x by linarith only [hb,d]),
    max_eq_right (by linarith only [hb,g])] at e
  linarith only [e]

lemma forced_wide (h : Block D u v w r) (hb : 0 < D.v.b.x) (e : charge D < 0) :
    D.v.s = 1 ∧ 0 < u.v.x ∧ D.v.b.x = 2 * u.v.x - charge D := by
  rcases D.v.sign with s|s
  · have d := h.d_of_pos hb s
    refine ⟨s,d,?_⟩
    have g := h.k_bound
    rw [abs_of_pos d] at g
    have c := h.coupled
    rw [s,one_mul,abs_of_pos d] at c
    have l : u.v.x < max |D.v.K 1 0| |D.v.b.x-u.v.x| := by linarith only [c,e]
    have m := (lt_max_iff.mp l).resolve_left g.not_gt
    have j : 0 < D.v.b.x - u.v.x := by
      by_contra! k
      rw [abs_of_nonpos k] at m
      linarith only [m,hb]
    rw [max_eq_right (g.trans m.le),abs_of_pos j] at c
    linarith only [c]
  · rw [h.opp_charge hb s] at e
    exact (hb.not_ge e.le).elim

lemma wide_if (h : Block D u v w r) (hb : 0 < D.v.b.x) (e : D.u.b.x < 1) :
    2*|u.v.x| < D.v.b.x := by
  obtain ⟨_,d,t⟩ := h.forced_wide hb (h.small_charge e)
  rw [abs_of_pos d]
  linarith only [t,h.small_charge e]

end Block
end MaxFive.TwinDup.Cross
end
end

/- CaseCrossSat -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.Cross

variable {D : Model} {u v w r : Site}

def diff (i : Arm) (p : Row) (y z : ℝ) :=
  i.rho p 1 y z - i.rho p (-1) (-y) (-z)

lemma diff_eq (i : Arm) (p : Row) (y : ℝ) :
    diff i p y 1 = clip (i.K 1 y+p.at2 1 y) - clip (i.K 1 y-p.at2 1 y) := by
  simp only [diff,Arm.rho,Arm.center,i.even 1 y,Row.at2_neg,abs_neg,abs_one,div_one,
    sub_eq_add_neg]

lemma sat_width (i : Arm) (p : Row) {y z : ℝ} (e : diff i p y z = 1) (n : z≠0) :
    Width i p 1 y z = i.s * (i.K 1 y + (p.at2 1 y-i.s*z/2)) := by
  simp only [diff,Arm.rho,Arm.center,i.even 1 y,Row.at2_neg,abs_neg,← sub_eq_add_neg] at e
  have t : 1 ≤ clip ((i.K 1 y+p.at2 1 y)/|z|) := by
    linarith only [e,clip_nonneg ((i.K 1 y-p.at2 1 y)/|z|)]
  have b : clip ((i.K 1 y-p.at2 1 y)/|z|) ≤ 0 := by
    linarith only [e,clip_le ((i.K 1 y+p.at2 1 y)/|z|)]
  unfold clip at t b
  have t' := (le_min_iff.mp ((le_max_iff.mp t).resolve_left one_pos.not_ge)).2
  have b' := (min_le_iff.mp (max_le_iff.mp b).2).resolve_left one_pos.not_ge
  have t₁ := (le_div_iff₀ (abs_pos.mpr n)).mp
    (show 1/2 ≤ (i.K 1 y+p.at2 1 y)/|z| by linarith only [t'])
  have b₁ := (div_le_iff₀ (abs_pos.mpr n)).mp
    (show (i.K 1 y-p.at2 1 y)/|z| ≤ -1/2 by linarith only [b'])
  have s : i.s*z ≤ |z| := by
    rcases i.sign with j|j
    · rw [j,one_mul]; exact le_abs_self _
    · rw [j,neg_one_mul]; exact neg_le_abs _
  have k : |i.K 1 y| ≤ p.at2 1 y - i.s*z/2 := by
    rw [abs_le]; constructor <;> linarith only [t₁,b₁,s]
  rw [width_val,abs_of_nonneg ((abs_nonneg _).trans k),max_eq_right k]

lemma clip_chain {k a b : ℝ} (hk : |k| < 1/2) (a₀ : 0 < a) (ab : a < b)
    (e : clip (k+a)-clip (k-a) = clip (k+b)-clip (k-b)) :
    clip (k+a)-clip (k-a) = 1 := by
  obtain ⟨l,u⟩ := abs_lt.mp hk
  have p : clip (k+a) = clip (k+b) := by
    have p := clip_mono (show k+a ≤ k+b by linarith only [ab])
    have m := clip_mono (show k-b ≤ k-a by linarith only [ab])
    linarith only [e,p,m]
  have m : clip (k-a) = clip (k-b) := by linarith only [e,p]
  have j : 1/2 ≤ k+a := by
    by_contra! z
    rw [clip_mid (abs_le.mpr ⟨by linarith only [a₀,l],z.le⟩)] at p
    rcases le_total (1/2) (k+b) with t|t
    · rw [clip_top t] at p; linarith only [p,z]
    rw [clip_mid (abs_le.mpr ⟨by linarith only [a₀,l,ab],t⟩)] at p
    linarith only [p,ab]
  have g : k-a ≤ -1/2 := by
    by_contra! z
    rw [clip_mid (abs_le.mpr ⟨by linarith only [z],by linarith only [a₀,u]⟩)] at m
    rcases le_total (k-b) (-(1/2)) with t|t
    · rw [clip_bot (show k-b ≤ -1/2 by linarith only [t])] at m; linarith only [m,z]
    rw [clip_mid (abs_le.mpr ⟨t,by linarith only [a₀,u,ab]⟩)] at m
    linarith only [m,ab]
  rw [clip_top j,clip_bot g,sub_zero]

lemma clip_equal (i : Arm) (p q : Row) (y : ℝ) (k : |i.K 1 y| < 1/2)
    (a : 0 < p.at2 1 y) (b : 0 < q.at2 1 y) (n : p.at2 1 y ≠ q.at2 1 y)
    (e : diff i p y 1 = diff i q y 1) :
    diff i p y 1 = 1 ∧ diff i q y 1 = 1 := by
  rw [diff_eq,diff_eq] at e ⊢
  rcases n.lt_or_gt with l|l
  · have t := clip_chain k a l e
    exact ⟨t,e.symm.trans t⟩
  · have t := clip_chain k b l e.symm
    exact ⟨e.trans t,t⟩

lemma diff_large (i : Arm) {p : Row} (e : |i.K 1 0| < p.x) :
    ∀ᶠ y : ℝ in 𝓝[≠] 0, diff i p y y = 1 := by
  filter_upwards [limits i p] with y a
  obtain ⟨l,u⟩ := abs_lt.mp e
  rw [diff,a.1.1 (by linarith only [l]),a.2.2 (by linarith only [u]),sub_zero]

lemma diff_unit (i : Arm) {p : Row} (k : |i.K 1 0| < 1/2) (e : 1 ≤ p.x) :
    ∀ᶠ y : ℝ in 𝓝[≠] 0, diff i p y 1 = 1 := by
  have d : Continuous (fun y : ℝ => p.at2 1 y) := by unfold Row.at2; fun_prop
  have a : ∀ᶠ y : ℝ in 𝓝 0, |i.K 1 y|+1/2 < p.at2 1 y := by
    apply (i.cont.slope.abs.add continuous_const).continuousAt.eventually_lt d.continuousAt
    simp only [Pi.add_apply,Row.at2_x]; linarith only [k,e]
  filter_upwards [a.filter_mono nhdsWithin_le_nhds] with y h
  rw [diff_eq,clip_top (by linarith only [h,neg_le_abs (i.K 1 y)]),
    clip_bot (by linarith only [h,le_abs_self (i.K 1 y)]),sub_zero]

lemma f_sum {M : Bi} (h : Fit D u M) (y : ℝ) :
    D.f u 1 y + D.f u (-1) (-y) = diff D.u u.u y 1 + y*diff D.v u.v y y := by
  rw [h.rho,h.rho,diff,diff]
  ring

lemma carrier_sum {M : Bi} (hu : Fit D u M) (k : D.u.K 1 0 = D.u.θ-1/2)
    (e : 0 < u.u.x) (n : 0 < u.N) :
    ∀ᶠ y : ℝ in 𝓝[≠] 0, D.f u 1 y + D.f u (-1) (-y) = -2*D.kt 1 y := by
  obtain ⟨a,b⟩ := hu.axis
  rw [k,show D.u.θ-1/2+1/2-D.u.θ = 0 by ring,add_zero] at a
  rw [k,show D.u.θ-1/2+1/2-D.u.θ = 0 by ring,sub_zero] at b
  have p : 0 < D.f u 1 0 := a.symm ▸ lt_min (sub_pos.mpr D.u.hi) e
  have q : 0 < D.f u (-1) 0 := b.symm ▸ lt_min D.u.lo e
  have t : u.T = 0 := by
    by_contra bad
    rw [Model.f,Model.A,ite_eq_right bad,D.B_zero n,zero_add] at p
    exact lt_irrefl _ p
  have c (x y : ℝ) : D.f u x y = rel (-(D.kt x y+u.t.at2 x y)) := by
    rw [Model.f,Model.A,ite_eq_left t,D.B_zero n,add_zero]
  rw [c,rel] at p q
  have j := (lt_max_iff.mp p).resolve_left (lt_irrefl _)
  have m := (lt_max_iff.mp q).resolve_left (lt_irrefl _)
  have l : D.kt (-1) 0 = D.kt 1 0 := by simpa using D.t_even 1 0
  have o : u.t.at2 (-1) 0 = -u.t.at2 1 0 := by simpa using u.t.at2_neg 1 0
  rw [l,o,← sub_eq_add_neg] at m
  have d : Continuous (fun y : ℝ => u.t.at2 1 y) := by unfold Row.at2; fun_prop
  have j' : ∀ᶠ y in 𝓝 (0:ℝ), 0 < -(D.kt 1 y + u.t.at2 1 y) :=
    (D.t_cont.slope.add d).neg.continuousAt.eventually_const_lt j
  have m' : ∀ᶠ y in 𝓝 (0:ℝ), 0 < -(D.kt 1 y - u.t.at2 1 y) :=
    (D.t_cont.slope.sub d).neg.continuousAt.eventually_const_lt m
  filter_upwards [j'.filter_mono nhdsWithin_le_nhds,m'.filter_mono nhdsWithin_le_nhds]
    with y v z
  rw [c,c,D.t_even 1 y,Row.at2_neg,← sub_eq_add_neg,rel_of_nonneg v.le,rel_of_nonneg z.le]
  ring

end MaxFive.TwinDup.Cross
end
end

/- CaseCrossSlope -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.Cross

variable {D : Model} {u v w r : Site}

lemma affine_coeff {x y a b : ℝ} (h : ∀ᶠ t : ℝ in 𝓝[≠] 0, x + y*t = a + b*t) :
    x=a ∧ y=b := by
  have e : x=a := by
    by_contra ne
    have c : Continuous (fun t : ℝ => (x+y*t)-(a+b*t)) := by fun_prop
    have n : ∀ᶠ t in 𝓝 (0:ℝ), (x+y*t)-(a+b*t) ≠ 0 :=
      c.continuousAt.eventually_ne (by simpa using sub_ne_zero.mpr ne)
    obtain ⟨t,ht,nt⟩ := (h.and (n.filter_mono nhdsWithin_le_nhds)).exists
    exact nt (sub_eq_zero.mpr ht)
  obtain ⟨t,ht,nt⟩ := (h.and
    (show ∀ᶠ t : ℝ in 𝓝[≠] 0, t≠0 from eventually_mem_nhdsWithin)).exists
  exact ⟨e,mul_right_cancel₀ nt (show y*t=b*t by linarith only [e,ht])⟩

def Parallel (x y a b : ℝ) : Prop := (x=a ∧ y=b) ∨ (x= -a ∧ y= -b)

lemma abs_coeff {x y a b : ℝ} (xn : x ≠ 0)
    (h : ∀ᶠ t : ℝ in 𝓝[≠] 0, |x + y*t| = a+b*t) :
    Parallel x y a b := by
  have c : Continuous (fun t : ℝ => x+y*t) := by fun_prop
  rcases xn.lt_or_gt with j|j
  · have m : ∀ᶠ t in 𝓝 (0:ℝ), x+y*t < 0 :=
      c.continuousAt.eventually_lt_const (by simpa using j)
    right; apply affine_coeff
    filter_upwards [h,m.filter_mono nhdsWithin_le_nhds] with t ht mt
    rw [abs_of_neg mt] at ht
    linarith only [ht]
  · have m : ∀ᶠ t in 𝓝 (0:ℝ), 0 < x+y*t :=
      c.continuousAt.eventually_const_lt (by simpa using j)
    left; apply affine_coeff
    filter_upwards [h,m.filter_mono nhdsWithin_le_nhds] with t ht mt
    rw [abs_of_pos mt] at ht
    exact ht

lemma row_pos {p : Row} (hp : 0 < p.x) : ∀ᶠ y : ℝ in 𝓝[≠] 0, 0 < p.at2 1 y := by
  have c : Continuous (fun y : ℝ => p.at2 1 y) := by unfold Row.at2; fun_prop
  exact (c.continuousAt.eventually_const_lt (by simpa using hp : 0 < p.at2 1 0)).filter_mono
    nhdsWithin_le_nhds

namespace Block

lemma gap (h : Block D u v w r) : D.X.x - D.Z.x ≠ 0 := by
  have t := (h.sign_at (x:=1) (y:=0) (.inl one_ne_zero) (by simp)).2
  have e := radial D 1 0
  rw [Row.at2_x,Row.at2_x] at e
  intro he
  rw [he,abs_zero,mul_zero] at e
  rcases sep D (x:=1) (y:=0) (.inl one_ne_zero) with k|k <;>
    linarith only [e,k,t.1,t.2]

lemma matched (h : Block D u v w r) : ∀ᶠ y : ℝ in 𝓝[≠] 0,
    diff D.u r.u y 1 + y*diff D.v r.v y y =
    diff D.u w.u y 1 + y*diff D.v w.v y y := by
  have a := carrier_sum h.hr h.kval (h.rx.symm ▸ h.pos) h.nr
  have b := carrier_sum h.hw h.kval (h.wx.symm ▸ h.pos) h.nw
  filter_upwards [a,b] with y p q
  rw [← f_sum h.hr,← f_sum h.hw,p,q]

lemma both (h : Block D u v w r) (hb : 0 < D.v.b.x) : ∀ᶠ y : ℝ in 𝓝[≠] 0,
    (diff D.u r.u y 1 = 1 ∧ diff D.u w.u y 1 = 1) ∧
    (diff D.v r.v y y = 1 ∧ diff D.v w.v y y = 1) := by
  have hn : ∀ᶠ y : ℝ in 𝓝[≠] 0, y ≠ 0 := eventually_mem_nhdsWithin
  rcases lt_or_ge D.u.b.x 1 with l|l
  · have z := h.wide_if hb l
    have a : |D.v.K 1 0| < r.v.x := by
      rw [h.rz]; linarith only [z,h.k_bound,neg_le_abs u.v.x]
    have b : |D.v.K 1 0| < w.v.x := by
      rw [h.wz]; linarith only [z,h.k_bound,le_abs_self u.v.x]
    have p : ∀ᶠ y in 𝓝 (0:ℝ), |D.u.K 1 y| < 1/2 :=
      D.u.cont.slope.abs.continuousAt.eventually_lt_const h.ksmall
    have c : 0 < r.u.x := by rw [h.rx]; exact h.pos
    have d : 0 < w.u.x := by rw [h.wx]; exact h.pos
    filter_upwards [h.matched,hn,diff_large D.v a,diff_large D.v b,row_pos c,row_pos d,
      p.filter_mono nhdsWithin_le_nhds] with y e n j k g f t
    have q : r.u.at2 1 y ≠ w.u.at2 1 y := by
      simp only [Row.at2,mul_one,h.rx,h.wx,h.ry,h.wy]
      intro m
      exact mul_ne_zero h.an n (by linarith only [m])
    rw [j,k] at e
    exact ⟨clip_equal _ _ _ _ t g f q (add_right_cancel e),j,k⟩
  · have a : 1 ≤ r.u.x := by rw [h.rx]; exact l
    have b : 1 ≤ w.u.x := by rw [h.wx]; exact l
    have z : ∀ᶠ y : ℝ in 𝓝[≠] 0, diff D.v r.v y y = 1 ∨ diff D.v w.v y y = 1 := by
      rcases h.dn.lt_or_gt with d|d
      · have m := h.k_bound
        rw [abs_of_neg d] at m
        have q : |D.v.K 1 0| < w.v.x := by rw [h.wz]; linarith only [m,hb]
        exact (diff_large D.v q).mono fun _ eq => Or.inr eq
      · have m := h.k_bound
        rw [abs_of_pos d] at m
        have q : |D.v.K 1 0| < r.v.x := by rw [h.rz]; linarith only [m,hb]
        exact (diff_large D.v q).mono fun _ eq => Or.inl eq
    filter_upwards [h.matched,hn,diff_unit D.u h.ksmall a,diff_unit D.u h.ksmall b,z]
      with y e n j k q
    rw [j,k] at e
    have t := mul_left_cancel₀ n (add_left_cancel e)
    exact ⟨⟨j,k⟩,q.elim (fun m => ⟨m,t.symm.trans m⟩) (fun m => ⟨t.trans m,m⟩)⟩

lemma slope_pos (h : Block D u v w r) (hb : 0 < D.v.b.x) :
    Parallel (D.X.x-D.Z.x) (D.X.y-D.Z.y) |u.v.x| (D.u.s*u.u.y) := by
  have m : D.v.s * u.v.x = |u.v.x| := by
    rcases D.v.sign with s|s
    · rw [s,one_mul,abs_of_pos (h.d_of_pos hb s)]
    · rw [s,neg_one_mul,abs_of_neg (h.d_of_neg hb s)]
  apply abs_coeff h.gap
  have hn : ∀ᶠ y : ℝ in 𝓝[≠] 0, y ≠ 0 := eventually_mem_nhdsWithin
  filter_upwards [h.both hb,hn] with y a n
  have e := h.compare_width 1 y
  rw [sat_width _ _ a.1.1 one_ne_zero,sat_width _ _ a.1.2 one_ne_zero,
    sat_width _ _ a.2.1 n,sat_width _ _ a.2.2 n] at e
  simp only [Row.at2,mul_one,h.rx,h.wx,h.ry,h.wy,h.rz,h.wz,h.rt,h.wt] at e
  rw [show D.X.x-D.Z.x+(D.X.y-D.Z.y)*y = D.X.x+D.X.y*y-(D.Z.x+D.Z.y*y) by ring]
  linarith only [e,m]

lemma slope (h : Block D u v w r) :
    Parallel (D.X.x-D.Z.x) (D.X.y-D.Z.y) |u.v.x| (D.u.s*u.u.y) := by
  rcases h.bn.lt_or_gt with b|b
  · have e := h.flip.slope_pos (neg_pos.mpr b)
    change Parallel (D.X.x-D.Z.x) (-D.X.y- -D.Z.y) |-u.v.x| (D.u.s * -u.u.y) at e
    rw [abs_neg] at e
    rcases e with ⟨a,c⟩|⟨a,c⟩
    · exact Or.inl ⟨a,by linarith only [c]⟩
    · exact Or.inr ⟨a,by linarith only [c]⟩
  · exact h.slope_pos b

lemma ordered (h : Block D u v w r) (d : 0 < u.v.x) :
    D.u.s ≠ D.v.s := by
  have p := h.slope
  have q : Parallel (D.X.y-D.Z.y) (D.X.x-D.Z.x) |u.u.y| (D.v.s*u.v.x) := h.swap.slope
  rw [abs_of_pos d] at p
  rw [abs_of_neg (h.a_neg d)] at q
  intro e
  rw [← e] at q
  rcases D.u.sign with s|s <;> rw [s] at p q <;>
    rcases p with ⟨a,b⟩|⟨a,b⟩ <;> rcases q with ⟨c,f⟩|⟨c,f⟩ <;>
    linarith only [a,b,c,f,d,h.a_neg d]

end Block
end MaxFive.TwinDup.Cross
end
end

/- CaseCrossAxis -/
section
noncomputable section
namespace MaxFive.TwinDup.Cross

variable {D : Model} {u v w r : Site}

lemma zero_iff_prod {a b x y : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (hx : 0 < x)
    (hy : 0 < y) (v : 0 ≤ a*x+b*y) : a=0 ∧ b=0 := by
  have p := mul_nonpos_of_nonpos_of_nonneg ha hx.le
  have q := mul_nonpos_of_nonpos_of_nonneg hb hy.le
  exact ⟨(mul_eq_zero.mp (show a*x=0 by linarith only [p,q,v])).resolve_right hx.ne',
    (mul_eq_zero.mp (show b*y=0 by linarith only [p,q,v])).resolve_right hy.ne'⟩

lemma axis_strict {a b c d x y : ℝ} (det : a*d-b*c≠0) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ max a c) (hc : 0 ≤ max (-a) (-c))
    (hu : 0 ≤ max (a*x+b*y) (c*x+d*y))
    (hv : 0 ≤ max (-(a*x+b*y)) (-(c*x+d*y)))
    (ac : c < a) (bd : b < d) (lr : a*x+b*y < c*x+d*y) :
    0 < max b d ∧ 0 < max (-b) (-d) := by
  rw [max_eq_left ac.le] at ha
  rw [max_eq_right (neg_le_neg ac.le),neg_nonneg] at hc
  rw [max_eq_right lr.le] at hu
  rw [max_eq_left (neg_le_neg lr.le)] at hv
  rw [max_eq_right bd.le,max_eq_left (neg_le_neg bd.le)]
  constructor
  · by_contra! dn
    obtain ⟨cz,dz⟩ := zero_iff_prod hc dn hx hy hu
    exact det (by rw [cz,dz];ring)
  · by_contra! bn
    have v' : 0 ≤ -a*x+ -b*y := by linarith only [hv]
    obtain ⟨az,bz⟩ := zero_iff_prod (neg_nonpos.mpr ha) bn hx hy v'
    exact det (by rw [neg_eq_zero.mp az,neg_eq_zero.mp bz];ring)

lemma strict_slope (D : Model) {x y a d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : a < 0) (hd : 0 < d) (lr : d*x+a*y < 0) (s : Parallel (D.X.x-D.Z.x) (D.X.y-D.Z.y) d a)
    (h : 0 ≤ D.L 1 0 ∧ 0 ≤ D.L (-1) (-0))
    (k : 0 ≤ D.L x y ∧ 0 ≤ D.L (-x) (-y)) :
    0 < D.L 0 1 ∧ 0 < D.L 0 (-1) := by
  have h₁ : 0 ≤ max D.X.x D.Z.x ∧ 0 ≤ max (-D.X.x) (-D.Z.x) := by
    simp only [Model.L,Row.at2_neg,Row.at2_x] at h
    constructor <;> linarith only [h.1,h.2]
  have h₂ : 0 ≤ max (D.X.at2 x y) (D.Z.at2 x y) ∧
      0 ≤ max (-(D.X.at2 x y)) (-(D.Z.at2 x y)) := by
    simp only [Model.L,Row.at2_neg] at k
    constructor <;> linarith only [k.1,k.2]
  have ind : D.X.x*D.Z.y-D.X.y*D.Z.x ≠ 0 := D.ind
  unfold Row.at2 at h₂
  have z : 0 < max D.X.y D.Z.y ∧ 0 < max (-D.X.y) (-D.Z.y) := by
    rcases s with ⟨p,q⟩|⟨p,q⟩
    · exact axis_strict ind hx hy h₁.1 h₁.2 h₂.1 h₂.2 (by linarith only [p,hd])
        (by linarith only [q,ha])
        (by linarith only [lr,congrArg (fun z => z*x) p,congrArg (fun z => z*y) q])
    · have ind' : D.Z.x*D.X.y-D.Z.y*D.X.x ≠ 0 := fun e => ind (by linarith only [e])
      rw [max_comm,max_comm (-D.X.y)]
      exact axis_strict ind' hx hy (by rw [max_comm]; exact h₁.1)
        (by rw [max_comm]; exact h₁.2) (by rw [max_comm]; exact h₂.1)
        (by rw [max_comm]; exact h₂.2) (by linarith only [p,hd])
        (by linarith only [q,ha])
        (by linarith only [lr,congrArg (fun z => z*x) p,congrArg (fun z => z*y) q])
  simp only [Model.L,Row.at2,mul_zero,zero_add,mul_neg,mul_one]
  constructor <;> linarith only [z.1,z.2]

namespace Block

lemma vanishing (h : Block D u v w r) (hb : 0 < D.v.b.x) (s : D.v.s=1)
    (e : |D.v.K 1 0| = |u.v.x|) : D.L 1 0 = 0 ∨ D.L (-1) 0 = 0 := by
  have hd := h.d_of_pos hb s
  rw [abs_of_pos hd] at e
  have a : D.L 1 0 = inc 1 D.v.b.x u.v.x (D.v.K 1 0) := by
    rw [h.paired,s]
    simp only [mul_zero,mul_one,zero_div,sub_zero,Row.at2_x,inc,add_zero]
    ring
  have b : D.L (-1) 0 = inc 1 (-D.v.b.x) (-u.v.x) (D.v.K 1 0) := by
    rw [h.paired,s,show D.v.K (-1) 0 = D.v.K 1 0 by simpa using D.v.even 1 0]
    simp only [mul_zero,mul_neg,mul_one,zero_div,sub_zero,Row.at2,inc,add_zero]
    ring
  rcases le_total 0 (D.v.K 1 0) with k|k
  · rw [abs_of_nonneg k] at e
    left
    rw [a,inc,e,rel_of_nonneg (by linarith only [hb,hd] : 0 ≤ u.v.x+D.v.b.x+u.v.x),
      rel_of_nonneg (by linarith only [hb] : 0 ≤ u.v.x+D.v.b.x-u.v.x),
      rel_of_nonneg (by linarith only [hd] : 0 ≤ u.v.x+u.v.x),
      rel_of_nonpos (by linarith : u.v.x-u.v.x ≤ 0)]
    ring
  · rw [abs_of_nonpos k] at e
    right
    rw [b,inc,rel_of_nonpos (by linarith only [hb,hd,e] : D.v.K 1 0+ -D.v.b.x+ -u.v.x ≤ 0),
      rel_of_nonpos (by linarith only [hb,e] : D.v.K 1 0+ -D.v.b.x- -u.v.x ≤ 0),
      rel_of_nonpos (by linarith only [e,hd] : D.v.K 1 0+ -u.v.x ≤ 0),
      rel_of_nonpos (by linarith only [e] : D.v.K 1 0- -u.v.x ≤ 0)]
    ring

lemma force_half (h : Block D u v w r) (hb : 0 < D.v.b.x) (s : D.v.s=1)
    (p : 0 < D.L 1 0) (q : 0 < D.L (-1) 0) : |u.u.y| = 1/2 := by
  rcases h.k_bound.lt_or_eq with l|e
  · exact h.full_of_lt l
  exact ((h.vanishing hb s e).elim p.ne' q.ne').elim

end Block
end MaxFive.TwinDup.Cross
end
end

/- CaseCrossCone -/
section
noncomputable section
namespace MaxFive.TwinDup.Cross

variable {D : Model} {w : Site} {M : Bi}

lemma plateau {a b : ℝ} (l : a < b) (e : clip a = clip b) :
    clip a = 0 ∨ clip a = 1 := by
  rcases le_total a (-1/2) with p|p
  · exact Or.inl (clip_bot p)
  rcases le_total (1/2) b with q|q
  · exact Or.inr (e.trans (clip_top q))
  rw [clip_mid (abs_le.mpr ⟨by linarith only [p],l.le.trans q⟩),
    clip_mid (abs_le.mpr ⟨by linarith only [p,l],q⟩)] at e
  exact (l.ne (by linarith only [e])).elim

lemma decreases (i : Arm) (p : Row) {t k : ℝ} (hk : 0 < k) (e : p.at2 1 t < 0) :
    i.rho p 1 t k ≤ i.rho p (-1) (-t) (-k) ∧
    (i.rho p 1 t k = i.rho p (-1) (-t) (-k) →
      i.rho p 1 t k = 0 ∨ i.rho p 1 t k = 1) := by
  simp only [Arm.rho,Arm.center,Row.at2_neg,i.even 1 t,abs_neg,abs_of_pos hk]
  have q : (i.K 1 t+p.at2 1 t)/k < (i.K 1 t+ -p.at2 1 t)/k :=
    (div_lt_div_iff_of_pos_right hk).mpr (by linarith only [e])
  exact ⟨clip_mono q.le,plateau q⟩

lemma obstruct (h : Fit D w M) {t : ℝ} (ht : 0 < t) (a : w.u.at2 1 t < 0)
    (b : w.v.at2 1 t < 0) : D.u.θ + D.v.θ*t = 1 ∨ D.u.θ + D.v.θ*t = t := by
  obtain ⟨p,ep⟩ := decreases D.u w.u one_pos a
  obtain ⟨q,eq⟩ := decreases D.v w.v ht b
  have m := h.rho 1 t
  have n := h.rho (-1) (-t)
  have f := D.f_nonneg w 1 t
  have g := D.f_nonneg w (-1) (-t)
  have z := mul_le_mul_of_nonneg_left q ht.le
  have x : D.u.rho w.u 1 t 1 = D.u.rho w.u (-1) (-t) (-1) := by
    linarith only [m,n,f,g,p,z]
  have y : D.v.rho w.v 1 t t = D.v.rho w.v (-1) (-t) (-t) := by
    apply mul_left_cancel₀ ht.ne'
    linarith only [m,n,f,g,p,z]
  have r : D.u.θ + D.v.θ*t = D.u.rho w.u 1 t 1 + t*D.v.rho w.v 1 t t := by
    rw [← x,← y] at n
    linarith only [m,n,f,g]
  rcases ep x with i|i <;> rcases eq y with j|j <;> rw [i,j] at r
  · linarith only [r,D.u.lo,mul_pos D.v.lo ht]
  · right; linarith only [r]
  · left; linarith only [r]
  · linarith only [r,D.u.hi,mul_lt_mul_of_pos_right D.v.hi ht]

lemma obstruction_pair {a b s t : ℝ} (lo : 0 < b) (hi : b < 1) (st : s < t)
    (i : a+b*s=1 ∨ a+b*s=s) (j : a+b*t=1 ∨ a+b*t=t) :
    (a+b*s=1 ∧ a+b*t=t) ∨ (a+b*s=s ∧ a+b*t=1) := by
  rcases i with p|p <;> rcases j with q|q
  · linarith only [p,q,mul_lt_mul_of_pos_left st lo]
  · exact Or.inl ⟨p,q⟩
  · exact Or.inr ⟨p,q⟩
  · linarith only [p,q,mul_lt_mul_of_pos_left st (sub_pos.mpr hi)]

lemma cone (h : Fit D w M) (a : 0 < w.u.x) (b : w.u.y < 0) (d : 0 < w.v.y)
    (det : w.u.det w.v < 0) : False := by
  have l : w.u.x/(-w.u.y) < (-w.v.x)/w.v.y := by
    apply (div_lt_div_iff₀ (neg_pos.mpr b) d).mpr
    unfold Row.det at det
    linarith only [det]
  have o (t : ℝ) (ht : w.u.x/(-w.u.y) < t) (kt : t < (-w.v.x)/w.v.y) :
      D.u.θ+D.v.θ*t=1 ∨ D.u.θ+D.v.θ*t=t := by
    apply obstruct h ((div_pos a (neg_pos.mpr b)).trans ht)
    · simp only [Row.at2,mul_one]; linarith only [(div_lt_iff₀ (neg_pos.mpr b)).mp ht]
    · simp only [Row.at2,mul_one]; linarith only [(lt_div_iff₀ d).mp kt]
  obtain ⟨s,hs,sk⟩ := exists_between l
  obtain ⟨t,st,tk⟩ := exists_between sk
  obtain ⟨u,tu,uk⟩ := exists_between tk
  have i := o s hs sk
  have j := o t (hs.trans st) tk
  have k := o u ((hs.trans st).trans tu) uk
  rcases obstruction_pair D.v.lo D.v.hi st i j with ⟨p,_⟩|⟨p,_⟩
  · rcases obstruction_pair D.v.lo D.v.hi tu j k with ⟨q,_⟩|⟨_,q⟩
    · linarith only [p,q,mul_lt_mul_of_pos_left st D.v.lo]
    · linarith only [p,q,mul_lt_mul_of_pos_left (st.trans tu) D.v.lo]
  · rcases obstruction_pair D.v.lo D.v.hi tu j k with ⟨_,q⟩|⟨q,_⟩
    · linarith only [p,q,mul_lt_mul_of_pos_left (st.trans tu) (sub_pos.mpr D.v.hi)]
    · linarith only [p,q,mul_lt_mul_of_pos_left st (sub_pos.mpr D.v.hi)]

end MaxFive.TwinDup.Cross
end
end

/- CaseCross -/
section
noncomputable section
namespace MaxFive.TwinDup

namespace Cross
variable {D : Model} {u v w r : Site}

namespace Block

lemma matrix (h : Block D u v w r) (d : 0 < u.v.x)
    (s : D.u.s = 1) (j : D.v.s = -1) :
    D.u.b.y < 0 ∧ D.v.b.x < 0 ∧ D.u.b.x = 1-D.v.b.x ∧ D.u.b.y = 2*u.u.y-D.v.b.y := by
  have p := h.sign
  rw [j,neg_one_mul] at p
  have hb := neg_pos.mp (pos_of_mul_pos_left p d.le)
  have q : 0 < D.u.s * D.u.b.y * u.u.y := h.swap.sign
  rw [s,one_mul] at q
  have hc : D.u.b.y < 0 := by
    by_contra! k
    exact q.not_ge (mul_nonpos_of_nonneg_of_nonpos k (h.a_neg d).le)
  have a : charge D.flip = -D.v.b.x := h.flip.opp_charge (neg_pos.mpr hb) j
  have b : D.u.b.x = 1+charge D.flip :=
    (h.flip.large_charge (a.symm ▸ neg_pos.mpr hb)).2
  have e : charge D.swap.flip = -D.v.b.y := h.swap.flip.charge_neg j
  have f : -D.u.b.y = 2 * -u.u.y - charge D.swap.flip := by
    have l : 0 < D.v.b.y := h.swap.pos
    exact (h.swap.flip.forced_wide (neg_pos.mpr hc) (by rw [e]; exact neg_neg_of_pos l)).2.2
  exact ⟨hc,hb,by linarith only [a,b],by linarith only [e,f]⟩

lemma skew (h : Block D u v w r) (d : 0 < u.v.x) (s : D.u.s = 1) (j : D.v.s = -1) :
    D.u.b.det D.v.b < 0 ∧ u.v.x = 1/2 := by
  obtain ⟨c,b,e,f⟩ := h.matrix d s j
  have k := h.sign_at (x := -D.u.b.y) (y := D.u.b.x)
    (.inl (neg_pos.mpr c).ne') (by unfold Row.at2;ring)
  have q := k.1
  rw [j,neg_one_mul] at q
  have z := neg_pos.mp (pos_of_mul_pos_left q (mul_pos d (neg_pos.mpr c)).le)
  have det : D.u.b.det D.v.b < 0 := by
    unfold Row.at2 at z
    unfold Row.det
    linarith only [z]
  have l : u.v.x * -D.u.b.y + u.u.y * D.u.b.x < 0 := by
    have a := h.d_bound
    rw [abs_of_pos d] at a
    have p : 2*(1/2 * -D.u.b.y + u.u.y * D.u.b.x) = D.u.b.det D.v.b := by
      rw [Row.det,e,f]
      ring
    linarith only [p,det,mul_le_mul_of_nonneg_right a (neg_pos.mpr c).le]
  have o := h.slope
  rw [abs_of_pos d,s,one_mul] at o
  have g := strict_slope D (neg_pos.mpr c) h.pos (h.a_neg d) d l o
    (h.sign_at (x := 1) (y := 0) (.inl one_ne_zero) (by simp)).2 k.2
  have t : |-u.v.x| = 1/2 := by
    apply h.swap.flip.force_half (neg_pos.mpr c) s
    · rw [Model.flip_L,← Model.L_swap]
      simpa only [sw,neg_zero] using g.1
    · rw [Model.flip_L,← Model.L_swap]
      simpa only [sw,neg_zero] using g.2
  rw [abs_neg,abs_of_pos d] at t
  exact ⟨det,t⟩

lemma mixed (h : Block D u v w r) (d : 0 < u.v.x) (s : D.u.s = 1) (j : D.v.s = -1) :
    False := by
  obtain ⟨_,_,e,f⟩ := h.matrix d s j
  obtain ⟨det,half⟩ := h.skew d s j
  have q : 0 < D.v.b.y := h.swap.pos
  have a := h.a_neg d
  apply cone h.hw
  · rw [h.wx]; exact h.pos
  · rw [h.wy,f]; linarith only [a,q]
  · rw [h.wt]; exact q
  · have k : 2*w.u.det w.v = D.u.b.det D.v.b + u.u.y := by
      rw [Row.det,Row.det,h.wx,h.wy,h.wz,h.wt,half,e,f]
      ring
    linarith only [k,det,a]

lemma orient (h : Block D u v w r) (d : 0 < u.v.x) : False := by
  have o := h.ordered d
  rcases D.u.sign with s|s <;> rcases D.v.sign with j|j
  · exact o (s.trans j.symm)
  · exact h.mixed d s j
  · exact h.swap.flip.mixed (neg_pos.mpr (h.a_neg d)) j s
  · exact o (s.trans j.symm)

lemma impossible (h : Block D u v w r) : False := by
  rcases h.dn.lt_or_gt with d|d
  · exact h.flip.orient (neg_pos.mpr d)
  · exact h.orient d

end Block

lemma equal_arms (hw : Fit D w 0) (hr : Fit D r D.L) (huw : Pair D u w) (hvr : Pair D v r)
    (nw : 0<w.N) (nr : 0<r.N) (a : u.u=v.u) (b : u.v=v.v) : False := by
  have i (x y : ℝ) : w.u.at2 x y = r.u.at2 x y := by
    have m := huw.u x y
    rw [a,hvr.u x y |>.symm] at m
    exact add_left_cancel m
  have j (x y : ℝ) : w.v.at2 x y = r.v.at2 x y := by
    have m := huw.v x y
    rw [b,hvr.v x y |>.symm] at m
    exact add_left_cancel m
  have e : w.u = r.u := Row.ext (by simpa using i 1 0) (by simpa using i 0 1)
  have f : w.v = r.v := Row.ext (by simpa using j 1 0) (by simpa using j 0 1)
  have l (x y : ℝ) : D.X.at2 x y = D.Z.at2 x y := by
    have p := even_width hw (D.B_zero nw) x y
    have q := even_width hr (D.B_zero nr) x y
    rw [e,f] at p
    change (0:ℝ)+0 = _ at p
    rw [radial] at q
    exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith only [p,q]))
  have g : D.X = D.Z := Row.ext (by simpa using l 1 0) (by simpa using l 0 1)
  exact D.ind (by rw [g,Row.det];ring)

end Cross

theorem case_cross {D : Model} {u v w r : Site}
    (hu : Fit D u 0) (hv : Fit D v 0) (hw : Fit D w 0) (hr : Fit D r D.L)
    (huw : Pair D u w) (hvr : Pair D v r) (du : Dry D u) (dv : Dry D v)
    (nw : 0<w.N) (nr : 0<r.N) : False := by
  rcases dry_same hu hv du dv with ⟨a,b⟩|⟨a,b⟩
  · exact Cross.equal_arms hw hr huw hvr nw nr a b
  · exact Cross.Block.impossible (D:=D) (u:=u) (v:=v) (w:=w) (r:=r)
      ⟨hu,hv,hw,hr,huw,hvr,du,dv,nw,nr,by rw [a,Row.neg,neg_neg],by rw [b,Row.neg,neg_neg]⟩

end MaxFive.TwinDup
end
end

/- CaseZeroAxis -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.CaseZero

variable {D : Model} {s r y w z q : Site}

structure Point (D : Model) (z : Site) : Prop where
  fit : ∃ M, Fit D z M
  zero : z.T = 0

structure Clear (D : Model) (z : Site) : Prop extends Point D z where
  nz : 0 < z.N

structure Placed (D : Model) (z : Site) : Prop extends Point D z where
  partner : ∃ q, Pair D z q ∧ (0 < z.N ∨ 0 < q.N) ∧ Point D q

structure Sheet (D : Model) (s r y w : Site) : Prop extends Frame D s r y w where
  ht : s.T=0 ∧ r.T=0 ∧ y.T=0 ∧ w.T=0
  hn : (0<s.N ∨ 0<r.N) ∧ 0<y.N ∧ ((0<s.N ∧ 0<r.N) ∨ 0<w.N)

def Parallel (D : Model) (c : Site → ℝ) :=
  ∀ p q, Clear D p → Clear D q → c p = c q

def Hard (D : Model) (z : Site) :=
  1/2 < D.u.K 1 0 + z.u.x ∧ D.u.K 1 0 - z.u.x < -1/2

def Full (D : Model) (z : Site) :=
  D.f z 1 0 = 1 - D.u.θ ∧ D.f z (-1) 0 = D.u.θ

lemma Sheet.swapped (S : Sheet D s r y w) : Sheet D.swap s.swap r.swap y.swap w.swap :=
  ⟨S.toFrame.swapped,S.ht,S.hn⟩

lemma Sheet.ps (S : Sheet D s r y w) : Point D s := ⟨⟨_,S.hs⟩,S.ht.1⟩
lemma Sheet.pr (S : Sheet D s r y w) : Point D r := ⟨⟨_,S.hr⟩,S.ht.2.1⟩
lemma Sheet.py (S : Sheet D s r y w) : Point D y := ⟨⟨_,S.hy⟩,S.ht.2.2.1⟩
lemma Sheet.pw (S : Sheet D s r y w) : Point D w := ⟨⟨_,S.hw⟩,S.ht.2.2.2⟩

lemma Sheet.sites (S : Sheet D s r y w) :
    Placed D s ∧ Placed D r ∧ Placed D y ∧ Placed D w :=
  ⟨⟨S.ps,r,S.sr,S.hn.1,S.pr⟩,⟨S.pr,s,S.sr.symm,S.hn.1.symm,S.ps⟩,
    ⟨S.py,w,S.yw,.inl S.hn.2.1,S.pw⟩,⟨S.pw,y,S.yw.symm,.inr S.hn.2.1,S.py⟩⟩

lemma Sheet.both (S : Sheet D s r y w) : ∃ p q, Pair D p q ∧ Clear D p ∧ Clear D q := by
  rcases S.hn.2.2 with ⟨a,b⟩|h
  · exact ⟨s,r,S.sr,⟨S.ps,a⟩,⟨S.pr,b⟩⟩
  · exact ⟨y,w,S.yw,⟨S.py,S.hn.2.1⟩,⟨S.pw,h⟩⟩

lemma Sheet.sync (S : Sheet D s r y w) {c : Site → ℝ} {b : ℝ}
    (k : ∀ p q, Pair D p q → c p + c q = b)
    (h : Parallel D c) (hz : Placed D z) (hq : Clear D q) : c z = c q := by
  obtain ⟨p,t,hpt,hp,ht⟩ := S.both
  obtain ⟨j,hj,hzj,aj⟩ := hz.partner
  rcases hzj with e|e
  · exact h z q ⟨hz.toPoint,e⟩ hq
  · linarith only [h p q hp hq,h t q ht hq,h j q ⟨aj,e⟩ hq,k p t hpt,k z j hj]

lemma Sheet.sync_u (S : Sheet D s r y w) (h : Parallel D (fun z => z.u.x))
    (hz : Placed D z) (hq : Clear D q) : z.u.x = q.u.x :=
  S.sync (b := D.u.b.x) (fun _ _ k => by simpa using k.u 1 0) h hz hq

lemma Sheet.sync_t (S : Sheet D s r y w) (h : Parallel D (fun z => z.t.x))
    (hz : Placed D z) (hq : Clear D q) : z.t.x = q.t.x :=
  S.sync (b := D.t.x) (fun _ _ k => by simpa using k.t 1 0) h hz hq

lemma Clear.form (hz : Clear D z) (x t : ℝ) :
    D.f z x t = rel (-(D.kt x t + z.t.at2 x t)) := by
  rw [Model.f,D.B_zero hz.nz,add_zero,Model.A,ite_eq_left hz.zero]

lemma Clear.axis (hz : Clear D z) :
    D.f z 1 0 = rel (-(D.kt 1 0 + z.t.x)) ∧
    D.f z (-1) 0 = rel (-(D.kt 1 0 - z.t.x)) := by
  have e : D.kt (-1) 0 = D.kt 1 0 := by simpa using D.t_even 1 0
  rw [hz.form,hz.form]
  simp [Row.at2,e,sub_eq_add_neg]

lemma rel_strict {a : ℝ} (ha : 0 < rel a) : rel a = a :=
  rel_of_nonneg (le_of_not_gt (fun h => (ne_of_gt ha) (rel_of_nonpos h.le)))

lemma Point.axis_same (hz : Point D z) (hq : Point D q) (e : z.u.x = q.u.x) :
    D.f z 1 0 = D.f q 1 0 ∧ D.f z (-1) 0 = D.f q (-1) 0 := by
  obtain ⟨_,a⟩ := hz.fit
  obtain ⟨_,b⟩ := hq.fit
  rw [a.axis.1,a.axis.2,b.axis.1,b.axis.2,e]
  exact ⟨rfl,rfl⟩

lemma Clear.rising (hz : Clear D z) (hq : Clear D q) (e : z.u.x < q.u.x) :
    D.f z 1 0 = D.f q 1 0 ∧ D.f z (-1) 0 = D.f q (-1) 0 := by
  obtain ⟨_,a⟩ := hz.fit
  obtain ⟨_,b⟩ := hq.fit
  have p := (le_min_iff.mp ((D.f_nonneg z 1 0).trans_eq a.axis.1)).2
  have m := (le_min_iff.mp ((D.f_nonneg z (-1) 0).trans_eq a.axis.2)).2
  have p' : 0 < D.f q 1 0 := by
    rw [b.axis.1,lt_min_iff]
    exact ⟨sub_pos.mpr D.u.hi,by linarith only [e,p]⟩
  have m' : 0 < D.f q (-1) 0 := by
    rw [b.axis.2,lt_min_iff]
    exact ⟨D.u.lo,by linarith only [e,m]⟩
  have le₁ : D.f z 1 0 ≤ D.f q 1 0 := by
    rw [a.axis.1,b.axis.1]
    exact min_le_min le_rfl (by linarith only [e])
  have le₂ : D.f z (-1) 0 ≤ D.f q (-1) 0 := by
    rw [a.axis.2,b.axis.2]
    exact min_le_min le_rfl (by linarith only [e])
  rw [hq.axis.1] at p'
  rw [hq.axis.2] at m'
  have le₃ : D.f q 1 0 + D.f q (-1) 0 ≤ D.f z 1 0 + D.f z (-1) 0 := by
    rw [hq.axis.1,hq.axis.2,hz.axis.1,hz.axis.2,rel_strict p',rel_strict m']
    linarith only [le_rel (-(D.kt 1 0 + z.t.x)),le_rel (-(D.kt 1 0 - z.t.x))]
  constructor <;> linarith only [le₁,le₂,le₃]

lemma Clear.same (hz : Clear D z) (hq : Clear D q) :
    D.f z 1 0 = D.f q 1 0 ∧ D.f z (-1) 0 = D.f q (-1) 0 := by
  rcases lt_trichotomy z.u.x q.u.x with e|e|e
  · exact hz.rising hq e
  · exact hz.axis_same hq.toPoint e
  · exact ⟨(hq.rising hz e).1.symm,(hq.rising hz e).2.symm⟩

lemma Clear.sync_t (hz : Clear D z)
    (p : 0 < D.f z 1 0 ∨ 0 < D.f z (-1) 0) : Parallel D (fun z => z.t.x) := by
  have k (q : Site) (hq : Clear D q) : z.t.x = q.t.x := by
    obtain ⟨a,b⟩ := hz.same hq
    rw [hz.axis.1,hq.axis.1] at a
    rw [hz.axis.2,hq.axis.2] at b
    rcases p with p|p
    · rw [hz.axis.1] at p
      have g := rel_strict (p.trans_eq a)
      linarith only [a,rel_strict p,g]
    · rw [hz.axis.2] at p
      have g := rel_strict (p.trans_eq b)
      linarith only [b,rel_strict p,g]
  exact fun a b ha hb => (k a ha).symm.trans (k b hb)

lemma Clear.silent (hz : Clear D z) (hq : Clear D q) (h : z.t.x ≠ q.t.x) :
    D.f z 1 0 = 0 ∧ D.f z (-1) 0 = 0 := by
  have n := mt (fun p => hz.sync_t p z q hz hq) h
  exact ⟨le_antisymm (le_of_not_gt (fun g => n (.inl g))) (D.f_nonneg _ _ _),
    le_antisymm (le_of_not_gt (fun g => n (.inr g))) (D.f_nonneg _ _ _)⟩

lemma Clear.hard (hz : Clear D z) (hq : Clear D q) (e : z.u.x < q.u.x) : Hard D q := by
  obtain ⟨_,a⟩ := hz.fit
  obtain ⟨_,b⟩ := hq.fit
  obtain ⟨p,m⟩ := hz.same hq
  rw [a.axis.1,b.axis.1] at p
  rw [a.axis.2,b.axis.2] at m
  have l {A B C : ℝ} (k : min A B = min A C) (d : B < C) : A < C := by
    by_contra! h
    rw [min_eq_right h] at k
    exact d.not_ge (k ▸ min_le_right _ _)
  have a' := l p (by linarith only [e])
  have b' := l m (by linarith only [e])
  constructor <;> linarith only [a',b']

lemma hard_exists (h : ¬ Parallel D (fun z => z.u.x)) :
    ∃ z, Clear D z ∧ Hard D z := by
  unfold Parallel at h
  push Not at h
  obtain ⟨a,b,ha,hb,e⟩ := h
  rcases lt_or_gt_of_ne e with v|v
  · exact ⟨b,hb,ha.hard hb v⟩
  · exact ⟨a,ha,hb.hard ha v⟩

lemma Full.of_hard (hz : Point D z) (h : Hard D z) : Full D z := by
  obtain ⟨_,a⟩ := hz.fit
  unfold Full
  rw [a.axis.1,a.axis.2,min_eq_left (by linarith only [h.1]),
    min_eq_left (by linarith only [h.2])]
  exact ⟨rfl,rfl⟩

lemma Sheet.t_match (S : Sheet D s r y w) (hz : Placed D z) (hq : Clear D q)
    (p : 0 < D.f q 1 0 ∨ 0 < D.f q (-1) 0) :
    D.A z 1 0 = D.f q 1 0 ∧ D.A z (-1) 0 = D.f q (-1) 0 := by
  have e := S.sync_t (hq.sync_t p) hz hq
  rw [hq.form,hq.form]
  simp [Model.A,hz.zero,Row.at2,e]

lemma Sheet.flat (S : Sheet D s r y w) (h : Parallel D (fun z => z.u.x)) :
    Flat D s r y w := by
  have cy : Clear D y := ⟨S.py,S.hn.2.1⟩
  have e {z : Site} (hz : Placed D z) := S.sync_u h hz cy
  have b {z : Site} (hz : Placed D z) : AxisB D z := by
    obtain ⟨a,m⟩ := hz.axis_same S.py (e hz)
    unfold Model.f at a m
    by_cases p : 0 < D.f y 1 0 ∨ 0 < D.f y (-1) 0
    · obtain ⟨j,k⟩ := S.t_match hz cy p
      unfold Model.f at j k
      rintro _ (rfl|rfl) <;> linarith only [a,m,j,k]
    · push Not at p
      unfold Model.f at p
      rintro _ (rfl|rfl)
      · linarith only [a,p.1,D.A_nonneg z 1 0,D.B_nonneg z 1 0]
      · linarith only [m,p.2,D.A_nonneg z (-1) 0,D.B_nonneg z (-1) 0]
  obtain ⟨i,j,k,l⟩ := S.sites
  exact ⟨(e i).trans (e j).symm,(e l).symm,b i,b j,b k,b l⟩

lemma Sheet.fill (S : Sheet D s r y w) (hq : Clear D q) (h : Hard D q)
    (hz : Placed D z) : AxisB D z ∧ Full D z ∧ 0 < D.A z 1 0 ∧ 0 < D.A z (-1) 0 := by
  obtain ⟨p,m⟩ := Full.of_hard hq.toPoint h
  obtain ⟨j,k⟩ := S.t_match hz hq (.inl (by rw [p];exact sub_pos.mpr D.u.hi))
  rw [p] at j
  rw [m] at k
  obtain ⟨_,f⟩ := hz.fit
  have a := f.axis.1.trans_le (min_le_left _ _)
  have b := f.axis.2.trans_le (min_le_left _ _)
  unfold Model.f at a b
  have a' : D.B z 1 0 = 0 := by linarith only [a,j,D.B_nonneg z 1 0]
  have b' : D.B z (-1) 0 = 0 := by linarith only [b,k,D.B_nonneg z (-1) 0]
  refine ⟨?_,?_,j.symm ▸ (sub_pos.mpr D.u.hi),k.symm ▸ D.u.lo⟩
  · rintro _ (rfl|rfl)
    · exact a'
    · exact b'
  · simp [Full,Model.f,a',b',j,k]

end MaxFive.TwinDup.CaseZero
end
end

/- CaseZeroNear -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.CaseZero

variable {D : Model} {s r y w z q : Site}

lemma UnitDir.neg {e : ℝ} (he : UnitDir e) : UnitDir (-e) := by
  rcases he with rfl|rfl
  · exact .inr rfl
  · exact .inl (neg_neg _)

lemma UnitDir.abs {e : ℝ} (he : UnitDir e) : |e| = 1 := by
  rcases he with rfl|rfl <;> simp

lemma UnitDir.ne {e : ℝ} (he : UnitDir e) : e ≠ 0 := by
  rcases he with rfl|rfl <;> norm_num

lemma both_near {P : ℝ → Prop} (h : ∀ᶠ t : ℝ in 𝓝 0, P t) :
    ∃ t, 0 < t ∧ P t ∧ P (-t) := by
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have p : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  exact (p.and ((h.and (neg.eventually h)).filter_mono nhdsWithin_le_nhds)).exists

lemma slice_cont {K : Bi} (h : BiCont K) (e : ℝ) : Continuous (fun t : ℝ => K e t) :=
  (show Continuous (fun p : ℝ × ℝ => K p.1 p.2) from h).comp
    (continuous_const.prodMk continuous_id)

lemma row_cont (p : Row) (e : ℝ) : Continuous (fun t : ℝ => p.at2 e t) :=
  continuous_const.add (continuous_const.mul continuous_id)

lemma center_cont (i : Arm) (p : Row) (e : ℝ) :
    Continuous (fun t : ℝ => i.center p e t) := (slice_cont i.cont e).add (row_cont p e)

lemma center_neg (i : Arm) (p : Row) (e t : ℝ) :
    i.center p (-e) (-t) = i.K e t - p.at2 e t := by
  rw [Arm.center,i.even,p.at2_neg,sub_eq_add_neg]

def P (D : Model) (z : Site) (e t : ℝ) := D.v.rho z.v e t t
def Q (D : Model) (z : Site) (e t : ℝ) := D.v.rho z.v (-e) (-t) (-t)
def diff (D : Model) (z : Site) (e t : ℝ) := P D z e t - Q D z e t
def total (D : Model) (z : Site) (e t : ℝ) := P D z e t + Q D z e t

lemma P_bounds (D : Model) (z : Site) (e t : ℝ) : 0 ≤ P D z e t ∧ P D z e t ≤ 1 :=
  ⟨clip_nonneg _,clip_le _⟩

lemma Q_bounds (D : Model) (z : Site) (e t : ℝ) : 0 ≤ Q D z e t ∧ Q D z e t ≤ 1 :=
  ⟨clip_nonneg _,clip_le _⟩

lemma near_on {e : ℝ} (h : 0 < D.v.center z.v e 0) :
    ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → P D z e t = 1 := by
  have c : Continuous (fun t : ℝ => D.v.center z.v e t - |t|/2) :=
    (center_cont _ _ _).sub (continuous_id.abs.div_const _)
  filter_upwards [c.continuousAt.eventually_const_lt (by simpa using h :
    (0 : ℝ) < D.v.center z.v e 0 - |(0 : ℝ)|/2)] with t ht
  intro hn
  apply clip_top
  apply (le_div_iff₀ (abs_pos.mpr hn)).mpr
  linarith only [ht]

lemma near_off {e : ℝ} (h : D.v.center z.v e 0 < 0) :
    ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → P D z e t = 0 := by
  have c : Continuous (fun t : ℝ => D.v.center z.v e t + |t|/2) :=
    (center_cont _ _ _).add (continuous_id.abs.div_const _)
  filter_upwards [c.continuousAt.eventually_lt_const (by simpa using h :
    D.v.center z.v e 0 + |(0 : ℝ)|/2 < (0 : ℝ))] with t ht
  intro hn
  apply clip_bot
  apply (div_le_iff₀ (abs_pos.mpr hn)).mpr
  linarith only [ht]

lemma Q_on {e : ℝ} (h : 0 < D.v.center z.v (-e) 0) :
    ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → Q D z e t = 1 := by
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  filter_upwards [neg.eventually (near_on h)] with t ht
  exact fun hn => ht (neg_ne_zero.mpr hn)

lemma Q_off {e : ℝ} (h : D.v.center z.v (-e) 0 < 0) :
    ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → Q D z e t = 0 := by
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  filter_upwards [neg.eventually (near_off h)] with t ht
  exact fun hn => ht (neg_ne_zero.mpr hn)

lemma split_strict {e : ℝ} (h : SplitAt D z q e) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t → diff D q e t < diff D z e (-t) := by
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have a : D.v.center z.v (-e) 0 < D.v.center q.v (-e) 0 := by
    obtain ⟨l,r⟩ := h
    simp only [Arm.center,Row.at2,mul_zero,mul_neg,add_zero] at l r ⊢
    linarith only [l,r]
  rcases lt_or_ge 0 (D.v.center q.v (-e) 0) with k|k
  · filter_upwards [neg.eventually (near_on h.1),near_off h.2,Q_on k] with t hl hr hk
    intro ht
    unfold diff
    rw [hr ht.ne',hk ht.ne',hl (neg_ne_zero.mpr ht.ne')]
    linarith only [(Q_bounds D z e (-t)).2]
  · filter_upwards [neg.eventually (near_on h.1),near_off h.2,
      neg.eventually (Q_off (a.trans_le k))] with t hl hr hk
    intro ht
    unfold diff
    rw [hr ht.ne',hk (neg_ne_zero.mpr ht.ne'),hl (neg_ne_zero.mpr ht.ne')]
    linarith only [(Q_bounds D q e t).1]

lemma Point.nonneg_v (hz : Point D z) : 0 ≤ z.v.y := by
  obtain ⟨_,h⟩ := hz.fit
  exact (abs_nonneg _).trans h.swap.axis_nonneg

lemma diff_order {e : ℝ} (he : UnitDir e) (hz : Point D z) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t → total D z e t = total D z e (-t) →
      diff D z e (-t) ≤ diff D z e t := by
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  by_cases hx : z.v.x = 0
  · have p (t : ℝ) (h : 0 < t) : Q D z e t ≤ P D z e t := by
      unfold Q P Arm.rho
      rw [abs_neg,center_neg,Arm.center]
      apply clip_mono
      apply div_le_div_of_nonneg_right _ (abs_nonneg _)
      simp only [Row.at2,hx,zero_mul,zero_add]
      linarith only [mul_nonneg hz.nonneg_v h.le]
    have q (t : ℝ) (h : 0 < t) : P D z e (-t) ≤ Q D z e (-t) := by
      unfold Q P Arm.rho
      rw [abs_neg (-t),center_neg,Arm.center]
      apply clip_mono
      apply div_le_div_of_nonneg_right _ (abs_nonneg _)
      simp only [Row.at2,hx,zero_mul,zero_add,mul_neg]
      linarith only [mul_nonneg hz.nonneg_v h.le]
    exact Eventually.of_forall fun t ht _ =>
      (sub_nonpos.mpr (q t ht)).trans (sub_nonneg.mpr (p t ht))
  have eqp {c : ℝ} (h : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → P D z e t = c) :
      ∀ᶠ t : ℝ in 𝓝 0, 0 < t → total D z e t = total D z e (-t) →
        diff D z e (-t) ≤ diff D z e t := by
    filter_upwards [h,neg.eventually h] with t ht hn
    intro hpos k
    unfold total at k
    unfold diff
    linarith only [ht hpos.ne',hn (neg_ne_zero.mpr hpos.ne'),k]
  have eqq {c : ℝ} (h : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → Q D z e t = c) :
      ∀ᶠ t : ℝ in 𝓝 0, 0 < t → total D z e t = total D z e (-t) →
        diff D z e (-t) ≤ diff D z e t := by
    filter_upwards [h,neg.eventually h] with t ht hn
    intro hpos k
    unfold total at k
    unfold diff
    linarith only [ht hpos.ne',hn (neg_ne_zero.mpr hpos.ne'),k]
  rcases lt_trichotomy (D.v.center z.v e 0) 0 with l|l|l
  · exact eqp (near_off l)
  · rcases lt_trichotomy (D.v.center z.v (-e) 0) 0 with m|m|m
    · exact eqq (Q_off m)
    · have k : D.v.K (-e) 0 = D.v.K e 0 := by simpa using D.v.even e 0
      simp only [Arm.center,Row.at2,mul_zero,add_zero,k,mul_neg] at l m
      have h : z.v.x * e = 0 := by linarith only [l,m]
      exact (he.ne ((mul_eq_zero.mp h).resolve_left hx)).elim
    · exact eqq (Q_on m)
  · exact eqp (near_on l)

end MaxFive.TwinDup.CaseZero
end
end

/- CaseZeroSaturated -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.CaseZero

variable {D : Model} {s r y w z q : Site}

lemma Full.controls (hz : Point D z) (h : Full D z) :
    1/2 ≤ D.u.K 1 0 + z.u.x ∧ D.u.K 1 0 - z.u.x ≤ -1/2 := by
  obtain ⟨_,f⟩ := hz.fit
  have a := h.1.symm.trans (f.axis.1)
  have b := h.2.symm.trans (f.axis.2)
  have p := (le_min_iff.mp a.le).2
  have m := (le_min_iff.mp b.le).2
  constructor <;> linarith only [p,m]

lemma Full.pos (hz : Point D z) (h : Full D z) :
    D.u.neg z.u 1 0 1 = D.u.s * (D.u.K 1 0 + z.u.x - D.u.s/2) := by
  rw [Arm.neg,Arm.center,Row.at2_x,mul_one,rel_of_nonneg]
  rcases D.u.sign with p|p <;> linarith only [p,(h.controls hz).1]

lemma Full.neg (hz : Point D z) (h : Full D z) :
    D.u.neg z.u (-1) 0 (-1) = 0 := by
  have k : D.u.K (-1) 0 = D.u.K 1 0 := by simpa using D.u.even 1 0
  simp only [Arm.neg,Arm.center,Row.at2,mul_zero,mul_neg,mul_one,add_zero,k]
  rw [rel_of_nonpos,mul_zero]
  rcases D.u.sign with p|p <;> linarith only [p,(h.controls hz).2]

lemma full_sum (S : Sheet D s r y w) (a : Full D s) (b : Full D r) (c : Full D y)
    (d : Full D w) : AxisSum D s r y w := by
  rintro _ (rfl|rfl)
  · rw [a.pos S.ps,b.pos S.pr,c.pos S.py,d.pos S.pw]
    have e := (S.sr.u 1 0).trans (S.yw.u 1 0).symm
    simp only [Row.at2_x] at e
    linear_combination D.u.s * e
  · rw [a.neg S.ps,b.neg S.pr,c.neg S.py,d.neg S.pw]

lemma sum_bound (hz : Point D z) {e : ℝ} (he : UnitDir e) (t : ℝ) :
    -2 * D.kt e t ≤ 1 + t * diff D z e t := by
  have lo (x y : ℝ) : -(D.kt x y + z.t.at2 x y) ≤ D.f z x y := by
    rw [Model.f,Model.A,ite_eq_left hz.zero]
    exact (le_rel _).trans (le_add_of_nonneg_right (D.B_nonneg _ _ _))
  have l := add_le_add (lo e t) (lo (-e) (-t))
  obtain ⟨_,f⟩ := hz.fit
  rw [D.t_even,z.t.at2_neg,f.rho,f.rho] at l
  have p : e * (D.u.rho z.u e t e - D.u.rho z.u (-e) (-t) (-e)) ≤ 1 := by
    have a : D.u.rho z.u e t e ≤ 1 := clip_le _
    have b : 0 ≤ D.u.rho z.u e t e := clip_nonneg _
    have c : D.u.rho z.u (-e) (-t) (-e) ≤ 1 := clip_le _
    have d : 0 ≤ D.u.rho z.u (-e) (-t) (-e) := clip_nonneg _
    rcases he with rfl|rfl <;> linarith only [a,b,c,d]
  unfold diff P Q
  linarith only [p,l]

lemma Hard.regular (h : Hard D z) :
    ∀ᶠ t : ℝ in 𝓝 0, D.u.rho z.u 1 t 1 = 1 ∧ D.u.rho z.u (-1) t (-1) = 0 := by
  have k : D.u.K (-1) 0 = D.u.K 1 0 := by simpa using D.u.even 1 0
  have p : 1/2 < D.u.center z.u 1 0 := by simpa [Arm.center] using h.1
  have m : D.u.center z.u (-1) 0 < -1/2 := by
    simpa [Arm.center,Row.at2,k,sub_eq_add_neg] using h.2
  filter_upwards [(center_cont _ _ _).continuousAt.eventually_const_lt p,
    (center_cont _ _ _).continuousAt.eventually_lt_const m] with t a b
  simp only [Arm.rho,abs_neg,abs_one,div_one]
  exact ⟨clip_top a.le,clip_bot b.le⟩

lemma Clear.raw (hz : Clear D z) (h : Hard D z) {e : ℝ} (he : UnitDir e) :
    ∀ᶠ t : ℝ in 𝓝 0, D.f z e t = -(D.kt e t + z.t.at2 e t) := by
  have u := Full.of_hard hz.toPoint h
  have p : 0 < D.f z e 0 := by
    rcases he with rfl|rfl
    · rw [u.1];exact sub_pos.mpr D.u.hi
    · rw [u.2];exact D.u.lo
  rw [hz.form] at p
  have c : Continuous (fun t : ℝ => -(D.kt e t + z.t.at2 e t)) :=
    ((slice_cont D.t_cont e).add (row_cont z.t e)).neg
  filter_upwards [c.continuousAt.eventually_const_lt (p.trans_eq (rel_strict p))] with t ht
  rw [hz.form,rel_of_nonneg ht.le]

def Best (D : Model) (z : Site) (e t : ℝ) :=
  1 + t * diff D z e t = -2 * D.kt e t ∧
  e * (1-2*D.u.θ) + t * (total D z e t - 2*D.v.θ) = -2 * z.t.at2 e t

lemma Clear.best (hz : Clear D z) (h : Hard D z) {e : ℝ} (he : UnitDir e) :
    ∀ᶠ t : ℝ in 𝓝 0, Best D z e t := by
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  obtain ⟨_,f⟩ := hz.fit
  filter_upwards [h.regular,neg.eventually h.regular,hz.raw h he,
    neg.eventually (hz.raw h he.neg)] with t a b p m
  have aa : e * (D.u.rho z.u e t e - D.u.rho z.u (-e) (-t) (-e)) = 1 ∧
      D.u.rho z.u e t e + D.u.rho z.u (-e) (-t) (-e) = 1 := by
    rcases he with rfl|rfl <;> simp [a.1,a.2,b.1,b.2]
  rw [D.t_even,z.t.at2_neg] at m
  rw [f.rho] at p m
  unfold Best diff total P Q
  constructor
  · linarith only [p,m,aa.1]
  · linear_combination p - m - e * aa.2

lemma Best.same {e t : ℝ} (h₀ : Best D z e 0) (h : Best D z e t) (k : Best D z e (-t))
    (ht : t ≠ 0) : total D z e t = total D z e (-t) := by
  apply mul_left_cancel₀ ht
  have a := h₀.2
  have b := h.2
  have c := k.2
  unfold Row.at2 at a b c
  linarith only [a,b,c]

lemma no_split {p : Site} (hp : Clear D p) (h : Hard D p)
    (hz : Point D z) (hq : Point D q) {e : ℝ} (he : UnitDir e) (cut : SplitAt D z q e) :
    False := by
  have g := hp.best h he
  have g₀ := g.self_of_nhds
  obtain ⟨t,ht,⟨a,b,c⟩,d,_⟩ := both_near
    (g.and ((split_strict cut).and (diff_order he hp.toPoint)))
  have lower : diff D z e (-t) ≤ diff D p e (-t) := by
    have s : (-t) * diff D p e (-t) ≤ (-t) * diff D z e (-t) := by
      linarith only [d.1,sum_bound hz he (-t)]
    apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [s]
  have upper : diff D p e t ≤ diff D q e t := by
    apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [a.1,sum_bound hq he t]
  exact (b ht).not_ge (lower.trans ((c ht (g₀.same a d ht.ne')).trans upper))

lemma no_cut {p : Site} (hp : Clear D p) (h : Hard D p)
    (hz : Point D z) (hq : Point D q) (cut : Cut D z q) : False := by
  obtain ⟨e,he,l|l⟩ := cut
  · exact no_split hp h hz hq he l
  · exact no_split hp h hq hz he l

theorem Sheet.aligned (S : Sheet D s r y w) : Flat D s r y w := by
  apply S.flat
  by_contra k
  obtain ⟨p,hp,h⟩ := hard_exists k
  obtain ⟨a,b,c,d⟩ := S.sites
  obtain ⟨bs,fs,_⟩ := S.fill hp h a
  obtain ⟨br,fr,_⟩ := S.fill hp h b
  obtain ⟨by₀,fy,_⟩ := S.fill hp h c
  obtain ⟨bw,fw,_⟩ := S.fill hp h d
  have v := slope S.toFrame (full_sum S fs fr fy fw) bs br by₀ bw
  rcases v.2.1 with cut|cut
  · exact no_cut hp h S.ps S.pr cut
  · exact no_cut hp h S.py S.pw cut

end MaxFive.TwinDup.CaseZero
end
end

/- CaseZeroCut -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.CaseZero

variable {D : Model} {s r y w z q : Site}

def size (D : Model) (z : Site) := max |D.v.K 1 0| |z.v.x|

lemma norm_v (D : Model) (z : Site) :
    D.v.neg z.v 1 0 0 + D.v.neg z.v (-1) 0 0 = D.v.s * (D.v.K 1 0 + size D z) := by
  have k : D.v.K (-1) 0 = D.v.K 1 0 := by simpa using D.v.even 1 0
  simp only [Arm.neg,Arm.center,Row.at2,mul_zero,zero_div,sub_zero,mul_one,mul_neg,add_zero,
    k,← mul_add,← sub_eq_add_neg]
  rw [rel_even]
  rfl

lemma gap {M N : Bi} (hz : Fit D z M) (hq : Fit D q N)
    (bz : AxisB D z) (bq : AxisB D q) (e : z.u.x = q.u.x) :
    M 1 0 + M (-1) 0 - (N 1 0 + N (-1) 0) = D.v.s * (size D z - size D q) := by
  have k (x : ℝ) : D.u.neg z.u x 0 x = D.u.neg q.u x 0 x := by
    simp [Arm.neg,Arm.center,Row.at2,e]
  have p (a : Row) : a.at2 1 0 + a.at2 (-1) 0 = 0 := by simp [Row.at2]
  rw [hz.minus,hz.minus,hq.minus,hq.minus,bz _ (.inl rfl),bz _ (.inr rfl),
    bq _ (.inl rfl),bq _ (.inr rfl),k,k]
  linarith only [p z.r,p q.r,norm_v D z,norm_v D q]

lemma size_conflict {a b c d k : ℝ} (h : a+b = c+d)
    (ha : max k |a| < max k |b|) (hc : max k |c| = max k |b|)
    (hd : max k |d| = max k |b|) : False := by
  have l : k < max k |b| := (le_max_left _ _).trans_lt ha
  have e {u : ℝ} (he : max k |u| = max k |b|) : |u| = max k |b| := by
    rcases max_choice k |u| with m|m
    · exact (l.ne (m.symm.trans he)).elim
    · exact m.symm.trans he
  have eb := e (u := b) rfl
  have ec := (e hc).trans eb.symm
  have ed := (e hd).trans eb.symm
  have low : |a| < |b| := ((le_max_right k |a|).trans_lt ha).trans_eq eb.symm
  rcases abs_eq_abs.mp (ec.trans ed.symm) with g|g
  · have v := abs_add_le a b
    rw [h,← g,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),ec] at v
    linarith only [v,low]
  · have v : a = -b := by linarith only [h,g]
    rw [v,abs_neg] at low
    exact lt_irrefl _ low

lemma Flat.positive_sign (a : Flat D s r y w) (F : Frame D s r y w) : D.v.s = 1 := by
  rcases D.v.sign with h|h
  · exact h
  have p := gap F.hs F.hr a.bs a.br a.sr
  have c := gap F.hy F.hr a.by₀ a.br ((a.common F).symm.trans a.sr)
  have d := gap F.hw F.hr a.bw a.br (a.yw.symm.trans ((a.common F).symm.trans a.sr))
  simp only [Pi.zero_apply,h] at p c d
  have v := (F.sr.v 1 0).trans (F.yw.v 1 0).symm
  simp only [Row.at2_x] at v
  have m : size D s < size D r := by linarith only [p,a.gain F]
  have n : size D y = size D r := by linarith only [c]
  have o : size D w = size D r := by linarith only [d]
  exact (size_conflict v m n o).elim

lemma Flat.crosses (a : Flat D s r y w) (F : Frame D s r y w) : Cut D s r := by
  by_contra k
  have g (e : ℝ) (he : UnitDir e) : D.L e 0 ≤ 0 := by
    have c := pair_linear (a := D.v.center s.v e 0) (b := D.v.center r.v e 0)
      (fun v => k ⟨e,he,v⟩)
    rw [axis_minus F (a.sum F) a.bs a.br a.by₀ a.bw e he,a.positive_sign F,
      one_mul,c,center_sum F e 0,sub_nonpos]
    exact max_le (add_nonneg (rel_nonneg _) (rel_nonneg _)) (add_le_add (le_rel _) (le_rel _))
  exact (a.gain F).not_ge (add_nonpos (g 1 (.inl rfl)) (g (-1) (.inr rfl)))

end MaxFive.TwinDup.CaseZero
end
end

/- CaseZero -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.CaseZero

variable {D : Model} {s r y w z q : Site}

def Interior (D : Model) (z : Site) := z.u.x = 0 ∧ D.u.K 1 0 = D.u.θ-1/2

lemma Clear.interior (hz : Clear D z) (hq : Clear D q) (h : z.t.x ≠ q.t.x) :
    Interior D z := by
  obtain ⟨_,f⟩ := hz.fit
  obtain ⟨p,m⟩ := hz.silent hq h
  have a := p.symm.trans f.axis.1
  have b := m.symm.trans f.axis.2
  have zero {u v : ℝ} (hu : 0 < u) (e : 0 = min u v) : v = 0 := by
    rcases min_choice u v with r|r
    · exact (hu.ne (e.trans r)).elim
    · exact (e.trans r).symm
  have l := zero (sub_pos.mpr D.u.hi) a
  have k := zero D.u.lo b
  constructor <;> linarith only [l,k]

lemma Interior.mid (h : Interior D z) {e : ℝ} (he : UnitDir e) :
    ∀ᶠ t : ℝ in 𝓝 0, D.u.rho z.u e t e = 1/2 + D.u.center z.u e t := by
  have k : D.u.K e 0 = D.u.K 1 0 := by
    rcases he with rfl|rfl
    · rfl
    · simpa using D.u.even 1 0
  have a : |D.u.center z.u e 0| < 1/2 := by
    simp only [Arm.center,Row.at2,h.1,k,h.2,zero_mul,mul_zero,add_zero]
    rw [abs_lt]
    constructor <;> linarith only [D.u.hi,D.u.lo]
  filter_upwards [(center_cont D.u z.u e).abs.continuousAt.eventually_lt_const a] with t ht
  rw [Arm.rho,he.abs,div_one]
  exact clip_mid ht.le

def LocalEq (D : Model) (z : Site) (e t : ℝ) :=
  D.f z e t = e * (D.u.K e t + 1/2 - D.u.θ) + t * (e * z.u.y + P D z e t - D.v.θ) ∧
  0 ≤ t * (2*e*z.u.y + P D z e t - Q D z e t)

lemma Interior.equations (h : Interior D z) (hz : Point D z) {e : ℝ} (he : UnitDir e) :
    ∀ᶠ t : ℝ in 𝓝 0, LocalEq D z e t := by
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  obtain ⟨_,f⟩ := hz.fit
  filter_upwards [h.mid he,neg.eventually (h.mid he.neg)] with t a b
  have p := f.rho e t
  have m := f.rho (-e) (-t)
  rw [a,Arm.center] at p
  rw [b,center_neg] at m
  simp only [Row.at2,h.1,zero_mul,zero_add] at p m
  unfold LocalEq P Q
  constructor
  · linarith only [p]
  · linarith only [p,m,D.f_nonneg z e t,D.f_nonneg z (-e) (-t)]

lemma Clear.order (hz : Clear D z) (hq : Clear D q) {e : ℝ}
    (h : z.t.at2 e 0 < q.t.at2 e 0) :
    ∀ᶠ t : ℝ in 𝓝 0, D.f q e t ≤ D.f z e t := by
  have c := (row_cont q.t e).sub (row_cont z.t e)
  filter_upwards [c.continuousAt.eventually_const_lt (sub_pos.mpr h)] with t ht
  rw [hz.form,hq.form]
  apply max_le_max le_rfl
  change 0 < q.t.at2 e t - z.t.at2 e t at ht
  linarith only [ht]

lemma coefficient {a b : ℝ → ℝ} {c : ℝ}
    (h : (∀ᶠ t : ℝ in 𝓝 0, a t ≤ b t) ∨ (∀ᶠ t : ℝ in 𝓝 0, b t ≤ a t))
    (k : ∀ᶠ t : ℝ in 𝓝 0, a t - b t = t*c) : c = 0 := by
  rcases h with h|h
  · obtain ⟨t,ht,⟨i,j⟩,l,m⟩ := both_near (h.and k)
    apply mul_left_cancel₀ ht.ne'
    linarith only [i,j,l,m]
  · obtain ⟨t,ht,⟨i,j⟩,l,m⟩ := both_near (h.and k)
    apply mul_left_cancel₀ ht.ne'
    linarith only [i,j,l,m]

lemma cut_forces_zero (hz : Clear D z) (hq : Clear D q) (h : z.t.x ≠ q.t.x)
    {e : ℝ} (he : UnitDir e) (cut : SplitAt D z q e) : z.u.y + q.u.y = 0 := by
  have ne : z.t.at2 e 0 ≠ q.t.at2 e 0 := by
    simp only [Row.at2,mul_zero,add_zero]
    exact fun l => h (mul_right_cancel₀ he.ne l)
  have order : (∀ᶠ t : ℝ in 𝓝 0, D.f z e t ≤ D.f q e t) ∨
      (∀ᶠ t : ℝ in 𝓝 0, D.f q e t ≤ D.f z e t) := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact .inr (hz.order hq l)
    · exact .inl (hq.order hz l)
  have x := (hz.interior hq h).equations hz.toPoint he
  have y₀ := (hq.interior hz h.symm).equations hq.toPoint he
  have on := near_on cut.1
  have off := near_off cut.2
  have v : e * (z.u.y - q.u.y) + 1 = 0 := by
    apply coefficient order
    filter_upwards [x,y₀,on,off] with t i j l m
    rw [i.1,j.1]
    by_cases ht : t = 0
    · simp [ht]
    · rw [l ht,m ht]
      ring
  obtain ⟨t,ht,⟨i,l⟩,j,m⟩ := both_near ((x.and on).and (y₀.and off))
  have g := i.1.2
  have d := m.1.2
  rw [i.2 ht.ne'] at g
  rw [m.2 (neg_ne_zero.mpr ht.ne')] at d
  have gl := nonneg_of_mul_nonneg_right g ht
  have dl : 2*e*q.u.y + 0 - Q D q e (-t) ≤ 0 := by
    apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [d]
  apply mul_left_cancel₀ he.ne
  linarith only [v,gl,dl,(Q_bounds D z e t).1,(Q_bounds D q e (-t)).2]

lemma row_conflict (hz : Clear D z) (hq : Clear D q) (h : z.t.x ≠ q.t.x)
    (pair : Pair D z q) (cut : Cut D z q) : False := by
  have a := (hz.interior hq h).1
  have b := (hq.interior hz h.symm).1
  have x := pair.u 1 0
  have y₀ := pair.u 0 1
  simp only [Row.at2_x,Row.at2_y] at x y₀
  have bx : D.u.b.x = 0 := by linarith only [a,b,x]
  have by₀ : D.u.b.y = 0 := by
    obtain ⟨e,he,k|k⟩ := cut
    · exact y₀.symm.trans (cut_forces_zero hz hq h he k)
    · exact y₀.symm.trans ((add_comm _ _).trans (cut_forces_zero hq hz h.symm he k))
  exact D.free (by simp [Row.det,bx,by₀])

theorem Sheet.rigid (S : Sheet D s r y w) (p : 0 < s.N) (q : 0 < r.N) :
    s.t.x = r.t.x := by
  by_contra h
  exact row_conflict ⟨S.ps,p⟩ ⟨S.pr,q⟩ h S.sr (S.aligned.crosses S.toFrame)

end MaxFive.TwinDup.CaseZero

namespace MaxFive.TwinDup

theorem case_zero {D : Model} {s r y w : Site}
    (hs : Fit D s D.L) (hr : Fit D r 0) (hy : Fit D y 0) (hw : Fit D w 0)
    (hsr : Pair D s r) (hyw : Pair D y w)
    (ht : s.T=0 ∧ r.T=0 ∧ y.T=0 ∧ w.T=0)
    (hn : (0<s.N ∨ 0<r.N) ∧ 0<y.N ∧ ((0<s.N ∧ 0<r.N) ∨ 0<w.N)) : False := by
  have S : CaseZero.Sheet D s r y w := ⟨⟨hs,hr,hy,hw,hsr,hyw⟩,ht,hn⟩
  have a := S.aligned
  have b := S.swapped.aligned
  rcases hn.2.2 with ⟨p,q⟩|n
  · exact CaseZero.compare_t S.toFrame a b ht (Row.ext (S.rigid p q) (S.swapped.rigid p q))
  · exact CaseZero.compare S.toFrame a b (.inr ⟨hn.2.1,n⟩)

end MaxFive.TwinDup
end
end

/- CaseZeroPairAxis -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.CaseZeroPair

open CaseZero
variable {D : Model} {u v w r z : Site}

structure Block (D : Model) (u v w r : Site) : Prop where
  hu : Fit D u 0
  hv : Fit D v 0
  hw : Fit D w 0
  hr : Fit D r D.L
  uw : Pair D u w
  vr : Pair D v r
  du : Dry D u
  dv : Dry D v
  tw : w.T = 0
  tr : r.T = 0
  nw : 0 < w.N ∨ 0 < r.N
  nz : u.N=0 ∨ v.N=0 ∨ w.N=0 ∨ r.N=0

lemma carrier_bound (D : Model) (t : z.T = 0) :
    -2*D.kt 1 0 ≤ D.A z 1 0 + D.A z (-1) 0 := by
  have e : D.kt (-1) 0 = D.kt 1 0 := by simpa using D.t_even 1 0
  have k : z.t.at2 (-1) 0 = -z.t.at2 1 0 := by simpa using z.t.at2_neg 1 0
  rw [Model.A,Model.A,ite_eq_left t,ite_eq_left t,e,k]
  linarith only [le_rel (-(D.kt 1 0 + z.t.at2 1 0)),le_rel (-(D.kt 1 0 + -z.t.at2 1 0))]

lemma nonneg_kn (b : AxisB D z) (t : z.N = 0) : 0 ≤ D.kn 1 0 := by
  have e : D.kn (-1) 0 = D.kn 1 0 := by simpa using D.n_even 1 0
  have k : z.n.at2 (-1) 0 = -z.n.at2 1 0 := by simpa using z.n.at2_neg 1 0
  have p := b 1 (.inl rfl)
  have m := b (-1) (.inr rfl)
  rw [Model.B,ite_eq_left t] at p m
  rw [e,k] at m
  linarith only [p,m,le_rel (-(D.kn 1 0 + z.n.at2 1 0)),le_rel (-(D.kn 1 0 + -z.n.at2 1 0))]

namespace Block

variable (h : Block D u v w r)
include h

lemma swap : Block D.swap u.swap v.swap w.swap r.swap :=
  ⟨h.hu.swap,h.hv.swap,h.hw.swap,h.hr.swapL,h.uw.swap,h.vr.swap,h.du.swap,h.dv.swap,
    h.tw,h.tr,h.nw,h.nz⟩

lemma ux : u.u.x = 0 := (h.du.axis h.hu).1
lemma vx : v.u.x = 0 := (h.dv.axis h.hv).1
lemma ku : D.u.K 1 0 = D.u.θ-1/2 := (h.du.axis h.hu).2

lemma wx : w.u.x = D.u.b.x := by
  simpa only [Row.at2_x,h.ux,zero_add] using h.uw.u 1 0

lemma rx : r.u.x = D.u.b.x := by
  simpa only [Row.at2_x,h.vx,zero_add] using h.vr.u 1 0

lemma nonneg : 0 ≤ D.u.b.x := h.hw.u_nonneg.trans_eq h.wx

lemma kt (p : 0 < D.u.b.x) : -2*D.kt 1 0 = gain D.u D.u.b.x := by
  have f {z : Site} {M : Bi} (a : Fit D z M) (t : z.T = 0) (n : 0 < z.N)
      (e : z.u.x = D.u.b.x) : -2*D.kt 1 0 = gain D.u D.u.b.x := by
    obtain ⟨l,m⟩ := a.axis_active h.ku (p.trans_eq e.symm)
    have k := t_sum D t n 1 0 l (by simpa only [neg_zero] using m)
    rw [neg_zero,a.axis_sum h.ku,e] at k
    exact k.symm
  rcases h.nw with n|n
  · exact f h.hw h.tw n h.wx
  · exact f h.hr h.tr n h.rx

lemma axisB {z : Site} {M : Bi} (a : Fit D z M) (t : z.T = 0) (e : z.u.x = D.u.b.x) :
    AxisB D z := by
  have k := a.axis_sum h.ku
  rw [e,Model.f,Model.f] at k
  have l : gain D.u D.u.b.x ≤ D.A z 1 0 + D.A z (-1) 0 := by
    rcases h.nonneg.eq_or_lt with p|p
    · rw [← p,gain,min_eq_right (sub_nonneg.mpr D.u.hi.le),min_eq_right D.u.lo.le,zero_add]
      exact add_nonneg (D.A_nonneg _ _ _) (D.A_nonneg _ _ _)
    · rw [← h.kt p]
      exact carrier_bound D t
  rintro _ (rfl|rfl) <;> linarith only [k,l,D.B_nonneg z 1 0,D.B_nonneg z (-1) 0]

lemma bw : AxisB D w := h.axisB h.hw h.tw h.wx
lemma br : AxisB D r := h.axisB h.hr h.tr h.rx

lemma kn : 0 ≤ D.kn 1 0 := by
  rcases h.nz with n|n|n|n
  · exact nonneg_kn (fun e _ => h.du.B e 0) n
  · exact nonneg_kn (fun e _ => h.dv.B e 0) n
  · exact nonneg_kn h.bw n
  · exact nonneg_kn h.br n

lemma speed : Speed D.v.s (r.v.x - v.v.x) (w.v.x - u.v.x) := by
  have F : CaseZero.Frame D r v w u := ⟨h.hr,h.hv,h.hw,h.hu,h.vr.symm,h.uw.symm⟩
  have s : AxisSum D r v w u := by
    intro e _
    simp only [Arm.neg,Arm.center,Row.at2,h.wx,h.rx,h.ux,h.vx,mul_zero,add_zero]
  exact (slope F s h.br (fun e _ => h.dv.B e 0) h.bw (fun e _ => h.du.B e 0)).1

lemma wz : w.v.x = D.v.b.x - u.v.x := by
  have e := h.uw.v 1 0
  simp only [Row.at2_x] at e
  linarith only [e]

lemma rz₀ : r.v.x = D.v.b.x - v.v.x := by
  have e := h.vr.v 1 0
  simp only [Row.at2_x] at e
  linarith only [e]

lemma opposite : v.v.x = -u.v.x := by
  rcases dry_same h.hu h.hv h.du h.dv with ⟨_,g⟩|⟨_,g⟩
  · have a := h.speed
    rw [Speed,h.wz,h.rz₀,g,sub_self,mul_zero] at a
    exact (lt_irrefl _ a).elim
  · rw [g];simp [Row.neg]

lemma rz : r.v.x = D.v.b.x + u.v.x := by rw [h.rz₀,h.opposite,sub_neg_eq_add]

lemma sign : 0 < D.v.s * D.v.b.x * u.v.x := by
  have a := h.speed
  rw [Speed,h.rz,h.wz,h.opposite] at a
  rcases D.v.sign with k|k
  · rw [k,one_mul,sub_pos] at a
    rw [k,one_mul]
    nlinarith only [sq_lt_sq.mpr a]
  · rw [k,neg_one_mul,neg_pos,sub_neg] at a
    rw [k,neg_one_mul]
    nlinarith only [sq_lt_sq.mpr a]

lemma dn : u.v.x ≠ 0 := right_ne_zero_of_mul h.sign.ne'
lemma bn : D.v.b.x ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h.sign.ne')
lemma k_bound : |D.v.K 1 0| ≤ |u.v.x| := h.du.off_large h.hu h.dn
lemma d_bound : |u.v.x| ≤ 1/2 := h.du.swap.off_bound h.hu.swap

end Block

end MaxFive.TwinDup.CaseZeroPair
end
end

/- CaseZeroPair -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.CaseZeroPair

open CaseZero
variable {D : Model} {u v w r z : Site}

namespace Block
variable (h : Block D u v w r)
include h

lemma flip : Block D.flip (u.flip D) (v.flip D) (w.flip D) (r.flip D) :=
  ⟨h.hu.flip,h.hv.flip,h.hw.flip,h.hr.flip_L,h.uw.flip,h.vr.flip,h.du.flip,h.dv.flip,
    h.tw,h.tr,h.nw,h.nz⟩

lemma pos_if (p : 0 < D.v.b.x) : 0 < D.u.b.x := by
  refine lt_of_le_of_ne h.nonneg ?_
  intro k
  have opp : v.u.y = -u.u.y := h.swap.opposite
  have yr := h.vr.u 0 1
  have yw := h.uw.u 0 1
  simp only [Row.at2_y] at yr yw
  apply (show D.u.b.y ≠ 0 from h.swap.bn)
  rcases h.dn.lt_or_gt with a|a
  · have g := Cross.same_edge h.hv h.dv h.hw (h.wx.trans k.symm)
      (by rw [h.opposite]; exact neg_pos.mpr a) (by rw [h.wz];linarith only [a,p])
    linarith only [g,opp,yw]
  · have g := Cross.same_edge h.hu h.du h.hr (h.rx.trans k.symm) a
      (by rw [h.rz];linarith only [a,p])
    linarith only [g,opp,yr]

lemma pos : 0 < D.u.b.x := by
  rcases h.bn.lt_or_gt with k|k
  · exact h.flip.pos_if (neg_pos.mpr k)
  · exact h.pos_if k

lemma small : |D.u.K 1 0| < 1/2 := by
  rw [h.ku,abs_lt]
  constructor <;> linarith only [D.u.hi,D.u.lo]

lemma base : 0 = 2*D.H 1 0 + D.u.s*D.u.θ + D.v.s*(D.v.K 1 0 + |u.v.x|) := by
  have a := h.hu.sum_neg 1 0
  have t : |(0:ℝ) - D.u.s*1/2| = 1/2 := by
    rcases D.u.sign with k|k <;> rw [k] <;> norm_num
  simp only [Pi.zero_apply,neg_zero,Row.at2_x,h.ux,t,mul_zero,zero_div,sub_zero,
    h.du.B,add_zero,max_eq_right h.small.le,max_eq_right h.k_bound] at a
  rw [h.ku] at a
  linarith only [a]

lemma first (ex : D.Exact) : 0 = 2*D.kn 1 0 + gain D.u D.u.b.x +
    D.u.s*D.u.θ + D.v.s*(D.v.K 1 0 + |u.v.x|) := by
  have a := h.base
  rw [ex] at a
  linarith only [a,h.kt h.pos]

lemma second : D.u.s * (max |D.u.K 1 0| |D.u.b.x-D.u.s/2| - 1/2) +
    D.v.s * (max |D.v.K 1 0| |D.v.b.x-u.v.x| - |u.v.x|) = 0 := by
  have a := h.hw.sum_neg 1 0
  simp only [Pi.zero_apply,neg_zero,Row.at2_x,h.wx,h.wz,mul_zero,mul_one,zero_div,
    sub_zero,h.bw 1 (.inl rfl),h.bw (-1) (.inr rfl),add_zero] at a
  have k := h.base
  have d : D.u.K 1 0 + 1/2 = D.u.θ := by linarith only [h.ku]
  linear_combination k - a - D.u.s * d

lemma two_pos (ex : D.Exact) (p : D.u.s = 1) (q : D.v.s = 1) : False := by
  have a := h.first ex
  rw [p,q,one_mul,one_mul] at a
  have m : 0 ≤ gain D.u D.u.b.x := by
    exact add_nonneg (le_min (sub_nonneg.mpr D.u.hi.le) h.nonneg) (le_min D.u.lo.le h.nonneg)
  linarith only [a,h.kn,m,D.u.lo,(abs_le.mp h.k_bound).1]

lemma neg_gain (q : D.v.s = -1) :
    0 < D.u.s * (max |D.u.K 1 0| |D.u.b.x-D.u.s/2| - 1/2) := by
  have a := h.sign
  rw [q] at a
  have l : |u.v.x| < |D.v.b.x-u.v.x| := sq_lt_sq.mp (by
    nlinarith only [a,sq_nonneg D.v.b.x])
  have k := h.second
  rw [q,neg_one_mul] at k
  linarith only [k,l,le_max_right |D.v.K 1 0| |D.v.b.x-u.v.x|]

lemma neg_wide (q : D.v.s = -1) : D.u.s = 1 ∧ 1 < D.u.b.x := by
  have a := h.neg_gain q
  rcases D.u.sign with p|p
  · rw [p,one_mul,sub_pos] at a
    have g := (lt_max_iff.mp a).resolve_left (not_lt_of_ge h.small.le)
    refine ⟨p,?_⟩
    rcases lt_abs.mp g with k|k <;> linarith only [h.pos,k]
  · rw [p,neg_one_mul,neg_pos,sub_neg] at a
    have g := (le_max_right _ _).trans_lt a
    linarith only [h.pos,g,le_abs_self (D.u.b.x-(-1)/2)]

lemma neg_impossible (ex : D.Exact) (q : D.v.s = -1) : False := by
  obtain ⟨p,k⟩ := h.neg_wide q
  have d := gain_full (i := D.u) (a := D.u.b.x) (max_le (D.u.hi.le.trans k.le)
    (by linarith only [D.u.lo,k]))
  have a := h.first ex
  rw [p,q,d,one_mul,neg_one_mul] at a
  linarith only [a,h.kn,D.u.lo,h.d_bound,(abs_le.mp h.k_bound).2]

theorem impossible (ex : D.Exact) : False := by
  rcases D.v.sign with q|q
  · rcases D.u.sign with p|p
    · exact h.two_pos ex p q
    · exact h.swap.neg_impossible ex.swap p
  · exact h.neg_impossible ex q

end Block
end MaxFive.TwinDup.CaseZeroPair

namespace MaxFive.TwinDup

theorem case_zero_dry_pair {D : Model} {u v w r : Site} (ex : D.Exact)
    (hu : Fit D u 0) (hv : Fit D v 0) (hw : Fit D w 0) (hr : Fit D r D.L)
    (huw : Pair D u w) (hvr : Pair D v r) (du : Dry D u) (dv : Dry D v)
    (tw : w.T=0) (tr : r.T=0) (nw : 0<w.N ∨ 0<r.N)
    (nz : u.N=0 ∨ v.N=0 ∨ w.N=0 ∨ r.N=0) : False :=
  CaseZeroPair.Block.impossible (D := D) (u := u) (v := v) (w := w) (r := r)
    ⟨hu,hv,hw,hr,huw,hvr,du,dv,tw,tr,nw,nz⟩ ex

theorem case_zero_pair {D : Model} {u v w r : Site} (ex : D.Exact)
    (hu : Fit D u 0) (hv : Fit D v 0) (hw : Fit D w 0) (hr : Fit D r D.L)
    (huw : Pair D u w) (hvr : Pair D v r) (du : Dual u) (dv : Dual v)
    (tw : w.T=0) (tr : r.T=0) (nw : 0<w.N ∨ 0<r.N) (nz : w.N=0 ∨ r.N=0) : False :=
  case_zero_dry_pair ex hu hv hw hr huw hvr (du.dry D) (dv.dry D) tw tr nw
    (.inr (.inr nz))

end MaxFive.TwinDup
end
end

/- TwinDupDryFlat -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

variable {D : Model} {z w : Site} {M : Bi}

variable {P : Bi}

lemma rho_symm (i : Arm) {p : Row} (hp : p.x=0) (hq : p.y=0) (y : ℝ) :
    i.rho p (-1) (-y) (-y) = i.rho p 1 y y := by
  rw [Arm.rho,Arm.rho,Arm.ncenter,Arm.center,abs_neg]
  simp [Row.at2,hp,hq]

lemma clip_half {x : ℝ} (h : clip x = 1/2) : x = 0 := by
  rcases le_total (1/2) x with h₁|h₁
  · rw [clip_top h₁] at h;norm_num at h
  rcases le_total x (-1/2) with h₂|h₂
  · rw [clip_bot h₂] at h;norm_num at h
  rw [clip_mid (abs_le.mpr ⟨by linarith only [h₂],h₁⟩)] at h
  linarith only [h]

lemma Dry.k_zero (dz : Dry D z) (hz : Fit D z M) (dw : Dry D w) (hw : Fit D w P)
    (ez : z.v.x=0) (ew : w.v.x≠0) : D.v.K 1 0 = 0 := by
  by_contra e
  have a := dz.same_mag hz dw hw (Or.inl e) (Or.inl e)
  rw [(dz.off_zero hz).mp ez,abs_zero] at a
  exact ew ((dw.off_zero hw).mpr (abs_eq_zero.mp a.symm))

lemma Dry.k_flat (dz : Dry D z) (hz : Fit D z M) (dw : Dry D w) (hw : Fit D w P)
    (ez : z.v.x=0) (ew : w.v.x≠0) :
    ∀ᶠ y : ℝ in 𝓝[≠] 0, D.v.K 1 y = 0 := by
  have ek := dz.k_zero hz dw hw ez ew
  have hn : ∀ᶠ y : ℝ in 𝓝[≠] 0, y ≠ 0 := eventually_mem_nhdsWithin
  filter_upwards [hn,dz.near hz,dw.near hw,D.v.ends w.v] with y hn e f u
  have eq := sub_left_inj.mp (mul_left_cancel₀ hn (e.2.trans f.2.symm))
  rw [rho_symm _ ez (dz.vy hz)] at eq
  have mid : D.v.rho z.v 1 y y = 1/2 := by
    rcases lt_or_gt_of_ne ew with hw'|hw'
    · rw [u.2.1 (by linarith only [ek,hw']),u.2.2.1 (by linarith only [ek,hw'])] at eq
      linarith only [eq]
    · rw [u.1 (by linarith only [ek,hw']),u.2.2.2 (by linarith only [ek,hw'])] at eq
      linarith only [eq]
  simp only [Arm.rho,Arm.center,Row.at2,ez,dz.vy hz,zero_mul,add_zero] at mid
  exact (div_eq_zero_iff.mp (clip_half mid)).resolve_right (abs_ne_zero.mpr hn)

def Flat (M : Bi) := ∀ᶠ y : ℝ in 𝓝 0,
    (M 1 y + M (-1) (-y)) + (M 1 (-y) + M (-1) y) = 2*(M 1 0 + M (-1) 0)

lemma flat_zero : Flat 0 := Eventually.of_forall (by intro y;simp)

lemma small_abs {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∀ᶠ y : ℝ in 𝓝 0, |a+b*y| + |a+b*(-y)| = 2*|a| := by
  have ht : Continuous (fun y : ℝ => |b*y|) := (continuous_const.mul continuous_id).abs
  have e : ∀ᶠ y : ℝ in 𝓝 0, |b*y| < |a| :=
    ht.continuousAt.eventually_lt_const (by simpa using abs_pos.mpr ha)
  filter_upwards [e] with y h
  have f := half_abs_add_sub a (b*y)
  rw [max_eq_left h.le] at f
  rw [mul_neg,← sub_eq_add_neg]
  linarith only [f]

lemma flat_L {D : Model} (h : D.L 1 0 + D.L (-1) 0 ≠ 0) : Flat D.L := by
  have e := D.Lsum 1 0
  simp only [neg_zero,Row.at2_x] at e
  have k : D.X.x-D.Z.x ≠ 0 := by intro c;rw [c,abs_zero,mul_zero] at e;exact h e
  filter_upwards [small_abs k (D.X.y-D.Z.y)] with y hy
  have a := D.Lsum 1 y
  have b := D.Lsum 1 (-y)
  simp only [Row.at2,mul_one,neg_neg] at a b
  rw [show (D.X.x+D.X.y*y) - (D.Z.x+D.Z.y*y)=D.X.x-D.Z.x+(D.X.y-D.Z.y)*y by ring] at a
  rw [show (D.X.x+D.X.y*(-y)) - (D.Z.x+D.Z.y*(-y))=D.X.x-D.Z.x+(D.X.y-D.Z.y)*(-y) by ring] at b
  linarith only [a,b,e,hy]

lemma Dry.flat_u (dz : Dry D z) (hz : Fit D z M) :
    ∀ᶠ y : ℝ in 𝓝 0,
      max |D.u.K 1 y| |z.u.at2 1 y+D.u.s*1/2| +
      max |D.u.K 1 (-y)| |z.u.at2 1 (-y)+D.u.s*1/2| = 1 := by
  obtain ⟨e,k⟩ := dz.axis hz
  have ks : |D.u.K 1 0|< |D.u.s*1/2| := by
    rw [k]
    rcases D.u.sign with a|a <;> rw [a] <;> norm_num <;> rw [abs_lt] <;>
      constructor <;> linarith only [D.u.lo,D.u.hi]
  have c : Continuous (fun y : ℝ => |D.u.s*1/2+z.u.y*y|) :=
    (continuous_const.add (continuous_const.mul continuous_id)).abs
  have h : ∀ᶠ y : ℝ in 𝓝 0, |D.u.K 1 y| < |D.u.s*1/2 + z.u.y*y| :=
    D.u.cont.slope.abs.continuousAt.eventually_lt c.continuousAt (by simpa using ks)
  have n : Tendsto (fun y : ℝ => -y) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  have g : D.u.s*1/2 ≠ 0 := by simpa using D.u.s_ne
  filter_upwards [h,n.eventually h,small_abs g z.u.y] with y a b f
  simp only [Row.at2,e,zero_mul,zero_add]
  rw [add_comm (z.u.y*y),add_comm (z.u.y*(-y)),max_eq_right a.le,max_eq_right b.le,f]
  rcases D.u.sign with m|m <;> rw [m] <;> norm_num

end MaxFive.TwinDup
end
end

/- TwinDupDryGap -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

variable {D : Model} {z w : Site} {M : Bi}

variable {P : Bi}

lemma Dry.cross_diff (dz : Dry D z) (hz : Fit D z M) (dw : Dry D w) (hw : Fit D w P)
    (y : ℝ) (h : D.v.K 1 y=0) :
    M 1 y + M (-1) (-y) - (P 1 y + P (-1) (-y)) =
      D.u.s*(max |D.u.K 1 y| |z.u.at2 1 y+D.u.s*1/2| -
        max |D.u.K 1 y| |w.u.at2 1 y+D.u.s*1/2|) +
      D.v.s*(|z.v.x+(D.v.s/2)*y| - |w.v.x+(D.v.s/2)*y|) := by
  have a := hz.sum_pos 1 y
  have b := hw.sum_pos 1 y
  have g (c : ℝ) : max (0:ℝ) |c|=|c| := max_eq_right (abs_nonneg _)
  rw [h,dz.A,dz.A,abs_zero,g,
    show z.v.at2 1 y+D.v.s*y/2 = z.v.x+D.v.s/2*y by rw [Row.at2,dz.vy hz];ring] at a
  rw [h,dw.A,dw.A,abs_zero,g,
    show w.v.at2 1 y+D.v.s*y/2 = w.v.x+D.v.s/2*y by rw [Row.at2,dw.vy hw];ring] at b
  linarith only [a,b]

lemma Dry.one_blank (dz : Dry D z) (hz : Fit D z M) (dw : Dry D w) (hw : Fit D w P)
    (ez : z.v.x=0) (ew : w.v.x≠0) (hm : Flat M) (hp : Flat P) : False := by
  have k := dz.k_flat hz dw hw ez ew
  have eg := dz.k_zero hz dw hw ez ew
  have dn : Tendsto (fun y : ℝ => -y) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left
        (show 𝓝[≠] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    · filter_upwards [eventually_mem_nhdsWithin] with y hy
      exact neg_ne_zero.mpr (show y ≠ 0 from hy)
  have hn : ∀ᶠ y : ℝ in 𝓝[≠] 0, y ≠ 0 := eventually_mem_nhdsWithin
  have good := (hm.and (hp.and ((dz.flat_u hz).and
    ((dw.flat_u hw).and (small_abs ew (D.v.s/2)))))).filter_mono
      (show 𝓝[≠] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  obtain ⟨y,hy,ak,bk,m,p,a,b,c⟩ := (hn.and (k.and ((dn.eventually k).and good))).exists
  have i := dz.cross_diff hz dw hw y ak
  have j := dz.cross_diff hz dw hw (-y) bk
  have o := dz.cross_diff hz dw hw 0 eg
  have zero : |z.v.x+D.v.s/2*y| + |z.v.x+D.v.s/2*(-y)| = |y| := by
    rw [ez,zero_add,zero_add,mul_neg,abs_neg,abs_mul]
    rcases D.v.sign with e|e <;> rw [e] <;> norm_num <;> ring
  rw [neg_neg] at j
  simp only [Row.at2_x,(dz.axis hz).1,(dw.axis hw).1,mul_zero,add_zero,neg_zero,ez,abs_zero] at o
  have r : D.v.s * |y| = 0 := by
    linear_combination m - p - i - j + 2*o - D.u.s*(a-b) + D.v.s*(c-zero)
  exact mul_ne_zero D.v.s_ne (abs_ne_zero.mpr hy) r

lemma Dry.sum_nonzero (dz : Dry D z) (hz : Fit D z M) (dw : Dry D w) (hw : Fit D w P)
    (ez : z.v.x=0) (ew : w.v.x≠0) : M 1 0 + M (-1) 0 ≠ P 1 0 + P (-1) 0 := by
  intro he
  have e := dz.axis_diff hz dw hw
  rw [dz.k_zero hz dw hw ez ew,ez,abs_zero,max_self,max_eq_right (abs_nonneg _),
    he,sub_self,zero_sub] at e
  exact mul_ne_zero D.v.s_ne (neg_ne_zero.mpr (abs_ne_zero.mpr ew)) e.symm

lemma Dry.zero_iff (dz : Dry D z) (hz : Fit D z D.L) (dw : Dry D w) (hw : Fit D w 0) :
    z.v.x = 0 ↔ w.v.x = 0 := by
  constructor
  · intro ez
    by_contra ew
    have n := dz.sum_nonzero hz dw hw ez ew
    simp only [Pi.zero_apply,zero_add] at n
    exact dz.one_blank hz dw hw ez ew (flat_L n) flat_zero
  · intro ew
    by_contra ez
    have n := dw.sum_nonzero hw dz hz ew ez
    simp only [Pi.zero_apply,zero_add] at n
    exact dw.one_blank hw dz hz ew ez flat_zero (flat_L (Ne.symm n))

lemma Dry.x_eq (dz : Dry D z) (hz : Fit D z D.L) (dw : Dry D w) (hw : Fit D w 0) :
    D.X.x = D.Z.x := by
  have e : |z.v.x| = |w.v.x| := by
    by_cases a : z.v.x=0
    · rw [a,(dz.zero_iff hz dw hw).mp a]
    have b := mt (dz.zero_iff hz dw hw).mpr a
    exact dz.swap.same_mag hz.swap dw.swap hw.swap
      (.inr (mt (dz.off_zero hz).mpr a)) (.inr (mt (dw.off_zero hw).mpr b))
  have v := dz.axis_diff hz dw hw
  have u := D.Lsum 1 0
  simp only [e,sub_self,mul_zero,Pi.zero_apply,add_zero,sub_zero] at v
  rw [neg_zero,Row.at2_x,Row.at2_x,v] at u
  exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith only [u]))

theorem dry_gap (hz : Fit D z D.L) (hw : Fit D w 0) (dz : Dry D z) (dw : Dry D w) : False := by
  have a := dz.x_eq hz dw hw
  have b : D.X.y = D.Z.y := dz.swap.x_eq hz.swapL dw.swap hw.swap
  exact D.ind (by rw [Row.det,a,b,mul_comm,sub_self])

end MaxFive.TwinDup
end
end

/- TwinDupSquare -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup


structure Square (D : Model) (y s w r : Site) : Prop where
  ex : D.Exact
  hy : Fit D y 0
  hs : Fit D s D.L
  hw : Fit D w 0
  hr : Fit D r 0
  yw : Pair D y w
  sr : Pair D s r

def Carries (y w : Site) := w.T ≤ y.N ∧ y.T ≤ w.N

namespace Carries
variable {y w : Site}

theorem symm (h : Carries y w) : Carries w y := ⟨h.2,h.1⟩

theorem active (h : Carries y w) (no : Dual y → Dual w → False) (p : 0 < y.T)
    (n : 0 ≤ w.T) : w.T=0 ∧ 0<w.N := by
  have m := p.trans_le h.2
  exact ⟨(n.eq_or_lt.resolve_right fun q => no ⟨p,q.trans_le h.1⟩ ⟨q,m⟩).symm,m⟩

theorem blank (h : Carries y w) (no : Dual y → Dual w → False) (e : y.T=w.T)
    (a : 0 ≤ y.T) (b : 0 ≤ w.T) : y.T=0 ∧ w.T=0 := by
  have f := (a.eq_or_lt.resolve_right fun g => g.ne' (e.trans (h.active no g b).1)).symm
  exact ⟨f,e.symm.trans f⟩

end Carries

namespace Square
variable {D : Model} {y s w r : Site} (q : Square D y s w r)
include q

theorem first (p : Dual y) (n : Dual w) : False :=
  case_doubled q.hs q.hr q.hy q.hw q.sr q.yw (.inr ⟨p,n⟩)

theorem second (p : Dual s) (n : Dual r) : False :=
  case_doubled q.hs q.hr q.hy q.hw q.sr q.yw (.inl ⟨p,n⟩)

theorem positive (u : Dual y) (v : Dual s) : False :=
  dry_gap q.hs q.hy (v.dry D) (u.dry D)

theorem negative (u : Dual y) (v : Dual r) (nw : 0<w.N ∨ 0<s.N) : False := by
  have a : 0<w.N → w.T=0 := fun f => (q.hw.ht.eq_or_lt.resolve_right
    fun g => q.first u ⟨g,f⟩).symm
  have b : 0<s.N → s.T=0 := fun f => (q.hs.ht.eq_or_lt.resolve_right
    fun g => q.second ⟨g,f⟩ v).symm
  rcases q.hw.hn.eq_or_lt with z|p
  · have n := nw.resolve_left (fun f => f.ne z)
    rcases q.hw.ht.eq_or_lt with f|g
    · exact case_zero_pair q.ex q.hy q.hr q.hw q.hs q.yw q.sr.symm u v f.symm
        (b n) nw (.inl z.symm)
    · exact case_both q.ex q.hy q.hr q.hw q.hs q.yw q.sr.symm u v
        (.inl ⟨g,z.symm,b n,n⟩)
  rcases q.hs.hn.eq_or_lt with z|n
  · rcases q.hs.ht.eq_or_lt with f|g
    · exact case_zero_pair q.ex q.hy q.hr q.hw q.hs q.yw q.sr.symm u v (a p)
        f.symm nw (.inr z.symm)
    · exact case_both q.ex q.hy q.hr q.hw q.hs q.yw q.sr.symm u v
        (.inr ⟨a p,p,g,z.symm⟩)
  exact case_cross q.hy q.hr q.hw q.hs q.yw q.sr.symm (u.dry D) (v.dry D) p n

theorem plain (c : Carries y w) (d : Carries s r) (a : y.T=w.T) (b : s.T=r.T)
    (p : 0<y.N ∨ 0<w.N) (n : 0<s.N ∨ 0<r.N) (k : (0<y.N ∧ 0<w.N) ∨ (0<s.N ∧ 0<r.N)) :
    False := by
  obtain ⟨t,u⟩ := c.blank q.first a q.hy.ht q.hw.ht
  obtain ⟨g,h⟩ := d.blank q.second b q.hs.ht q.hr.ht
  rcases p with l|l
  · exact case_zero q.hs q.hr q.hy q.hw q.sr q.yw ⟨g,h,t,u⟩
      ⟨n,l,k.elim (fun z => .inr z.2) Or.inl⟩
  exact case_zero q.hs q.hr q.hw q.hy q.sr q.yw.symm ⟨g,h,u,t⟩
    ⟨n,l,k.elim (fun z => .inr z.1) Or.inl⟩

end Square


end MaxFive.TwinDup
end
end

/- TwinDupBase -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup


namespace Frame
variable {m : Twin} {C : Chart m.oddData} (A : Frame C)
variable {a b : ℝ}

def row (_A : Frame C) (f : Form X) : Row := ⟨f C.S,f C.T⟩

lemma row_at (f : Form X) (s t : ℝ) :
    (A.row f).at2 s t = f (C.y s t 0 0) := by
  rw [C.y_expand A.ha]
  simp only [row,Row.at2,map_add,map_smul,smul_eq_mul]
  ring

def slope (A : Frame C) := A.row m.shT.oddForm
def reach (A : Frame C) := A.row (m.shT.oddForm - m.α)

lemma slope_at (s t : ℝ) :
    (A.site s t).T - (A.site (-s) (-t)).T = A.slope.at2 s t := by
  rw [A.specT,A.specT,slope,A.row_at,m.shT.oddForm_apply,C.y_neg,neg_zero]

lemma nonneg (s t : ℝ) : 0 ≤ (A.site s t).T ∧ 0 ≤ (A.site s t).N := by
  rw [A.specT,A.specN]
  have h := (m.oddData.mem_V _).mp ((C.y_mem A.ha s t 0 0).mpr ⟨rfl,rfl⟩)
  exact m.kernel_nonneg _ h.1 h.2

lemma base_eq (h : m.TwoInside a b) (s t : ℝ) :
    (A.site s t).N = (A.site (-s) (-t)).T + max |s| |t| + A.reach.at2 s t := by
  have g := (h.ker_iff _).mp ((C.y_mem A.ha s t 0 0).mpr ⟨rfl,rfl⟩)
  obtain ⟨u,v,p,n⟩ := h.vanish _ g.1 g.2
  have eq := m.plus (C.y s t 0 0)
  rw [(m.kernel_zero _ p n).1,C.peak_y,max_self,mul_zero,add_zero,← abs_eq_max_neg,
    Gate.val,Gate.val,u,v,Twin.Ap,u,v,rel,max_self] at eq
  rw [A.specN,A.specT,reach,A.row_at,LinearMap.sub_apply,m.shT.oddForm_apply,C.y_neg,neg_zero]
  linarith only [eq]

lemma opp_eq (h : m.TwoInside a b) (s t : ℝ) :
    (A.site (-s) (-t)).N = (A.site s t).T + max |s| |t| - A.reach.at2 s t := by
  rw [A.base_eq h,neg_neg,neg_neg,abs_neg,abs_neg,Row.at2_neg,sub_eq_add_neg]

lemma sum_eq (h : m.TwoInside a b) (s t : ℝ) :
    (A.site s t).N + (A.site (-s) (-t)).N =
    (A.site s t).T + (A.site (-s) (-t)).T + 2*max |s| |t| := by
  linarith only [A.base_eq h s t,A.opp_eq h s t]

lemma contTN (t : ℝ) :
    Continuous (fun s : ℝ => (A.site s t).T) ∧
    Continuous (fun s : ℝ => (A.site s t).N) := by
  have c : Continuous (fun s : ℝ => C.y s t 0 0) := by
    simp_rw [C.y_expand A.ha]
    fun_prop
  simp_rw [A.specT,A.specN]
  exact ⟨m.shT.cont.comp c,m.shN.cont.comp c⟩

lemma good_neg {s t : ℝ} (h : A.F.Good (C.y s t 0 0)) :
    A.F.Good (C.y (-s) (-t) 0 0) := by
  simpa only [C.y_neg,neg_zero] using h.neg

lemma near_all {s t : ℝ} (ht : |t|=1) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, A.F.Good (C.y (s+e) t 0 0) ∧
      A.F.Good (C.y (s-e) t 0 0) ∧ 0 < e ∧ e < 1 := by
  have g := A.good_near s t (by intro h;rw [h,abs_zero] at ht;exact zero_ne_one ht)
  have h : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have p : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := eventually_mem_nhdsWithin
  have a₀ : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,p.mono fun _ k => k.ne'⟩
  have b₀ : Tendsto (fun e : ℝ => -e) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.neg,p.mono fun _ k => (neg_lt_zero.mpr k).ne⟩
  exact (a₀.eventually g).and ((b₀.eventually g).and (p.and (h.eventually (gt_mem_nhds zero_lt_one))))

end Frame

lemma pos_sides {f : ℝ → ℝ} (hf : Continuous f) {s : ℝ} (hp : 0 < f s) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < f (s+e) ∧ 0 < f (s-e) := by
  have c : Continuous (fun e : ℝ => s+e) := continuous_const.add continuous_id
  have d : Continuous (fun e : ℝ => s-e) := continuous_const.sub continuous_id
  have a := (hf.comp c).continuousAt.eventually_const_lt
    (show 0 < f (s+0) by simpa using hp)
  have b := (hf.comp d).continuousAt.eventually_const_lt
    (show 0 < f (s-0) by simpa using hp)
  exact (a.and b).filter_mono nhdsWithin_le_nhds

lemma corner_kink {t s e : ℝ} (ht : |t|=1) (hs : |s|=1) (he : 0 < e) (he' : e < 1) :
    max |s+e| |t| + max |s-e| |t| = 2 + e := by
  rw [ht]
  rcases le_total 0 s with a|a
  · rw [abs_of_nonneg a] at hs
    rw [hs,abs_of_pos (by linarith only [he] : 0 < 1+e),
      abs_of_pos (by linarith only [he'] : 0 < 1-e),max_eq_left (by linarith only [he]),
      max_eq_right (by linarith only [he])]
    ring
  rw [abs_of_nonpos a] at hs
  rw [abs_of_neg (by linarith only [hs,he'] : s+e < 0),
    abs_of_neg (by linarith only [hs,he] : s-e < 0),max_eq_right (by linarith only [hs,he]),
    max_eq_left (by linarith only [hs,he])]
  linarith only [hs]

lemma Row.kink (a : Row) (s t e : ℝ) :
    a.at2 (s+e) t + a.at2 (s-e) t = 2*a.at2 s t := by unfold Row.at2; ring


end MaxFive.TwinDup
end
end

/- TwinDupRange -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup


lemma Row.corner_lower (a : Row)
    (h : ∀ s t : ℝ, |s|=1 → |t|=1 → -1 ≤ a.at2 s t) (s t : ℝ) :
    |a.at2 s t| ≤ max |s| |t| := by
  have sign (x : ℝ) : ∃ u : ℝ, |u|=1 ∧ x*u = -|x| := by
    rcases le_total 0 x with g|g
    · exact ⟨-1,by norm_num,by rw [abs_of_nonneg g];ring⟩
    exact ⟨1,abs_one,by rw [abs_of_nonpos g];ring⟩
  obtain ⟨x,hx,ex⟩ := sign a.x
  obtain ⟨y,hy,ey⟩ := sign a.y
  have k := h x y hx hy
  rw [Row.at2,ex,ey] at k
  have d : |a.x|+|a.y| ≤ 1 := by linarith only [k]
  rw [Row.at2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have f := mul_le_mul_of_nonneg_left (le_max_left |s| |t|) (abs_nonneg a.x)
  have g := mul_le_mul_of_nonneg_left (le_max_right |s| |t|) (abs_nonneg a.y)
  have m := mul_le_mul_of_nonneg_right d ((abs_nonneg s).trans (le_max_left _ |t|))
  linarith only [f,g,m]

namespace Frame
variable {m : Twin} {C : Chart m.oddData} (A : Frame C)
variable {a b s t e : ℝ}

def Clean (A : Frame C) :=
  ∀ s t : ℝ, |s|=1 → |t|=1 → Dual (A.site s t) → False

lemma reach_le (h : m.TwoInside a b) (c : A.Clean) (s t : ℝ) :
    |A.reach.at2 s t| ≤ max |s| |t| := by
  apply Row.corner_lower
  intro x y p q
  rcases (A.nonneg (-x) (-y)).1.eq_or_lt with f|f
  · have z := A.base_eq h x y
    rw [p,q,max_self,← f] at z
    linarith only [z,(A.nonneg x y).2]
  have z := A.opp_eq h x y
  rw [p,q,max_self] at z
  by_contra! bad
  exact c _ _ (by rw [abs_neg,p]) (by rw [abs_neg,q])
    ⟨f,by linarith only [bad,z,(A.nonneg x y).1]⟩

lemma two_sides (h : m.TwoInside a b) (c : A.Clean) (s t : ℝ) :
    (A.site (-s) (-t)).T ≤ (A.site s t).N ∧ (A.site s t).T ≤ (A.site (-s) (-t)).N := by
  obtain ⟨f,g⟩ := abs_le.mp (A.reach_le h c s t)
  constructor <;> linarith only [f,g,A.base_eq h s t,A.opp_eq h s t]

lemma either (h : m.TwoInside a b) (c : A.Clean) (hs : |s|=1) (ht : |t|=1)
    (he : 0 < e) (he' : e < 1) :
    (0 < (A.site (s+e) t).N ∨ 0 < (A.site (s-e) t).N) ∧
    (0 < (A.site (-(s+e)) (-t)).N ∨ 0 < (A.site (-(s-e)) (-t)).N) := by
  have k := A.reach_le h c s t
  rw [hs,ht,max_self] at k
  obtain ⟨f,g⟩ := abs_le.mp k
  have p := corner_kink ht hs he he'
  have q := A.reach.kink s t e
  constructor
  · by_contra! n
    linarith only [n.1,n.2,p,q,f,he,A.base_eq h (s+e) t,A.base_eq h (s-e) t,
      (A.nonneg (-(s+e)) (-t)).1,(A.nonneg (-(s-e)) (-t)).1]
  · by_contra! n
    linarith only [n.1,n.2,p,q,g,he,A.opp_eq h (s+e) t,A.opp_eq h (s-e) t,
      (A.nonneg (s+e) t).1,(A.nonneg (s-e) t).1]

lemma opposite_rise (h : m.TwoInside a b) (hs : |s|=1) (ht : |t|=1)
    (he : 0 < e) (he' : e < 1) (f : (A.site (-s) (-t)).T=0) :
    0 < (A.site (-(s+e)) (-t)).N ∨ 0 < (A.site (-(s-e)) (-t)).N := by
  have k := A.opp_eq h s t
  rw [hs,ht,max_self] at k
  have p := corner_kink ht hs he he'
  by_contra! n
  linarith only [n.1,n.2,p,A.reach.kink s t e,A.slope.kink s t e,he,k,f,
    A.opp_eq h (s+e) t,A.opp_eq h (s-e) t,A.slope_at s t,A.slope_at (s+e) t,
    A.slope_at (s-e) t,(A.nonneg (-(s+e)) (-t)).1,(A.nonneg (-(s-e)) (-t)).1,
    (A.nonneg (-s) (-t)).2]

lemma inactive (g : ∀ x y : ℝ, |x|=1 → |y|=1 → (A.site x y).T=0) (s t : ℝ) :
    (A.site s t).T = (A.site (-s) (-t)).T := by
  have f (x y : ℝ) (hx : |x|=1) (hy : |y|=1) : A.slope.at2 x y=0 := by
    rw [← A.slope_at,g x y hx hy,g _ _ (by rw [abs_neg,hx]) (by rw [abs_neg,hy]),sub_zero]
  have i := f 1 1 abs_one abs_one
  have j := f 1 (-1) abs_one (by norm_num)
  apply sub_eq_zero.mp
  rw [A.slope_at]
  unfold Row.at2 at i j ⊢
  have x : A.slope.x=0 := by linarith only [i,j]
  have y : A.slope.y=0 := by linarith only [i,j]
  simp only [x,y,zero_mul,zero_add]

end Frame

end MaxFive.TwinDup
end
end


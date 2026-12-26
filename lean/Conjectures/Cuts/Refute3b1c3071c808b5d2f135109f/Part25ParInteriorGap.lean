import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part05HorizonPosAxis
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part17CaseFrameModel
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part23EqualSingleDupRidge
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part24VertRigid

/- ParInteriorGap -/
section
noncomputable section
namespace MaxFive.Twin.Field
variable {m : Twin} (F : m.Field m.W) {l t r d e B C b c : ℝ} {z x y : X}

lemma Q_pair_N (h : m.ParBase l t r) (k : F.AtBit z 0) (k' : F.AtBit x 1)
    (hv : F.v.Q z y = F.v.Q x y)
    (hn : F.n.loss z y + F.n.loss z (-y) = F.n.loss x y + F.n.loss x (-y)) :
    2 * F.u.K y = peakJet x y + peakJet x (-y) - (peakJet z y + peakJet z (-y)) := by
  have a := F.vd_eq hv
  have b := F.v.d_opposite_eq a
  rw [F.bit_minus_sum h k,F.bit_minus_sum h k',a,b,hn]
  ring

lemma Q_pair_T (h : m.ParBase l t r) (k : F.AtBit z 0) (k' : F.AtBit x 1)
    (hv : F.v.Q z y = F.v.Q x y)
    (ht : F.t.loss z y + F.t.loss z (-y) = F.t.loss x y + F.t.loss x (-y)) :
    2 * F.u.K y = peakJet x y + peakJet x (-y) - (peakJet z y + peakJet z (-y)) := by
  have a := F.vd_eq hv
  have b := F.v.d_opposite_eq a
  rw [F.bit_plus_sum h k,F.bit_plus_sum h k',a,b,ht]
  ring

lemma paired_gap_affine {d₀ e₀ : ℝ} (h : m.ParInterior l t r) (hy : m.v.b y = 1)
    (he : ∀ B C : ℝ, (B = 0 ∨ B = 1) → (C = 0 ∨ C = 1) →
      ∃ z, F.Paired z B C ∧ peakJet z y + peakJet z (-y) = d*B+d₀ ∧
        peakJet (-z) y + peakJet (-z) (-y) = e*C+e₀) :
    2 * F.u.K y = d ∧ 2 * F.u.K y = e := by
  obtain ⟨A,ha,hne⟩ := F.nonexceptional h y
  constructor
  · obtain ⟨z,k,j,j'⟩ := he 0 A (.inl rfl) ha
    obtain ⟨x,w,v,v'⟩ := he 1 A (.inr rfl) ha
    have q := (F.nonex_T h.toParRange k.back w.back hy k.posT w.posT hne (j'.trans v'.symm)).1
    have q' := F.Q_of_reverse k.first.good w.first.good q
    have hu := F.Q_pair_N h.toParBase k.first w.first q' (by
      simp only [F.n.loss_zero k.posN,F.n.loss_zero w.posN])
    rw [hu,v,j]
    ring
  obtain ⟨z,k,j,j'⟩ := he A 0 ha (.inl rfl)
  obtain ⟨x,w,v,v'⟩ := he A 1 ha (.inr rfl)
  have q := (F.nonex_N h.toParRange k.first w.first hy k.posN w.posN hne (j.trans v.symm)).1
  have q' := F.Q_reverse k.first.good w.first.good q
  have hu := F.Q_pair_T h.toParBase k.back w.back q' (by
    simp only [F.t.loss_zero k.posT,F.t.loss_zero w.posT])
  rw [hu,v',j']
  ring

lemma paired_gap (h : m.ParInterior l t r) (hy : m.v.b y = 1)
    (he : ∀ B C : ℝ, (B = 0 ∨ B = 1) → (C = 0 ∨ C = 1) →
      ∃ z, F.Paired z B C ∧ peakJet z y + peakJet z (-y) = d*B ∧
        peakJet (-z) y + peakJet (-z) (-y) = e*C) :
    2 * F.u.K y = d ∧ 2 * F.u.K y = e := by
  apply F.paired_gap_affine (d₀ := 0) (e₀ := 0) h hy
  simpa only [add_zero] using he

lemma paired_Q (h : m.ParRange l t r) (hy : m.v.b y = 1)
    (k : F.Paired z B C) (k' : F.Paired x b c) (hu : 2 * F.u.K y = 0)
    (j : peakJet z y + peakJet z (-y) = 0) (j' : peakJet x y + peakJet x (-y) = 0)
    (v : peakJet (-z) y + peakJet (-z) (-y) = 0)
    (v' : peakJet (-x) y + peakJet (-x) (-y) = 0) :
    F.v.Q z y = F.v.Q x y := by
  have a : F.u.K y = 0 := by linarith only [hu]
  rcases m.v.sign with hs|hs
  · have e := v.trans v'.symm
    obtain ⟨p,n⟩ := F.par_switch_plus h k.back.good hy hs
    obtain ⟨p',n'⟩ := F.par_switch_plus h k'.back.good hy hs
    rw [F.bit_plus_sum h.toParBase k.back,F.bit_plus_sum h.toParBase k'.back,
      F.t.loss_zero k.posT,F.t.loss_zero k.posT,F.t.loss_zero k'.posT,F.t.loss_zero k'.posT,
      rel_of_nonneg p.le,rel_of_nonpos n.le,rel_of_nonneg p'.le,rel_of_nonpos n'.le,
      F.par_vd h.toParBase hy,F.par_vd h.toParBase hy,a,hs] at e
    apply F.Q_of_reverse k.first.good k'.first.good
    linarith only [e]
  have e := j.trans j'.symm
  obtain ⟨p,n⟩ := F.par_switch_minus h k.first.good hy hs
  obtain ⟨p',n'⟩ := F.par_switch_minus h k'.first.good hy hs
  rw [F.bit_minus_sum h.toParBase k.first,F.bit_minus_sum h.toParBase k'.first,
    F.n.loss_zero k.posN,F.n.loss_zero k.posN,F.n.loss_zero k'.posN,F.n.loss_zero k'.posN,
    rel_of_nonneg p.le,rel_of_nonpos n.le,rel_of_nonneg p'.le,rel_of_nonpos n'.le,
    F.par_vminus h.toParBase hy,F.par_vminus h.toParBase hy,a,hs] at e
  linarith only [e]

end MaxFive.Twin.Field
end
end

/- ParInteriorCross -/
section
noncomputable section
namespace MaxFive.Twin.Field

variable {m : Twin} (F : m.Field m.W) {l t r B C : ℝ} {z x y : X}

lemma d_ne_of_bit (h : m.ParInterior l t r) (k : F.AtBit z B) (k' : F.AtBit x C)
    (hy : m.v.b y = 1) (hq : F.v.Q z y = F.v.Q x y) (hne : B ≠ C)
    {f : X → ℝ} (p : Profile m.W f) (hz : 0 ≤ f z) (hx : 0 ≤ f x)
    (e : ∀ w, F.total z w = p.loss z w) (e' : ∀ w, F.total x w = p.loss x w) :
    p.d z y ≠ p.d x y := by
  have pos := F.total_pos_of_diff h k k' hy hq hne
  have pos' := F.total_pos_of_diff h k' k hy hq.symm hne.symm
  rw [e,e] at pos
  rw [e',e'] at pos'
  have h₁ : f z = 0 := pos.elim (fun a => (p.loss_pos hz a).1) (fun a => (p.loss_pos hz a).1)
  have h₂ : f x = 0 := pos'.elim (fun a => (p.loss_pos hx a).1) (fun a => (p.loss_pos hx a).1)
  intro eq
  have hd := (F.total_diff h.toParRange k k' hy hq).1
  rw [e,e',(p.loss_of_d h₁ h₂ eq).1,sub_self] at hd
  exact mul_ne_zero h.ne (sub_ne_zero.mpr hne) hd.symm

lemma n_loss_eq (ht : 0 < m.T z) (y : X) : F.total z y = F.n.loss z y := by
  rw [total,F.t.loss_zero ht,zero_add]

lemma t_loss_eq (hn : 0 < m.N z) (y : X) : F.total z y = F.t.loss z y := by
  rw [total,F.n.loss_zero hn,add_zero]

lemma cross_left (h : m.ParInterior l t r) (hy : m.v.b y = 1)
    (k : F.Paired z m.e 0) (k' : F.Paired x m.e 1)
    (hq : F.v.Q z y = F.v.Q x y) (hm : peakJet z y = peakJet x y)
    (hp : 0 < F.total z y ∨ 0 < F.total z (-y)) : False := by
  have hq' := F.Q_reverse k.first.good k'.first.good hq
  have hd := F.d_ne_of_bit h k.back k'.back hy hq' zero_ne_one F.n
    (h.nonneg k.back.mem).2 (h.nonneg k'.back.mem).2
    (F.n_loss_eq k.posT) (F.n_loss_eq k'.posT)
  obtain ⟨a,b⟩ := F.total_eq h.toParBase k.first k'.first hq
  rw [F.t_loss_eq k.posN,F.t_loss_eq k'.posN] at a b
  rw [F.t_loss_eq k.posN,F.t_loss_eq k.posN] at hp
  have ht := F.t.d_of_loss (h.nonneg k.first.mem).1 (h.nonneg k'.first.mem).1 a b hp
  have hn := F.move_N h.toParBase k.first k'.first k.posN k'.posN hm hq ht
  exact hd (F.n.d_reverse_eq k.first.good.n k'.first.good.n hn)

lemma cross_right (h : m.ParInterior l t r) (hy : m.v.b y = 1)
    (k : F.Paired z 0 m.e) (k' : F.Paired x 1 m.e)
    (hq : F.v.Q z y = F.v.Q x y) (hm : peakJet (-z) y = peakJet (-x) y)
    (hp : 0 < F.total (-z) y ∨ 0 < F.total (-z) (-y)) : False := by
  have hq' := F.Q_reverse k.first.good k'.first.good hq
  have hd := F.d_ne_of_bit h k.first k'.first hy hq zero_ne_one F.t
    (h.nonneg k.first.mem).1 (h.nonneg k'.first.mem).1
    (F.t_loss_eq k.posN) (F.t_loss_eq k'.posN)
  obtain ⟨a,b⟩ := F.total_eq h.toParBase k.back k'.back hq'
  rw [F.n_loss_eq k.posT,F.n_loss_eq k'.posT] at a b
  rw [F.n_loss_eq k.posT,F.n_loss_eq k.posT] at hp
  have hn := F.n.d_of_loss (h.nonneg k.back.mem).2 (h.nonneg k'.back.mem).2 a b hp
  have ht := F.move_T h.toParBase k.back k'.back k.posT k'.posT hm hq' hn
  have ht' := F.t.d_reverse_eq k.back.good.t k'.back.good.t ht
  rw [neg_neg,neg_neg] at ht'
  exact hd ht'

theorem no_cross {i : Bool} (h : m.ParInterior l t r) (hy : m.v.b y = 1)
    (he : ∀ B C : ℝ, (B = 0 ∨ B = 1) → (C = 0 ∨ C = 1) →
      ∃ z, F.Paired z B C ∧ peakJet z y + peakJet z (-y) = 0 ∧
        peakJet (-z) y + peakJet (-z) (-y) = 0 ∧
        (i = true → peakJet z y = 0) ∧ (i = false → peakJet (-z) y = 0)) : False := by
  have hu : 2 * F.u.K y = 0 := by
    refine (F.paired_gap (d := 0) (e := 0) h hy ?_).1
    intro B C hB hC
    obtain ⟨z,k,p,n,_⟩ := he B C hB hC
    exact ⟨z,k,by rw [p,zero_mul],by rw [n,zero_mul]⟩
  obtain ⟨b,hb,hne⟩ : ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ m.e ≠ b := by
    rcases m.he with e|e
    · exact ⟨1,.inr rfl,by rw [e]; exact zero_ne_one⟩
    exact ⟨0,.inl rfl,by rw [e]; exact one_ne_zero⟩
  cases i
  · obtain ⟨z,k,j,v,_,p⟩ := he 0 m.e (.inl rfl) m.he
    obtain ⟨x,k',j',v',_,p'⟩ := he 1 m.e (.inr rfl) m.he
    obtain ⟨w,k₀,j₀,v₀,_⟩ := he 0 b (.inl rfl) hb
    have q := F.paired_Q h.toParRange hy k k' hu j j' v v'
    have q₀ := F.paired_Q h.toParRange hy k k₀ hu j j₀ v v₀
    exact F.cross_right h hy k k' q ((p rfl).trans (p' rfl).symm)
      (F.total_pos_of_diff h k.back k₀.back hy (F.Q_reverse k.first.good k₀.first.good q₀) hne)
  obtain ⟨z,k,j,v,p,_⟩ := he m.e 0 m.he (.inl rfl)
  obtain ⟨x,k',j',v',p',_⟩ := he m.e 1 m.he (.inr rfl)
  obtain ⟨w,k₀,j₀,v₀,_⟩ := he b 0 hb (.inl rfl)
  have q := F.paired_Q h.toParRange hy k k' hu j j' v v'
  have q₀ := F.paired_Q h.toParRange hy k k₀ hu j j₀ v v₀
  exact F.cross_left h hy k k' q ((p rfl).trans (p' rfl).symm)
    (F.total_pos_of_diff h k.first k₀.first hy q₀ hne)

end MaxFive.Twin.Field
end
end

/- ParEqualGeomPair -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.Twin.EqualAxis
variable {m : Twin} {l t r B C : ℝ} {p z : X} {F : m.Field m.W} (E : EqualAxis m)

/-- Coefficient of the first bit in the sum of the two transverse increments. -/
def slope : ℝ := (E.dupBit 1 - E.dupBit 0) * |E.y E.o|
def off : ℝ := E.dupBit 0 * |E.y E.o|

theorem slope_ne : E.slope ≠ E.reverse.slope := by
  have n : |E.y E.o| ≠ 0 := abs_ne_zero.mpr E.yo
  change (E.dupBit 1 - E.dupBit 0) * |E.y E.o| ≠
    (E.reverse.dupBit 1 - E.reverse.dupBit 0) * |E.y E.o|
  intro e
  have f := mul_right_cancel₀ n e
  have g (x : ℝ) : E.reverse.dupBit x =
      (if E.d = E.j then x else 0) + (if E.d = E.l then 1-x else 0) := rfl
  rw [g,g,dupBit,dupBit] at f
  rcases E.dup with a|a|a|a
  · simp [a,E.ij,E.ik,E.il] at f
  · simp [a,E.ij.symm,E.jk,E.jl] at f
  · simp [a,E.ik.symm,E.jk.symm,E.kl] at f
  · simp [a,E.il.symm,E.jl.symm,E.kl.symm] at f

variable {E}

theorem Quad.sum (q : E.Quad F z B C) :
    peakJet z E.y + peakJet z (-E.y) = E.slope * B + E.off := by
  have a : rel (E.y E.o) + rel (-(E.y E.o)) = |E.y E.o| := by
    rw [rel_abs,rel_abs,abs_neg]
    ring
  rw [q.pos,q.neg,← mul_add,a,slope,off]
  rcases q.first.bit.cases with rfl|rfl <;> ring

theorem Quad.reverse (q : E.Quad F z B C) : E.reverse.Quad F (-z) C B := by
  apply E.reverse.quad F q.back
  · rw [neg_neg]; exact q.first
  · exact neg_lt_neg q.i
  · exact neg_lt_neg q.k

theorem Quad.back_sum (q : E.Quad F z B C) :
    peakJet (-z) E.y + peakJet (-z) (-E.y) = E.reverse.slope * C + E.reverse.off :=
  q.reverse.sum

namespace Seam
variable (hp : E.Seam p) (h : m.ParInterior l t r)
include hp h

theorem one_pos : 0 < m.N p ∨ 0 < m.N (-p) := by
  have a := E.base hp.mem
  have b := E.reverse.base hp.neg.mem
  rw [hp.k,hp.l,max_eq_left (by norm_num : (-1:ℝ) ≤ 1)] at a
  rw [hp.neg.k,hp.neg.l,max_eq_left (by norm_num : (-1:ℝ) ≤ 1)] at b
  rw [Ap,hp.four.zero,h.zero _ hp.mem] at a
  rw [Ap,hp.four.neg_zero,h.zero _ hp.neg.mem,map_neg] at b
  by_contra! e
  linarith only [a,b,e.1,e.2,(h.nonneg hp.mem).1,(h.nonneg hp.neg.mem).1]

theorem T_here (hn : 0 < m.N p) : m.T p = 0 := by
  let F := m.field m.W
  obtain ⟨B,b,e⟩ := F.nonexceptional h E.y
  rcases (h.nonneg hp.mem).1.eq_or_lt with a|a
  · exact a.symm
  have v : {z | 0 < m.N z ∧ 0 < m.T z} ∈ 𝓝[↑m.W] p :=
    mem_nhdsWithin_of_mem_nhds ((m.shN.cont.continuousAt.eventually_const_lt hn).and
      (m.shT.cont.continuousAt.eventually_const_lt a))
  obtain ⟨z,⟨n,t⟩,q⟩ := hp.generic F h.toParRange b b v
  exact (t.ne' (F.zero_T h.toParRange q.first E.normal n e)).elim

theorem T_back (hn : 0 < m.N p) : m.T (-p) = 0 := by
  let F := m.field m.W
  rcases (h.nonneg hp.neg.mem).1.eq_or_lt with a|a
  · exact a.symm
  have v : {z : X | 0 < m.N z ∧ 0 < m.T (-z)} ∈ 𝓝[↑m.W] p :=
    mem_nhdsWithin_of_mem_nhds ((m.shN.cont.continuousAt.eventually_const_lt hn).and
      ((m.shT.cont.comp continuous_neg).continuousAt.eventually_const_lt a))
  have j : 2 * F.u.K E.y = E.slope ∧ 2 * F.u.K E.y = E.reverse.slope := by
    apply F.paired_gap_affine (d₀ := E.off) (e₀ := E.reverse.off) h E.normal
    intro B C b c
    obtain ⟨z,⟨n,t⟩,q⟩ := hp.generic F h.toParRange b c v
    exact ⟨z,⟨q.first,q.back,n,t⟩,q.sum,q.back_sum⟩
  exact (E.slope_ne (j.1.symm.trans j.2)).elim

theorem T_zero : m.T p = 0 := by
  rcases hp.one_pos h with e|e
  · exact hp.T_here h e
  simpa only [neg_neg] using hp.neg.T_back h e

private theorem T_negative {x : X} (hn : 0 < m.N p) {B : ℝ}
    (e : F.v.K E.y ≠ t-l*B-r/2) (w : x ∈ m.W) (b : Bit (x E.i - x E.k) B) :
    m.shT.oddForm x ≤ 0 := by
  have v : {z : X | 0 < m.N z ∧ z E.j < z E.i ∧ z E.l < z E.k} ∈ 𝓝[↑m.W] p :=
    mem_nhdsWithin_of_mem_nhds ((m.shN.cont.continuousAt.eventually_const_lt hn).and hp.near)
  have ts : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  obtain ⟨c,hc,n,i,k⟩ := (ts.and (ParSlice.ray_W hp.mem v w)).exists
  let z := p + c • x
  have wz : z ∈ m.W := m.W.add_mem hp.mem (m.W.smul_mem c w)
  have bz : Bit (m.u.g z) B := by
    rw [(E.gate_values wz i k).1]
    have a : z E.i - z E.k = c*(x E.i-x E.k) := by
      simp only [z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hp.i,hp.k]
      ring
    rw [a]
    rcases b with ⟨r,u⟩|⟨r,u⟩
    · exact .inl ⟨r,mul_neg_of_pos_of_neg hc u⟩
    exact .inr ⟨r,mul_pos hc u⟩
  have tz : m.T z = 0 := by
    rcases (h.nonneg wz).1.eq_or_lt with u|u
    · exact u.symm
    have a : {v | 0 < m.N v ∧ 0 < m.T v ∧ Bit (m.u.g v) B} ∈ 𝓝[↑m.W] z :=
      mem_nhdsWithin_of_mem_nhds ((m.shN.cont.continuousAt.eventually_const_lt n).and
        ((m.shT.cont.continuousAt.eventually_const_lt u).and (bz.near m.u.sh.cont)))
    obtain ⟨v,⟨nv,tv,bv⟩,g,_⟩ := F.exists_good ∅ wz a
    exact (tv.ne' (F.zero_T h.toParRange (h.at_bit g bv) E.normal nv e)).elim
  have a : m.shT.oddForm z ≤ 0 := by
    rw [Shallow.oddForm_apply,tz]
    exact sub_nonpos.mpr (h.nonneg (m.W.neg_mem wz)).1
  have u : m.shT.oddForm p = 0 := by
    rw [Shallow.oddForm_apply,hp.T_zero h,hp.neg.T_zero h,sub_self]
  have k : m.shT.oddForm (p+c • x) ≤ 0 := a
  rw [map_add,u,zero_add,map_smul,smul_eq_mul] at k
  exact le_of_not_gt fun v => (mul_pos hc v).not_ge k

theorem T_even (hn : 0 < m.N p) (x : X) (w : x ∈ m.W) : m.T x = m.T (-x) := by
  let F := m.field m.W
  obtain ⟨B,b,e⟩ := F.nonexceptional h E.y
  obtain ⟨q,hq⟩ := E.swapK.exists_seam
  have qi : q E.i = 1 := hq.i
  have qk : q E.k = -1 := hq.l
  have uq : m.shT.oddForm q = 0 := by
    rw [Shallow.oddForm_apply,hq.T_zero h,hq.neg.T_zero h,sub_self]
  have le (v : X) (hv : v ∈ m.W) : m.shT.oddForm v ≤ 0 := by
    let c := (2*B-1-v E.i+v E.k)/2
    have bv : Bit ((v+c • q) E.i - (v+c • q) E.k) B := by
      have a : (v+c • q) E.i - (v+c • q) E.k = 2*B-1 := by
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,qi,qk,c]
        ring
      rw [a]
      rcases b with rfl|rfl
      · exact .inl ⟨rfl,by norm_num⟩
      exact .inr ⟨rfl,by norm_num⟩
    have a := hp.T_negative h hn e (m.W.add_mem hv (m.W.smul_mem c hq.mem)) bv
    simpa only [map_add,map_smul,uq,smul_zero,add_zero] using a
  exact sub_eq_zero.mp ((m.shT.oddForm_apply _).symm.trans (le_antisymm (le x w)
    (by simpa only [map_neg,neg_nonpos] using le (-x) (m.W.neg_mem w))))

end Seam
end MaxFive.Twin.EqualAxis
end
end

/- ParEqualGeomClass -/
section
noncomputable section
namespace MaxFive.Twin
variable {m : Twin}

theorem ParFace.equal_axis_of_iff (h : m.ParFace) (o d : Fin 5)
    (hne : o ≠ d) (hw : ∀ z, z ∈ m.W ↔ z o = z d) : Nonempty (m.EqualAxis) := by
  let L : m.W →ₗ[ℝ] (Fin 4 → ℝ) := (drop5 o).comp m.W.subtype
  have appl (x : m.W) (a : Fin 4) : L x a = x.val (o.succAbove a) := rfl
  have surj (a : Fin 4 → ℝ) : ∃ z : m.W, L z = a := by
    let q := insert5 o a
    let z := q + q d • e5 o
    have wz : z ∈ m.W := by
      rw [hw]
      simp [z,q,insert5_same,e5_same,e5_other hne.symm]
    refine ⟨⟨z,wz⟩,funext fun b => ?_⟩
    rw [appl]
    simp [z,q,e5_other (o.succAbove_ne b),insert5_other]
  have eq (z : m.W) : MaxSaturation.peak (L z) = peak5 z.val := by
    obtain ⟨i,hi⟩ := MaxSaturation.peak_at (L z)
    refine le_antisymm (hi.trans_le (peak5_ge z.val (o.succAbove i))) ?_
    refine Finset.sup'_le _ _ fun a _ => ?_
    rcases o.eq_self_or_eq_succAbove a with rfl|⟨j,rfl⟩
    · rw [(hw _).mp z.property]
      obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hne.symm
      rw [← hj]
      exact MaxSaturation.peak_ge (L z) j
    · exact MaxSaturation.peak_ge (L z) j
  have repr (z : m.W) :
      MaxSaturation.peak (L z) = max (m.Ap z.val + m.u.g z.val) (m.Ap z.val) := by
    rw [eq,h.peak_on z.property,rel,← max_add_add_left,add_zero,max_comm]
  obtain ⟨π,u,v⟩ := peak4_max_pairs_slice L (fun a => by
    obtain ⟨z,hz⟩ := surj a
    exact ⟨z,0,fun i => by rw [hz,add_zero]⟩)
    ((m.shAp.add m.u.sh).comp m.W.subtype) (m.shAp.comp m.W.subtype) repr
  let c := fun i => o.succAbove (π i)
  have all (a : Fin 5) (ha : a ≠ o) : a = c 0 ∨ a = c 1 ∨ a = c 2 ∨ a = c 3 := by
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨i,rfl⟩ := π.surjective j
    fin_cases i <;> simp [c]
  have base {z} (w : z ∈ m.W) : m.Ap z = max (z (c 2)) (z (c 3)) := v ⟨z,w⟩
  refine ⟨{
    i := c 0, j := c 1, k := c 2, l := c 3, o := o, d := d
    dup := all d hne.symm
    other := ⟨o.succAbove_ne _,o.succAbove_ne _,o.succAbove_ne _,o.succAbove_ne _⟩
    cover := ?_
    mem := hw
    onto := ?_
    base := base
    gate := ?_ }⟩
  · intro a
    by_cases ha : a = o
    · exact Or.inr (Or.inr (Or.inr (Or.inr ha)))
    rcases all a ha with e|e|e|e <;> simp [e]
  · intro a b e f
    obtain ⟨z,hz⟩ := surj (fun i => ![a,b,e,f] (π.symm i))
    have g (i : Fin 4) : z.val (c i) = ![a,b,e,f] i := by
      change L z (π i) = _
      simp only [hz,π.symm_apply_apply]
    exact ⟨_,z.property,g 0,g 1,g 2,g 3⟩
  · intro z w
    have e : m.Ap z + m.u.g z = max (z (c 0)) (z (c 1)) := u ⟨z,w⟩
    rw [← e,← base w,add_sub_cancel_left]

theorem ParFace.equal_mem (C : Chart m.oddData) (ha : C.α = 1)
    (he : m.v.b C.A + m.v.b C.B = 0) (z : X) :
    z ∈ m.W ↔ z (C.π 4) = z (C.π 0) := by
  have hb : m.v.b C.B ≠ 0 := by
    intro e
    exact C.v_A_ne_zero ha ((ParSlice.signed_zero _).mpr e)
      ((ParSlice.signed_zero _).mpr (by linarith only [he,e]))
  obtain ⟨c,s,t,a,b,rfl⟩ := C.y_surjective z
  have h₀ : m.v.b (C.y s t 0 0) = 0 :=
    ((m.V_iff_b _).mp ((C.y_mem ha _ _ _ _).mpr ⟨rfl,rfl⟩)).2
  rw [LinearMap.mem_ker,Pi.add_apply,Pi.add_apply,C.y4,C.y0,C.y_decomp]
  simp only [map_add,map_smul,smul_eq_mul,m.v.b_unit,mul_zero,zero_add,h₀]
  have e : a * m.v.b C.A + b * m.v.b C.B = (b-a)*m.v.b C.B := by
    linear_combination a*he
  rw [e,mul_eq_zero,or_iff_left hb,Pi.smul_apply,Pi.smul_apply]
  simp only [unit5,smul_eq_mul,mul_one]
  constructor <;> intro h <;> linarith only [h]

theorem ParFace.equal_axis (h : m.ParFace) (C : Chart m.oddData) (ha : C.α = 1)
    (he : m.v.b C.A + m.v.b C.B = 0) : Nonempty (m.EqualAxis) :=
  h.equal_axis_of_iff (C.π 4) (C.π 0) (C.π.injective.ne (by decide))
    (ParFace.equal_mem C ha he)

end MaxFive.Twin
end
end

/- ParEqualGeomFour -/
section
noncomputable section
namespace MaxFive.Twin
variable {m : Twin}

theorem EqualAxis.four (E : m.EqualAxis) :
    ∃ p : X, m.FourBits p ∧ 0 < peak5 p + peak5 (-p) ∧
      Shallow (fun z : m.W => peakJet p z.val) ∧
      Shallow (fun z : m.W => peakJet (-p) z.val) := by
  obtain ⟨p,hp⟩ := E.exists_seam
  exact ⟨p,hp.four,hp.width,hp.shallow,hp.neg.shallow⟩

theorem ParFace.equal_four_of_iff (h : m.ParFace) (o d : Fin 5)
    (hne : o ≠ d) (hw : ∀ z, z ∈ m.W ↔ z o = z d) :
    ∃ p : X, m.FourBits p ∧ 0 < peak5 p + peak5 (-p) ∧
      Shallow (fun z : m.W => peakJet p z.val) ∧
      Shallow (fun z : m.W => peakJet (-p) z.val) := by
  obtain ⟨E⟩ := h.equal_axis_of_iff o d hne hw
  exact E.four

theorem ParFace.equal_four (h : m.ParFace) (C : Chart m.oddData)
    (ha : C.α = 1) (he : m.v.b C.A + m.v.b C.B = 0) :
    ∃ p : X, m.FourBits p ∧ 0 < peak5 p + peak5 (-p) ∧
      Shallow (fun z : m.W => peakJet p z.val) ∧
      Shallow (fun z : m.W => peakJet (-p) z.val) := by
  obtain ⟨E⟩ := h.equal_axis C ha he
  exact E.four

end MaxFive.Twin
end
end

/- ParSliceBits -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParSlice
variable {m : Twin} {p : X} {U : Set X}

private lemma two_values {b : Form X} {G : X → ℝ} {x z : X}
    (gx : x ∈ m.W) (gz : z ∈ m.W) (bx : b x ≠ 0) (bz : b z = b x)
    (hc : Continuous G)
    (h : ∀ d ∈ m.W, b d = b x → G d = 0 ∨ G d = b d) :
    G x = G z := by
  let P := fun d => d ∈ m.W ∧ b d = b x
  have j : ParSign.Joined P := by
    intro a c ha hc t _
    refine ⟨m.W.add_mem (m.W.smul_mem _ ha.1) (m.W.smul_mem _ hc.1),?_⟩
    rw [ParSign.segment,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ha.2,hc.2]
    ring
  have hx : P x := ⟨gx,rfl⟩
  have hz : P z := ⟨gz,bz⟩
  rcases lt_or_gt_of_ne bx with e|e
  · have bneg : ∀ d, P d → b d < 0 := fun d k => k.2.trans_lt e
    rcases ParSign.two_values j hc bneg (fun d k => h d k.1 k.2) with k|k
    · rw [k _ hx,k _ hz]
    · rw [k _ hx,k _ hz,bz]
  · have bneg : ∀ d, P d → (-b) d < 0 := fun d k => by
      rw [LinearMap.neg_apply,k.2]; exact neg_neg_of_pos e
    have vals (d) (k : P d) : -G d = 0 ∨ -G d = (-b) d := by
      rcases h d k.1 k.2 with e|e
      · left; rw [e,neg_zero]
      · right; rw [e,LinearMap.neg_apply]
    rcases ParSign.two_values j (f := fun d => -G d) hc.neg bneg vals with k|k
    · exact neg_injective ((k _ hx).trans (k _ hz).symm)
    · apply neg_injective
      rw [k _ hx,k _ hz,LinearMap.neg_apply,LinearMap.neg_apply,bz]

private lemma ray_b (h : m.ParFace) (hp : p ∈ m.W) (bp : m.u.b p = 0)
    (zp : m.u.g p = 0) {G : X → ℝ} (hg : Jet m.u.g p G) {d : X} (e : d ∈ m.W) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, m.u.g (p+t • d) = t*G d ∧
      m.u.g (-(p+t • d)) = t*(G d - m.u.b d) := by
  filter_upwards [hg d] with t k
  rw [zp,zero_add] at k
  have v := h.b_on (m.W.add_mem hp (m.W.smul_mem t e))
  rw [map_add,map_smul,smul_eq_mul,bp] at v
  exact ⟨k,by linarith only [k,v]⟩

private lemma directional (h : m.ParFace) (hp : p ∈ m.W) (bp : m.u.b p = 0)
    (zp : m.u.g p = 0) {G : X → ℝ} (hg : Jet m.u.g p G) {d : X} (e : d ∈ m.W) :
    peakJet p d - peakJet (-p) (-d) =
      m.shAp.oddForm d + (rel (G d) - rel (G d - m.u.b d)) := by
  have j (x : X) (wx : x ∈ m.W) :
      peak5 x - peak5 (-x) = m.shAp.oddForm x + rel (m.u.g x) - rel (m.u.g (-x)) := by
    rw [h.peak_on wx,h.peak_on (m.W.neg_mem wx),Shallow.oddForm_apply]
    ring
  have base : peak5 p - peak5 (-p) = m.shAp.oddForm p := by
    have eq := h.b_on hp
    rw [bp] at eq
    rw [j _ hp,sub_eq_zero.mp eq.symm,add_sub_cancel_right]
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,⟨e₁,e₂⟩,k₁,k₂⟩ := (pos.and ((ray_b h hp bp zp hg e).and
    ((Jet.full_peak p d).and (Jet.full_peak (-p) (-d))))).exists
  have scale (a : ℝ) : rel (t*a) = t*rel a := by
    rw [rel_abs,rel_abs,abs_mul,abs_of_pos ht]; ring
  have r := j _ (m.W.add_mem hp (m.W.smul_mem t e))
  rw [e₁,e₂,scale,scale,map_add,map_smul,smul_eq_mul,neg_add,← smul_neg] at r
  change peak5 (p+t • d) = peak5 p + t*peakJet p d at k₁
  change peak5 (-p+t • -d) = peak5 (-p) + t*peakJet (-p) (-d) at k₂
  apply mul_left_cancel₀ ht.ne'
  linarith only [r,base,k₁,k₂]

namespace Probe
variable (w : Probe m p)
include w

theorem middle (h : m.ParFace) (hp : p ∈ m.W) (bp : m.u.b p = 0)
    (zp : m.u.g p = 0) (e : m.u.b w.x ≠ 0) (hU : U ∈ 𝓝[↑m.W] p) :
    ∃ z ∈ U, z ∈ m.W ∧
      (0 < m.u.b w.x → 0 < m.u.g z ∧ m.u.g (-z) < 0) ∧
      (m.u.b w.x < 0 → m.u.g z < 0 ∧ 0 < m.u.g (-z)) := by
  obtain ⟨G,hg,hs⟩ := m.u.sh.jet p
  let R := fun d => rel (G d) - rel (G d - m.u.b d)
  have hc : Continuous R :=
    (continuous_const.max hs.cont).sub
      (continuous_const.max (hs.cont.sub m.u.b.continuous_of_finiteDimensional))
  have exists_mid : ∃ d ∈ m.W, m.u.b d = m.u.b w.x ∧ R d ≠ 0 ∧ R d ≠ m.u.b d := by
    by_contra! k
    have a := two_values w.wx w.wz e w.bzx hc (fun d hd bd => or_iff_not_imp_left.mpr (k d hd bd))
    have rx := directional h hp bp zp hg w.wx
    have rz := directional h hp bp zp hg w.wz
    unfold R at a
    exact w.ne (by linarith only [w.ox,w.oz,w.base,rx,rz,a])
  obtain ⟨d,hd,bd,k₁,k₂⟩ := exists_mid
  have not_lo (a : G d ≤ 0) (b : G d - m.u.b d ≤ 0) : False :=
    k₁ (by unfold R; rw [rel_of_nonpos a,rel_of_nonpos b,sub_zero])
  have not_hi (a : 0 ≤ G d) (b : 0 ≤ G d - m.u.b d) : False := by
    apply k₂
    unfold R
    rw [rel_of_nonneg a,rel_of_nonneg b]
    ring
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hu,k,r⟩ := (pos.and ((ray_W hp hU hd).and (ray_b h hp bp zp hg hd))).exists
  refine ⟨_,hu,m.W.add_mem hp (m.W.smul_mem t hd),?_,?_⟩
  · intro b
    rw [k,r]
    exact ⟨mul_pos ht (lt_of_not_ge fun q => not_lo q (by linarith only [q,b,bd])),
      mul_neg_of_pos_of_neg ht (lt_of_not_ge fun q => not_hi (by linarith only [q,b,bd]) q)⟩
  · intro b
    rw [k,r]
    exact ⟨mul_neg_of_pos_of_neg ht (lt_of_not_ge fun q => not_hi q (by linarith only [q,b,bd])),
      mul_pos ht (lt_of_not_ge fun q => not_lo (by linarith only [q,b,bd]) q)⟩

end Probe

theorem rich (h : m.ParFace) (hp : p ∈ m.W) (bp : m.u.b p = 0)
    (a b : Probe m p) (ha : 0 < m.u.b a.x) (hb : m.u.b b.x < 0) : m.FourBits p := by
  have zp : m.u.g p = 0 := by
    rcases lt_trichotomy (m.u.g p) 0 with z|z|z
    · have n : {x | m.u.g x < 0} ∈ 𝓝[↑m.W] p :=
        mem_nhdsWithin_of_mem_nhds (m.u.sh.cont.continuousAt.eventually_lt_const z)
      obtain ⟨_,j,_,k,_⟩ := b.on h hp bp hb n
      exact k.not_ge (le_of_lt j) |>.elim
    · exact z
    · have n : {x | 0 < m.u.g x} ∈ 𝓝[↑m.W] p :=
        mem_nhdsWithin_of_mem_nhds (m.u.sh.cont.continuousAt.eventually_const_lt z)
      obtain ⟨_,j,_,k,_⟩ := a.off h hp bp ha n
      exact k.not_ge (le_of_lt j) |>.elim
  refine ⟨hp,zp,by linarith only [zp,h.b_on hp,bp],?_⟩
  rintro B C (rfl|rfl) (rfl|rfl) U hU
  · obtain ⟨z,j,k,u,v⟩ := a.off h hp bp ha hU
    exact ⟨z,j,k,.inl ⟨rfl,u⟩,.inl ⟨rfl,v⟩⟩
  · obtain ⟨z,j,k,_,e⟩ := b.middle h hp bp zp hb.ne hU
    exact ⟨z,j,k,.inl ⟨rfl,(e hb).1⟩,.inr ⟨rfl,(e hb).2⟩⟩
  · obtain ⟨z,j,k,e,_⟩ := a.middle h hp bp zp ha.ne' hU
    exact ⟨z,j,k,.inr ⟨rfl,(e ha).1⟩,.inl ⟨rfl,(e ha).2⟩⟩
  · obtain ⟨z,j,k,u,v⟩ := b.on h hp bp hb hU
    exact ⟨z,j,k,.inr ⟨rfl,u⟩,.inr ⟨rfl,v⟩⟩

end MaxFive.Twin.ParSlice
end
end

/- ParSlicePeak -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParSlice
variable {m : Twin} {C : Chart m.oddData} {a : ℝ} (s : ParSlice C)

def test (a q R : ℝ) := s.dir q R (-a*R)

theorem test_neg (a q R : ℝ) : -s.test a q R = s.test a (-q) (-R) := by
  rw [test,dir,C.x_neg,test,dir,neg_zero]
  congr 1 <;> ring

theorem seam_peaks (C : Chart m.oddData) (ha : a = 1 ∨ a = -1) :
    peak5 (seam C a) = 1 ∧ peak5 (-seam C a) = 1 := by
  have h : |a| = 1 := by rcases ha with rfl|rfl <;> norm_num
  have e := OddData.spare_le C.diamond 1 a
  rw [h,abs_one,max_self] at e
  rw [seam,C.peak_x,C.peak_neg_x,h,abs_one]
  norm_num
  obtain ⟨l,u⟩ := abs_le.mp e
  constructor <;> linarith only [l,u]

theorem low_fifth (C : Chart m.oddData) (ha : a = 1 ∨ a = -1) :
    (-seam C a) (C.π 4) < peak5 (-seam C a) := by
  rw [(seam_peaks C ha).2,Pi.neg_apply,seam,C.x4]
  rcases ha with rfl|rfl <;> linarith only [C.beta_le_alpha,C.alpha_nonneg,C.beta_nonneg]

include s in
theorem high_fifth : seam C (-1) (C.π 4) < peak5 (seam C (-1)) := by
  rw [(seam_peaks C (a := -1) (Or.inr rfl)).1,seam,C.x4]
  linarith only [C.beta_nonneg,s.reg]

theorem test_peak (ha : a = 1 ∨ a = -1) (q R : ℝ)
    (h : C.α + C.β*a = 1 →
      s.r*q + C.α*R + C.β*(-a*R) ≤ max (q+R) (-q-R)) :
    peakJet (seam C a) (s.test a q R) = max (q+R) (-q-R) := by
  have top : fullPeak (seam C a) = 1 := (seam_peaks C ha).1
  apply le_antisymm
  · apply peakJet_le
    intro i hi
    rw [top] at hi
    obtain ⟨b,rfl⟩ := C.π.surjective i
    fin_cases b
    · simp [test,dir,Chart.x,Chart.raw]
    · norm_num [seam,Chart.x,Chart.raw] at hi
    · norm_num [seam,Chart.x,Chart.raw] at hi
      rw [hi]
      simp [test,dir,Chart.x,Chart.raw,sub_eq_add_neg]
    · norm_num [seam,Chart.x,Chart.raw] at hi
      have e : a = -1 := by linarith only [hi]
      rw [e]
      simp [test,dir,Chart.x,Chart.raw]
    · norm_num [seam,Chart.x,Chart.raw] at hi
      simpa [test,dir,Chart.x,Chart.raw] using h hi
  · apply max_le
    · have e := peakJet_ge (z := seam C a) (i := C.π 0)
        (by rw [top,seam,C.x0]; norm_num) (s.test a q R)
      simpa only [test,dir,C.x0,zero_add] using e
    · rcases ha with rfl|rfl
      · have e := peakJet_ge (z := seam C 1) (i := C.π 2)
          (by rw [top,seam,C.x2]; norm_num) (s.test 1 q R)
        rw [show s.test 1 q R (C.π 2) = -q-R by rw [test,dir,C.x2]; ring] at e
        exact e
      · have e := peakJet_ge (z := seam C (-1)) (i := C.π 3)
          (by rw [top,seam,C.x3]; norm_num) (s.test (-1) q R)
        rw [show s.test (-1) q R (C.π 3) = -q-R by rw [test,dir,C.x3]; ring] at e
        exact e

theorem test_anti (ha : a = 1 ∨ a = -1) (q R : ℝ) :
    peakJet (-seam C a) (s.test a q R) = max (q-R) (-q+R) := by
  have top : fullPeak (-seam C a) = 1 := (seam_peaks C ha).2
  apply le_antisymm
  · apply peakJet_le
    intro i hi
    obtain ⟨b,rfl⟩ := C.π.surjective i
    fin_cases b
    · rw [top] at hi
      norm_num [seam,Chart.x,Chart.raw] at hi
    · simp [test,dir,Chart.x,Chart.raw]
    · rw [top] at hi
      norm_num [seam,Chart.x,Chart.raw] at hi
      have e : a = -1 := by linarith only [hi]
      rw [e]
      simp [test,dir,Chart.x,Chart.raw]
    · rw [top] at hi
      norm_num [seam,Chart.x,Chart.raw] at hi
      rw [hi]
      simp [test,dir,Chart.x,Chart.raw]
    · exact ((low_fifth C ha).ne hi).elim
  · apply max_le
    · have e := peakJet_ge (z := -seam C a) (i := C.π 1)
        (by rw [top,Pi.neg_apply,seam,C.x1]; norm_num) (s.test a q R)
      simpa only [test,dir,C.x1,zero_add] using e
    · rcases ha with rfl|rfl
      · have e := peakJet_ge (z := -seam C 1) (i := C.π 3)
          (by rw [top,Pi.neg_apply,seam,C.x3]; norm_num) (s.test 1 q R)
        rw [show s.test 1 q R (C.π 3) = -q+R by rw [test,dir,C.x3]; ring] at e
        exact e
      · have e := peakJet_ge (z := -seam C (-1)) (i := C.π 2)
          (by rw [top,Pi.neg_apply,seam,C.x2]; norm_num) (s.test (-1) q R)
        rw [show s.test (-1) q R (C.π 2) = -q+R by rw [test,dir,C.x2]; ring] at e
        exact e

end MaxFive.Twin.ParSlice
end
end

/- ParSliceFour -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParSlice
variable {m : Twin} {C : Chart m.oddData} (s : ParSlice C) {a : ℝ}

private theorem large (ha : a = 1 ∨ a = -1) (q : ℝ) :
    ∀ᶠ R : ℝ in atTop,
      (peakJet (seam C a) (s.test a q R) - peakJet (-seam C a) (s.test a q R) = 2*q) ∧
      (peakJet (seam C a) (s.test a q (-R)) - peakJet (-seam C a) (s.test a q (-R)) = -(2*q)) ∧
      (peakJet (seam C a) (s.test a q R) - peakJet (-seam C a) (-s.test a q R) = 2*q) ∧
      (peakJet (seam C a) (s.test a q (-R)) - peakJet (-seam C a) (-s.test a q (-R)) = -(2*q)) := by
  have cp : 0 < 1 - C.α + C.β := by linarith only [s.reg,C.beta_nonneg]
  have cn : 0 < 1 + C.α - C.β := by linarith only [C.beta_le_alpha]
  filter_upwards [eventually_ge_atTop q,eventually_ge_atTop (-q),
    Horizontal.far_pos (q-s.r*q) _ cp, Horizontal.far_pos (-q-s.r*q) _ cn]
    with R hp hn ep en
  have bound (e : C.α + C.β*a = 1) : a = 1 := by
    rcases ha with h|h
    · exact h
    · rw [h] at e
      linarith only [e,cp]
  have p := s.test_peak ha q R fun e => le_max_of_le_left (by
    rw [bound e]; linarith only [ep])
  have n := s.test_peak ha q (-R) fun e => le_max_of_le_right (by
    rw [bound e]; linarith only [en])
  rw [p,n,s.test_neg,s.test_neg,s.test_anti ha,s.test_anti ha,s.test_anti ha,s.test_anti ha]
  rw [max_eq_left (show -q-R ≤ q+R by linarith only [hn]),
      max_eq_right (show q-R ≤ -q+R by linarith only [hp]),
      max_eq_right (show q+ -R ≤ -q- -R by linarith only [hp]),
      max_eq_left (show -q+ -R ≤ q- -R by linarith only [hn]),
      max_eq_left (show - -q+ -R ≤ -q- -R by linarith only [hp]),
      max_eq_right (show -q- - -R ≤ - -q+ - -R by linarith only [hn])]
  constructor
  · ring
  exact ⟨by ring,by ring,by ring⟩

theorem probe (h : m.ParFace) (ha : a = 1 ∨ a = -1) {q : ℝ} (hq : q ≠ 0) :
    ∃ w : Probe m (seam C a), m.u.b w.x = q*s.axis := by
  have ht := s.large ha q
  obtain ⟨b,hb⟩ := eventually_atTop.1 ht
  let R := max b 0
  have lo : b ≤ R := le_max_left _ _
  have hi : b ≤ 3*R := by linarith only [lo,show 0 ≤ R from le_max_right _ _]
  obtain ⟨ax,az,ox,oz⟩ := hb R lo
  have ay := (hb (3*R) hi).1
  refine ⟨{
    x := s.test a q R
    y := s.test a q (3*R)
    z := s.test a q (-R)
    k := 2*q
    ne := mul_ne_zero (by norm_num) hq
    wx := s.dir_mem _ _ _
    wy := s.dir_mem _ _ _
    wz := s.dir_mem _ _ _
    byx := by rw [test,test,s.dir_b h,s.dir_b h]
    bzx := by rw [test,test,s.dir_b h,s.dir_b h]
    mean := ?_
    ax := ax, ay := ay, az := az, ox := ox, oz := oz
    base := by rw [test,test,s.odd_dir h,s.odd_dir h] },s.dir_b h _ _ _⟩
  rw [test,test,test,dir,dir,dir,← C.x_smul,← C.x_add]
  congr 1 <;> ring

include s in
theorem four (h : m.ParFace) (ha : a = 1 ∨ a = -1) : m.FourBits (seam C a) := by
  obtain ⟨w,hw⟩ := s.probe h ha (q := 1) one_ne_zero
  obtain ⟨z,hz⟩ := s.probe h ha (q := -1) (by norm_num)
  rcases lt_or_gt_of_ne (s.axis_ne h) with e|e
  · exact rich h (seam_W C a) (seam_b C a) z w
      (by rw [hz,neg_one_mul]; exact neg_pos.mpr e) (by rw [hw,one_mul]; exact e)
  · exact rich h (seam_W C a) (seam_b C a) w z
      (by rw [hw,one_mul]; exact e) (by rw [hz,neg_one_mul]; exact neg_neg_of_pos e)

end MaxFive.Twin.ParSlice
end
end

/- ParSliceStrict -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParSlice
variable {m : Twin} {C : Chart m.oddData} (s : ParSlice C)

def ori := ClipChart.dir s.axis

theorem orient : s.ori = 1 ∨ s.ori = -1 := ClipChart.dir_sign _

theorem orient_pos (h : m.ParFace) : 0 < s.ori * (s.axis/2) := by
  rw [← mul_div_assoc]
  exact half_pos (ClipChart.dir_pos (s.axis_ne h))

def slope := m.shAp.oddForm C.D + s.r*m.shAp.oddForm C.Z

def E (x : X) := s.ori * m.u.toGate.E x

def crop (x : Horizontal.Plane) := s.E (ClipChart.plane C s.r x)

theorem E_shallow : Shallow s.E := m.u.toGate.E_shallow.mul s.ori

theorem E_shift : Invariant s.E := by
  intro x t
  rw [E,E,m.u.toGate.E_inv]

theorem crop_shallow : Shallow s.crop := s.E_shallow.comp _

theorem crop_even (x) : s.crop (-x) = s.crop x := by
  rw [crop,crop,map_neg,E,E,m.u.toGate.E_even]

theorem fit (h : m.ParFace) :
    Horizontal.Fits C.α C.β s.r (s.ori*(s.axis/2)) (s.slope+s.axis/2) s.crop := by
  intro a b
  let x := s.dir 1 a b
  have hw : x ∈ m.W := s.dir_mem _ _ _
  have hx : x = C.x 0 1 a b s.r := by simp [x,dir]
  have h₁ : peak5 x - peak5 (-x) = Horizontal.value C.α C.β s.r a b := by
    rw [hx,C.peak_x,C.peak_neg_x,neg_zero,zero_add,zero_add]; rfl
  have h₂ : m.shAp.oddForm x = s.slope := by rw [s.odd_dir h,one_mul]; rfl
  have h₃ : m.u.b x = s.axis := by rw [s.dir_b h,one_mul]
  have h₄ : s.crop ![1,a,b] = s.ori * m.u.toGate.E x := by
    change s.ori * m.u.toGate.E (C.x 0 1 a b (s.r * 1)) = _
    rw [hx,mul_one]
  have e : |s.ori| = 1 := by rcases s.orient with l|l <;> rw [l] <;> norm_num
  have gx : m.u.g x = m.u.toGate.E x + s.axis/2 := by
    rw [h.b_on hw] at h₃
    change m.u.g x = (m.u.g x + m.u.g (-x))/2 + s.axis/2
    linarith only [h₃]
  have gn : m.u.g (-x) = m.u.toGate.E x - s.axis/2 := by
    rw [h.b_on hw] at h₃
    linarith only [h₃,gx]
  rw [← h₁,h.peak_on hw,h.peak_on (m.W.neg_mem hw),gx,gn,h₄,psi_mul,e,one_mul,
      ← h₂,Shallow.oddForm_apply]
  linarith only [rel_odd (m.u.toGate.E x) (s.axis/2)]

theorem normal (h : m.ParFace) : s.axis = 4*s.ori ∧ s.slope = -2*s.ori := by
  obtain ⟨k,l⟩ := Horizontal.saturated C.alpha_nonneg C.beta_nonneg s.reg
    (C.beta_le_alpha.trans_lt s.reg) (s.orient_pos h) s.crop_shallow (s.fit h)
  rcases s.orient with e|e <;> rw [e] at k ⊢ <;> constructor <;> linarith only [k,l]

theorem b_W (h : m.ParFace) {x : X} (w : x ∈ m.W) :
    m.u.b x = s.ori * (x (C.π 0) + x (C.π 1) - x (C.π 2) - x (C.π 3)) := by
  obtain ⟨c,d,a,b,z,rfl⟩ := C.x_surjective x
  rw [(s.mem_x_iff c d a b z).mp w,bu_x C h,C.x0,C.x1,C.x2,C.x3]
  have e := (s.normal h).1
  unfold axis at e
  linear_combination d*e

theorem L_W (h : m.ParFace) {x : X} (w : x ∈ m.W) :
    m.shAp.oddForm x =
      (x (C.π 0) + x (C.π 1) + x (C.π 2) + x (C.π 3))/2 -
      s.ori * (x (C.π 0) + x (C.π 1) - x (C.π 2) - x (C.π 3))/2 := by
  obtain ⟨c,d,a,b,z,rfl⟩ := C.x_surjective x
  have e := (s.normal h).2
  unfold slope at e
  have e' : m.shAp.oddForm (C.x c 0 a b 0) = 2*c :=
    (odd_V h (C.x_kernel c a b)).trans (C.L_kernel c a b)
  rw [(s.mem_x_iff c d a b z).mp w,C.x0,C.x1,C.x2,C.x3,C.x_decomp,
    map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,e']
  linear_combination d*e

private theorem E_loc (h : m.ParFace) :
    ∀ᶠ z in 𝓝[↑m.W] (seam C (-1)), s.E z = ClipChart.width C z := by
  let p := seam C (-1)
  have hj := Horizontal.seam_jet C.alpha_nonneg C.beta_nonneg s.reg
    (C.beta_le_alpha.trans_lt s.reg) (s.orient_pos h) s.crop_shallow (s.fit h) s.crop_even
  obtain ⟨F,hF,_⟩ := s.E_shallow.jet p
  have hc := Jet.comp (y := Horizontal.axis) (ClipChart.plane C s.r)
    (show Jet s.E (ClipChart.plane C s.r Horizontal.axis) F by
      rw [ClipChart.plane_axis]; exact hF)
  have val (x : X) (w : x ∈ m.W) : F x = ClipChart.width C x := by
    obtain ⟨c,d,a,b,z,rfl⟩ := C.x_surjective x
    have shift : C.x c d a b z = ClipChart.plane C s.r ![d,a,b] + c • unit5 := by
      change C.x c d a b z = C.x 0 d a b (s.r*d) + c • unit5
      rw [(s.mem_x_iff c d a b z).mp w,C.x_expand,C.x_expand,zero_smul]
      abel
    rw [ClipChart.width_x,shift,s.E_shift.jet hF]
    exact congrFun (hc.unique hj) ![d,a,b]
  have hw : p ∈ m.W := seam_W _ _
  have ep : s.E p = 0 := by
    have e := s.four h (a := -1) (Or.inr rfl)
    change s.ori*((m.u.g (seam C (-1)) + m.u.g (-seam C (-1)))/2) = 0
    rw [e.zero,e.neg_zero,add_zero,zero_div,mul_zero]
  have wp : ClipChart.width C p = 0 := by unfold p seam; rw [ClipChart.width_x]; norm_num
  filter_upwards [(s.E_shallow.jet_local hF).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz w
  rw [hz,ep,zero_add,val _ (m.W.sub_mem w hw),map_sub,wp,sub_zero]

theorem strict (h : m.ParFace) :
    ∀ᶠ z in 𝓝[↑m.W] (seam C (-1)),
      m.u.g z = s.ori*(z (C.π 0)-z (C.π 3)) ∧
      m.u.g (-z) = s.ori*(z (C.π 2)-z (C.π 1)) := by
  filter_upwards [s.E_loc h,self_mem_nhdsWithin] with z e w
  have b := s.b_W h w
  rw [h.b_on w] at b
  change s.ori*((m.u.g z + m.u.g (-z))/2) = _ at e
  simp only [ClipChart.width,ClipChart.entry,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.proj_apply,smul_eq_mul] at e
  rcases s.orient with k|k <;> rw [k] at b e ⊢ <;> constructor <;> linarith only [b,e]

end MaxFive.Twin.ParSlice
end
end

/- ParSlicePeakPair -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin
variable {m : Twin} {p : X}

theorem FourBits.neg (h : m.FourBits p) : m.FourBits (-p) := by
  refine ⟨m.W.neg_mem h.mem,h.neg_zero,by rw [neg_neg,h.zero],?_⟩
  intro B C hB hC U hU
  have ht : Tendsto (fun z : X => -z) (𝓝[↑m.W] p) (𝓝[↑m.W] (-p)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_neg.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact m.W.neg_mem hz
  obtain ⟨z,e,w,k,l⟩ := h.bits hC hB (ht.eventually hU)
  exact ⟨-z,e,m.W.neg_mem w,l,by rw [neg_neg]; exact k⟩

namespace ParSlice
variable {C : Chart m.oddData} (s : ParSlice C) {a l t r : ℝ}

private theorem pair_shallow {z : X} {i j : Fin 5}
    (h : Jet peak5 z (fun u => max (u i) (u j))) : Shallow (peakJet z) := by
  rw [(Jet.peak5 z).unique h]
  let A : Form X := LinearMap.proj i
  let B : Form X := LinearMap.proj j
  convert (Shallow.lin A).add (Shallow.hinge (B-A)) using 1
  funext x
  exact (ClipChart.max_diff (x i) (x j)).symm

include s in
theorem strict_pair (h : m.ParFace) :
    ∃ p : X, m.FourBits p ∧ 0 < peak5 p + peak5 (-p) ∧
      Shallow (peakJet p) ∧ Shallow (peakJet (-p)) := by
  have top := seam_peaks C (a := -1) (Or.inr rfl)
  exact ⟨seam C (-1),s.four h (Or.inr rfl),
    by rw [top.1,top.2]; norm_num,pair_shallow (ClipChart.high C s.reg).2.2,
    pair_shallow (ClipChart.low C).2.2⟩

theorem pos_N_of_pair (h : m.ParRange l t r) (hp : m.FourBits p)
    (hh : 0 < peak5 p + peak5 (-p)) : 0 < m.N p ∨ 0 < m.N (-p) := by
  have eq {x : X} (w : x ∈ m.W) (u : m.u.g x = 0) :
      peak5 x = m.N x - m.T x + m.α x := by
    have v := h.zero x (LinearMap.mem_ker.mp w)
    rw [h.peak_on w,Twin.Ap,u,v,rel_of_nonpos le_rfl]
    ring
  rw [eq hp.mem hp.zero,eq (m.W.neg_mem hp.mem) hp.neg_zero,map_neg] at hh
  by_contra! e
  linarith only [hh,e.1,e.2,(h.nonneg hp.mem).1,(h.nonneg (m.W.neg_mem hp.mem)).1]

include s in
theorem orient_N (h : m.ParRange l t r) (ha : a = 1 ∨ a = -1) :
    0 < m.N (seam C a) ∨ 0 < m.N (-seam C a) := by
  apply pos_N_of_pair h (s.four h.face ha)
  obtain ⟨e,f⟩ := seam_peaks C ha
  rw [e,f]; norm_num

end ParSlice
end MaxFive.Twin
end
end

/- ParSliceDirection -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin.ParSlice
variable {m : Twin} {C : Chart m.oddData} (s : ParSlice C) {z : X}

def trans (C : Chart m.oddData) := (m.v.b C.Z)⁻¹ • C.Z

include s in
theorem trans_b : m.v.b (trans C) = 1 := by
  rw [trans,map_smul,smul_eq_mul,inv_mul_cancel₀ s.transverse]

theorem trans_other (C : Chart m.oddData) {i : Fin 5} (h : i ≠ C.π 4) :
    trans C i = 0 := by
  obtain ⟨j,rfl⟩ := C.π.surjective i
  fin_cases j <;> first | exact (h rfl).elim | simp [trans,Chart.Z,Chart.x,Chart.raw]

theorem frozen (C : Chart m.oddData) (e : z (C.π 4) < peak5 z) :
    peakJet z (trans C) = 0 ∧ peakJet z (-trans C) = 0 := by
  have zero {i : Fin 5} (hi : z i = fullPeak z) : trans C i = 0 :=
    trans_other C (fun k => e.ne (k ▸ hi))
  obtain ⟨i,hi,k⟩ := peakJet_at z (trans C)
  obtain ⟨j,hj,l⟩ := peakJet_at z (-trans C)
  rw [k,l,Pi.neg_apply,zero hi,zero hj,neg_zero]
  exact ⟨rfl,rfl⟩

theorem near_frozen (C : Chart m.oddData) (e : z (C.π 4) < peak5 z) :
    ∀ᶠ x in 𝓝 z, peakJet x (trans C) = 0 ∧ peakJet x (-trans C) = 0 := by
  obtain ⟨j,hj⟩ := peak5_at z
  rw [hj] at e
  filter_upwards [((continuous_apply (C.π 4)).continuousAt (x := z)).eventually_lt
    ((continuous_apply j).continuousAt (x := z)) e] with x h
  exact frozen C (h.trans_le (peak5_ge x j))

theorem near_frozen_neg (C : Chart m.oddData) (e : (-z) (C.π 4) < peak5 (-z)) :
    ∀ᶠ x in 𝓝 z, peakJet (-x) (trans C) = 0 ∧ peakJet (-x) (-trans C) = 0 :=
  (continuous_neg.continuousAt (x := z)).eventually (near_frozen C e)

def walls (C : Chart m.oddData) : Finset (Form X) := by
  classical
  exact univ.image (fun i => (LinearMap.proj i : Form X) - LinearMap.proj (C.π 4))

include s in
theorem no_tie (h : GeneralPoint m.W (walls C) z) (i : Fin 5)
    (e : z i = z (C.π 4)) : i = C.π 4 := by
  classical
  have hp : ∀ x ∈ m.W, x i = x (C.π 4) := by
    intro x hx
    apply sub_eq_zero.mp
    exact h.regular ((LinearMap.proj i : Form X) - LinearMap.proj (C.π 4))
      (mem_image_of_mem _ (mem_univ i)) (sub_eq_zero.mpr e) x hx
  have a := hp C.S (((m.V_iff_b _).mp (C.x_kernel 0 1 0)).2)
  have b := hp C.T (((m.V_iff_b _).mp (C.x_kernel 0 0 1)).2)
  obtain ⟨j,rfl⟩ := C.π.surjective i
  fin_cases j
  · norm_num [Chart.S,Chart.x,Chart.raw] at a
    linarith only [a,s.reg]
  · norm_num [Chart.S,Chart.x,Chart.raw] at a
    linarith only [a,C.alpha_nonneg]
  · norm_num [Chart.T,Chart.x,Chart.raw] at b
    linarith only [b,C.beta_le_half]
  · norm_num [Chart.T,Chart.x,Chart.raw] at b
    linarith only [b,C.beta_nonneg]
  · rfl

include s in
theorem balanced (h : GeneralPoint m.W (walls C) z) :
    peakJet z (trans C) + peakJet z (-trans C) = 0 := by
  obtain ⟨i,hi,k⟩ := peakJet_at z (trans C)
  obtain ⟨j,hj,l⟩ := peakJet_at z (-trans C)
  rw [k,l,Pi.neg_apply]
  by_cases e : z (C.π 4) = fullPeak z
  · rw [s.no_tie h i (hi.trans e.symm),s.no_tie h j (hj.trans e.symm),add_neg_cancel]
  have a : i ≠ C.π 4 := fun r => e (r ▸ hi)
  have b : j ≠ C.π 4 := fun r => e (r ▸ hj)
  rw [trans_other C a,trans_other C b,neg_zero,add_zero]

end MaxFive.Twin.ParSlice
end
end

/- ParSliceCarrier -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParSlice
variable {m : Twin} {C : Chart m.oddData} (s : ParSlice C)
  (F : m.Field m.W) {l t r B : ℝ} {x p y : X}

theorem zero_T_near (h : m.ParRange l t r) (hy : m.v.b y = 1)
    (hne : F.v.K y ≠ t-l*B-r/2) (hx : x ∈ m.W) (hn : 0 < m.N x)
    (hb : Bit (m.u.g x) B) : m.T x = 0 := by
  rcases (h.nonneg hx).1.eq_or_lt with e|e
  · exact e.symm
  have near : {z : X | 0 < m.N z ∧ 0 < m.T z ∧ Bit (m.u.g z) B} ∈ 𝓝[↑m.W] x :=
    mem_nhdsWithin_of_mem_nhds ((m.shN.cont.continuousAt.eventually_const_lt hn).and
      ((m.shT.cont.continuousAt.eventually_const_lt e).and (hb.near m.u.sh.cont)))
  obtain ⟨z,⟨a,b,c⟩,hz,_⟩ := F.exists_good ∅ hx near
  exact (b.ne' (F.zero_T h (h.at_bit hz c) hy a hne)).elim

include F in
theorem zero_T_pair (h : m.ParInterior l t r) (hy : m.v.b y = 1) (e : m.FourBits p)
    (hn : 0 < m.N p) : m.T p = 0 := by
  rcases (h.nonneg e.mem).1.eq_or_lt with k|k
  · exact k.symm
  obtain ⟨b,hb,ne⟩ := F.nonexceptional h y
  have near : {z : X | 0 < m.N z ∧ 0 < m.T z} ∈ 𝓝[↑m.W] p :=
    mem_nhdsWithin_of_mem_nhds ((m.shN.cont.continuousAt.eventually_const_lt hn).and
      (m.shT.cont.continuousAt.eventually_const_lt k))
  obtain ⟨z,⟨a,c⟩,w,hz,_⟩ := e.bits hb hb near
  exact (c.ne' (zero_T_near F h.toParRange hy ne w a hz)).elim

include s in
theorem make_pair (h : m.ParRange l t r) (e : m.FourBits p)
    (hn : 0 < m.N p) (ht : 0 < m.T (-p)) {i : Bool}
    (k : ∀ᶠ z in 𝓝 p,
      (i = true → peakJet z (trans C) = 0) ∧
      (i = false → peakJet (-z) (trans C) = 0)) :
    ∀ B D : ℝ, (B = 0 ∨ B = 1) → (D = 0 ∨ D = 1) →
      ∃ z, F.Paired z B D ∧
        peakJet z (trans C) + peakJet z (-trans C) = 0 ∧
        peakJet (-z) (trans C) + peakJet (-z) (-trans C) = 0 ∧
        (i = true → peakJet z (trans C) = 0) ∧
        (i = false → peakJet (-z) (trans C) = 0) := by
  intro b d hb hd
  have nj := m.shN.cont.continuousAt.eventually_const_lt hn
  have tj : ∀ᶠ z in 𝓝 p, 0 < m.T (-z) :=
    (m.shT.cont.comp continuous_neg).continuousAt.eventually_const_lt ht
  obtain ⟨z,⟨a,b,c⟩,u,v,g⟩ := e.good F h (walls C) hb hd
    (mem_nhdsWithin_of_mem_nhds (nj.and (tj.and k)))
  exact ⟨z,⟨u,v,a,b⟩,s.balanced g,s.balanced g.neg,c⟩

include s in
theorem strict_neg (h : m.ParFace) :
    ∀ᶠ z in 𝓝[↑m.W] (-seam C (-1)),
      m.u.g z = s.ori*(z (C.π 1)-z (C.π 2)) ∧
      m.u.g (-z) = s.ori*(z (C.π 3)-z (C.π 0)) := by
  have ht : Tendsto (fun z : X => -z)
      (𝓝[↑m.W] (-seam C (-1))) (𝓝[↑m.W] (seam C (-1))) := by
    have hc : ContinuousWithinAt (fun z : X => -z) (↑m.W) (-seam C (-1)) :=
      continuous_neg.continuousWithinAt
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa [ContinuousWithinAt] using hc,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact m.W.neg_mem hz
  filter_upwards [ht.eventually (s.strict h)] with z k
  simp only [neg_neg,Pi.neg_apply,neg_sub_neg] at k
  exact k.symm

end MaxFive.Twin.ParSlice
end
end

/- ParSliceReflect -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin

variable {m : Twin} {p : X} {l t r : ℝ}

theorem ParSlice.lin_pair {C : Chart m.oddData} (s : ParSlice C) (h : m.ParFace)
    (hp : p = ParSlice.seam C (-1) ∨ p = -ParSlice.seam C (-1)) :
    ∃ A D : Form X, ∀ᶠ z in 𝓝[↑m.W] p, m.u.g z = A z ∧ m.u.g (-z) = D z := by
  let a (i j : Fin 5) := s.ori • (ClipChart.entry C i - ClipChart.entry C j)
  rcases hp with rfl|rfl
  · exact ⟨a 0 3,a 2 1,s.strict h⟩
  · exact ⟨a 1 2,a 3 0,s.strict_neg h⟩

namespace FourBits

private theorem tend (x d : X) : Tendsto (fun k : ℝ => x + k • d) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := x)).add (ht.smul_const d)

/-- On the two sides of a center the odd part of the local shallow model is linear. -/
private theorem mirror {W : Submodule ℝ X} {f : X → ℝ}
    (q : Profile W f) (hf : Shallow f) (p y : X) :
    ∃ a : ℝ, ∀ d : X, ∀ᶠ k : ℝ in 𝓝[>] 0,
      GeneralPoint W q.S (p + k • d) → GeneralPoint W q.S (p + k • (-d)) →
      q.d (p + k • d) y + q.d (p + k • (-d)) y = a := by
  obtain ⟨J,hj,hs⟩ := hf.jet p
  have e : ∀ᶠ x in 𝓝 (0 : X), f (p+x) - f (p+(-x)) = hs.oddForm x := by
    have h := hf.jet_local_zero hj
    have ht : Tendsto (fun x : X => -x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : X))
    filter_upwards [h,ht.eventually h] with x a b
    rw [a,b,Shallow.oddForm_apply]
    ring
  refine ⟨hs.oddForm y + 2*q.K y,fun d => ?_⟩
  have ht : Tendsto (fun k : ℝ => k • d) (𝓝[>] 0) (𝓝 (0 : X)) := by
    simpa using tend 0 d
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr e)] with k h
  intro a b
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,i,j,g⟩ := (hp.and ((q.jet a y).and ((q.jet b (-y)).and
    ((tend (k • d) y).eventually h)))).exists
  have f₀ := h.self_of_nhds
  rw [neg_add,← smul_neg,← smul_neg,← add_assoc,← add_assoc,i,j,map_add,
    map_smul,smul_eq_mul,map_smul,smul_eq_mul,q.d_neg] at g
  rw [← smul_neg,map_smul,smul_eq_mul] at f₀
  apply mul_left_cancel₀ ht.ne'
  unfold Profile.d at g ⊢
  linarith only [g,f₀]

private theorem split {a B k : ℝ} (h : Bit a B) (hk : 0 < k) :
    Bit (k*a) B ∧ Bit (k*(-a)) (1-B) := by
  rcases h with ⟨rfl,e⟩|⟨rfl,e⟩
  · exact ⟨.inl ⟨rfl,mul_neg_of_pos_of_neg hk e⟩,.inr ⟨sub_zero _,mul_pos hk (neg_pos.mpr e)⟩⟩
  · exact ⟨.inr ⟨rfl,mul_pos hk e⟩,.inl ⟨sub_self _,mul_neg_of_pos_of_neg hk (neg_neg_of_pos e)⟩⟩

private theorem advance {F : m.Field m.W} {d : X} {S : Finset (Form X)}
    {U : Set X} (e : m.FourBits p) (h : F.Good d) (g : GeneralPoint m.W S d)
    (u : U ∈ 𝓝[↑m.W] p) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, p + k • d ∈ U ∧ F.Good (p + k • d) ∧
      GeneralPoint m.W S (p + k • d) := by
  filter_upwards [ParSlice.ray_W e.mem u h.mem,h.n.eventually_add_smul e.mem,
    h.t.eventually_add_smul e.mem,h.u.eventually_add_smul e.mem,h.v.eventually_add_smul e.mem,
    g.eventually_add_smul e.mem] with k a b c f i j
  exact ⟨a,⟨b,c,f,i⟩,j⟩

theorem reflect (e : m.FourBits p) (F : m.Field m.W) (h : m.ParRange l t r)
    (A D : Form X) (y : X)
    (he : ∀ᶠ z in 𝓝[↑m.W] p, m.u.g z = A z ∧ m.u.g (-z) = D z) :
    ∃ a b : ℝ, ∀ B C : ℝ, (B = 0 ∨ B = 1) → (C = 0 ∨ C = 1) →
      ∀ (S : Finset (Form X)) {U : Set X}, U ∈ 𝓝[↑m.W] p →
      ∃ z ∈ U, ∃ w ∈ U, F.AtBit z B ∧ F.AtBit (-z) C ∧
        F.AtBit w (1-B) ∧ F.AtBit (-w) (1-C) ∧
        GeneralPoint m.W S z ∧ GeneralPoint m.W S w ∧ z+w = (2:ℝ) • p ∧
        F.n.d z y + F.n.d w y = a ∧ F.t.d z y + F.t.d w y = b := by
  obtain ⟨a,ha⟩ := mirror F.n m.shN p y
  obtain ⟨b,hb⟩ := mirror F.t m.shT p y
  refine ⟨a,b,fun B C hB hC S U hU => ?_⟩
  have hp := mem_of_mem_nhdsWithin e.mem he
  have ap := hp.1.symm.trans e.zero
  have dp := hp.2.symm.trans e.neg_zero
  obtain ⟨d,⟨ad,dd⟩,u,v,g⟩ := e.good F h S hB hC he
  have pos : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k := eventually_mem_nhdsWithin
  obtain ⟨k,hk,⟨⟨i,x₁,x₂⟩,z,zg⟩,⟨⟨j,y₁,y₂⟩,w,wg⟩,n,t⟩ :=
    (pos.and ((advance e u.good g (inter_mem hU he)).and
      ((advance e v.good g.neg (inter_mem hU he)).and ((ha d).and (hb d))))).exists
  have ab := u.bit
  have dc := v.bit
  rw [ad] at ab
  rw [dd] at dc
  obtain ⟨a₁,a₂⟩ := split ab hk
  obtain ⟨b₁,b₂⟩ := split dc hk
  simp only [map_add,map_neg,map_smul,smul_eq_mul,ap,dp,zero_add] at x₁ x₂ y₁ y₂
  refine ⟨_,i,_,j,h.at_bit z (x₁.symm ▸ a₁),h.at_bit z.neg (x₂.symm ▸ b₁),
    h.at_bit w (y₁.symm ▸ a₂),h.at_bit w.neg (y₂.symm ▸ b₂),zg,wg,?_,n z.n w.n,t z.t w.t⟩
  rw [smul_neg,two_smul]
  abel

end FourBits
end MaxFive.Twin
end
end

/- ParEqualGeomOrder -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.EqualAxis

variable {m : Twin} {l t r B C : ℝ} {p z : X} {F : m.Field m.W} (E : EqualAxis m)

private def coord (a : Fin 5) : Form X := LinearMap.proj a

def backForm : Form X := -(coord E.l) + m.α + m.e • (coord E.l - coord E.j)

variable {E}

theorem Quad.carrier (q : E.Quad F z B C) (h : m.ParRange l t r) :
    m.N (-z) - m.T (-z) = E.backForm z := by
  have a := E.base q.back.mem
  have b := (E.gate_values q.first.mem q.i q.k).2
  rw [Ap,map_neg,Pi.neg_apply,Pi.neg_apply,max_eq_right (neg_le_neg q.k.le),
    b,h.sign,h.zero _ q.back.mem] at a
  change _ = -z E.l + m.α z + m.e * (z E.l - z E.j)
  linarith only [a]

namespace Seam
variable (hp : E.Seam p) (h : m.ParInterior l t r) (hn : 0 < m.N p)
include hp h hn

/-- On the side with a nonexceptional first bit, the compensation at the
antipode cannot be carried by T alone for both choices of the second bit. -/
theorem vanishes (x : X) (wx : x ∈ m.W) : E.backForm x = 0 := by
  classical
  let G := m.field m.W
  obtain ⟨b,hb,n⟩ := G.nonexceptional h E.y
  by_contra ne
  have v : {z : X | 0 < m.N z ∧ z E.j < z E.i ∧ z E.l < z E.k} ∈ 𝓝[↑m.W] p :=
    mem_nhdsWithin_of_mem_nhds ((m.shN.cont.continuousAt.eventually_const_lt hn).and hp.near)
  have get (c : ℝ) (hc : c = 0 ∨ c = 1) :
      ∃ z, E.Quad G z b c ∧ 0 < m.N z ∧ 0 < m.N (-z) := by
    obtain ⟨z,⟨nz,i,k⟩,u,w,g⟩ := hp.four.good G h.toParRange {E.backForm} hb hc v
    have q := E.quad G u w i k
    have t₀ : m.T (-z) = 0 := (hp.T_even h hn z u.mem).symm.trans
      (G.zero_T h.toParRange u E.normal nz n)
    refine ⟨z,q,nz,lt_of_le_of_ne (h.nonneg w.mem).2 ?_⟩
    intro e
    apply ne
    exact g.regular E.backForm (Finset.mem_singleton_self _) (by
      rw [← q.carrier h.toParRange,t₀,← e,sub_zero]) x wx
  obtain ⟨z,q,nz,az⟩ := get 0 (.inl rfl)
  obtain ⟨w,k,nw,aw⟩ := get 1 (.inr rfl)
  obtain ⟨u,d⟩ := G.nonex_N h.toParRange q.first k.first E.normal nz nw n (q.sum.trans k.sum.symm)
  have vq := G.Q_reverse q.first.good k.first.good u
  have dn := G.d_ne_of_bit h q.back k.back E.normal vq zero_ne_one G.t
    (h.nonneg q.back.mem).1 (h.nonneg k.back.mem).1 (G.t_loss_eq az) (G.t_loss_eq aw)
  exact dn (G.t.d_reverse_eq q.first.good.t k.first.good.t d)

/-- Every paired regular site near this seam has precisely one positive carrier. -/
theorem carriers (q : E.Quad F z B C) (nz : 0 < m.N z) :
    m.T z = 0 ∧ m.T (-z) = 0 ∧ m.N (-z) = 0 := by
  have a := sub_eq_zero.mp ((q.carrier h.toParRange).trans (hp.vanishes h hn _ q.first.mem))
  have b := hp.T_even h hn z q.first.mem
  suffices e : m.T z = 0 from ⟨e,b.symm.trans e,a.trans (b.symm.trans e)⟩
  rcases (h.nonneg q.first.mem).1.eq_or_lt with e|e
  · exact e.symm
  have et := e.trans_eq b
  obtain ⟨i,j⟩ := h.threshold q.first.bit
  obtain ⟨u,v⟩ := h.threshold q.back.bit
  have r₁ := (F.dry_of_both h.toParBase q.first E.normal i j nz e).2
  have r₂ := (F.dry_of_both h.toParBase q.back E.normal u v (et.trans_eq a.symm) et).2
  rw [F.v.Q_neg q.first.good.v] at r₂
  linarith only [r₁,r₂]

theorem conflict {z x w v : X}
    (q : E.Quad F z m.e 0) (q' : E.Quad F x m.e 1)
    (k : E.Quad F w (1-m.e) (1-0)) (k' : E.Quad F v (1-m.e) (1-1))
    (nz : 0 < m.N z) (nx : 0 < m.N x) (nw : 0 < m.N w) (nv : 0 < m.N v)
    (ref : F.t.d z E.y + F.t.d w E.y = F.t.d x E.y + F.t.d v E.y) : False := by
  obtain ⟨tz,tz',ez⟩ := hp.carriers h hn q nz
  obtain ⟨tx,tx',ex⟩ := hp.carriers h hn q' nx
  obtain ⟨a,b⟩ := h.threshold q.first.bit
  have same := q.sum.trans q'.sum.symm
  have vq := F.fixed_Q_of_N h.toParBase q.first q'.first E.normal a b nz tz nx tx same
  have dt : F.t.d z E.y = F.t.d x E.y := by
    by_cases e : F.v.K E.y = t-l*m.e-r/2
    · have g : F.v.K E.y ≠ t-l*(1-m.e)-r/2 := by
        intro f
        apply h.ne
        rcases m.he with u|u <;> rw [u] at e f <;> linarith only [e,f]
      have u := (F.nonex_N h.toParRange k.first k'.first E.normal nw nv g
        (k.sum.trans k'.sum.symm)).2
      linarith only [ref,u]
    exact (F.nonex_N h.toParRange q.first q'.first E.normal nz nx e same).2
  have dn := F.move_N h.toParBase q.first q'.first nz nx (q.pos.trans q'.pos.symm) vq dt
  have rt := F.t.d_reverse_eq q.first.good.t q'.first.good.t dt
  have rn := F.n.d_reverse_eq q.first.good.n q'.first.good.n dn
  have d := (F.total_diff h.toParRange q.back q'.back E.normal
    (F.Q_reverse q.first.good q'.first.good vq)).1
  rw [Field.total,Field.total,(F.t.loss_of_d tz' tx' rt).1,(F.n.loss_of_d ez ex rn).1] at d
  exact h.ne (by linarith only [d])

theorem impossible_oriented : False := by
  let G := m.field m.W
  let A : Form X := coord E.i - coord E.k
  let D : Form X := coord E.l - coord E.j
  have g : ∀ᶠ z in 𝓝[↑m.W] p, m.u.g z = A z ∧ m.u.g (-z) = D z := by
    filter_upwards [hp.near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z e w
    exact E.gate_values w e.1 e.2
  obtain ⟨a,b,u⟩ := hp.four.reflect G h.toParRange A D E.y g
  have v : {z : X | 0 < m.N z ∧ z E.j < z E.i ∧ z E.l < z E.k} ∈ 𝓝[↑m.W] p :=
    mem_nhdsWithin_of_mem_nhds ((m.shN.cont.continuousAt.eventually_const_lt hn).and hp.near)
  obtain ⟨z,⟨nz,zi,zk⟩,w,⟨nw,wi,wk⟩,q,q',k,k',_,_,_,_,s⟩ :=
    u m.e 0 m.he (.inl rfl) ∅ v
  obtain ⟨x,⟨nx,xi,xk⟩,y,⟨ny,yi,yk⟩,r,r',j,j',_,_,_,_,s'⟩ :=
    u m.e 1 m.he (.inr rfl) ∅ v
  exact hp.conflict h hn (E.quad G q q' zi zk) (E.quad G r r' xi xk)
    (E.quad G k k' wi wk) (E.quad G j j' yi yk) nz nx nw ny (s.trans s'.symm)

end Seam

theorem impossible (E : m.EqualAxis) (h : m.ParInterior l t r) : False := by
  obtain ⟨p,hp⟩ := E.exists_seam
  rcases hp.one_pos h with e|e
  · exact hp.impossible_oriented h e
  exact hp.neg.impossible_oriented h e

end MaxFive.Twin.EqualAxis

namespace MaxFive.Twin.ParInterior
variable {m : Twin} {l t r : ℝ}

theorem equal_impossible_of_iff (h : m.ParInterior l t r) (o d : Fin 5)
    (hne : o ≠ d) (hw : ∀ z, z ∈ m.W ↔ z o = z d) : False := by
  obtain ⟨E⟩ := h.face.equal_axis_of_iff o d hne hw
  exact E.impossible h

theorem equal_impossible (h : m.ParInterior l t r) (C : Chart m.oddData)
    (ha : C.α = 1) (he : m.v.b C.A + m.v.b C.B = 0) : False := by
  obtain ⟨E⟩ := h.face.equal_axis C ha he
  exact E.impossible h

end MaxFive.Twin.ParInterior
end
end

/- ParDupBase -/
section
noncomputable section
namespace MaxFive.Twin

/-- Opposite displacements of the two copies of the first vertex.
The coordinate in W transverse to V is half of the first odd form. -/
structure ParOpp {m : Twin} (C : Chart m.oddData) where
  one : C.α = 1
  A : ℝ
  B : ℝ
  posA : 0 < A
  posB : 0 < B
  sum : A+B=1
  mem0 : ∀ a b u, C.y a b (-A*u) (B*u) ∈ m.W
  bu0 : ∀ a b u, m.u.b (C.y a b (-A*u) (B*u)) = 2*u
  g0 : ∀ a b u, m.u.g (C.y a b (-A*u) (B*u)) =
    u + max |a+2*B*u| |b| - max |a-2*A*u| |b| - (B-A)*|u|

namespace ParOpp
variable {m : Twin} {C : Chart m.oddData} (s : ParOpp C)

def x (c a b u : ℝ) := c • unit5 + C.y a b (-s.A*u) (s.B*u)

lemma x_zero (a b u : ℝ) : s.x 0 a b u = C.y a b (-s.A*u) (s.B*u) := by simp [x]

lemma x_shift (c a b u : ℝ) : s.x c a b u = s.x 0 a b u + c • unit5 := by
  rw [s.x_zero,x,add_comm]

lemma mem (c a b u : ℝ) : s.x c a b u ∈ m.W := by
  rw [x,LinearMap.mem_ker,map_add,map_smul,m.v.b_unit,smul_zero,zero_add]
  exact s.mem0 a b u

lemma bu (c a b u : ℝ) : m.u.b (s.x c a b u) = 2*u := by
  rw [x,map_add,map_smul,m.u.b_unit,smul_zero,zero_add,s.bu0]

lemma g (c a b u : ℝ) : m.u.g (s.x c a b u) =
    u + max |a+2*s.B*u| |b| - max |a-2*s.A*u| |b| - (s.B-s.A)*|u| := by
  rw [s.x_shift,m.u.shift,s.x_zero,s.g0]

lemma x_add (c a b u c' a' b' u' : ℝ) :
    s.x (c+c') (a+a') (b+b') (u+u') = s.x c a b u + s.x c' a' b' u' := by
  simp only [x,mul_add,C.y_add,add_smul]
  abel

lemma x_smul (r c a b u : ℝ) :
    s.x (r*c) (r*a) (r*b) (r*u) = r • s.x c a b u := by
  rw [x,x,smul_add,mul_smul,← C.y_smul,mul_left_comm (-s.A),mul_left_comm s.B]

lemma x_neg (c a b u : ℝ) : -s.x c a b u = s.x (-c) (-a) (-b) (-u) := by
  simpa using (s.x_smul (-1) c a b u).symm

def xLin : (Fin 3 → ℝ) →ₗ[ℝ] X where
  toFun z := s.x 0 (z 1) (z 2) (z 0)
  map_add' z w := by
    simp only [Pi.add_apply]
    simpa only [zero_add] using s.x_add 0 (z 1) (z 2) (z 0) 0 (w 1) (w 2) (w 0)
  map_smul' r z := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simpa only [mul_zero] using s.x_smul r 0 (z 1) (z 2) (z 0)

lemma xLin_apply (u a b : ℝ) : s.xLin ![u,a,b] = s.x 0 a b u := rfl

include s

lemma align {c a b i j : ℝ} (hw : c • unit5 + C.y a b i j ∈ m.W) {u : ℝ}
    (hu : m.u.b (c • unit5 + C.y a b i j) = 2*u) : i= -s.A*u ∧ j=s.B*u := by
  have k : (c • unit5 + C.y a b i j) - s.x c a b u ∈ m.oddData.V := by
    apply (m.V_iff_b _).mpr
    exact ⟨by rw [map_sub,hu,s.bu,sub_self],m.W.sub_mem hw (s.mem c a b u)⟩
  rw [x,add_sub_add_left_eq_sub,sub_eq_add_neg,C.y_neg,← C.y_add,C.y_mem s.one] at k
  constructor <;> linarith only [k.1,k.2]

lemma surj {z : X} (hz : z ∈ m.W) : ∃ c a b u, s.x c a b u = z := by
  obtain ⟨c,a,b,i,j,rfl⟩ := C.y_surjective z
  obtain ⟨hi,hj⟩ := s.align hz (u := m.u.b (c • unit5 + C.y a b i j)/2) (by ring)
  refine ⟨c,a,b,m.u.b (c • unit5 + C.y a b i j)/2,?_⟩
  rw [x,← hi,← hj]

lemma g_zero {z : X} (hz : z ∈ m.oddData.V) : m.u.g z=0 := by
  obtain ⟨h₁,h₂⟩ := (m.V_iff_b z).mp hz
  obtain ⟨c,a,b,u,rfl⟩ := s.surj h₂
  rw [s.bu] at h₁
  rw [s.g,show u=0 by linarith only [h₁]]
  simp

lemma diag : m.v.b (C.y 0 0 1 1) ≠ 0 := by
  intro he
  have k : (0:ℝ) • unit5 + C.y 0 0 1 1 ∈ m.W := by
    rw [zero_smul,zero_add]
    exact he
  let u := m.u.b ((0:ℝ) • unit5 + C.y 0 0 1 1)/2
  obtain ⟨p,q⟩ := s.align k (u := u) (by unfold u;ring)
  have e : (s.A+s.B)*u=0 := by linarith only [p,q]
  rw [s.sum,one_mul] at e
  rw [e,mul_zero] at q
  exact one_ne_zero q

end ParOpp
end MaxFive.Twin
end
end

/- ParDupLaw -/
section
noncomputable section
namespace MaxFive

namespace DupAxis.Law

private def rev : Plane →ₗ[ℝ] Plane where
  toFun z := ![-z 0,z 1,z 2]
  map_add' z w := by funext i;fin_cases i <;> simp [add_comm]
  map_smul' r z := by funext i;fin_cases i <;> simp

theorem same_negative {p q c : ℝ} {E : Plane → ℝ} (h : Law p q c E)
    (hs : Shallow E) (hp : p < 0) (hq : q < 0) : p=q := by
  have k : Law (-p) (-q) (-c) (fun z => -E (rev z)) := by
    intro a b u
    change _ = -c*u + psi (-E ![-u,a,b]) u
    simpa only [neg_mul,mul_neg,psi_neg_left,psi_neg_right] using h a b (-u)
  exact neg_injective (k.same_positive (hs.comp rev).neg (neg_pos.mpr hp) (neg_pos.mpr hq))

end DupAxis.Law

namespace Twin.ParDup
open DupAxis
variable {m : Twin} {C : Chart m.oddData} {p q : ℝ}

structure Axis (C : Chart m.oddData) (p q : ℝ) : Prop where
  one : C.α=1
  hu : p*m.oddData.u C.A + q*m.oddData.u C.B = 2
  hv : p*m.oddData.v C.A + q*m.oddData.v C.B = 0

def linear (C : Chart m.oddData) (p q : ℝ) : DupAxis.Plane →ₗ[ℝ] X :=
  C.yLin (LinearMap.proj 1) (LinearMap.proj 2) (p • LinearMap.proj 0) (q • LinearMap.proj 0)

def even (m : Twin) (C : Chart m.oddData) (p q : ℝ) (z : DupAxis.Plane) :=
  m.u.toGate.E (linear C p q z)

def center (m : Twin) (C : Chart m.oddData) (p q : ℝ) :=
  m.shAp.oddForm (C.y 0 0 p q) + 1

lemma linear_apply (C : Chart m.oddData) (p q a b u : ℝ) :
    linear C p q ![u,a,b] = C.y a b (p*u) (q*u) := rfl

lemma even_sh (C : Chart m.oddData) (p q : ℝ) : Shallow (even m C p q) :=
  m.u.toGate.E_shallow.comp (linear C p q)

lemma even_neg (C : Chart m.oddData) (p q : ℝ) (z : DupAxis.Plane) :
    even m C p q (-z) = even m C p q z := by
  rw [even,even,map_neg,Gate.E_even]

namespace Axis

variable (e : Axis C p q) (h : m.ParFace)
include e

lemma mem (a b u : ℝ) : C.y a b (p*u) (q*u) ∈ m.W := by
  apply m.v.b_eq_zero_of_signedB
  change m.oddData.v (C.y a b (p*u) (q*u)) = 0
  rw [C.v_y e.one]
  linear_combination u*e.hv

lemma bv : p*m.v.b C.A + q*m.v.b C.B = 0 := by
  have a : p*m.v.signedB C.A + q*m.v.signedB C.B = 0 := e.hv
  rw [PairGate.signedB_apply,PairGate.signedB_apply] at a
  rcases m.v.sign with s|s <;> rw [s] at a <;> linarith only [a]

lemma ne (hp : p = 0) : q ≠ 0 := by
  intro hq
  have a := e.hu
  rw [hp,hq,zero_mul,zero_mul,zero_add] at a
  norm_num at a

include h

lemma bu (a b u : ℝ) : m.u.b (C.y a b (p*u) (q*u)) = 2*u := by
  have f : m.oddData.u (C.y a b (p*u) (q*u)) = 2*u := by
    rw [C.u_y e.one]
    linear_combination u*e.hu
  change m.u.signedB _ = 2*u at f
  rwa [PairGate.signedB_apply,h.sign,one_mul] at f

lemma half (a b u : ℝ) : m.u.toGate.half (C.y a b (p*u) (q*u)) = u := by
  rw [Gate.half_eq,h.sign,← h.b_on (e.mem a b u),e.bu h]
  ring

lemma odd (a b u : ℝ) :
    peak5 (C.y a b (p*u) (q*u)) - peak5 (-(C.y a b (p*u) (q*u))) =
    m.shAp.oddForm (C.y a b (p*u) (q*u)) + u + psi (even m C p q ![u,a,b]) u := by
  have r := m.u.toGate.val_odd (C.y a b (p*u) (q*u))
  rw [e.half h,Gate.val,Gate.val,h.sign,one_mul,one_mul] at r
  rw [h.peak_on (e.mem a b u),h.peak_on (m.W.neg_mem (e.mem a b u)),
    Shallow.oddForm_apply,even,linear_apply]
  linarith only [r]

lemma law : Law p q (center m C p q) (even m C p q) := by
  intro a b u
  have z := e.odd h a b 0
  rw [C.peak_y,C.peak_neg_y,mul_zero,mul_zero,max_self,min_self,mul_zero,add_zero,
    sub_zero,max_comm (-a) a,sub_self,psi_zero_right,add_zero,add_zero] at z
  have decomp : C.y a b (p*u) (q*u) = C.y a b 0 0 + u • C.y 0 0 p q := by
    rw [← C.y_smul,← C.y_add]
    simp [mul_comm]
  have eq := e.odd h a b u
  rw [C.peak_y,C.peak_neg_y,decomp,map_add,map_smul,smul_eq_mul,← z] at eq
  unfold center
  linarith only [eq]

lemma opposite {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (ep : p = -A) (eq : q = B) :
    Nonempty (ParOpp C) := by
  subst p q
  obtain ⟨hs,hc,hf⟩ := DupStrict.formula ha hb (even_sh C (-A) B)
    (even_neg C (-A) B) (e.law h)
  refine ⟨⟨e.one,A,B,ha,hb,hs,e.mem,e.bu h,?_⟩⟩
  intro a b u
  have f := hf a b u
  rw [even,linear_apply,hc] at f
  rw [Gate.g_eq,e.half h,h.sign,f]
  ring

end Axis
end Twin.ParDup
end MaxFive
end
end


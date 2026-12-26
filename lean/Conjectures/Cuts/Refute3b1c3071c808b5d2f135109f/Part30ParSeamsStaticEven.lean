import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part04SeamCoefficients
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part12EndJoinPairs
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part13TwoSamples
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part23EqualSingleDupRidge
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part24VertRigid
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part25ParInteriorGap
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part26ParDupCases
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part27ParInterior
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part28ZeroLocalShift
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part29ParZeroVertBase

/- ParSeamsStaticEven -/
section
noncomputable section
open Finset
namespace MaxFive.Twin.Field
open ParSlope
variable {m : Twin} {t r B C D E : ℝ} {z x y : X} {F : m.Field m.W} {H : Form X}

lemma tilt_zero (he : tilt m y 0 = tilt m y 1) : m.u.b y = 0 := by
  unfold tilt at he
  linarith only [he]

private lemma rise_mono {u v : ℝ} (h : u ≤ v) : rise 1 u ≤ rise 1 v := by
  rcases lt_or_ge 0 u with e|e
  · rw [rise_min e,rise_min (e.trans_le h)]
    exact min_le_min le_rfl h
  rw [rise_rel (by linarith only [e] : u < 1),rel_of_nonpos e]
  rcases lt_or_ge 0 v with a|a
  · rw [rise_min a]
    exact le_min zero_le_one a.le
  rw [rise_rel (by linarith only [a] : v < 1),rel_of_nonpos a]

private lemma common_losses (k : F.SeamPoint y z B B) (j : F.SeamPoint y x C C)
    (h : m.ParRange 0 t r) (hy : m.v.b y = 1)
    (hp : F.t.loss (-z) y = F.t.loss (-x) y)
    (hn : F.t.loss (-z) (-y) = F.t.loss (-x) (-y)) :
    tilt m y B = tilt m y C := by
  obtain ⟨a,b⟩ := k.tilt_eq h hy
  obtain ⟨c,d⟩ := j.tilt_eq h hy
  have aux {u v u' v' : ℝ} (h₁ : u ≤ v) (h₂ : v' ≤ u')
      (p : tilt m y B = m.v.s * rise 1 u + F.t.loss (-z) (-y))
      (q : tilt m y B = m.v.s * rise 1 u' - F.t.loss (-z) y)
      (e : tilt m y C = m.v.s * rise 1 v + F.t.loss (-x) (-y))
      (f : tilt m y C = m.v.s * rise 1 v' - F.t.loss (-x) y) :
      tilt m y B = tilt m y C := by
    rcases m.v.sign with s|s <;> rw [s] at p q e f <;>
      linarith only [p,q,e,f,hp,hn,rise_mono h₁,rise_mono h₂]
  rcases le_total (F.v.Q z y) (F.v.Q x y) with hq|hq
  · exact aux (by unfold leftSlope; linarith only [hq])
      (by unfold rightSlope; linarith only [hq]) a b c d
  have h₁ := rise_mono (show F.leftSlope r x y ≤ F.leftSlope r z y by
    unfold leftSlope; linarith only [hq])
  have h₂ := rise_mono (show F.rightSlope r z y ≤ F.rightSlope r x y by
    unfold rightSlope; linarith only [hq])
  rcases m.v.sign with s|s <;> rw [s] at a b c d <;>
    linarith only [a,b,c,d,hp,hn,h₁,h₂]

private lemma back_zero (k : F.SeamPoint y z B B) (ht : m.T z = 0) (ht' : m.T (-z) = 0)
    (hp : F.t.loss z y = 0) (hn : F.t.loss z (-y) = 0) :
    (0 ≤ F.t.P y → F.t.loss (-z) y = 0) ∧
    (F.t.P y ≤ 0 → F.t.loss (-z) (-y) = 0) := by
  rw [F.t.loss_at ht] at hp hn
  have h₁ := F.t.d_sum z y
  have h₂ := F.t.d_sum (-z) y
  have h₃ := F.t.d_pair k.first.good.t y
  constructor
  · intro he
    rw [F.t.loss_at ht']
    exact rel_of_nonpos (by linarith only [h₁,h₃,hn,he,le_rel (-F.t.d z (-y))])
  · intro he
    rw [F.t.loss_at ht']
    exact rel_of_nonpos (by linarith only [h₂,h₃,hp,he,le_rel (-F.t.d z y)])

lemma SeamPoint.zero_pair (k : F.SeamPoint y z B B) (j : F.SeamPoint y x C C)
    (h : m.ParRange 0 t r) (hy : m.v.b y = 1)
    (hz : m.T z = 0) (hz' : m.T (-z) = 0)
    (hx : m.T x = 0) (hx' : m.T (-x) = 0) :
    tilt m y B = tilt m y C := by
  obtain ⟨hp,hn⟩ := F.fixed_p0 h k.first.good hy j.first.good k.pos hz j.pos hx
  by_cases he : 0 < F.t.loss z y ∨ 0 < F.t.loss z (-y)
  · have ht := F.t.d_of_loss hz.ge hx.ge hp hn he
    have ht' := F.t.d_reverse_eq k.first.good.t j.first.good.t ht
    obtain ⟨a,b⟩ := F.t.loss_of_d hz' hx' ht'
    exact common_losses k j h hy a b
  push Not at he
  have a := le_antisymm he.1 (F.t.loss_nonneg hz.ge y)
  have b := le_antisymm he.2 (F.t.loss_nonneg hz.ge (-y))
  have c := hp.symm.trans a
  have d := hn.symm.trans b
  have q := ((F.par_report_p (F.par_report0 h k.first.good hy) k.pos).dry a b).2
  have q' := ((F.par_report_p (F.par_report0 h j.first.good hy) j.pos).dry c d).2
  obtain ⟨h₁,h₂⟩ := k.tilt_eq h hy
  obtain ⟨h₃,h₄⟩ := j.tilt_eq h hy
  rcases le_total 0 (F.t.P y) with hu|hu
  · rw [h₂,h₄,(back_zero k hz hz' a b).1 hu,(back_zero j hx hx' c d).1 hu,
      rightSlope,rightSlope,q,q']
  · rw [h₁,h₃,(back_zero k hz hz' a b).2 hu,(back_zero j hx hx' c d).2 hu,
      leftSlope,leftSlope,q,q']

lemma SeamPoint.same_q (k : F.SeamPoint y z B C) (j : F.SeamPoint y x B D)
    (h : m.ParRange 0 t r) (hy : m.v.b y = 1) (hs : m.v.s = -1) :
    F.v.Q z y = F.v.Q x y := by
  have he : peakJet z y + peakJet z (-y) = peakJet x y + peakJet x (-y) := by
    rw [k.up,k.dn,j.up,j.dn]
  obtain ⟨p,n⟩ := F.par_switch_minus h k.first.good hy hs
  obtain ⟨p',n'⟩ := F.par_switch_minus h j.first.good hy hs
  rw [F.bit_minus_sum h.toParBase k.first,F.bit_minus_sum h.toParBase j.first,
    F.n.loss_zero k.pos,F.n.loss_zero k.pos,F.n.loss_zero j.pos,F.n.loss_zero j.pos,
    rel_of_nonneg p.le,rel_of_nonpos n.le,rel_of_nonneg p'.le,rel_of_nonpos n'.le,
    F.par_vminus h.toParBase hy,F.par_vminus h.toParBase hy,hs] at he
  linarith only [he]

private lemma unbalanced (G : F.SeamGrid y H) (h : m.ParRange 0 t r)
    (he : ∀ u ∈ m.W, m.T u = m.T (-u))
    (k : F.SeamPoint y z B B) (j : F.SeamPoint y x C C)
    (hk : m.N (-z) - m.T (-z) = H z)
    (hx : m.N (-x) - m.T (-x) = H x) (hg : GeneralPoint m.W {H} x)
    (ht : 0 < m.T z) (hu : m.T x = 0) : False := by
  have ht' := ht.trans_eq (he z k.first.mem)
  have ha := (k.dry h G.unit ht).2
  have hb := (k.cross h G.unit ht').1
  have hs : m.v.s = -1 := by
    rcases m.v.sign with a|a
    · rw [a] at hb
      linarith only [ha,hb,h.pos]
    exact a
  have ho : H z ≠ 0 := by
    intro e
    have nz : 0 < m.N (-z) := by linarith only [ht',hk,e]
    have hh := ((k.reverse nz).dry h G.unit ht').2
    linarith only [ha,hh,F.v.Q_neg k.first.good.v y]
  have positive {w : X} (hw : w ∈ m.W) (hr : GeneralPoint m.W {H} w)
      (hn : m.N (-w) - m.T (-w) = H w) (hh : m.T w = 0) : 0 < m.N (-w) := by
    refine lt_of_le_of_ne (h.nonneg (m.W.neg_mem hw)).2 ?_
    intro e
    exact ho (hr.regular H (by simp) (by linarith only [hn,e,hh,he w hw]) z k.first.mem)
  have hx' := positive j.first.mem hg hx hu
  have hq := j.same_q (j.reverse hx') h G.unit hs
  have hqx : F.v.Q x y = 0 := by linarith only [hq,F.v.Q_neg j.first.good.v y]
  obtain ⟨w,d,hw,hn⟩ := G.pick {H} j.first.bit.cases k.first.bit.cases
  have hqw := (d.same_q j h G.unit hs).trans hqx
  have hw' : m.T w = 0 := by
    rcases (h.nonneg d.first.mem).1.eq_or_lt with e|e
    · exact e.symm
    linarith only [hqw,(d.dry h G.unit e).2]
  have q := (d.reverse (positive d.first.mem hw hn hw')).same_q k h G.unit hs
  linarith only [ha,hqw,q,F.v.Q_neg d.first.good.v y]

lemma SeamGrid.even_align (G : F.SeamGrid y H) (h : m.ParRange 0 t r)
    (he : ∀ u ∈ m.W, m.T u = m.T (-u)) : m.u.b y = 0 := by
  classical
  obtain ⟨z,k,hz,ez⟩ := G.pick {H} (B:=0) (D:=0) (Or.inl rfl) (Or.inl rfl)
  obtain ⟨x,j,hx,ex⟩ := G.pick {H} (B:=1) (D:=1) (Or.inr rfl) (Or.inr rfl)
  apply tilt_zero
  rcases (h.nonneg k.first.mem).1.eq_or_lt with a|a <;>
    rcases (h.nonneg j.first.mem).1.eq_or_lt with b|b
  · exact k.zero_pair j h G.unit a.symm ((he z k.first.mem).symm.trans a.symm)
      b.symm ((he x j.first.mem).symm.trans b.symm)
  · exact (unbalanced G h he j k ex ez hz b a.symm).elim
  · exact (unbalanced G h he k j ez ex hx a b.symm).elim
  · exact (k.cross h G.unit (a.trans_eq (he z k.first.mem))).2.trans
      (j.cross h G.unit (b.trans_eq (he x j.first.mem))).2.symm

end MaxFive.Twin.Field
end
end

/- ParSeamsStaticHigh -/
section
noncomputable section
namespace MaxFive.Twin.Field

variable {m : Twin} {t r B C D E : ℝ} {z x y w u : X} {F : m.Field m.W}

private lemma ordered {a b c d : ℝ} (he : rel (-b) + rel (-a) = rel (-d) + rel (-c))
    (hp : rel (-b) < rel (-d)) :
    a-b < c-d ∧ a-b-rel (-b) < c-d-rel (-d) := by
  have hd : d ≤ 0 := by
    by_contra! e
    rw [rel_of_nonpos (neg_nonpos.mpr e.le)] at hp
    exact hp.not_ge (rel_nonneg _)
  have ha : a ≤ 0 := by
    by_contra! e
    rw [rel_of_nonpos (neg_nonpos.mpr e.le)] at he
    linarith only [hp,he,rel_nonneg (-c)]
  rw [rel_of_nonneg (neg_nonneg.mpr hd),rel_of_nonneg (neg_nonneg.mpr ha)] at he
  rw [rel_of_nonneg (neg_nonneg.mpr hd)] at hp ⊢
  constructor <;> linarith only [he,hp,le_rel (-b),le_rel (-c)]

private lemma resolve_losses {a b c d : ℝ} (he : rel (-b) + rel (-a) = rel (-d) + rel (-c))
    (h : a-b = c-d ∨ a-b-rel (-b) = c-d-rel (-d)) :
    a-b = c-d ∧ rel (-b) = rel (-d) := by
  rcases lt_trichotomy (rel (-b)) (rel (-d)) with hp|hp|hp
  · obtain ⟨u,v⟩ := ordered he hp
    exact (h.elim u.ne v.ne).elim
  · refine ⟨?_,hp⟩
    rcases h with h|h <;> linarith only [h,hp]
  · obtain ⟨u,v⟩ := ordered he.symm hp
    exact (h.elim u.ne' v.ne').elim

structure High (F : m.Field m.W) (y z : X) (B C : ℝ) : Prop extends
    F.SeamPoint y z B C where
  top : 0 < m.T z
  bottom : m.T (-z) = 0
  zero : m.N (-z) = 0

def drift (F : m.Field m.W) (z y : X) := F.n.d z y - F.t.d z y

lemma High.fixed (k : F.High y z B C) (j : F.High y x D E) (h : m.ParRange 0 t r)
    (hy : m.v.b y = 1) : F.v.Q z y = F.v.Q x y :=
  (k.dry h hy k.top).2.trans (j.dry h hy j.top).2.symm

lemma High.reverse (k : F.High y z B C) (j : F.High y x D E) :
    F.drift z y = F.drift x y ↔ F.drift (-z) y = F.drift (-x) y := by
  have h₁ := F.n.d_pair k.first.good.n y
  have h₂ := F.t.d_pair k.first.good.t y
  have h₃ := F.n.d_pair j.first.good.n y
  have h₄ := F.t.d_pair j.first.good.t y
  unfold drift
  constructor <;> intro e <;> linarith only [e,h₁,h₂,h₃,h₄]

lemma High.back_loss (k : F.High y z B C) (j : F.High y x D E) (h : m.ParRange 0 t r)
    (hy : m.v.b y = 1)
    (he : F.drift (-z) y = F.drift (-x) y ∨
      F.drift (-z) y - F.t.loss (-z) y = F.drift (-x) y - F.t.loss (-x) y) :
    F.drift (-z) y = F.drift (-x) y ∧ F.t.loss (-z) y = F.t.loss (-x) y := by
  have hp := (F.total_diff h k.back j.back hy
    (F.Q_reverse k.first.good j.first.good (k.fixed j h hy))).1
  rw [zero_mul,sub_eq_zero,total,total,F.t.loss_at k.bottom,F.n.loss_at k.zero,
    F.t.loss_at j.bottom,F.n.loss_at j.zero] at hp
  rw [F.t.loss_at k.bottom,F.t.loss_at j.bottom] at he ⊢
  exact resolve_losses hp he

lemma High.front_equal (k : F.High y z m.e C) (j : F.High y x m.e E)
    (h : m.ParRange 0 t r) (hy : m.v.b y = 1) : F.drift z y = F.drift x y := by
  have hh := k.up.trans j.up.symm
  rw [F.bit_plus h.toParBase k.first,F.bit_plus h.toParBase j.first,
    F.t.loss_zero k.top,F.t.loss_zero j.top,ap,ap,h.sign,F.vd_eq (k.fixed j h hy)] at hh
  unfold drift
  linarith only [hh]

lemma High.back_equal (k : F.High y z B m.e) (j : F.High y x D m.e)
    (h : m.ParRange 0 t r) (hy : m.v.b y = 1) : F.drift z y = F.drift x y := by
  have hh := k.neg_up.trans j.neg_up.symm
  rw [F.bit_plus h.toParBase k.back,F.bit_plus h.toParBase j.back,ap,ap,h.sign,
    F.vd_eq (F.Q_reverse k.first.good j.first.good (k.fixed j h hy))] at hh
  apply (k.reverse j).mpr
  exact (k.back_loss j h hy (.inr (by unfold drift; linarith only [hh]))).1

/-- The opposite pairs have equal total drift, so the two off-diagonal
samples determine the drift at the last corner as well. -/
lemma High.compare (k : F.High y z m.e m.e) (j : F.High y x (1-m.e) (1-m.e))
    (a : F.High y w m.e (1-m.e)) (b : F.High y u (1-m.e) m.e)
    (h : m.ParRange 0 t r) (hy : m.v.b y = 1)
    (he : F.drift z y + F.drift x y = F.drift w y + F.drift u y) :
    m.u.b y = 0 := by
  have hd : F.drift z y = F.drift x y := by
    linarith only [k.front_equal a h hy,k.back_equal b h hy,he]
  have hp := (k.back_loss j h hy (.inl ((k.reverse j).mp hd))).2
  have ht := (k.tilt_eq h hy).2
  have ht' := (j.tilt_eq h hy).2
  rw [rightSlope,k.fixed j h hy,hp] at ht
  rw [rightSlope] at ht'
  unfold tilt at ht ht'
  rcases m.he with e|e <;> rw [e] at ht ht' <;> linarith only [ht,ht']

end MaxFive.Twin.Field
end
end

/- ParSeamsStaticPatch -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin
variable {m : Twin} {C : Chart m.oddData} {t r B D : ℝ} {p z y : X}
  {H : Form X} {F : m.Field m.W}

structure Patch (m : Twin) (H : Form X) (y z : X) : Prop where
  pos : 0 < m.N z
  gap : m.N (-z) - m.T (-z) = H z
  up : peakJet z y = 0
  dn : peakJet z (-y) = 0
  rev_up : peakJet (-z) y = 0
  rev_dn : peakJet (-z) (-y) = 0

lemma Patch.point (u : m.Patch H y z) (k : F.AtBit z B) (k' : F.AtBit (-z) D) :
    F.SeamPoint y z B D := ⟨k,k',u.pos,u.up,u.dn,u.rev_up,u.rev_dn⟩

lemma FourBits.grid (e : m.FourBits p) (F : m.Field m.W) (h : m.ParRange 0 t r)
    (hy : m.v.b y = 1) (hp : ∀ᶠ z in 𝓝[↑m.W] p, m.Patch H y z) :
    F.SeamGrid y H := by
  refine ⟨hy,?_⟩
  intro S b d hb hd
  obtain ⟨x,hx,k,k',hg⟩ := e.good F h S hb hd hp
  exact ⟨x,hx.point k k',hg,hx.gap⟩

namespace ParSlice

theorem patch (s : ParSlice C) (h : m.ParRange 0 t r) :
    ∃ (p : X) (H A D : Form X), m.FourBits p ∧
      (∀ᶠ z in 𝓝[↑m.W] p, m.u.g z = A z ∧ m.u.g (-z) = D z) ∧
      ∀ᶠ z in 𝓝[↑m.W] p, m.Patch H (trans C) z := by
  let p := seam C (-1)
  have e : m.FourBits p := s.four h.face (Or.inr rfl)
  obtain ⟨J,hj⟩ := s.front_linear h
  have hu := near_frozen C s.high_fifth
  have hv := near_frozen_neg C (low_fifth C (a:=-1) (Or.inr rfl))
  rcases s.orient_N h (a:=-1) (Or.inr rfl) with hp|hp
  · obtain ⟨L,hl⟩ := (m.shN.sub m.shT).odd
    obtain ⟨A,D,hd⟩ := s.lin_pair h.face (p:=p) (.inl rfl)
    refine ⟨p,J-L,A,D,e,hd,?_⟩
    filter_upwards [hj,hu.filter_mono nhdsWithin_le_nhds,hv.filter_mono nhdsWithin_le_nhds,
      (m.shN.cont.continuousAt.eventually (eventually_gt_nhds hp)).filter_mono
        nhdsWithin_le_nhds] with z hz h₁ h₂ hn
    refine ⟨hn,?_,h₁.1,h₁.2,h₂.1,h₂.2⟩
    rw [LinearMap.sub_apply]
    linarith only [hl z,hz]
  · obtain ⟨A,D,hd⟩ := s.lin_pair h.face (p:=-p) (.inr rfl)
    refine ⟨-p,-J,A,D,e.neg,hd,?_⟩
    have ht : Tendsto (fun z : X => -z) (𝓝[↑m.W] (-p)) (𝓝[↑m.W] p) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (continuous_neg.tendsto (-p)).mono_left
          (nhdsWithin_le_nhds (s := (m.W : Set X)))
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact m.W.neg_mem hz
    filter_upwards [ht.eventually hj,ht.eventually (hu.filter_mono nhdsWithin_le_nhds),
      ht.eventually (hv.filter_mono nhdsWithin_le_nhds),
      (m.shN.cont.continuousAt.eventually (eventually_gt_nhds hp)).filter_mono
        nhdsWithin_le_nhds] with z hz h₁ h₂ hn
    rw [neg_neg] at h₂
    exact ⟨hn,by simpa only [map_neg,LinearMap.neg_apply] using hz,h₂.1,h₂.2,h₁.1,h₁.2⟩

end ParSlice

namespace Field
open ParSlope

def StrongBack (F : m.Field m.W) (y : X) : Prop :=
  ∃ (x : X) (b : ℝ), F.SeamPoint y x b b ∧ 0 < m.T (-x) ∧ 0 < m.N (-x)

private lemma special_case (h : m.ParRange 0 t r) (hy : m.v.b y = 1)
    (hb : F.StrongBack y) : m.v.s = 1 ∧ r = 1 := by
  obtain ⟨x,b,k,ht,hn⟩ := hb
  have hh := (k.cross h hy ht).1
  have he := ((k.reverse hn).dry h hy ht).2
  rw [F.v.Q_neg k.first.good.v] at he
  rcases m.v.sign with hs|hs
  · rw [hs] at hh
    exact ⟨hs,by linarith only [hh,he]⟩
  · rw [hs] at hh
    exfalso
    linarith only [hh,he,h.pos]

private lemma unit_tilt (k : F.SeamPoint y z B B) (h : m.ParRange 0 t r)
    (hy : m.v.b y = 1) (hs : m.v.s = 1) (hr : r = 1) (ht : 0 < m.T z) :
    tilt m y B = m.v.s * (F.v.K y + 1/2) := by
  obtain ⟨hk,hq⟩ := k.dry h hy ht
  obtain ⟨a,b⟩ := k.tilt_eq h hy
  have a' : rise 1 (F.leftSlope r z y) = 0 := by
    have hu : F.leftSlope r z y < 0 := by
      unfold leftSlope
      rw [hs]
      linarith only [hr,hk,hq,h.hi]
    rw [rise_rel (hu.trans zero_lt_one),rel_of_nonpos hu.le]
  have b' : rise 1 (F.rightSlope r z y) = 1 := by
    have hv : 1 < F.rightSlope r z y := by
      unfold rightSlope
      rw [hs]
      linarith only [hr,hk,hq,h.lo]
    rw [rise_min (zero_lt_one.trans hv),min_eq_left hv.le]
  rw [a',hs] at a
  rw [b',hs] at b
  obtain ⟨p,n,_,_⟩ := (F.par_report0 h k.back.good hy).bounds
  rw [total] at p n
  rw [hs]
  linarith only [a,b,hk,hr,p,n,F.par_q_nonneg h.toParBase k.back.good y,
    F.par_q_nonneg h.toParBase k.back.good (-y)]

lemma SeamGrid.fixed_tilt (G : F.SeamGrid y H) (h : m.ParRange 0 t r)
    (ht : ¬∀ w ∈ m.W, m.T w = m.T (-w))
    (hh : (¬∀ w ∈ m.W, H w = 0) ∨ F.StrongBack y) (hb : B = 0 ∨ B = 1) :
    tilt m y B = m.v.s * (F.v.K y + 1/2) := by
  classical
  obtain ⟨L,hL⟩ := m.shT.odd
  obtain ⟨z,k,g,hz⟩ := G.pick {L,H} hb hb
  rcases (h.nonneg k.back.mem).1.eq_or_lt with e|e
  · have a : 0 < m.T z := by
      refine lt_of_le_of_ne (h.nonneg k.first.mem).1 ?_
      intro f
      have he : L z = 0 := by rw [← hL,← f,← e,sub_zero]
      exact ht fun w hw => sub_eq_zero.mp ((hL w).trans (g.regular L (by simp) he w hw))
    rcases hh with hh|hh
    · have n : 0 < m.N (-z) := by
        refine lt_of_le_of_ne (h.nonneg k.back.mem).2 ?_
        intro f
        exact hh (g.regular H (by simp) (by linarith only [e,f,hz]))
      exact ((k.reverse n).cross h G.unit (by rwa [neg_neg])).2
    · obtain ⟨hs,hr⟩ := special_case h G.unit hh
      exact unit_tilt k h G.unit hs hr a
  · exact (k.cross h G.unit e).2

end Field
end MaxFive.Twin
end
end

/- ParSeamsStatic -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin

variable {m : Twin} {t r B C : ℝ} {z x y p : X} {F : m.Field m.W} {H : Form X}

namespace Field

private lemma high_of_top (k : F.SeamPoint y z B C) (h : m.ParRange 0 t r)
    (hy : m.v.b y = 1) (hz : m.Patch H y z) (hh : ∀ w ∈ m.W, H w = 0)
    (ht : 0 < m.T z) : F.High y z B C := by
  have he := hz.gap
  rw [hh z k.first.mem] at he
  rcases (h.nonneg k.back.mem).1.eq_or_lt with e|e
  · exact ⟨k,ht,e.symm,by linarith only [he,e]⟩
  have hn : 0 < m.N (-z) := by linarith only [e,he]
  have u := (k.dry h hy ht).2
  have v := ((k.reverse hn).dry h hy e).2
  linarith only [u,v,F.v.Q_neg k.first.good.v y]

private lemma reflected_align (F : m.Field m.W) (h : m.ParRange 0 t r)
    (hy : m.v.b y = 1) (e : m.FourBits p) (A D : Form X)
    (hd : ∀ᶠ z in 𝓝[↑m.W] p, m.u.g z = A z ∧ m.u.g (-z) = D z)
    (hp : ∀ᶠ z in 𝓝[↑m.W] p, m.Patch H y z)
    (ht : ¬∀ w ∈ m.W, m.T w = m.T (-w))
    (hh : ∀ w ∈ m.W, H w = 0) (hb : ¬F.StrongBack y) : m.u.b y = 0 := by
  classical
  obtain ⟨L,hL⟩ := m.shT.odd
  have diag {u : X} {b : ℝ} (k : F.SeamPoint y u b b)
      (hu : m.Patch H y u) (hg : GeneralPoint m.W {L} u) :
      0 < L u ∧ F.High y u b b := by
    have h₁ : m.T (-u) = 0 := by
      rcases (h.nonneg k.back.mem).1.eq_or_lt with a|a
      · exact a.symm
      exact (hb ⟨u,b,k,a,by linarith only [a,hu.gap,hh u k.first.mem]⟩).elim
    have h₂ : 0 < m.T u := by
      refine lt_of_le_of_ne (h.nonneg k.first.mem).1 ?_
      intro a
      have ha : L u = 0 := by rw [← hL,← a,h₁,sub_zero]
      exact ht fun w hw => sub_eq_zero.mp ((hL w).trans (hg.regular L (by simp) ha w hw))
    exact ⟨by rw [← hL,h₁,sub_zero]; exact h₂,high_of_top k h hy hu hh h₂⟩
  obtain ⟨a,b,choose⟩ := e.reflect F h A D y hd
  obtain ⟨z,hz,x,hx,z₁,z₂,x₁,x₂,gz,gx,sum,n₁,t₁⟩ := choose m.e m.e m.he m.he {L} hp
  obtain ⟨lz,k⟩ := diag (Patch.point hz z₁ z₂) hz gz
  obtain ⟨lx,j⟩ := diag (Patch.point hx x₁ x₂) hx gx
  have lp : 0 < L p := by
    have ls := congrArg L sum
    rw [map_add,map_smul,smul_eq_mul] at ls
    linarith only [ls,lz,lx]
  have hl : ∀ᶠ v in 𝓝[↑m.W] p, 0 < L v :=
    (L.continuous_of_finiteDimensional.continuousAt.eventually
      (eventually_gt_nhds lp)).filter_mono nhdsWithin_le_nhds
  have hd' : 1-m.e = 0 ∨ 1-m.e = 1 := by rcases m.he with v|v <;> simp [v]
  obtain ⟨w,⟨hw,lw⟩,u,⟨hu,lu⟩,w₁,w₂,u₁,u₂,_,_,_,n₂,t₂⟩ :=
    choose m.e (1-m.e) m.he hd' ∅ (hp.and hl)
  rw [sub_sub_cancel] at u₂
  have aw := high_of_top (Patch.point hw w₁ w₂) h hy hw hh
    (by linarith only [lw,hL w,(h.nonneg w₂.mem).1])
  have au := high_of_top (Patch.point hu u₁ u₂) h hy hu hh
    (by linarith only [lu,hL u,(h.nonneg u₂.mem).1])
  apply High.compare k j aw au h hy
  unfold drift
  linarith only [n₁,t₁,n₂,t₂]

theorem patch_align (F : m.Field m.W) (h : m.ParRange 0 t r)
    (hy : m.v.b y = 1) (e : m.FourBits p) (A D : Form X)
    (hd : ∀ᶠ z in 𝓝[↑m.W] p, m.u.g z = A z ∧ m.u.g (-z) = D z)
    (hp : ∀ᶠ z in 𝓝[↑m.W] p, m.Patch H y z) : m.u.b y = 0 := by
  have G := e.grid F h hy hp
  by_cases ht : ∀ w ∈ m.W, m.T w = m.T (-w)
  · exact G.even_align h ht
  by_cases ha : (¬∀ w ∈ m.W, H w = 0) ∨ F.StrongBack y
  · exact tilt_zero ((G.fixed_tilt h ht ha (B:=0) (.inl rfl)).trans
      (G.fixed_tilt h ht ha (B:=1) (.inr rfl)).symm)
  have hh : ∀ w ∈ m.W, H w = 0 := by
    by_contra hn
    exact ha (.inl hn)
  exact reflected_align F h hy e A D hd hp ht hh (fun hb => ha (.inr hb))

end Field

namespace ParSlice

/-- In the static first head the transverse coefficient vanishes even off
the boundary. The remaining coefficient is determined up to orientation. -/
theorem static_align {C : Chart m.oddData} (s : ParSlice C) (h : m.ParRange 0 t r) :
    m.u.b C.Z = 0 ∧ (m.u.b C.D = 4 ∨ m.u.b C.D = -4) := by
  obtain ⟨p,H,A,D,e,hd,hp⟩ := s.patch h
  have hu := (m.field m.W).patch_align h s.trans_b e A D hd hp
  rw [trans,map_smul,smul_eq_mul,mul_eq_zero] at hu
  have hb := hu.resolve_left (inv_ne_zero s.transverse)
  have hv := (s.normal h.face).1
  rw [axis,hb,mul_zero,add_zero] at hv
  refine ⟨hb,?_⟩
  rcases s.orient with ho|ho
  · exact .inl (by rw [hv,ho,mul_one])
  · exact .inr (by rw [hv,ho,mul_neg_one])

end ParSlice
end MaxFive.Twin
end
end

/- ParOffset -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParOpp

variable {m : Twin} {C : Chart m.oddData} {t r : ℝ}
  {F : m.Field m.oddData.V} {x y z w : X} (s : ParOpp C)


def up (F : m.Field m.oddData.V) (z y : X) :=
  if m.v.s=1 then F.v.d z y else F.v.d z y-m.v.delta y

def raw (F : m.Field m.oddData.V) (z y : X) :=
  if m.v.s=1 then F.ap z y else -F.am z y

def loss (F : m.Field m.oddData.V) (z y : X) :=
  if m.v.s=1 then F.t.loss z y else F.n.loss z y

lemma memW (k : F.Good z) : z ∈ m.W := ((m.V_iff_b _).mp k.mem).2

variable (h : m.ParRange 0 t r)

lemma up_jet (k : F.Good z) : Jet m.strongV z (up F z) := by
  unfold strongV up
  by_cases p : m.v.s=1
  · simpa only [p,ite_true] using F.v.jet k.v
  have g : Jet m.v.minus.g z (fun y => F.v.d z y - m.v.delta y) :=
    (F.v.jet k.v).sub (.lin _)
  simpa only [p,ite_false] using g

lemma raw_jet (k : F.Good z) : Jet m.strongA z (raw F z) := by
  unfold strongA raw
  by_cases p : m.v.s=1
  · simpa only [p,ite_true] using F.ap_jet k
  simpa only [p,ite_false] using (F.am_jet k).neg

lemma loss_jet (k : F.Good z) : Jet (fun x => rel (m.strongZ x)) z (loss F z) := by
  unfold strongZ loss
  by_cases p : m.v.s=1
  · simpa only [p,ite_true] using F.t.loss_jet k.t
  simpa only [p,ite_false] using F.n.loss_jet k.n

include h

lemma up_change (k : F.Good z) (y : X) :
    F.total z y = rel (up F z y) - rel (up F z y-r*m.v.b y) - t*m.v.b y := by
  have j := (F.t.loss_jet k.t).add (F.n.loss_jet k.n)
  change Jet (fun x => m.p x + m.q x) z (F.total z) at j
  rw [funext h.static_balance] at j
  have e := up_jet k
  have u : Jet m.weakV z (fun y => up F z y-r*m.v.b y) := by
    rw [funext h.weakV_eq]
    exact e.sub ((Jet.lin m.v.b).mul r)
  exact congrFun (j.unique (((e.rel_of_zero (h.strongV_zero (memW k))).sub
    (u.rel_of_zero (h.weakV_zero (memW k)))).sub ((Jet.lin m.v.b).mul t))) y

lemma strong (k : F.Good z) (y : X) (s : ParOpp C) :
    m.v.s*(peakJet z y-rel (F.u.d z y)) =
     raw F z y + rel (up F z y) - loss F z y := by
  have j := ((Jet.peak5 z).sub ((F.u.jet k.u).rel_of_zero (s.g_zero k.mem))).mul m.v.s
  rw [funext h.strong_eq] at j
  exact congrFun (j.unique (((raw_jet k).add
    ((up_jet k).rel_of_zero (h.strongV_zero (memW k)))).sub (loss_jet k))) y

omit h in
lemma up_pair (k : F.Good z) (l : F.Good w) (y : X) :
    up F z y + up F (-z) y = up F w y + up F (-w) y := by
  by_cases p : m.v.s=1 <;> simp only [up,p,ite_true,ite_false] <;>
    linarith only [F.v.d_pair k.v y,F.v.d_pair l.v y]

omit h in
lemma raw_pair (k : F.Good z) (l : F.Good w) (y : X) :
    raw F z y + raw F (-z) y = raw F w y + raw F (-w) y := by
  by_cases p : m.v.s=1
  · simp only [raw,p,ite_true]
    have d := F.am_ap_cross k.neg y
    have f := F.am_ap_cross l.neg y
    rw [neg_neg] at d f
    linarith only [F.am_indep k l (-y),F.am_ap_cross k y,F.am_ap_cross l y,d,f]
  simp only [raw,p,ite_false]
  linarith only [F.am_indep k l y]

lemma up_norm (hy : m.v.b y = 1) (F : m.Field m.oddData.V) (z : X) :
    up F z y = 1/2+r/2+F.v.K y+F.v.Q z y ∧
    up F z (-y) = -1/2-r/2+F.v.K y-F.v.Q z y := by
  have e := m.v.b_apply y
  change m.v.b y = m.v.g y - (m.v.g (-y) - m.v.delta (-y)) at e
  rw [map_neg,h.delta_v,hy,mul_one] at e
  have d : F.v.P y = (1 + m.v.s*r)/2 := by linarith only [e,F.v.core.odd y]
  rw [up,up,F.v.d_neg,Profile.d,d,map_neg,h.delta_v,hy,mul_one]
  rcases m.v.sign with p|p <;> simp only [p,ite_true,show (-1:ℝ)≠1 by norm_num,ite_false] <;>
    constructor <;> ring

lemma total_nn (k : F.Good z) (y : X) : 0 ≤ F.total z y := by
  exact add_nonneg (F.t.loss_nonneg (h.nonneg (memW k)).1 _)
    (F.n.loss_nonneg (h.nonneg (memW k)).2 _)

open ParSlope
lemma report (k : F.Good z) (hy : m.v.b y = 1) :
    Report r t (F.v.K y) (F.v.Q z y) (F.total z y) (F.total z (-y)) := by
  have a := up_change h k y
  have b := up_change h k (-y)
  rw [hy,mul_one,mul_one] at a
  rw [map_neg,hy,mul_neg_one,mul_neg_one,sub_neg_eq_add,sub_neg_eq_add] at b
  have l : 0 < rise r (up F z y) := by
    rw [rise];linarith only [total_nn h k y,a,h.lo]
  have d : rise r (up F z (-y)+r) < r := by
    rw [rise,add_sub_cancel_right]
    linarith only [total_nn h k (-y),b,h.hi]
  have u := rise_min (r:=r) (rise_pos l)
  have v := rise_rel (rise_lt h.pos d)
  rw [rise] at u
  rw [rise,add_sub_cancel_right] at v
  refine ⟨h.lo,h.hi,total_nn h k _,total_nn h k _,?_,?_⟩
  · rw [a,u,(up_norm h hy F z).1]
  · have e : 1/2-r/2-F.v.K y+F.v.Q z y = -(up F z (-y)+r) := by
      rw [(up_norm h hy F z).2];ring
    rw [e,min_zero_rel,neg_neg]
    linarith only [v,b]

lemma up_sign (k : F.Good z) (hy : m.v.b y=1) :
    0 < up F z y ∧ up F z (-y) < 0 := by
  have d := (report h k hy).strict
  rw [(up_norm h hy F z).1,(up_norm h hy F z).2]
  exact ⟨d.1,by linarith only [d.2]⟩


end MaxFive.Twin.ParOpp
end

noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParOpp

variable {m : Twin} {C : Chart m.oddData} {t r : ℝ}
  {F : m.Field m.oddData.V} {x y z w : X} (s : ParOpp C)


def center (C : Chart m.oddData) (a b : ℝ) := C.x 0 0 a b 0
def dist (a b : ℝ) := max |a| |b|

def Band (z y : X) (c : ℝ) :=
  peakJet z y + peakJet (-z) y = c ∧ peakJet z (-y) + peakJet (-z) (-y) = -c

lemma Band.neg {c : ℝ} (h : Band z y c) : Band (-z) y c := by
  rw [Band,neg_neg,add_comm,add_comm (peakJet (-z) (-y))]
  exact h

def jump (C : Chart m.oddData) := 2*(m.v.b (C.y 0 0 1 1))⁻¹

lemma center_mem (C : Chart m.oddData) (a b : ℝ) : center C a b ∈ m.oddData.V :=
  C.x_kernel _ _ _

lemma center_lin (C : Chart m.oddData) (f : Form X) (a b : ℝ) :
    f (center C a b) = a*f C.S + b*f C.T := by
  simp [center,C.x_expand]

lemma center_neg (C : Chart m.oddData) (a b : ℝ) :
    -center C a b = center C (-a) (-b) := by rw [center,center,C.x_neg,neg_zero]

lemma center_peak (C : Chart m.oddData) (a b : ℝ) :
    peak5 (center C a b) = dist a b ∧ peak5 (-center C a b) = dist a b :=
  Regular.absolute_peak C rfl

lemma coord_peak (C : Chart m.oddData) (c a b : ℝ) (h : |b| < a) :
    peakJet (C.y a b 0 0) (c • C.y 0 0 1 1) = 2*c := by
  have e : C.y a b 0 0 (C.π 0) = C.y a b 0 0 (C.π 4) := by rw [C.y0,C.y4]
  have g (i : Fin 5) (h0 : i ≠ C.π 0) (h4 : i ≠ C.π 4) :
      C.y a b 0 0 i < C.y a b 0 0 (C.π 0) := by
    obtain ⟨j,rfl⟩ := C.π.surjective i
    fin_cases j <;> simp [Chart.y,Chart.raw] at h0 h4 ⊢ <;>
      linarith only [h,le_abs_self b,neg_le_abs b]
  simp only [peakJet_two e g,Pi.smul_apply,C.y0,C.y4,max_self,smul_eq_mul]
  ring

lemma coord_flat (C : Chart m.oddData) (c a b : ℝ) (h : a < |b|) :
    peakJet (C.y a b 0 0) (c • C.y 0 0 1 1) = 0 := by
  obtain ⟨i,hi,ei⟩ := peakJet_at (C.y a b 0 0) (c • C.y 0 0 1 1)
  have e : a < peak5 (C.y a b 0 0) := by
    rw [C.peak_y]
    exact h.trans_le (le_max_right _ _)
  have k : a < C.y a b 0 0 i := e.trans_eq hi.symm
  rw [ei,Pi.smul_apply]
  obtain ⟨j,rfl⟩ := C.π.surjective i
  fin_cases j <;> simp [Chart.y,Chart.raw] at k ⊢

include s

lemma jump_ne : jump C ≠ 0 := mul_ne_zero (by norm_num) (inv_ne_zero s.diag)

lemma band_left {a b : ℝ} (ha : |b|<a) : Band (center C a b) (normal C) (jump C) := by
  have hb : -a < |-b| := by rw [abs_neg];linarith only [ha,abs_nonneg b]
  rw [Band,center_neg,center,center,← C.y_center s.one,← C.y_center s.one,
    normal,← neg_smul,coord_peak _ _ _ _ ha,coord_flat _ _ _ _ hb,
    coord_peak _ _ _ _ ha,coord_flat _ _ _ _ hb,jump]
  constructor <;> ring

lemma band_right {a b : ℝ} (ha : |a| < |b|) : Band (center C a b) (normal C) 0 := by
  have h : a < |b| := (le_abs_self _).trans_lt ha
  have hb : -a < |-b| := by rw [abs_neg];exact (neg_le_abs _).trans_lt ha
  rw [Band,center_neg,center,center,← C.y_center s.one,← C.y_center s.one,
    normal,← neg_smul,coord_flat _ _ _ _ h,coord_flat _ _ _ _ hb,
    coord_flat _ _ _ _ h,coord_flat _ _ _ _ hb]
  norm_num

lemma bands {e b : ℝ} (hb : |b|=1) (he : 0<e) (hl : e<1) :
    Band (center C (1+e) b) (normal C) (jump C) ∧ Band (center C (1-e) b) (normal C) 0 := by
  refine ⟨s.band_left ?_,s.band_right ?_⟩
  · linarith only [hb,he]
  · rw [abs_of_pos (sub_pos.mpr hl)];linarith only [hb,he]


end MaxFive.Twin.ParOpp
end

noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParOpp

variable {m : Twin} {C : Chart m.oddData} {t r : ℝ}
  {F : m.Field m.oddData.V} {x y z w : X} (s : ParOpp C)


def Near (C : Chart m.oddData) (F : m.Field m.oddData.V) :=
  ∀ a b : ℝ, b ≠ 0 → ∀ᶠ e : ℝ in 𝓝[≠] 0, F.Good (C.x 0 0 (a+e) b 0)

lemma Near.pair (g : Near C F) {b : ℝ} (hb : |b|=1) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, F.Good (C.x 0 0 (1+e) b 0) ∧
      F.Good (C.x 0 0 (1-e) b 0) ∧ 0 < e ∧ e < 1 := by
  have f := g 1 b (by intro he;rw [he,abs_zero] at hb;exact zero_ne_one hb)
  have h : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have p : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := eventually_mem_nhdsWithin
  have n : Tendsto (fun e : ℝ => -e) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.neg,p.mono fun _ k => (neg_lt_zero.mpr k).ne⟩
  exact (f.filter_mono (nhdsGT_le_nhdsNE _)).and
    ((n.eventually f).and (p.and (h.eventually (gt_mem_nhds zero_lt_one))))

lemma jet_on {f : X → ℝ} {D : X → ℝ} (k : Jet f z D) (hz : z ∈ m.W)
    (hy : y ∈ m.W) (hf : ∀ w ∈ m.W, 0 ≤ f w) (e : f z=0) : 0 ≤ D y := by
  have p : ∀ᶠ a : ℝ in 𝓝[>] 0, 0<a := eventually_mem_nhdsWithin
  obtain ⟨a,ha,g⟩ := (p.and (k y)).exists
  have r := hf _ (m.W.add_mem hz (m.W.smul_mem a hy))
  rw [g,e,zero_add] at r
  exact nonneg_of_mul_nonneg_right r ha

lemma jet_zero_w {f : X → ℝ} {D : X → ℝ} (k : Jet f z D) (hz : z ∈ m.W)
    (hy : y ∈ m.W) (hf : ∀ w ∈ m.W, f w = 0) : D y=0 := by
  have p : ∀ᶠ a : ℝ in 𝓝[>] 0, 0<a := eventually_mem_nhdsWithin
  obtain ⟨a,ha,g⟩ := (p.and (k y)).exists
  rw [hf _ (m.W.add_mem hz (m.W.smul_mem a hy)),hf _ hz,zero_add] at g
  exact (mul_eq_zero.mp g.symm).resolve_left ha.ne'

lemma cap_transfer {K : X → ℝ} (k : Shallow K) {d : X} (hd : d ∈ m.W)
    (hy : m.v.b y=1) (h : ∀ w, m.v.b w=1 → K w < 0) : K d ≤ 0 := by
  by_contra! bad
  have f : Continuous (fun a : ℝ => K (d+a • y)) :=
    k.cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  have g : ∀ᶠ a : ℝ in 𝓝 0, 0 < K (d+a • y) :=
    f.continuousAt.eventually_const_lt (by simpa using bad)
  have p : ∀ᶠ a : ℝ in 𝓝[>] 0, 0<a := eventually_mem_nhdsWithin
  obtain ⟨a,ha,b⟩ := (p.and (g.filter_mono nhdsWithin_le_nhds)).exists
  have e := h (a⁻¹ • (d+a • y)) (by
    rw [map_smul,map_add,LinearMap.mem_ker.mp hd,zero_add,map_smul,hy,smul_eq_mul,
      smul_eq_mul,mul_one,inv_mul_cancel₀ ha.ne'])
  rw [k.hom (inv_pos.mpr ha).le] at e
  exact (mul_pos (inv_pos.mpr ha) b).not_ge e.le

include s

lemma base_change (h : m.ParRange 0 t r) {a : ℝ} (ha : |a| < 1)
    (k : F.Good (s.x 0 a 1 0)) :
    F.ap (s.x 0 a 1 0) s.d + F.ap (s.x 0 a 1 0) (-s.d) = -2*s.A := by
  have p : ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e := eventually_mem_nhdsWithin
  have d : Continuous (fun e : ℝ => |a-2*s.A*e|) := by fun_prop
  have n : Continuous (fun e : ℝ => |a-2*s.A*(-e)|) := by fun_prop
  have d' : ∀ᶠ e : ℝ in 𝓝 0, |a-2*s.A*e| < 1 :=
    d.continuousAt.eventually_lt_const (by simpa using ha)
  have n' : ∀ᶠ e : ℝ in 𝓝 0, |a-2*s.A*(-e)| < 1 :=
    n.continuousAt.eventually_lt_const (by simpa using ha)
  obtain ⟨e,he,⟨l,j⟩,u,v⟩ := (p.and (((d'.and n').filter_mono nhdsWithin_le_nhds).and
    ((F.ap_jet k s.d).and (F.ap_jet k (-s.d))))).exists
  rw [s.x_ray,s.ap h.face,s.ap h.face,abs_one,max_eq_right l.le,
    mul_zero,sub_zero,max_eq_right ha.le,rel_of_nonneg he.le,rel_of_nonneg le_rfl] at u
  rw [s.x_back,s.ap h.face,s.ap h.face,abs_one,max_eq_right j.le,
    mul_zero,sub_zero,max_eq_right ha.le,rel_of_nonpos (neg_nonpos.mpr he.le),
    rel_of_nonneg le_rfl] at v
  apply mul_left_cancel₀ he.ne'
  linarith only [u,v]

lemma shift_gap (h : m.ParRange 0 t r) (he : m.e=0) (g : Near C F) :
    F.n.K s.d - F.t.K s.d = -s.A := by
  obtain ⟨e,_,k,hp,hm⟩ := (g.pair abs_one).exists
  have a : |1-e|<1 := by rw [abs_of_pos (sub_pos.mpr hm)];linarith only [hp]
  have b : s.x 0 (1-e) 1 0 = C.x 0 0 (1-e) 1 0 := by
    rw [s.x_zero,mul_zero,mul_zero,C.y_center s.one]
  rw [← b] at k
  have d := s.base_change h a k
  have z := ((m.V_iff_b _).mp k.mem).2
  have e₁ := jet_zero_w (F.v.jet k.v) z s.d_mem h.zero
  have e₂ := jet_zero_w (F.v.jet k.v) z (m.W.neg_mem s.d_mem) h.zero
  simp only [Field.ap,he,zero_mul,e₁,e₂,mul_zero,map_neg] at d
  linarith only [d,F.n.d_sum (s.x 0 (1-e) 1 0) s.d,F.t.d_sum (s.x 0 (1-e) 1 0) s.d]

lemma shift_strict (h : m.ParRange 0 t r) (he : m.e=0) (g : Near C F) (hy : m.v.b y=1)
    (a : ∀ x, m.v.b x=1 → F.t.K x < 0) (k : F.Good z) : 0 < m.N z := by
  have b := cap_transfer F.t.core.shallow s.d_mem hy a
  have w := ((m.V_iff_b _).mp k.mem).2
  rcases (h.nonneg w).2.eq_or_lt with l|l
  · have hn : ∀ v ∈ m.W, 0 ≤ m.N v := fun v hv => (h.nonneg hv).2
    have p := jet_on (F.n.jet k.n) w s.d_mem hn l.symm
    have n := jet_on (F.n.jet k.n) w (m.W.neg_mem s.d_mem) hn l.symm
    linarith only [p,n,F.n.d_sum z s.d,s.shift_gap h he g,b,s.posA]
  exact l


end MaxFive.Twin.ParOpp
end

noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParOpp

variable {m : Twin} {C : Chart m.oddData} {t r : ℝ}
  {F : m.Field m.oddData.V} {x y z w : X} (s : ParOpp C)


def TEven (C : Chart m.oddData) :=
  ∀ a b : ℝ, m.T (center C a b) = m.T (-center C a b)

lemma odd_corner (e : ¬TEven C) :
    ∃ b : ℝ, |b|=1 ∧ m.shT.oddForm (center C 1 b) ≠ 0 := by
  by_contra! f
  have a := f 1 abs_one
  have b := f (-1) (by norm_num)
  rw [center_lin] at a b
  apply e
  intro u v
  apply sub_eq_zero.mp
  rw [← m.shT.oddForm_apply,center_lin,
    show m.shT.oddForm C.S=0 by linarith only [a,b],
    show m.shT.oddForm C.T=0 by linarith only [a,b]]
  ring

lemma odd_sides {b : ℝ} (p : m.shT.oddForm (center C 1 b) ≠ 0) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, m.T (center C (1+e) b) ≠ m.T (-center C (1+e) b) ∧
      m.T (center C (1-e) b) ≠ m.T (-center C (1-e) b) := by
  have f : Continuous (fun e : ℝ => m.shT.oddForm (center C (1+e) b)) := by
    simp_rw [center_lin]
    fun_prop
  have g : Continuous (fun e : ℝ => m.shT.oddForm (center C (1-e) b)) := by
    simp_rw [center_lin]
    fun_prop
  have l : ∀ᶠ e : ℝ in 𝓝 0, m.shT.oddForm (center C (1+e) b) ≠ 0 :=
    f.continuousAt.eventually_ne (by simpa using p)
  have n : ∀ᶠ e : ℝ in 𝓝 0, m.shT.oddForm (center C (1-e) b) ≠ 0 :=
    g.continuousAt.eventually_ne (by simpa using p)
  filter_upwards [(l.and n).filter_mono nhdsWithin_le_nhds] with e h
  simpa only [m.shT.oddForm_apply,sub_ne_zero] using h

lemma broad {b : ℝ} (hb : |b|=1) (p : 1 < |m.α (center C 1 b)|) :
    ∀ᶠ e : ℝ in 𝓝[>] 0,
      dist (1+e) b < |m.α (center C (1+e) b)| ∧
      dist (1-e) b < |m.α (center C (1-e) b)| := by
  have f : Continuous (fun e : ℝ => |m.α (center C (1+e) b)| - dist (1+e) b) := by
    simp_rw [center_lin,dist]
    fun_prop
  have g : Continuous (fun e : ℝ => |m.α (center C (1-e) b)| - dist (1-e) b) := by
    simp_rw [center_lin,dist]
    fun_prop
  have l : ∀ᶠ e : ℝ in 𝓝 0, 0 < |m.α (center C (1+e) b)| - dist (1+e) b :=
    f.continuousAt.eventually_const_lt (by simpa [dist,hb] using p)
  have n : ∀ᶠ e : ℝ in 𝓝 0, 0 < |m.α (center C (1-e) b)| - dist (1-e) b :=
    g.continuousAt.eventually_const_lt (by simpa [dist,hb] using p)
  filter_upwards [(l.and n).filter_mono nhdsWithin_le_nhds] with e h
  exact ⟨sub_pos.mp h.1,sub_pos.mp h.2⟩

lemma narrow (e : ∀ b : ℝ, |b|=1 → |m.α (center C 1 b)| ≤ 1) :
    |m.α C.S| + |m.α C.T| ≤ 1 := by
  have a := e 1 abs_one
  have b := e (-1) (by norm_num)
  rw [center_lin,one_mul,one_mul] at a
  rw [center_lin,one_mul,neg_one_mul,← sub_eq_add_neg] at b
  exact Regular.diamond a b

lemma in_box (e : |m.α C.S| + |m.α C.T| ≤ 1) (a b : ℝ) :
    |m.α (center C a b)| ≤ dist a b := by
  rw [center_lin]
  exact Regular.est e (le_max_left _ _) (le_max_right _ _)

lemma strict_box (p : |m.α C.S| + |m.α C.T| ≤ 1) {e : ℝ} (he : 0<e) (hl : e<1) :
    |m.α (center C (1+e) 1)| < dist (1+e) 1 ∨
    |m.α (center C (1-e) 1)| < dist (1-e) 1 := by
  rw [center_lin,center_lin,dist,dist]
  rcases Regular.strict_est p (Or.inl (rfl : (1:ℝ)=1)) he hl with a|b
  · exact .inl (a.trans_le ((le_abs_self _).trans (le_max_left _ _)))
  exact .inr (b.trans_le ((le_abs_self _).trans (le_max_right _ _)))

lemma kernel_spot (C : Chart m.oddData) :
    ∃ a b : ℝ, 0 < dist a b ∧ m.shN.oddForm (center C a b) = 0 := by
  by_cases h : m.shN.oddForm C.S = 0
  · exact ⟨1,0,by norm_num [dist],by rw [center_lin,h];ring⟩
  refine ⟨m.shN.oddForm C.T,-m.shN.oddForm C.S,
    lt_of_lt_of_le (abs_pos.mpr (neg_ne_zero.mpr h)) (le_max_right _ _),?_⟩
  rw [center_lin]
  ring

variable (h : m.ParRange 0 t r)
include s h

lemma value (z : X) (hz : z ∈ m.oddData.V) :
    m.N z = m.T z + peak5 z - m.α z := by
  have b := ((m.V_iff_b _).mp hz).2
  have k := h.peak_on b
  rw [Ap,s.g_zero hz,h.zero z b,rel,max_self] at k
  linarith only [k]

lemma pair_value (a b : ℝ) :
    m.N (center C a b) = m.T (center C a b)+dist a b - m.α (center C a b) ∧
    m.N (-center C a b) = m.T (-center C a b)+dist a b + m.α (center C a b) := by
  obtain ⟨p,q⟩ := center_peak C a b
  have z := center_mem C a b
  rw [s.value h _ z,s.value h _ (m.oddData.V.neg_mem z),p,q,map_neg,sub_neg_eq_add]
  exact ⟨rfl,rfl⟩

lemma pick_strong (F : m.Field m.oddData.V) (e : ¬TEven C) :
    ∃ z : X, F.Good z ∧ 0 < m.T z ∧ 0 < m.N z ∧ 0 < m.N (-z) := by
  obtain ⟨a,b,pos,odd⟩ := kernel_spot C
  have z := center_mem C a b
  obtain ⟨l,n⟩ := s.pair_value h a b
  have u := (h.nonneg ((m.V_iff_b _).mp z).2).1
  have v := (h.nonneg ((m.V_iff_b _).mp (m.oddData.V.neg_mem z)).2).1
  rw [m.shN.oddForm_apply] at odd
  have p : 0 < m.N (center C a b) := by linarith only [pos,odd,l,n,u,v]
  have q : 0 < m.N (-center C a b) := by linarith only [odd,p]
  have w : {x : X | 0 < m.N x ∧ 0 < m.N (-x)} ∈ 𝓝[↑m.oddData.V] (center C a b) := by
    exact ((m.shN.cont.continuousAt.eventually_const_lt p).and
      (((m.shN.cont.comp continuous_neg).continuousAt (x := center C a b)).eventually_const_lt q)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨x,⟨p',q'⟩,k,j⟩ := F.exists_good {m.shT.oddForm} z w
  have te : m.T x ≠ m.T (-x) := by
    intro he
    apply e
    intro c d
    apply sub_eq_zero.mp
    rw [← m.shT.oddForm_apply]
    exact j.regular _ (Finset.mem_singleton_self _) (by rw [m.shT.oddForm_apply,he,sub_self])
      _ (center_mem C c d)
  rcases lt_or_gt_of_ne te with f|f
  · refine ⟨-x,k.neg,((h.nonneg ((m.V_iff_b _).mp k.mem).2).1.trans_lt f),q',?_⟩
    rw [neg_neg];exact p'
  exact ⟨x,k,((h.nonneg ((m.V_iff_b _).mp k.neg.mem).2).1.trans_lt f),p',q'⟩


end MaxFive.Twin.ParOpp
end

noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParOpp

variable {m : Twin} {C : Chart m.oddData} {t r : ℝ}
  {F : m.Field m.oddData.V} {x y z w : X} (s : ParOpp C)


variable (h : m.ParRange 0 t r)
include h

lemma up_same (k : F.Good z) (l : F.Good w) (hy : m.v.b y=1) :
    (rel (up F z y) + rel (up F (-z) y) = rel (up F w y) + rel (up F (-w) y)) ∧
    (rel (up F z (-y)) + rel (up F (-z) (-y)) = rel (up F w (-y)) + rel (up F (-w) (-y))) := by
  constructor
  · rw [rel_of_nonneg (up_sign h k hy).1.le,rel_of_nonneg (up_sign h k.neg hy).1.le,
      rel_of_nonneg (up_sign h l hy).1.le,rel_of_nonneg (up_sign h l.neg hy).1.le]
    exact up_pair k l y
  rw [rel_of_nonpos (up_sign h k hy).2.le,rel_of_nonpos (up_sign h k.neg hy).2.le,
    rel_of_nonpos (up_sign h l hy).2.le,rel_of_nonpos (up_sign h l.neg hy).2.le]

include s

lemma align_pair (k : F.Good z) (l : F.Good w) (y : X)
    (a : rel (up F z y)+rel (up F (-z) y) = rel (up F w y)+rel (up F (-w) y))
    (b : loss F z y+loss F (-z) y = loss F w y+loss F (-w) y) :
    peakJet z y + peakJet (-z) y - (peakJet w y + peakJet (-w) y) =
    gates m.u F.u z y - gates m.u F.u w y := by
  have d := m.u.w_zero y (by rw [h.u_static];rfl)
  simp only [gates,d,sub_zero]
  apply mul_left_cancel₀ (show m.v.s ≠ 0 by rcases m.v.sign with e|e <;> simp [e])
  linear_combination strong h k y s + strong h k.neg y s - strong h l y s -
    strong h l.neg y s + raw_pair k l y + a - b

theorem loss_compare (k : F.Good z) (l : F.Good w) (hy : m.v.b y=1)
    {a b : ℝ} (p : Band z y a) (q : Band w y b)
    (u : loss F z y+loss F (-z) y = loss F w y+loss F (-w) y)
    (v : loss F z (-y)+loss F (-z) (-y) = loss F w (-y)+loss F (-w) (-y)) : a=b := by
  obtain ⟨f,g⟩ := up_same h k l hy
  have i := s.align_pair h k l _ f u
  have j := s.align_pair h k l _ g v
  rw [p.1,q.1] at i
  rw [p.2,q.2] at j
  rcases le_total |F.u.Q z y| |F.u.Q w y| with e|e
  · have d : |F.u.Q z (-y)| ≤ |F.u.Q w (-y)| := by rwa [map_neg,map_neg,abs_neg,abs_neg]
    linarith only [i,j,gates_mono k.u l.u e,gates_mono k.u l.u d]
  have d : |F.u.Q w (-y)| ≤ |F.u.Q z (-y)| := by rwa [map_neg,map_neg,abs_neg,abs_neg]
  linarith only [i,j,gates_mono l.u k.u e,gates_mono l.u k.u d]


end MaxFive.Twin.ParOpp
end

noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParOpp

variable {m : Twin} {C : Chart m.oddData} {t r : ℝ}
  {F : m.Field m.oddData.V} {x y z w : X} (s : ParOpp C)


def Warm (m : Twin) (z : X) := 0 < m.T z ∧ 0 < m.N z
def Front (m : Twin) (z : X) := Warm m z ∧ 0 < m.N (-z)
def Back (m : Twin) (z : X) := Warm m z ∧ 0 < m.T (-z)
def Quiet (m : Twin) (z : X) := m.T z=0 ∧ m.T (-z)=0 ∧ 0 < m.N z
def BothQuiet (m : Twin) (z : X) := Quiet m z ∧ 0 < m.N (-z)
def Same (F : m.Field m.oddData.V) (z w y : X) :=
  loss F z y+loss F (-z) y = loss F w y+loss F (-w) y ∧
  loss F z (-y)+loss F (-z) (-y) = loss F w (-y)+loss F (-w) (-y)

lemma Warm.clear (e : Warm m z) (F : m.Field m.oddData.V) (y : X) :
    F.total z y = 0 ∧ loss F z y=0 := by
  simp [Field.total,loss,F.t.loss_zero e.1,F.n.loss_zero e.2]

lemma BothQuiet.rev (a : BothQuiet m z) : Quiet m (-z) :=
  ⟨a.1.2.1,by rw [neg_neg];exact a.1.1,a.2⟩

variable (h : m.ParRange 0 t r)
include h

lemma warm_Q (k : F.Good z) (hy : m.v.b y=1) (e : Warm m z) :
    F.v.Q z y = -1/2 := ((report h k hy).dry (e.clear F y).1 (e.clear F (-y)).1).2

lemma warm_rise (k : F.Good z) (hy : m.v.b y=1) (e : Warm m z) :
    0 < F.total (-z) y ∧ 0 < F.total (-z) (-y) := by
  apply (report h k hy).larger (report h k.neg hy)
  rw [F.v.Q_neg k.v,warm_Q h k hy e]
  norm_num

lemma no_warm (k : F.Good z) (hy : m.v.b y=1) (e : Warm m z) (f : Warm m (-z)) :
    False := ((warm_rise h k hy e).1.ne' (f.clear F y).1)

lemma front_neg (k : F.Good z) (e : Front m z) (y : X) (hy : m.v.b y=1) :
    F.t.K y < 0 := by
  obtain ⟨p,n⟩ := warm_rise h k hy e.1
  simp only [Field.total,F.n.loss_zero e.2,add_zero] at p n
  linarith only [p,n,F.t.loss_pair_eq (h.nonneg (memW k.neg)).1 p n]

lemma warm_equal (k : F.Good z) (l : F.Good w) (hy : m.v.b y=1)
    (e : Warm m z) (f : Warm m w) :
    F.total (-z) y = F.total (-w) y ∧ F.total (-z) (-y) = F.total (-w) (-y) := by
  have g : F.v.Q (-z) y = F.v.Q (-w) y := by
    rw [F.v.Q_neg k.v,F.v.Q_neg l.v,warm_Q h k hy e,warm_Q h l hy f]
  rw [(report h k.neg hy).up,(report h k.neg hy).dn,
    (report h l.neg hy).up,(report h l.neg hy).dn,g]
  exact ⟨rfl,rfl⟩

lemma front_same (k : F.Good z) (l : F.Good w) (hy : m.v.b y=1)
    (e : Front m z) (f : Front m w) : Same F z w y := by
  have a := warm_equal h k l hy e.1 f.1
  simp only [Field.total,F.n.loss_zero e.2,F.n.loss_zero f.2,add_zero] at a
  rw [Same,(e.1.clear F y).2,(e.1.clear F (-y)).2,(f.1.clear F y).2,
    (f.1.clear F (-y)).2]
  by_cases p : m.v.s=1
  · simpa only [loss,p,ite_true,zero_add] using a
  simp [loss,p,F.n.loss_zero e.2,F.n.loss_zero f.2]

lemma back_same (k : F.Good z) (l : F.Good w) (hy : m.v.b y=1)
    (e : Back m z) (f : Back m w) : Same F z w y := by
  have a := warm_equal h k l hy e.1 f.1
  simp only [Field.total,F.t.loss_zero e.2,F.t.loss_zero f.2,zero_add] at a
  rw [Same,(e.1.clear F y).2,(e.1.clear F (-y)).2,(f.1.clear F y).2,
    (f.1.clear F (-y)).2]
  by_cases p : m.v.s=1
  · simp [loss,p,F.t.loss_zero e.2,F.t.loss_zero f.2]
  simpa only [loss,p,ite_false,zero_add] using a

lemma fixed_quiet (k : F.Good z) (l : F.Good w) (hy : m.v.b y=1)
    (e : Quiet m z) (f : Quiet m w) :
    F.t.loss z y = F.t.loss w y ∧ F.t.loss z (-y) = F.t.loss w (-y) := by
  have p := report h k hy
  have q := report h l hy
  simp only [Field.total,F.n.loss_zero e.2.2,F.n.loss_zero f.2.2,add_zero] at p q
  exact p.fixed q (F.t.loss_pair_min e.1 y) (fun a b => F.t.loss_pair_eq e.1.ge a b)
    (F.t.loss_pair_min f.1 y) (fun a b => F.t.loss_pair_eq f.1.ge a b)

lemma quiet_nonzero (k : F.Good z) (hy : m.v.b y=1) (e : BothQuiet m z) :
    0 < F.t.loss z y ∨ 0 < F.t.loss z (-y) := by
  rcases (F.t.loss_nonneg e.1.1.ge y).eq_or_lt with a|a
  · rcases (F.t.loss_nonneg e.1.1.ge (-y)).eq_or_lt with b|b
    · have p := report h k hy
      have q := report h k.neg hy
      have d := fixed_quiet h k k.neg hy e.1 e.rev
      simp only [Field.total,F.n.loss_zero e.1.2.2,F.n.loss_zero e.2,add_zero] at p q
      have f := (p.dry a.symm b.symm).2
      have g := (q.dry (a.trans d.1).symm (b.trans d.2).symm).2
      rw [F.v.Q_neg k.v] at g
      linarith only [f,g]
    exact .inr b
  exact .inl a

lemma quiet_pin (k : F.Good z) (l : F.Good w) (hy : m.v.b y=1)
    (e : Quiet m z) (f : BothQuiet m w) :
    F.t.loss (-z) y = F.t.loss z y ∧ F.t.loss (-z) (-y) = F.t.loss z (-y) := by
  obtain ⟨i,j⟩ := fixed_quiet h l k hy f.1 e
  obtain ⟨a,b⟩ := fixed_quiet h l l.neg hy f.1 f.rev
  have p := quiet_nonzero h l hy f
  have u := F.t.d_of_loss f.1.1.ge e.1.ge i j p
  have v := F.t.d_of_loss f.1.1.ge f.1.2.1.ge a b p
  exact F.t.loss_of_d e.2.1 e.1 ((F.t.d_reverse_eq k.t l.t u.symm).trans (v.symm.trans u))

lemma quiet_clear (k : F.Good z) (l : F.Good w) (hy : m.v.b y=1)
    (e : Quiet m z) (f : BothQuiet m w) :
    F.n.loss (-z) y = 0 ∧ F.n.loss (-z) (-y) = 0 := by
  have p := report h k hy
  have q := report h k.neg hy
  have d := fixed_quiet h k l hy e f.1
  have g := fixed_quiet h k l.neg hy e f.rev
  have u := report h l hy
  have v := report h l.neg hy
  simp only [Field.total,F.n.loss_zero e.2.2,F.n.loss_zero f.1.2.2,F.n.loss_zero f.2,add_zero] at p u v
  obtain ⟨i,j⟩ := quiet_pin h k l hy e f
  have B : F.total (-z) y ≤ F.t.loss z y ∧ F.total (-z) (-y) ≤ F.t.loss z (-y) := by
    by_cases full : F.t.loss z y = r-t ∧ F.t.loss z (-y) = t
    · rw [full.1,full.2]
      exact ⟨q.bounds.1,q.bounds.2.1⟩
    have a := (p.eq_or_full u d.1 d.2).resolve_right full
    have b := (p.eq_or_full v g.1 g.2).resolve_right full
    rw [F.v.Q_neg l.v] at b
    exact q.order p (by rw [F.v.Q_neg k.v];linarith only [a,b])
  simp only [Field.total,i,j] at B
  constructor <;> linarith only [B.1,B.2,F.n.loss_nonneg (h.nonneg (memW k.neg)).2 y,
    F.n.loss_nonneg (h.nonneg (memW k.neg)).2 (-y)]

lemma quiet_same (k : F.Good z) (l : F.Good w) (hy : m.v.b y=1)
    (e : Quiet m z) (f : BothQuiet m w) : Same F z w y := by
  obtain ⟨a,b⟩ := fixed_quiet h k l hy e f.1
  obtain ⟨c,d⟩ := fixed_quiet h k l.neg hy e f.rev
  obtain ⟨i,j⟩ := quiet_pin h k l hy e f
  obtain ⟨p,q⟩ := quiet_clear h k l hy e f
  by_cases s : m.v.s=1
  · simp [Same,loss,s,i,j,← a,← b,← c,← d]
  simp [Same,loss,s,F.n.loss_zero e.2.2,F.n.loss_zero f.1.2.2,F.n.loss_zero f.2,p,q]


end MaxFive.Twin.ParOpp
end

noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParOpp

variable {m : Twin} {C : Chart m.oddData} {t r : ℝ}
  {F : m.Field m.oddData.V} {x y z w : X} (s : ParOpp C)


variable (h : m.ParRange 0 t r) {a b c : ℝ}

include h

lemma choose_front (k : F.Good z) (p : Band z y c)
    (odd : m.T z ≠ m.T (-z)) (n : 0 < m.N z) (n' : 0 < m.N (-z)) :
    ∃ x : X, F.Good x ∧ Band x y c ∧ Front m x := by
  rcases lt_or_gt_of_ne odd with f|f
  · exact ⟨-z,k.neg,p.neg,⟨(h.nonneg (memW k)).1.trans_lt f,n'⟩,
      by rw [neg_neg];exact n⟩
  exact ⟨z,k,p,⟨(h.nonneg (memW k.neg)).1.trans_lt f,n⟩,n'⟩

include s

lemma some_n (k : F.Good (center C a b)) (d : 0 < dist a b) :
    0 < m.N (center C a b) ∨ 0 < m.N (-center C a b) := by
  obtain ⟨l,n⟩ := s.pair_value h a b
  by_contra! g
  linarith only [l,n,g.1,g.2,d,(h.nonneg (memW k)).1,(h.nonneg (memW k.neg)).1]

lemma choose_back (k : F.Good (center C a b)) (p : Band (center C a b) y c)
    (d : 0 < dist a b) (e : TEven C)
    (wide : dist a b < |m.α (center C a b)|) :
    ∃ x : X, F.Good x ∧ Band x y c ∧ Back m x := by
  obtain ⟨l,n⟩ := s.pair_value h a b
  have u : 0 < m.T (center C a b) := by
    rcases lt_abs.mp wide with f|f
    · linarith only [l,f,(h.nonneg (memW k)).2]
    linarith only [n,f,e a b,(h.nonneg (memW k.neg)).2]
  have v := u.trans_eq (e a b)
  rcases s.some_n h k d with f|f
  · exact ⟨_,k,p,⟨u,f⟩,v⟩
  exact ⟨_,k.neg,p.neg,⟨v,f⟩,by rw [neg_neg];exact u⟩

lemma choose_quiet (k : F.Good (center C a b)) (p : Band (center C a b) y c)
    (d : 0 < dist a b) (e : TEven C) (hy : m.v.b y=1)
    (small : |m.α (center C a b)| ≤ dist a b) :
    ∃ x : X, F.Good x ∧ Band x y c ∧ Quiet m x ∧
      (|m.α (center C a b)| < dist a b → BothQuiet m x) := by
  obtain ⟨l,n⟩ := s.pair_value h a b
  obtain ⟨f,g⟩ := abs_le.mp small
  have t₀ : m.T (center C a b)=0 := by
    rcases (h.nonneg (memW k)).1.eq_or_lt with t₁|t₁
    · exact t₁.symm
    exact (no_warm h k hy ⟨t₁,by linarith only [l,g,t₁]⟩
      ⟨t₁.trans_eq (e a b),by linarith only [n,t₁,e a b,f]⟩).elim
  have t₁ := (e a b).symm.trans t₀
  rcases s.some_n h k d with z|z
  · have q : Quiet m (center C a b) := ⟨t₀,t₁,z⟩
    exact ⟨_,k,p,q,fun m' => ⟨q,by linarith only [n,t₁,(abs_lt.mp m').1]⟩⟩
  have q : Quiet m (-center C a b) := ⟨t₁,by rw [neg_neg];exact t₀,z⟩
  refine ⟨_,k.neg,p.neg,q,fun m' => ⟨q,?_⟩⟩
  rw [neg_neg]
  linarith only [l,t₀,(abs_lt.mp m').2]

lemma odd_block (he : m.e=0) (g : Near C F) (e : ¬TEven C) : False := by
  obtain ⟨z,k,a,b,d⟩ := s.pick_strong h F e
  have f : Front m z := ⟨⟨a,b⟩,d⟩
  have allN := fun {w : X} (l : F.Good w) =>
    s.shift_strict h he g s.normal_unit (front_neg h k f) l
  obtain ⟨i,hi,n⟩ := odd_corner e
  obtain ⟨u,⟨l,m',hp,hl⟩,p,q⟩ := ((g.pair hi).and (odd_sides n)).exists
  obtain ⟨bp,bq⟩ := s.bands hi hp hl
  obtain ⟨x,kx,px,fx⟩ := choose_front h l bp p (allN l) (allN l.neg)
  obtain ⟨y,ky,py,fy⟩ := choose_front h m' bq q (allN m') (allN m'.neg)
  obtain ⟨a',b'⟩ := front_same h kx ky s.normal_unit fx fy
  exact s.jump_ne (s.loss_compare h kx ky s.normal_unit px py a' b')

lemma wide_block (g : Near C F) (e : TEven C) (hb : |b|=1)
    (wide : 1 < |m.α (center C 1 b)|) : False := by
  obtain ⟨u,⟨l,m',hp,hl⟩,p,q⟩ := ((g.pair hb).and (broad hb wide)).exists
  have d (v : ℝ) : 0 < dist v b := lt_of_lt_of_le
    (by rw [hb];exact zero_lt_one : 0 < |b|) (le_max_right _ _)
  obtain ⟨bp,bq⟩ := s.bands hb hp hl
  obtain ⟨x,kx,px,fx⟩ := s.choose_back h l bp (d _) e p
  obtain ⟨y,ky,py,fy⟩ := s.choose_back h m' bq (d _) e q
  obtain ⟨a',b'⟩ := back_same h kx ky s.normal_unit fx fy
  exact s.jump_ne (s.loss_compare h kx ky s.normal_unit px py a' b')

lemma small_block (g : Near C F) (e : TEven C)
    (small : |m.α C.S|+|m.α C.T| ≤ 1) : False := by
  obtain ⟨u,l,m',hp,hl⟩ := (g.pair abs_one).exists
  have d (v : ℝ) : 0 < dist v 1 :=
    lt_of_lt_of_le (by norm_num : 0 < |(1:ℝ)|) (le_max_right _ _)
  obtain ⟨bp,bq⟩ := s.bands abs_one hp hl
  obtain ⟨x,kx,px,fx,gx⟩ := s.choose_quiet h l bp (d _) e s.normal_unit (in_box small _ _)
  obtain ⟨y,ky,py,fy,gy⟩ := s.choose_quiet h m' bq (d _) e s.normal_unit (in_box small _ _)
  rcases strict_box small hp hl with f|f
  · obtain ⟨a',b'⟩ := quiet_same h ky kx s.normal_unit fy (gx f)
    exact s.jump_ne (s.loss_compare h kx ky s.normal_unit px py a'.symm b'.symm)
  obtain ⟨a',b'⟩ := quiet_same h kx ky s.normal_unit fx (gy f)
  exact s.jump_ne (s.loss_compare h kx ky s.normal_unit px py a' b')

theorem impossible (he : m.e = 0) : False := by
  obtain ⟨F,g⟩ := TwinDup.field_near C
  have f : Near C F := g
  by_cases e : TEven C
  · exact s.small_block h f e (narrow (fun b hb => le_of_not_gt fun d =>
      s.wide_block h f e hb d))
  exact s.odd_block h he f e


end MaxFive.Twin.ParOpp
end
end

/- ShiftTransfer -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {f : v.Frame} {a b c d t r : ℝ}

namespace Transfer

variable (h : m.ParRange 0 t r)
include h

lemma opposite (k : f.Regular a b) (n : 0 < m.N (v.low a b))
    (u : 0 < m.T (v.low a b)) :
    f.F.v.Q (-(v.low a b)) v.y = 1/2 ∧
    0 < f.F.total (-(v.low a b)) v.y ∧ 0 < f.F.total (-(v.low a b)) (-v.y) := by
  have w := f.F.par_report0 h k.2.1 v.y_b
  have p := f.F.par_report0 h k.2.1.neg v.y_b
  have d := w.dry (by rw [Field.total,f.F.t.loss_zero u,f.F.n.loss_zero n,zero_add])
    (by rw [Field.total,f.F.t.loss_zero u,f.F.n.loss_zero n,zero_add])
  have e : f.F.v.Q (-(v.low a b)) v.y = 1/2 := by rw [f.F.v.Q_neg k.2.1.v,d.2];ring
  exact ⟨e,w.larger p (by rw [e,d.2]; norm_num)⟩

lemma cost (hk : 0 < v.k) (k : f.Regular a b) (l : f.Regular c d)
    (e : f.F.v.Q (-(v.low a b)) v.y = f.F.v.Q (-(v.low c d)) v.y) :
    revCost f.F.t v.y (v.low a b) = revCost f.F.t v.y (v.low c d) := by
  have x := f.F.par_report0 h k.2.1.neg v.y_b
  have y := f.F.par_report0 h l.2.1.neg v.y_b
  have u : f.F.total (-(v.low a b)) v.y = f.F.total (-(v.low c d)) v.y := by
    rw [x.up,y.up,e]
  have w : f.F.total (-(v.low a b)) (-v.y) = f.F.total (-(v.low c d)) (-v.y) := by
    rw [x.dn,y.dn,e]
  have E (i : ℝ) : f.raw i (v.low a b) = f.raw i (v.low c d) := by
    rw [raw,raw,Profile.d,Profile.d,e]
  rcases m.v.sign with s|s
  · have p := E 0
    rw [f.interior_t h hk s k,f.interior_t h hk s l] at p
    exact add_left_cancel p
  have p := E (m.v.delta v.y)
  rw [f.interior_n h hk s k,f.interior_n h hk s l] at p
  have q : revCost f.F.n v.y (v.low a b) = revCost f.F.n v.y (v.low c d) := add_left_cancel p
  unfold Field.total at u w
  unfold revCost at q ⊢
  linarith only [u,w,q]

lemma move (hk : 0 < v.k) (k : f.Regular a b) (l : f.Regular c d)
    (n : 0 < m.N (v.low a b)) (u : 0 < m.T (v.low a b))
    (p : 0 < m.N (v.low c d)) (q : 0 < m.T (v.low c d))
    (i : 0 < m.N (-(v.low a b))) :
    m.T (-(v.low c d)) = 0 ∧
    f.F.t.d (v.low (-a) (-b)) v.y = f.F.t.d (v.low (-c) (-d)) v.y := by
  obtain ⟨x,a₁,a₂⟩ := opposite h k n u
  have y := (opposite h l p q).1
  have e := x.trans y.symm
  have m₁ := f.F.par_report0 h k.2.1.neg v.y_b
  have m₂ := f.F.par_report0 h l.2.1.neg v.y_b
  have A : f.F.total (-(v.low a b)) v.y = f.F.total (-(v.low c d)) v.y := by
    rw [m₁.up,m₂.up,e]
  have B : f.F.total (-(v.low a b)) (-v.y) = f.F.total (-(v.low c d)) (-v.y) := by
    rw [m₁.dn,m₂.dn,e]
  have C := cost h hk k l e
  have D := h.nonneg k.2.1.neg.mem
  have G := h.nonneg l.2.1.neg.mem
  have M := f.F.n.loss_nonneg G.2 v.y
  have N := f.F.n.loss_nonneg G.2 (-v.y)
  simp only [Field.total,f.F.n.loss_zero i,add_zero] at A B a₁ a₂
  unfold revCost at C
  have I : f.F.t.loss (-(v.low a b)) v.y = f.F.t.loss (-(v.low c d)) v.y := by
    linarith only [C,A,B,M,N]
  have J : f.F.t.loss (-(v.low a b)) (-v.y) = f.F.t.loss (-(v.low c d)) (-v.y) := by
    linarith only [C,I]
  refine ⟨(f.F.t.loss_pos G.1 (a₁.trans_eq I)).1,?_⟩
  have r := f.F.t.d_of_loss D.1 G.1 I J (.inl a₁)
  linarith only [f.F.t.d_pair k.2.1.t v.y,f.F.t.d_pair l.2.1.t v.y,r,f.t_sum k,f.t_sum l]

end Transfer

end MaxFive.Twin.Vert.Frame
end
end

/- CaseSeamShiftSample -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {f : v.Frame} {a b : ℝ}

lemma both_near (h : f.Small a b) (e : |a| = |b|) (hne : a ≠ 0)
    {P : ℝ → ℝ → Prop} (u : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), P z.1 z.2) :
    (∃ x y, f.Regular x y ∧ |y| < |x| ∧ P x y) ∧
    (∃ c d, f.Regular c d ∧ |c| < |d| ∧ P c d) := by
  obtain ⟨S,s,op,ab⟩ := mem_nhds_iff.mp u
  have w := inter_mem (op.mem_nhds ab) (f.small_near h)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  have pa := abs_pos.mpr hne
  constructor
  · have hc : Continuous (fun t : ℝ => (t*a,b)) :=
      (continuous_id.mul continuous_const).prodMk continuous_const
    have ht : Tendsto (fun t : ℝ => (t*a,b)) (𝓝[>] 1) (𝓝 (a,b)) := by
      simpa only [one_mul] using (hc.continuousAt (x := 1)).tendsto.mono_left
        (show 𝓝[>] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
    obtain ⟨t,p,hs,hw⟩ := (pos.and (ht.eventually w)).exists
    have lt : |b| < |t*a| := by
      rw [abs_mul,abs_of_pos (zero_lt_one.trans p),← e]
      exact lt_mul_of_one_lt_left pa p
    have n : ∀ᶠ z : ℝ × ℝ in 𝓝 (t*a,b), |z.2| < |z.1| :=
      continuous_snd.abs.continuousAt.eventually_lt continuous_fst.abs.continuousAt lt
    obtain ⟨i,j,⟨hi,hj⟩,g⟩ := f.dense hw (inter_mem n (op.mem_nhds hs))
    exact ⟨i,j,g,hi,s hj⟩
  · have hc : Continuous (fun t : ℝ => (a,t*b)) :=
      continuous_const.prodMk (continuous_id.mul continuous_const)
    have ht : Tendsto (fun t : ℝ => (a,t*b)) (𝓝[>] 1) (𝓝 (a,b)) := by
      simpa only [one_mul] using (hc.continuousAt (x := 1)).tendsto.mono_left
        (show 𝓝[>] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
    obtain ⟨t,p,hs,hw⟩ := (pos.and (ht.eventually w)).exists
    have lt : |a| < |t*b| := by
      rw [abs_mul,abs_of_pos (zero_lt_one.trans p),← e]
      exact lt_mul_of_one_lt_left pa p
    have n : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,t*b), |z.1| < |z.2| :=
      continuous_fst.abs.continuousAt.eventually_lt continuous_snd.abs.continuousAt lt
    obtain ⟨i,j,⟨hi,hj⟩,g⟩ := f.dense hw (inter_mem n (op.mem_nhds hs))
    exact ⟨i,j,g,hi,s hj⟩

end MaxFive.Twin.Vert.Frame
end
end

/- ShiftPlain -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {f : v.Frame} {a b c d t r : ℝ}

namespace StaticEnd
variable (g : StaticEnd f t r)

def sink (v : m.Vert) (a b : ℝ) := m.N (v.low a b) < m.T (v.low a b)

include g

lemma shift_value (he : m.e = 0) (h : f.Small a b) :
    m.N (v.low a b) - m.T (v.low a b) = max |a| |b| + offset m (v.tan a b) := by
  rw [g.lower h,he,sub_zero,one_mul]

lemma plain_shift_sum (he : m.e = 0) (h : f.Small a b) :
    m.N (v.low a b) - m.T (v.low a b) + (m.N (v.low (-a) (-b)) - m.T (v.low (-a) (-b))) =
      2*max |a| |b| := by
  rw [g.shift_value he h,g.shift_value he (f.small_neg h),← v.tan_neg,map_neg,abs_neg,abs_neg]
  ring

lemma dry_pair (he : m.e = 0) (k : f.Regular a b) (l : f.Regular c d)
    (u : |b| < |a|) (w : |c| < |d|) (n : 0 < m.N (v.low a b)) (s : 0 < m.T (v.low a b))
    (nr : 0 < m.N (v.low (-a) (-b))) (p : 0 < m.N (v.low c d)) (q : 0 < m.T (v.low c d)) :
    False := by
  have tr := (g.paired_T k u).resolve_left s.ne'
  have z := (g.paired_N l w).resolve_left p.ne'
  have nh : 0 < m.N (-(v.low a b)) := by
    linarith only [g.opposite he k.1,nr,tr,(g.high_nonneg a b).1]
  obtain ⟨e,i⟩ := Transfer.move g.h g.kp k l n s p q nh
  have tx : m.T (v.low (-c) (-d)) = 0 := by
    linarith only [g.opposite he l.1,z,e,(g.high_nonneg c d).2,(g.low_nonneg (-c) (-d)).1]
  have j := (f.F.t.loss_of_d tr tx i).2
  have h := (g.losses k l u w).1
  unfold Frame.p at h
  rw [f.F.t.loss_zero q,f.F.t.loss_zero s,j] at h
  exact lt_irrefl _ h

lemma clash (he : m.e = 0) (k : f.Regular a b) (l : f.Regular c d)
    (u : |b| < |a|) (w : |c| < |d|) (j : sink v a b) (i : sink v c d) : False := by
  unfold sink at j i
  have tp := (g.low_nonneg a b).2.trans_lt j
  have tq := (g.low_nonneg c d).2.trans_lt i
  have np : 0 < m.N (v.low (-a) (-b)) := by
    linarith only [g.plain_shift_sum he k.1,(g.low_nonneg (-a) (-b)).1,j,
      le_max_right |a| |b|,abs_nonneg b]
  have nq : 0 < m.N (v.low (-c) (-d)) := by
    linarith only [g.plain_shift_sum he l.1,(g.low_nonneg (-c) (-d)).1,i,
      le_max_right |c| |d|,abs_nonneg d]
  have r₁ := (g.paired_T k u).resolve_left tp.ne'
  have r₂ := (g.paired_N l w).resolve_right nq.ne'
  obtain ⟨p,q⟩ := g.losses k l u w
  have n : 0 < m.N (v.low a b) := by
    rcases (g.low_nonneg a b).2.eq_or_lt with e|e
    · have h := (f.F.fixed_q0 g.h k.2.1 v.y_b l.2.1 tp e.symm tq r₂).2
      unfold Frame.q at q
      rw [f.F.n.loss_zero np,f.F.n.loss_zero nq,h] at q
      exact (lt_irrefl _ q).elim
    exact e
  have s : 0 < m.T (v.low (-c) (-d)) := by
    rcases (g.low_nonneg (-c) (-d)).1.eq_or_lt with e|e
    · have h := (f.F.fixed_p0 g.h k.2.2 v.y_b l.2.2 np r₁ nq e.symm).2
      unfold Frame.p at p
      rw [f.F.t.loss_zero tp,f.F.t.loss_zero tq,h] at p
      exact (lt_irrefl _ p).elim
    exact e
  exact g.dry_pair he k (f.regular_neg l) u (by rwa [abs_neg,abs_neg]) n tp np nq s

lemma edge_low (he : m.e = 0) (e : |a| = 1) (r₁ : |b| = 1) :
    -1 ≤ offset m (v.tan a b) := by
  let U := f.δ/2
  have p : 0 < U := half_pos f.pos
  have q : U < f.δ := half_lt_self f.pos
  have i : |U*a| = U := by rw [abs_mul,abs_of_pos p,e,mul_one]
  have j : |U*b| = U := by rw [abs_mul,abs_of_pos p,r₁,mul_one]
  have h : f.Small (U*a) (U*b) := by rw [Small,i,j,max_self]; exact q
  have c : m.T (v.low (U*a) (U*b)) ≤ m.N (v.low (U*a) (U*b)) := by
    by_contra! x
    have t₁ := (m.shN.cont.comp v.low_cont).continuousAt (x := (U*a,U*b))
    have t₂ := (m.shT.cont.comp v.low_cont).continuousAt (x := (U*a,U*b))
    have u : ∀ᶠ z : ℝ × ℝ in 𝓝 (U*a,U*b), sink v z.1 z.2 := t₁.eventually_lt t₂ x
    obtain ⟨⟨a,b,k,hp,x⟩,⟨c,d,l,hq,y⟩⟩ :=
      both_near (P := sink v) h (i.trans j.symm) (abs_pos.mp (show 0 < |U*a| by rw [i]; exact p)) u
    exact g.clash he k l hp hq x y
  have k := g.shift_value he h
  rw [i,j,max_self,← v.tan_smul,map_smul,smul_eq_mul] at k
  apply le_of_mul_le_mul_left _ p
  linarith only [k,c]

lemma offset_norm (he : m.e = 0) :
    |offset m (v.tan 1 0)| + |offset m (v.tan 0 1)| ≤ 1 := by
  have e (u : ℝ) (h : |u|=1) : |offset m (v.tan 1 u)| ≤ 1 := by
    refine abs_le.mpr ⟨g.edge_low he abs_one h,?_⟩
    have d := g.edge_low he (a := -1) (b := -u) (by rw [abs_neg,abs_one]) (by rwa [abs_neg])
    rw [← v.tan_neg,map_neg] at d
    linarith only [d]
  have a := e 1 abs_one
  have b := e (-1) (by norm_num)
  rw [v.tan_lin 1 1,map_add,map_smul,map_smul,one_smul,one_smul] at a
  rw [v.tan_lin 1 (-1),map_add,map_smul,map_smul,one_smul,neg_one_smul,← sub_eq_add_neg] at b
  exact MaxFive.Twin.Regular.diamond a b

lemma low_order (he : m.e = 0) (k : f.Small a b) :
    m.T (v.low a b) ≤ m.N (v.low a b) := by
  have j := g.shift_value he k
  rw [v.tan_lin a b,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at j
  have r := MaxFive.Twin.Regular.est (g.offset_norm he) (le_max_left |a| |b|) (le_max_right _ _)
  linarith only [j,(abs_le.mp r).1]

lemma positive_P (he : m.e = 0) (k : f.Small a b) (u : |b| < |a|)
    (l : f.Regular c d) (w : |c| < |d|) (x : m.N (v.low c d) = 0) :
    0 < m.N (v.low a b) := by
  have j := g.shift_value he k
  have e := g.shift_value he l.1
  rw [max_eq_left u.le,v.tan_lin a b,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at j
  rw [max_eq_right w.le,v.tan_lin c d,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
  let A := offset m (v.tan 1 0)
  let B := offset m (v.tan 0 1)
  have s : |A| + |B| ≤ 1 := g.offset_norm he
  have z : 0 < |B| := by
    by_contra! g₀
    have z : B = 0 := abs_eq_zero.mp (le_antisymm g₀ (abs_nonneg B))
    have h : |c*A| ≤ |c| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg c) (by linarith only [s,abs_nonneg B])
    change m.N (v.low c d) - m.T (v.low c d) = |d| + (c*A+d*B) at e
    rw [z,mul_zero,add_zero] at e
    linarith only [w,e,x,(g.low_nonneg c d).1,(abs_le.mp h).1]
  have h : |a*A+b*B| < |a| := by
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul,abs_mul]
    have d : |a| * (|A| + |B|) ≤ |a| := mul_le_of_le_one_right (abs_nonneg a) s
    rw [mul_add] at d
    linarith only [d,mul_lt_mul_of_pos_right u z]
  change m.N (v.low a b) - m.T (v.low a b) = |a| + (a*A+b*B) at j
  linarith only [j,(g.low_nonneg a b).1,(abs_lt.mp h).1]

lemma both_closed (k : f.Regular a b) (l : f.Regular c d)
    (u : |b| < |a|) (w : |c| < |d|)
    (n : 0 < m.N (v.low a b)) (nr : 0 < m.N (v.low (-a) (-b)))
    (p : 0 < m.N (v.low c d)) (z : m.T (v.low (-c) (-d)) = 0)
    (s : m.T (v.low a b) = 0) (sr : m.T (v.low (-a) (-b)) = 0) : False := by
  have g₁ := Inc.Carrier.T f g.h.toParBase
  have x := (g₁.flat_pair k l s sr).trans z
  have j := f.F.fixed_p0 g.h k.2.1 v.y_b k.2.2 n s nr sr
  have i := f.F.fixed_p0 g.h k.2.1 v.y_b l.2.1 n s p x
  have h := (g.losses k l u w).1
  unfold Frame.p at h
  have e : 0 < f.F.t.loss (v.low a b) (-v.y) := by
    linarith only [i.2,j.2,h,f.F.t.loss_nonneg z.ge (-v.y)]
  have K := f.F.t.d_of_loss s.ge x.ge i.1 i.2 (.inr e)
  have E : f.F.t.d (v.low (-a) (-b)) v.y = f.F.t.d (v.low (-c) (-d)) v.y := by
    linarith only [K,f.t_sum k,f.t_sum l]
  linarith only [h,i.2,(f.F.t.loss_of_d sr z E).2]

lemma open_side (he : m.e = 0) (k : f.Regular a b) (l : f.Regular c d)
    (u : |b| < |a|) (w : |c| < |d|)
    (n : 0 < m.N (v.low a b)) (nr : 0 < m.N (v.low (-a) (-b)))
    (p : 0 < m.N (v.low c d)) (z : m.T (v.low (-c) (-d)) = 0)
    (s : m.T (v.low a b) = 0) : False := by
  rcases (g.low_nonneg (-a) (-b)).1.eq_or_lt with e|e
  · exact g.both_closed k l u w n nr p z s e.symm
  rcases (g.low_nonneg c d).1.eq_or_lt with x|x
  · have i := f.F.fixed_p0 g.h k.2.1 v.y_b l.2.1 n s p x.symm
    have h := (g.losses k l u w).1
    unfold Frame.p at h
    rw [f.F.t.loss_zero e] at h
    linarith only [h,i.2,f.F.t.loss_nonneg z.ge (-v.y)]
  exact g.dry_pair he (f.regular_neg k) l (by rwa [abs_neg,abs_neg]) w nr e
    (by rw [neg_neg,neg_neg];exact n) p x

lemma no_left (he : m.e = 0) (l : f.Regular c d) (w : |c| < |d|)
    (x : m.N (v.low (-c) (-d)) = 0) : False := by
  obtain ⟨a,b,k,j⟩ := f.sample_P
  have u := j.trans_le (le_abs_self a)
  have z := (g.low_nonneg (-c) (-d)).1
  have s := g.low_order he (f.small_neg l.1)
  have y : m.T (v.low (-c) (-d)) = 0 := le_antisymm (s.trans_eq x) z
  have p : 0 < m.N (v.low c d) := by
    linarith only [g.plain_shift_sum he l.1,w,le_max_right |c| |d|,abs_nonneg c,(g.low_nonneg c d).1,x,y]
  have n := g.positive_P he k.1 u (f.regular_neg l) (by rwa [abs_neg,abs_neg]) x
  have nr := g.positive_P he (f.small_neg k.1) (by rwa [abs_neg,abs_neg])
    (f.regular_neg l) (by rwa [abs_neg,abs_neg]) x
  rcases g.paired_T k u with e|e
  · exact g.open_side he k l u w n nr p y e
  exact g.open_side he (f.regular_neg k) l (by rwa [abs_neg,abs_neg]) w nr
    (by rw [neg_neg,neg_neg];exact n) p y e

theorem plain_impossible (he : m.e = 0) : False := by
  obtain ⟨c,d,l,q⟩ := f.sample_Q
  rcases g.paired_N l q with e|e
  · exact g.no_left he (f.regular_neg l) (by rwa [abs_neg,abs_neg]) (by rw [neg_neg,neg_neg];exact e)
  exact g.no_left he l q e

end StaticEnd

end MaxFive.Twin.Vert.Frame
end
end

/- CaseSeamShiftLoss -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame.StaticEnd
variable {m : Twin} {v : m.Vert} {f : v.Frame} {a b c d t r : ℝ} (g : StaticEnd f t r)
include g

lemma shift_Q (he : m.e = 1) (h : f.Regular a b) (k : f.Regular c d)
    (e : m.T (-v.low a b) = 0 ↔ m.T (-v.low c d) = 0) :
    f.F.v.Q (v.low a b) v.y = f.F.v.Q (v.low c d) v.y := by
  apply f.F.Q_of_reverse h.2.1 k.2.1
  obtain ⟨lo,hi⟩ := g.h.threshold (g.high_bit h).bit
  have hn := g.high_N he h.1
  have kn := g.high_N he k.1
  by_cases ht : m.T (-v.low a b) = 0
  · exact f.F.fixed_Q_of_N g.h.toParBase (g.high_bit h) (g.high_bit k) v.y_b lo hi
      hn ht kn (e.mp ht) ((reverse_sum h).trans (reverse_sum k).symm)
  · have u := (g.high_nonneg a b).1.lt_of_ne (Ne.symm ht)
    have w := (g.high_nonneg c d).1.lt_of_ne (Ne.symm (mt e.mpr ht))
    exact (f.F.dry_Q g.h h.2.1.neg v.y_b (f.F.both_dry hn u v.y)).trans
      (f.F.dry_Q g.h k.2.1.neg v.y_b (f.F.both_dry kn w v.y)).symm

lemma shift_loss (h : f.Regular a b) (k : f.Regular c d)
    (e : f.F.v.Q (v.low a b) v.y = f.F.v.Q (v.low c d) v.y) :
    f.p a b + f.q a b = f.p c d + f.q c d :=
  (f.F.zero_total_eq g.h h.2.1 k.2.1 v.y_b e).2

lemma shift_lift (he : m.e = 1) (h : f.Regular a b) (k : f.Regular c d)
    (e : f.F.v.Q (v.low a b) v.y = f.F.v.Q (v.low c d) v.y) :
    f.F.n.d (v.low a b) (-v.y) - f.F.t.d (v.low a b) (-v.y) =
      f.F.n.d (v.low c d) (-v.y) - f.F.t.d (v.low c d) (-v.y) := by
  have eq : peakJet (-(v.low a b)) v.y = peakJet (-(v.low c d)) v.y :=
    (v.peak_rev_zero (f.reg_lt h)).trans (v.peak_rev_zero (f.reg_lt k)).symm
  have ve := f.F.vd_eq (f.F.Q_reverse h.2.1 k.2.1 e)
  rw [f.F.bit_minus g.h.toParBase (g.high_bit h),f.F.bit_minus g.h.toParBase (g.high_bit k),
    Field.am,Field.am,g.h.sign,he,ve,f.F.n.loss_zero (g.high_N he h.1),
    f.F.n.loss_zero (g.high_N he k.1)] at eq
  have nh := f.F.n.d_cross h.2.1.n (-v.y)
  have nk := f.F.n.d_cross k.2.1.n (-v.y)
  have th := f.F.t.d_cross h.2.1.t (-v.y)
  have tk := f.F.t.d_cross k.2.1.t (-v.y)
  rw [neg_neg] at nh nk th tk
  linarith only [eq,nh,nk,th,tk]

lemma shift_flat (he : m.e = 1) (h : f.Regular a b) (k : f.Regular c d)
    (e : f.F.v.Q (v.low a b) v.y = f.F.v.Q (v.low c d) v.y)
    (z : m.N (v.low a b) = m.T (v.low a b)) (w : m.N (v.low c d) = m.T (v.low c d)) :
    f.p a b = f.p c d := by
  have l := f.F.zero_total_eq g.h h.2.1 k.2.1 v.y_b e
  rcases (g.low_nonneg a b).1.eq_or_lt with h₁ | h₁
  · rcases (g.low_nonneg c d).1.eq_or_lt with k₁ | k₁
    · exact f.F.lift_loss (Or.inr ⟨z.trans h₁.symm,w.trans k₁.symm⟩)
        h₁.symm k₁.symm (g.shift_lift he h k e) l.2
    · have u := f.F.both_dry (k₁.trans_eq w.symm) k₁ v.y
      have t₁ := f.F.dry_p g.h h.2.1 (y := v.y) ⟨l.1.trans u.1,l.2.trans u.2⟩
      exact t₁.2.trans (f.F.t.loss_zero k₁ _).symm
  · have u := f.F.both_dry (h₁.trans_eq z.symm) h₁ v.y
    have t₁ := f.F.dry_p g.h k.2.1 (y := v.y) ⟨l.1.symm.trans u.1,l.2.symm.trans u.2⟩
    exact (f.F.t.loss_zero h₁ _).trans t₁.2.symm

end MaxFive.Twin.Vert.Frame.StaticEnd
end
end

/- CaseSeamShiftCross -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame
variable {m : Twin} {v : m.Vert} {f : v.Frame} {a b c d t r : ℝ}

lemma shift_sum (h : f.Regular a b) (k : f.Regular c d) :
    f.F.v.Q (v.low a b) v.y + f.F.v.Q (v.low (-a) (-b)) v.y =
      f.F.v.Q (v.low c d) v.y + f.F.v.Q (v.low (-c) (-d)) v.y := by
  have s := (f.v_sum h).trans (f.v_sum k).symm
  unfold Profile.d at s
  linarith only [s]

namespace StaticEnd
variable (g : StaticEnd f t r)
include g

lemma shift_one (he : m.e = 1) (h : f.Small a b) :
    m.N (v.low a b) - m.T (v.low a b) = offset m (v.tan a b) := by
  rw [g.lower h,he,sub_self,zero_mul,zero_add]

lemma shift_sign (he : m.e = 1) (h : f.Small a b) (z : 0 < offset m (v.tan a b)) :
    0 < m.N (v.low a b) ∧ 0 < m.T (v.low (-a) (-b)) := by
  have e := g.shift_one he (f.small_neg h)
  rw [← v.tan_neg,map_neg] at e
  exact ⟨by linarith only [g.shift_one he h,z,(g.low_nonneg a b).1],
    by linarith only [e,z,(g.low_nonneg (-a) (-b)).2]⟩

lemma shift_off (he : m.e = 1) (h : f.Regular a b) (k : f.Regular c d)
    (hp : |b| < |a|) (hq : |c| < |d|)
    (z : 0 < offset m (v.tan a b)) (w : 0 < offset m (v.tan c d))
    (e : f.F.v.Q (v.low a b) v.y = f.F.v.Q (v.low c d) v.y) : False := by
  obtain ⟨hn,ht⟩ := g.shift_sign he h.1 z
  obtain ⟨kn,kt⟩ := g.shift_sign he k.1 w
  have l := g.shift_loss h k e
  have s := (g.losses h k hp hq).1
  unfold Frame.p Frame.q at l
  unfold Frame.p at s
  rw [f.F.n.loss_zero hn,f.F.n.loss_zero kn] at l
  rw [f.F.t.loss_zero ht,f.F.t.loss_zero kt] at s
  exact s.ne l.symm

lemma shift_no (he : m.e = 1) (h : f.Small a b) (e : |a| = |b|) (n : a ≠ 0)
    (z : 0 < offset m (v.tan a b)) : False := by
  have bad (P : ℝ → ℝ → Prop) (u : ∀ᶠ x : ℝ × ℝ in 𝓝 (a,b), P x.1 x.2)
      (p : ∀ {i j k l}, f.Regular i j → f.Regular k l → P i j → P k l →
        f.F.v.Q (v.low i j) v.y = f.F.v.Q (v.low k l) v.y) : False := by
    have w : ∀ᶠ x : ℝ × ℝ in 𝓝 (a,b), 0 < offset m (v.tan x.1 x.2) :=
      (lin_near (v := v) (offset m)).continuousAt.eventually_const_lt z
    obtain ⟨⟨i,j,r₁,hp,z₁,b₁⟩,⟨k,l,r₂,hq,z₂,b₂⟩⟩ :=
      both_near (P := fun i j => 0 < offset m (v.tan i j) ∧ P i j) h e n (w.and u)
    exact g.shift_off he r₁ r₂ hp hq z₁ z₂ (p r₁ r₂ b₁ b₂)
  have cont := m.shT.cont.comp v.low_cont.neg
  rcases (g.high_nonneg a b).1.eq_or_lt with p | p
  · have t₀ : 0 < m.T (-v.low (-a) (-b)) := by
      linarith only [v.even_pair m.shT a b,p,g.center.2,(g.high_nonneg 0 0).1,
        (g.low_nonneg a b).1,(g.shift_sign he h z).2]
    have op : Continuous (fun x : ℝ × ℝ => (-x.1,-x.2)) :=
      continuous_fst.neg.prodMk continuous_snd.neg
    apply bad (fun i j => 0 < m.T (-v.low (-i) (-j)))
      (((cont.comp op).continuousAt (x := (a,b))).eventually_const_lt t₀)
    intro i j k l h₁ h₂ t₁ t₂
    have q := g.shift_Q he (f.regular_neg h₁) (f.regular_neg h₂) (iff_of_false t₁.ne' t₂.ne')
    linarith only [shift_sum h₁ h₂,q]
  · apply bad (fun i j => 0 < m.T (-v.low i j)) ((cont.continuousAt (x := (a,b))).eventually_const_lt p)
    intro i j k l h₁ h₂ t₁ t₂
    exact g.shift_Q he h₁ h₂ (iff_of_false t₁.ne' t₂.ne')

lemma shift_diag (he : m.e = 1) (h : f.Small a b) (e : |a| = |b|) (n : a ≠ 0) :
    offset m (v.tan a b) = 0 := by
  refine le_antisymm (le_of_not_gt (g.shift_no he h e n)) ?_
  have w := le_of_not_gt (g.shift_no he (f.small_neg h) (by rwa [abs_neg,abs_neg])
    (neg_ne_zero.mpr n))
  rwa [← v.tan_neg,map_neg,neg_nonpos] at w

lemma shift_offset (he : m.e = 1) (x y : ℝ) : offset m (v.tan x y) = 0 := by
  let z := f.δ/2
  have p : 0 < z := half_pos f.pos
  have h : f.Small z z := by rw [Small,max_self,abs_of_pos p]; exact half_lt_self f.pos
  have k : f.Small z (-z) := by simpa only [Small,abs_neg] using h
  have s := g.shift_diag he h rfl p.ne'
  have w := g.shift_diag he k (abs_neg z).symm p.ne'
  rw [v.tan_lin,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_add] at s
  rw [v.tan_lin,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,neg_mul,
    ← sub_eq_add_neg,← mul_sub] at w
  have s₀ := (mul_eq_zero.mp s).resolve_left p.ne'
  have w₀ := (mul_eq_zero.mp w).resolve_left p.ne'
  have x₀ : offset m (v.tan 1 0) = 0 := by linarith only [s₀,w₀]
  have y₀ : offset m (v.tan 0 1) = 0 := by linarith only [s₀,w₀]
  rw [v.tan_lin,map_add,map_smul,map_smul,x₀,y₀,smul_zero,smul_zero,add_zero]

end StaticEnd
end MaxFive.Twin.Vert.Frame
end
end

/- CaseSeamShift -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame.StaticEnd

private lemma split_three (P Q R : Prop) : (P ↔ Q) ∨ (P ↔ R) ∨ (Q ↔ R) := by
  by_cases p : P <;> by_cases q : Q <;> by_cases r : R <;> simp [p,q,r]

variable {m : Twin} {v : m.Vert} {f : v.Frame} {a b c d i j t r : ℝ} (g : StaticEnd f t r)
include g

lemma shift_three (he : m.e = 1) (h : f.Regular a b) (k : f.Regular c d) (l : f.Regular i j) :
    f.F.v.Q (v.low a b) v.y = f.F.v.Q (v.low c d) v.y ∨
    f.F.v.Q (v.low a b) v.y = f.F.v.Q (v.low i j) v.y ∨
    f.F.v.Q (v.low c d) v.y = f.F.v.Q (v.low i j) v.y := by
  rcases split_three (m.T (-v.low a b) = 0) (m.T (-v.low c d) = 0)
      (m.T (-v.low i j) = 0) with e | e | e
  · exact Or.inl (g.shift_Q he h k e)
  · exact Or.inr (Or.inl (g.shift_Q he h l e))
  · exact Or.inr (Or.inr (g.shift_Q he k l e))

lemma shift_pair (he : m.e = 1) (h : f.Regular a b) (k : f.Regular c d) :
    f.F.v.Q (v.low a b) v.y = f.F.v.Q (v.low c d) v.y ∨
    f.F.v.Q (v.low a b) v.y = f.F.v.Q (v.low (-c) (-d)) v.y := by
  rcases g.shift_three he h k (f.regular_neg k) with e | e | e
  · exact Or.inl e
  · exact Or.inr e
  rcases g.shift_three he h k (f.regular_neg h) with z | z | z
  · exact Or.inl z
  · exact Or.inl (by linarith only [shift_sum h k,e,z])
  · exact Or.inr (by linarith only [shift_sum h k,z])

lemma shift_equal (he : m.e = 1) (h : f.Regular a b) (k : f.Regular c d)
    (e : f.F.v.Q (v.low a b) v.y = f.F.v.Q (v.low c d) v.y) : f.p a b = f.p c d :=
  g.shift_flat he h k e
    (sub_eq_zero.mp ((g.shift_one he h.1).trans (g.shift_offset he a b)))
    (sub_eq_zero.mp ((g.shift_one he k.1).trans (g.shift_offset he c d)))

theorem flip_impossible (he : m.e = 1) : False := by
  obtain ⟨a,b,h,hp⟩ := f.sample_P
  obtain ⟨c,d,k,hq⟩ := f.sample_Q
  have bad {i j} (l : f.Regular i j) (q : |i| < |j|)
      (e : f.F.v.Q (v.low a b) v.y = f.F.v.Q (v.low i j) v.y) : False := by
    have w : f.F.v.Q (v.low (-a) (-b)) v.y = f.F.v.Q (v.low (-i) (-j)) v.y := by
      linarith only [shift_sum h l,e]
    have p := g.shift_equal he h l e
    have s := g.shift_equal he (f.regular_neg h) (f.regular_neg l) w
    have t₀ := (g.losses h l (hp.trans_le (le_abs_self a)) q).1
    rw [p,s] at t₀
    exact lt_irrefl _ t₀
  rcases g.shift_pair he h k with e|e
  · exact bad k hq e
  · exact bad (f.regular_neg k) (by rwa [abs_neg,abs_neg]) e

end MaxFive.Twin.Vert.Frame.StaticEnd
end
end

/- ParZeroFinish -/
section
noncomputable section
namespace MaxFive.Twin
variable {m : Twin} {t r : ℝ}

namespace ParRange
variable (h : m.ParRange 0 t r)
include h

theorem equal_impossible (E : m.EqualAxis) : False := by
  rcases m.he with he|he
  · exact h.equal_clear_impossible he (h.equal_clear he) E
  have e : m.flip.e = 0 := by change 1-m.e = 0; rw [he,sub_self]
  obtain ⟨D⟩ := h.static_flip.face.equal_axis_of_iff E.o E.d E.d_ne.symm E.mem
  exact h.static_flip.equal_clear_impossible e (h.static_flip.equal_clear e) D

theorem static_vert_impossible (v : m.Vert) : False := by
  obtain ⟨n,w,f,a,b,g⟩ := h.static_vertical v
  rcases n.he with e|e
  · exact g.plain_impossible e
  · exact g.flip_impossible e

private theorem static_original (he : m.e = 0) : False := by
  obtain ⟨C⟩ := m.oddData.exists_chart
  rcases ParSlice.cases C with ha|hz|hs
  · rcases h.face.dup_cases C ha with ⟨D,_,hv⟩|hd|⟨D,⟨p⟩⟩
    · exact h.static_vert_impossible ⟨D,h.face,hv⟩
    · obtain ⟨E⟩ := h.face.equal_axis C ha hd
      exact h.equal_impossible E
    · exact p.impossible h he
  · exact h.static_vert_impossible ⟨C,h.face,hz⟩
  · obtain ⟨s⟩ := hs
    obtain ⟨b,d⟩ := s.static_align h
    exact h.aligned_impossible C s.transverse b d

theorem static_impossible : False := by
  rcases m.he with e|e
  · exact h.static_original e
  · exact h.static_flip.static_original (by change 1-m.e = 0; rw [e,sub_self])

end ParRange

theorem Interior.static_impossible (h : m.Interior 0 t) : False := by
  obtain ⟨r,k⟩ := h.range
  rw [zero_mul] at k
  exact k.static_impossible

end MaxFive.Twin
end
end

/- BorderProfile -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive

namespace Profile
variable {H : Submodule ℝ X} {f : X → ℝ} (a : Profile H f) {z w : X}

/-- Within one profile the derivative difference is an actual linear form. -/
theorem residue (z w y : X) :
    a.d z y - a.d w y = (a.Q z - a.Q w) y := by
  rw [d,d,LinearMap.sub_apply]
  ring

theorem value (hs : Shallow f) (h : GeneralPoint H a.S z) : a.d z z = f z := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,e⟩ := (hp.and (a.jet h z)).exists
  rw [show z + t • z = (1+t) • z by rw [add_smul,one_smul],
    hs.hom (by linarith only [ht])] at e
  apply mul_left_cancel₀ ht.ne'
  linarith only [e]

theorem eq_reverse {y : X} (hz : GeneralPoint H a.S z) (hw : GeneralPoint H a.S w)
    (e : a.d z y = a.d w y) : a.d (-z) y = a.d (-w) y := by
  linarith only [e,a.d_pair hz y,a.d_pair hw y]

theorem matched (hs : Shallow f) (hz : GeneralPoint H a.S z) (hw : GeneralPoint H a.S w)
    (e : ∀ y ∈ H, a.d z y = a.d w y) : f (-z) = 0 ↔ f (-w) = 0 := by
  constructor
  · intro h
    rw [← a.value hs hw.neg,← a.eq_reverse hz hw (e _ hw.neg.mem),
      a.d_zero hz.neg h _ hw.neg.mem]
  · intro h
    rw [← a.value hs hz.neg,a.eq_reverse hz hw (e _ hz.neg.mem),
      a.d_zero hw.neg h _ hz.neg.mem]

theorem same_loss {y : X} (hz : GeneralPoint H a.S z) (hw : GeneralPoint H a.S w)
    (e : a.d z y = a.d w y) (hn : 0 ≤ f (-z)) (hn' : 0 ≤ f (-w))
    (he : f (-z) = 0 ↔ f (-w) = 0) : a.loss (-z) y = a.loss (-w) y := by
  rcases eq_or_lt_of_le hn with h|h
  · rw [a.loss_at h.symm,a.loss_at (he.mp h.symm),a.eq_reverse hz hw e]
  · rw [a.loss_zero h,a.loss_zero (lt_of_le_of_ne hn' (fun g => h.ne' (he.mpr g.symm)))]

theorem same_pos_loss {y : X} (hz : 0 ≤ f z) (hw : 0 ≤ f w)
    (ha : 0 < a.loss z y) (e : a.loss z y = a.loss w y) :
    f z = 0 ∧ f w = 0 ∧ a.d z y = a.d w y := by
  obtain ⟨p,q⟩ := a.loss_pos hz ha
  obtain ⟨r,s⟩ := a.loss_pos hw (ha.trans_eq e)
  exact ⟨p,r,by linarith only [q,s,e]⟩

end Profile

namespace Twin
variable {m : Twin} {H : Submodule ℝ X} {F : m.Field H} {x z w : X}

structure EdgePair {m : Twin} {H : Submodule ℝ X} (F : m.Field H) (x z w : X) : Prop where
  sub : H ≤ m.W
  gz : F.Good z
  gw : F.Good w
  nz : 0 < m.N z
  nw : 0 < m.N w
  uz : m.u.g z = 0
  uw : m.u.g w = 0
  vz : m.v.g z = 0
  vw : m.v.g w = 0
  minus : m.u.g (-z) < 0
  plus : 0 < m.u.g (-w)
  peak : peakJet z = peakJet w
  mem : x ∈ m.W
  inc : 0 < F.u.d z x
  xeq : F.u.d z x = F.u.d w x
  neg : F.u.d z (-x) = -F.u.d z x
  vx : F.v.d z x = 0
  vneg : F.v.d z (-x) = 0
  wx : F.v.d w x = 0

namespace EdgePair
variable (e : EdgePair F x z w)
include e

theorem mz : z ∈ m.W := e.sub e.gz.mem
theorem mw : w ∈ m.W := e.sub e.gw.mem

theorem vneg' : F.v.d w (-x) = 0 := by
  linarith only [F.v.d_sum z x,F.v.d_sum w x,e.vx,e.vneg,e.wx]

theorem neg' : F.u.d w (-x) = -F.u.d z x := by
  linarith only [F.u.d_sum z x,F.u.d_sum w x,e.neg,e.xeq]

end EdgePair
end Twin
end MaxFive
end
end

/- BorderResponse -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin

namespace Field
variable {m : Twin} {H : Submodule ℝ X} {F : m.Field H} {x z w : X} {l r : ℝ}

def edgeX (F : m.Field H) (z y : X) := m.u.delta y - F.u.d z y
def edgeY (F : m.Field H) (z y : X) := F.v.d z y - m.v.delta y
def edgeA (F : m.Field H) (z y : X) := F.ap z y + F.u.d z y

theorem edgeA_jet (g : F.Good z) : Jet m.edgeS z (F.edgeA z) :=
  (F.ap_jet g).add (F.u.jet g.u)

theorem edgeX_jet (g : F.Good z) : Jet (fun q => -m.u.minus.g q) z (F.edgeX z) := by
  have he : (fun q => -m.u.minus.g q) = (fun q => m.u.delta q - m.u.g q) := by
    funext q
    change -(m.u.g q-m.u.delta q) = _
    ring
  rw [he]
  exact (Jet.lin _).sub (F.u.jet g.u)

theorem edgeY_jet (g : F.Good z) : Jet m.v.minus.g z (F.edgeY z) :=
  (F.v.jet g.v).sub (.lin _)

theorem edge_minus (h : m.ParEdge l r) (g : F.Good z) (e : z ∈ m.W)
    (u : m.u.g z = 0) (v : m.v.g z = 0) (n : 0 < m.N z) (y : X) :
    peakJet z y = F.edgeA z y + rel (F.edgeX z y) + m.v.s * rel (F.edgeY z y) := by
  have k := Jet.peak5 z
  rw [funext h.minus] at k
  have a := m.u.minus_eq _ (h.uw_zero e)
  have b := m.v.minus_eq _ (h.vw_zero e)
  have j := k.unique ((((edgeA_jet g).add ((edgeX_jet g).rel_of_zero (by
    simp only [a,u,neg_zero]))).add (((edgeY_jet g).rel_of_zero (b.trans v)).mul m.v.s)).add
      (F.n.loss_jet g.n))
  simpa only [F.n.loss_zero n,add_zero] using congrFun j y

theorem edge_total (h : m.ParEdge l r) (g : F.Good z) (e : z ∈ m.W)
    (v : m.v.g z = 0) (y : X) : F.total z y =
      relJet (-m.u.g z) (-F.u.d z y) - relJet (-m.u.g z) (F.edgeX z y) +
      m.v.s * (rel (F.v.d z y) - rel (F.edgeY z y)) := by
  have k : Jet (fun x => m.p x + m.q x) z (F.total z) :=
    (F.t.loss_jet g.t).add (F.n.loss_jet g.n)
  rw [funext h.balance] at k
  have j := k.unique (((F.u.jet g.u).neg.rectify.sub (edgeX_jet g).rectify).add
    (PairGate.jetGap (F.v.jet g.v) v (h.vw_zero e)))
  have eq := congrFun j y
  simp only [m.u.minus_eq _ (h.uw_zero e),PairGate.step,edgeY,mul_sub] at eq ⊢
  exact eq

theorem edge_loss (h : m.ParEdge l r) (g : F.Good z) (e : z ∈ m.W)
    (u : m.u.g z = 0) (v : m.v.g z = 0) (n : 0 < m.N z) (y : X) :
    F.t.loss z y = rel (-F.u.d z y) - rel (F.edgeX z y) +
      m.v.s * (rel (F.v.d z y) - rel (F.edgeY z y)) := by
  have eq := edge_total h g e v y
  rwa [u,neg_zero,relJet_zero,relJet_zero,total,F.n.loss_zero n,add_zero] at eq

theorem edgeA_off (h : m.ParEdge l r) (g : F.Good z) (e : z ∈ m.W)
    (u : m.u.g z = 0) (v : m.v.g z = 0) {y : X} (hy : m.v.b y < 0)
    (hd : 0 < F.u.d z y) : peakJet z y = F.edgeA z y := by
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h₁,h₂,h₃⟩ := (pos.and (((F.u.jet g.u) y).and
    (((Jet.peak5 z) y).and ((edgeA_jet g) y)))).exists
  have ew : m.v.b z = 0 := e
  have k := h.peak_neg (x := z+t • y)
    (by rw [map_add,map_smul,smul_eq_mul,ew,zero_add];exact mul_neg_of_pos_of_neg ht hy)
    (by rw [h₁,u,zero_add];exact (mul_pos ht hd).le)
  have f : peak5 z = m.edgeS z := by
    rw [h.peak_on e,u,edgeS,u,rel_of_nonneg le_rfl]
  apply mul_left_cancel₀ ht.ne'
  linarith only [h₂,h₃,k,f]

end Field
end MaxFive.Twin
end
end

/- BorderDifference -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin

variable {m : Twin} {H : Submodule ℝ X} {F : m.Field H}
variable {x z w : X} {l r : ℝ}

namespace Field

theorem edgeA_diff (F : m.Field H) (z w : X) :
    ∃ L : Form X, ∀ y : X, F.edgeA z y - F.edgeA w y = L y := by
  refine ⟨F.n.Q z - F.n.Q w - (F.t.Q z - F.t.Q w) -
      m.e • m.u.s • (F.u.Q z - F.u.Q w) -
      m.f • m.v.s • (F.v.Q z - F.v.Q w) + (F.u.Q z - F.u.Q w),?_⟩
  intro y
  simp only [edgeA,ap,Profile.d,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul]
  ring

end Field

namespace EdgePair
variable (e : EdgePair F x z w) (h : m.ParEdge l r)
include e h

theorem equal_A (y : X) : F.edgeA z y = F.edgeA w y := by
  obtain ⟨L,hL⟩ := F.edgeA_diff z w
  have off (a : X) (hn : m.v.b a < 0) (hu : 0 < F.u.d z a) (hv : 0 < F.u.d w a) :
      L a = 0 := by
    rw [← hL,← Field.edgeA_off h e.gz e.mz e.uz e.vz hn hu,
      ← Field.edgeA_off h e.gw e.mw e.uw e.vw hn hv,e.peak,sub_self]
  have gu : Continuous (F.u.d z) := (m.u.sh.of_jet (F.u.jet e.gz.u)).cont
  have gv : Continuous (F.u.d w) := (m.u.sh.of_jet (F.u.jet e.gw.u)).cont
  let f := fun a : X => min (-m.v.b a) (min (F.u.d z a) (F.u.d w a))
  have hf : Continuous f := m.v.b.continuous_of_finiteDimensional.neg.min (gu.min gv)
  obtain ⟨a,_,ha⟩ := m.b_values 0 (-1)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto (fun t : ℝ => x+t • a) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := a)))
  obtain ⟨t,ht,hu,hv⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((hc.eventually (gu.continuousAt.eventually_const_lt e.inc)).and
    (hc.eventually (gv.continuousAt.eventually_const_lt (e.inc.trans_eq e.xeq))))).exists
  have hp : 0 < f (x+t • a) := by
    refine lt_min (neg_pos.mpr ?_) (lt_min hu hv)
    rw [map_add,map_smul,smul_eq_mul,LinearMap.mem_ker.mp e.mem,ha]
    linarith only [ht]
  have zero : L = 0 := by
    by_contra hn
    obtain ⟨b,hb,hb'⟩ := positive_off_kernel hf hn hp
    obtain ⟨ha,hg⟩ := lt_min_iff.mp hb'
    exact hb (off b (neg_pos.mp ha) (lt_min_iff.mp hg).1 (lt_min_iff.mp hg).2)
  exact sub_eq_zero.mp (by rw [hL,zero,LinearMap.zero_apply])

theorem plus_minus (y : X) :
    rel (F.edgeX z y) - rel (F.edgeX w y) +
      m.v.s * (rel (F.edgeY z y) - rel (F.edgeY w y)) = 0 := by
  have a := Field.edge_minus h e.gz e.mz e.uz e.vz e.nz y
  have b := Field.edge_minus h e.gw e.mw e.uw e.vw e.nw y
  rw [e.peak,e.equal_A h] at a
  linear_combination b-a

end EdgePair
end MaxFive.Twin
end
end

/- BorderSamples -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin

variable {m : Twin} {H : Submodule ℝ X} {F : m.Field H}
variable {x z w y : X} {l r : ℝ}

structure EdgeSample {m : Twin} {H : Submodule ℝ X} (F : m.Field H) (z x y : X) : Prop where
  same : 0 < F.t.d z x → 0 < F.t.d z (x+y)
  sign : (0 < F.u.d z x → 0 < F.u.d z (x+y) ∧ 0 < F.u.d z (x+y)-m.u.delta (x+y))
  neg : (F.u.d z x < 0 → F.u.d z (x+y) < 0 ∧ F.u.d z (x+y)-m.u.delta (x+y) < 0)

theorem EdgeSample.eventually (g : F.Good z) (hx : m.u.delta x = 0) (y : X) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, EdgeSample F z x (t • y) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto (fun t : ℝ => x+t • y) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := y)))
  have hu := (m.u.sh.of_jet (F.u.jet g.u)).cont.continuousAt.tendsto.comp hc
  have ha := (m.shT.of_jet (F.t.jet g.t)).cont.continuousAt.tendsto.comp hc
  have hd := hu.sub (m.u.delta.continuous_of_finiteDimensional.continuousAt.tendsto.comp hc)
  rw [hx,sub_zero] at hd
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < F.t.d z x → 0 < F.t.d z (x+t • y) := by
    by_cases h' : 0 < F.t.d z x
    · exact (ha.eventually_const_lt h').mono fun _ e _ => e
    · exact Eventually.of_forall fun _ e => (h' e).elim
  have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < F.u.d z x →
      0 < F.u.d z (x+t • y) ∧ 0 < F.u.d z (x+t • y)-m.u.delta (x+t • y) := by
    by_cases h' : 0 < F.u.d z x
    · exact ((hu.eventually_const_lt h').and (hd.eventually_const_lt h')).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ e => (h' e).elim
  have h₃ : ∀ᶠ t : ℝ in 𝓝[>] 0, F.u.d z x < 0 →
      F.u.d z (x+t • y) < 0 ∧ F.u.d z (x+t • y)-m.u.delta (x+t • y) < 0 := by
    by_cases h' : F.u.d z x < 0
    · exact ((hu.eventually_lt_const h').and (hd.eventually_lt_const h')).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ e => (h' e).elim
  filter_upwards [h₁,h₂,h₃] with t t₁ t₂ t₃
  exact ⟨t₁,t₂,t₃⟩

structure EdgeBlock {m : Twin} {H : Submodule ℝ X} (F : m.Field H) (z x y : X) : Prop where
  a : EdgeSample F z (-x) y
  b : EdgeSample F z (-x) (-y)
  c : EdgeSample F z x y
  d : EdgeSample F z x (-y)

theorem EdgeBlock.eventually (g : F.Good z) (hx : m.u.delta x = 0) (y : X) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, EdgeBlock F z x (t • y) := by
  have h : m.u.delta (-x) = 0 := by simp [hx]
  filter_upwards [EdgeSample.eventually g h y,EdgeSample.eventually g h (-y),
    EdgeSample.eventually g hx y,EdgeSample.eventually g hx (-y)] with t a b c d
  rw [smul_neg] at b d
  exact ⟨a,b,c,d⟩

theorem EdgePair.probe (e : EdgePair F x z w) (h : m.ParEdge l r) :
    ∃ y : X, ∃ L R : ℝ, 0 < L ∧ L < R ∧ m.u.delta y = m.v.s * L ∧
      m.v.delta y = R ∧ EdgeBlock F z x y ∧ EdgeBlock F w x y := by
  have hx : m.u.delta x = 0 := m.u.w_zero x (h.uw_zero e.mem)
  obtain ⟨a,_,ha⟩ := m.b_values 0 m.v.s
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,j,k⟩ := (hp.and ((EdgeBlock.eventually e.gz hx a).and
    (EdgeBlock.eventually e.gw hx a))).exists
  refine ⟨t • a,l*t,r*t,mul_pos h.lo ht,mul_lt_mul_of_pos_right h.hi ht,?_,?_,j,k⟩
  · rw [map_smul,smul_eq_mul,h.delta_u,ha]
    ring
  · rw [map_smul,smul_eq_mul,h.delta_v,ha]
    rcases m.v.sign with hs|hs <;> rw [hs] <;> ring

end MaxFive.Twin
end
end

/- BorderCarrier -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin

variable {m : Twin} {H : Submodule ℝ X} {F : m.Field H}
variable {x z w y : X} {l r : ℝ}

theorem EdgeSample.tangent (a : EdgeSample F z x y) (h : m.ParEdge l r) (g : F.Good z)
    (e : z ∈ m.W) (hx : x ∈ m.W) (hp : 0 < F.t.loss z (x+y)) : F.t.d z x = 0 := by
  obtain ⟨tz,he⟩ := F.t.loss_pos (h.nonneg e).1 hp
  have hn : F.t.d z x ≤ 0 := le_of_not_gt fun k => by
    linarith only [a.same k,hp,he]
  have p : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hd⟩ := (p.and ((F.t.jet g.t) x)).exists
  have hb := (h.nonneg (m.W.add_mem e (m.W.smul_mem t hx))).1
  rw [hd,tz,zero_add] at hb
  exact le_antisymm hn (nonneg_of_mul_nonneg_right hb ht)

structure EdgeTransfer {m : Twin} {H : Submodule ℝ X} (F : m.Field H) (x z w y : X) : Prop where
  left : m.T z = 0
  right : m.T w = 0
  ex : F.t.d z x = F.t.d w x
  ey : F.t.d z y = F.t.d w y

theorem EdgePair.transfer {a b : X} (e : EdgePair F x z w) (h : m.ParEdge l r)
    (s : EdgeSample F z a b) (t : EdgeSample F w a b) (ha : a ∈ m.W)
    (hp : 0 < F.t.loss z (a+b)) (he : F.t.loss z (a+b) = F.t.loss w (a+b)) :
    EdgeTransfer F a z w b := by
  obtain ⟨tz,tw,h₁⟩ := F.t.same_pos_loss (h.nonneg e.mz).1 (h.nonneg e.mw).1 hp he
  have h₂ := (s.tangent h e.gz e.mz ha hp).trans
    (t.tangent h e.gw e.mw ha (hp.trans_eq he)).symm
  refine ⟨tz,tw,h₂,?_⟩
  have hd := F.t.residue z w (a+b)
  rw [map_add,← F.t.residue,← F.t.residue] at hd
  linarith only [h₁,h₂,hd]

theorem EdgeTransfer.opposite (t : EdgeTransfer F x z w (-y)) :
    EdgeTransfer F x z w y := by
  refine ⟨t.left,t.right,t.ex,?_⟩
  linarith only [F.t.d_sum z y,F.t.d_sum w y,t.ey]

theorem EdgeTransfer.equal (t : EdgeTransfer F x z w y) : F.t.loss z (x+y) = F.t.loss w (x+y) := by
  rw [F.t.loss_at t.left,F.t.loss_at t.right]
  have hd := F.t.residue z w (x+y)
  rw [map_add,← F.t.residue,← F.t.residue,t.ex,t.ey,sub_self,sub_self,add_zero] at hd
  rw [sub_eq_zero.mp hd]

end MaxFive.Twin
end
end


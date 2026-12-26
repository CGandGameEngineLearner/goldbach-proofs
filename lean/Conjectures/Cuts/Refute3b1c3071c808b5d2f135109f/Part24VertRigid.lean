import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part01Base
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part02HorizontalLocal
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part10RectNegativeSamples
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part23EqualSingleDupRidge

/- VertRigid -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert

variable {m : Twin} (v : m.Vert)

lemma one_le_k (hp : 0 < v.k) : 1 ≤ v.k := by
  have h := v.odd_peak 0 0 1
  have g := v.odd_g 0 0 1
  rw [v.slope_zero hp] at h
  norm_num [H] at h g
  have e := rel_sub_le_rel_sub (m.u.g (v.pt 0 0 1)) (m.u.g (-v.pt 0 0 1))
  rw [g,rel_of_nonneg hp.le] at e
  linarith only [e,h]

lemma k_bound : 1 ≤ |v.k| := by
  rcases lt_or_gt_of_ne v.k_ne with hn|hp
  · rw [abs_of_neg hn,← v.flip_k]
    exact v.flip.one_le_k (by rw [v.flip_k];exact neg_pos.mpr hn)
  rw [abs_of_pos hp]
  exact v.one_le_k hp

private lemma ap_inside (hp : 0 < v.k) {a b c : ℝ} (hc : |c| < max |a| |b|)
    (hne : c ≠ v.H a b) : m.Ap (v.pt a b c) = max |a| |b| := by
  have h := v.odd_peak a b c
  have e := (le_abs_self c).trans hc.le
  rw [max_eq_left e,max_eq_left ((neg_le_abs c).trans hc.le),sub_self,
    v.slope_zero hp,mul_zero,zero_add] at h
  have hr := sub_eq_zero.mp h.symm
  have hh : m.u.g (v.pt a b c) ≤ 0 := by
    by_contra! hh
    have ht : 0 < m.u.g (-v.pt a b c) := by
      by_contra! hn
      rw [rel_of_nonpos hn,rel_of_nonneg hh.le] at hr
      exact hh.ne' hr
    rw [rel_of_nonneg hh.le,rel_of_nonneg ht.le] at hr
    exact (mul_ne_zero (sub_ne_zero.mpr hne) hp.ne')
      ((v.odd_g a b c).symm.trans (sub_eq_zero.mpr hr))
  have he := v.face.peak_on (v.pt_mem a b c)
  rw [v.peak_pt,max_eq_left e,rel_of_nonpos hh,add_zero] at he
  exact he.symm

private lemma ap_strip (hp : 0 < v.k) {a b c : ℝ} (hc : |c| < max |a| |b|) :
    m.Ap (v.pt a b c) = max |a| |b| := by
  by_cases h : c = v.H a b
  · obtain ⟨D,hD,_⟩ := m.shAp.jet (v.pt a b c)
    refine tendsto_nhds_unique (hD.tendsto (v.pt 0 0 1))
      ((tendsto_const_nhds (x := max |a| |b|)).congr' ?_)
    have ht : 0 < max |a| |b| - c := sub_pos.mpr ((le_abs_self c).trans_lt hc)
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with t ht₁ ht₂
    change 0 < t at ht₁
    simp only [v.pt_smul,v.pt_add,mul_zero,add_zero,mul_one]
    apply Eq.symm
    apply v.ap_inside hp
    · rw [abs_lt] at hc ⊢
      constructor <;> linarith only [hc.1,ht₁,ht₂]
    · linarith only [ht₁,h]
  exact v.ap_inside hp hc h

open Horizontal (coord)

def lift : Horizontal.Plane →ₗ[ℝ] X where
  toFun u := v.pt (u 0) (u 1) (u 2)
  map_add' _ _ := (v.pt_add _ _ _ _ _ _).symm
  map_smul' _ _ := (v.pt_smul _ _ _ _).symm

lemma lift_apply (u : Horizontal.Plane) : v.lift u = v.pt (u 0) (u 1) (u 2) := rfl

private theorem width_shallow : Shallow (fun u : Horizontal.Plane => max |u 0| |u 1|) := by
  convert ((Shallow.ridge (coord 0 + coord 1)).add (Shallow.ridge (coord 0 - coord 1))).mul
    (1/2) using 1
  funext u
  change max |u 0| |u 1| = 1/2 * (|u 0 + u 1| + |u 0 - u 1|)
  linarith only [half_abs_add_sub (u 0) (u 1)]

private lemma meets_strip (L : Form Horizontal.Plane) : ∃ u : Horizontal.Plane, |u 2| < max |u 0| |u 1| ∧ L u = 0 := by
  let p : Horizontal.Plane := ![1,0,0]
  let q : Horizontal.Plane := ![0,1,0]
  by_cases h : L p = 0
  · exact ⟨p,by norm_num [p],h⟩
  refine ⟨L p • q - L q • p,?_,?_⟩
  · apply lt_of_lt_of_le _ (le_max_right _ _)
    simpa [p,q] using abs_pos.mpr h
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]

theorem ap_pt (hp : 0 < v.k) (a b c : ℝ) :
    m.Ap (v.pt a b c) = max |a| |b| := by
  have ho : IsOpen {u : Horizontal.Plane | |u 2| < max |u 0| |u 1|} :=
    isOpen_lt (continuous_apply 2).abs ((continuous_apply 0).abs.max (continuous_apply 1).abs)
  have e := (m.shAp.comp v.lift).eq_of_open width_shallow ho
    (fun u hu => v.ap_strip hp hu) (fun l _ => meets_strip l)
  exact congrFun e ![a,b,c]

lemma x_shift (c a b z : ℝ) :
    v.C.x c 0 a b z = v.pt a b (z+v.H a b) + c • unit5 := by
  apply v.C.ext <;> simp [Chart.x,Chart.raw,pt,H,unit5] <;> ring

theorem ap_x (hp : 0 < v.k) (c a b z : ℝ) :
    m.Ap (v.C.x c 0 a b z) = c + max |a| |b| := by
  have e := v.face.peak_on (v.mem_x c a b z)
  rw [v.x_shift,peak5_shift,m.u.shift,v.face.peak_on (v.pt_mem _ _ _),v.ap_pt hp] at e
  rw [v.x_shift]
  linarith only [e]

theorem ap_pt_neg (hn : v.k < 0) (a b c : ℝ) :
    m.Ap (v.pt a b c) + m.u.g (v.pt a b c) = max |a| |b| := by
  have e := v.flip.ap_pt (by rw [v.flip_k];exact neg_pos.mpr hn) a b c
  rw [v.flip_pt,m.flip_Ap,v.face.sign,one_mul] at e
  exact e

theorem ap_x_neg (hn : v.k < 0) (c a b z : ℝ) :
    m.Ap (v.C.x c 0 a b z) + m.u.g (v.C.x c 0 a b z) = c + max |a| |b| := by
  have e := v.flip.ap_x (by rw [v.flip_k];exact neg_pos.mpr hn) c a b z
  rw [v.flip_x,m.flip_Ap,v.face.sign,one_mul] at e
  exact e

end MaxFive.Twin.Vert
end
end

/- VertSigns -/
section
noncomputable section
namespace MaxFive.Twin.Vert

variable {m : Twin} (v : m.Vert) {a b c : ℝ}

theorem H_bound (a b : ℝ) : |v.H a b| ≤ max |a| |b| :=
  OddData.spare_le v.C.diamond _ _

theorem g_hi (hp : 0 < v.k) (hd : max |a| |b| < c) :
    m.u.g (v.pt a b c) = c - max |a| |b| := by
  have h := v.face.peak_on (v.pt_mem a b c)
  rw [v.peak_pt,v.ap_pt hp,max_eq_right hd.le] at h
  have hg : 0 ≤ m.u.g (v.pt a b c) := by
    by_contra! ht
    rw [rel_of_nonpos ht.le] at h
    linarith only [h,hd]
  rw [rel_of_nonneg hg] at h
  linarith only [h]

theorem g_rev (hp : 0 < v.k) (hd : max |a| |b| < 1) :
    m.u.g (-v.pt a b (-1)) = 1 - max |a| |b| := by
  rw [v.pt_neg,neg_neg,v.g_hi hp (by simpa only [abs_neg] using hd),abs_neg,abs_neg]

theorem g_rev_pos (hp : 0 < v.k) (hd : max |a| |b| < 1) :
    0 < m.u.g (-v.pt a b (-1)) := by
  rw [v.g_rev hp hd]
  exact sub_pos.mpr hd

theorem g_lo (hp : 0 < v.k) (hd : max |a| |b| < 1) :
    m.u.g (v.pt a b (-1)) = 1 - max |a| |b| - (1+v.H a b)*v.k := by
  have h := v.odd_g a b (-1)
  rw [v.g_rev hp hd] at h
  linarith only [h]

theorem g_Z (hp : 0 < v.k) : m.u.g v.C.Z = 1 := by
  simpa [v.pt_pos] using v.g_hi hp (show max |(0:ℝ)| |(0:ℝ)| < 1 by norm_num)

theorem g_neg_Z (hp : 0 < v.k) : m.u.g (-v.C.Z) = 1 - v.k := by
  simpa [v.pt_minus,H] using v.g_lo hp (show max |(0:ℝ)| |(0:ℝ)| < 1 by norm_num)

theorem k_one (hp : 0 < v.k) (hz : m.u.g (-v.C.Z) = 0) : v.k = 1 :=
  (sub_eq_zero.mp ((v.g_neg_Z hp).symm.trans hz)).symm

private lemma H_strict (hne : |a| ≠ |b|) (hr : v.C.α < 1 ∨ 0 ≤ a ∨ |a| < |b|) :
    -max |a| |b| < v.H a b := by
  have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs a) v.C.alpha_nonneg
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs b) v.C.beta_nonneg
  rw [H]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [max_eq_right h.le]
    have h₃ := mul_le_mul_of_nonneg_right v.C.sum_le (abs_nonneg a)
    have h₄ := mul_pos (show 0 < 1-v.C.β by linarith only [v.C.beta_le_half]) (sub_pos.mpr h)
    linarith only [h₁,h₂,h₃,h₄]
  · rw [max_eq_left h.le]
    have h₃ := mul_le_mul_of_nonneg_right v.C.sum_le (abs_nonneg b)
    rcases hr with hr|hr|hr
    · have h₄ := mul_pos (sub_pos.mpr hr) (sub_pos.mpr h)
      linarith only [h₁,h₂,h₃,h₄]
    · have h₄ := mul_nonneg v.C.alpha_nonneg hr
      have h₅ := mul_nonneg v.C.alpha_nonneg (abs_nonneg b)
      linarith only [h₂,h₃,h₄,h₅,h]
    · exact False.elim (lt_asymm h hr)

theorem g_lo_neg (hp : 0 < v.k) (hd : max |a| |b| < 1) (hne : |a| ≠ |b|)
    (hs : 1 < v.k ∨ v.C.α < 1 ∨ 0 ≤ a ∨ |a| < |b|) :
    m.u.g (v.pt a b (-1)) < 0 := by
  rw [v.g_lo hp hd]
  have he := (abs_le.mp (v.H_bound a b)).1
  have hx : 0 < 1+v.H a b := by linarith only [he,hd]
  rcases hs with h|h
  · linarith only [he,mul_lt_mul_of_pos_left h hx]
  linarith only [v.H_strict hne h,mul_le_mul_of_nonneg_left (v.one_le_k hp) hx.le]

theorem g_lo_dup (hk : v.k = 1) (ha : v.C.α = 1) (hd : max |a| |b| < 1)
    (h : |b| ≤ -a) : m.u.g (v.pt a b (-1)) = 0 := by
  rw [v.g_lo (by rw [hk];exact zero_lt_one) hd,H,hk,ha,v.C.beta_zero ha,
    abs_of_nonpos (show a ≤ 0 by linarith only [h,abs_nonneg b]),max_eq_left h]
  ring

theorem g_rev_neg (hn : v.k < 0) (hd : max |a| |b| < 1) :
    m.u.g (-v.pt a b (-1)) < 0 := by
  have e := v.flip.g_rev_pos (by rw [v.flip_k];exact neg_pos.mpr hn) hd
  rw [v.flip_pt] at e
  exact neg_pos.mp e

theorem g_lo_pos (hn : v.k < 0) (hd : max |a| |b| < 1) (hne : |a| ≠ |b|)
    (hs : v.k < -1 ∨ v.C.α < 1 ∨ 0 ≤ a ∨ |a| < |b|) :
    0 < m.u.g (v.pt a b (-1)) := by
  have e := v.flip.g_lo_neg (by rw [v.flip_k];exact neg_pos.mpr hn) hd hne
    (by rw [v.flip_k,v.flip_alpha];exact hs.imp_left (fun h => by linarith only [h]))
  rw [v.flip_pt] at e
  exact neg_neg_iff_pos.mp e

end MaxFive.Twin.Vert
end
end

/- ParInteriorVertEven -/
section
noncomputable section
namespace MaxFive.Twin.Vert

variable {m : Twin} {v : m.Vert} {l t r a b c d u : ℝ} {x z : X}

lemma low_shape (v : m.Vert) (zero : ∀ x, m.v.b x = 0 → m.v.g x = 0)
    (hk : 0 < v.k) (e : max |a| |b| < 1) :
    m.N (v.low a b) - m.T (v.low a b) + m.α (v.low a b) =
      max |a| |b| + m.e * (1 - max |a| |b| - (1 + v.H a b)*v.k) := by
  have q := v.ap_pt hk a b (-1)
  rw [Ap,v.face.sign,zero _ (v.pt_mem _ _ _),mul_zero,sub_zero,mul_one,v.g_lo hk e] at q
  unfold low
  linarith only [q]

namespace Frame
variable (f : v.Frame)

lemma low_even (zero : ∀ x, m.v.b x = 0 → m.v.g x = 0)
    (hk : 0 < v.k) (e : f.Small a b) :
    m.N (v.low a b) - m.T (v.low a b) + (m.N (v.low (-a) (-b)) - m.T (v.low (-a) (-b))) -
      2*(m.N (v.low 0 0) - m.T (v.low 0 0)) = 2*(1-m.e)*max |a| |b| := by
  have i := v.low_shape zero hk (f.small_lt e)
  have j := v.low_shape zero hk (f.small_lt (f.small_neg e))
  have q := v.low_shape zero hk (f.small_lt f.small_zero)
  have p₀ : m.α (v.low a b) + m.α (v.low (-a) (-b)) = 2*m.α (v.low 0 0) := by
    rw [v.low_lin_neg,v.low_lin a b,map_add,map_sub]
    ring
  simp only [H,abs_neg,abs_zero,max_self] at i j q
  linear_combination i + j - 2*q - p₀

def revForm : Form X := f.ln - (2:ℝ) • m.shN.oddForm

lemma revForm_apply (e : f.Small a b) :
    f.revForm (v.tan a b) = m.N (-(v.low a b)) - m.N (-(v.low (-a) (-b))) := by
  let L := m.shN.oddForm
  have i := m.shN.oddForm_apply (v.low a b)
  have j := m.shN.oddForm_apply (v.low (-a) (-b))
  have p₀ : L (v.low a b) - L (v.low (-a) (-b)) = 2*L (v.tan a b) := by
    rw [v.low_lin_neg,v.low_lin a b,map_add,map_sub]
    ring
  unfold L at p₀
  rw [revForm,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  linarith only [f.n_diff e,i,j,p₀]

lemma high_form (h : m.ParBase l t r) (e : f.Regular a b) (hu : 0 < u)
    (i : m.N (v.low a b) = u) (j : m.T (v.low a b) = u)
    (i' : m.N (v.low (-a) (-b)) = 0) (j' : m.T (v.low (-a) (-b)) = 0)
    (p : m.N (-(v.low a b)) = 0 ∨ m.T (-(v.low a b)) = 0)
    (q : m.N (-(v.low (-a) (-b))) = 0 ∨ m.T (-(v.low (-a) (-b))) = 0) :
    (f.revForm (v.tan a b) = u ∧ m.T (-(v.low (-a) (-b))) = u) ∨
      (f.revForm (v.tan a b) = -u ∧ m.N (-(v.low (-a) (-b))) = u) := by
  rw [f.revForm_apply e.1]
  have ni := v.even_pair m.shN a b
  have ti := v.even_pair m.shT a b
  rw [i,i',f.n_center (f.small_neg e.1) i'] at ni
  rw [j,j',f.t_center (f.small_neg e.1) j'] at ti
  have g := h.nonneg (m.W.neg_mem (v.low_mem 0 0))
  rcases p with p|p <;> rcases q with q|q
  · exfalso
    linarith only [p,q,ni,g.2,hu]
  · right
    rw [f.n_rev_center e.1 p] at ni
    constructor <;> linarith only [ni,p]
  · left
    rw [f.n_rev_center (f.small_neg e.1) q] at ni
    rw [f.t_rev_center e.1 p] at ti
    constructor <;> linarith only [ni,ti,p,q]
  exfalso
  linarith only [p,q,ti,g.1,hu]

end Frame
end MaxFive.Twin.Vert
end
end

/- ParSliceDenseBase -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin.Vert

variable {W : Submodule ℝ X} {S : Finset (Form X)} {f : X → ℝ}

theorem regular_move {z d : X} (hz : z ∈ W) (hd : d ∈ W)
    (h : ∀ l ∈ S, l z = 0 → l d = 0 → ∀ w ∈ W, l w = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, GeneralPoint W S (z + t • d) := by
  have ha : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l ∈ S,
      l (z + t • d) = 0 → ∀ w ∈ W, l w = 0 := by
    refine (eventually_all_finset S).mpr fun l hl => ?_
    by_cases e : l z = 0
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      intro he
      rw [map_add,e,zero_add,map_smul,smul_eq_mul] at he
      exact h l hl e ((mul_eq_zero.mp he).resolve_left (show 0 < t from ht).ne')
    · filter_upwards [((Jet.lin (z := z) l).tendsto d).eventually_ne e] with t ht
      exact fun he => (ht he).elim
  exact ha.mono fun t ht => ⟨W.add_mem hz (W.smul_mem t hd),ht⟩

theorem free_profile (p : Profile W f) (hf : Invariant f) (hw : unit5 ∈ W) :
    ∃ q : Profile W f, ∀ l ∈ q.S, l unit5 = 0 := by
  classical
  let S := p.S.filter fun l => l unit5 = 0
  refine ⟨⟨p.K,p.P,S,p.core,?_⟩,fun l hl => (mem_filter.mp hl).2⟩
  intro z hz
  obtain ⟨t,ht⟩ := (regular_move (S := p.S) hz.mem hw fun l hl e h =>
    hz.regular l (mem_filter.mpr ⟨hl,h⟩) e).exists
  obtain ⟨Q,q⟩ := p.reg _ ht
  have hs (x : X) (r : ℝ) : f (x + r • unit5) = f x + r * 0 := by
    rw [hf,mul_zero,add_zero]
  obtain ⟨hP,hQ,_⟩ := q.toPairJet.shift p.core hs
  have hneg : -(z + t • unit5) = -z + (-t) • unit5 := by
    rw [neg_smul,neg_add]
  have pos := q.pos.shift (fun x => hs x (-t))
  have neg := q.neg.shift (fun x => hs x t)
  have val := q.pos_value
  have back := q.neg_value
  rw [hf,map_add,map_add,map_smul,map_smul,hP,hQ,smul_zero,add_zero,add_zero] at val
  rw [hneg,hf,map_add,map_add,map_smul,map_smul,hP,hQ,smul_zero,add_zero,add_zero] at back
  refine ⟨Q,⟨?_,?_,val,back⟩,fun e => q.pos_zero ?_,fun e => q.neg_zero ?_⟩
  · simpa [neg_smul] using pos
  · simpa [hneg,neg_smul] using neg
  · rw [hf,e]
  · rw [hneg,hf,e]

theorem free_field (m : Twin) :
    ∃ F : m.Field m.W, ∃ S : Finset (Form X),
      (∀ l ∈ S, l unit5 = 0) ∧ ∀ z, GeneralPoint m.W S z → F.Good z := by
  classical
  have hw : unit5 ∈ m.W := m.v.b_unit
  obtain ⟨n,hn⟩ := free_profile (m.shN.profile m.W) m.invN hw
  obtain ⟨t,ht⟩ := free_profile (m.shT.profile m.W) m.invT hw
  obtain ⟨u,hu⟩ := free_profile (m.u.sh.profile m.W) m.u.shift hw
  obtain ⟨v,hv⟩ := free_profile (m.v.sh.profile m.W) m.v.shift hw
  let S := n.S ∪ t.S ∪ u.S ∪ v.S
  refine ⟨⟨n,t,u,v⟩,S,?_,fun z h => ?_⟩
  · intro l hl
    simp only [S,mem_union] at hl
    rcases hl with ((e|e)|e)|e
    · exact hn l e
    · exact ht l e
    · exact hu l e
    · exact hv l e
  · exact ⟨h.mono (by intro a ha; simp [S,ha]),h.mono (by intro a ha; simp [S,ha]),
      h.mono (by intro a ha; simp [S,ha]),h.mono (by intro a ha; simp [S,ha])⟩

end MaxFive.Twin.Vert
end
end

/- ParSliceDense -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert

variable {m : Twin} (v : m.Vert)

def flatMap : ℝ × ℝ →ₗ[ℝ] X where
  toFun u := v.pt u.1 u.2 0
  map_add' u w := by simpa using (v.pt_add u.1 u.2 0 w.1 w.2 0).symm
  map_smul' r u := by simpa using (v.pt_smul r u.1 u.2 0).symm

theorem plane_move {S : Finset (Form X)} (hs : ∀ l ∈ S, l unit5 = 0)
    {d : X} (hd : GeneralPoint (LinearMap.range v.flatMap) S d) (a b : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, GeneralPoint m.W S (v.pt a b (-1) + t • d) := by
  have hw : d ∈ m.W := by
    obtain ⟨u,rfl⟩ := hd.mem
    exact v.pt_mem u.1 u.2 0
  refine regular_move (v.pt_mem _ _ _) hw fun l hl e f w hw => ?_
  obtain ⟨c,δ,i,j,z,rfl⟩ := v.C.x_surjective w
  have hδ := (v.mem_iff c δ i j z).mp hw
  subst δ
  let r := z + v.C.α*i + v.C.β*j
  have h₀ : l (v.pt (i+r*a) (j+r*b) 0) = 0 :=
    hd.regular l hl f _ ⟨(i+r*a,j+r*b),rfl⟩
  have E : v.C.x c 0 i j z = c • unit5 +
      v.pt (i+r*a) (j+r*b) 0 + (-r) • v.pt a b (-1) := by
    apply v.C.ext <;>
      simp [v.pt_raw,Chart.x,Chart.raw,unit5,r] <;> ring
  rw [E,map_add,map_add,map_smul,map_smul,h₀,e,hs l hl,smul_zero,smul_zero,add_zero,add_zero]

theorem dense_field :
    ∃ F : m.Field m.W, ∀ (a b : ℝ) {U : Set (ℝ × ℝ)}, U ∈ 𝓝 (a,b) →
      ∃ i j : ℝ, (i,j) ∈ U ∧ F.Good (v.pt i j (-1)) ∧ F.Good (v.pt (-i) (-j) (-1)) := by
  obtain ⟨F,S,hs,hg⟩ := free_field m
  obtain ⟨d,hd⟩ := GeneralPoint.exists_for (LinearMap.range v.flatMap) S
  obtain ⟨⟨i,j⟩,rfl⟩ := hd.mem
  refine ⟨F,fun a b U hu => ?_⟩
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he : Tendsto (fun t : ℝ => (a,b) + t • (i,j)) (𝓝[>] 0) (𝓝 (a,b)) := by
    simpa using (tendsto_const_nhds (x := (a,b))).add (ht.smul (tendsto_const_nhds (x := (i,j))))
  obtain ⟨t,h₀,h₁,h₂⟩ := ((he.eventually hu).and
    ((v.plane_move hs hd a b).and (v.plane_move hs hd.neg (-a) (-b)))).exists
  refine ⟨a+t*i,b+t*j,h₀,hg _ ?_,hg _ ?_⟩
  · change GeneralPoint m.W S (v.pt a b (-1) + t • v.pt i j 0) at h₁
    simpa only [v.pt_smul,v.pt_add,mul_zero,add_zero] using h₁
  · change GeneralPoint m.W S (v.pt (-a) (-b) (-1) + t • (-v.pt i j 0)) at h₂
    simpa only [v.pt_neg,v.pt_smul,v.pt_add,neg_zero,mul_zero,add_zero,mul_neg,neg_add] using h₂

end MaxFive.Twin.Vert
end
end

/- VertPeak -/
section
noncomputable section
namespace MaxFive.Twin.Vert

variable {m : Twin} (v : m.Vert) {a b : ℝ}

private theorem five (j : Fin 5) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
  fin_cases j <;> decide

theorem peak_P_smul (h : |b| < |a|) (r : ℝ) :
    peakJet (v.pt a b (-1)) (r • v.y) = r*v.d := by
  obtain ⟨i,hi,he⟩ := peakJet_at (v.pt a b (-1)) (r • v.y)
  change v.pt a b (-1) i = peak5 (v.pt a b (-1)) at hi
  rw [v.peak_pt,max_eq_left h.le,max_eq_left (show -1 ≤ |a| by linarith [abs_nonneg a])] at hi
  rw [he,Pi.smul_apply,smul_eq_mul]
  obtain ⟨j,rfl⟩ := v.C.π.surjective i
  rcases five j with rfl|rfl|rfl|rfl|rfl
  · rw [v.y0]
  · rw [v.y1]
  · rw [v.pt2] at hi
    linarith only [hi,h,le_abs_self b]
  · rw [v.pt3] at hi
    linarith only [hi,h,neg_le_abs b]
  · rw [v.pt4] at hi
    linarith only [hi,abs_nonneg a]

theorem peak_Q_smul (h : |a| < |b|) (r : ℝ) :
    peakJet (v.pt a b (-1)) (r • v.y) = 0 := by
  obtain ⟨i,hi,he⟩ := peakJet_at (v.pt a b (-1)) (r • v.y)
  change v.pt a b (-1) i = peak5 (v.pt a b (-1)) at hi
  rw [v.peak_pt,max_eq_right h.le,max_eq_left (show -1 ≤ |b| by linarith [abs_nonneg b])] at hi
  rw [he,Pi.smul_apply,smul_eq_mul]
  obtain ⟨j,rfl⟩ := v.C.π.surjective i
  rcases five j with rfl|rfl|rfl|rfl|rfl
  · rw [v.pt0] at hi
    linarith only [hi,h,le_abs_self a]
  · rw [v.pt1] at hi
    linarith only [hi,h,neg_le_abs a]
  · rw [v.y2,mul_zero]
  · rw [v.y3,mul_zero]
  · rw [v.y4,mul_zero]

theorem peak_rev_smul (hd : max |a| |b| < 1) (r : ℝ) :
    peakJet (-v.pt a b (-1)) (r • v.y) = 0 := by
  obtain ⟨i,hi,he⟩ := peakJet_at (-v.pt a b (-1)) (r • v.y)
  change (-v.pt a b (-1)) i = peak5 (-v.pt a b (-1)) at hi
  rw [v.peak_rev,neg_neg,max_eq_right hd.le,Pi.neg_apply] at hi
  rw [he,Pi.smul_apply,smul_eq_mul]
  obtain ⟨j,rfl⟩ := v.C.π.surjective i
  rcases five j with rfl|rfl|rfl|rfl|rfl
  · rw [v.pt0] at hi
    linarith only [hi,(max_lt_iff.mp hd).1,neg_le_abs a]
  · rw [v.pt1] at hi
    linarith only [hi,(max_lt_iff.mp hd).1,le_abs_self a]
  · rw [v.y2,mul_zero]
  · rw [v.y3,mul_zero]
  · rw [v.y4,mul_zero]

theorem peak_P (h : |b| < |a|) : peakJet (v.pt a b (-1)) v.y = v.d := by
  simpa using v.peak_P_smul h 1

theorem peak_P_neg (h : |b| < |a|) : peakJet (v.pt a b (-1)) (-v.y) = -v.d := by
  simpa using v.peak_P_smul h (-1)

theorem peak_Q (h : |a| < |b|) : peakJet (v.pt a b (-1)) v.y = 0 := by
  simpa using v.peak_Q_smul h 1

theorem peak_Q_neg (h : |a| < |b|) : peakJet (v.pt a b (-1)) (-v.y) = 0 := by
  simpa using v.peak_Q_smul h (-1)

theorem peak_rev_zero (hd : max |a| |b| < 1) : peakJet (-v.pt a b (-1)) v.y = 0 := by
  simpa using v.peak_rev_smul hd 1

theorem peak_rev_zero_neg (hd : max |a| |b| < 1) : peakJet (-v.pt a b (-1)) (-v.y) = 0 := by
  simpa using v.peak_rev_smul hd (-1)

end MaxFive.Twin.Vert
end
end

/- ParInteriorVertPulse -/
section
noncomputable section
namespace MaxFive.Twin.Vert
open ParSlope

variable {m : Twin} {v : m.Vert} {l t r a b c d : ℝ} {x z : X}

structure Wide (axis : m.Vert) (l t r : ℝ) : Prop extends m.ParBase l t r where
  lo : 0 < t
  hi : t < r
  ne : l ≠ 0
  zero : ∀ x, m.v.b x = 0 → m.v.g x = 0
  hk : 0 < axis.k
  hs : 1 < axis.k ∨ axis.C.α < 1

structure Swing (x y u w : ℝ) : Prop where
  ne : x ≠ u
  sum : x+y = u+w

namespace Swing
variable {x y u w : ℝ} (h : Swing x y u w)
include h

lemma symm : Swing u w x y := ⟨h.ne.symm,h.sum.symm⟩

lemma active (a : 0 ≤ u) (b : 0 ≤ w) : x ≠ 0 ∨ y ≠ 0 := by
  by_contra! e
  apply h.ne
  linarith only [h.sum,a,b,e.1,e.2]

lemma other {i j p q : ℝ} (a : x+i = u+p) (b : y+j = w+q) : Swing i j p q :=
  ⟨fun e => h.ne (by linarith only [a,e]),by linarith only [a,b,h.sum]⟩

end Swing

namespace Frame
variable (f : v.Frame)

def Sample (a b : ℝ) := f.Regular a b ∧ |a| ≠ |b|

def Separate (a b c d : ℝ) := f.Sample a b ∧ f.Sample c d ∧
  peakJet (v.low a b) v.y ≠ peakJet (v.low c d) v.y

lemma sepPQ (e : f.Regular a b) (e' : f.Regular c d) (p : |b| < |a|) (q : |c| < |d|) :
    f.Separate a b c d := by
  refine ⟨⟨e,p.ne'⟩,⟨e',q.ne⟩,?_⟩
  rw [low,low,v.peak_P p,v.peak_Q q]
  exact v.d_ne

lemma sep_symm (e : f.Separate a b c d) : f.Separate c d a b :=
  ⟨e.2.1,e.1,e.2.2.symm⟩

lemma sample_neg (e : f.Sample a b) : f.Sample (-a) (-b) :=
  ⟨f.regular_neg e.1,by simpa only [abs_neg] using e.2⟩

lemma sample_peak (e : f.Sample a b) :
    peakJet (v.low a b) v.y + peakJet (v.low a b) (-v.y) = 0 := by
  rcases lt_or_gt_of_ne e.2 with p|p
  · rw [low,v.peak_Q p,v.peak_Q_neg p,add_zero]
  rw [low,v.peak_P p,v.peak_P_neg p,add_neg_cancel]

lemma sample_same (e : f.Sample a b) :
    peakJet (v.low (-a) (-b)) v.y = peakJet (v.low a b) v.y := by
  rcases lt_or_gt_of_ne e.2 with p|p
  · rw [low,low,v.peak_Q p,v.peak_Q (by simpa only [abs_neg] using p)]
  rw [low,low,v.peak_P p,v.peak_P (by simpa only [abs_neg] using p)]

lemma ap_sums (e : f.Regular a b) (e' : f.Regular c d) :
    f.F.ap (v.low a b) v.y + f.F.ap (v.low (-a) (-b)) v.y =
    f.F.ap (v.low c d) v.y + f.F.ap (v.low (-c) (-d)) v.y := by
  simp only [Field.ap]
  linear_combination f.n_sum e - f.n_sum e' - f.t_sum e + f.t_sum e' -
    m.e * m.u.s * (f.u_sum e - f.u_sum e') -
    m.f * m.v.s * (f.v_sum e - f.v_sum e')

lemma am_sums (e : f.Regular a b) (e' : f.Regular c d) :
    f.F.am (v.low a b) v.y + f.F.am (v.low (-a) (-b)) v.y =
    f.F.am (v.low c d) v.y + f.F.am (v.low (-c) (-d)) v.y := by
  linarith only [f.ap_sums e e',f.F.par_ap_sub e.2.1 v.y,f.F.par_ap_sub e.2.2 v.y,
    f.F.par_ap_sub e'.2.1 v.y,f.F.par_ap_sub e'.2.2 v.y]

end Frame

namespace Wide
variable (h : v.Wide l t r) {f : v.Frame}
include h

lemma low_bit (e : f.Sample a b) : f.F.AtBit (v.low a b) 0 :=
  ⟨e.1.2.1,.inl ⟨rfl,v.g_lo_neg h.hk (f.reg_lt e.1) e.2
    (h.hs.imp_right (fun k => .inl k))⟩,h.zero _ (v.low_mem _ _)⟩

lemma high_bit (e : f.Regular a b) : f.F.AtBit (-(v.low a b)) 1 :=
  ⟨e.2.1.neg,.inr ⟨rfl,v.g_rev_pos h.hk (f.reg_lt e)⟩,h.zero _ (m.W.neg_mem (v.low_mem _ _))⟩

lemma low_switch (e : f.Sample a b) :
    0 < f.F.parX r (v.low a b) v.y ∧ f.F.parY r (v.low a b) v.y < r := by
  have k := h.low_bit e
  have i := f.F.par_nonneg h.toParBase k.good v.y
  have j := f.F.par_nonneg h.toParBase k.good (-v.y)
  rw [f.F.bit_balance h.toParBase k,v.y_b,mul_one,mul_zero,sub_zero,
    f.F.par_rise h.toParBase v.y_b] at i
  rw [f.F.bit_balance h.toParBase k,map_neg,v.y_b,mul_neg_one,mul_zero,sub_zero,
    f.F.par_fall h.toParBase v.y_b] at j
  exact ⟨rise_pos (by linarith only [i,h.lo]),rise_lt h.pos (by linarith only [j,h.hi])⟩

lemma low_plus (e : f.Sample a b) (s : m.v.s = 1) :
    f.F.t.loss (v.low a b) v.y =
      f.F.ap (v.low a b) v.y + f.F.v.d (v.low a b) v.y - peakJet (v.low a b) v.y ∧
    f.F.t.loss (v.low a b) v.y + f.F.t.loss (v.low a b) (-v.y) =
      2 * f.F.parK v.y + f.F.v.d (v.low a b) v.y := by
  obtain ⟨i,j⟩ := h.low_switch e
  rw [Field.parX] at i
  rw [Field.parY] at j
  have p : 0 < f.F.v.d (v.low a b) v.y := by
    rw [f.F.par_vd h.toParBase v.y_b,s,one_mul]
    linarith only [i]
  have n : f.F.v.d (v.low a b) (-v.y) < 0 := by
    rw [f.F.par_vd_neg h.toParBase v.y_b,s,one_mul]
    linarith only [j]
  have k := f.F.bit_plus h.toParBase (h.low_bit e) v.y
  have u := f.sample_peak e
  rw [zero_mul,s,one_mul,rel_of_nonneg p.le] at k
  rw [f.F.bit_plus_sum h.toParBase (h.low_bit e),zero_mul,s,one_mul,
    rel_of_nonneg p.le,rel_of_nonpos n.le] at u
  constructor <;> linarith only [k,u]

lemma low_minus (e : f.Sample a b) (s : m.v.s = -1) :
    f.F.n.loss (v.low a b) v.y =
      peakJet (v.low a b) v.y - f.F.am (v.low a b) v.y +
        (f.F.v.d (v.low a b) v.y - m.v.delta v.y) ∧
    f.F.n.loss (v.low a b) v.y + f.F.n.loss (v.low a b) (-v.y) =
      f.F.v.d (v.low a b) v.y - m.v.delta v.y - 2 * f.F.parK v.y := by
  obtain ⟨i,j⟩ := h.low_switch e
  rw [Field.parX] at i
  rw [Field.parY] at j
  have p : 0 < f.F.v.d (v.low a b) v.y - m.v.delta v.y := by
    rw [f.F.par_vminus h.toParBase v.y_b,s,neg_one_mul]
    linarith only [i]
  have n : f.F.v.d (v.low a b) (-v.y) - m.v.delta (-v.y) < 0 := by
    rw [f.F.par_vminus_neg h.toParBase v.y_b,s,neg_one_mul]
    linarith only [j]
  have k := f.F.bit_minus h.toParBase (h.low_bit e) v.y
  have u := f.sample_peak e
  rw [zero_mul,s,neg_one_mul,rel_of_nonneg p.le] at k
  rw [f.F.bit_minus_sum h.toParBase (h.low_bit e),zero_mul,s,neg_one_mul,
    rel_of_nonneg p.le,rel_of_nonpos n.le] at u
  constructor <;> linarith only [k,u]

end Wide
end MaxFive.Twin.Vert
end
end

/- ParInteriorVertScalar -/
section
noncomputable section
namespace MaxFive.Twin.Vert

variable {K x x' y y' : ℝ}

lemma rel_far (s : x+x'=y+y') (l : rel (-x)+rel (-x') < rel (-y)+rel (-y')) :
    (y < 0 ∧ 0 < y' ∧ y < x ∧ x < y') ∨ (y' < 0 ∧ 0 < y ∧ y' < x ∧ x < y) := by
  have h₁ := rel_nonneg (-x)
  have h₂ := rel_nonneg (-x')
  have h₃ := le_rel (-x)
  have h₄ := le_rel (-x')
  rcases le_total y 0 with a|a <;> rcases le_total y' 0 with b|b
  · rw [rel_of_nonneg (neg_nonneg.mpr a),rel_of_nonneg (neg_nonneg.mpr b)] at l
    linarith
  · rw [rel_of_nonneg (neg_nonneg.mpr a),rel_of_nonpos (neg_nonpos.mpr b)] at l
    left
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rw [rel_of_nonpos (neg_nonpos.mpr a),rel_of_nonneg (neg_nonneg.mpr b)] at l
    right
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rw [rel_of_nonpos (neg_nonpos.mpr a),rel_of_nonpos (neg_nonpos.mpr b)] at l
    linarith

lemma rel_gap (s : x+x'=y+y') (l : rel (-x)+rel (-x') < rel (-y)+rel (-y')) :
    |x-x'| < |y-y'| := by
  rcases rel_far s l with h|h
  · rw [abs_of_neg (show y-y' < 0 by linarith [h.1,h.2.1]),abs_lt]
    constructor <;> linarith [h.2.2.1,h.2.2.2]
  rw [abs_of_pos (show 0 < y-y' by linarith [h.1,h.2.1]),abs_lt]
  constructor <;> linarith [h.2.2.1,h.2.2.2]

lemma rel_same (s : x+x'=y+y') (l : rel (-x)+rel (-x') < rel (-y)+rel (-y')) (K : ℝ) :
    rel (x-2*K)+rel (x'-2*K) ≤ rel (y-2*K)+rel (y'-2*K) := by
  by_contra! h
  have b := rel_gap s l
  have a := rel_gap (x := 2*K-y) (x' := 2*K-y') (y := 2*K-x) (y' := 2*K-x')
    (by linarith only [s]) (by simpa only [neg_sub] using h)
  rw [show 2*K-y-(2*K-y') = y'-y by ring,show 2*K-x-(2*K-x') = x'-x by ring,
    abs_sub_comm y' y,abs_sub_comm x' x] at a
  exact (not_lt_of_ge b.le) a

private lemma no_three_aux (a : y < 0 ∧ 0 < y' ∧ y < x ∧ x < y')
    (j₁ : rel (-x)+rel (x-2*K) = rel (-y)+rel (y-2*K))
    (j₂ : rel (-x)+rel (x-2*K) = rel (-y')+rel (y'-2*K)) : False := by
  have i := rel_nonneg (y-2*K)
  have j := le_rel (y'-2*K)
  rw [rel_of_nonneg (neg_nonneg.mpr a.1.le)] at j₁
  rw [rel_of_nonpos (neg_nonpos.mpr a.2.1.le)] at j₂
  rcases le_total (x-2*K) 0 with h|h
  · rw [rel_of_nonpos h] at j₁
    rcases le_total x 0 with e|e
    · rw [rel_of_nonneg (neg_nonneg.mpr e)] at j₁
      linarith [a.2.2.1]
    rw [rel_of_nonpos (neg_nonpos.mpr e)] at j₁
    linarith [a.1]
  rw [rel_of_nonneg h] at j₂
  rcases le_total x 0 with e|e
  · rw [rel_of_nonneg (neg_nonneg.mpr e)] at j₂
    linarith [a.2.1]
  rw [rel_of_nonpos (neg_nonpos.mpr e)] at j₂
  linarith [a.2.2.2]

lemma no_three (s : x+x'=y+y') (l : rel (-x)+rel (-x') < rel (-y)+rel (-y'))
    (j₁ : rel (-x)+rel (x-2*K) = rel (-y)+rel (y-2*K))
    (j₂ : rel (-x)+rel (x-2*K) = rel (-y')+rel (y'-2*K)) : False := by
  rcases rel_far s l with e|e
  · exact no_three_aux e j₁ j₂
  exact no_three_aux e j₂ j₁

end MaxFive.Twin.Vert
end
end

/- ParSliceTan -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} (f : v.Frame) {A L : Form X} {a b : ℝ}

/-- An equality on the regular set extends to its neighborhood. In directions
on which the right side is constant, the linear left side vanishes. -/
private theorem steady (A : Form X) (hs : f.Small a b) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g)
    (h : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), f.Regular z.1 z.2 → A (v.tan z.1 z.2) = g z)
    (i j : ℝ) (e : ∀ t : ℝ, g (a+t*i,b+t*j) = g (a,b)) :
    A (v.tan i j) = 0 := by
  have hc : Continuous fun z : ℝ × ℝ => A (v.tan z.1 z.2) :=
    A.continuous_of_finiteDimensional.comp v.tan_cont
  have all : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), A (v.tan z.1 z.2) = g z := by
    filter_upwards [f.small_near hs,eventually_eventually_nhds.mpr h] with z small he
    by_contra hn
    have ne : ∀ᶠ w : ℝ × ℝ in 𝓝 z, A (v.tan w.1 w.2) - g w ≠ 0 :=
      (hc.sub hg).continuousAt.eventually_ne (sub_ne_zero.mpr hn)
    obtain ⟨u,w,⟨hw,nw⟩,r⟩ := f.dense small (inter_mem he ne)
    exact nw (sub_eq_zero.mpr (hw r))
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs' : Tendsto (fun t : ℝ => (a,b) + t • (i,j)) (𝓝[>] 0) (𝓝 (a,b)) := by
    simpa using (tendsto_const_nhds (x := (a,b))).add (ht.smul_const (i,j))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,h₁⟩ := (hp.and (hs'.eventually all)).exists
  change A (v.tan (a+t*i) (b+t*j)) = g (a+t*i,b+t*j) at h₁
  rw [← v.tan_add,← v.tan_smul,map_add,map_smul,smul_eq_mul,e,all.self_of_nhds] at h₁
  exact (mul_eq_zero.mp (add_eq_left.mp h₁)).resolve_left ht.ne'

private theorem van (hs : f.Small a b)
    (h : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), f.Regular z.1 z.2 → A (v.tan z.1 z.2) = 0)
    (i j : ℝ) : A (v.tan i j) = 0 :=
  f.steady A hs (g := fun _ => 0) continuous_const h i j (fun _ => rfl)

private theorem pos_on (h : ∃ a b, L (v.tan a b) ≠ 0) (hs : f.Small a b)
    (P : ℝ → ℝ → Prop) (hp : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), P z.1 z.2)
    (hn : ∀ i j, P i j → P (-i) (-j)) :
    ∃ i j, f.Regular i j ∧ P i j ∧ 0 < L (v.tan i j) := by
  by_contra! bad
  obtain ⟨i,j,ne⟩ := h
  apply ne
  refine f.van hs ?_ i j
  filter_upwards [hp] with z hz
  intro r
  have e := bad _ _ (f.regular_neg r) (hn _ _ hz)
  rw [← v.tan_neg,map_neg] at e
  exact le_antisymm (bad _ _ r hz) (neg_nonpos.mp e)

theorem tan_pos (h : ∃ a b, L (v.tan a b) ≠ 0) :
    (∃ a b, f.Regular a b ∧ |b| < |a| ∧ 0 < L (v.tan a b)) ∧
    (∃ a b, f.Regular a b ∧ |a| < |b| ∧ 0 < L (v.tan a b)) := by
  have k := half_pos f.pos
  have l := half_lt_self f.pos
  have e : |(0:ℝ)| < |f.δ/2| := by rwa [abs_zero,abs_of_pos k]
  constructor
  · refine f.pos_on h (a := f.δ/2) (b := 0) ?_ (fun a b => |b| < |a|) ?_
      (by intro i j; simp only [abs_neg]; exact id)
    · exact max_lt (by rwa [abs_of_pos k]) (by rw [abs_zero]; exact f.pos)
    · exact continuous_snd.abs.continuousAt.eventually_lt continuous_fst.abs.continuousAt e
  · refine f.pos_on h (a := 0) (b := f.δ/2) ?_ (fun a b => |a| < |b|) ?_
      (by intro i j; simp only [abs_neg]; exact id)
    · exact max_lt (by rw [abs_zero]; exact f.pos) (by rwa [abs_of_pos k])
    · exact continuous_fst.abs.continuousAt.eventually_lt continuous_snd.abs.continuousAt e

theorem tan_rigid (h : ∃ a b, L (v.tan a b) ≠ 0) {c : ℝ}
    (e : ∀ {a b}, f.Regular a b → |a| ≠ |b| → 0 < L (v.tan a b) →
      A (v.tan a b) = c * max |a| |b|) : c = 0 := by
  obtain ⟨⟨a,b,r,p,j⟩,⟨d,k,s,q,i⟩⟩ := f.tan_pos h
  have hc : Continuous fun z : ℝ × ℝ => L (v.tan z.1 z.2) :=
    L.continuous_of_finiteDimensional.comp v.tan_cont
  have h₂ : A (v.tan 0 1) = 0 := by
    refine f.steady A r.1 (g := fun z => c * |z.1|)
      (continuous_const.mul continuous_fst.abs) ?_ 0 1 (by intro t; simp)
    have hn : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), |z.2| < |z.1| :=
      continuous_snd.abs.continuousAt.eventually_lt continuous_fst.abs.continuousAt p
    filter_upwards [hn,hc.continuousAt.eventually_const_lt j] with z hz hj
    intro w
    rw [e w hz.ne' hj,max_eq_left hz.le]
  have h₁ : A (v.tan 1 0) = 0 := by
    refine f.steady A s.1 (g := fun z => c * |z.2|)
      (continuous_const.mul continuous_snd.abs) ?_ 1 0 (by intro t; simp)
    have hn : ∀ᶠ z : ℝ × ℝ in 𝓝 (d,k), |z.1| < |z.2| :=
      continuous_fst.abs.continuousAt.eventually_lt continuous_snd.abs.continuousAt q
    filter_upwards [hn,hc.continuousAt.eventually_const_lt i] with z hz hi
    intro w
    rw [e w hz.ne hi,max_eq_right hz.le]
  have g := e r p.ne' j
  rw [v.tan_lin,map_add,map_smul,map_smul,h₁,h₂,smul_zero,smul_zero,add_zero,max_eq_left p.le] at g
  exact (mul_eq_zero.mp g.symm).resolve_right ((abs_nonneg _).trans_lt p).ne'

theorem tan_same (h : ∃ a b, L (v.tan a b) ≠ 0)
    (e : ∀ {a b}, f.Regular a b → |a| ≠ |b| → 0 < L (v.tan a b) →
      |A (v.tan a b)| = L (v.tan a b)) :
    (∀ a b, A (v.tan a b) = L (v.tan a b)) ∨ ∀ a b, A (v.tan a b) = -L (v.tan a b) := by
  obtain ⟨a,b,r,p,j⟩ := (f.tan_pos h).1
  have hn : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), |z.2| < |z.1| :=
    continuous_snd.abs.continuousAt.eventually_lt continuous_fst.abs.continuousAt p
  have hc : Continuous fun z : ℝ × ℝ => L (v.tan z.1 z.2) :=
    L.continuous_of_finiteDimensional.comp v.tan_cont
  have ha : Continuous fun z : ℝ × ℝ => A (v.tan z.1 z.2) :=
    A.continuous_of_finiteDimensional.comp v.tan_cont
  have ne : A (v.tan a b) ≠ 0 := abs_pos.mp (by rw [e r p.ne' j]; exact j)
  rcases lt_or_gt_of_ne ne with k|k
  · right
    have van' : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), f.Regular z.1 z.2 → (A+L) (v.tan z.1 z.2) = 0 := by
      filter_upwards [hn,hc.continuousAt.eventually_const_lt j,
        ha.continuousAt.eventually_lt_const k] with z hz hj hk
      intro w
      rw [LinearMap.add_apply,← e w hz.ne' hj,abs_of_neg hk,add_neg_cancel]
    intro i j
    exact eq_neg_of_add_eq_zero_left (f.van r.1 van' i j)
  · left
    have van' : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), f.Regular z.1 z.2 → (A-L) (v.tan z.1 z.2) = 0 := by
      filter_upwards [hn,hc.continuousAt.eventually_const_lt j,
        ha.continuousAt.eventually_const_lt k] with z hz hj hk
      intro w
      rw [LinearMap.sub_apply,← e w hz.ne' hj,abs_of_pos hk,sub_self]
    exact fun i j => sub_eq_zero.mp (f.van r.1 van' i j)

end MaxFive.Twin.Vert.Frame
end
end

/- VertRise -/
section
noncomputable section
namespace MaxFive.Twin

namespace ParSlope

/-- Equal clipped increments have not saturated if their inputs have
strictly interior mean. -/
theorem rise_inj_of_sum {r X Y : ℝ} (h : 0 < X+Y) (k : X+Y < 2*r)
    (e : rise r X = rise r Y) : rise r X = (X+Y)/2 := by
  have hr : 0 < r := by linarith only [h,k]
  have hp : 0 < rise r X := by
    rcases lt_or_ge 0 X with hx|hx
    · rw [rise_min hx];exact lt_min hr hx
    have hy : 0 < Y := by linarith only [h,hx]
    rw [e,rise_min hy];exact lt_min hr hy
  have hl : rise r X < r := by
    rcases lt_or_ge X r with hx|hx
    · rw [rise_rel hx]
      exact max_lt hr hx
    have hy : Y < r := by linarith only [k,hx]
    rw [e,rise_rel hy]
    exact max_lt hr hy
  have hx := (rise_rel (rise_lt hr hl)).trans (rel_of_nonneg (rise_pos hp).le)
  have hy := (rise_rel (rise_lt hr (e ▸ hl : rise r Y < r))).trans
    (rel_of_nonneg (rise_pos (e ▸ hp : 0 < rise r Y)).le)
  linarith only [hx,hy,e]

end ParSlope

namespace Field
variable {m : Twin} (F : m.Field m.W) {l t r : ℝ} {z y : X}

theorem high_total (h : m.ParBase l t r) (k : F.AtBit z 1) (hy : m.v.b y = 1)
    (lo : 0 < t) (hi : t < r) (ne : l ≠ 0) (hk : F.v.K y = t-r/2) :
    0 < F.total z y ∨ 0 < F.total z (-y) := by
  by_contra! hz
  have hp := le_antisymm hz.1 (F.par_nonneg h k.good y)
  have hn := le_antisymm hz.2 (F.par_nonneg h k.good (-y))
  rw [F.bit_balance h k,F.par_rise h hy,hy] at hp
  rw [F.bit_balance h k,F.par_fall h hy,map_neg,hy] at hn
  have e : F.parX r z y + F.parY r z y = 2*t := by rw [parX,parY,hk];ring
  have f : ParSlope.rise r (F.parX r z y) = ParSlope.rise r (F.parY r z y) := by
    linarith only [hp,hn]
  have c := ParSlope.rise_inj_of_sum (by linarith only [e,lo] :
    0 < F.parX r z y + F.parY r z y) (by linarith only [e,hi]) f
  exact ne (by linarith only [c,hp,e])

end Field
end MaxFive.Twin
end
end

/- ParInteriorVert -/
section
noncomputable section
namespace MaxFive.Twin.Vert

variable {m : Twin} {v : m.Vert} {l t r a b c d : ℝ} {x z : X} {g : X → ℝ}
  {f : v.Frame} {p : Profile m.W g}

def pulse (v : m.Vert) (p : Profile m.W g) (a b : ℝ) (y : X) :=
  p.loss (v.low a b) y + p.loss (v.low (-a) (-b)) y

def motion (v : m.Vert) (p : Profile m.W g) (a b c d : ℝ) :=
  Swing (v.pulse p a b v.y) (v.pulse p a b (-v.y))
    (v.pulse p c d v.y) (v.pulse p c d (-v.y))

structure Chosen (f : v.Frame) (p : Profile m.W g) : Prop where
  member : (g = m.N ∧ p.loss = f.F.n.loss) ∨ (g = m.T ∧ p.loss = f.F.t.loss)
  regular : ∀ {z}, f.F.Good z → GeneralPoint m.W p.S z
  move : ∀ {a b c d}, f.Separate a b c d → v.motion p a b c d
  steady : ∀ {a b c d}, f.Separate a b c d → 0 < g (v.low a b) → 0 < g (v.low c d) →
    f.F.v.d (v.low a b) v.y = f.F.v.d (v.low c d) v.y

namespace Wide
variable (h : v.Wide l t r)
include h

lemma chosen_t (f : v.Frame) (s : m.v.s = 1) : Chosen f f.F.t := by
  refine ⟨.inr ⟨rfl,rfl⟩,fun k => k.t,?_,?_⟩
  · intro a b c d e
    obtain ⟨a₁,a₂⟩ := h.low_plus e.1 s
    obtain ⟨b₁,b₂⟩ := h.low_plus (f.sample_neg e.1) s
    obtain ⟨c₁,c₂⟩ := h.low_plus e.2.1 s
    obtain ⟨d₁,d₂⟩ := h.low_plus (f.sample_neg e.2.1) s
    have q := (f.v_sum e.1.1).trans (f.v_sum e.2.1.1).symm
    unfold motion pulse
    constructor
    · intro w
      apply e.2.2
      linarith only [a₁,b₁,c₁,d₁,w,q,f.sample_same e.1,f.sample_same e.2.1,
        f.ap_sums e.1.1 e.2.1.1]
    linarith only [a₂,b₂,c₂,d₂,q]
  intro a b c d e i j
  have u := (h.low_plus e.1 s).2
  have w := (h.low_plus e.2.1 s).2
  rw [f.F.t.loss_zero i,f.F.t.loss_zero i] at u
  rw [f.F.t.loss_zero j,f.F.t.loss_zero j] at w
  linarith only [u,w]

lemma chosen_n (f : v.Frame) (s : m.v.s = -1) : Chosen f f.F.n := by
  refine ⟨.inl ⟨rfl,rfl⟩,fun k => k.n,?_,?_⟩
  · intro a b c d e
    obtain ⟨a₁,a₂⟩ := h.low_minus e.1 s
    obtain ⟨b₁,b₂⟩ := h.low_minus (f.sample_neg e.1) s
    obtain ⟨c₁,c₂⟩ := h.low_minus e.2.1 s
    obtain ⟨d₁,d₂⟩ := h.low_minus (f.sample_neg e.2.1) s
    have q := (f.v_sum e.1.1).trans (f.v_sum e.2.1.1).symm
    unfold motion pulse
    constructor
    · intro w
      apply e.2.2
      linarith only [a₁,b₁,c₁,d₁,w,q,f.sample_same e.1,f.sample_same e.2.1,
        f.am_sums e.1.1 e.2.1.1]
    linarith only [a₂,b₂,c₂,d₂,q]
  intro a b c d e i j
  have u := (h.low_minus e.1 s).2
  have w := (h.low_minus e.2.1 s).2
  rw [f.F.n.loss_zero i,f.F.n.loss_zero i] at u
  rw [f.F.n.loss_zero j,f.F.n.loss_zero j] at w
  linarith only [u,w]

end Wide

namespace Chosen
variable (k : Chosen f p) (h : v.Wide l t r)
include k

lemma nonneg (h : v.Wide l t r) (a b : ℝ) : 0 ≤ g (v.low a b) := by
  have e := h.nonneg (v.low_mem a b)
  rcases k.member with u|u
  · rw [u.1];exact e.2
  rw [u.1];exact e.1

include h

lemma pulse_nonneg (a b : ℝ) (y : X) : 0 ≤ v.pulse p a b y :=
  by exact add_nonneg (p.loss_nonneg (k.nonneg h _ _) y) (p.loss_nonneg (k.nonneg h _ _) y)

lemma vanishing (e : f.Separate a b c d) : g (v.low a b) = 0 ∨ g (v.low (-a) (-b)) = 0 := by
  by_contra! u
  have i := lt_of_le_of_ne (k.nonneg h a b) u.1.symm
  have j := lt_of_le_of_ne (k.nonneg h (-a) (-b)) u.2.symm
  have w := (k.move e).active (k.pulse_nonneg h _ _ _) (k.pulse_nonneg h _ _ _)
  simp only [pulse,p.loss_zero i,p.loss_zero j,add_zero,ne_eq,not_true_eq_false,
    or_self] at w

lemma pos (j : v.Germ p f.δ) (e : f.Sample a b) (u : 0 < j.L (v.tan a b)) :
    0 < g (v.low a b) := by
  linarith only [j.diff e.1.1,k.nonneg h (-a) (-b),u]

lemma right_val (j : v.Germ p f.δ) (e : f.Separate a b c d) (u : 0 < j.L (v.tan a b)) :
    g (v.low a b) = j.L (v.tan a b) := by
  have y := (k.vanishing h e).resolve_left (k.pos h j e.1 u).ne'
  simpa only [y,sub_zero] using j.diff e.1.1.1

end Chosen
end MaxFive.Twin.Vert
end

noncomputable section
namespace MaxFive.Twin.Vert

variable {m : Twin} {v : m.Vert} {l t r a b c d : ℝ} {x z : X} {g : X → ℝ}
  {f : v.Frame} {p : Profile m.W g}

lemma Frame.some_sep (f : v.Frame) : ∃ a b c d, f.Separate a b c d := by
  let L : Form X := LinearMap.proj (v.C.π 0)
  have h : ∃ a b, L (v.tan a b) ≠ 0 := by
    refine ⟨1,0,?_⟩
    change v.pt 1 0 0 (v.C.π 0) ≠ 0
    rw [v.pt0]
    exact one_ne_zero
  obtain ⟨⟨a,b,e,i,_⟩,⟨c,d,w,j,_⟩⟩ := f.tan_pos h
  exact ⟨a,b,c,d,f.sepPQ e w i j⟩

lemma Frame.another {L : Form X} (f : v.Frame) (h : ∃ a b, L (v.tan a b) ≠ 0)
    (e : f.Sample a b) : ∃ c d, f.Separate a b c d ∧ 0 < L (v.tan c d) := by
  obtain ⟨⟨i,j,e₁,p,u⟩,⟨c,d,e₂,q,w⟩⟩ := f.tan_pos h
  rcases lt_or_gt_of_ne e.2 with k|k
  · exact ⟨i,j,f.sep_symm (f.sepPQ e₁ e.1 p k),u⟩
  exact ⟨c,d,f.sepPQ e.1 e₂ k q,w⟩

private lemma no_flat {x x' y y' K : ℝ} (s : x+x'=y+y')
    (h : Swing (rel (-x)+rel (-x')) (rel (x-2*K)+rel (x'-2*K))
      (rel (-y)+rel (-y')) (rel (y-2*K)+rel (y'-2*K))) : False := by
  rcases lt_or_gt_of_ne h.ne with e|e
  · linarith only [e,rel_same s e K,h.sum]
  linarith only [e,rel_same s.symm e K,h.sum]

private lemma rev_loss (p : Profile m.W g) (u : g z = 0) (y : X) :
    p.loss z (-y) = rel (p.d z y - 2*p.K y) := by
  rw [p.loss_at u,show -p.d z (-y) = p.d z y - 2*p.K y by linarith only [p.d_sum z y]]

namespace Chosen
variable (k : Chosen f p) (h : v.Wide l t r) (j : v.Germ p f.δ)
include k h

lemma nonzero : ∃ a b, j.L (v.tan a b) ≠ 0 := by
  obtain ⟨a,b,c,d,e⟩ := f.some_sep
  by_contra! y
  have i := j.diff e.1.1.1
  have w := j.diff e.2.1.1.1
  rw [y a b] at i
  rw [y c d] at w
  have i₀ : g (v.low a b) = 0 := by
    rcases k.vanishing h e with u|u <;> linarith only [i,u]
  have i₁ : g (v.low (-a) (-b)) = 0 := by linarith only [i,i₀]
  have w₀ : g (v.low c d) = 0 := by
    rcases k.vanishing h (f.sep_symm e) with u|u <;> linarith only [w,u]
  have w₁ : g (v.low (-c) (-d)) = 0 := by linarith only [w,w₀]
  have s := j.sum e.1.1.1 (k.regular e.1.1.2.1) (k.regular e.1.1.2.2)
  have u := j.sum e.2.1.1.1 (k.regular e.2.1.1.2.1) (k.regular e.2.1.1.2.2)
  have v₀ := k.move e
  unfold motion pulse at v₀
  rw [rev_loss p i₀,rev_loss p i₁,rev_loss p w₀,rev_loss p w₁,
    p.loss_at i₀,p.loss_at i₁,p.loss_at w₀,p.loss_at w₁] at v₀
  exact no_flat (s.trans u.symm) v₀

end Chosen

def splitLoss (p : Profile m.W g) (y z x : X) :=
  Swing (p.loss z y) (p.loss z (-y)) (p.loss x y) (p.loss x (-y))

structure Compared (f : v.Frame) (x z : X) : Prop where
  q : f.F.v.Q x v.y = f.F.v.Q z v.y
  n : splitLoss f.F.n v.y x z
  t : splitLoss f.F.t v.y x z

lemma splitLoss.zero (e : splitLoss p v.y x z) (i : 0 ≤ g x) (j : 0 ≤ g z) : g x = 0 := by
  rcases eq_or_lt_of_le i with a|a
  · exact a.symm
  have t := e.active (p.loss_nonneg j _) (p.loss_nonneg j _)
  simp only [p.loss_zero a,ne_eq,not_true_eq_false,or_self] at t

namespace Chosen
variable (k : Chosen f p) (h : v.Wide l t r)
include k h

lemma compare (j : v.Germ p f.δ) (e : f.Separate a b c d)
    (u : 0 < j.L (v.tan a b)) (w : 0 < j.L (v.tan c d)) :
    Compared f (v.low (-a) (-b)) (v.low (-c) (-d)) := by
  have i := k.pos h j e.1 u
  have b₀ := k.pos h j e.2.1 w
  have r₀ := k.steady e i b₀
  have eq : f.F.v.d (v.low (-a) (-b)) v.y = f.F.v.d (v.low (-c) (-d)) v.y := by
    linarith only [r₀,f.v_sum e.1.1,f.v_sum e.2.1.1]
  rw [Profile.d,Profile.d] at eq
  have q := add_left_cancel eq
  have s := k.move e
  unfold motion pulse at s
  simp only [p.loss_zero i,p.loss_zero b₀,zero_add] at s
  obtain ⟨d₀,d₁⟩ := f.F.total_eq h.toParBase (h.low_bit (f.sample_neg e.1))
    (h.low_bit (f.sample_neg e.2.1)) q
  unfold Field.total at d₀ d₁
  rcases k.member with t|t
  · rw [t.2] at s
    exact ⟨q,s,s.other (by linarith only [d₀]) (by linarith only [d₁])⟩
  rw [t.2] at s
  exact ⟨q,s.other d₀ d₁,s⟩

lemma both_zero (j : v.Germ p f.δ) (e : f.Sample a b) (u : 0 < j.L (v.tan a b)) :
    m.N (v.low (-a) (-b)) = 0 ∧ m.T (v.low (-a) (-b)) = 0 := by
  obtain ⟨c,d,t,w⟩ := f.another (k.nonzero h j) e
  have q := k.compare h j t u w
  have i := h.nonneg (v.low_mem (-a) (-b))
  have l₀ := h.nonneg (v.low_mem (-c) (-d))
  exact ⟨q.n.zero i.2 l₀.2,q.t.zero i.1 l₀.1⟩

end Chosen
end MaxFive.Twin.Vert
end

noncomputable section
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {l t r : ℝ} {x z : X} (f : v.Frame)

lemma high_separate (h : m.ParBase l t r) (k : f.F.AtBit x 1)
    (lo : 0 < t) (hi : t < r) (ne : l ≠ 0) (hk : f.F.v.K v.y = t-r/2) :
    m.N x = 0 ∨ m.T x = 0 := by
  by_contra! e
  have i := f.F.high_total h k v.y_b lo hi ne hk
  have j := h.nonneg k.mem
  have p := lt_of_le_of_ne j.1 e.2.symm
  have q := lt_of_le_of_ne j.2 e.1.symm
  simp only [Field.total,f.F.t.loss_zero p,f.F.n.loss_zero q,add_zero,
    lt_self_iff_false,or_self] at i

lemma low_conflict (h : m.ParBase l t r) (k : f.F.AtBit (-x) 1) (k' : f.F.AtBit (-z) 1)
    (u : f.F.Good x) (w : f.F.Good z)
    (lo : 0 < t) (hi : t < r) (ne : l ≠ 0) (hk : f.F.v.K v.y = t-r/2)
    (q : f.F.v.Q x v.y = f.F.v.Q z v.y)
    (n : f.F.n.loss x v.y ≠ f.F.n.loss z v.y)
    (s : f.F.t.loss x v.y ≠ f.F.t.loss z v.y)
    (i : m.N x = 0 ∧ m.T x = 0) (j : m.N z = 0 ∧ m.T z = 0)
    (p : (0 < m.N (-x) ∧ 0 < m.N (-z)) ∨ (0 < m.T (-x) ∧ 0 < m.T (-z))) :
    False := by
  have e := f.F.high_total h k v.y_b lo hi ne hk
  have a := h.nonneg k.mem
  have b := h.nonneg k'.mem
  obtain ⟨g,d⟩ := f.F.total_eq h k k' (f.F.Q_reverse u w q)
  rcases p with ⟨p,p'⟩|⟨p,p'⟩
  · simp only [Field.total,f.F.n.loss_zero p,f.F.n.loss_zero p',add_zero] at g d e
    have eq := f.F.t.d_of_loss a.1 b.1 g d e
    have res : f.F.t.d x v.y = f.F.t.d z v.y := by
      linarith only [eq,f.F.t.d_pair u.t v.y,f.F.t.d_pair w.t v.y]
    exact s (f.F.t.loss_of_d i.2 j.2 res).1
  simp only [Field.total,f.F.t.loss_zero p,f.F.t.loss_zero p',zero_add] at g d e
  have eq := f.F.n.d_of_loss a.2 b.2 g d e
  have res : f.F.n.d x v.y = f.F.n.d z v.y := by
    linarith only [eq,f.F.n.d_pair u.n v.y,f.F.n.d_pair w.n v.y]
  exact n (f.F.n.loss_of_d i.1 j.1 res).1

end MaxFive.Twin.Vert.Frame
end

noncomputable section
namespace MaxFive.Twin.Vert

variable {m : Twin} {v : m.Vert} {l t r a b c d : ℝ} {g : X → ℝ}
  {f : v.Frame} {p : Profile m.W g}

lemma frame (v : m.Vert) : Nonempty v.Frame := by
  obtain ⟨F,c⟩ := v.dense_field
  exact v.frame_of_dense F c

namespace Chosen
variable (k : Chosen f p) (h : v.Wide l t r) (j : v.Germ p f.δ)
include k h

lemma difference (e : f.Sample a b) (u : 0 < j.L (v.tan a b)) :
    m.N (v.low a b) - m.T (v.low a b) = 2*(1-m.e)*max |a| |b| := by
  obtain ⟨i,w⟩ := k.both_zero h j e u
  have q := f.low_even h.zero h.hk e.1.1
  rw [i,w,f.n_center (f.small_neg e.1.1) i,f.t_center (f.small_neg e.1.1) w] at q
  linarith only [q]

include j

lemma active : 2*(1-m.e) = 0 := by
  apply f.tan_rigid (A := f.ln - f.lt) (k.nonzero h j)
  intro a b r hne u
  have e : f.Sample a b := ⟨r,hne⟩
  obtain ⟨i,w⟩ := k.both_zero h j e u
  rw [LinearMap.sub_apply,← f.n_diff r.1,← f.t_diff r.1,i,w,sub_zero,sub_zero]
  exact k.difference h j e u

lemma lower (e : f.Sample a b) (u : 0 < j.L (v.tan a b)) :
    m.N (v.low a b) = j.L (v.tan a b) ∧ m.T (v.low a b) = j.L (v.tan a b) := by
  obtain ⟨c,d,t,_⟩ := f.another (k.nonzero h j) e
  have x := k.right_val h j t u
  have i := k.difference h j e u
  rw [k.active h j,zero_mul] at i
  rcases k.member with w|w <;> rw [congrFun w.1 (v.low a b)] at x <;>
    constructor <;> linarith only [x,i]

lemma dry : f.F.v.K v.y = t-r/2 := by
  obtain ⟨a,b,e,q,u⟩ := (f.tan_pos (k.nonzero h j)).1
  have s : f.Sample a b := ⟨e,q.ne'⟩
  obtain ⟨i,w⟩ := k.lower h j s u
  have r₀ := f.F.dry_of_both h.toParBase (h.low_bit s) v.y_b
    (by simpa only [mul_zero,sub_zero] using h.lo)
    (by simpa only [mul_zero,sub_zero] using h.hi)
    (by rw [i];exact u) (by rw [w];exact u)
  simpa only [mul_zero,sub_zero] using r₀.1

lemma upper (e : f.Sample a b) (u : 0 < j.L (v.tan a b)) :
    (f.revForm (v.tan a b) = j.L (v.tan a b) ∧
      m.T (-(v.low (-a) (-b))) = j.L (v.tan a b)) ∨
    (f.revForm (v.tan a b) = -j.L (v.tan a b) ∧
      m.N (-(v.low (-a) (-b))) = j.L (v.tan a b)) := by
  obtain ⟨i,w⟩ := k.lower h j e u
  obtain ⟨x,y⟩ := k.both_zero h j e u
  exact f.high_form h.toParBase e.1 u i w x y
    (f.high_separate h.toParBase (h.high_bit e.1) h.lo h.hi h.ne (k.dry h j))
    (f.high_separate h.toParBase (h.high_bit (f.regular_neg e.1)) h.lo h.hi h.ne (k.dry h j))

lemma aligned (e : f.Separate a b c d) (u : 0 < j.L (v.tan a b)) (w : 0 < j.L (v.tan c d)) :
    (0 < m.N (-(v.low (-a) (-b))) ∧ 0 < m.N (-(v.low (-c) (-d)))) ∨
    (0 < m.T (-(v.low (-a) (-b))) ∧ 0 < m.T (-(v.low (-c) (-d)))) := by
  have r₀ := f.tan_same (A := f.revForm) (k.nonzero h j) (by
    intro i s r' q p'
    rcases k.upper h j ⟨r',q⟩ p' with m|m
    · rw [m.1,abs_of_pos p']
    rw [m.1,abs_neg,abs_of_pos p'])
  have r₁ := k.upper h j e.1 u
  have r₂ := k.upper h j e.2.1 w
  rcases r₀ with b₀|b₀
  · right
    constructor
    · rcases r₁ with i|i
      · rw [i.2];exact u
      linarith only [i.1,b₀ a b,u]
    rcases r₂ with i|i
    · rw [i.2];exact w
    linarith only [i.1,b₀ c d,w]
  left
  constructor
  · rcases r₁ with i|i
    · linarith only [i.1,b₀ a b,u]
    rw [i.2];exact u
  rcases r₂ with i|i
  · linarith only [i.1,b₀ c d,w]
  rw [i.2];exact w

lemma impossible : False := by
  obtain ⟨⟨a,b,e,i,u⟩,⟨c,d,e',w,y⟩⟩ := f.tan_pos (k.nonzero h j)
  have s := f.sepPQ e e' i w
  have q := k.compare h j s u y
  exact f.low_conflict h.toParBase (h.high_bit (f.regular_neg e)) (h.high_bit (f.regular_neg e'))
    e.2.2 e'.2.2 h.lo h.hi h.ne (k.dry h j) q.q q.n.ne q.t.ne
    (k.both_zero h j s.1 u) (k.both_zero h j s.2.1 y) (k.aligned h j s u y)

end Chosen

theorem nondup (v : m.Vert) (h : m.ParBase l t r) (lo : 0 < t) (hi : t < r) (ne : l ≠ 0)
    (zero : ∀ x, m.v.b x = 0 → m.v.g x = 0) (hk : 0 < v.k) (hs : 1 < v.k ∨ v.C.α < 1) :
    False := by
  obtain ⟨f⟩ := v.frame
  have k : v.Wide l t r := ⟨h,lo,hi,ne,zero,hk,hs⟩
  rcases m.v.sign with s|s
  · exact (k.chosen_t f s).impossible k f.t
  exact (k.chosen_n f s).impossible k f.n

end MaxFive.Twin.Vert
end
end

/- ParVertIncData -/
section
noncomputable section
namespace MaxFive.Twin.Vert

variable {m : Twin} (v : m.Vert)

def pairSum (g : X → ℝ) (a b : ℝ) :=
  g (v.pt a b (-1)) + g (v.pt (-a) (-b) (-1))

def diffSum (g : X → ℝ) (a b c d : ℝ) :=
  v.pairSum g a b - v.pairSum g c d

def PQ (F : m.Field m.W) (a b c d : ℝ) :=
  0 < v.diffSum (fun z => F.t.loss z (-v.y)) a b c d ∧
    v.diffSum (fun z => F.n.loss z (-v.y)) a b c d < 0

def PQBound (F : m.Field m.W) (a b c d : ℝ) :=
  2*v.d ≤ v.diffSum (fun z => F.t.loss z (-v.y)) a b c d ∧
    v.diffSum (fun z => F.n.loss z (-v.y)) a b c d ≤ -2*v.d

lemma PQBound.sign {v : m.Vert} {F : m.Field m.W} {a b c d : ℝ}
    (h : v.PQBound F a b c d) (e : 0 < v.d) : v.PQ F a b c d :=
  ⟨by linarith only [h.1,e],by linarith only [h.2,e]⟩

lemma pairSum_neg (g : X → ℝ) (a b : ℝ) : v.pairSum g (-a) (-b) = v.pairSum g a b := by
  rw [pairSum,pairSum,neg_neg,neg_neg,add_comm]

lemma diffSum_swap (g : X → ℝ) (a b c d : ℝ) :
    v.diffSum g c d a b = -v.diffSum g a b c d := by
  rw [diffSum,diffSum,neg_sub]

end MaxFive.Twin.Vert
end
end

/- ParVertIncTrace -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Inc

variable {m : Twin} {v : m.Vert} {a b c d l t r : ℝ}

structure Carrier (f : v.Frame) {g : X → ℝ} (p : Profile m.W g) where
  sh : Shallow g
  germ : v.Germ p f.δ
  gen : ∀ {z : X}, f.F.Good z → GeneralPoint m.W p.S z
  pos : ∀ {z : X}, z ∈ m.W → 0 ≤ g z

namespace Carrier
variable (f : v.Frame)

def T (h : m.ParBase l t r) : Carrier f f.F.t :=
  ⟨m.shT,f.t,fun e => e.t,fun e => (h.nonneg e).1⟩
def N (h : m.ParBase l t r) : Carrier f f.F.n :=
  ⟨m.shN,f.n,fun e => e.n,fun e => (h.nonneg e).2⟩

variable {f} {g : X → ℝ} {p : Profile m.W g} (C : Carrier f p)
include C

lemma flat_pair (hp : f.Regular a b) (hq : f.Regular c d)
    (e : g (v.low a b) = 0) (n : g (v.low (-a) (-b)) = 0) :
    g (v.low c d) = g (v.low (-c) (-d)) := by
  have h₁ := p.jet (C.gen hp.2.1) (v.tan c d)
  have h₂ := p.jet (C.gen hp.2.2) (-v.tan c d)
  rw [p.d_zero (C.gen hp.2.1) e _ (v.tan_mem c d)] at h₁
  rw [p.d_zero (C.gen hp.2.2) n _ (m.W.neg_mem (v.tan_mem c d))] at h₂
  have t : Tendsto (fun s : ℝ => (a+s*c,b+s*d)) (𝓝[>] 0) (𝓝 (a,b)) := by
    have q : Continuous (fun s : ℝ => (a+s*c,b+s*d)) := by fun_prop
    simpa using (q.tendsto 0).mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  have hn : ∀ᶠ s : ℝ in 𝓝[>] 0, 0<s := eventually_mem_nhdsWithin
  obtain ⟨s,hs,hk,i,j⟩ := (hn.and ((t.eventually (f.small_near hp.1)).and
    (h₁.and h₂))).exists
  have q := C.germ.diff (a:=a+s*c) (b:=b+s*d) hk
  have x : v.low (a+s*c) (b+s*d) = v.low a b + s • v.tan c d := by
    rw [v.low_lin,v.low_lin a b,v.tan_smul,← v.tan_add,add_assoc]
  have y : v.low (-(a+s*c)) (-(b+s*d)) = v.low (-a) (-b) + s • -v.tan c d := by
    rw [v.low_lin_neg,v.low_lin_neg,smul_neg,v.tan_smul,← v.tan_add]
    abel
  rw [x,y,i,j,← v.tan_add,← v.tan_smul,map_add,map_smul,smul_eq_mul] at q
  apply sub_eq_zero.mp
  rw [C.germ.diff hq.1]
  apply mul_left_cancel₀ hs.ne'
  linarith only [q,C.germ.diff hp.1]

lemma even_of_zero {z : X} (k : f.F.Good z) (hz : g z = 0) (hn : g (-z)=0)
    {x : X} (hx : x ∈ m.W) : g x = g (-x) := by
  have h := p.d_cross (C.gen k) x
  rw [p.d_zero (C.gen k) hz _ hx,p.d_zero (C.gen k.neg) hn _ (m.W.neg_mem hx)] at h
  exact sub_eq_zero.mp (by linarith only [h])

lemma slopes (hp : f.Regular a b) (hq : f.Regular c d) :
    -p.d (v.low a b) (-v.y) + -p.d (v.low (-a) (-b)) (-v.y) =
    -p.d (v.low c d) (-v.y) + -p.d (v.low (-c) (-d)) (-v.y) := by
  have h := C.germ.sum hp.1 (C.gen hp.2.1) (C.gen hp.2.2)
  have k := C.germ.sum hq.1 (C.gen hq.2.1) (C.gen hq.2.2)
  linarith only [h,k,p.d_sum (v.low a b) v.y,p.d_sum (v.low (-a) (-b)) v.y,
    p.d_sum (v.low c d) v.y,p.d_sum (v.low (-c) (-d)) v.y]

lemma both (hp : f.Regular a b) :
    0 ≤ p.loss (v.low a b) (-v.y) ∧ 0 ≤ p.loss (v.low (-a) (-b)) (-v.y) :=
  ⟨p.loss_nonneg (C.pos hp.2.1.mem) _,p.loss_nonneg (C.pos hp.2.2.mem) _⟩

lemma hit (hp : f.Regular a b) (hq : f.Regular c d)
    (e : v.pairSum (fun z => p.loss z (-v.y)) c d <
      v.pairSum (fun z => p.loss z (-v.y)) a b) :
    g (v.low a b) = 0 ∨ g (v.low (-a) (-b)) = 0 := by
  have t := C.both hq
  have z := (add_nonneg t.1 t.2).trans_lt e
  change 0 < p.loss (v.low a b) (-v.y) + p.loss (v.low (-a) (-b)) (-v.y) at z
  rcases lt_or_ge 0 (p.loss (v.low a b) (-v.y)) with h|h
  · exact Or.inl (p.loss_pos (C.pos hp.2.1.mem) h).1
  · exact Or.inr (p.loss_pos (C.pos hp.2.2.mem)
      (show 0 < p.loss (v.low (-a) (-b)) (-v.y) by linarith only [h,z])).1

end Carrier
end MaxFive.Twin.Vert.Inc
end
end

/- ParVertIncRaw -/
section
noncomputable section
namespace MaxFive.Twin.Vert

variable {m : Twin} {v : m.Vert} {a b c d l t r : ℝ}

def revCost {g : X → ℝ} (p : Profile m.W g) (y z : X) :=
  p.loss (-z) y + p.loss (-z) (-y)

namespace Frame
variable (f : v.Frame)

def raw (h : ℝ) (z : X) := f.F.v.d (-z) v.y - h
def transfer (h : ℝ) (z : X) := rel (f.raw h z-1)

lemma raw_pair (h : ℝ) (hp : f.Regular a b) (hq : f.Regular c d) :
    f.raw h (v.low a b) + f.raw h (v.low (-a) (-b)) =
    f.raw h (v.low c d) + f.raw h (v.low (-c) (-d)) := by
  unfold raw
  linarith only [f.F.v.d_pair hp.2.1.v v.y,f.F.v.d_pair hp.2.2.v v.y,
    f.F.v.d_pair hq.2.1.v v.y,f.F.v.d_pair hq.2.2.v v.y,f.v_sum hp,f.v_sum hq]

lemma tilt {z : X} (g : f.F.Good z) :
    f.F.v.d z (-v.y) = f.F.v.d (-z) v.y - m.v.delta v.y - 1 := by
  have e := f.F.v.d_cross g.neg.v v.y
  rw [neg_neg] at e
  have k := v.y_b
  rw [m.v.b_apply] at k
  change m.v.g v.y - (m.v.g (-v.y) - m.v.delta (-v.y)) = 1 at k
  rw [map_neg] at k
  linarith only [e,k]

lemma transfer_one {z : X} (g : f.F.Good z) :
    rel (f.F.v.d z (-v.y) - m.v.delta (-v.y)) = f.transfer 0 z := by
  rw [transfer,raw,f.tilt g,map_neg]
  congr 1
  ring

lemma transfer_two {z : X} (g : f.F.Good z) :
    rel (f.F.v.d z (-v.y)) = f.transfer (m.v.delta v.y) z := by
  rw [transfer,raw,f.tilt g]

lemma rev_t (h : m.ParBase l t r) (hk : 0 < v.k) (hs : m.v.s=1) (hp : f.Regular a b)
    (hz : m.v.g (-(v.low a b)) = 0)
    (hn : f.F.v.d (-(v.low a b)) (-v.y) ≤ 0) :
    rel (f.raw 0 (v.low a b)) =
      -2*(f.F.parK v.y + f.F.u.K v.y) + revCost f.F.t v.y (v.low a b) := by
  have q : f.F.AtBit (-(v.low a b)) 1 :=
    ⟨hp.2.1.neg,.inr ⟨rfl,v.g_rev_pos hk (f.reg_lt hp)⟩,hz⟩
  have z := f.F.bit_plus_sum h q v.y
  have a₁ : peakJet (-(v.low a b)) v.y=0 := v.peak_rev_zero (f.reg_lt hp)
  have a₂ : peakJet (-(v.low a b)) (-v.y)=0 := v.peak_rev_zero_neg (f.reg_lt hp)
  rw [a₁,a₂,hs,rel_of_nonpos hn] at z
  rw [raw,sub_zero,revCost]
  linarith only [z]

lemma rev_n (h : m.ParBase l t r) (hk : 0 < v.k) (hs : m.v.s= -1) (hp : f.Regular a b)
    (hz : m.v.g (-(v.low a b)) = 0)
    (hn : f.F.v.d (-(v.low a b)) (-v.y)-m.v.delta (-v.y) ≤ 0) :
    rel (f.raw (m.v.delta v.y) (v.low a b)) =
      2*(f.F.parK v.y + f.F.u.K v.y) + revCost f.F.n v.y (v.low a b) := by
  have q : f.F.AtBit (-(v.low a b)) 1 :=
    ⟨hp.2.1.neg,.inr ⟨rfl,v.g_rev_pos hk (f.reg_lt hp)⟩,hz⟩
  have z := f.F.bit_minus_sum h q v.y
  have a₁ : peakJet (-(v.low a b)) v.y=0 := v.peak_rev_zero (f.reg_lt hp)
  have a₂ : peakJet (-(v.low a b)) (-v.y)=0 := v.peak_rev_zero_neg (f.reg_lt hp)
  rw [a₁,a₂,hs,rel_of_nonpos hn] at z
  rw [raw,revCost]
  linarith only [z]

lemma interior_t (h : m.ParRange l t r) (hk : 0 < v.k) (hs : m.v.s=1) (hp : f.Regular a b) :
    f.raw 0 (v.low a b) =
      -2*(f.F.parK v.y + f.F.u.K v.y) + revCost f.F.t v.y (v.low a b) := by
  have u := f.F.par_switch_plus h hp.2.1.neg v.y_b hs
  have e := f.rev_t h.toParBase hk hs hp (h.zero _ hp.2.1.neg.mem) u.2.le
  rwa [rel_of_nonneg (show 0 ≤ f.raw 0 (v.low a b) by rw [raw,sub_zero];exact u.1.le)] at e

lemma interior_n (h : m.ParRange l t r) (hk : 0 < v.k) (hs : m.v.s= -1) (hp : f.Regular a b) :
    f.raw (m.v.delta v.y) (v.low a b) =
      2*(f.F.parK v.y + f.F.u.K v.y) + revCost f.F.n v.y (v.low a b) := by
  have u := f.F.par_switch_minus h hp.2.1.neg v.y_b hs
  have e := f.rev_n h.toParBase hk hs hp (h.zero _ hp.2.1.neg.mem) u.2.le
  rwa [rel_of_nonneg (show 0 ≤ f.raw (m.v.delta v.y) (v.low a b) from u.1.le)] at e

end Frame
end MaxFive.Twin.Vert
end
end

/- ParVertIncAlgebra -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Inc

lemma rel_sum (x y : ℝ) : rel x + rel y = max (max 0 (x+y)) (max x y) := by
  rw [rel,rel]
  apply le_antisymm
  · rcases max_choice 0 x with e|e <;> rcases max_choice 0 y with f|f <;>
      rw [e,f] <;>
      linarith only [le_max_left (0:ℝ) (x+y),le_max_right (0:ℝ) (x+y),
        le_max_left x y,le_max_right x y,
        le_max_left (max 0 (x+y)) (max x y),le_max_right (max 0 (x+y)) (max x y)]
  · exact max_le (max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (add_le_add (le_max_right _ _) (le_max_right _ _)))
      (max_le (le_add_of_le_of_nonneg (le_max_right _ _) (le_max_left _ _))
        (le_add_of_nonneg_of_le (le_max_left _ _) (le_max_right _ _)))

lemma rel_compare {x y p q : ℝ} (e : x+y=p+q) (h : max x y ≤ max p q) (k : ℝ) :
    rel (x-k) + rel (y-k) ≤ rel (p-k) + rel (q-k) := by
  rw [rel_sum,rel_sum,show x-k+(y-k) = p-k+(q-k) by linarith only [e],
    max_sub_sub_right,max_sub_sub_right]
  exact max_le_max le_rfl (show max x y - k ≤ max p q - k by linarith only [h])

lemma rel_force {x y p q : ℝ} (e : x+y=p+q) (h : rel x + rel y < rel p + rel q) :
    max x y < max p q := by
  by_contra! k
  have f := rel_compare e.symm k 0
  simp only [sub_zero] at f
  exact h.not_ge f

def bump (k l x : ℝ) := rel (k+x) + rel (l-x)

lemma bump_le {x p q : ℝ} (hx : x ≤ max p q) (hy : p+q ≤ x+max p q) (k l : ℝ) :
    bump k l x ≤ max (bump k l p) (bump k l q) := by
  simp only [bump,rel_sum,show ∀ z : ℝ, k + z + (l-z) = k+l by intro z;ring]
  have g (z : ℝ) : k+z ≤ max (max 0 (k+l)) (max (k+z) (l-z)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have f (z : ℝ) : l-z ≤ max (max 0 (k+l)) (max (k+z) (l-z)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  apply max_le ((le_max_left _ _).trans (le_max_left _ _))
  apply max_le
  · rcases max_choice p q with e|e
    · exact (show k+x ≤ k+p by linarith only [hx,e]).trans ((g p).trans (le_max_left _ _))
    · exact (show k+x ≤ k+q by linarith only [hx,e]).trans ((g q).trans (le_max_right _ _))
  · rcases max_choice p q with e|e
    · exact (show l-x ≤ l-q by linarith only [hy,e]).trans ((f q).trans (le_max_right _ _))
    · exact (show l-x ≤ l-p by linarith only [hy,e]).trans ((f p).trans (le_max_left _ _))

lemma bump_compare {x y p q : ℝ} (e : x+y=p+q) (h : rel x + rel y < rel p + rel q)
    (k l : ℝ) : max (bump k l x) (bump k l y) ≤ max (bump k l p) (bump k l q) := by
  have v := rel_force e h
  have a := (le_max_left x y).trans v.le
  have b := (le_max_right x y).trans v.le
  exact max_le (bump_le a (by linarith only [e,b]) k l) (bump_le b (by linarith only [e,a]) k l)

lemma extreme {x y p q : ℝ} (e : x+y=p+q) (h : x=0 ∨ y=0) (hx : 0 ≤ p) (hy : 0 ≤ q) :
    max p q ≤ max x y := by
  apply max_le
  · rcases h with h|h
    · exact (show p ≤ y by linarith only [hx,hy,h,e]).trans (le_max_right _ _)
    · exact (show p ≤ x by linarith only [hx,hy,h,e]).trans (le_max_left _ _)
  · rcases h with h|h
    · exact (show q ≤ y by linarith only [hx,hy,h,e]).trans (le_max_right _ _)
    · exact (show q ≤ x by linarith only [hx,hy,h,e]).trans (le_max_left _ _)

end MaxFive.Twin.Vert.Inc
end
end

/- ParVertIncClosed -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Inc.Carrier

variable {m : Twin} {v : m.Vert} {f : v.Frame} {a b c d : ℝ}
variable {g : X → ℝ} {p : Profile m.W g} (C : Carrier f p)
include C

lemma rev_nonneg {z : X} (h : z ∈ m.W) : 0 ≤ revCost p v.y z :=
  (add_nonneg (p.loss_nonneg (C.pos (m.W.neg_mem h)) _) (p.loss_nonneg (C.pos (m.W.neg_mem h)) _))

lemma rev_bump {z : X} (k : f.F.Good z) (h : g (-z)=0) :
    revCost p v.y z = bump (g (-v.y)-g v.y)
      (g v.y-g (-v.y)-2*p.K v.y) (-p.d z (-v.y)) := by
  have e := p.d_cross (C.gen k.neg) v.y
  rw [neg_neg] at e
  have n := p.d_sum (-z) v.y
  rw [revCost,p.loss_at h,p.loss_at h,bump,
    show -p.d (-z) v.y = (g (-v.y)-g v.y) + -p.d z (-v.y) by linarith only [e],
    show -p.d (-z) (-v.y) = (g v.y-g (-v.y)-2*p.K v.y) - -p.d z (-v.y) by
      linarith only [e,n]]

lemma closed (hp : f.Regular a b) (hq : f.Regular c d)
    (e : v.pairSum (fun z => p.loss z (-v.y)) c d <
      v.pairSum (fun z => p.loss z (-v.y)) a b)
    (h₁ : g (-(v.low a b))=0) (h₂ : g (-(v.low (-a) (-b)))=0) :
    max (revCost p v.y (v.low c d)) (revCost p v.y (v.low (-c) (-d))) ≤
    max (revCost p v.y (v.low a b)) (revCost p v.y (v.low (-a) (-b))) := by
  have sym : ∀ {x : X}, x ∈ m.W → g x = g (-x) := by
    intro x hx
    rcases C.hit hp hq e with h|h
    · exact C.even_of_zero hp.2.1 h h₁ hx
    · exact C.even_of_zero hp.2.2 h h₂ hx
  have a₁ := (sym hp.2.1.mem).trans h₁
  have a₂ := (sym hp.2.2.mem).trans h₂
  have t := C.flat_pair hp hq a₁ a₂
  rcases (C.pos hq.2.1.mem).eq_or_lt with q|q
  · have b₁ := q.symm
    have b₂ := t.symm.trans b₁
    have j := (sym hq.2.1.mem).symm.trans b₁
    have k := (sym hq.2.2.mem).symm.trans b₂
    rw [C.rev_bump hq.2.1 j,C.rev_bump hq.2.2 k,C.rev_bump hp.2.1 h₁,C.rev_bump hp.2.2 h₂]
    change p.loss (v.low c d) (-v.y) + p.loss (v.low (-c) (-d)) (-v.y) <
      p.loss (v.low a b) (-v.y) + p.loss (v.low (-a) (-b)) (-v.y) at e
    rw [p.loss_at b₁,p.loss_at b₂,p.loss_at a₁,p.loss_at a₂] at e
    exact bump_compare (C.slopes hq hp) e _ _
  · have j := q.trans_eq (sym hq.2.1.mem)
    have k := (q.trans_eq t).trans_eq (sym hq.2.2.mem)
    have y := (C.rev_nonneg hp.2.1.mem).trans
      (le_max_left _ (revCost p v.y (v.low (-a) (-b))))
    simp only [revCost,p.loss_zero j,p.loss_zero k,zero_add,max_self]
    exact y

lemma spread (hp : f.Regular a b) (hq : f.Regular c d)
    (e : v.pairSum (fun z => p.loss z (-v.y)) c d <
      v.pairSum (fun z => p.loss z (-v.y)) a b)
    (sum : revCost p v.y (v.low a b) + revCost p v.y (v.low (-a) (-b)) =
      revCost p v.y (v.low c d) + revCost p v.y (v.low (-c) (-d))) :
    max (revCost p v.y (v.low c d)) (revCost p v.y (v.low (-c) (-d))) ≤
    max (revCost p v.y (v.low a b)) (revCost p v.y (v.low (-a) (-b))) := by
  by_cases h : g (-(v.low a b))=0 ∧ g (-(v.low (-a) (-b)))=0
  · exact C.closed hp hq e h.1 h.2
  apply extreme sum _ (C.rev_nonneg hq.2.1.mem) (C.rev_nonneg hq.2.2.mem)
  rcases (C.pos hp.2.1.neg.mem).eq_or_lt with h₁|h₁
  · have h₂ := (C.pos hp.2.2.neg.mem).lt_of_ne (fun k => h ⟨h₁.symm,k.symm⟩)
    right;rw [revCost,p.loss_zero h₂,p.loss_zero h₂,zero_add]
  · left;rw [revCost,p.loss_zero h₁,p.loss_zero h₁,zero_add]

lemma compare (hp : f.Regular a b) (hq : f.Regular c d)
    (e : v.pairSum (fun z => p.loss z (-v.y)) c d <
      v.pairSum (fun z => p.loss z (-v.y)) a b)
    (h k : ℝ)
    (rule : ∀ {x y}, f.Regular x y → f.raw h (v.low x y) = k + revCost p v.y (v.low x y)) :
    v.pairSum (f.transfer h) c d ≤ v.pairSum (f.transfer h) a b := by
  have s := f.raw_pair h hp hq
  have t := s
  rw [rule hp,rule (f.regular_neg hp),rule hq,rule (f.regular_neg hq)] at t
  have q := C.spread hp hq e (by linarith only [t])
  apply rel_compare s.symm _ 1
  rw [rule hp,rule (f.regular_neg hp),rule hq,rule (f.regular_neg hq),
    max_add_add_left,max_add_add_left]
  exact add_le_add_right q k

end MaxFive.Twin.Vert.Inc.Carrier
end
end

/- ParVertIncLow -/
section
noncomputable section
namespace MaxFive.Twin.Vert

variable {m : Twin} {v : m.Vert} {a b c d l t r : ℝ}

lemma low_nonpos (v : m.Vert) (hk : 0 < v.k) (hd : max |a| |b| < 1) :
    m.u.g (v.low a b) ≤ 0 := by
  rw [low,v.g_lo hk hd]
  have h := (abs_le.mp (v.H_bound a b)).1
  have hx : 0 ≤ 1+v.H a b := by linarith only [h,hd]
  linarith only [h,mul_le_mul_of_nonneg_left (v.one_le_k hk) hx]

lemma low_Q (v : m.Vert) (hk : 0 < v.k) (hd : max |a| |b| < 1) (q : |a| < |b|) :
    m.u.g (v.low a b) < 0 := v.g_lo_neg hk hd q.ne (.inr (.inr (.inr q)))

lemma relJet_nonneg {g : ℝ} (h : g ≤ 0) (x : ℝ) : 0 ≤ relJet g x := by
  rcases h.lt_or_eq with h|h
  · rw [relJet_neg h]
  · rw [h,relJet_zero]; exact rel_nonneg _

namespace Frame
variable (f : v.Frame)

def upper (z : X) := rel (f.F.v.d z (-v.y))
def lower (z : X) := rel (f.F.v.d z (-v.y) - m.v.delta (-v.y))
def lossT (z : X) := f.F.t.loss z (-v.y)
def lossN (z : X) := f.F.n.loss z (-v.y)

lemma pair_deriv {g : X → ℝ} {p : Profile m.W g}
    {z z' w w' : X} (e : p.d z v.y + p.d z' v.y = p.d w v.y + p.d w' v.y) :
    p.d z (-v.y) + p.d z' (-v.y) = p.d w (-v.y) + p.d w' (-v.y) := by
  linarith only [e,p.d_sum z v.y,p.d_sum z' v.y,p.d_sum w v.y,p.d_sum w' v.y]

lemma ap_equal (hp : f.Regular a b) (hq : f.Regular c d) :
    f.F.ap (v.low a b) (-v.y) + f.F.ap (v.low (-a) (-b)) (-v.y) =
    f.F.ap (v.low c d) (-v.y) + f.F.ap (v.low (-c) (-d)) (-v.y) := by
  have n := pair_deriv ((f.n_sum hp).trans (f.n_sum hq).symm)
  have s := pair_deriv ((f.t_sum hp).trans (f.t_sum hq).symm)
  have u := pair_deriv ((f.u_sum hp).trans (f.u_sum hq).symm)
  have w := pair_deriv ((f.v_sum hp).trans (f.v_sum hq).symm)
  unfold Field.ap
  linear_combination n - s - m.e*m.u.s*u - m.f*m.v.s*w

lemma am_equal (hp : f.Regular a b) (hq : f.Regular c d) :
    f.F.am (v.low a b) (-v.y) + f.F.am (v.low (-a) (-b)) (-v.y) =
    f.F.am (v.low c d) (-v.y) + f.F.am (v.low (-c) (-d)) (-v.y) := by
  have k := f.ap_equal hp hq
  linear_combination k - f.F.par_ap_sub hp.2.1 (-v.y) - f.F.par_ap_sub hp.2.2 (-v.y) +
    f.F.par_ap_sub hq.2.1 (-v.y) + f.F.par_ap_sub hq.2.2 (-v.y)

lemma low_p (h : m.ParBase l t r) (hz : ∀ x, m.v.b x = 0 → m.v.g x=0)
    (hk : 0 < v.k) (hp : f.Regular a b) (p : |b| < |a|) :
    f.F.ap (v.low a b) (-v.y) + m.v.s * f.upper (v.low a b) + v.d ≤ f.lossT (v.low a b) ∧
    f.F.am (v.low a b) (-v.y) + m.v.s * f.lower (v.low a b) + f.lossN (v.low a b) ≤ -v.d := by
  have g := v.low_nonpos hk (f.reg_lt hp)
  have e := f.F.par_plus h hp.2.1 (hz _ hp.2.1.mem) (-v.y)
  have j := f.F.par_minus h hp.2.1 (hz _ hp.2.1.mem) (-v.y)
  have m₀ : peakJet (v.low a b) (-v.y) = -v.d := v.peak_P_neg p
  unfold upper lower lossT lossN
  constructor
  · linarith only [e,m₀,relJet_nonneg g (f.F.u.d (v.low a b) (-v.y))]
  · linarith only [j,m₀,relJet_nonneg g (f.F.u.d (v.low a b) (-v.y)-m.u.delta (-v.y))]

lemma low_q (h : m.ParBase l t r) (hz : ∀ x, m.v.b x = 0 → m.v.g x=0)
    (hk : 0 < v.k) (hq : f.Regular c d) (q : |c| < |d|) :
    f.F.ap (v.low c d) (-v.y) + m.v.s * f.upper (v.low c d) = f.lossT (v.low c d) ∧
    f.F.am (v.low c d) (-v.y) + m.v.s * f.lower (v.low c d) + f.lossN (v.low c d) = 0 := by
  have g := v.low_Q hk (f.reg_lt hq) q
  have e := f.F.par_plus h hq.2.1 (hz _ hq.2.1.mem) (-v.y)
  have j := f.F.par_minus h hq.2.1 (hz _ hq.2.1.mem) (-v.y)
  rw [relJet_neg g] at e j
  have m₀ : peakJet (v.low c d) (-v.y) = 0 := v.peak_Q_neg q
  unfold upper lower lossT lossN
  constructor <;> linarith only [e,j,m₀]

lemma low_compare (h : m.ParBase l t r) (hz : ∀ x, m.v.b x = 0 → m.v.g x=0)
    (hk : 0 < v.k) (hp : f.Regular a b) (hq : f.Regular c d)
    (p : |b| < |a|) (q : |c| < |d|) :
    2*v.d + m.v.s * v.diffSum f.upper a b c d ≤ v.diffSum f.lossT a b c d ∧
    v.diffSum f.lossN a b c d ≤ -2*v.d - m.v.s * v.diffSum f.lower a b c d := by
  obtain ⟨p₁,p₂⟩ := f.low_p h hz hk hp p
  obtain ⟨j₁,j₂⟩ := f.low_p h hz hk (f.regular_neg hp) (by simpa only [abs_neg] using p)
  obtain ⟨q₁,q₂⟩ := f.low_q h hz hk hq q
  obtain ⟨k₁,k₂⟩ := f.low_q h hz hk (f.regular_neg hq) (by simpa only [abs_neg] using q)
  change 2*v.d + m.v.s * ((f.upper (v.low a b)+f.upper (v.low (-a) (-b))) -
      (f.upper (v.low c d)+f.upper (v.low (-c) (-d)))) ≤
      f.lossT (v.low a b)+f.lossT (v.low (-a) (-b)) -
      (f.lossT (v.low c d)+f.lossT (v.low (-c) (-d))) ∧
    f.lossN (v.low a b)+f.lossN (v.low (-a) (-b)) -
      (f.lossN (v.low c d)+f.lossN (v.low (-c) (-d))) ≤
      -2*v.d - m.v.s * ((f.lower (v.low a b)+f.lower (v.low (-a) (-b))) -
      (f.lower (v.low c d)+f.lower (v.low (-c) (-d))))
  constructor
  · linarith only [p₁,j₁,q₁,k₁,f.ap_equal hp hq]
  · linarith only [p₂,j₂,q₂,k₂,f.am_equal hp hq]

end Frame
end MaxFive.Twin.Vert
end
end

/- ParVertInc -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {a b c d l t r : ℝ} (f : v.Frame)

lemma lower_pair (hp : f.Regular a b) :
    v.pairSum f.lower a b = v.pairSum (f.transfer 0) a b :=
  congrArg₂ (· + ·) (f.transfer_one hp.2.1) (f.transfer_one hp.2.2)

lemma upper_pair (hp : f.Regular a b) :
    v.pairSum f.upper a b = v.pairSum (f.transfer (m.v.delta v.y)) a b :=
  congrArg₂ (· + ·) (f.transfer_two hp.2.1) (f.transfer_two hp.2.2)

lemma finish_t (h : m.ParBase l t r) (hz : ∀ x, m.v.b x=0 → m.v.g x=0)
    (hk : 0 < v.k) (hd : 0 < v.d) (hp : f.Regular a b) (hq : f.Regular c d)
    (p : |b| < |a|) (q : |c| < |d|) (s : m.v.s=1)
    (off : ∀ {z : X}, f.F.Good z → f.F.v.d z (-v.y) ≤ 0)
    (comp : v.pairSum f.lossT c d < v.pairSum f.lossT a b →
      v.pairSum (f.transfer 0) c d ≤ v.pairSum (f.transfer 0) a b) :
    v.PQBound f.F a b c d := by
  obtain ⟨i,j⟩ := f.low_compare h hz hk hp hq p q
  have zero {x y} (k : f.Regular x y) : v.pairSum f.upper x y = 0 := by
    change rel (f.F.v.d (v.low x y) (-v.y)) + rel (f.F.v.d (v.low (-x) (-y)) (-v.y)) = 0
    rw [rel_of_nonpos (off k.2.1),rel_of_nonpos (off k.2.2),zero_add]
  rw [s,one_mul,diffSum,zero hp,zero hq,sub_zero,add_zero] at i
  have g : 0 < v.diffSum f.lossT a b c d := (mul_pos two_pos hd).trans_le i
  have e := comp (sub_pos.mp g)
  rw [s,one_mul,show v.diffSum f.lower a b c d =
    v.pairSum f.lower a b - v.pairSum f.lower c d from rfl,f.lower_pair hp,f.lower_pair hq] at j
  exact ⟨i,j.trans (sub_le_self _ (sub_nonneg.mpr e))⟩

lemma finish_n (h : m.ParBase l t r) (hz : ∀ x, m.v.b x=0 → m.v.g x=0)
    (hk : 0 < v.k) (hd : 0 < v.d) (hp : f.Regular a b) (hq : f.Regular c d)
    (p : |b| < |a|) (q : |c| < |d|) (s : m.v.s= -1)
    (off : ∀ {z : X}, f.F.Good z → f.F.v.d z (-v.y)-m.v.delta (-v.y) ≤ 0)
    (comp : v.pairSum f.lossN a b < v.pairSum f.lossN c d →
      v.pairSum (f.transfer (m.v.delta v.y)) a b ≤ v.pairSum (f.transfer (m.v.delta v.y)) c d) :
    v.PQBound f.F a b c d := by
  obtain ⟨i,j⟩ := f.low_compare h hz hk hp hq p q
  have zero {x y} (k : f.Regular x y) : v.pairSum f.lower x y = 0 := by
    change rel (f.F.v.d (v.low x y) (-v.y)-m.v.delta (-v.y)) +
      rel (f.F.v.d (v.low (-x) (-y)) (-v.y)-m.v.delta (-v.y)) = 0
    rw [rel_of_nonpos (off k.2.1),rel_of_nonpos (off k.2.2),zero_add]
  have zl : v.diffSum f.lower a b c d = 0 := by rw [diffSum,zero hp,zero hq,sub_zero]
  rw [s,neg_one_mul,zl,neg_zero,sub_zero] at j
  have g : v.diffSum f.lossN a b c d < 0 := j.trans_lt (by linarith only [hd])
  have e := comp (sub_neg.mp g)
  rw [s,neg_one_mul,show v.diffSum f.upper a b c d =
    v.pairSum f.upper a b - v.pairSum f.upper c d from rfl,f.upper_pair hp,f.upper_pair hq] at i
  exact ⟨(le_add_of_nonneg_right (neg_nonneg.mpr (sub_nonpos.mpr e))).trans i,j⟩

theorem inc_bound (h : m.ParRange l t r) (hk : 0 < v.k) (hd : 0 < v.d)
    {a b c d : ℝ} (hp : f.Regular a b) (hq : f.Regular c d)
    (p : |b| < |a|) (q : |c| < |d|) : v.PQBound f.F a b c d := by
  rcases m.v.sign with s|s
  · apply f.finish_t h.toParBase h.zero hk hd hp hq p q s
      (fun g => (f.F.par_switch_plus h g v.y_b s).2.le)
    intro e
    exact (Inc.Carrier.T f h.toParBase).compare hp hq e 0 _ (fun k => f.interior_t h hk s k)
  · apply f.finish_n h.toParBase h.zero hk hd hp hq p q s
      (fun g => (f.F.par_switch_minus h g v.y_b s).2.le)
    intro e
    exact (Inc.Carrier.N f h.toParBase).compare hq hp e _ _ (fun k => f.interior_n h hk s k)

theorem inc (h : m.ParRange l t r) (hk : 0 < v.k) (hd : 0 < v.d)
    {a b c d : ℝ} (hp : f.Regular a b) (hq : f.Regular c d)
    (p : |b| < |a|) (q : |c| < |d|) : v.PQ f.F a b c d :=
  (f.inc_bound h hk hd hp hq p q).sign hd

end MaxFive.Twin.Vert.Frame
end
end

/- ParEqualGeomBase -/
section
noncomputable section
namespace MaxFive.Twin

/-- Four independent coordinates on the equal-coordinate section.
The extra coordinate o agrees with d. The two pairs retain their original signs. -/
structure EqualAxis (m : Twin) where
  i : Fin 5
  j : Fin 5
  k : Fin 5
  l : Fin 5
  o : Fin 5
  d : Fin 5
  dup : d = i ∨ d = j ∨ d = k ∨ d = l
  other : i ≠ o ∧ j ≠ o ∧ k ≠ o ∧ l ≠ o
  cover : ∀ a : Fin 5, a = i ∨ a = j ∨ a = k ∨ a = l ∨ a = o
  mem : ∀ z, z ∈ m.W ↔ z o = z d
  onto : ∀ a b c e : ℝ, ∃ z ∈ m.W, z i = a ∧ z j = b ∧ z k = c ∧ z l = e
  base : ∀ {z}, z ∈ m.W → m.Ap z = max (z k) (z l)
  gate : ∀ {z}, z ∈ m.W → m.u.g z = max (z i) (z j) - max (z k) (z l)

namespace EqualAxis
variable {m : Twin} (E : EqualAxis m)

def swapI : EqualAxis m where
  i := E.j
  j := E.i
  k := E.k
  l := E.l
  o := E.o
  d := E.d
  dup := or_left_comm.mp E.dup
  other := and_left_comm.mp E.other
  cover a := or_left_comm.mp (E.cover a)
  mem := E.mem
  onto a b c e := by
    obtain ⟨z,w,hj,hi,hk,hl⟩ := E.onto b a c e
    exact ⟨z,w,hi,hj,hk,hl⟩
  base := E.base
  gate {z} w := by rw [E.gate w,max_comm (z E.i)]

def swapK : EqualAxis m where
  i := E.i
  j := E.j
  k := E.l
  l := E.k
  o := E.o
  d := E.d
  dup := E.dup.imp_right fun h => h.imp_right Or.symm
  other := ⟨E.other.1,E.other.2.1,E.other.2.2.symm⟩
  cover a := (E.cover a).imp_right fun h => h.imp_right or_left_comm.mp
  mem := E.mem
  onto a b c e := by
    obtain ⟨z,w,hi,hj,hl,hk⟩ := E.onto a b e c
    exact ⟨z,w,hi,hj,hk,hl⟩
  base {z} w := by rw [E.base w,max_comm]
  gate {z} w := by rw [E.gate w,max_comm (z E.k)]

def reverse := E.swapI.swapK

theorem d_ne : E.d ≠ E.o := by
  rcases E.dup with h | h | h | h
  · exact h ▸ E.other.1
  · exact h ▸ E.other.2.1
  · exact h ▸ E.other.2.2.1
  · exact h ▸ E.other.2.2.2

theorem coeff : m.v.b (e5 E.o) ≠ 0 := by
  intro h
  have e := (E.mem _).mp h
  rw [e5_same,e5_other E.d_ne] at e
  exact one_ne_zero e

def y : X := (m.v.b (e5 E.o))⁻¹ • e5 E.o

theorem normal : m.v.b E.y = 1 := by
  rw [y,map_smul,smul_eq_mul,inv_mul_cancel₀ E.coeff]

theorem yo : E.y E.o ≠ 0 := by
  simpa [y,e5_same] using E.coeff

theorem y_other {a : Fin 5} (h : a ≠ E.o) : E.y a = 0 := by
  simp [y,e5_other h]

theorem yi : E.y E.i = 0 := E.y_other E.other.1
theorem yj : E.y E.j = 0 := E.y_other E.other.2.1
theorem yk : E.y E.k = 0 := E.y_other E.other.2.2.1
theorem yl : E.y E.l = 0 := E.y_other E.other.2.2.2

theorem ext {z w : X} (hz : z ∈ m.W) (hw : w ∈ m.W)
    (a : z E.i = w E.i) (b : z E.j = w E.j) (c : z E.k = w E.k)
    (e : z E.l = w E.l) : z = w := by
  funext j
  rcases E.cover j with rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact e
  rw [(E.mem _).mp hz,(E.mem _).mp hw]
  rcases E.dup with h|h|h|h <;> rw [h] <;> assumption

structure Seam (p : X) : Prop where
  mem : p ∈ m.W
  i : p E.i = 1
  j : p E.j = -1
  k : p E.k = 1
  l : p E.l = -1

theorem exists_seam : ∃ p : X, E.Seam p := by
  obtain ⟨p,w,a,b,c,d⟩ := E.onto 1 (-1) 1 (-1)
  exact ⟨p,w,a,b,c,d⟩

theorem Seam.neg {E : EqualAxis m} {p : X} (hp : E.Seam p) : E.reverse.Seam (-p) :=
  ⟨m.W.neg_mem hp.mem,by change -p E.j = 1; rw [hp.j,neg_neg],
    by change -p E.i = -1; rw [hp.i],by change -p E.l = 1; rw [hp.l,neg_neg],
    by change -p E.k = -1; rw [hp.k]⟩

end EqualAxis
end MaxFive.Twin
end
end

/- ParSliceProbe -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParSlice

/-- Three tangent directions with equal transverse displacement. The middle one
is the mean of the two others. The peak slopes at opposite points detect a
jump both with the same tangent and with opposite tangents. -/
structure Probe (m : Twin) (p : X) where
  x : X
  y : X
  z : X
  k : ℝ
  ne : k ≠ 0
  wx : x ∈ m.W
  wy : y ∈ m.W
  wz : z ∈ m.W
  byx : m.u.b y = m.u.b x
  bzx : m.u.b z = m.u.b x
  mean : (2 : ℝ) • x = y + z
  ax : peakJet p x - peakJet (-p) x = k
  ay : peakJet p y - peakJet (-p) y = k
  az : peakJet p z - peakJet (-p) z = -k
  ox : peakJet p x - peakJet (-p) (-x) = k
  oz : peakJet p z - peakJet (-p) (-z) = -k
  base : m.shAp.oddForm x = m.shAp.oddForm z

variable {m : Twin} {p : X} {U : Set X}

theorem ray_W (hp : p ∈ m.W) (hU : U ∈ 𝓝[↑m.W] p) {d : X} (hd : d ∈ m.W) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • d ∈ U := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto (fun t : ℝ => p + t • d) (𝓝[>] 0) (𝓝[↑m.W] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun t =>
      m.W.add_mem hp (m.W.smul_mem t hd)⟩
    simpa using (tendsto_const_nhds (x := p)).add (ht.smul (tendsto_const_nhds (x := d)))
  exact hr.eventually hU

namespace Probe
variable (w : Probe m p)
include w

private lemma cannot (hp : p ∈ m.W) (bp : m.u.b p = 0) (hU : U ∈ 𝓝[↑m.W] p)
    {c : ℝ} (wc : 0 ≤ c*m.u.b w.x)
    {f : X → ℝ} (hf : Shallow f)
    (pos : ∀ z ∈ U, z ∈ m.W → 0 ≤ c*m.u.b z → peak5 z = f z)
    (neg : ∀ z ∈ U, z ∈ m.W → c*m.u.b z ≤ 0 → peak5 (-z) = f (-z)) : False := by
  have hpU : p ∈ U := mem_of_mem_nhdsWithin hp hU
  have fp := pos p hpU hp (by rw [bp,mul_zero])
  have fn := neg p hpU hp (by rw [bp,mul_zero])
  obtain ⟨K,P,Q,_,q⟩ := hf.jet_pair p
  have slope (d : X) (hd : d ∈ m.W) (bd : m.u.b d = m.u.b w.x) :
      peakJet p d - peakJet (-p) d = 2*Q d := by
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,ha,hb,jp,jn,kp,kn⟩ := (ht.and ((ray_W hp hU hd).and
      ((ray_W hp hU (m.W.neg_mem hd)).and ((Jet.full_peak p d).and
      ((Jet.full_peak (-p) d).and ((q.pos d).and (q.neg d))))))).exists
    have e := pos _ ha (m.W.add_mem hp (m.W.smul_mem t hd)) (by
      rw [map_add,map_smul,smul_eq_mul,bp,zero_add,bd,mul_left_comm]
      exact mul_nonneg ht.le wc)
    have a := neg _ hb (m.W.add_mem hp (m.W.smul_mem t (m.W.neg_mem hd))) (by
      rw [map_add,map_smul,smul_eq_mul,bp,zero_add,map_neg,bd,mul_neg,mul_neg,mul_left_comm]
      exact neg_nonpos.mpr (mul_nonneg ht.le wc))
    rw [neg_add,← smul_neg,neg_neg] at a
    change peak5 (p+t • d) = peak5 p + t*peakJet p d at jp
    change peak5 (-p+t • d) = peak5 (-p) + t*peakJet (-p) d at jn
    apply mul_left_cancel₀ ht.ne'
    linarith only [fp,fn,jp,jn,kp,kn,e,a]
  have e := congrArg Q w.mean
  rw [map_smul,smul_eq_mul,map_add] at e
  exact w.ne (by linarith only [slope _ w.wx rfl,slope _ w.wy w.byx,slope _ w.wz w.bzx,
    w.ax,w.ay,w.az,e])

theorem off (h : m.ParFace) (hp : p ∈ m.W) (bp : m.u.b p = 0)
    (e : 0 < m.u.b w.x) (hU : U ∈ 𝓝[↑m.W] p) :
    ∃ z ∈ U, z ∈ m.W ∧ m.u.g z < 0 ∧ m.u.g (-z) < 0 := by
  by_contra! hbad
  apply w.cannot hp bp hU (c := 1) (by simpa using e.le) (m.shAp.add m.u.sh)
  · intro z hz hw b
    have g : 0 ≤ m.u.g z := le_of_not_gt fun k => by
      rw [one_mul,h.b_on hw] at b
      linarith only [b,k,hbad z hz hw k]
    rw [h.peak_on hw,rel_of_nonneg g]
  · intro z hz hw b
    have g : 0 ≤ m.u.g (-z) := le_of_not_gt fun k => by
      rw [one_mul,h.b_on hw] at b
      exact k.not_ge (hbad z hz hw (by linarith only [b,k]))
    rw [h.peak_on (m.W.neg_mem hw),rel_of_nonneg g]

theorem on (h : m.ParFace) (hp : p ∈ m.W) (bp : m.u.b p = 0)
    (e : m.u.b w.x < 0) (hU : U ∈ 𝓝[↑m.W] p) :
    ∃ z ∈ U, z ∈ m.W ∧ 0 < m.u.g z ∧ 0 < m.u.g (-z) := by
  by_contra! hbad
  apply w.cannot hp bp hU (c := -1) (by simpa using e.le) m.shAp
  · intro z hz hw b
    have g : m.u.g z ≤ 0 := le_of_not_gt fun k => by
      rw [neg_one_mul,h.b_on hw] at b
      linarith only [b,k,hbad z hz hw k]
    rw [h.peak_on hw,rel_of_nonpos g,add_zero]
  · intro z hz hw b
    have g : m.u.g (-z) ≤ 0 := le_of_not_gt fun k => by
      rw [neg_one_mul,h.b_on hw] at b
      exact k.not_ge (hbad z hz hw (by linarith only [b,k]))
    rw [h.peak_on (m.W.neg_mem hw),rel_of_nonpos g,add_zero]

end Probe
end MaxFive.Twin.ParSlice
end
end

/- ParEqualGeomBits -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.Twin.EqualAxis

variable {m : Twin} (E : EqualAxis m) {p z : X}

theorem gate_values (w : z ∈ m.W) (i : z E.j < z E.i) (k : z E.l < z E.k) :
    m.u.g z = z E.i - z E.k ∧ m.u.g (-z) = z E.l - z E.j := by
  rw [E.gate w,E.gate (m.W.neg_mem w),Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,
    Pi.neg_apply,max_eq_left i.le,max_eq_left k.le,max_eq_right (neg_le_neg i.le),
    max_eq_right (neg_le_neg k.le)]
  exact ⟨rfl,by ring⟩

theorem strict_near (ij : p E.j < p E.i) (kl : p E.l < p E.k) :
    ∀ᶠ z : X in 𝓝 p, z E.j < z E.i ∧ z E.l < z E.k :=
  ((continuous_apply E.j).continuousAt.eventually_lt (continuous_apply E.i).continuousAt ij).and
    ((continuous_apply E.l).continuousAt.eventually_lt (continuous_apply E.k).continuousAt kl)

namespace Seam
variable {E} (hp : E.Seam p)
include hp

theorem near : ∀ᶠ z : X in 𝓝 p, z E.j < z E.i ∧ z E.l < z E.k :=
  E.strict_near (by rw [hp.i,hp.j]; norm_num) (by rw [hp.k,hp.l]; norm_num)

theorem four : m.FourBits p := by
  obtain ⟨hi,hk⟩ := hp.near.self_of_nhds
  obtain ⟨a,b⟩ := E.gate_values hp.mem hi hk
  refine ⟨hp.mem,by rw [a,hp.i,hp.k,sub_self],by rw [b,hp.j,hp.l,sub_self],?_⟩
  intro B C hB hC U hU
  obtain ⟨q,w,qi,qj,qk,ql⟩ := E.onto (2*B-1) (1-2*C) 0 0
  have v : ∀ᶠ z in 𝓝[↑m.W] p, z ∈ U ∧ z E.j < z E.i ∧ z E.l < z E.k :=
    (eventually_mem_set.mpr hU).and (hp.near.filter_mono nhdsWithin_le_nhds)
  have tpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hu,i,k⟩ := (tpos.and (ParSlice.ray_W hp.mem v w)).exists
  have h := m.W.add_mem hp.mem (m.W.smul_mem t w)
  obtain ⟨e,f⟩ := E.gate_values h i k
  refine ⟨_,hu,h,?_,?_⟩
  · rw [e,Pi.add_apply,Pi.add_apply,hp.i,hp.k,Pi.smul_apply,Pi.smul_apply,qi,qk,
      smul_eq_mul,smul_eq_mul]
    rcases hB with rfl|rfl
    · exact .inl ⟨rfl,by linarith only [ht]⟩
    · exact .inr ⟨rfl,by linarith only [ht]⟩
  · rw [f,Pi.add_apply,Pi.add_apply,hp.l,hp.j,Pi.smul_apply,Pi.smul_apply,ql,qj,
      smul_eq_mul,smul_eq_mul]
    rcases hC with rfl|rfl
    · exact .inl ⟨rfl,by linarith only [ht]⟩
    · exact .inr ⟨rfl,by linarith only [ht]⟩

end Seam
end MaxFive.Twin.EqualAxis
end
end

/- ParEqualGeomPeak -/
section
noncomputable section
namespace MaxFive.Twin.EqualAxis
variable {m : Twin} (E : EqualAxis m) {z p : X}

theorem peak_on (w : z ∈ m.W) :
    peak5 z = max (max (z E.i) (z E.j)) (max (z E.k) (z E.l)) := by
  have a : z E.i ≤ max (max (z E.i) (z E.j)) (max (z E.k) (z E.l)) :=
    le_max_of_le_left (le_max_left _ _)
  have b : z E.j ≤ max (max (z E.i) (z E.j)) (max (z E.k) (z E.l)) :=
    le_max_of_le_left (le_max_right _ _)
  have c : z E.k ≤ max (max (z E.i) (z E.j)) (max (z E.k) (z E.l)) :=
    le_max_of_le_right (le_max_left _ _)
  have d : z E.l ≤ max (max (z E.i) (z E.j)) (max (z E.k) (z E.l)) :=
    le_max_of_le_right (le_max_right _ _)
  refine le_antisymm ?_ (max_le (max_le (peak5_ge _ _) (peak5_ge _ _))
    (max_le (peak5_ge _ _) (peak5_ge _ _)))
  obtain ⟨j,hj⟩ := peak5_at z
  rw [hj]
  rcases E.cover j with rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  rw [(E.mem z).mp w]
  rcases E.dup with e|e|e|e <;> rw [e] <;> assumption

theorem ij : E.i ≠ E.j := by
  obtain ⟨x,_,a,b,_⟩ := E.onto 0 1 0 0
  intro e
  rw [e,b] at a
  exact one_ne_zero a

theorem ik : E.i ≠ E.k := by
  obtain ⟨x,_,a,_,b,_⟩ := E.onto 0 0 1 0
  intro e
  rw [e,b] at a
  exact one_ne_zero a

theorem il : E.i ≠ E.l := E.swapK.ik
theorem jk : E.j ≠ E.k := E.swapI.ik
theorem jl : E.j ≠ E.l := E.reverse.ik

theorem kl : E.k ≠ E.l := by
  obtain ⟨x,_,_,_,a,b⟩ := E.onto 0 0 0 1
  intro e
  rw [e,b] at a
  exact one_ne_zero a

namespace Seam
variable {E} (hp : E.Seam p)
include hp

theorem peak : peak5 p = 1 := by
  rw [E.peak_on hp.mem,hp.i,hp.j,hp.k,hp.l]
  norm_num

theorem width : 0 < peak5 p + peak5 (-p) := by rw [hp.peak,hp.neg.peak]; norm_num

theorem peak_jet (w : z ∈ m.W) : peakJet p z = max (z E.i) (z E.k) := by
  refine le_antisymm (peakJet_le fun a ha => ?_) (max_le
    (peakJet_ge (hp.i.trans hp.peak.symm) z) (peakJet_ge (hp.k.trans hp.peak.symm) z))
  have e : p a = 1 := ha.trans hp.peak
  have f (b : Fin 5) (h : b = E.i ∨ b = E.j ∨ b = E.k ∨ b = E.l) (k : p b = 1) :
      z b ≤ max (z E.i) (z E.k) := by
    rcases h with rfl|rfl|rfl|rfl
    · exact le_max_left _ _
    · rw [hp.j] at k; norm_num at k
    · exact le_max_right _ _
    · rw [hp.l] at k; norm_num at k
  by_cases k : a = E.o
  · rw [k,(E.mem _).mp w]
    exact f _ E.dup (by rw [← (E.mem _).mp hp.mem,← k,e])
  exact f _ ((E.cover a).imp_right fun h => h.imp_right fun h =>
    h.imp_right fun h => h.resolve_right k) e

theorem shallow : Shallow (fun z : m.W => peakJet p z.val) := by
  let a : Form m.W := (LinearMap.proj E.i).comp m.W.subtype
  let b : Form m.W := (LinearMap.proj E.k).comp m.W.subtype
  have e : (fun z : m.W => peakJet p z.val) = (fun z => a z + rel ((b-a) z)) := by
    funext z
    rw [hp.peak_jet z.property,LinearMap.sub_apply,rel,
      ← max_add_add_left,add_zero,add_sub_cancel]
    rfl
  rw [e]
  exact (Shallow.lin a).add (Shallow.hinge _)

end Seam

def dupBit (B : ℝ) : ℝ :=
  (if E.d = E.i then B else 0) + (if E.d = E.k then 1-B else 0)

private theorem one_winner {a : Fin 5} (w : z ∈ m.W) (ao : a ≠ E.o)
    (win : z a = peak5 z)
    (only_a : ∀ j, j ≠ E.o → z j = peak5 z → j = a) (q : X)
    (zero : ∀ i, i ≠ E.o → q i = 0) :
    peakJet z q = if E.d = a then rel (q E.o) else 0 := by
  have h : 0 ≤ peakJet z q := (zero a ao).symm.trans_le (peakJet_ge win q)
  by_cases e : E.d = a
  · rw [ite_eq_left e,rel]
    refine le_antisymm (peakJet_le fun j _ => ?_) (max_le h
      (peakJet_ge (i := E.o) (by rw [(E.mem _).mp w,e]; exact win) q))
    by_cases hj : j = E.o
    · rw [hj]; exact le_max_right _ _
    rw [zero j hj]; exact le_max_left _ _
  rw [ite_eq_right e]
  refine le_antisymm (peakJet_le fun j hj => ?_) h
  by_cases f : j = E.o
  · rw [f,(E.mem _).mp w] at hj
    exact (e (only_a E.d E.d_ne hj)).elim
  exact (zero j f).le

theorem bit_jet {B : ℝ} (w : z ∈ m.W) (hb : Bit (m.u.g z) B)
    (hi : z E.j < z E.i) (hk : z E.l < z E.k) (q : X)
    (zero : ∀ a, a ≠ E.o → q a = 0) : peakJet z q = E.dupBit B * rel (q E.o) := by
  rw [E.gate w,max_eq_left hi.le,max_eq_left hk.le] at hb
  have h := E.peak_on w
  rw [max_eq_left hi.le,max_eq_left hk.le] at h
  rcases hb with ⟨rfl,b⟩ | ⟨rfl,b⟩
  · have win : z E.k = peak5 z := (h.trans (max_eq_right (by linarith only [b]))).symm
    have a (j) (hj : j ≠ E.o) (he : z j = peak5 z) : j = E.k := by
      rcases E.cover j with rfl|rfl|rfl|rfl|rfl <;> first
        | rfl
        | exact (hj rfl).elim
        | linarith only [win,he,b,hi,hk]
    rw [E.one_winner w E.other.2.2.1 win a q zero,dupBit]
    by_cases e : E.d = E.k <;> simp [e]
  · have win : z E.i = peak5 z := (h.trans (max_eq_left (by linarith only [b]))).symm
    have a (j) (hj : j ≠ E.o) (he : z j = peak5 z) : j = E.i := by
      rcases E.cover j with rfl|rfl|rfl|rfl|rfl <;> first
        | rfl
        | exact (hj rfl).elim
        | linarith only [win,he,b,hi,hk]
    rw [E.one_winner w E.other.1 win a q zero,dupBit]
    by_cases e : E.d = E.i <;> simp [e]

end MaxFive.Twin.EqualAxis
end
end

/- ParEqualGeomNear -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.Twin.EqualAxis

variable {m : Twin} (E : EqualAxis m) {B C l t r : ℝ} {p z : X} {U : Set X}

/-- The transverse derivatives at a point and its antipode, with the winners
ordered within each pair. -/
structure Quad (F : m.Field m.W) (z : X) (B C : ℝ) : Prop where
  first : F.AtBit z B
  back : F.AtBit (-z) C
  i : z E.j < z E.i
  k : z E.l < z E.k
  pos : peakJet z E.y = E.dupBit B * rel (E.y E.o)
  neg : peakJet z (-E.y) = E.dupBit B * rel (-(E.y E.o))
  bpos : peakJet (-z) E.y = E.reverse.dupBit C * rel (E.y E.o)
  bneg : peakJet (-z) (-E.y) = E.reverse.dupBit C * rel (-(E.y E.o))

variable (F : m.Field m.W)

theorem quad (hb : F.AtBit z B) (hc : F.AtBit (-z) C) (hi : z E.j < z E.i)
    (hk : z E.l < z E.k) : E.Quad F z B C := by
  have q (i : Fin 5) (e : i ≠ E.o) : (-E.y) i = 0 := by rw [Pi.neg_apply,E.y_other e,neg_zero]
  have hj : (-z) E.reverse.j < (-z) E.reverse.i := neg_lt_neg hi
  have hl : (-z) E.reverse.l < (-z) E.reverse.k := neg_lt_neg hk
  exact ⟨hb,hc,hi,hk,
    E.bit_jet hb.mem hb.bit hi hk E.y (fun _ => E.y_other),
    E.bit_jet hb.mem hb.bit hi hk (-E.y) q,
    E.reverse.bit_jet hc.mem hc.bit hj hl E.y (fun _ => E.y_other),
    E.reverse.bit_jet hc.mem hc.bit hj hl (-E.y) q⟩

theorem Seam.generic {E : EqualAxis m} (hp : E.Seam p) (h : m.ParRange l t r)
    (hb : B = 0 ∨ B = 1) (hc : C = 0 ∨ C = 1) (hU : U ∈ 𝓝[↑m.W] p) :
    ∃ z ∈ U, E.Quad F z B C := by
  let V := {z : X | z ∈ U ∧ z E.j < z E.i ∧ z E.l < z E.k}
  have hv : V ∈ 𝓝[↑m.W] p := inter_mem hU (mem_nhdsWithin_of_mem_nhds hp.near)
  obtain ⟨z,⟨hu,hi,hk⟩,h₁,h₂,_⟩ := hp.four.good F h ∅ hb hc hv
  exact ⟨z,hu,E.quad F h₁ h₂ hi hk⟩

theorem triple (h : m.ParRange l t r) (hp : p ∈ m.W)
    (hb : Bit (m.u.g p) B) (hc : Bit (m.u.g (-p)) C)
    (hi : p E.j ≤ p E.i) (hk : p E.l ≤ p E.k) (hU : U ∈ 𝓝[↑m.W] p) :
    ∃ z ∈ U, E.Quad F z B C := by
  obtain ⟨q,w,a,b,c,d⟩ := E.onto 1 0 1 0
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have pe : ∀ᶠ z in 𝓝[↑m.W] p, U ∈ 𝓝[↑m.W] z ∧ Bit (m.u.g z) B ∧ Bit (m.u.g (-z)) C :=
    (eventually_eventually_nhdsWithin.mpr hU).and ((hb.near m.u.sh.cont).and
      (Bit.near (m.u.sh.cont.comp continuous_neg) hc) |>.filter_mono nhdsWithin_le_nhds)
  obtain ⟨s,hs,hu,b₁,c₁⟩ := (ht.and (ParSlice.ray_W hp pe w)).exists
  have u : (p + s • q) E.j < (p + s • q) E.i := by
    simp only [Pi.add_apply,Pi.smul_apply,a,b,smul_eq_mul]
    linarith only [hi,hs]
  have v : (p + s • q) E.l < (p + s • q) E.k := by
    simp only [Pi.add_apply,Pi.smul_apply,c,d,smul_eq_mul]
    linarith only [hk,hs]
  let V := {z : X | z ∈ U ∧ z E.j < z E.i ∧ z E.l < z E.k}
  have hv : V ∈ 𝓝[↑m.W] (p+s • q) := inter_mem hu (mem_nhdsWithin_of_mem_nhds (E.strict_near u v))
  obtain ⟨z,⟨hz,hj,hl⟩,e₁,e₂,_⟩ := F.at_pair h ∅ (m.W.add_mem hp (m.W.smul_mem s w)) b₁ c₁ hv
  exact ⟨z,hz,E.quad F e₁ e₂ hj hl⟩

theorem genericI (h : m.ParRange l t r) (hp : p ∈ m.W)
    (hi : p E.i = p E.j) (h₁ : p E.k < p E.i) (hk : p E.l < p E.k) (hU : U ∈ 𝓝[↑m.W] p) :
    ∃ z ∈ U, E.Quad F z 1 0 := by
  apply E.triple F h hp _ _ hi.ge hk.le hU
  · rw [E.gate hp,max_eq_left hi.ge,max_eq_left hk.le]
    exact .inr ⟨rfl,sub_pos.mpr h₁⟩
  · simp only [E.gate (m.W.neg_mem hp),Pi.neg_apply,max_eq_right (neg_le_neg hi.ge),
      max_eq_right (neg_le_neg hk.le)]
    exact .inl ⟨rfl,by linarith only [hi,h₁,hk]⟩

theorem genericK (h : m.ParRange l t r) (hp : p ∈ m.W)
    (hk : p E.k = p E.l) (h₁ : p E.i < p E.k) (hi : p E.j < p E.i) (hU : U ∈ 𝓝[↑m.W] p) :
    ∃ z ∈ U, E.Quad F z 0 1 := by
  apply E.triple F h hp _ _ hi.le hk.ge hU
  · rw [E.gate hp,max_eq_left hi.le,max_eq_left hk.ge]
    exact .inl ⟨rfl,sub_neg.mpr h₁⟩
  · simp only [E.gate (m.W.neg_mem hp),Pi.neg_apply,max_eq_right (neg_le_neg hi.le),
      max_eq_right (neg_le_neg hk.ge)]
    exact .inr ⟨rfl,by linarith only [hk,h₁,hi]⟩

end MaxFive.Twin.EqualAxis
end
end


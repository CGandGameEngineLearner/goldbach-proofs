import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part01Base
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part17CaseFrameModel
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part23EqualSingleDupRidge
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part24VertRigid
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part25ParInteriorGap

/- ParDupCases -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {C : Chart m.oddData} {p q : ℝ}

namespace ParDup

def reflect (C : Chart m.oddData) (ha : C.α=1) : Chart m.oddData where
  π := (Equiv.swap (0 : Fin 5) 4).trans C.π
  α := 1
  β := 0
  beta_nonneg := le_rfl
  beta_le_alpha := zero_le_one
  sum_le := by norm_num
  mem x := by
    change x ∈ m.oddData.V ↔ ∃ c a b : ℝ,
      x (C.π 4) = c+a ∧ x (C.π 1) = c-a ∧
      x (C.π 2) = c+b ∧ x (C.π 3) = c-b ∧ x (C.π 0) = c+1*a+0*b
    rw [C.mem x,ha,C.beta_zero ha]
    simp only [one_mul,zero_mul,add_zero]
    constructor <;> rintro ⟨c,a,b,h₁,h₂,h₃,h₄,h₅⟩ <;> exact ⟨c,a,b,h₅,h₂,h₃,h₄,h₁⟩

lemma reflect_y (ha : C.α=1) (a b i j : ℝ) :
    (reflect C ha).y a b i j = C.y a b j i := by
  apply C.ext <;> simp [Chart.y,Chart.raw,reflect,Equiv.swap_apply_def]

lemma Axis.rev (e : Axis C p q) : Axis (reflect C e.one) q p := by
  have a : (reflect C e.one).A = C.B := reflect_y e.one _ _ _ _
  have b : (reflect C e.one).B = C.A := reflect_y e.one _ _ _ _
  refine ⟨rfl,?_,?_⟩
  · rw [a,b,add_comm];exact e.hu
  rw [a,b,add_comm];exact e.hv

lemma Axis.vertical (e : Axis C p q) (hp : p=0) : m.v.b C.Z = 0 := by
  have z := e.bv
  rw [hp,zero_mul,zero_add] at z
  have b := (mul_eq_zero.mp z).resolve_left (e.ne hp)
  rw [C.B_eq,map_smul,smul_eq_mul] at b
  linarith only [b]

lemma Axis.equal (e : Axis C p q) (hp : p≠0) (eq : p=q) : m.v.b C.A + m.v.b C.B = 0 := by
  have z := e.bv
  rw [← eq,← mul_add] at z
  exact (mul_eq_zero.mp z).resolve_left hp

end ParDup

theorem ParFace.dup_cases (h : m.ParFace) (C : Chart m.oddData) (ha : C.α=1) :
    (∃ D : Chart m.oddData, D.α=1 ∧ m.v.b D.Z=0) ∨ m.v.b C.A + m.v.b C.B = 0 ∨
    ∃ D : Chart m.oddData, Nonempty (ParOpp D) := by
  obtain ⟨p,q,hu,hv⟩ := C.AB_values ha 2 0
  have e : ParDup.Axis C p q := ⟨ha,hu,hv⟩
  by_cases ep : p=0
  · exact .inl ⟨C,ha,e.vertical ep⟩
  by_cases eq : q=0
  · exact .inl ⟨_,e.rev.one,e.rev.vertical eq⟩
  right
  rcases lt_or_gt_of_ne ep with hp|hp <;> rcases lt_or_gt_of_ne eq with hq|hq
  · exact .inl (e.equal ep ((e.law h).same_negative (ParDup.even_sh C p q) hp hq))
  · exact .inr ⟨C,e.opposite h (neg_pos.mpr hp) hq (neg_neg p).symm rfl⟩
  · exact .inr ⟨_,e.rev.opposite h (neg_pos.mpr hq) hp (neg_neg q).symm rfl⟩
  exact .inl (e.equal ep ((e.law h).same_positive (ParDup.even_sh C p q) hp hq))

end MaxFive.Twin
end
end

/- ParDupAp -/
section
noncomputable section
namespace MaxFive.Twin.ParOpp

private lemma split_peak (a b : ℝ) {i j : ℝ} (hi : i ≤ 0) (hj : 0 ≤ j) :
    max (max (a+2*j) (-a)) |b| =
      max (max |a+2*i| |b| + 2*i) (max |a+2*j| |b|) := by
  rw [show |a+2*i|=max (a+2*i) (-(a+2*i)) from abs_eq_max_neg,
    show |a+2*j|=max (a+2*j) (-(a+2*j)) from abs_eq_max_neg]
  apply le_antisymm
  · refine max_le (max_le ?_ ?_) ?_
    · exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
    · apply le_max_of_le_left
      linarith only [le_max_right (a+2*i) (-(a+2*i)),
        le_max_left (max (a+2*i) (-(a+2*i))) |b|]
    exact le_max_of_le_right (le_max_right _ _)
  have p := le_max_left (a+2*j) (-a)
  have q := le_max_right (a+2*j) (-a)
  have r := le_max_left (max (a+2*j) (-a)) |b|
  have t := le_max_right (max (a+2*j) (-a)) |b|
  rw [← max_add_add_right,← max_add_add_right]
  exact max_le (max_le (max_le (by linarith only [p,r,hi,hj]) (by linarith only [q,r]))
    (by linarith only [hi,t])) (max_le (max_le (p.trans r) (by linarith only [q,r,hj])) t)

private lemma split_rel {p g q : ℝ} (e : g=q-p) : p+rel g = max p q := by
  rw [e,rel,← max_add_add_left,add_zero,add_sub_cancel]

variable {m : Twin} {C : Chart m.oddData} (s : ParOpp C)

theorem ap (h : m.ParFace) (c a b u : ℝ) :
    m.Ap (s.x c a b u) = c + max |a-2*s.A*u| |b| - 2*s.A*rel u := by
  have e := h.peak_on (s.mem c a b u)
  rw [s.g] at e
  have t : peak5 (s.x c a b u) = max (max (a+2*max (-s.A*u) (s.B*u)) (-a)) |b| + c := by
    rw [s.x_shift,peak5_shift,s.x_zero,C.peak_y]
  rw [t] at e
  have v : s.A*u+s.B*u=u := by rw [← add_mul,s.sum,one_mul]
  have rn : a+2*(-s.A*u) = a-2*s.A*u := by ring
  have rp : a+2*(s.B*u) = a+2*s.B*u := by ring
  rcases le_total 0 u with k|k
  · have i := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr s.posA.le) k
    have j := mul_nonneg s.posB.le k
    rw [max_eq_right (i.trans j),split_peak a b i j,rn,rp,abs_of_nonneg k] at e
    rw [rel_of_nonneg k]
    have r := split_rel (p := max |a-2*s.A*u| |b| + 2*(-s.A*u))
      (q := max |a+2*s.B*u| |b|)
      (g := u + max |a+2*s.B*u| |b| - max |a-2*s.A*u| |b| - (s.B-s.A)*u)
      (by linarith only [v])
    linarith only [e,r]
  have i := mul_nonpos_of_nonneg_of_nonpos s.posB.le k
  have j := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr s.posA.le) k
  rw [max_eq_left (i.trans j),split_peak a b i j,rn,rp,abs_of_nonpos k,max_comm] at e
  rw [rel_of_nonpos k]
  have r := split_rel (p := max |a-2*s.A*u| |b|)
    (q := max |a+2*s.B*u| |b| + 2*(s.B*u))
    (g := u + max |a+2*s.B*u| |b| - max |a-2*s.A*u| |b| - (s.B-s.A)*(-u))
    (by linarith only [v])
  linarith only [e,r]

end MaxFive.Twin.ParOpp
end
end

/- BorderBase -/
section
noncomputable section
namespace MaxFive.Twin

/-- The smaller response and threshold agree. The other response may vanish
    at a given point, without imposing vanishing on the entire hyperplane. -/
structure ParEdge (m : Twin) (l r : ℝ) : Prop extends m.ParBase l l r where
  lo : 0 < l
  hi : l < r
  off : ∀ x ∈ m.W, m.v.g x ≤ 0
  zero_of_neg : ∀ x ∈ m.W, m.u.g x < 0 → m.v.g x = 0

variable {m : Twin} {l r a B : ℝ} {x y z : X}

theorem Border.edge (h : m.Border a) (hr : 0 < r) (e : m.v.w = r • m.v.b) :
    m.ParEdge (a*r) r := by
  have k := h.base hr e
  exact ⟨k,mul_pos h.pos hr,mul_lt_of_lt_one_left hr h.lt,
    fun _ hx => h.strong_off h.lt (k.vw_zero hx),
    fun _ hx => h.strong_zero_of_weak_neg h.lt h.pos (k.vw_zero hx)⟩

def edgeS (m : Twin) (x : X) := m.Ap x + m.u.g x

theorem shEdgeS (m : Twin) : Shallow m.edgeS := m.shAp.add m.u.sh

namespace ParEdge
variable (h : m.ParEdge l r)
include h

theorem face : m.ParFace := h.toParBase.face h.off

theorem peak_on (hx : x ∈ m.W) : peak5 x = m.Ap x + rel (m.u.g x) := h.face.peak_on hx

theorem v_even (hx : x ∈ m.W) : m.v.g (-x) = m.v.g x := by
  have e := LinearMap.mem_ker.mp hx
  rw [m.v.b_apply,m.v.minus_eq _ (h.vw_zero (m.W.neg_mem hx))] at e
  exact (sub_eq_zero.mp e).symm

theorem zero_of_neg_rev (hx : x ∈ m.W) (hu : m.u.g (-x) < 0) : m.v.g x = 0 :=
  (h.v_even hx).symm.trans (h.zero_of_neg _ (m.W.neg_mem hx) hu)

theorem bit0 {F : m.Field m.W} (hg : F.Good z) (hu : m.u.g z < 0) : F.AtBit z 0 :=
  ⟨hg,.inl ⟨rfl,hu⟩,h.zero_of_neg _ hg.mem hu⟩

theorem alt (x : X) : m.edgeS x = m.Am x + m.u.minus.g x := by
  have e := m.sub_eq x
  rw [h.D] at e
  change m.Ap x + m.u.g x = m.Am x + (m.u.g x - m.u.delta x)
  rw [h.delta_u]
  linarith only [e]

theorem plus (x : X) :
    peak5 x = m.edgeS x + rel (-m.u.g x) + m.v.s*rel (m.v.g x) - m.p x := by
  rw [m.plus,Gate.val,Gate.val,h.sign,one_mul,edgeS]
  linarith only [rel_sub_neg (m.u.g x)]

theorem minus (x : X) :
    peak5 x = m.edgeS x + rel (-m.u.minus.g x) + m.v.s*rel (m.v.minus.g x) + m.q x := by
  rw [m.minus,Gate.val,Gate.val,show m.v.minus.s = m.v.s from rfl,
    show m.u.minus.s = m.u.s from rfl,h.sign,one_mul,h.alt]
  linarith only [rel_sub_neg (m.u.minus.g x)]

theorem balance (x : X) :
    m.p x + m.q x = rel (-m.u.g x) - rel (-m.u.minus.g x) + m.v.gap x := by
  rw [PairGate.gap,Gate.val,Gate.val,show m.v.minus.s = m.v.s from rfl]
  linarith only [h.plus x,h.minus x]

theorem bound (x : X) : m.p x + m.q x ≤ rel (-(l*m.v.b x)) + rel (r*m.v.b x) := by
  have e := m.balance x
  have p := m.u.gap_upper x
  have q := m.v.gap_upper x
  rw [h.D] at e
  rw [h.uw] at p
  rw [h.vw] at q
  linarith only [e,p,q,rel_sub_neg (l*m.v.b x)]

theorem peak_neg (hw : m.v.b x < 0) (hu : 0 ≤ m.u.g x) : peak5 x = m.edgeS x := by
  have he : m.v.w x < 0 := by rw [h.vw]; exact mul_neg_of_pos_of_neg h.pos hw
  have hv : 0 ≤ m.u.minus.g x := by
    change 0 ≤ m.u.g x - m.u.delta x
    rw [h.delta_u]
    exact sub_nonneg.mpr ((mul_neg_of_pos_of_neg h.lo hw).le.trans hu)
  have hz := h.balance x
  rw [rel_of_nonpos (neg_nonpos.mpr hu),rel_of_nonpos (neg_nonpos.mpr hv),
    sub_zero,zero_add] at hz
  obtain ⟨hp,hq⟩ := m.both_zero (hz.trans_le (m.v.gap_le_zero he.le))
  have hvg := (m.v.off_of_gap x he.ne (by rw [← hz,hp,hq,add_zero])).1
  rw [h.plus,rel_of_nonpos (neg_nonpos.mpr hu),rel_of_nonpos hvg,hp,
    mul_zero,add_zero,add_zero,sub_zero]

theorem peak_pos (hw : 0 < m.v.b x) (hv : m.v.g x ≤ 0) (hv' : m.v.minus.g x ≤ 0) :
    peak5 x = m.edgeS x := by
  have he := m.balance x
  rw [h.D,m.v.gap_off x hv hv',add_zero] at he
  have q := m.u.gap_upper x
  rw [h.uw,rel_of_nonneg (mul_pos h.lo hw).le] at q
  obtain ⟨hp,hq⟩ := m.both_zero (by linarith only [he,q])
  have hu : 0 ≤ m.u.g x := by
    by_contra! hu
    rw [hp,hq,PairGate.gap,Gate.val,Gate.val,show m.u.minus.s = m.u.s from rfl,h.sign,
      rel_of_nonpos hu.le] at he
    linarith only [he,rel_nonneg (m.u.minus.g x),mul_pos h.lo hw]
  rw [h.plus,rel_of_nonpos (neg_nonpos.mpr hu),rel_of_nonpos hv,hp,
    mul_zero,add_zero,add_zero,sub_zero]

end ParEdge
end MaxFive.Twin
end
end

/- BorderOppData -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Field

variable {m : Twin} (F : m.Field m.W) {l t r B C : ℝ} {x y z v w d p₀ p₁ q₀ q₁ : X}

structure OppSite (y z : X) (B C : ℝ) : Prop where
  first : F.AtBit z B
  back : F.AtBit (-z) C
  posN : 0 < m.N z
  peak : peakJet z y + peakJet z (-y) = 0
  odd : GeneralPoint m.W {m.shT.oddForm} z

def OppSides (y v d : X) (C : ℝ) :=
  ∀ᶠ k : ℝ in 𝓝[>] 0,
    (F.OppSite y (v + k • d) 0 C ∧ F.OppSite y (v + k • (-d)) 1 (1-C)) ∨
    (F.OppSite y (v + k • (-d)) 0 C ∧ F.OppSite y (v + k • d) 1 (1-C))

def OppBack (m : Twin) (p₀ p₁ : X) :=
  0 < m.N (-p₀) ∧ 0 < m.N (-p₁) ∧ m.T p₀ + m.T p₁ ≤ m.T (-p₀) + m.T (-p₁)

structure OppTable (y p₀ p₁ q₀ q₁ : X) : Prop where
  p0 : F.OppSite y p₀ 0 0
  p1 : F.OppSite y p₁ 1 1
  q0 : F.OppSite y q₀ 0 1
  q1 : F.OppSite y q₁ 1 0
  jump : |F.v.Q p₁ y - F.v.Q p₀ y| = |F.v.Q q₁ y - F.v.Q q₀ y|
  reverse : (m.T p₀ = 0 ∨ m.T p₁ = 0) → (m.T q₀ = 0 ∨ m.T q₁ = 0) →
    m.T p₀ + m.T p₁ = m.T q₀ + m.T q₁ ∧ (OppBack m p₀ p₁ ∨ OppBack m q₀ q₁)

variable {F}

lemma OppSite.odd_eq {A D : ℝ} (p : F.OppSite y z B C) (q : F.OppSite y x A D)
    (h : m.T z = 0) (e : m.T x = 0) : m.T (-z) = 0 ↔ m.T (-x) = 0 := by
  have d {a b : X} (ha : GeneralPoint m.W {m.shT.oddForm} a) (hb : b ∈ m.W)
      (l : m.T a = 0) (k : m.T b = 0) (u : m.T (-a) = 0) : m.T (-b) = 0 := by
    have i : m.shT.oddForm a = 0 := by rw [m.shT.oddForm_apply,l,u,sub_zero]
    have j := ha.regular m.shT.oddForm (by simp) i b hb
    rw [m.shT.oddForm_apply,k,zero_sub,neg_eq_zero] at j
    exact j
  exact ⟨d p.odd q.first.mem h e,d q.odd p.first.mem e h⟩

end MaxFive.Twin.Field
end
end

/- ParDupGeneric -/
section
noncomputable section
open Finset Filter
open scoped Topology Classical
namespace MaxFive.Twin.ParOpp

variable {m : Twin} {C : Chart m.oddData} {z d : X}

def tie (ij : Fin 5 × Fin 5) : Form X :=
  (LinearMap.proj ij.1 : Form X) - LinearMap.proj ij.2
def opposite (m : Twin) (i : Fin 5) : Form X :=
  m.shT.oddForm - m.α + LinearMap.proj i

def forms (F : m.Field m.W) : Finset (Form X) :=
  F.n.S ∪ F.t.S ∪ F.u.S ∪ F.v.S ∪ {m.shT.oddForm} ∪
    univ.image tie ∪ univ.image (opposite m)

variable {F : m.Field m.W}

lemma field_good (e : GeneralPoint m.W (forms F) z) : F.Good z := by
  refine ⟨e.mono ?_,e.mono ?_,e.mono ?_,e.mono ?_⟩ <;>
    intro l hl <;> simp [forms,hl]

lemma odd_good (e : GeneralPoint m.W (forms F) z) : GeneralPoint m.W {m.shT.oddForm} z :=
  e.mono (by intro l hl; rw [mem_singleton] at hl; simp [forms,hl])

lemma back_good (e : GeneralPoint m.oddData.V (forms F) z) (i : Fin 5)
    (h : m.shT.oddForm z - m.α z = -z i) {w : X} (k : w ∈ m.oddData.V) :
    m.shT.oddForm w - m.α w = -w i := by
  have a : opposite m i ∈ forms F := mem_union_right _ (mem_image_of_mem (opposite m) (mem_univ i))
  have b : opposite m i z = 0 := by
    change m.shT.oddForm z - m.α z + z i = 0
    rw [h,neg_add_cancel]
  have t : m.shT.oddForm w - m.α w + w i = 0 := e.regular _ a b w k
  linarith only [t]

lemma generic_side {S : Finset (Form X)} (e : GeneralPoint m.oddData.V S z)
    (hd : d ∈ m.W) (hu : m.u.b d ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, GeneralPoint m.W S (z + t • d) := by
  have zw : z ∈ m.W := ((m.V_iff_b z).mp e.mem).2
  have a : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l ∈ S,
      l (z + t • d) = 0 → ∀ w ∈ m.W, l w = 0 := by
    refine (eventually_all_finset S).mpr fun l hl => ?_
    by_cases hz : l z = 0
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      intro h w hw
      rw [map_add,hz,zero_add,map_smul,smul_eq_mul] at h
      have b := (mul_eq_zero.mp h).resolve_left (show 0 < t from ht).ne'
      let r := m.u.b w / m.u.b d
      have v : w-r • d ∈ m.oddData.V := by
        refine (m.V_iff_b _).mpr ⟨?_,m.W.sub_mem hw (m.W.smul_mem r hd)⟩
        rw [map_sub,map_smul,smul_eq_mul,show r*m.u.b d=m.u.b w from div_mul_cancel₀ _ hu,sub_self]
      have g := e.regular _ hl hz _ v
      rwa [map_sub,map_smul,b,smul_zero,sub_zero] at g
    filter_upwards [((Jet.lin (z := z) l).tendsto d).eventually_ne hz] with t ht
    exact fun h => (ht h).elim
  exact a.mono fun t ht => ⟨m.W.add_mem zw (m.W.smul_mem t hd),ht⟩

def normal (C : Chart m.oddData) := (m.v.b (C.y 0 0 1 1))⁻¹ • C.y 0 0 1 1

variable (s : ParOpp C)
include s

lemma normal_unit : m.v.b (normal C) = 1 := by
  rw [normal,map_smul,smul_eq_mul,inv_mul_cancel₀ s.diag]

lemma normal_tie (e : GeneralPoint m.W (forms F) z) {i j : Fin 5} (h : z i = z j) :
    normal C i = normal C j := by
  have a : tie (i,j) ∈ forms F := mem_union_left _
    (mem_union_right _ (mem_image_of_mem tie (mem_univ (i,j))))
  have b : tie (i,j) z = 0 := sub_eq_zero.mpr h
  have w : C.y 1 2 0 0 ∈ m.W := ((m.V_iff_b _).mp
    ((C.y_mem s.one _ _ _ _).mpr ⟨rfl,rfl⟩)).2
  have f : C.y 1 2 0 0 i = C.y 1 2 0 0 j := sub_eq_zero.mp (e.regular _ a b _ w)
  have g (k : Fin 5) : C.y 0 0 1 1 k = if C.y 1 2 0 0 k = 1 then 2 else 0 := by
    obtain ⟨r,rfl⟩ := C.π.surjective k
    fin_cases r <;> norm_num [Chart.y,Chart.raw]
  rw [normal,Pi.smul_apply,Pi.smul_apply,g,g,f]

lemma normal_peak (e : GeneralPoint m.W (forms F) z) :
    peakJet z (normal C) + peakJet z (-normal C) = 0 := by
  obtain ⟨i,hi,ui⟩ := peakJet_at z (normal C)
  obtain ⟨j,hj,uj⟩ := peakJet_at z (-normal C)
  rw [ui,uj,Pi.neg_apply,s.normal_tie e (hi.trans hj.symm),add_neg_cancel]

end MaxFive.Twin.ParOpp
end
end

/- ParDupBits -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParOpp

variable {m : Twin} {C : Chart m.oddData} (s : ParOpp C) {a b : ℝ}

def d := s.x 0 0 0 1

lemma d_mem : s.d ∈ m.W := s.mem _ _ _ _

lemma x_ray (c a b t : ℝ) : s.x c a b 0 + t • s.d = s.x c a b t := by
  rw [d,← s.x_smul,← s.x_add]
  simp

lemma x_back (c a b t : ℝ) : s.x c a b 0 + t • (-s.d) = s.x c a b (-t) := by
  rw [smul_neg,← neg_smul,s.x_ray]

def pairAt (m : Twin) (z : X) (B D : ℝ) := Bit (m.u.g z) B ∧ Bit (m.u.g (-z)) D

lemma back (h : m.ParFace) (c a b u : ℝ) :
    m.u.g (-s.x c a b u) = m.u.g (s.x c a b u) - 2*u := by
  linarith only [h.b_on (s.mem c a b u),s.bu c a b u]

lemma bound {k : ℝ} (hk : 0 < k) : -k < (s.B-s.A)*k ∧ (s.B-s.A)*k < k := by
  constructor
  · simpa using mul_lt_mul_of_pos_right (show -1 < s.B-s.A by linarith only [s.sum,s.posB]) hk
  simpa using mul_lt_mul_of_pos_right (show s.B-s.A < 1 by linarith only [s.sum,s.posA]) hk

private lemma both_near {P : ℝ → Prop} (h : ∀ᶠ u : ℝ in 𝓝 0, P u) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k ∧ P k ∧ P (-k) := by
  have n : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  exact (show ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k from eventually_mem_nhdsWithin).and
    ((h.and (n.eventually h)).filter_mono nhdsWithin_le_nhds)

private lemma linear_near {a b : ℝ} (h : b < a) (r : ℝ) :
    ∀ᶠ u : ℝ in 𝓝 0, b < a+r*u := by
  have c : Continuous (fun u : ℝ => a+r*u) := by fun_prop
  exact c.continuousAt.eventually_const_lt (by simpa using h)

lemma bits_right (h : m.ParFace) (c : ℝ) (ha : |b| < a) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, pairAt m (s.x c a b k) 1 1 ∧ pairAt m (s.x c a b (-k)) 0 0 := by
  have g : ∀ᶠ u : ℝ in 𝓝 0, m.u.g (s.x c a b u) = 3*u - (s.B-s.A)*|u| := by
    filter_upwards [linear_near ha (2*s.B),linear_near ha (-(2*s.A))] with u i j
    rw [neg_mul,← sub_eq_add_neg] at j
    rw [s.g,abs_of_pos ((abs_nonneg _).trans_lt i),abs_of_pos ((abs_nonneg _).trans_lt j),
      max_eq_left i.le,max_eq_left j.le]
    linear_combination 2*u*s.sum
  filter_upwards [both_near g] with k ⟨hk,i,j⟩
  rw [abs_of_pos hk] at i
  rw [abs_neg,abs_of_pos hk] at j
  obtain ⟨l,r⟩ := s.bound hk
  refine ⟨⟨.inr ⟨rfl,?_⟩,.inr ⟨rfl,?_⟩⟩,⟨.inl ⟨rfl,?_⟩,.inl ⟨rfl,?_⟩⟩⟩ <;>
    linarith only [s.back h c a b k,s.back h c a b (-k),i,j,l,r,hk]

lemma bits_left (h : m.ParFace) (c : ℝ) (ha : |b| < -a) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, pairAt m (s.x c a b k) 0 0 ∧ pairAt m (s.x c a b (-k)) 1 1 := by
  have g : ∀ᶠ u : ℝ in 𝓝 0, m.u.g (s.x c a b u) = -u - (s.B-s.A)*|u| := by
    filter_upwards [linear_near ha (-(2*s.B)),linear_near ha (2*s.A)] with u i j
    rw [neg_mul,← neg_add] at i
    rw [show -a+2*s.A*u = -(a-2*s.A*u) by ring] at j
    rw [s.g,abs_of_neg (neg_pos.mp ((abs_nonneg _).trans_lt i)),
      abs_of_neg (neg_pos.mp ((abs_nonneg _).trans_lt j)),max_eq_left i.le,max_eq_left j.le]
    linear_combination -2*u*s.sum
  filter_upwards [both_near g] with k ⟨hk,i,j⟩
  rw [abs_of_pos hk] at i
  rw [abs_neg,abs_of_pos hk] at j
  obtain ⟨l,r⟩ := s.bound hk
  refine ⟨⟨.inl ⟨rfl,?_⟩,.inl ⟨rfl,?_⟩⟩,⟨.inr ⟨rfl,?_⟩,.inr ⟨rfl,?_⟩⟩⟩ <;>
    linarith only [s.back h c a b k,s.back h c a b (-k),i,j,l,r,hk]

lemma bits_outer (h : m.ParFace) (c : ℝ) (ha : |a| < |b|) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, pairAt m (s.x c a b k) 1 0 ∧ pairAt m (s.x c a b (-k)) 0 1 := by
  have g : ∀ᶠ u : ℝ in 𝓝 0, m.u.g (s.x c a b u) = u - (s.B-s.A)*|u| := by
    have f : Continuous (fun u : ℝ => |a+2*s.B*u|) := by fun_prop
    have d : Continuous (fun u : ℝ => |a-2*s.A*u|) := by fun_prop
    filter_upwards [f.continuousAt.eventually_lt_const
      (by simpa using ha : |a+2*s.B*0| < |b|), d.continuousAt.eventually_lt_const
      (by simpa using ha : |a-2*s.A*0| < |b|)] with u i j
    rw [s.g,max_eq_right i.le,max_eq_right j.le,add_sub_cancel_right]
  filter_upwards [both_near g] with k ⟨hk,i,j⟩
  rw [abs_of_pos hk] at i
  rw [abs_neg,abs_of_pos hk] at j
  obtain ⟨l,r⟩ := s.bound hk
  refine ⟨⟨.inr ⟨rfl,?_⟩,.inl ⟨rfl,?_⟩⟩,⟨.inl ⟨rfl,?_⟩,.inr ⟨rfl,?_⟩⟩⟩ <;>
    linarith only [s.back h c a b k,s.back h c a b (-k),i,j,l,r,hk]

end MaxFive.Twin.ParOpp
end
end

/- BorderOppGeom -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Field

variable {m : Twin} (F : m.Field m.W) {l t r B C : ℝ} {x y z v w d p₀ p₁ q₀ q₁ : X}

namespace Opp

def Rays (v d : X) (k : ℝ) (p q : X) :=
  (p = v + k • d ∧ q = v + k • (-d)) ∨ (p = v + k • (-d) ∧ q = v + k • d)

variable {F} {k : ℝ}

lemma extract (h : (F.OppSite y (v + k • d) 0 C ∧ F.OppSite y (v + k • (-d)) 1 (1-C)) ∨
    (F.OppSite y (v + k • (-d)) 0 C ∧ F.OppSite y (v + k • d) 1 (1-C))) :
    ∃ p q, F.OppSite y p 0 C ∧ F.OppSite y q 1 (1-C) ∧ Rays v d k p q := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨_,_,a,b,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,_,a,b,.inr ⟨rfl,rfl⟩⟩

lemma Rays.both {P : X → Prop} (h : Rays v d k p₀ p₁) :
    (P p₀ ∧ P p₁) ↔ (P (v + k • d) ∧ P (v + k • (-d))) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact and_comm

lemma Rays.mag (h : Rays v d k p₀ p₁) (f : X → ℝ) :
    |f p₁ - f p₀| = |f (v + k • d) - f (v + k • (-d))| := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact abs_sub_comm _ _
  · rfl

lemma Rays.sum (h : Rays v d k p₀ p₁) (f : X → ℝ) :
    f p₀ + f p₁ = f (v + k • d) + f (v + k • (-d)) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact add_comm _ _

lemma approach (v d : X) : Tendsto (fun k : ℝ => v + k • d) (𝓝[>] 0) (𝓝 v) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := v)).add (ht.smul (tendsto_const_nhds (x := d)))

lemma translated {f : X → ℝ} {V W : Submodule ℝ X}
    (p : Profile V f) (q : Profile W f) (hf : Shallow f)
    (hv : GeneralPoint V p.S v) (hw : GeneralPoint V p.S w) (d y : X) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, GeneralPoint W q.S (v + k • d) →
      GeneralPoint W q.S (w + k • d) →
      q.Q (v + k • d) y - q.Q (w + k • d) y = p.Q v y - p.Q w y := by
  have e : ∀ᶠ x : X in 𝓝 0,
      f (v+x) - f (w+x) = f v - f w + (p.Q v x - p.Q w x) := by
    filter_upwards [hf.jet_local_zero (p.jet hv),hf.jet_local_zero (p.jet hw)] with x a b
    rw [a,b,Profile.d,Profile.d]
    ring
  have s : Tendsto (fun k : ℝ => k • d) (𝓝[>] 0) (𝓝 (0:X)) := by
    simpa using approach 0 d
  filter_upwards [s.eventually (eventually_eventually_nhds.mpr e)] with k h
  intro a b
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,i,j,g⟩ := (hp.and ((q.jet a y).and ((q.jet b y).and
    ((approach (k • d) y).eventually h)))).exists
  have f₀ := h.self_of_nhds
  rw [← add_assoc,← add_assoc,i,j,map_add,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,Profile.d,Profile.d] at g
  simp only [map_smul,smul_eq_mul] at f₀ g
  apply mul_left_cancel₀ ht.ne'
  linarith only [f₀,g]

lemma compare_jump (hv : (m.field m.oddData.V).Good v) (hw : (m.field m.oddData.V).Good w)
    (F : m.Field m.W) (d y : X) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ p₀ p₁ q₀ q₁, Rays v d k p₀ p₁ → Rays w d k q₀ q₁ →
      F.Good p₀ → F.Good p₁ → F.Good q₀ → F.Good q₁ →
      |F.v.Q p₁ y - F.v.Q p₀ y| = |F.v.Q q₁ y - F.v.Q q₀ y| := by
  let G := m.field m.oddData.V
  filter_upwards [translated G.v F.v m.v.sh hv.v hw.v d y,
    translated G.v F.v m.v.sh hv.v hw.v (-d) y] with k a b
  intro p₀ p₁ q₀ q₁ p q h₀ h₁ k₀ k₁
  obtain ⟨i,j⟩ := (p.both (P := F.Good)).mp ⟨h₀,h₁⟩
  obtain ⟨g,h⟩ := (q.both (P := F.Good)).mp ⟨k₀,k₁⟩
  rw [p.mag (fun x => F.v.Q x y),q.mag (fun x => F.v.Q x y)]
  congr 1
  linarith only [a i.v g.v,b j.v h.v]

structure RayLaw (m : Twin) (v d : X) (k : ℝ) : Prop where
  van : (m.T (v + k • d) = 0 → m.T v = 0) ∧
    (m.T (v + k • (-d)) = 0 → m.T v = 0)
  sums : m.T (v + k • d) + m.T (v + k • (-d)) =
    2 * m.T v + k * (2 * (m.field m.oddData.V).t.K d)
  pos : 0 < m.N (-v) → 0 < m.N (-(v + k • d)) ∧ 0 < m.N (-(v + k • (-d)))

lemma ray_law (hv : (m.field m.oddData.V).Good v) (d : X) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, RayLaw m v d k := by
  let G := m.field m.oddData.V
  have a (x : X) : ∀ᶠ k : ℝ in 𝓝[>] 0, m.T (v + k • x) = 0 → m.T v = 0 := by
    by_cases h : m.T v = 0
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [((G.t.jet hv.t).tendsto x).eventually_ne h] with k l
    exact fun g => (l g).elim
  have b (x : X) : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < m.N (-v) → 0 < m.N (-(v + k • x)) := by
    by_cases h : 0 < m.N (-v)
    · filter_upwards [((m.shN.cont.tendsto _).comp (approach v x).neg).eventually_const_lt h] with k l
      exact fun _ => l
    · exact Eventually.of_forall fun _ g => (h g).elim
  filter_upwards [a d,a (-d),b d,b (-d),G.t.jet hv.t d,G.t.jet hv.t (-d)] with k i j p q e f
  refine ⟨⟨i,j⟩,?_,fun l => ⟨p l,q l⟩⟩
  rw [e,f]
  change _ = 2 * m.T v + k * (2 * G.t.K d)
  linear_combination k * (G.t.d_sum v d)

lemma RayLaw.zero (h : RayLaw m v d k) (a : Rays v d k p₀ p₁)
    (e : m.T p₀ = 0 ∨ m.T p₁ = 0) : m.T v = 0 := by
  have b := (a.both (P := fun p => m.T p = 0 → m.T v = 0)).mpr h.van
  exact e.elim b.1 b.2

lemma RayLaw.back (h : RayLaw m v d k) (a : Rays v d k p₀ p₁)
    (e : m.T v = 0) (n : 0 < m.N (-v)) (p : 0 ≤ m.T (-v)) : OppBack m p₀ p₁ := by
  have b := (a.both (P := fun z => 0 < m.N (-z))).mpr (h.pos n)
  refine ⟨b.1,b.2,?_⟩
  have g : m.shT.oddForm p₀ + m.shT.oddForm p₁ = 2*m.shT.oddForm v := by
    rw [a.sum,map_add,map_add,map_smul,map_smul,map_neg,smul_eq_mul,smul_eq_mul]
    ring
  simp only [m.shT.oddForm_apply] at g
  linarith only [g,e,p]

end Opp

open Opp

theorem make_opp (h : m.ParBase l t r) (y : X)
    (hv : (m.field m.oddData.V).Good v) (hw : (m.field m.oddData.V).Good w)
    (_hd : d ∈ m.W) (hn : m.T v = 0 → m.T w = 0 → 0 < m.N (-v) ∨ 0 < m.N (-w))
    (p : F.OppSides y v d 0) (q : F.OppSides y w d 1) :
    ∃ p₀ p₁ q₀ q₁, F.OppTable y p₀ p₁ q₀ q₁ := by
  obtain ⟨k,a,b,j,i,lw⟩ := (p.and (q.and ((compare_jump hv hw F d y).and
    ((ray_law hv d).and (ray_law hw d))))).exists
  obtain ⟨p₀,p₁,p0,p1,u⟩ := extract a
  obtain ⟨q₀,q₁,q0,q1,z⟩ := extract b
  rw [sub_zero] at p1
  rw [sub_self] at q1
  refine ⟨p₀,p₁,q₀,q₁,p0,p1,q0,q1,
    j _ _ _ _ u z p0.first.good p1.first.good q0.first.good q1.first.good,?_⟩
  intro hp hq
  have ev := i.zero u hp
  have ew := lw.zero z hq
  refine ⟨?_,?_⟩
  · rw [u.sum,z.sum,i.sums,lw.sums,ev,ew]
  · have vm : v ∈ m.W := (m.V_iff_b v |>.mp hv.mem).2
    have wm : w ∈ m.W := (m.V_iff_b w |>.mp hw.mem).2
    rcases hn ev ew with nv|nw
    · exact .inl (i.back u ev nv (h.nonneg (m.W.neg_mem vm)).1)
    · exact .inr (lw.back z ew nw (h.nonneg (m.W.neg_mem wm)).1)

end MaxFive.Twin.Field
end
end

/- BorderOppFixed -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Field

variable {m : Twin} (F : m.Field m.W) {l t r B C : ℝ} {x y z v w d p₀ p₁ q₀ q₁ : X}

def OppDry (z y : X) := F.total z y = 0 ∧ F.total z (-y) = 0

lemma opp_loss {z : X} (n : 0 < m.N z) (y : X) : F.total z y = F.t.loss z y := by
  rw [total,F.n.loss_zero n,add_zero]

lemma opp_both {z : X} (n : 0 < m.N z) (p : 0 < m.T z) : F.OppDry z y := by
  rw [OppDry,F.opp_loss n,F.opp_loss n,F.t.loss_zero p,F.t.loss_zero p]
  exact ⟨rfl,rfl⟩

lemma opp_zero_T (h : m.ParBase l t r) (k : F.AtBit z B)
    (n : 0 < m.N z) (p : ¬ F.OppDry z y) : m.T z = 0 :=
  le_antisymm (le_of_not_gt fun a => p (F.opp_both n a)) (h.nonneg k.mem).1

lemma opp_equiv (h : m.ParBase l t r) {A D : ℝ}
    (p : F.OppSite y z B A) (q : F.OppSite y x B D) (hy : m.v.b y = 1)
    (ha : 0 < t-l*B) (hb : t-l*B < r) (tz : m.T z = 0) (tx : m.T x = 0) :
    F.total z y = F.total x y ∧ F.total z (-y) = F.total x (-y) := by
  rw [F.opp_loss p.posN,F.opp_loss q.posN,F.opp_loss p.posN,F.opp_loss q.posN]
  exact F.fixed_p h p.first q.first hy ha hb p.posN tz q.posN tx

lemma opp_anti (h : m.ParBase l t r) {A D : ℝ}
    (p : F.OppSite y z B A) (q : F.OppSite y x B D) (hy : m.v.b y = 1)
    (ha : 0 < t-l*B) (hb : t-l*B < r) (tz : m.T z = 0) (tx : m.T x = 0)
    (nz : ¬ F.OppDry z y) :
    F.t.loss (-z) y = F.t.loss (-x) y ∧ F.t.loss (-z) (-y) = F.t.loss (-x) (-y) := by
  obtain ⟨a,b⟩ := F.fixed_p h p.first q.first hy ha hb p.posN tz q.posN tx
  have pos : 0 < F.t.loss z y ∨ 0 < F.t.loss z (-y) := by
    by_contra! e
    apply nz
    rw [OppDry,F.opp_loss p.posN,F.opp_loss p.posN]
    exact ⟨le_antisymm e.1 (F.t.loss_nonneg tz.ge _),le_antisymm e.2 (F.t.loss_nonneg tz.ge _)⟩
  have d := F.t.d_of_loss tz.ge tx.ge a b pos
  rcases (h.nonneg p.back.mem).1.eq_or_lt with e|e
  · exact F.t.loss_of_d e.symm ((p.odd_eq q tz tx).mp e.symm)
      (F.t.d_reverse_eq p.first.good.t q.first.good.t d)
  · have u : 0 < m.T (-x) := lt_of_le_of_ne (h.nonneg q.back.mem).1
      (fun k => e.ne' ((p.odd_eq q tz tx).mpr k.symm))
    simp only [F.t.loss_zero e,F.t.loss_zero u,and_self]

lemma opp_conflict (h : m.ParBase l t r) (hl : l ≠ 0)
    (p : F.OppSite y z B 0) (q : F.OppSite y x B 1) (hy : m.v.b y = 1)
    (ha : 0 < t-l*B) (hb : t-l*B < r)
    (nz : ¬ F.OppDry z y) (nx : ¬ F.OppDry x y)
    (hn : 0 < m.N (-z) ∨ 0 < m.N (-x)) : False := by
  have tz := F.opp_zero_T h p.first p.posN nz
  have tx := F.opp_zero_T h q.first q.posN nx
  obtain ⟨a,b⟩ := F.opp_anti h p q hy ha hb tz tx nz
  have g := F.fixed_Q_of_N h p.first q.first hy ha hb p.posN tz q.posN tx
    (p.peak.trans q.peak.symm)
  have v := F.vd_eq (F.Q_reverse p.first.good q.first.good g)
  have d : F.total (-z) y - F.total (-x) y = -l := by
    rw [F.bit_balance h p.back,F.bit_balance h q.back,v,hy]
    ring
  have e : F.total (-z) (-y) - F.total (-x) (-y) = l := by
    rw [F.bit_balance h p.back,F.bit_balance h q.back,F.v.d_opposite_eq v,map_neg,hy]
    ring
  unfold total at d e
  apply hl
  rcases hn with h₁|h₂
  · rw [F.n.loss_zero h₁] at d e
    linarith only [a,b,d,e,F.par_q_nonneg h q.back.good y,F.par_q_nonneg h q.back.good (-y)]
  · rw [F.n.loss_zero h₂] at d e
    linarith only [a,b,d,e,F.par_q_nonneg h p.back.good y,F.par_q_nonneg h p.back.good (-y)]

lemma opp_any (h : m.ParBase l t r) (hy : m.v.b y = 1)
    (k : F.AtBit z B) (ha : 0 < t-l*B) (hb : t-l*B < r)
    (hne : F.v.K y ≠ t-l*B-r/2) : ¬ F.OppDry z y :=
  fun e => hne (F.par_dry h k hy ha hb e.1 e.2).1

theorem interior_opp (h : m.ParInterior l t r) (hy : m.v.b y = 1)
    (a : F.OppTable y p₀ p₁ q₀ q₁) : False := by
  obtain ⟨b,hb,hne⟩ := F.nonexceptional h y
  rcases hb with rfl|rfl
  · obtain ⟨i,j⟩ := h.threshold a.p0.first.bit
    have u := F.opp_any h.toParBase hy a.p0.first i j hne
    have v := F.opp_any h.toParBase hy a.q0.first i j hne
    have z := F.opp_zero_T h.toParBase a.p0.first a.p0.posN u
    have w := F.opp_zero_T h.toParBase a.q0.first a.q0.posN v
    apply F.opp_conflict h.toParBase h.ne a.p0 a.q0 hy i j u v
    exact (a.reverse (.inl z) (.inl w)).2.imp And.left And.left
  · obtain ⟨i,j⟩ := h.threshold a.p1.first.bit
    have u := F.opp_any h.toParBase hy a.p1.first i j hne
    have v := F.opp_any h.toParBase hy a.q1.first i j hne
    have z := F.opp_zero_T h.toParBase a.p1.first a.p1.posN u
    have w := F.opp_zero_T h.toParBase a.q1.first a.q1.posN v
    apply F.opp_conflict h.toParBase h.ne a.q1 a.p1 hy i j v u
    exact (a.reverse (.inr z) (.inr w)).2.symm.imp (fun e => e.2.1) (fun e => e.2.1)

end MaxFive.Twin.Field
end
end

/- BorderOppEdge -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Field

variable {m : Twin} (F : m.Field m.W) {l t r B C : ℝ} {x y z v w d p₀ p₁ q₀ q₁ : X}

open ParSlope

lemma edge_report0 (h : m.ParEdge l r) (hy : m.v.b y = 1) (k : F.AtBit z 0) :
    Report r l (F.v.K y) (F.v.Q z y) (F.total z y) (F.total z (-y)) := by
  simpa only [mul_zero,sub_zero] using F.par_report h.toParBase k hy
    (by simpa using h.lo) (by simpa using h.hi)

lemma edge_report1 (h : m.ParEdge l r) (hy : m.v.b y = 1) (k : F.AtBit z 1)
    (hk : F.v.K y = l-r/2) :
    l-1/2 ≤ F.v.Q z y ∧ 0 < F.total z y := by
  have n := F.par_nonneg h.toParBase k.good (-y)
  rw [F.bit_balance h.toParBase k,F.par_fall h.toParBase hy,mul_one,sub_self] at n
  have p : rise r (F.parY r z y) ≤ 0 := by linarith only [n]
  have u : F.parY r z y ≤ 0 := by
    by_contra! u
    rw [rise_min u] at p
    exact (lt_min h.pos u).not_ge p
  rw [parY] at u
  have e : l-1/2 ≤ F.v.Q z y := by linarith only [u,hk]
  refine ⟨e,?_⟩
  have v : 0 < F.parX r z y := by rw [parX];linarith only [e,hk,h.lo]
  rw [F.bit_balance h.toParBase k,F.par_rise h.toParBase hy,rise_min v,
    mul_one,sub_self,neg_zero,zero_mul,zero_add]
  exact lt_min h.pos v

def OppHigh (z y : X) := 0 < F.total z y ∧ 0 < F.total z (-y)

lemma edge_high (h : m.ParEdge l r) (hy : m.v.b y = 1) (k : F.AtBit z 0)
    (hk : F.v.K y = l-r/2) (e : -1/2 < F.v.Q z y) : F.OppHigh z y := by
  have g := F.edge_report0 h hy k
  rw [OppHigh,g.up,g.dn]
  refine ⟨sub_pos.mpr (lt_min h.hi (by linarith only [e,hk])),?_⟩
  have a : -l < min 0 (1/2-r/2-F.v.K y + F.v.Q z y) :=
    lt_min (neg_lt_zero.mpr h.lo) (by linarith only [e,hk])
  linarith only [a]

lemma edge_pin (h : m.ParEdge l r) (hy : m.v.b y = 1) (k : F.AtBit z 0)
    (hk : F.v.K y = l-r/2) (u : ¬ F.OppHigh z y) : F.v.Q z y = -1/2 := by
  have g := F.edge_report0 h hy k
  have a : F.v.Q z y ≤ -1/2 := le_of_not_gt fun e => u (F.edge_high h hy k hk e)
  exact le_antisymm a (by linarith only [g.bounds.2.2.1,hk])

end MaxFive.Twin.Field
end
end

/- BorderOpp -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Field

variable {m : Twin} (F : m.Field m.W) {l t r B C : ℝ} {x y z v w d p₀ p₁ q₀ q₁ : X}

lemma edge_seed (h : m.ParEdge l r) (hy : m.v.b y = 1)
    (a : F.OppTable y p₀ p₁ q₀ q₁) : F.OppDry p₀ y ∨ F.OppDry q₀ y := by
  by_contra! e
  have i : 0 < l-l*0 := by simpa using h.lo
  have j : l-l*0 < r := by simpa using h.hi
  have u := F.opp_zero_T h.toParBase a.p0.first a.p0.posN e.1
  have v := F.opp_zero_T h.toParBase a.q0.first a.q0.posN e.2
  exact F.opp_conflict h.toParBase h.lo.ne' a.p0 a.q0 hy i j e.1 e.2
    ((a.reverse (.inl u) (.inl v)).2.imp And.left And.left)

lemma edge_pair (h : m.ParEdge l r) (hy : m.v.b y = 1)
    (a : F.OppTable y p₀ p₁ q₀ q₁) :
    F.v.K y = l-r/2 ∧ F.OppDry p₀ y ∧ F.OppDry q₀ y ∧
      (OppBack m p₀ p₁ ∨ OppBack m q₀ q₁) := by
  have s := F.edge_seed h hy a
  have k : F.v.K y = l-r/2 := by
    rcases s with u|u
    · exact ((F.edge_report0 h hy a.p0.first).dry u.1 u.2).1
    · exact ((F.edge_report0 h hy a.q0.first).dry u.1 u.2).1
  have z := F.opp_zero_T h.toParBase a.p1.first a.p1.posN
    (fun e => (F.edge_report1 h hy a.p1.first k).2.ne' e.1)
  have w := F.opp_zero_T h.toParBase a.q1.first a.q1.posN
    (fun e => (F.edge_report1 h hy a.q1.first k).2.ne' e.1)
  obtain ⟨dt,b⟩ := a.reverse (.inr z) (.inr w)
  rw [z,w,add_zero,add_zero] at dt
  refine ⟨k,?_⟩
  rcases (h.nonneg a.p0.first.mem).1.eq_or_lt with u|u
  · have i : 0 < l-l*0 := by simpa using h.lo
    have j : l-l*0 < r := by simpa using h.hi
    obtain ⟨e,f⟩ := F.opp_equiv h.toParBase a.p0 a.q0 hy i j u.symm (u.trans dt).symm
    rcases s with p|q
    · exact ⟨p,⟨e.symm.trans p.1,f.symm.trans p.2⟩,b⟩
    · exact ⟨⟨e.trans q.1,f.trans q.2⟩,q,b⟩
  · exact ⟨F.opp_both a.p0.posN u,F.opp_both a.q0.posN (u.trans_eq dt),b⟩

lemma edge_reverse_clash (h : m.ParEdge l r)
    (p : F.OppSite y z 0 B) (q : F.OppSite y x 1 C) (d : F.OppDry z y)
    (rev : OppBack m z x) (s : 0 < F.total (-z) y) (t : 0 < F.total (-x) y)
    (u : F.OppHigh (-z) y ∨ F.OppHigh (-x) y) : False := by
  have tz := F.opp_zero_T h.toParBase p.back rev.1 (fun e => s.ne' e.1)
  have tx := F.opp_zero_T h.toParBase q.back rev.2.1 (fun e => t.ne' e.1)
  have z₀ : m.T z = 0 := by
    linarith only [rev.2.2,tz,tx,(h.nonneg p.first.mem).1,(h.nonneg q.first.mem).1]
  have l := F.t.loss_pair_min z₀ y
  rw [OppDry,F.opp_loss p.posN,F.opp_loss p.posN] at d
  have g : -2 * F.t.K y ≤ 0 := by linarith only [l,d.1,d.2]
  rcases u with u|u
  · rw [OppHigh,F.opp_loss rev.1,F.opp_loss rev.1] at u
    have a := F.t.loss_pair_eq tz.ge u.1 u.2
    linarith only [a,g,u.1,u.2]
  · rw [OppHigh,F.opp_loss rev.2.1,F.opp_loss rev.2.1] at u
    have a := F.t.loss_pair_eq tx.ge u.1 u.2
    linarith only [a,g,u.1,u.2]

theorem edge_opp (h : m.ParEdge l r) (hy : m.v.b y = 1)
    (a : F.OppTable y p₀ p₁ q₀ q₁) : False := by
  obtain ⟨k,p,q,b⟩ := F.edge_pair h hy a
  have dp := ((F.edge_report0 h hy a.p0.first).dry p.1 p.2).2
  have dq := ((F.edge_report0 h hy a.q0.first).dry q.1 q.2).2
  rcases b with s|s
  · have g := F.edge_high h hy a.p0.back k (by
      rw [F.v.Q_neg a.p0.first.good.v,dp];norm_num)
    exact F.edge_reverse_clash h a.p0 a.p1 p s g.1 (F.edge_report1 h hy a.p1.back k).2 (.inl g)
  · have dh : ¬ F.OppHigh (-q₁) y := fun u =>
      F.edge_reverse_clash h a.q0 a.q1 q s (F.edge_report1 h hy a.q0.back k).2 u.1 (.inr u)
    have e := F.edge_pin h hy a.q1.back k dh
    rw [F.v.Q_neg a.q1.first.good.v] at e
    have g := (F.edge_report1 h hy a.p1.first k).1
    have j := (F.edge_report1 h hy a.p1.back k).1
    rw [F.v.Q_neg a.p1.first.good.v] at j
    have m : |F.v.Q p₁ y - F.v.Q p₀ y| < 1 := by
      rw [abs_lt]
      constructor <;> linarith only [g,j,dp,h.lo]
    rw [a.jump,dq,show F.v.Q q₁ y = 1/2 by linarith only [e]] at m
    norm_num at m

end MaxFive.Twin.Field
end
end

/- ParDup -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParOpp

variable {m : Twin} {C : Chart m.oddData} {F : m.Field m.W} {z w : X}
variable {l t r : ℝ} (s : ParOpp C)

def first (C : Chart m.oddData) (z : X) := (z (C.π 0)-z (C.π 1))/2
def second (C : Chart m.oddData) (z : X) := (z (C.π 2)-z (C.π 3))/2

lemma first_x (c a b : ℝ) : first C (s.x c a b 0) = a := by
  simp only [first,x,Pi.add_apply,Pi.smul_apply,smul_eq_mul,unit5,C.y0,C.y1]
  ring

lemma second_x (c a b : ℝ) : second C (s.x c a b 0) = b := by
  simp only [second,x,Pi.add_apply,Pi.smul_apply,smul_eq_mul,unit5,C.y2,C.y3]
  ring

lemma in_V (c a b : ℝ) : s.x c a b 0 ∈ m.oddData.V :=
  (m.V_iff_b _).mpr ⟨by rw [s.bu,mul_zero],s.mem c a b 0⟩

lemma central_peak (c a b : ℝ) : peak5 (s.x c a b 0) = max |a| |b| + c := by
  rw [s.x_shift,peak5_shift,s.x_zero,C.peak_y,mul_zero,mul_zero,max_self,
    mul_zero,add_zero,← abs_eq_max_neg]

lemma central_neg (c a b : ℝ) : peak5 (-s.x c a b 0) = max |a| |b| - c := by
  rw [s.x_neg,neg_zero,s.central_peak,abs_neg,abs_neg,sub_eq_add_neg]

include s

lemma central (hz : z ∈ m.oddData.V) :
    ∃ c, s.x c (first C z) (second C z) 0 = z := by
  obtain ⟨hu,hw⟩ := (m.V_iff_b z).mp hz
  obtain ⟨c,a,b,u,rfl⟩ := s.surj hw
  rw [s.bu] at hu
  exact ⟨c,by rw [show u=0 by linarith only [hu],s.first_x,s.second_x]⟩

lemma carrier (h : m.ParBase l t r) (g : ∀ x ∈ m.W, m.v.g x=0) (hz : z ∈ m.oddData.V) :
    peak5 z = m.N z - m.T z + m.α z := by
  have hw : z ∈ m.W := ((m.V_iff_b z).mp hz).2
  rw [h.peak_eq hw (g _ hw).le,Twin.Ap,s.g_zero hz,g _ hw,rel_of_nonpos le_rfl]
  ring

lemma orient (h : m.ParBase l t r) (g : ∀ x ∈ m.W, m.v.g x=0) :
    ∃ a : ℝ, |a|=1 ∧ 0 < m.N (s.x 0 a a 0) := by
  by_cases b : 0 < m.N (s.x 0 1 1 0)
  · exact ⟨1,abs_one,b⟩
  refine ⟨-1,by norm_num,?_⟩
  have k := s.in_V 0 1 1
  have u := s.carrier h g k
  have v := s.carrier h g (m.oddData.V.neg_mem k)
  have j := (h.nonneg (m.W.neg_mem (s.mem 0 1 1 0))).1
  rw [s.central_peak,abs_one,max_self] at u
  rw [s.central_neg,abs_one,max_self,map_neg] at v
  rw [s.x_neg,neg_zero] at v j
  linarith only [u,v,j,le_of_not_gt b,(h.nonneg (s.mem 0 1 1 0)).1]

structure Chosen (F : m.Field m.W) (z : X) : Prop where
  good : (m.field m.oddData.V).Good z
  regular : GeneralPoint m.oddData.V (forms F) z
  pos : 0 < m.N z

lemma choose_wings (h : m.ParBase l t r) (g : ∀ x ∈ m.W, m.v.g x=0) (F : m.Field m.W) :
    ∃ z w, Chosen F z ∧ Chosen F w ∧
      |second C z| < |first C z| ∧ |first C w| < |second C w| := by
  obtain ⟨a,ha,hn⟩ := s.orient h g
  have hit (u : X) : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < m.N (s.x 0 a a 0 + k • u) :=
    ((m.shN.cont.tendsto (s.x 0 a a 0)).comp (Field.Opp.approach (s.x 0 a a 0) u)).eventually_const_lt hn
  have hp : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k := eventually_mem_nhdsWithin
  obtain ⟨k,hk,x,y⟩ := (hp.and ((hit (s.x 0 a 0 0)).and (hit (s.x 0 0 a 0)))).exists
  simp only [← s.x_smul,← s.x_add,mul_zero,add_zero] at x y
  have hk' : |a| < |a+k*a| := by
    rw [show a+k*a=(1+k)*a by ring,abs_mul,ha,mul_one,abs_of_pos (by linarith only [hk] : 0<1+k)]
    linarith only [hk]
  have p : Continuous (fun z => |first C z|) := by unfold first;fun_prop
  have q : Continuous (fun z => |second C z|) := by unfold second;fun_prop
  have fx : |second C (s.x 0 (a+k*a) a 0)| < |first C (s.x 0 (a+k*a) a 0)| := by
    rw [s.first_x,s.second_x];exact hk'
  have fy : |first C (s.x 0 a (a+k*a) 0)| < |second C (s.x 0 a (a+k*a) 0)| := by
    rw [s.first_x,s.second_x];exact hk'
  have left := (m.shN.cont.continuousAt.eventually_const_lt x).and
    (q.continuousAt.eventually_lt p.continuousAt fx)
  have right := (m.shN.cont.continuousAt.eventually_const_lt y).and
    (p.continuousAt.eventually_lt q.continuousAt fy)
  obtain ⟨v,⟨hv,kv⟩,gv,rv⟩ := (m.field m.oddData.V).exists_good (forms F) (s.in_V 0 (a+k*a) a)
    (left.filter_mono nhdsWithin_le_nhds)
  obtain ⟨w,⟨hw,kw⟩,gw,rw'⟩ := (m.field m.oddData.V).exists_good (forms F) (s.in_V 0 a (a+k*a))
    (right.filter_mono nhdsWithin_le_nhds)
  exact ⟨v,w,⟨gv,rv,hv⟩,⟨gw,rw',hw⟩,kv,kw⟩

/-- The two open regions of the common kernel have disjoint sets of
winning coordinates, also after negating both points. -/
lemma disjoint (v : z ∈ m.oddData.V) (u : w ∈ m.oddData.V)
    (f : |second C z| < |first C z|) (g : |first C w| < |second C w|)
    {i : Fin 5} (a : peak5 (-z) = -z i) (b : peak5 (-w) = -w i) : False := by
  obtain ⟨c,hc⟩ := s.central v
  obtain ⟨d,hd⟩ := s.central u
  rw [← hc,s.central_neg,max_eq_left f.le] at a
  rw [← hd,s.central_neg,max_eq_right g.le] at b
  have l := le_abs_self (second C z)
  have p := neg_le_abs (second C z)
  have j := le_abs_self (first C w)
  have k := neg_le_abs (first C w)
  obtain ⟨r,rfl⟩ := C.π.surjective i
  fin_cases r <;>
    simp [x,unit5,Chart.y,Chart.raw] at a b <;>
    linarith only [a,b,l,p,j,k,f,g]

lemma back_eq (h : m.ParBase l t r) (g : ∀ x ∈ m.W, m.v.g x=0)
    (v : z ∈ m.oddData.V) (t0 : m.T z = 0) (n0 : ¬ 0 < m.N (-z)) :
    m.shT.oddForm z - m.α z = peak5 (-z) := by
  have d := m.oddData.V.neg_mem v
  have b := (h.nonneg ((m.V_iff_b _).mp d).2).2
  have e := s.carrier h g d
  rw [map_neg] at e
  rw [Shallow.oddForm_apply]
  linarith only [b,e,t0,le_of_not_gt n0]

lemma back_strict (h : m.ParBase l t r) (g : ∀ x ∈ m.W, m.v.g x=0)
    (v : Chosen F z) (u : Chosen F w)
    (f : |second C z| < |first C z|) (k : |first C w| < |second C w|)
    (e : m.T z = 0) (d : m.T w = 0) : 0 < m.N (-z) ∨ 0 < m.N (-w) := by
  by_cases n : 0 < m.N (-z)
  · exact .inl n
  right
  by_contra p
  obtain ⟨i,a⟩ := peak5_at (-z)
  rw [Pi.neg_apply] at a
  have b := back_good v.regular i ((s.back_eq h g v.good.mem e n).trans a) u.good.mem
  exact s.disjoint v.good.mem u.good.mem f k a ((s.back_eq h g u.good.mem d p).symm.trans b)

lemma ready (g : ∀ x ∈ m.W, m.v.g x=0) (hz : Chosen F z) (hw : w ∈ m.W)
    (hu : m.u.b w ≠ 0) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ {B D}, pairAt m (z + k • w) B D →
      F.OppSite (normal C) (z + k • w) B D := by
  have p := (m.shN.cont.tendsto z).comp (Field.Opp.approach z w)
  filter_upwards [generic_side hz.regular hw hu,p.eventually_const_lt hz.pos] with k e b
  intro B D i
  exact ⟨⟨field_good e,i.1,g _ e.mem⟩,⟨(field_good e).neg,i.2,g _ (m.W.neg_mem e.mem)⟩,
    b,s.normal_peak e,odd_good e⟩

lemma sites (h : m.ParFace) (g : ∀ x ∈ m.W, m.v.g x=0) (hz : Chosen F z) :
    (|second C z| < |first C z| → F.OppSides (normal C) z s.d 0) ∧
    (|first C z| < |second C z| → F.OppSides (normal C) z s.d 1) := by
  obtain ⟨c,hc⟩ := s.central hz.good.mem
  have hu : m.u.b s.d ≠ 0 := by rw [d,s.bu];norm_num
  have p := s.ready g hz s.d_mem hu
  have n := s.ready g hz (m.W.neg_mem s.d_mem) (by rw [map_neg];exact neg_ne_zero.mpr hu)
  have a (k : ℝ) : s.x c (first C z) (second C z) k = z + k • s.d := by
    rw [← s.x_ray,hc]
  have b (k : ℝ) : s.x c (first C z) (second C z) (-k) = z + k • (-s.d) := by
    rw [← s.x_back,hc]
  constructor
  · intro e
    rcases lt_abs.mp e with f|f
    · filter_upwards [p,n,s.bits_right h c f] with k hp hn ⟨u,v⟩
      rw [a] at u
      rw [b] at v
      rw [sub_zero]
      exact .inr ⟨hn v,hp u⟩
    filter_upwards [p,n,s.bits_left h c f] with k hp hn ⟨u,v⟩
    rw [a] at u
    rw [b] at v
    rw [sub_zero]
    exact .inl ⟨hp u,hn v⟩
  intro e
  filter_upwards [p,n,s.bits_outer h c e] with k hp hn ⟨u,v⟩
  rw [a] at u
  rw [b] at v
  rw [sub_self]
  exact .inr ⟨hn v,hp u⟩

theorem table (h : m.ParBase l t r) (g : ∀ x ∈ m.W, m.v.g x=0) (F : m.Field m.W) :
    ∃ p₀ p₁ q₀ q₁, F.OppTable (normal C) p₀ p₁ q₀ q₁ := by
  obtain ⟨v,w,hv,hw,a,b⟩ := s.choose_wings h g F
  have f := h.face (fun x e => (g x e).le)
  exact F.make_opp h (normal C) hv.good hw.good s.d_mem
    (s.back_strict h g hv hw a b) ((s.sites f g hv).1 a) ((s.sites f g hw).2 b)

end MaxFive.Twin.ParOpp

namespace MaxFive.Twin

variable {m : Twin} {C : Chart m.oddData} {l t r : ℝ}

theorem ParInterior.opp_impossible (h : m.ParInterior l t r) (s : ParOpp C) : False := by
  let F := m.field m.W
  obtain ⟨_,_,_,_,e⟩ := s.table h.toParBase (fun x hx => h.zero x hx) F
  exact F.interior_opp h s.normal_unit e

theorem ParEdge.opp_impossible (h : m.ParEdge l r) (s : ParOpp C)
    (hz : ∀ x ∈ m.W, m.v.g x=0) : False := by
  let F := m.field m.W
  obtain ⟨_,_,_,_,e⟩ := s.table h.toParBase hz F
  exact F.edge_opp h s.normal_unit e

end MaxFive.Twin
end
end

/- ParSeamsGeometry -/
section
noncomputable section
open Filter Finset
open scoped Topology

namespace MaxFive.Twin

variable {m : Twin} {l t r B D : ℝ} {z y : X} {C : Chart m.oddData}

structure Field.SeamPoint (F : m.Field m.W) (y z : X) (B D : ℝ) : Prop where
  first : F.AtBit z B
  back : F.AtBit (-z) D
  pos : 0 < m.N z
  up : peakJet z y = 0
  dn : peakJet z (-y) = 0
  neg_up : peakJet (-z) y = 0
  neg_dn : peakJet (-z) (-y) = 0

structure Field.SeamGrid (F : m.Field m.W) (y : X) (H : Form X) : Prop where
  unit : m.v.b y = 1
  pick : ∀ (S : Finset (Form X)) {B D : ℝ}, (B = 0 ∨ B = 1) → (D = 0 ∨ D = 1) →
    ∃ z, F.SeamPoint y z B D ∧ GeneralPoint m.W S z ∧ m.N (-z) - m.T (-z) = H z

namespace ParSlice

variable (s : ParSlice C)

include s
private theorem near_peak :
    ∀ᶠ x in 𝓝 (seam C (-1)), peak5 x = max (x (C.π 0)) (x (C.π 3)) := by
  let p := seam C (-1)
  have h₁ : p (C.π 1) < p (C.π 0) := by norm_num [p,seam,C.x0,C.x1]
  have h₂ : p (C.π 2) < p (C.π 0) := by norm_num [p,seam,C.x0,C.x2]
  have h₄ : p (C.π 4) < p (C.π 0) :=
    s.high_fifth.trans_eq ((ClipChart.high C s.reg).1.trans (ClipChart.high C s.reg).2.1)
  have hc (i : Fin 5) := (continuous_apply (C.π i)).continuousAt (x := p)
  filter_upwards [(hc 1).eventually_lt (hc 0) h₁,(hc 2).eventually_lt (hc 0) h₂,
    (hc 4).eventually_lt (hc 0) h₄] with x hx hy hz
  apply le_antisymm _ (max_le (peak5_ge x _) (peak5_ge x _))
  obtain ⟨i,hi⟩ := peak5_at x
  rw [hi]
  rcases ClipChart.places C i with rfl|rfl|rfl|rfl|rfl
  · exact le_max_left _ _
  · exact hx.le.trans (le_max_left _ _)
  · exact hy.le.trans (le_max_left _ _)
  · exact le_max_right _ _
  · exact hz.le.trans (le_max_left _ _)

theorem front_linear (h : m.ParRange l t r) :
    ∃ A : Form X, ∀ᶠ z in 𝓝[↑m.W] (seam C (-1)), m.N z - m.T z = A z := by
  let P : Form X := LinearMap.proj (C.π 0)
  let Q : Form X := LinearMap.proj (C.π 3)
  have b : ∃ J : Form X, ∀ z, max (P z) (Q z) =
      J z + rel (s.ori * (P z - Q z)) := by
    rcases s.orient with e|e
    · refine ⟨Q,fun z => ?_⟩
      rw [e,one_mul,ClipChart.max_diff,max_comm]
    · refine ⟨P,fun z => ?_⟩
      rw [e,neg_one_mul,neg_sub,ClipChart.max_diff]
  obtain ⟨J,hj⟩ := b
  refine ⟨J - m.α + m.e • (s.ori • (P-Q)),?_⟩
  filter_upwards [s.strict h.face,s.near_peak.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hp hw
  have he := h.peak_on hw
  have hJ := hj z
  change max (z (C.π 0)) (z (C.π 3)) =
      J z + rel (s.ori * (z (C.π 0) - z (C.π 3))) at hJ
  rw [Twin.Ap,h.sign,h.zero z hw,hz.1,hp,hJ] at he
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  change m.N z - m.T z = J z - m.α z + m.e * (s.ori * (z (C.π 0)-z (C.π 3)))
  change J z + rel (s.ori * (z (C.π 0) - z (C.π 3))) = _ at he
  linarith only [he]

theorem oriented (h : m.ParRange l t r) :
    ∃ (p : X) (H : Form X), m.FourBits p ∧
      ∀ᶠ z in 𝓝[↑m.W] p, 0 < m.N z ∧ m.N (-z) - m.T (-z) = H z ∧
      (peakJet z (trans C) = 0 ∧ peakJet z (-trans C) = 0) ∧
      (peakJet (-z) (trans C) = 0 ∧ peakJet (-z) (-trans C) = 0) := by
  let p := seam C (-1)
  have e : m.FourBits p := s.four h.face (Or.inr rfl)
  obtain ⟨A,ha⟩ := s.front_linear h
  have hu := near_frozen C s.high_fifth
  have hv := near_frozen_neg C (low_fifth C (a:=-1) (Or.inr rfl))
  rcases s.orient_N h (a:=-1) (Or.inr rfl) with hp|hp
  · obtain ⟨L,hl⟩ := (m.shN.sub m.shT).odd
    refine ⟨p,A-L,e,?_⟩
    filter_upwards [ha,hu.filter_mono nhdsWithin_le_nhds,hv.filter_mono nhdsWithin_le_nhds,
      (m.shN.cont.continuousAt.eventually (eventually_gt_nhds hp)).filter_mono
        nhdsWithin_le_nhds] with z hz h₁ h₂ hn
    refine ⟨hn,?_,h₁,h₂⟩
    rw [LinearMap.sub_apply]
    linarith only [hl z,hz]
  · refine ⟨-p,-A,e.neg,?_⟩
    have ht : Tendsto (fun z : X => -z) (𝓝[↑m.W] (-p)) (𝓝[↑m.W] p) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (continuous_neg.tendsto (-p)).mono_left
          (nhdsWithin_le_nhds (s := (m.W : Set X)))
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact m.W.neg_mem hz
    filter_upwards [ht.eventually ha,ht.eventually (hu.filter_mono nhdsWithin_le_nhds),
      ht.eventually (hv.filter_mono nhdsWithin_le_nhds),
      (m.shN.cont.continuousAt.eventually (eventually_gt_nhds hp)).filter_mono
        nhdsWithin_le_nhds] with z hz h₁ h₂ hn
    rw [neg_neg] at h₂
    exact ⟨hn,by simpa only [map_neg,LinearMap.neg_apply] using hz,h₂,h₁⟩

theorem grid (F : m.Field m.W) (h : m.ParRange l t r) :
    ∃ H, F.SeamGrid (trans C) H := by
  obtain ⟨p,H,e,he⟩ := s.oriented h
  refine ⟨H,s.trans_b,?_⟩
  intro S b d hb hd
  obtain ⟨z,⟨hn,hz,hu,hv⟩,k,k',hg⟩ := e.good F h S hb hd he
  exact ⟨z,⟨k,k',hn,hu.1,hu.2,hv.1,hv.2⟩,hg,hz⟩

end ParSlice
end MaxFive.Twin
end
end

/- ParSeamsCarriers -/
section
noncomputable section
open Finset
namespace MaxFive.Twin.Field

variable {m : Twin} {l t r B C : ℝ} {z x y : X} {H : Form X} {F : m.Field m.W}

lemma SeamPoint.flat (k : F.SeamPoint y z B C) : peakJet z y + peakJet z (-y) = 0 := by
  rw [k.up,k.dn,add_zero]

lemma SeamPoint.rev_flat (k : F.SeamPoint y z B C) :
    peakJet (-z) y + peakJet (-z) (-y) = 0 := by
  rw [k.neg_up,k.neg_dn,add_zero]

lemma SeamGrid.kernel (G : F.SeamGrid y H) (h : m.ParInterior l t r)
    (he : ∀ z ∈ m.W, m.T z = m.T (-z)) :
    F.u.K y = 0 ∧ ∀ w ∈ m.W, H w = 0 := by
  classical
  obtain ⟨B,hb,hb'⟩ := F.nonexceptional h y
  obtain ⟨z,k,hz,ez⟩ := G.pick {H} hb (B:=B) (D:=0) (Or.inl rfl)
  obtain ⟨x,j,hx,ex⟩ := G.pick {H} hb (B:=B) (D:=1) (Or.inr rfl)
  obtain ⟨hv,ht⟩ := F.nonex_N h.toParRange k.first j.first G.unit k.pos j.pos hb'
    (k.flat.trans j.flat.symm)
  have hv' := F.Q_reverse k.first.good j.first.good hv
  have ht' := F.t.d_reverse_eq k.first.good.t j.first.good.t ht
  have tz : m.T (-z) = 0 := (he z k.first.mem).symm.trans
    (F.zero_T h.toParRange k.first G.unit k.pos hb')
  have tx : m.T (-x) = 0 := (he x j.first.mem).symm.trans
    (F.zero_T h.toParRange j.first G.unit j.pos hb')
  obtain ⟨tp,tn⟩ := F.t.loss_of_d tz tx ht'
  have hu := F.Q_pair_T h.toParBase k.back j.back hv' (by rw [tp,tn])
  rw [j.rev_flat,k.rev_flat] at hu
  refine ⟨by linarith only [hu],?_⟩
  by_cases a : H z = 0
  · exact hz.regular H (by simp) a
  by_cases b : H x = 0
  · exact hx.regular H (by simp) b
  have nz : 0 < m.N (-z) := lt_of_le_of_ne (h.nonneg k.back.mem).2
    (fun hh => a (by linarith only [hh,tz,ez]))
  have nx : 0 < m.N (-x) := lt_of_le_of_ne (h.nonneg j.back.mem).2
    (fun hh => b (by linarith only [hh,tx,ex]))
  have hh := (F.total_diff h.toParRange k.back j.back G.unit hv').1
  rw [total,total,F.n.loss_zero nz,F.n.loss_zero nx,tp] at hh
  exact (h.ne (by linarith only [hh])).elim

structure Clear (F : m.Field m.W) (y z : X) (B C : ℝ) : Prop extends
    F.SeamPoint y z B C where
  t₁ : m.T z = 0
  t₂ : m.T (-z) = 0
  n₂ : m.N (-z) = 0

lemma SeamGrid.clear (G : F.SeamGrid y H) (h : m.ParInterior l t r)
    (he : ∀ z ∈ m.W, m.T z = m.T (-z))
    (hB : B = 0 ∨ B = 1) (hC : C = 0 ∨ C = 1) :
    ∃ z, F.Clear y z B C := by
  obtain ⟨z,k,_,ez⟩ := G.pick ∅ hB hC
  have hz := (G.kernel h he).2 z k.first.mem
  have et := he z k.first.mem
  have ht : m.T z = 0 := by
    rcases (h.nonneg k.first.mem).1.eq_or_lt with e|e
    · exact e.symm
    obtain ⟨a,b⟩ := h.threshold k.first.bit
    obtain ⟨c,d⟩ := h.threshold k.back.bit
    have u := (F.dry_of_both h.toParBase k.first G.unit a b k.pos e).2
    have v := (F.dry_of_both h.toParBase k.back G.unit c d
      (by linarith only [e,et,ez,hz]) (by linarith only [e,et])).2
    linarith only [u,v,F.v.Q_neg k.first.good.v y]
  exact ⟨z,k,ht,et.symm.trans ht,by linarith only [et,ht,hz,ez]⟩

end MaxFive.Twin.Field
end
end

/- ParSeamsMath -/
section
noncomputable section
namespace MaxFive.Twin.ParSlope

variable {s r H J K q a u v p n : ℝ}

private lemma shift_range (h : Report r H K q u v) (j : Report r J K a p n)
    (hu : u = 0) (hv : v = 0) (hj : J ≠ H) (hp : p = 0 ∨ n = 0) :
    0 < 1/2+a ∧ 1/2+a < r := by
  have hk := (h.dry hu hv).1
  obtain ⟨_,_,lo,hi⟩ := j.bounds
  have h₁ : 0 < 1/2+a := by
    by_contra! e
    apply hj
    linarith only [hk,lo,hi,e]
  refine ⟨h₁,?_⟩
  rcases hp with hp|hn
  · have he := j.up
    rcases le_total r (1/2 + r/2 + K + a) with e|e
    · rw [min_eq_left e] at he
      linarith only [hp,he,j.hi]
    · rw [min_eq_right e] at he
      linarith only [hp,he,hk,h.lo,j.hi]
  · have he := j.dn
    rcases le_total 0 (1/2 - r/2 - K + a) with e|e
    · rw [min_eq_left e] at he
      linarith only [hn,he,j.lo]
    · rw [min_eq_right e] at he
      linarith only [hn,he,hk,j.lo,h.hi]

private lemma phi (s r K q : ℝ) :
    rel (K + (1-s*r)/2 + q) + rel (K - (1-s*r)/2 - q) =
      K + max |K| |1/2 + q - s*r/2| := by
  rw [← rel_even,show K + (1-s*r)/2 + q = K + (1/2+q-s*r/2) by ring,
    show K - (1-s*r)/2 - q = K - (1/2+q-s*r/2) by ring]

lemma incompatible (h : Report r H K q u v) (j : Report r J K a p n)
    (hu : u = 0) (hv : v = 0) (hj : J ≠ H) (hp : p = 0 ∨ n = 0)
    (hs : s = 1 ∨ s = -1)
    (he : rel (K + (1-s*r)/2 + q) + rel (K - (1-s*r)/2 - q) =
      rel (K + (1-s*r)/2 + a) + rel (K - (1-s*r)/2 - a)) : False := by
  obtain ⟨h₁,h₂⟩ := shift_range h j hu hv hj hp
  obtain ⟨hk,hq⟩ := h.dry hu hv
  have hm : |K| < r/2 := abs_lt.mpr
    ⟨by linarith only [hk,h.lo],by linarith only [hk,h.hi]⟩
  have hr : 0 < r/2 := by linarith only [h₁,h₂]
  have h₀ : |1/2 + q - s*r/2| = r/2 := by
    rcases hs with hs|hs
    · rw [show 1/2 + q - s*r/2 = -(r/2) by rw [hs,hq]; ring,abs_neg,abs_of_pos hr]
    · rw [show 1/2 + q - s*r/2 = r/2 by rw [hs,hq]; ring,abs_of_pos hr]
  rw [phi,phi,h₀,max_eq_right hm.le,add_right_inj] at he
  rcases hs with hs|hs
  · have hh : |1/2+a-s*r/2| < r/2 := by
      rw [hs,one_mul]
      exact abs_lt.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩
    exact (max_lt hm hh).ne' he
  · have hh := (le_max_right |K| |1/2+a-s*r/2|).trans_eq he.symm
    have hb := (le_abs_self _).trans hh
    rw [hs] at hb
    linarith only [hb,h₁]

end MaxFive.Twin.ParSlope
end
end

/- ParSeamsCompare -/
section
noncomputable section
namespace MaxFive.Twin.Field

variable {m : Twin} {l t r B C D E : ℝ} {z x y : X} {H : Form X} {F : m.Field m.W}

lemma Clear.dry (k : F.Clear y z m.e 0) (j : F.Clear y x m.e 1)
    (h : m.ParInterior l t r) (hy : m.v.b y = 1) :
    F.total z y = 0 ∧ F.total z (-y) = 0 := by
  obtain ⟨a,b⟩ := h.threshold k.first.bit
  have hv := F.fixed_Q_of_N h.toParBase k.first j.first hy a b k.pos k.t₁ j.pos j.t₁
    (k.flat.trans j.flat.symm)
  obtain ⟨hp,hn⟩ := F.fixed_p h.toParBase k.first j.first hy a b k.pos k.t₁ j.pos j.t₁
  have zero : F.t.loss z y = 0 ∧ F.t.loss z (-y) = 0 := by
    by_contra! e
    have ht : 0 < F.t.loss z y ∨ 0 < F.t.loss z (-y) := by
      rcases (F.t.loss_nonneg k.t₁.ge y).eq_or_lt with he|he
      · exact .inr (lt_of_le_of_ne (F.t.loss_nonneg k.t₁.ge _) (e he.symm).symm)
      · exact .inl he
    have ht' := F.t.d_of_loss k.t₁.ge j.t₁.ge hp hn ht
    have hn' := F.move_N h.toParBase k.first j.first k.pos j.pos (k.up.trans j.up.symm) hv ht'
    have hp₁ := (F.t.loss_of_d k.t₂ j.t₂ (F.t.d_reverse_eq k.first.good.t j.first.good.t ht')).1
    have hp₂ := (F.n.loss_of_d k.n₂ j.n₂ (F.n.d_reverse_eq k.first.good.n j.first.good.n hn')).1
    have hh := (F.total_diff h.toParRange k.back j.back hy
      (F.Q_reverse k.first.good j.first.good hv)).1
    rw [total,total,hp₁,hp₂] at hh
    exact h.ne (by linarith only [hh])
  simp only [total,zero.1,zero.2,F.n.loss_zero k.pos,add_zero,and_self]

private lemma phi_line (k : F.Clear y z B C) (h : m.ParInterior l t r)
    (hy : m.v.b y = 1) (hu : F.u.K y = 0) :
    0 = 2 * F.parK y + m.v.s *
      (rel (F.v.K y + (1 - m.v.s*r)/2 + F.v.Q z y) +
       rel (F.v.K y - (1 - m.v.s*r)/2 - F.v.Q z y)) := by
  have he := F.bit_minus_sum h.toParBase k.first y
  rw [k.flat,F.n.loss_zero k.pos,F.n.loss_zero k.pos,hu,mul_zero,add_zero,add_zero,add_zero,
    F.par_vminus h.toParBase hy,F.par_vminus_neg h.toParBase hy] at he
  exact he

lemma SeamGrid.impossible (G : F.SeamGrid y H) (h : m.ParInterior l t r)
    (he : ∀ z ∈ m.W, m.T z = m.T (-z)) : False := by
  obtain ⟨z,k⟩ := G.clear h he m.he (C:=0) (Or.inl rfl)
  obtain ⟨w,j⟩ := G.clear h he m.he (C:=1) (Or.inr rfl)
  obtain ⟨hp,hn⟩ := k.dry j h G.unit
  have ht : 0 ≤ F.t.K y := by
    rw [total,F.n.loss_zero k.pos] at hp hn
    linarith only [hp,hn,F.t.loss_pair_min k.t₁ y]
  obtain ⟨B,hb,hbe⟩ : ∃ B : ℝ, (B = 0 ∨ B = 1) ∧ B ≠ m.e := by
    rcases m.he with hh|hh
    · exact ⟨1,Or.inr rfl,by rw [hh]; norm_num⟩
    · exact ⟨0,Or.inl rfl,by rw [hh]; norm_num⟩
  obtain ⟨x,b⟩ := G.clear h he hb (C:=0) (Or.inl rfl)
  have hh : F.total x y = 0 ∨ F.total x (-y) = 0 := by
    by_contra! hne
    have pp := lt_of_le_of_ne (F.par_nonneg h.toParBase b.first.good y) hne.1.symm
    have nn := lt_of_le_of_ne (F.par_nonneg h.toParBase b.first.good (-y)) hne.2.symm
    rw [total,F.n.loss_zero b.pos,add_zero] at pp nn
    linarith only [pp,nn,F.t.loss_pair_eq b.t₁.ge pp nn,ht]
  obtain ⟨a₁,a₂⟩ := h.threshold k.first.bit
  obtain ⟨b₁,b₂⟩ := h.threshold b.first.bit
  have hne : t-l*B ≠ t-l*m.e := by
    intro eq
    exact hbe (mul_left_cancel₀ h.ne (by linarith only [eq] : l*B = l*m.e))
  apply ParSlope.incompatible (F.par_report h.toParBase k.first G.unit a₁ a₂)
    (F.par_report h.toParBase b.first G.unit b₁ b₂) hp hn hne hh m.v.sign
  have hu := (G.kernel h he).1
  have hs : m.v.s ≠ 0 := by rcases m.v.sign with a|a <;> rw [a] <;> norm_num
  apply mul_left_cancel₀ hs
  exact add_left_cancel ((phi_line k h G.unit hu).symm.trans (phi_line b h G.unit hu))

end MaxFive.Twin.Field
end
end

/- ParSliceForce -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParSlice
variable {m : Twin} {C : Chart m.oddData} (s : ParSlice C)
  (F : m.Field m.W) {l t r B : ℝ} {x : X}

private theorem force (u v σ : ℝ) (hB : B = 0 ∨ B = 1) (hσ : σ = 1 ∨ σ = -1) :
    ∃ c : ℝ, Bit (σ*(u+2*c)) B ∧ Bit (σ*(v+2*c)) B := by
  refine ⟨σ*(2*B-1)*(|u|+|v|+1),?_⟩
  have hu := abs_nonneg u
  have hv := abs_nonneg v
  rcases hB with rfl|rfl
  · constructor <;> left <;> refine ⟨rfl,?_⟩ <;> rcases hσ with rfl|rfl <;>
      linarith only [hu,hv,le_abs_self u,le_abs_self v,neg_le_abs u,neg_le_abs v]
  · constructor <;> right <;> refine ⟨rfl,?_⟩ <;> rcases hσ with rfl|rfl <;>
      linarith only [hu,hv,le_abs_self u,le_abs_self v,neg_le_abs u,neg_le_abs v]

private theorem scale {g t : ℝ} (e : Bit g B) (ht : 0 < t) : Bit (t*g) B := by
  rcases e with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨a,mul_neg_of_pos_of_neg ht b⟩
  · exact .inr ⟨a,mul_pos ht b⟩

include s in
theorem both_bits (h : m.ParFace) (hB : B = 0 ∨ B = 1)
    {L : Form X} (hL : L (seam C (-1)) = 0) (hP : L (seam C 1) = 0) (hx : x ∈ m.W)
    {U : Set X} (he : U ∈ 𝓝[↑m.W] (seam C (-1))) :
    ∃ z ∈ U, z ∈ m.W ∧ Bit (m.u.g z) B ∧ Bit (m.u.g (-z)) B ∧
      ∃ v : ℝ, 0 < v ∧ L z = v*L x := by
  let p := seam C (-1)
  let q := seam C 1
  have hp := seam_W C (-1)
  have hq := seam_W C 1
  obtain ⟨c,hc,kc⟩ := force (x (C.π 0)-x (C.π 3)) (x (C.π 2)-x (C.π 1))
    s.ori hB s.orient
  let d := x + c • q
  have wd : d ∈ m.W := m.W.add_mem hx (m.W.smul_mem c hq)
  have h₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨v,hv,e,u,k⟩ := (h₀.and (ray_W hp (inter_mem he (s.strict h)) wd)).exists
  refine ⟨p + v • d,e,m.W.add_mem hp (m.W.smul_mem v wd),?_,?_,v,hv,?_⟩
  · rw [u]
    convert scale hc hv using 1
    simp only [q,d,Pi.add_apply,Pi.smul_apply,smul_eq_mul,seam,C.x0,C.x3]
    ring
  · rw [k]
    convert scale kc hv using 1
    simp only [q,d,Pi.add_apply,Pi.smul_apply,smul_eq_mul,seam,C.x1,C.x2]
    ring
  · dsimp only [p,q,d]
    rw [map_add,hL,zero_add,map_smul,smul_eq_mul,map_add,map_smul,hP,smul_zero,add_zero]

include s F in
theorem even_of_seams (h : m.ParInterior l t r)
    (p0 : m.shT.oddForm (seam C (-1)) = 0)
    (q0 : m.shT.oddForm (seam C 1) = 0)
    (hx : x ∈ m.W) : m.T x = m.T (-x) := by
  have hy := s.trans_b
  obtain ⟨b,hb,he⟩ := F.nonexceptional h (trans C)
  have pos : ∀ d ∈ m.W, 0 < m.N (seam C (-1)) → m.shT.oddForm d ≤ 0 := by
    intro d hd hn
    have hu : {z | 0 < m.N z} ∈ 𝓝[↑m.W] (seam C (-1)) :=
      mem_nhdsWithin_of_mem_nhds (m.shN.cont.continuousAt.eventually_const_lt hn)
    obtain ⟨z,n,w,e,_,v,hv,k⟩ := s.both_bits h.face hb p0 q0 hd hu
    have a := zero_T_near F h.toParRange hy he w n e
    rw [Shallow.oddForm_apply,a] at k
    exact nonpos_of_mul_nonpos_right (by
      linarith only [k,(h.nonneg (m.W.neg_mem w)).1] : v*m.shT.oddForm d ≤ 0) hv
  have neg : ∀ d ∈ m.W, 0 < m.N (-seam C (-1)) → 0 ≤ m.shT.oddForm d := by
    intro d hd hn
    have hu : {z | 0 < m.N (-z)} ∈ 𝓝[↑m.W] (seam C (-1)) :=
      mem_nhdsWithin_of_mem_nhds ((m.shN.cont.comp continuous_neg).continuousAt.eventually_const_lt hn)
    obtain ⟨z,n,w,_,e,v,hv,k⟩ := s.both_bits h.face hb p0 q0 hd hu
    have a := zero_T_near F h.toParRange hy he (m.W.neg_mem w) n e
    rw [Shallow.oddForm_apply,a] at k
    exact nonneg_of_mul_nonneg_right (by
      linarith only [k,(h.nonneg w).1] : 0 ≤ v*m.shT.oddForm d) hv
  apply sub_eq_zero.mp
  rw [← m.shT.oddForm_apply]
  rcases s.orient_N h.toParRange (a := -1) (.inr rfl) with e|e
  · have a := pos _ (m.W.neg_mem hx) e
    rw [map_neg] at a
    exact le_antisymm (pos _ hx e) (neg_nonpos.mp a)
  · have a := neg _ (m.W.neg_mem hx) e
    rw [map_neg] at a
    exact le_antisymm (neg_nonneg.mp a) (neg _ hx e)

end MaxFive.Twin.ParSlice
end
end

/- ParSliceEven -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.ParSlice
variable {m : Twin} {C : Chart m.oddData} (s : ParSlice C)
  (F : m.Field m.W) {l t r a : ℝ}
include s F

theorem dry_seam (h : m.ParInterior l t r) (ha : a = 1 ∨ a = -1) :
    m.T (seam C a) = 0 ∧ m.T (-seam C a) = 0 := by
  have e := s.four h.face ha
  have f := low_fifth C ha
  rcases s.orient_N h.toParRange ha with hn|hn
  · refine ⟨zero_T_pair F h s.trans_b e hn,?_⟩
    rcases (h.nonneg (m.W.neg_mem e.mem)).1.eq_or_lt with k|ht
    · exact k.symm
    exfalso
    apply F.no_cross (i := false) h s.trans_b
    apply s.make_pair F h.toParRange e hn ht
    filter_upwards [near_frozen_neg C f] with z hz
    exact ⟨by simp,fun _ => hz.1⟩
  · refine ⟨?_,zero_T_pair F h s.trans_b e.neg hn⟩
    rcases (h.nonneg e.mem).1.eq_or_lt with k|ht
    · exact k.symm
    exfalso
    apply F.no_cross (i := true) h s.trans_b
    apply s.make_pair F h.toParRange e.neg hn (by rw [neg_neg]; exact ht)
    filter_upwards [near_frozen C f] with z hz
    exact ⟨fun _ => hz.1,by simp⟩

theorem even_T (h : m.ParInterior l t r) {x : X} (w : x ∈ m.W) : m.T x = m.T (-x) := by
  have van (a : ℝ) (ha : a = 1 ∨ a = -1) : m.shT.oddForm (seam C a) = 0 := by
    obtain ⟨e,f⟩ := s.dry_seam F h ha
    rw [Shallow.oddForm_apply,e,f,sub_zero]
  exact s.even_of_seams F h (van (-1) (.inr rfl)) (van 1 (.inl rfl)) w

end MaxFive.Twin.ParSlice
end
end

/- ParSeams -/
section
noncomputable section
namespace MaxFive.Twin.ParSlice

theorem impossible {m : Twin} {C : Chart m.oddData} {l t r : ℝ}
    (s : ParSlice C) (h : m.ParInterior l t r) : False := by
  let F := m.field m.W
  obtain ⟨H,G⟩ := s.grid F h.toParRange
  exact G.impossible h (fun _ w => s.even_T F h w)

end MaxFive.Twin.ParSlice
end
end

/- ParInteriorCases -/
section
noncomputable section
namespace MaxFive.Twin.ParInterior

variable {m : Twin} {l t r : ℝ}

def UnitCase : Prop :=
  ∃ (m : Twin) (l t r : ℝ) (v : m.Vert) (f : v.Frame), m.ParInterior l t r ∧ v.k = 1 ∧
    (∀ {a b c d : ℝ}, f.Regular a b → f.Regular c d → |b| < |a| → |c| < |d| →
      v.PQ f.F a b c d) ∧
    ∀ {a b : ℝ}, f.Regular a b → f.F.v.K v.y = t-r/2 →
      0 < f.F.total (-(v.low a b)) v.y ∨ 0 < f.F.total (-(v.low a b)) (-v.y)

private lemma vert_unit (h : m.ParInterior l t r) (v : m.Vert)
    (hk : v.k = 1) (hd : 0 < v.d) : UnitCase := by
  obtain ⟨f⟩ := v.frame
  have hp : 0 < v.k := by rw [hk];exact zero_lt_one
  refine ⟨m,l,t,r,v,f,h,hk,?_,?_⟩
  · intro a b c d p q
    exact f.inc h.toParRange hp hd p q
  intro a b e u
  have z : f.F.AtBit (-(v.low a b)) 1 :=
    h.at_bit e.2.1.neg (.inr ⟨rfl,v.g_rev_pos hp (f.reg_lt e)⟩)
  exact f.F.high_total h.toParBase z v.y_b h.lo h.hi h.ne u

private lemma vert_pos (h : m.ParInterior l t r) (v : m.Vert) (hk : 0 < v.k) :
    UnitCase := by
  rcases (v.one_le_k hk).eq_or_lt with k|k
  · rcases lt_or_gt_of_ne v.d_ne with d|d
    · exact vert_unit h.flipV (v.flipV h.zero) (by rw [v.flipV_k];exact k.symm)
        (by rw [v.flipV_d];exact neg_pos.mpr d)
    exact vert_unit h v k.symm d
  exact (v.nondup h.toParBase h.lo h.hi h.ne h.zero hk (.inl k)).elim

lemma vert_case (h : m.ParInterior l t r) (v : m.Vert) : UnitCase := by
  rcases lt_or_gt_of_ne v.k_ne with k|k
  · exact vert_pos h.flip v.flip (by rw [v.flip_k];exact neg_pos.mpr k)
  exact vert_pos h v k

theorem reduction (h : m.ParInterior l t r) : UnitCase := by
  obtain ⟨C⟩ := m.oddData.exists_chart
  rcases ParSlice.cases C with e|e|s
  · rcases h.face.dup_cases C e with ⟨D,_,z⟩|w|⟨_,⟨s⟩⟩
    · exact h.vert_case ⟨D,h.face,z⟩
    · exact (h.equal_impossible C e w).elim
    exact (h.opp_impossible s).elim
  · exact h.vert_case ⟨C,h.face,e⟩
  obtain ⟨axis⟩ := s
  exact (axis.impossible h).elim

end MaxFive.Twin.ParInterior
end
end

/- ParVertFinalGeom -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {f : v.Frame} {a b : ℝ}

lemma lin_near (L : Form X) :
    Continuous (fun z : ℝ × ℝ => L (v.tan z.1 z.2)) :=
  L.continuous_of_finiteDimensional.comp v.tan_cont

lemma choose_sample (f : v.Frame) {P : ℝ → ℝ → Prop}
    (op : ∀ {x y}, P x y → ∀ᶠ z : ℝ × ℝ in 𝓝 (x,y), P z.1 z.2)
    (sc : ∀ {x y c : ℝ}, P x y → 0 < c → P (c*x) (c*y)) (p : P a b) :
    ∃ i j, f.Regular i j ∧ P i j := by
  have sp : Tendsto (fun t : ℝ => (t*a,t*b)) (𝓝[>] 0) (𝓝 (0,0)) := by
    have hc : Continuous (fun t : ℝ => (t*a,t*b)) :=
      (continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const)
    simpa only [zero_mul] using (hc.continuousAt (x := 0)).tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have w := f.small_near f.small_zero
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨c,hc,h⟩ := (pos.and (sp.eventually w)).exists
  obtain ⟨i,j,pr,rg⟩ := f.dense h (op (sc p hc))
  exact ⟨i,j,rg,pr⟩

lemma sample_P (f : v.Frame) : ∃ a b, f.Regular a b ∧ |b| < a := by
  apply f.choose_sample (P := fun a b => |b| < a) (a := 1) (b := 0)
  · intro x y p
    exact continuous_snd.abs.continuousAt.eventually_lt continuous_fst.continuousAt p
  · intro x y c p hc
    rw [abs_mul,abs_of_pos hc]
    exact mul_lt_mul_of_pos_left p hc
  · norm_num

lemma sample_Q (f : v.Frame) : ∃ a b, f.Regular a b ∧ |a| < |b| := by
  apply f.choose_sample (P := fun a b => |a| < |b|) (a := 0) (b := 1)
  · intro x y p
    exact continuous_fst.abs.continuousAt.eventually_lt continuous_snd.abs.continuousAt p
  · intro x y c p hc
    rw [abs_mul,abs_mul,abs_of_pos hc]
    exact mul_lt_mul_of_pos_left p hc
  · norm_num

/-- A linear identity valid at all regular pairs in a neighborhood
extends to the entire tangent plane. -/
lemma sample_vanish (h : f.Regular a b) (L : Form X)
    (e : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), f.Regular z.1 z.2 → L (v.tan z.1 z.2) = 0)
    (x y : ℝ) : L (v.tan x y) = 0 := by
  obtain ⟨S,s,op,ab⟩ := mem_nhds_iff.mp e
  have vS (z : ℝ × ℝ) (hz : z ∈ S) (hw : f.Small z.1 z.2) :
      L (v.tan z.1 z.2) = 0 := by
    by_contra hn
    have n : ∀ᶠ w : ℝ × ℝ in 𝓝 z, L (v.tan w.1 w.2) ≠ 0 :=
      (lin_near (v := v) L).continuousAt (x := z) (isOpen_compl_singleton.mem_nhds hn)
    obtain ⟨i,j,⟨hi,hj⟩,g⟩ := f.dense hw (inter_mem n (op.mem_nhds hz))
    exact hi (s hj g)
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (a+t*x,b+t*y) ∈ S ∧ f.Small (a+t*x) (b+t*y) := by
    have hc : Continuous (fun t : ℝ => (a+t*x,b+t*y)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).prodMk
        (continuous_const.add (continuous_id.mul continuous_const))
    have ht : Tendsto (fun t : ℝ => (a+t*x,b+t*y)) (𝓝[>] 0) (𝓝 (a,b)) := by
      simpa only [zero_mul,add_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    exact ht (inter_mem (op.mem_nhds ab) (f.small_near h.1))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ts,tw⟩ := (pos.and hs).exists
  have eq : L (v.tan (a+t*x) (b+t*y)) = 0 := vS _ ts tw
  have e₀ : L (v.tan a b) = 0 := s ab h
  rw [← v.tan_add,← v.tan_smul,map_add,map_smul,smul_eq_mul,e₀,zero_add] at eq
  exact (mul_eq_zero.mp eq).resolve_left ht.ne'

end MaxFive.Twin.Vert.Frame
end
end

/- ParVertFinalBase -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {f : v.Frame} {a b c d l t r : ℝ}

def transverse (v : m.Vert) : Bool → X
  | false => -v.y
  | true => v.y

structure Directed (f : v.Frame) (l t r : ℝ) (plus : Bool) : Prop where
  base : m.ParBase l t r
  lo : 0 < t
  hi : t < r
  zero : ∀ x, m.v.b x = 0 → m.v.g x = 0
  hk : v.k = 1
  inc : ∀ {a b c d : ℝ}, f.Regular a b → f.Regular c d → |b| < |a| → |c| < |d| →
    0 < v.diffSum (fun z => f.F.t.loss z (transverse v plus)) a b c d ∧
    v.diffSum (fun z => f.F.n.loss z (transverse v plus)) a b c d < 0
  high : ∀ {a b : ℝ}, f.Regular a b → f.F.v.K v.y = t-r/2 →
    0 < f.F.total (-(v.low a b)) v.y ∨ 0 < f.F.total (-(v.low a b)) (-v.y)

structure EndData (f : v.Frame) (l t r : ℝ) : Prop where
  base : m.ParBase l t r
  lo : 0 < t
  hi : t < r
  zero : ∀ x, m.v.b x = 0 → m.v.g x = 0
  hk : v.k = 1
  inc : ∀ {a b c d : ℝ}, f.Regular a b → f.Regular c d → |b| < |a| → |c| < |d| →
    v.PQ f.F a b c d
  high : ∀ {a b : ℝ}, f.Regular a b → f.F.v.K v.y = t-r/2 →
    0 < f.F.total (-(v.low a b)) v.y ∨ 0 < f.F.total (-(v.low a b)) (-v.y)

lemma EndData.directed (g : EndData f l t r) : Directed f l t r false :=
  ⟨g.base,g.lo,g.hi,g.zero,g.hk,g.inc,g.high⟩

abbrev pDir (f : v.Frame) (plus : Bool) (a b : ℝ) :=
  f.F.t.loss (v.low a b) (transverse v plus)
abbrev qDir (f : v.Frame) (plus : Bool) (a b : ℝ) :=
  f.F.n.loss (v.low a b) (transverse v plus)

abbrev p (f : v.Frame) (a b : ℝ) := f.F.t.loss (v.low a b) (-v.y)
abbrev q (f : v.Frame) (a b : ℝ) := f.F.n.loss (v.low a b) (-v.y)

def offset (m : Twin) : Form X := m.e • m.u.b - m.α

lemma peak_sum (v : m.Vert) (e : |a| ≠ |b|) :
    peakJet (v.low a b) v.y + peakJet (v.low a b) (-v.y) = 0 := by
  unfold low
  rcases e.lt_or_gt with h | h
  · rw [v.peak_Q h,v.peak_Q_neg h,add_zero]
  · rw [v.peak_P h,v.peak_P_neg h,add_neg_cancel]

lemma reverse_sum (h : f.Regular a b) :
    peakJet (-(v.low a b)) v.y + peakJet (-(v.low a b)) (-v.y) = 0 := by
  rw [low,v.peak_rev_zero (f.reg_lt h),v.peak_rev_zero_neg (f.reg_lt h),add_zero]

namespace Directed

variable {plus : Bool} (g : Directed f l t r plus)
include g

lemma kp : 0 < v.k := by rw [g.hk]; exact zero_lt_one

lemma high_bit (h : f.Regular a b) : f.F.AtBit (-(v.low a b)) 1 :=
  ⟨h.2.1.neg,Or.inr ⟨rfl,v.g_rev_pos g.kp (f.reg_lt h)⟩,g.zero _ h.2.1.neg.mem⟩

lemma low_bit (h : f.Regular a b) (e : |b| < a ∨ |a| < |b|) :
    f.F.AtBit (v.low a b) 0 := by
  refine ⟨h.2.1, Or.inl ⟨rfl,?_⟩, g.zero _ h.2.1.mem⟩
  rcases e with p | q
  · exact v.g_lo_neg g.kp (f.reg_lt h) (p.trans_le (le_abs_self a)).ne'
      (Or.inr (Or.inr (Or.inl ((abs_nonneg b).trans p.le))))
  · exact v.g_lo_neg g.kp (f.reg_lt h) q.ne (Or.inr (Or.inr (Or.inr q)))

lemma low_nonneg (a b : ℝ) : 0 ≤ m.T (v.low a b) ∧ 0 ≤ m.N (v.low a b) :=
  g.base.nonneg (v.low_mem a b)

lemma high_nonneg (a b : ℝ) : 0 ≤ m.T (-v.low a b) ∧ 0 ≤ m.N (-v.low a b) :=
  g.base.nonneg (m.W.neg_mem (v.low_mem a b))

lemma losses (h : f.Regular a b) (k : f.Regular c d) (hp : |b| < |a|) (hq : |c| < |d|) :
    f.pDir plus c d + f.pDir plus (-c) (-d) < f.pDir plus a b + f.pDir plus (-a) (-b) ∧
    f.qDir plus a b + f.qDir plus (-a) (-b) < f.qDir plus c d + f.qDir plus (-c) (-d) :=
  ⟨sub_pos.mp (g.inc h k hp hq).1,sub_neg.mp (g.inc h k hp hq).2⟩

lemma paired_T (h : f.Regular a b) (p : |b| < |a|) :
    m.T (v.low a b) = 0 ∨ m.T (v.low (-a) (-b)) = 0 := by
  obtain ⟨c,d,k,q⟩ := f.sample_Q
  have l := (g.losses h k p q).1
  by_contra! e
  have t₁ := (g.low_nonneg a b).1.lt_of_ne e.1.symm
  have t₂ := (g.low_nonneg (-a) (-b)).1.lt_of_ne e.2.symm
  have p₁ : 0 ≤ f.pDir plus c d := f.F.t.loss_nonneg (g.low_nonneg c d).1 _
  have p₂ : 0 ≤ f.pDir plus (-c) (-d) := f.F.t.loss_nonneg (g.low_nonneg (-c) (-d)).1 _
  unfold Frame.pDir at l
  rw [f.F.t.loss_zero t₁,f.F.t.loss_zero t₂] at l
  exact (not_lt_of_ge (show (0:ℝ)+0 ≤ f.pDir plus c d + f.pDir plus (-c) (-d) from add_le_add p₁ p₂)) l

lemma paired_N (h : f.Regular c d) (q : |c| < |d|) :
    m.N (v.low c d) = 0 ∨ m.N (v.low (-c) (-d)) = 0 := by
  obtain ⟨a,b,k,p⟩ := f.sample_P
  have l := (g.losses k h (p.trans_le (le_abs_self a)) q).2
  by_contra! e
  have n₁ := (g.low_nonneg c d).2.lt_of_ne e.1.symm
  have n₂ := (g.low_nonneg (-c) (-d)).2.lt_of_ne e.2.symm
  have q₁ : 0 ≤ f.qDir plus a b := f.F.n.loss_nonneg (g.low_nonneg a b).2 _
  have q₂ : 0 ≤ f.qDir plus (-a) (-b) := f.F.n.loss_nonneg (g.low_nonneg (-a) (-b)).2 _
  unfold Frame.qDir at l
  rw [f.F.n.loss_zero n₁,f.F.n.loss_zero n₂] at l
  exact (not_lt_of_ge (show (0:ℝ)+0 ≤ f.qDir plus a b + f.qDir plus (-a) (-b) from add_le_add q₁ q₂)) l

lemma center : m.N (v.low 0 0) = 0 ∧ m.T (v.low 0 0) = 0 := by
  obtain ⟨a,b,p,hp⟩ := f.sample_P
  obtain ⟨c,d,q,hq⟩ := f.sample_Q
  exact ⟨(g.paired_N q hq).elim (f.n_center q.1) (f.n_center (f.small_neg q.1)),
    (g.paired_T p (hp.trans_le (le_abs_self a))).elim
      (f.t_center p.1) (f.t_center (f.small_neg p.1))⟩

lemma carrier {x : X} (h : x ∈ m.W) :
    m.N x - m.T x = m.Ap x - m.α x + m.e * m.u.g x := by
  rw [Twin.Ap,g.base.sign,g.zero _ h]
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

lemma high_not_both (h : f.Regular a b) (k : f.F.v.K v.y = t-r/2)
    (n : 0 < m.N (-(v.low a b))) (s : 0 < m.T (-(v.low a b))) : False := by
  have e := g.high h k
  simp only [Field.total,f.F.n.loss_zero n,f.F.t.loss_zero s,zero_add,lt_self_iff_false,
    or_self] at e

lemma high_le (h : f.Regular a b) (k : f.F.v.K v.y = t-r/2) :
    m.T (-(v.low a b)) ≤ m.T (v.low (-a) (-b)) := by
  by_contra! e
  have hp := (g.low_nonneg (-a) (-b)).1.trans_lt e
  apply g.high_not_both h k _ hp
  rcases m.he with he | he
  · linarith only [g.opposite he h.1,(g.low_nonneg (-a) (-b)).2,e]
  · exact g.high_N he h.1

lemma high_match (h : f.Regular a b) (k : f.F.v.K v.y = t-r/2) :
    m.T (-(v.low (-a) (-b))) = m.T (v.low a b) := by
  have e := v.even_pair m.shT a b
  have p := g.high_le h k
  have q := g.high_le (f.regular_neg h) k
  rw [neg_neg,neg_neg] at q
  linarith only [e,p,q,g.center.2,(g.high_nonneg 0 0).1]

lemma no_both (h : f.Regular a b) (sec : |b| < a ∨ |a| < |b|)
    (n : 0 < m.N (v.low a b)) (s : 0 < m.T (v.low a b)) : False := by
  have hl : 0 < t-l*0 := by simpa using g.lo
  have hr : t-l*0 < r := by simpa using g.hi
  have k : f.F.v.K v.y = t-r/2 := by
    simpa only [mul_zero,sub_zero] using
      (f.F.dry_of_both g.base (g.low_bit h sec) v.y_b hl hr n s).1
  have kt := g.high_match h k
  apply g.high_not_both (f.regular_neg h) k _ (s.trans_eq kt.symm)
  rcases m.he with he | he
  · have op := g.opposite he (f.small_neg h.1)
    rw [neg_neg,neg_neg] at op
    linarith only [op,kt,n]
  · exact g.high_N he (f.small_neg h.1)

lemma zero_T (h : f.Regular a b) (sec : |b| < a ∨ |a| < |b|)
    (n : 0 < m.N (v.low a b)) : m.T (v.low a b) = 0 :=
  le_antisymm (le_of_not_gt (g.no_both h sec n)) (g.low_nonneg a b).1

lemma zero_N (h : f.Regular a b) (sec : |b| < a ∨ |a| < |b|)
    (s : 0 < m.T (v.low a b)) : m.N (v.low a b) = 0 :=
  le_antisymm (le_of_not_gt fun e => g.no_both h sec e s) (g.low_nonneg a b).2

lemma equal_p (h : f.Regular a b) (k : f.Regular c d) (p : |b| < a) (q : |c| < |d|)
    (n : 0 < m.N (v.low a b)) (n' : 0 < m.N (v.low c d)) :
    f.F.t.loss (v.low a b) v.y = f.F.t.loss (v.low c d) v.y ∧ f.p a b = f.p c d :=
  f.F.fixed_p g.base (g.low_bit h (Or.inl p)) (g.low_bit k (Or.inr q))
    v.y_b (by simpa using g.lo) (by simpa using g.hi)
    n (g.zero_T h (Or.inl p) n) n' (g.zero_T k (Or.inr q) n')

lemma across_p (h : f.Regular a b) (k : f.Regular c d) (p : |b| < a) (q : |c| < |d|)
    (n : 0 < m.N (v.low a b)) (n' : 0 < m.N (v.low c d)) :
    f.pDir plus (-c) (-d) < f.pDir plus (-a) (-b) ∧ m.T (v.low (-a) (-b)) = 0 := by
  have e := (g.losses h k (p.trans_le (le_abs_self a)) q).1
  have ep : f.pDir plus a b = f.pDir plus c d := by
    cases plus
    · exact (g.equal_p h k p q n n').2
    · exact (g.equal_p h k p q n n').1
  rw [ep] at e
  have ls : f.pDir plus (-c) (-d) < f.pDir plus (-a) (-b) := by linarith only [e]
  have lq : 0 ≤ f.pDir plus (-c) (-d) := f.F.t.loss_nonneg (g.low_nonneg (-c) (-d)).1 _
  exact ⟨ls,(f.F.t.loss_pos (g.low_nonneg (-a) (-b)).1 (lq.trans_lt ls)).1⟩

lemma across_q (h : f.Regular a b) (k : f.Regular c d) (p : |b| < a) (q : |c| < |d|)
    (s : 0 < m.T (v.low a b)) (s' : 0 < m.T (v.low c d)) :
    m.N (v.low (-c) (-d)) = 0 := by
  have he :=
    f.F.fixed_q g.base (g.low_bit h (Or.inl p)) (g.low_bit k (Or.inr q))
      v.y_b (by simpa using g.lo) (by simpa using g.hi)
      s (g.zero_N h (Or.inl p) s) s' (g.zero_N k (Or.inr q) s')
  have eq : f.qDir plus a b = f.qDir plus c d := by
    cases plus
    · exact he.2
    · exact he.1
  have e := (g.losses h k (p.trans_le (le_abs_self a)) q).2
  rw [eq] at e
  have ls : f.qDir plus (-a) (-b) < f.qDir plus (-c) (-d) := by linarith only [e]
  have lp : 0 ≤ f.qDir plus (-a) (-b) := f.F.n.loss_nonneg (g.low_nonneg (-a) (-b)).2 _
  exact (f.F.n.loss_pos (g.low_nonneg (-c) (-d)).2 (lp.trans_lt ls)).1

end Directed
end MaxFive.Twin.Vert.Frame
end
end

/- ParVertFinalLaws -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {f : v.Frame} {a b c d l t r : ℝ}

namespace Directed

variable {plus : Bool} (g : Directed f l t r plus)
include g

lemma high_positive (he : m.e = 0) (h : f.Regular a b)
    (e : |b| < a ∨ |a| < |b|) (n : 0 < m.N (v.low a b)) :
    0 < m.N (-v.low (-a) (-b)) := by
  have s := g.opposite he (f.small_neg h.1)
  rw [neg_neg,neg_neg,g.zero_T h e n] at s
  linarith only [s,n,(g.high_nonneg (-a) (-b)).1]

private lemma equate_high (h : f.Regular a b) (k : f.Regular c d)
    (n : 0 < m.N (-v.low a b)) (n' : 0 < m.N (-v.low c d))
    (k₀ : f.F.v.K v.y = t-r/2)
    (eq : f.F.v.d (v.low a b) v.y = f.F.v.d (v.low c d) v.y) :
    f.F.t.d (v.low a b) v.y = f.F.t.d (v.low c d) v.y := by
  have eqQ : f.F.v.Q (v.low a b) v.y = f.F.v.Q (v.low c d) v.y := by
    rw [Profile.d,Profile.d] at eq
    linarith only [eq]
  have hh := f.F.total_eq g.base (g.high_bit h) (g.high_bit k)
    (f.F.Q_reverse h.2.1 k.2.1 eqQ)
  have pp := g.high h k₀
  simp only [Field.total,f.F.n.loss_zero n,f.F.n.loss_zero n',add_zero] at hh pp
  have dt := f.F.t.d_of_loss (g.high_nonneg a b).1 (g.high_nonneg c d).1 hh.1 hh.2 pp
  linarith only [dt,f.F.t.d_pair h.2.1.t v.y,f.F.t.d_pair k.2.1.t v.y]

lemma across_d (he : m.e = 0) (h : f.Regular a b) (k : f.Regular c d)
    (p : |b| < a) (q : |c| < |d|) (n : 0 < m.N (v.low a b))
    (n' : 0 < m.N (v.low c d)) :
    f.F.t.d (v.low (-a) (-b)) v.y = f.F.t.d (v.low (-c) (-d)) v.y := by
  obtain ⟨ep,eq⟩ := g.equal_p h k p q n n'
  by_cases e : 0 < f.F.t.loss (v.low a b) v.y ∨ 0 < f.p a b
  · have d₁ := f.F.t.d_of_loss (g.low_nonneg a b).1 (g.low_nonneg c d).1 ep eq e
    linarith only [d₁,f.t_sum h,f.t_sum k]
  push Not at e
  have ep₀ := le_antisymm e.1 (f.F.t.loss_nonneg (g.low_nonneg a b).1 _)
  have eq₀ := le_antisymm e.2 (f.F.t.loss_nonneg (g.low_nonneg a b).1 (-v.y))
  have dry {x : X} (bit : f.F.AtBit x 0) (nx : 0 < m.N x)
      (u : f.F.t.loss x v.y = 0) (w : f.F.t.loss x (-v.y) = 0) :
      f.F.v.K v.y = t-r/2 ∧ f.F.v.Q x v.y = -1/2 := by
    have eqx := f.F.par_dry g.base bit v.y_b (by simpa using g.lo) (by simpa using g.hi)
      (by rw [Field.total,f.F.n.loss_zero nx,u,add_zero])
      (by rw [Field.total,f.F.n.loss_zero nx,w,add_zero])
    simpa only [mul_zero,sub_zero] using eqx
  obtain ⟨k₀,q₁⟩ := dry (g.low_bit h (Or.inl p)) n ep₀ eq₀
  have q₂ := (dry (g.low_bit k (Or.inr q)) n' (ep.symm.trans ep₀) (eq.symm.trans eq₀)).2
  apply g.equate_high (f.regular_neg h) (f.regular_neg k)
    (g.high_positive he h (Or.inl p) n) (g.high_positive he k (Or.inr q) n') k₀
  linarith only [f.F.vd_eq (q₁.trans q₂.symm),f.v_sum h,f.v_sum k]

lemma zero_difference (he : m.e = 0) (h : f.Small a b) :
    m.N (v.low a b) - m.T (v.low a b) = max |a| |b| - m.α (v.tan a b) := by
  rw [g.lower h,offset,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,he]
  ring

lemma bound_Q (he : m.e = 0) (h : f.Regular a b) (q : |a| < |b|) :
    |b| ≤ |m.α (v.tan a b)| := by
  have p := g.zero_difference he h.1
  have n := g.zero_difference he (f.small_neg h.1)
  rw [max_eq_right q.le] at p
  rw [abs_neg,abs_neg,max_eq_right q.le,← v.tan_neg,map_neg] at n
  rcases g.paired_N h q with e | e
  · linarith only [e,p,(g.low_nonneg a b).1,le_abs_self (m.α (v.tan a b))]
  · linarith only [e,n,(g.low_nonneg (-a) (-b)).1,neg_le_abs (m.α (v.tan a b))]

lemma tangent_bound (he : m.e = 0) : |m.α (v.tan 1 0)| ≤ |m.α (v.tan 0 1)| := by
  let A := m.α (v.tan 1 0)
  let B := m.α (v.tan 0 1)
  change |A| ≤ |B|
  by_contra! e
  have z : m.α (v.tan B (-A)) = 0 := by
    rw [v.tan_lin B (-A),map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change B*A+ -A*B = 0
    ring
  have p : |B| < |-A| ∧ |m.α (v.tan B (-A))| < |-A| := by
    rw [abs_neg,z,abs_zero]
    exact ⟨e,(abs_nonneg B).trans_lt e⟩
  have sm : ∃ i j, f.Regular i j ∧ |i| < |j| ∧ |m.α (v.tan i j)| < |j| := by
    refine f.choose_sample (P := fun i j => |i| < |j| ∧ |m.α (v.tan i j)| < |j|) ?_ ?_ p
    · intro i j k
      apply Eventually.and
      · exact continuous_fst.abs.continuousAt.eventually_lt continuous_snd.abs.continuousAt k.1
      · exact (lin_near (v := v) m.α).abs.continuousAt.eventually_lt
          continuous_snd.abs.continuousAt k.2
    · intro i j c h hc
      rw [← v.tan_smul,map_smul,smul_eq_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hc]
      exact ⟨mul_lt_mul_of_pos_left h.1 hc,mul_lt_mul_of_pos_left h.2 hc⟩
  obtain ⟨i,j,h,q,r₀⟩ := sm
  exact (g.bound_Q he h q).not_gt r₀

lemma positive_patch (he : m.e = 0) :
    ∃ a b, f.Regular a b ∧ |b| < a ∧ m.α (v.tan a b) < a := by
  let A := m.α (v.tan 1 0)
  let B := m.α (v.tan 0 1)
  have b₀ : A ≤ |B| := (le_abs_self A).trans (g.tangent_bound he)
  have b₁ : 0 < |B|+1 := by positivity
  have k : m.α (v.tan (|B|+1) (-B)) < |B|+1 := by
    rw [v.tan_lin (|B|+1) (-B),map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change (|B|+1)*A+ -B*B < |B|+1
    nlinarith only [mul_le_mul_of_nonneg_left b₀ b₁.le,sq_abs B]
  refine f.choose_sample (P := fun i j => |j| < i ∧ m.α (v.tan i j) < i)
    (a := |B|+1) (b := -B) ?_ ?_ ⟨by rw [abs_neg];linarith,k⟩
  · intro i j p
    apply Eventually.and
    · exact continuous_snd.abs.continuousAt.eventually_lt continuous_fst.continuousAt p.1
    · exact (lin_near (v := v) m.α).continuousAt.eventually_lt continuous_fst.continuousAt p.2
  · intro i j c h hc
    rw [← v.tan_smul,map_smul,smul_eq_mul,abs_mul,abs_of_pos hc]
    exact ⟨mul_lt_mul_of_pos_left h.1 hc,mul_lt_mul_of_pos_left h.2 hc⟩

lemma positive_Q (he : m.e = 0) : ∃ c d, f.Regular c d ∧ |c| < |d| ∧ 0 < m.N (v.low c d) := by
  obtain ⟨c,d,h,q⟩ := f.sample_Q
  by_cases n : 0 < m.N (v.low c d)
  · exact ⟨c,d,h,q,n⟩
  refine ⟨-c,-d,f.regular_neg h,by simpa only [abs_neg] using q,?_⟩
  have e := g.zero_difference he h.1
  have e' := g.zero_difference he (f.small_neg h.1)
  rw [abs_neg,abs_neg,← v.tan_neg,map_neg] at e'
  linarith only [e,e',n,(g.low_nonneg c d).1,(g.low_nonneg (-c) (-d)).1,
    le_max_right |c| |d|,q,abs_nonneg c]

lemma positive_N (he : m.e = 0) (h : f.Regular a b)
    (l₀ : m.α (v.tan a b) < a) : 0 < m.N (v.low a b) := by
  linarith only [g.zero_difference he h.1,(g.low_nonneg a b).1,l₀,le_abs_self a,
    le_max_left |a| |b|]

lemma zero_impossible (he : m.e = 0) : False := by
  obtain ⟨a,b,h,p,lp⟩ := g.positive_patch he
  obtain ⟨c,d,k,q,n'⟩ := g.positive_Q he
  have n := g.positive_N he h lp
  have ht : f.lt (v.tan c d) = 0 := by
    refine sample_vanish h f.lt ?_ c d
    have ps : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), |z.2| < z.1 :=
      continuous_snd.abs.continuousAt.eventually_lt continuous_fst.continuousAt p
    have pl : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), m.α (v.tan z.1 z.2) < z.1 :=
      (lin_near (v := v) m.α).continuousAt.eventually_lt continuous_fst.continuousAt lp
    filter_upwards [ps,pl] with z ps pl hz
    have nz := g.positive_N he hz pl
    rw [← f.t_diff hz.1,g.zero_T hz (Or.inl ps) nz,(g.across_p hz k ps q nz n').2,sub_zero]
  have tz : m.T (v.low (-c) (-d)) = 0 := by
    linarith only [f.t_diff k.1,ht,g.zero_T k (Or.inr q) n']
  obtain ⟨s,tz'⟩ := g.across_p h k p q n n'
  have eq := f.F.t.loss_of_d tz' tz (g.across_d he h k p q n n')
  apply s.ne'
  cases plus
  · exact eq.2
  · exact eq.1

lemma one_difference (he : m.e = 1) (h : f.Small a b) :
    m.N (v.low a b) - m.T (v.low a b) = offset m (v.tan a b) := by
  rw [g.lower h,he,sub_self,zero_mul,zero_add]

lemma plus_N (he : m.e = 1) (h : f.Regular a b)
    (e : 0 < offset m (v.tan a b)) : 0 < m.N (v.low a b) := by
  linarith only [g.one_difference he h.1,(g.low_nonneg a b).1,e]

lemma minus_T (he : m.e = 1) (h : f.Regular a b)
    (e : offset m (v.tan a b) < 0) : 0 < m.T (v.low a b) := by
  linarith only [g.one_difference he h.1,(g.low_nonneg a b).2,e]

lemma no_same_N (he : m.e = 1) (h : f.Regular a b) (k : f.Regular c d)
    (p : |b| < a) (q : |c| < |d|) (e : 0 < offset m (v.tan a b))
    (e' : 0 < offset m (v.tan c d)) : False := by
  have ht := (g.across_p h k p q (g.plus_N he h e) (g.plus_N he k e')).2
  have n := g.minus_T he (f.regular_neg h) (by rw [← v.tan_neg,map_neg];exact neg_neg_of_pos e)
  exact n.ne' ht

lemma no_same_T (he : m.e = 1) (h : f.Regular a b) (k : f.Regular c d)
    (p : |b| < a) (q : |c| < |d|) (e : offset m (v.tan a b) < 0)
    (e' : offset m (v.tan c d) < 0) : False := by
  have hn := g.across_q h k p q (g.minus_T he h e) (g.minus_T he k e')
  have n := g.plus_N he (f.regular_neg k) (by rw [← v.tan_neg,map_neg];exact neg_pos.mpr e')
  exact n.ne' hn

lemma offset_zero (he : m.e = 1) (x y : ℝ) : offset m (v.tan x y) = 0 := by
  by_cases ep : ∀ i j, f.Regular i j → |j| < i → offset m (v.tan i j) = 0
  · obtain ⟨a,b,h,p⟩ := f.sample_P
    refine sample_vanish h (offset m) ?_ x y
    have ps : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), |z.2| < z.1 :=
      continuous_snd.abs.continuousAt.eventually_lt continuous_fst.continuousAt p
    filter_upwards [ps] with z e r
    exact ep _ _ r e
  push Not at ep
  obtain ⟨a,b,h,p,lp⟩ := ep
  obtain ⟨c,d,k,q⟩ := f.sample_Q
  refine sample_vanish k (offset m) ?_ x y
  have qs : ∀ᶠ z : ℝ × ℝ in 𝓝 (c,d), |z.1| < |z.2| :=
    continuous_fst.abs.continuousAt.eventually_lt continuous_snd.abs.continuousAt q
  filter_upwards [qs] with z q₀ k₀
  have q₁ : |-z.1| < |-z.2| := by rwa [abs_neg,abs_neg]
  by_contra nz
  rcases lp.lt_or_gt with e | e <;> rcases lt_or_gt_of_ne nz with e' | e'
  · exact g.no_same_T he h k₀ p q₀ e e'
  · exact g.no_same_T he h (f.regular_neg k₀) p q₁ e
      (by rw [← v.tan_neg,map_neg];exact neg_neg_of_pos e')
  · exact g.no_same_N he h (f.regular_neg k₀) p q₁ e
      (by rw [← v.tan_neg,map_neg];exact neg_pos.mpr e')
  · exact g.no_same_N he h k₀ p q₀ e e'

lemma clear_sector (he : m.e = 1) (h : f.Regular a b) (sec : |b| < a ∨ |a| < |b|) :
    m.N (v.low a b) = 0 ∧ m.T (v.low a b) = 0 := by
  have e := sub_eq_zero.mp ((g.one_difference he h.1).trans (g.offset_zero he a b))
  have t₀ : m.T (v.low a b) = 0 :=
    le_antisymm (le_of_not_gt fun hp => g.no_both h sec (hp.trans_eq e.symm) hp)
      (g.low_nonneg a b).1
  exact ⟨e.trans t₀,t₀⟩

lemma t_linear_zero (he : m.e = 1) (x y : ℝ) : f.lt (v.tan x y) = 0 := by
  obtain ⟨c,d,k,q⟩ := f.sample_Q
  refine sample_vanish k f.lt ?_ x y
  have qs : ∀ᶠ z : ℝ × ℝ in 𝓝 (c,d), |z.1| < |z.2| :=
    continuous_fst.abs.continuousAt.eventually_lt continuous_snd.abs.continuousAt q
  filter_upwards [qs] with z p h
  have p' : |-z.1| < |-z.2| := by rwa [abs_neg,abs_neg]
  rw [← f.t_diff h.1,(g.clear_sector he h (Or.inr p)).2,
    (g.clear_sector he (f.regular_neg h) (Or.inr p')).2,sub_zero]

lemma dry (he : m.e = 1) (h : f.Regular a b) (e : |a| ≠ |b|) :
    m.N (v.low a b) = 0 ∧ m.T (v.low a b) = 0 := by
  have h₀ := (g.one_difference he h.1).trans (g.offset_zero he a b)
  have ht := (f.t_diff h.1).trans (g.t_linear_zero he a b)
  rcases e.lt_or_gt with p | p
  · exact g.clear_sector he h (Or.inr p)
  · rcases g.paired_T h p with s | s <;> constructor <;> linarith only [s,h₀,ht]

end Directed

namespace Directed

variable (g : Directed f l t r false)
include g

lemma rev_zero_T (he : m.e = 1) (h : f.Regular a b) (e : |a| ≠ |b|)
    (s : m.T (-v.low 0 0) = 0) : m.T (-(v.low a b)) = 0 := by
  have r₁ := (g.dry he h e).2
  have r₂ := (g.dry he (f.regular_neg h) (by rwa [abs_neg,abs_neg])).2
  linarith only [v.even_pair m.shT a b,r₁,r₂,g.center.2,s,(g.high_nonneg a b).1,
    (g.high_nonneg (-a) (-b)).1]

lemma rev_dry_Q (h₀ : m.ParRange l t r) (he : m.e = 1) (h : f.Regular a b)
    (ts : 0 < m.T (-(v.low 0 0))) : f.F.v.Q (-(v.low a b)) v.y = -1/2 := by
  have tp : 0 < m.T (-(v.low a b)) :=
    lt_of_le_of_ne (g.high_nonneg a b).1 fun e => ts.ne' (f.t_rev_center h.1 e.symm)
  obtain ⟨lo,hi⟩ := h₀.threshold (g.high_bit h).bit
  exact (f.F.dry_of_both g.base (g.high_bit h) v.y_b lo hi (g.high_N he h.1) tp).2

lemma fixed_common (h₀ : m.ParRange l t r) (he : m.e = 1)
    (h : f.Regular a b) (k : f.Regular c d) (e : |a| ≠ |b|) (e' : |c| ≠ |d|) :
    f.F.v.d (v.low a b) v.y = f.F.v.d (v.low c d) v.y := by
  apply f.F.vd_eq
  apply f.F.Q_of_reverse h.2.1 k.2.1
  rcases (g.high_nonneg 0 0).1.eq_or_lt with s | s
  · obtain ⟨lo,hi⟩ := h₀.threshold (g.high_bit h).bit
    exact f.F.fixed_Q_of_N g.base (g.high_bit h) (g.high_bit k) v.y_b lo hi
      (g.high_N he h.1) (g.rev_zero_T he h e s.symm)
      (g.high_N he k.1) (g.rev_zero_T he k e' s.symm)
      ((reverse_sum h).trans (reverse_sum k).symm)
  · exact (g.rev_dry_Q h₀ he h s).trans (g.rev_dry_Q h₀ he k s).symm

lemma loss_sum (h : f.Regular a b) (sec : |b| < a ∨ |a| < |b|) :
    f.F.n.loss (v.low a b) v.y + f.q a b =
      -(2*f.F.parK v.y + m.v.s * (rel (f.F.v.d (v.low a b) v.y - m.v.delta v.y) +
        rel (f.F.v.d (v.low a b) (-v.y) - m.v.delta (-v.y)))) := by
  have e : |a| ≠ |b| := sec.elim (fun p => (p.trans_le (le_abs_self a)).ne') (fun q => q.ne)
  have z := f.F.bit_minus_sum g.base (g.low_bit h sec) v.y
  rw [peak_sum v e,zero_mul,add_zero] at z
  unfold Frame.q
  linarith only [z]

lemma endpoints (he : m.e = 1) (h : f.Regular a b) (e : |a| ≠ |b|) :
    f.F.n.loss (v.low a b) v.y + f.q a b =
      rel (-f.F.n.d (v.low a b) (-v.y)) +
      rel (f.F.n.d (v.low a b) (-v.y) - 2*f.F.n.K v.y) := by
  have s := (g.dry he h e).1
  unfold Frame.q
  rw [f.F.n.loss_at s,f.F.n.loss_at s,
    show -f.F.n.d (v.low a b) v.y =
      f.F.n.d (v.low a b) (-v.y) - 2*f.F.n.K v.y by
        linarith only [f.F.n.d_sum (v.low a b) v.y],add_comm]

lemma equal_ends (h₀ : m.ParRange l t r) (he : m.e = 1) (h : f.Regular a b)
    (k : f.Regular c d) (p : |b| < a) (q : |c| < |d|) :
    rel (-f.F.n.d (v.low a b) (-v.y)) +
      rel (f.F.n.d (v.low a b) (-v.y) - 2*f.F.n.K v.y) =
    rel (-f.F.n.d (v.low c d) (-v.y)) +
      rel (f.F.n.d (v.low c d) (-v.y) - 2*f.F.n.K v.y) := by
  have e := (p.trans_le (le_abs_self a)).ne'
  have d₁ := g.fixed_common h₀ he h k e q.ne
  rw [← g.endpoints he h e,← g.endpoints he k q.ne,
    g.loss_sum h (Or.inl p),g.loss_sum k (Or.inr q),d₁,f.F.v.d_opposite_eq d₁]

lemma one_impossible (h₀ : m.ParRange l t r) (he : m.e = 1) : False := by
  obtain ⟨a,b,h,p⟩ := f.sample_P
  obtain ⟨c,d,k,q⟩ := f.sample_Q
  have ph := p.trans_le (le_abs_self a)
  have hq : |-c| < |-d| := by simpa only [abs_neg] using q
  have hp : |-b| < |-a| := by simpa only [abs_neg] using ph
  have eq := (g.losses h k ph q).2
  change f.F.n.loss (v.low a b) (-v.y) + f.F.n.loss (v.low (-a) (-b)) (-v.y) <
    f.F.n.loss (v.low c d) (-v.y) + f.F.n.loss (v.low (-c) (-d)) (-v.y) at eq
  rw [f.F.n.loss_at (g.dry he h ph.ne').1,
    f.F.n.loss_at (g.dry he (f.regular_neg h) hp.ne').1,
    f.F.n.loss_at (g.dry he k q.ne).1,
    f.F.n.loss_at (g.dry he (f.regular_neg k) hq.ne).1] at eq
  refine no_three ?_ eq (g.equal_ends h₀ he h k p q)
    (g.equal_ends h₀ he h (f.regular_neg k) p hq)
  linarith only [f.n_sum h,f.n_sum k,f.F.n.d_sum (v.low a b) v.y,
    f.F.n.d_sum (v.low (-a) (-b)) v.y,f.F.n.d_sum (v.low c d) v.y,
    f.F.n.d_sum (v.low (-c) (-d)) v.y]

end Directed

namespace EndData

variable (g : EndData f l t r)
include g

lemma zero_impossible (he : m.e = 0) : False := g.directed.zero_impossible he

lemma one_impossible (h : m.ParRange l t r) (he : m.e = 1) : False :=
  g.directed.one_impossible h he

lemma dry (he : m.e = 1) (h : f.Regular a b) (e : |a| ≠ |b|) :
    m.N (v.low a b) = 0 ∧ m.T (v.low a b) = 0 := g.directed.dry he h e

end EndData
end MaxFive.Twin.Vert.Frame
end
end


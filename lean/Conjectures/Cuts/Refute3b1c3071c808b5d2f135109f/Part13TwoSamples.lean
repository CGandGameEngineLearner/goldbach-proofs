import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part01Base
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part12EndJoinPairs

/- TwoSamples -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {a b : ℝ} {W : Submodule ℝ X}
  {F : m.Field W} {y z w : X} {P Q : Form X}

structure Cap (m : Twin) (z : X) : Prop where
  pos : m.T z ≤ m.N z
  neg : m.T (-z) ≤ m.N (-z)
  live : 0 < m.N z ∨ 0 < m.N (-z)

lemma Cap.rev (e : m.Cap z) : m.Cap (-z) :=
  ⟨e.neg,by rw [neg_neg]; exact e.pos,by rw [neg_neg];exact e.live.symm⟩

def Strong (m : Twin) (z : X) := 0 < m.N z ∧ 0 < m.N (-z)

lemma Strong.rev (e : m.Strong z) : m.Strong (-z) :=
  ⟨e.2, by rw [neg_neg];exact e.1⟩

structure Samples (F : m.Field W) (P Q : Form X) (z w : X) : Prop where
  d : Separated W P Q
  k : F.Good z
  l : F.Good w
  p : PeakPair z P
  q : PeakPair w Q
  cz : m.Cap z
  cw : m.Cap w
  both : m.Strong z ∨ m.Strong w

namespace Samples
variable (s : Samples F P Q z w)
include s

lemma rev : Samples F Q P w z :=
  ⟨s.d.rev,s.l,s.k,s.q,s.p,s.cw,s.cz,s.both.symm⟩

lemma neg : Samples F P Q (-z) (-w) :=
  ⟨s.d,s.k.neg,s.l.neg,s.p.neg,s.q.neg,s.cz.rev,s.cw.rev,
    s.both.imp Strong.rev Strong.rev⟩

lemma neg_left : Samples F P Q (-z) w :=
  ⟨s.d,s.k.neg,s.l,s.p.neg,s.q,s.cz.rev,s.cw,s.both.imp_left Strong.rev⟩

variable (h : Plane m a b W)
include h

lemma no_both (tz : 0 < m.T z) (tw : 0 < m.T w) (r : m.Strong w) : False := by
  rcases (h.data s.k.neg).2.2.2.2.2.eq_or_lt with ns|ns
  · have ts : m.T (-z) = 0 :=
      le_antisymm (s.cz.neg.trans_eq ns.symm) (h.data s.k.neg).2.2.2.2.1
    exact h.axes F s.d
      (fun _ E => E.compare_dry s.k s.l s.p s.q tz (tz.trans_le s.cz.pos) ts tw r.1 r.2)
      (fun _ E => E.compare_dry s.k.swap s.l.swap s.p s.q tz (tz.trans_le s.cz.pos) ts tw r.1 r.2)
  exact h.no_cross s.d s.k s.l s.p s.q tz ns tw r.2

theorem no_positive (tz : 0 < m.T z) (tw : 0 < m.T w) : False := by
  rcases s.both with r|r
  · exact s.rev.no_both h tw tz r
  exact s.no_both h tz tw r

lemma zero_of_even (e : m.T z = m.T (-z)) : m.T z = 0 := by
  rcases (h.data s.k).2.2.2.2.1.eq_or_lt with t|t
  · exact t.symm
  have nz := t.trans_le s.cz.pos
  have u := t.trans_eq e
  have ns := u.trans_le s.cz.neg
  exact (h.axes F s.d
    (fun _ E => E.compare_double s.k s.l s.p s.q t nz u ns)
    (fun _ E => E.compare_double s.k.swap s.l.swap s.p s.q t nz u ns)).elim

lemma no_quiet (tz : m.T z = 0) (ts : m.T (-z) = 0)
    (tw : m.T w = 0) (tr : m.T (-w) = 0) (nz : 0 < m.N z) (r : m.Strong w) : False :=
  h.axes F s.d
    (fun _ E => E.compare_quiet s.k s.l s.p s.q tz ts tw tr nz r.1 r.2)
    (fun _ E => E.compare_quiet s.k.swap s.l.swap s.p s.q tz ts tw tr nz r.1 r.2)

lemma quiet (e : m.T z = m.T (-z)) (f : m.T w = m.T (-w)) (r : m.Strong w) : False := by
  have tz := s.zero_of_even h e
  have tw := s.rev.zero_of_even h f
  rcases s.cz.live with i|i
  · exact s.no_quiet h tz (e.symm.trans tz) tw (f.symm.trans tw) i r
  exact s.neg_left.no_quiet h (e.symm.trans tz) (by rw [neg_neg];exact tz) tw (f.symm.trans tw) i r

theorem no_even (e : m.T z = m.T (-z)) (f : m.T w = m.T (-w)) : False := by
  rcases s.both with r|r
  · exact s.rev.quiet h f e r
  exact s.quiet h e f r

end Samples

end MaxFive.Twin
end
end

/- TwoCap -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {a b : ℝ} {W : Submodule ℝ X}
  {F : m.Field W} {y z w : X} {P Q : Form X}

namespace TwoInside
variable (h : m.TwoInside a b)
include h

lemma net_on (hz : z ∈ m.oddData.V) :
    0 ≤ m.T z ∧ 0 ≤ m.N z ∧ m.N z = m.T z + peak5 z - m.α z := by
  obtain ⟨u,v⟩ := (h.ker_iff z).mp hz
  obtain ⟨p,q,i,j⟩ := h.vanish z u v
  obtain ⟨t,n⟩ := m.kernel_nonneg z i j
  have g := m.plus z
  rw [(m.kernel_zero _ i j).1, Gate.val, Gate.val,p,q,Ap,p,q,rel,max_self] at g
  exact ⟨t,n,by linarith only [g]⟩

lemma upper {D : ℝ} (hz : z ∈ m.oddData.V) (e : peak5 z = D) (j : peak5 (-z) = D)
    (i : 0 < D) (p : ¬ (0 < m.T z ∧ 0 < m.N (-z)))
    (q : ¬ (0 < m.T (-z) ∧ 0 < m.N z)) : |m.α z| ≤ D := by
  obtain ⟨t,n,c⟩ := h.net_on hz
  obtain ⟨s,r,d⟩ := h.net_on (m.oddData.V.neg_mem hz)
  rw [map_neg] at d
  rw [abs_le]
  constructor
  · by_contra! f
    exact q ⟨by linarith only [d,j,r,f],by linarith only [c,t,e,f,i]⟩
  by_contra! f
  exact p ⟨by linarith only [c,e,n,f],by linarith only [d,s,j,f,i]⟩

lemma weak {D : ℝ} (hz : z ∈ m.oddData.V) (e : peak5 z = D) (j : peak5 (-z) = D)
    (i : 0 < D) (a : |m.α z| ≤ D) : m.Cap z := by
  obtain ⟨t,_,c⟩ := h.net_on hz
  obtain ⟨s,_,d⟩ := h.net_on (m.oddData.V.neg_mem hz)
  rw [map_neg] at d
  obtain ⟨u,v⟩ := abs_le.mp a
  refine ⟨by linarith only [c,e,v],by linarith only [d,j,u],?_⟩
  by_contra! f
  linarith only [c,d,e,j,i,t,s,f.1,f.2]

lemma strong_of_lt {D : ℝ} (hz : z ∈ m.oddData.V) (e : peak5 z = D) (j : peak5 (-z) = D)
    (a : |m.α z| < D) : m.Strong z := by
  obtain ⟨t,_,c⟩ := h.net_on hz
  obtain ⟨s,_,d⟩ := h.net_on (m.oddData.V.neg_mem hz)
  rw [map_neg] at d
  obtain ⟨u,v⟩ := abs_lt.mp a
  exact ⟨by linarith only [c,t,e,v],by linarith only [d,s,j,u]⟩

end TwoInside

end MaxFive.Twin
end
end

/- TwinDupData -/
section
noncomputable section
namespace MaxFive.TwinDup

abbrev Bi := ℝ → ℝ → ℝ

structure Row where
  x : ℝ
  y : ℝ

def Row.at2 (a : Row) (x y : ℝ) := a.x*x + a.y*y
def Row.swap (a : Row) : Row := ⟨a.y,a.x⟩
def Row.neg (a : Row) : Row := ⟨-a.x,-a.y⟩
def Row.det (a b : Row) := a.x*b.y-a.y*b.x

def BiEven (K : Bi) := ∀ x y, K (-x) (-y) = K x y
def BiCont (K : Bi) := Continuous (fun p : ℝ × ℝ => K p.1 p.2)

structure Arm where
  s : ℝ
  θ : ℝ
  b : Row
  K : Bi
  sign : s = 1 ∨ s = -1
  lo : 0 < θ
  hi : θ < 1
  even : BiEven K
  cont : BiCont K

structure Model where
  u : Arm
  v : Arm
  X : Row
  Z : Row
  H : Bi
  kt : Bi
  kn : Bi
  ap : Row
  am : Row
  r : Row
  t : Row
  n : Row
  ind : X.det Z ≠ 0
  free : u.b.det v.b ≠ 0
  h_even : BiEven H
  t_even : BiEven kt
  n_even : BiEven kn
  t_cont : BiCont kt
  n_cont : BiCont kn

structure Site where
  u : Row
  v : Row
  r : Row
  t : Row
  n : Row
  T : ℝ
  N : ℝ

def clip (r : ℝ) := max 0 (min 1 (1/2+r))
def step (w k : ℝ) := rel (k+w/2) - rel (k-w/2)
def Arm.center (i : Arm) (p : Row) (x y : ℝ) := i.K x y + p.at2 x y
def Arm.pos (i : Arm) (p : Row) (x y w : ℝ) := i.s * rel (i.center p x y + i.s*w/2)
def Arm.neg (i : Arm) (p : Row) (x y w : ℝ) := i.s * rel (i.center p x y - i.s*w/2)
def Arm.term (i : Arm) (p : Row) (x y w : ℝ) := step w (i.center p x y) - i.θ*w
def Arm.rho (i : Arm) (p : Row) (x y w : ℝ) := clip (i.center p x y / |w|)

namespace Model
variable (D : Model)

def L (x y : ℝ) := 2 * max (D.X.at2 x y) (D.Z.at2 x y)
def A (z : Site) (x y : ℝ) := if z.T = 0 then rel (-(D.kt x y + z.t.at2 x y)) else 0
def B (z : Site) (x y : ℝ) := if z.N = 0 then rel (-(D.kn x y + z.n.at2 x y)) else 0
def f (z : Site) (x y : ℝ) := D.A z x y + D.B z x y
def Exact := ∀ x y, D.H x y = D.kn x y - D.kt x y

end Model

structure Fit (D : Model) (z : Site) (M : Bi) : Prop where
  ht : 0 ≤ z.T
  hn : 0 ≤ z.N
  plus : ∀ x y, M x y = D.H x y + z.r.at2 x y + D.ap.at2 x y +
    D.u.pos z.u x y x + D.v.pos z.v x y y - D.A z x y
  minus : ∀ x y, M x y = D.H x y + z.r.at2 x y + D.am.at2 x y +
    D.u.neg z.u x y x + D.v.neg z.v x y y + D.B z x y
  bal : ∀ x y, D.f z x y = D.u.term z.u x y x + D.v.term z.v x y y

structure Pair (D : Model) (z w : Site) : Prop where
  u : ∀ x y, z.u.at2 x y + w.u.at2 x y = D.u.b.at2 x y
  v : ∀ x y, z.v.at2 x y + w.v.at2 x y = D.v.b.at2 x y
  r : ∀ x y, z.r.at2 x y + w.r.at2 x y = D.r.at2 x y
  t : ∀ x y, z.t.at2 x y + w.t.at2 x y = D.t.at2 x y
  n : ∀ x y, z.n.at2 x y + w.n.at2 x y = D.n.at2 x y

def Dual (z : Site) := 0 < z.T ∧ 0 < z.N
def Dry (D : Model) (z : Site) := ∀ x y, D.f z x y = 0

end MaxFive.TwinDup
end
end

/- CaseFrameData -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.TwinDup

/-- A fixed transverse plane and a common choice of derivatives at all regular sites. -/
structure Frame {m : Twin} (C : Chart m.oddData) where
  D : Model
  F : m.Field m.oddData.V
  site : ℝ → ℝ → Site
  vec : ℝ → ℝ → X
  ha : C.α = 1
  he : m.e = 0
  hf : m.f = 0
  specT : ∀ s t, (site s t).T = m.T (C.y s t 0 0)
  specN : ∀ s t, (site s t).N = m.N (C.y s t 0 0)
  exactH : D.Exact
  fitL : ∀ s t, F.Good (C.y s t 0 0) → |t| < s → Fit D (site s t) D.L
  fit0 : ∀ s t, F.Good (C.y s t 0 0) → s < |t| → Fit D (site s t) 0
  pair : ∀ s t, F.Good (C.y s t 0 0) → Pair D (site s t) (site (-s) (-t))
  good_near : ∀ s t : ℝ, t ≠ 0 → ∀ᶠ r : ℝ in 𝓝[≠] 0, F.Good (C.y (s+r) t 0 0)
  vec_eq : ∀ x y, vec x y = C.y 0 0 (D.X.at2 x y) (D.Z.at2 x y)
  wu : ∀ x y, m.u.w (vec x y) = x
  wv : ∀ x y, m.v.w (vec x y) = y
  bu : ∀ x y, m.u.b (vec x y) = D.u.b.at2 x y
  bv : ∀ x y, m.v.b (vec x y) = D.v.b.at2 x y
  su : D.u.s = m.u.s
  sv : D.v.s = m.v.s
  d : ∀ x y, m.D (vec x y) = -D.u.θ*x-D.v.θ*y
  siteU : ∀ s t x y, F.u.d (C.y s t 0 0) (vec x y) =
    D.u.K x y + (site s t).u.at2 x y + m.u.delta (vec x y)/2
  siteV : ∀ s t x y, F.v.d (C.y s t 0 0) (vec x y) =
    D.v.K x y + (site s t).v.at2 x y + m.v.delta (vec x y)/2

end MaxFive.TwinDup
end
end

/- CaseFramePoints -/
section
noncomputable section
open Finset Filter
open scoped Topology

namespace MaxFive.TwinDup

variable {o : OddData} {f : X → ℝ}

/-- Along a diagonal translate, only forms annihilating the diagonal can
obstruct genericity for every choice of the translate. -/
private theorem regular_translate {S : Finset (Form X)} {z : X}
    (hz : z ∈ o.V)
    (hr : ∀ l ∈ S, l unit5 = 0 → l z = 0 → ∀ w ∈ o.V, l w = 0) :
    ∃ c : ℝ, GeneralPoint o.V S (z + c • unit5) := by
  have h : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ l ∈ S,
      l (z + c • unit5) = 0 → ∀ w ∈ o.V, l w = 0 := by
    refine (eventually_all_finset S).mpr fun l hl => ?_
    by_cases e : l z = 0
    · filter_upwards [eventually_mem_nhdsWithin] with c hc
      intro h
      rw [map_add,e,zero_add,map_smul,smul_eq_mul] at h
      exact hr l hl ((mul_eq_zero.mp h).resolve_left (show 0 < c from hc).ne') e
    · filter_upwards [((Jet.lin (z := z) l).tendsto unit5).eventually_ne e] with c hc
      exact fun h => (hc h).elim
  obtain ⟨c,hc⟩ := h.exists
  exact ⟨c,o.V.add_mem hz (o.V.smul_mem c o.unit_mem),hc⟩

private theorem translate_back {z : X} {c : ℝ} {K : X → ℝ} {P Q : Form X}
    (hf : Invariant f) (hc : JetCore f o.V K P)
    (hp : RegularPair f o.V (z + c • unit5) K P Q) :
    RegularPair f o.V z K P Q := by
  have j := hp.pos.shift (w := -c • unit5) (c := 0) (fun x => by rw [hf,add_zero])
  have k := hp.neg.shift (w := c • unit5) (c := 0) (fun x => by simp [hf x])
  rw [neg_smul,add_neg_cancel_right] at j
  rw [neg_add,neg_add_cancel_right] at k
  have h₁ := hf.jet hp.pos 0 1
  have h₂ := hf.jet hp.neg 0 1
  simp only [one_smul,zero_add,hc.on_subspace o.unit_mem,hc.on_subspace (o.V.zero_mem),
    map_zero,add_zero,sub_zero] at h₁ h₂
  have ep : P unit5 = 0 := by linarith only [h₁,h₂]
  have eq : Q unit5 = 0 := by linarith only [h₁,h₂]
  refine ⟨⟨j,k,?_,?_⟩,?_,?_⟩
  · simpa [hf z c,ep,eq] using hp.pos_value
  · have e := hp.neg_value
    rw [neg_add,← neg_smul,hf] at e
    simpa [ep,eq] using e
  · intro h
    exact hp.pos_zero ((hf z c).trans h)
  · intro h
    apply hp.neg_zero
    rw [neg_add,← neg_smul,hf,h]

private theorem profile_exists (o : OddData) (hf : Shallow f) (hi : Invariant f) :
    ∃ p : Profile o.V f, ∀ l ∈ p.S, l unit5 = 0 := by
  classical
  let p := hf.profile o.V
  let S := p.S.filter (fun l => l unit5 = 0)
  have h : ∀ z, GeneralPoint o.V S z → ∃ Q, RegularPair f o.V z p.K p.P Q := by
    intro z hz
    obtain ⟨c,hc⟩ := regular_translate (S := p.S) hz.mem
      (fun l hl he => hz.regular l (mem_filter.mpr ⟨hl,he⟩))
    exact ⟨_,translate_back hi p.core (p.pair hc)⟩
  exact ⟨⟨p.K,p.P,S,p.core,h⟩,fun _ hl => (mem_filter.mp hl).2⟩

private theorem near_regular (C : Chart o) {S : Finset (Form X)}
    (hs : ∀ l ∈ S, l unit5 = 0) (s t : ℝ) (ht : t ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[≠] 0, GeneralPoint o.V S (C.x 0 0 (s+r) t 0) := by
  have a : ∀ᶠ r : ℝ in 𝓝[≠] 0, ∀ l ∈ S,
      l (C.x 0 0 (s+r) t 0) = 0 → ∀ w ∈ o.V, l w = 0 := by
    refine (eventually_all_finset S).mpr fun l hl => ?_
    have val (r : ℝ) : l (C.x 0 0 (s+r) t 0) = (s+r)*l C.S + t*l C.T := by
      simp [C.x_expand]
    by_cases e : s*l C.S + t*l C.T = 0
    · filter_upwards [eventually_mem_nhdsWithin] with r hr
      intro h w hw
      rw [val] at h
      have hS : l C.S = 0 := (mul_eq_zero.mp (show r * l C.S = 0 by
        linarith only [h,e])).resolve_left (show r ≠ 0 from hr)
      rw [hS,mul_zero,zero_add] at e
      have hT : l C.T = 0 := (mul_eq_zero.mp e).resolve_left ht
      obtain ⟨c,δ,u,v,a,rfl⟩ := C.x_surjective w
      obtain ⟨rfl,rfl⟩ := (C.x_mem _ _ _ _ _).mp hw
      simp [C.x_expand,hs l hl,hS,hT]
    · have hc : Continuous (fun r : ℝ => (s+r)*l C.S + t*l C.T) := by fun_prop
      have hn := (hc.continuousAt (x := 0)).tendsto.eventually_ne (b₂ := 0) (by simpa using e)
      filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with r hr
      exact fun h => (hr ((val r).symm.trans h)).elim
  exact a.mono fun r hr => ⟨C.x_kernel _ _ _,hr⟩

theorem field_near {m : Twin} (C : Chart m.oddData) :
    ∃ F : m.Field m.oddData.V, ∀ s t : ℝ, t ≠ 0 →
      ∀ᶠ r : ℝ in 𝓝[≠] 0, F.Good (C.x 0 0 (s+r) t 0) := by
  obtain ⟨n,hn⟩ := profile_exists m.oddData m.shN m.invN
  obtain ⟨p,hp⟩ := profile_exists m.oddData m.shT m.invT
  obtain ⟨u,hu⟩ := profile_exists m.oddData m.u.sh m.u.shift
  obtain ⟨v,hv⟩ := profile_exists m.oddData m.v.sh m.v.shift
  refine ⟨⟨n,p,u,v⟩,fun s t ht => ?_⟩
  filter_upwards [near_regular C hn s t ht, near_regular C hp s t ht,
    near_regular C hu s t ht, near_regular C hv s t ht] with r a b c d
  exact ⟨a,b,c,d⟩

end MaxFive.TwinDup
end
end

/- TwoPoints -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {a b : ℝ} {W : Submodule ℝ X}
  {F : m.Field W} {y z w : X} {P Q : Form X}

open Filter
open scoped Topology
namespace Regular
variable (C : Chart m.oddData) {r t : ℝ}

def x (s t : ℝ) : X := C.x 0 0 s t 0

def first : Form X := (LinearMap.proj (C.π 0) : Form X) + (LinearMap.proj (C.π 1) : Form X)
def second : Form X := (LinearMap.proj (C.π 2) : Form X) + (LinearMap.proj (C.π 3) : Form X)

theorem sep : Separated m.oddData.V (first C) (second C) := by
  constructor
  · intro y hy
    obtain ⟨c,s,t,p,q,u,v,_⟩ := (C.mem y).mp hy
    change y (C.π 0) + y (C.π 1) = y (C.π 2) + y (C.π 3)
    linarith only [p,q,u,v]
  intro e
  have k := DFunLike.congr_fun e C.D
  change C.D (C.π 0) + C.D (C.π 1) = C.D (C.π 2) + C.D (C.π 3) at k
  norm_num [Chart.D,Chart.x,Chart.raw] at k

lemma extreme {i j : Fin 5} (h : ∀ y : X, P y = y i + y j)
    (u : ∀ l, l ≠ i → z l < z i) (v : ∀ l, l ≠ j → z j < z l) :
    PeakPair z P := by
  have g : ∀ l, l ≠ j → (-z) l < (-z) j := fun l e => neg_lt_neg (v l e)
  constructor
  · intro y
    rw [peakJet_one u,peakJet_one g,h]
  intro y
  simp only [peakJet_one u,peakJet_one g,h,Pi.neg_apply,sub_neg_eq_add]

lemma small (ha : C.α < 1) (ht : t = 1 ∨ t = -1) (hr : 0 < r) (hl : r < 1) :
    |C.α * (1+r) + C.β*t| < 1+r ∧ |C.α * (1-r) + C.β*t| < 1 := by
  have e : |C.β*t| = C.β := by
    rcases ht with h|h <;> simp [h,abs_of_nonneg C.beta_nonneg]
  have aux (s : ℝ) (hs : 0 ≤ s) : |C.α*s+C.β*t| ≤ C.α*s+C.β := by
    refine (abs_add_le _ _).trans ?_
    rw [e,abs_of_nonneg (mul_nonneg C.alpha_nonneg hs)]
  constructor
  · exact (aux (1+r) (by linarith)).trans_lt (by
      nlinarith only [C.sum_le,mul_lt_mul_of_pos_right ha hr])
  apply (aux (1-r) (by linarith)).trans_lt
  rcases C.alpha_nonneg.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_add]
    linarith only [C.beta_le_half]
  nlinarith only [C.sum_le,mul_pos h hr]

theorem left_pair (ha : C.α < 1) (ht : t = 1 ∨ t = -1) (hr : 0 < r) (hl : r < 1) :
    PeakPair (x C (1+r) t) (first C) := by
  obtain ⟨i,j⟩ := abs_lt.mp (small C ha ht hr hl).1
  have s : -1 ≤ t ∧ t ≤ 1 := by rcases ht with h|h <;> norm_num [h]
  refine extreme (i := C.π 0) (j := C.π 1) (fun _ => rfl) ?_ ?_ <;>
    intro l h <;> obtain ⟨k,rfl⟩ := C.π.surjective l <;> fin_cases k <;>
    first | exact (h rfl).elim | (simp [x,Chart.x,Chart.raw]; linarith only [i,j,s.1,s.2,hr])

theorem right_pair (ha : C.α < 1) (ht : t = 1 ∨ t = -1) (hr : 0 < r) (hl : r < 1) :
    PeakPair (x C (1-r) t) (second C) := by
  obtain ⟨i,j⟩ := abs_lt.mp (small C ha ht hr hl).2
  rcases ht with h|h
  · refine extreme (i := C.π 2) (j := C.π 3) (fun _ => rfl) ?_ ?_ <;>
      intro l e <;> obtain ⟨k,rfl⟩ := C.π.surjective l <;> fin_cases k <;>
      first | exact (e rfl).elim | (simp [x,Chart.x,Chart.raw]; linarith only [h,i,j,hr,hl])
  refine extreme (i := C.π 3) (j := C.π 2) (fun y => add_comm (y (C.π 2)) (y (C.π 3))) ?_ ?_ <;>
    intro l e <;> obtain ⟨k,rfl⟩ := C.π.surjective l <;> fin_cases k <;>
    first | exact (e rfl).elim | (simp [x,Chart.x,Chart.raw]; linarith only [h,i,j,hr,hl])

end Regular

end MaxFive.Twin
end
end

/- TwoBox -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {a b : ℝ} {W : Submodule ℝ X}
  {F : m.Field W} {y z w : X} {P Q : Form X}

open Filter
open scoped Topology
namespace Regular
variable (C : Chart m.oddData) {r t : ℝ}

lemma diamond {A B : ℝ} (e : |A+B| ≤ 1) (d : |A-B| ≤ 1) : |A| + |B| ≤ 1 := by
  obtain ⟨u,v⟩ := abs_le.mp e
  obtain ⟨i,j⟩ := abs_le.mp d
  rcases le_total 0 A with e|e <;> rcases le_total 0 B with h|h
  · rw [abs_of_nonneg e,abs_of_nonneg h]; exact v
  · rw [abs_of_nonneg e,abs_of_nonpos h]; linarith only [j]
  · rw [abs_of_nonpos e,abs_of_nonneg h]; linarith only [i]
  rw [abs_of_nonpos e,abs_of_nonpos h]
  linarith only [u]

lemma est {A B : ℝ} (e : |A| + |B| ≤ 1) {s t D : ℝ} (u : |s| ≤ D) (v : |t| ≤ D) :
    |s*A + t*B| ≤ D := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right u (abs_nonneg A))
    (mul_le_mul_of_nonneg_right v (abs_nonneg B))).trans
    (by rw [← mul_add]; exact mul_le_of_le_one_right ((abs_nonneg s).trans u) e)

lemma strict_est {A B : ℝ} (e : |A| + |B| ≤ 1)
    (ht : t = 1 ∨ t = -1) (hr : 0 < r) (hl : r < 1) :
    |(1+r)*A + t*B| < 1+r ∨ |(1-r)*A + t*B| < 1 := by
  have tau : |t| = 1 := by rcases ht with h|h <;> norm_num [h]
  by_cases h : A = 0
  · left
    rw [h,mul_zero,zero_add,abs_mul,tau,one_mul]
    rw [h,abs_zero,zero_add] at e
    exact e.trans_lt (by linarith)
  right
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_mul,tau,one_mul,abs_of_nonneg (sub_nonneg.mpr hl.le)]
  nlinarith only [mul_pos hr (abs_pos.mpr h),e]

lemma absolute_peak {s t D : ℝ} (e : max |s| |t| = D) :
    peak5 (C.x 0 0 s t 0) = D ∧ peak5 (-C.x 0 0 s t 0) = D := by
  have k := est C.diamond ((le_max_left _ _).trans_eq e) ((le_max_right _ _).trans_eq e)
  rw [mul_comm s,mul_comm t] at k
  obtain ⟨i,j⟩ := abs_le.mp k
  rw [C.peak_x,C.peak_neg_x]
  simp only [neg_zero,zero_add,e,max_eq_left j]
  exact ⟨trivial,max_eq_left (by linarith only [i])⟩

end Regular

end MaxFive.Twin
end
end

/- CaseZeroSlope -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.CaseZero

variable {D : Model} {s r y w z q : Site}

structure Frame (D : Model) (s r y w : Site) : Prop where
  hs : Fit D s D.L
  hr : Fit D r 0
  hy : Fit D y 0
  hw : Fit D w 0
  sr : Pair D s r
  yw : Pair D y w

def UnitDir (e : ℝ) := e = 1 ∨ e = -1

def AxisB (D : Model) (z : Site) := ∀ e, UnitDir e → D.B z e 0 = 0

def AxisSum (D : Model) (s r y w : Site) := ∀ e, UnitDir e →
  D.u.neg s.u e 0 e + D.u.neg r.u e 0 e =
  D.u.neg y.u e 0 e + D.u.neg w.u e 0 e

def SplitAt (D : Model) (z q : Site) (e : ℝ) :=
  0 < D.v.center z.v e 0 ∧ D.v.center q.v e 0 < 0

def Cut (D : Model) (z q : Site) :=
  ∃ e, UnitDir e ∧ (SplitAt D z q e ∨ SplitAt D q z e)

def Speed (σ a b : ℝ) := 0 < σ * (|a| - |b|)

lemma rel_pair (a b : ℝ) :
    rel a + rel b = (a+b)/2 + max |(a+b)/2| |(a-b)/2| := by
  simpa only [show (a+b)/2 + (a-b)/2 = a by ring,
    show (a+b)/2 - (a-b)/2 = b by ring] using rel_even ((a+b)/2) ((a-b)/2)

lemma compare_pair {a b c d σ : ℝ} (h : a+b = c+d)
    (g : 0 < σ*((rel a + rel b) - (rel c + rel d))) :
    Speed σ (a-b) (c-d) := by
  rw [rel_pair, rel_pair, h, add_sub_add_left_eq_sub, abs_div, abs_div, abs_div] at g
  have ht : |(2 : ℝ)| = 2 := by norm_num
  rw [ht] at g
  rcases mul_pos_iff.mp g with ⟨hp,he⟩|⟨hn,he⟩
  · refine mul_pos hp (sub_pos.mpr (lt_of_not_ge fun hu => ?_))
    exact (not_lt_of_ge (max_le_max le_rfl (div_le_div_of_nonneg_right hu (by norm_num)))) (sub_pos.mp he)
  · refine mul_pos_of_neg_of_neg hn (sub_neg.mpr (lt_of_not_ge fun hu => ?_))
    exact (not_lt_of_ge (max_le_max le_rfl (div_le_div_of_nonneg_right hu (by norm_num)))) (sub_neg.mp he)

lemma order_pair {a b c d σ : ℝ} (h : a+b = c+d)
    (g : 0 ≤ σ * (|a-b| - |c-d|)) :
    σ * rel c + σ * rel d ≤ σ * rel a + σ * rel b := by
  by_contra! hh
  have u : 0 < σ * ((rel c + rel d) - (rel a + rel b)) := by
    rw [mul_sub,mul_add,mul_add]
    exact sub_pos.mpr hh
  have v := compare_pair h.symm u
  unfold Speed at v
  rw [← neg_sub, mul_neg] at v
  exact (not_lt_of_ge g) (neg_pos.mp v)

lemma pair_linear {a b : ℝ} (h : ¬ ((0 < a ∧ b < 0) ∨ (0 < b ∧ a < 0))) :
    rel a + rel b = rel (a+b) := by
  rcases le_total 0 a with ha|ha
  · rcases le_total 0 b with hb|hb
    · rw [rel_of_nonneg ha,rel_of_nonneg hb,rel_of_nonneg (add_nonneg ha hb)]
    · rcases ha.eq_or_lt with he|he
      · rw [← he, rel_of_nonpos le_rfl,zero_add,zero_add]
      · have k := le_of_not_gt (fun t => h (.inl ⟨he,t⟩))
        rw [rel_of_nonneg ha,rel_of_nonneg k,rel_of_nonneg (add_nonneg ha k)]
  · rcases le_total b 0 with hb|hb
    · rw [rel_of_nonpos ha,rel_of_nonpos hb,rel_of_nonpos (add_nonpos ha hb),zero_add]
    · rcases hb.eq_or_lt with he|he
      · rw [← he,rel_of_nonpos le_rfl,add_zero,add_zero]
      · have k := le_of_not_gt (fun t => h (.inr ⟨he,t⟩))
        rw [rel_of_nonneg k,rel_of_nonneg hb,rel_of_nonneg (add_nonneg k hb)]

lemma center_sum (F : Frame D s r y w) (x t : ℝ) :
    D.v.center s.v x t + D.v.center r.v x t =
    D.v.center y.v x t + D.v.center w.v x t := by
  unfold Arm.center
  linarith only [F.sr.v x t, F.yw.v x t]

lemma axis_minus (F : Frame D s r y w) (a : AxisSum D s r y w)
    (bs : AxisB D s) (br : AxisB D r) (by₀ : AxisB D y) (bw : AxisB D w)
    (e : ℝ) (he : UnitDir e) :
    D.L e 0 = D.v.s *
      ((rel (D.v.center s.v e 0) + rel (D.v.center r.v e 0)) -
       (rel (D.v.center y.v e 0) + rel (D.v.center w.v e 0))) := by
  have m (u : Site) : D.v.neg u.v e 0 0 = D.v.s * rel (D.v.center u.v e 0) := by
    rw [Arm.neg,mul_zero,zero_div,sub_zero]
  have H := F.hs.minus e 0
  have J := F.hr.minus e 0
  have K := F.hy.minus e 0
  have P := F.hw.minus e 0
  simp only [Pi.zero_apply,m,bs e he,br e he,by₀ e he,bw e he] at H J K P
  linear_combination H + J - K - P + F.sr.r e 0 - F.yw.r e 0 + a e he

lemma unit_abs {e : ℝ} (he : UnitDir e) (p q : Row) (i : Arm) :
    |i.center p e 0 - i.center q e 0| = |p.x - q.x| := by
  rcases he with rfl|rfl
  · simp [Arm.center,Row.at2]
  · rw [show i.center p (-1) 0 - i.center q (-1) 0 = -(p.x-q.x) by
      unfold Arm.center Row.at2
      ring,abs_neg]

lemma axis_value (D : Model) (e : ℝ) :
    D.L e 0 = 2 * max (D.X.x*e) (D.Z.x*e) := by simp [Model.L,Row.at2]

lemma axis_ge (D : Model) :
    0 ≤ D.L 1 0 + D.L (-1) 0 := by
  rw [axis_value,axis_value]
  linarith only [le_max_left (D.X.x*1) (D.Z.x*1),le_max_left (D.X.x*(-1)) (D.Z.x*(-1))]

lemma axis_nonzero (D : Model) :
    (0 < D.L 1 0 ∨ 0 < D.L (-1) 0) ∨ (D.L 1 0 < 0 ∨ D.L (-1) 0 < 0) := by
  by_contra! h
  rw [axis_value,axis_value] at h
  have hx : D.X.x = 0 := by
    linarith only [h.1.1,h.1.2,le_max_left (D.X.x*1) (D.Z.x*1),le_max_left (D.X.x*(-1)) (D.Z.x*(-1))]
  have hz : D.Z.x = 0 := by
    linarith only [h.1.1,h.1.2,le_max_right (D.X.x*1) (D.Z.x*1),le_max_right (D.X.x*(-1)) (D.Z.x*(-1))]
  exact D.ind (by simp [Row.det,hx,hz])

theorem slope (F : Frame D s r y w) (a : AxisSum D s r y w)
    (bs : AxisB D s) (br : AxisB D r) (by₀ : AxisB D y) (bw : AxisB D w) :
    Speed D.v.s (s.v.x - r.v.x) (y.v.x - w.v.x) ∧
    (Cut D s r ∨ Cut D y w) ∧ 0 < D.L 1 0 + D.L (-1) 0 := by
  have m := axis_minus F a bs br by₀ bw
  have pos (e : ℝ) (he : UnitDir e) (hp : 0 < D.L e 0) :
      Speed D.v.s (s.v.x - r.v.x) (y.v.x - w.v.x) := by
    rw [m e he] at hp
    have v := compare_pair (center_sum F e 0) hp
    unfold Speed at *
    rwa [unit_abs he,unit_abs he] at v
  have neg (e : ℝ) (he : UnitDir e) (hp : D.L e 0 < 0) :
      D.v.s * (|s.v.x-r.v.x| - |y.v.x-w.v.x|) < 0 := by
    rw [m e he,← neg_sub, mul_neg] at hp
    have v := compare_pair (center_sum F e 0).symm (neg_neg_iff_pos.mp hp)
    unfold Speed at v
    rwa [unit_abs he,unit_abs he,← neg_sub,mul_neg,neg_pos] at v
  have ex : 0 < D.L 1 0 ∨ 0 < D.L (-1) 0 := by
    rcases axis_nonzero D with h|h
    · exact h
    · rcases h with h|h
      · right
        linarith only [axis_ge D,h]
      · left
        linarith only [axis_ge D,h]
  obtain ⟨e,he,hp⟩ : ∃ e, UnitDir e ∧ 0 < D.L e 0 := by
    rcases ex with p|p
    · exact ⟨1,.inl rfl,p⟩
    · exact ⟨-1,.inr rfl,p⟩
  have v := pos e he hp
  refine ⟨v,?_,?_⟩
  · by_contra! h
    have c := pair_linear (a := D.v.center s.v e 0) (b := D.v.center r.v e 0)
      (fun k => h.1 ⟨e,he,k⟩)
    have d := pair_linear (a := D.v.center y.v e 0) (b := D.v.center w.v e 0)
      (fun k => h.2 ⟨e,he,k⟩)
    rw [m e he,c,d,center_sum F,sub_self,mul_zero] at hp
    exact lt_irrefl _ hp
  · have p : 0 ≤ D.L 1 0 := le_of_not_gt fun h => lt_asymm v (neg 1 (.inl rfl) h)
    have q : 0 ≤ D.L (-1) 0 := le_of_not_gt fun h => lt_asymm v (neg (-1) (.inr rfl) h)
    rcases ex with h|h
    · exact add_pos_of_pos_of_nonneg h q
    · exact add_pos_of_nonneg_of_pos p h

end MaxFive.TwinDup.CaseZero
end
end

/- TwinDupBasic -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

def sw (M : Bi) : Bi := fun x y => M y x

lemma Row.at2_neg (p : Row) (x y : ℝ) : p.at2 (-x) (-y) = -p.at2 x y := by
  unfold Row.at2;ring

@[simp] lemma Row.at2_x (p : Row) : p.at2 1 0 = p.x := by simp [Row.at2]
@[simp] lemma Row.at2_y (p : Row) : p.at2 0 1 = p.y := by simp [Row.at2]
@[simp] lemma Row.swap_at2 (p : Row) (x y : ℝ) : p.swap.at2 x y = p.at2 y x := by
  simp [Row.swap,Row.at2,add_comm]

lemma Row.ext {p q : Row} (hx : p.x=q.x) (hy : p.y=q.y) : p=q := by
  cases p;cases q;congr

lemma BiCont.sw {K : Bi} (h : BiCont K) : BiCont (sw K) :=
  (show Continuous (fun p : ℝ × ℝ => K p.1 p.2) from h).comp continuous_swap

def Arm.swap (a : Arm) : Arm :=
  ⟨a.s,a.θ,a.b.swap,sw a.K,a.sign,a.lo,a.hi,fun x y => a.even y x,a.cont.sw⟩

def Model.swap (D : Model) : Model where
  u := D.v.swap
  v := D.u.swap
  X := D.X.swap
  Z := D.Z.swap
  H := sw D.H
  kt := sw D.kt
  kn := sw D.kn
  ap := D.ap.swap
  am := D.am.swap
  r := D.r.swap
  t := D.t.swap
  n := D.n.swap
  ind := fun e => D.ind (by simp only [Row.det,Row.swap] at e ⊢;linarith only [e])
  free := fun e => D.free (by simp only [Arm.swap,Row.det,Row.swap] at e ⊢;linarith only [e])
  h_even := fun x y => D.h_even y x
  t_even := fun x y => D.t_even y x
  n_even := fun x y => D.n_even y x
  t_cont := D.t_cont.sw
  n_cont := D.n_cont.sw

def Site.swap (z : Site) : Site := ⟨z.v.swap,z.u.swap,z.r.swap,z.t.swap,z.n.swap,z.T,z.N⟩

variable {D : Model} {z w : Site} {M : Bi}

theorem Model.Exact.swap (h : D.Exact) : D.swap.Exact := fun x y => h y x

lemma Model.L_swap (D : Model) : sw D.L = D.swap.L := by
  funext x y; simp [Model.L,Model.swap,sw]

lemma Model.A_swap (D : Model) (z : Site) (x y : ℝ) :
    D.swap.A z.swap x y = D.A z y x := by simp [Model.A,Model.swap,Site.swap,sw]

lemma Model.B_swap (D : Model) (z : Site) (x y : ℝ) :
    D.swap.B z.swap x y = D.B z y x := by simp [Model.B,Model.swap,Site.swap,sw]

lemma Model.f_swap (D : Model) (z : Site) (x y : ℝ) :
    D.swap.f z.swap x y = D.f z y x := by rw [Model.f,Model.A_swap,Model.B_swap];rfl

theorem Fit.swap (h : Fit D z M) : Fit D.swap z.swap (sw M) := by
  refine ⟨h.ht,h.hn,fun x y => ?_,fun x y => ?_,fun x y => ?_⟩
  · rw [Model.A_swap]
    simp only [Model.swap,Site.swap,Arm.swap,Arm.pos,Arm.center,Row.swap_at2,sw]
    rw [h.plus]
    simp only [Arm.pos,Arm.center]
    ring
  · rw [Model.B_swap]
    simp only [Model.swap,Site.swap,Arm.swap,Arm.neg,Arm.center,Row.swap_at2,sw]
    rw [h.minus]
    simp only [Arm.neg,Arm.center]
    ring
  · rw [Model.f_swap,h.bal]
    simp only [Model.swap,Site.swap,Arm.swap,Arm.term,Arm.center,Row.swap_at2,sw]
    exact add_comm _ _

theorem Fit.swapL (h : Fit D z D.L) : Fit D.swap z.swap D.swap.L := by
  rw [← D.L_swap];exact h.swap

theorem Pair.swap (h : Pair D z w) : Pair D.swap z.swap w.swap := by
  constructor <;> intro x y <;> simp only [Model.swap,Site.swap,Arm.swap,Row.swap_at2]
  · exact h.v _ _
  · exact h.u _ _
  · exact h.r _ _
  · exact h.t _ _
  · exact h.n _ _

theorem Pair.symm (h : Pair D z w) : Pair D w z := by
  constructor <;> intro x y <;> rw [add_comm]
  · exact h.u _ _
  · exact h.v _ _
  · exact h.r _ _
  · exact h.t _ _
  · exact h.n _ _

theorem Dual.swap (h : Dual z) : Dual z.swap := h

theorem Dry.swap (h : Dry D z) : Dry D.swap z.swap := by
  intro x y;rw [Model.f_swap, h]

lemma Model.A_nonneg (D : Model) (z : Site) (x y : ℝ) : 0 ≤ D.A z x y := by
  rw [Model.A];split
  · exact rel_nonneg _
  · exact le_rfl

lemma Model.B_nonneg (D : Model) (z : Site) (x y : ℝ) : 0 ≤ D.B z x y := by
  rw [Model.B];split
  · exact rel_nonneg _
  · exact le_rfl

lemma Model.f_nonneg (D : Model) (z : Site) (x y : ℝ) : 0 ≤ D.f z x y := by
  exact add_nonneg (D.A_nonneg z x y) (D.B_nonneg z x y)

lemma Model.A_zero (D : Model) (h : 0 < z.T) (x y : ℝ) : D.A z x y = 0 := ite_eq_right h.ne'
lemma Model.B_zero (D : Model) (h : 0 < z.N) (x y : ℝ) : D.B z x y = 0 := ite_eq_right h.ne'

lemma Dual.dry (h : Dual z) (D : Model) : Dry D z := by
  intro x y;rw [Model.f,D.A_zero h.1,D.B_zero h.2,zero_add]

lemma Dry.A (h : Dry D z) (x y : ℝ) : D.A z x y = 0 := by
  have e := h x y
  rw [Model.f] at e
  linarith only [e,D.A_nonneg z x y,D.B_nonneg z x y]

lemma Dry.B (h : Dry D z) (x y : ℝ) : D.B z x y = 0 := by
  have e := h x y
  rw [Model.f] at e
  linarith only [e,D.A_nonneg z x y,D.B_nonneg z x y]

end MaxFive.TwinDup
end
end

/- CaseZeroCompare -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.CaseZero

variable {D : Model} {s r y w z q : Site}

theorem Frame.swapped (F : Frame D s r y w) : Frame D.swap s.swap r.swap y.swap w.swap :=
  ⟨F.hs.swapL,F.hr.swap,F.hy.swap,F.hw.swap,F.sr.swap,F.yw.swap⟩

structure Flat (D : Model) (s r y w : Site) : Prop where
  sr : s.u.x = r.u.x
  yw : y.u.x = w.u.x
  bs : AxisB D s
  br : AxisB D r
  by₀ : AxisB D y
  bw : AxisB D w

lemma Flat.common (a : Flat D s r y w) (F : Frame D s r y w) : s.u.x = y.u.x := by
  have h := F.sr.u 1 0
  have k := F.yw.u 1 0
  simp only [Row.at2_x] at h k
  linarith only [h,k,a.sr,a.yw]

lemma Flat.sum (a : Flat D s r y w) (F : Frame D s r y w) : AxisSum D s r y w := by
  intro e _
  simp only [Arm.neg,Arm.center,Row.at2,mul_zero,add_zero,← a.sr,← a.yw,a.common F]

lemma Flat.speed (a : Flat D s r y w) (F : Frame D s r y w) :
    Speed D.v.s (s.v.x-r.v.x) (y.v.x-w.v.x) :=
  (slope F (a.sum F) a.bs a.br a.by₀ a.bw).1

lemma Flat.gain (a : Flat D s r y w) (F : Frame D s r y w) :
    0 < D.L 1 0 + D.L (-1) 0 :=
  (slope F (a.sum F) a.bs a.br a.by₀ a.bw).2.2

lemma order_axis {i : Arm} {p q m n : Row} (h : ∀ x t, p.at2 x t + q.at2 x t =
    m.at2 x t + n.at2 x t) (h₁ : p.y = q.y) (h₂ : m.y = n.y)
    (v : Speed i.s (p.x-q.x) (m.x-n.x)) (x t k : ℝ) :
    i.s * rel (i.center m x t + k) + i.s * rel (i.center n x t + k) ≤
      i.s * rel (i.center p x t + k) + i.s * rel (i.center q x t + k) := by
  apply order_pair
  · unfold Arm.center
    linarith only [h x t]
  · have e (u w : Row) (hw : u.y = w.y) :
        i.center u x t + k - (i.center w x t + k) = (u.x-w.x)*x := by
      unfold Arm.center Row.at2
      rw [hw];ring
    rw [e _ _ h₁,e _ _ h₂,abs_mul,abs_mul,← sub_mul,← mul_assoc]
    exact mul_nonneg (le_of_lt v) (abs_nonneg _)

lemma order_heads (F : Frame D s r y w) (a : Flat D s r y w)
    (b : Flat D.swap s.swap r.swap y.swap w.swap) (x t : ℝ) :
    (D.u.neg y.u x t x + D.u.neg w.u x t x ≤ D.u.neg s.u x t x + D.u.neg r.u x t x) ∧
    (D.v.neg y.v x t t + D.v.neg w.v x t t ≤ D.v.neg s.v x t t + D.v.neg r.v x t t) ∧
    (D.u.pos y.u x t x + D.u.pos w.u x t x ≤ D.u.pos s.u x t x + D.u.pos r.u x t x) ∧
    (D.v.pos y.v x t t + D.v.pos w.v x t t ≤ D.v.pos s.v x t t + D.v.pos r.v x t t) := by
  have ov := order_axis (i := D.v) (fun x t => (F.sr.v x t).trans (F.yw.v x t).symm)
    b.sr b.yw (a.speed F) x t
  have ou := order_axis (i := D.swap.v) (fun x t =>
    (F.swapped.sr.v x t).trans (F.swapped.yw.v x t).symm) a.sr a.yw (b.speed F.swapped) t x
  simp only [Model.swap,Site.swap,Arm.swap,Arm.center,Row.swap_at2,sw] at ou
  simp only [Arm.neg,Arm.pos,sub_eq_add_neg]
  exact ⟨ou (-(D.u.s*x/2)),ov (-(D.v.s*t/2)),ou _,ov _⟩

lemma negative (D : Model) : ∃ x t, D.L x t < 0 := by
  let d := D.X.det D.Z
  refine ⟨(D.X.y - D.Z.y)*d,(D.Z.x-D.X.x)*d,?_⟩
  have hd : -(d*d) < 0 := neg_neg_of_pos (mul_self_pos.mpr D.ind)
  rw [Model.L]
  apply mul_neg_of_pos_of_neg (by norm_num)
  apply max_lt
  · convert hd using 1
    unfold Row.at2 d Row.det;ring
  · convert hd using 1
    unfold Row.at2 d Row.det;ring

lemma compare (F : Frame D s r y w) (a : Flat D s r y w)
    (b : Flat D.swap s.swap r.swap y.swap w.swap)
    (h : (∀ x t, D.A s x t + D.A r x t ≤ D.A y x t + D.A w x t) ∨
        (0 < y.N ∧ 0 < w.N)) : False := by
  obtain ⟨x,t,hp⟩ := negative D
  obtain ⟨u,v,k,l⟩ := order_heads F a b x t
  rcases h with h|h
  · have j := F.hr.plus x t
    have m := F.hy.plus x t
    have n := F.hw.plus x t
    simp only [Pi.zero_apply] at j m n
    linarith only [hp,k,l,h x t,F.hs.plus x t,j,m,n,F.sr.r x t,F.yw.r x t]
  · have j := F.hr.minus x t
    have m := F.hy.minus x t
    have n := F.hw.minus x t
    simp only [Pi.zero_apply,D.B_zero h.1,D.B_zero h.2] at j m n
    linarith only [hp,u,v,F.hs.minus x t,j,m,n,F.sr.r x t,F.yw.r x t,
      D.B_nonneg s x t,D.B_nonneg r x t]

lemma compare_t (F : Frame D s r y w) (a : Flat D s r y w)
    (b : Flat D.swap s.swap r.swap y.swap w.swap)
    (ht : s.T=0 ∧ r.T=0 ∧ y.T=0 ∧ w.T=0) (e : s.t = r.t) : False := by
  apply compare F a b
  left
  intro x t
  simp only [Model.A,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2,ite_true,e]
  have h := F.sr.t x t
  rw [e] at h
  rw [rel_pair,rel_pair]
  have k : -(D.kt x t + r.t.at2 x t) + -(D.kt x t + r.t.at2 x t) =
      -(D.kt x t + y.t.at2 x t) + -(D.kt x t + w.t.at2 x t) := by
    linarith only [h,F.yw.t x t]
  rw [k,sub_self,zero_div,abs_zero]
  exact add_le_add le_rfl (max_le_max le_rfl (abs_nonneg _))

end MaxFive.TwinDup.CaseZero

namespace MaxFive.TwinDup
open CaseZero

theorem case_dual_axis {D : Model} {s r y w : Site}
    (hs : Fit D s D.L) (hr : Fit D r 0) (hy : Fit D y 0) (hw : Fit D w 0)
    (hsr : Pair D s r) (hyw : Pair D y w)
    (a : ∀ z : Site, z = s ∨ z = r ∨ z = y ∨ z = w →
      z.u.x = 0 ∧ z.v.y = 0 ∧ D.f z 1 0 = 0 ∧ D.f z (-1) 0 = 0 ∧
      D.f z 0 1 = 0 ∧ D.f z 0 (-1) = 0)
    (h : (0 < s.T ∧ 0 < r.T) ∨ (0 < y.N ∧ 0 < w.N)) : False := by
  have as₀ := a s (.inl rfl)
  have ar := a r (.inr (.inl rfl))
  have ay := a y (.inr (.inr (.inl rfl)))
  have aw := a w (.inr (.inr (.inr rfl)))
  have be (z : Site) (x t : ℝ) (hf : D.f z x t = 0) : D.B z x t = 0 := by
    rw [Model.f] at hf
    linarith only [D.A_nonneg z x t,D.B_nonneg z x t,hf]
  have ab (z : Site) (hz : z = s ∨ z = r ∨ z = y ∨ z = w) :
      AxisB D z ∧ AxisB D.swap z.swap := by
    obtain ⟨_,_,p,q,m,n⟩ := a z hz
    constructor
    · rintro e (rfl|rfl)
      · exact be _ _ _ p
      · exact be _ _ _ q
    · intro e he
      rw [Model.B_swap]
      rcases he with rfl|rfl
      · exact be _ _ _ m
      · exact be _ _ _ n
  have bs := ab s (.inl rfl)
  have br := ab r (.inr (.inl rfl))
  have by₀ := ab y (.inr (.inr (.inl rfl)))
  have bw := ab w (.inr (.inr (.inr rfl)))
  apply CaseZero.compare (D := D) (s := s) (r := r) (y := y) (w := w)
    ⟨hs,hr,hy,hw,hsr,hyw⟩
    ⟨as₀.1.trans ar.1.symm,ay.1.trans aw.1.symm,bs.1,br.1,by₀.1,bw.1⟩
    ⟨as₀.2.1.trans ar.2.1.symm,ay.2.1.trans aw.2.1.symm,bs.2,br.2,by₀.2,bw.2⟩
  rcases h with h|h
  · left
    intro x t
    rw [D.A_zero h.1,D.A_zero h.2,zero_add]
    exact add_nonneg (D.A_nonneg _ _ _) (D.A_nonneg _ _ _)
  · exact .inr h

end MaxFive.TwinDup
end
end

/- TwinDupAxis -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

variable {D : Model} {z w : Site} {M : Bi}

lemma clip_nonneg (x : ℝ) : 0 ≤ clip x := le_max_left _ _
lemma clip_le (x : ℝ) : clip x ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma clip_mono {x y : ℝ} (h : x ≤ y) : clip x ≤ clip y :=
  max_le_max le_rfl (min_le_min le_rfl (add_le_add_right h _))

lemma clip_top {x : ℝ} (h : 1/2 ≤ x) : clip x = 1 := by
  rw [clip,min_eq_left (by linarith only [h]),max_eq_right zero_le_one]

lemma clip_bot {x : ℝ} (h : x ≤ -1/2) : clip x = 0 := by
  rw [clip,max_eq_left ((min_le_right _ _).trans (by linarith only [h]))]

lemma clip_mid {x : ℝ} (h : |x| ≤ 1/2) : clip x = 1/2+x := by
  obtain ⟨a,b⟩ := abs_le.mp h
  rw [clip,min_eq_right (by linarith only [b]),max_eq_right (by linarith only [a])]

lemma step_pos {w : ℝ} (hw : 0 < w) (k : ℝ) : step w k = w * clip (k/w) := by
  rcases le_total (1/2) (k/w) with h|h
  · have b := (le_div_iff₀ hw).mp h
    rw [step,clip_top h,rel_of_nonneg (by linarith only [b,hw] : 0 ≤ k+w/2),
      rel_of_nonneg (by linarith only [b] : 0 ≤ k-w/2)];ring
  rcases le_total (k/w) (-1/2) with l|l
  · have b := (div_le_iff₀ hw).mp l
    rw [step,clip_bot l,rel_of_nonpos (by linarith only [b] : k+w/2 ≤ 0),
      rel_of_nonpos (by linarith only [b,hw] : k-w/2 ≤ 0)];ring
  have a := (le_div_iff₀ hw).mp l
  have b := (div_le_iff₀ hw).mp h
  rw [step,clip_mid (abs_le.mpr ⟨by linarith only [l],h⟩),rel_of_nonneg (by linarith only [a] : 0 ≤ k+w/2),
    rel_of_nonpos (by linarith only [b] : k-w/2 ≤ 0),mul_add,mul_div_cancel₀ _ hw.ne'];ring

lemma step_eq (w k : ℝ) : step w k = w * clip (k/|w|) := by
  rcases lt_trichotomy w 0 with h|h|h
  · have e := step_pos (neg_pos.mpr h) k
    rw [step,neg_div,sub_neg_eq_add,← sub_eq_add_neg k] at e
    rw [step,abs_of_neg h]
    linarith only [e]
  · rw [h,step];simp
  rw [abs_of_pos h];exact step_pos h k

lemma Arm.term_eq (i : Arm) (p : Row) (x y w : ℝ) :
    i.term p x y w = w * (i.rho p x y w - i.θ) := by
  rw [Arm.term,step_eq,Arm.rho];ring

lemma Fit.rho (h : Fit D z M) (x y : ℝ) : D.f z x y =
    x * (D.u.rho z.u x y x - D.u.θ) + y * (D.v.rho z.v x y y - D.v.θ) := by
  rw [h.bal,Arm.term_eq,Arm.term_eq]

lemma Fit.axis_clip (h : Fit D z M) :
    D.f z 1 0 = clip (D.u.K 1 0 + z.u.x) - D.u.θ ∧
    D.f z (-1) 0 = D.u.θ - clip (D.u.K 1 0 - z.u.x) := by
  have e : D.u.K (-1) 0 = D.u.K 1 0 := by simpa using D.u.even 1 0
  rw [h.rho,h.rho]
  simp only [Arm.rho,Arm.center,Row.at2,e,mul_zero,zero_mul,mul_one,mul_neg,abs_neg,
    abs_one,div_one,add_zero,neg_one_mul,one_mul,sub_eq_add_neg]
  constructor
  · trivial
  · ring

lemma Fit.axis (h : Fit D z M) :
    D.f z 1 0 = min (1-D.u.θ) (z.u.x + (D.u.K 1 0+1/2-D.u.θ)) ∧
    D.f z (-1) 0 = min D.u.θ (z.u.x - (D.u.K 1 0+1/2-D.u.θ)) := by
  obtain ⟨a,b⟩ := h.axis_clip
  have l : 0 < clip (D.u.K 1 0 + z.u.x) := by
    linarith only [a,D.f_nonneg z 1 0,D.u.lo]
  have r : clip (D.u.K 1 0 - z.u.x) < 1 := by
    linarith only [b,D.f_nonneg z (-1) 0,D.u.hi]
  rw [clip] at l r a b
  have l₁ := (lt_max_iff.mp l).resolve_left (lt_irrefl _)
  have r₁ := (min_lt_iff.mp (max_lt_iff.mp r).2).resolve_left (lt_irrefl _)
  rw [max_eq_right l₁.le] at a
  rw [min_eq_right r₁.le] at b
  constructor
  · rcases le_total 1 (1/2+(D.u.K 1 0+z.u.x)) with g|g
    · rw [min_eq_left g] at a
      rw [min_eq_left (by linarith only [g])];exact a
    · rw [min_eq_right g] at a
      rw [min_eq_right (by linarith only [g])];linarith only [a]
  · rcases le_total 0 (1/2+(D.u.K 1 0-z.u.x)) with g|g
    · rw [max_eq_right g] at b
      rw [min_eq_right (by linarith only [g])];linarith only [b]
    · rw [max_eq_left g] at b
      rw [min_eq_left (by linarith only [g])];linarith only [b]

lemma Fit.axis_nonneg (h : Fit D z M) : |D.u.K 1 0+1/2-D.u.θ| ≤ z.u.x := by
  obtain ⟨a,b⟩ := h.axis
  have l := (le_min_iff.mp ((D.f_nonneg z 1 0).trans_eq a)).2
  have r := (le_min_iff.mp ((D.f_nonneg z (-1) 0).trans_eq b)).2
  rw [abs_le];constructor <;> linarith only [l,r]

lemma Dry.axis (dry : Dry D z) (h : Fit D z M) :
    z.u.x=0 ∧ D.u.K 1 0=D.u.θ-1/2 := by
  obtain ⟨a,b⟩ := h.axis
  rw [dry] at a b
  have l := min_choice (1-D.u.θ) (z.u.x + (D.u.K 1 0+1/2-D.u.θ))
  have r := min_choice D.u.θ (z.u.x - (D.u.K 1 0+1/2-D.u.θ))
  rcases l with l|l
  · exact False.elim (by linarith only [l,a,D.u.hi])
  rcases r with r|r
  · exact False.elim (by linarith only [r,b,D.u.lo])
  constructor <;> linarith only [l,a,r,b]

end MaxFive.TwinDup
end
end

/- TwinDupPaired -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup


variable {D : Model} {s r y w z : Site} {M N : Bi}

lemma Pair.clear_axis (h : Pair D s r) (hs : Fit D s M) (hr : Fit D r N)
    (b : D.u.b.x=0) :
    s.u.x = 0 ∧ r.u.x = 0 := by
  have p := h.u 1 0
  rw [Row.at2_x,Row.at2_x,Row.at2_x,b] at p
  have a := (abs_nonneg _).trans hs.axis_nonneg
  have c := (abs_nonneg _).trans hr.axis_nonneg
  constructor <;> linarith only [p,a,c]

lemma Pair.vanish_axis (h : Pair D s r) (hs : Fit D s M) (hr : Fit D r N)
    (ds : Dual s) (dr : Dual r) :
    D.u.b.x=0 := by
  have p := h.u 1 0
  rw [Row.at2_x,Row.at2_x,Row.at2_x,((ds.dry D).axis hs).1,((dr.dry D).axis hr).1,
    zero_add] at p
  exact p.symm

lemma Fit.axis_blank (h : Fit D z M) (e : z.u.x=0) :
    D.f z 1 0=0 ∧ D.f z (-1) 0=0 := by
  obtain ⟨p,q⟩ := h.axis_clip
  rw [e,add_zero] at p
  rw [e,sub_zero] at q
  constructor <;> linarith only [p,q,D.f_nonneg z 1 0,D.f_nonneg z (-1) 0]

lemma Fit.axes_blank (h : Fit D z M) (e : z.u.x=0) (f : z.v.y=0) :
    z.u.x=0 ∧ z.v.y=0 ∧ D.f z 1 0=0 ∧ D.f z (-1) 0=0 ∧
      D.f z 0 1=0 ∧ D.f z 0 (-1)=0 := by
  have a := h.axis_blank e
  have b := h.swap.axis_blank f
  rw [Model.f_swap,Model.f_swap] at b
  exact ⟨e,f,a.1,a.2,b⟩

theorem case_doubled (hs : Fit D s D.L) (hr : Fit D r 0) (hy : Fit D y 0) (hw : Fit D w 0)
    (hsr : Pair D s r) (hyw : Pair D y w) (h : (Dual s ∧ Dual r) ∨ (Dual y ∧ Dual w)) :
    False := by
  have b : D.u.b.x=0 ∧ D.swap.u.b.x=0 := by
    rcases h with ⟨p,q⟩|⟨p,q⟩
    · exact ⟨hsr.vanish_axis hs hr p q,hsr.swap.vanish_axis hs.swap hr.swap p.swap q.swap⟩
    · exact ⟨hyw.vanish_axis hy hw p q,hyw.swap.vanish_axis hy.swap hw.swap p.swap q.swap⟩
  obtain ⟨p,q⟩ := hsr.clear_axis hs hr b.1
  obtain ⟨t,u⟩ := hyw.clear_axis hy hw b.1
  obtain ⟨p',q'⟩ := hsr.swap.clear_axis hs.swap hr.swap b.2
  obtain ⟨t',u'⟩ := hyw.swap.clear_axis hy.swap hw.swap b.2
  apply case_dual_axis hs hr hy hw hsr hyw
  · rintro z (rfl|rfl|rfl|rfl)
    · exact hs.axes_blank p p'
    · exact hr.axes_blank q q'
    · exact hy.axes_blank t t'
    · exact hw.axes_blank u u'
  · exact h.imp (fun h => ⟨h.1.1,h.2.1⟩) (fun h => ⟨h.1.2,h.2.2⟩)


end MaxFive.TwinDup
end
end

/- TwinDupDry -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

variable {D : Model} {z w : Site} {M : Bi}

theorem BiCont.slope {K : Bi} (k : BiCont K) : Continuous (fun y : ℝ => K 1 y) :=
  (show Continuous (fun p : ℝ × ℝ => K p.1 p.2) from k).comp
    (continuous_const.prodMk continuous_id)

lemma Arm.near_mid (i : Arm) (p : Row) (hi : i.K 1 0 = i.θ-1/2) :
    ∀ᶠ y : ℝ in 𝓝 0,
      |i.K 1 y + p.y*y| < 1/2 ∧ |i.K 1 y - p.y*y| < 1/2 := by
  have c := i.cont.slope
  have d : Continuous (fun y : ℝ => p.y*y) := continuous_const.mul continuous_id
  have b : |i.K 1 0| < 1/2 := by rw [hi,abs_lt];constructor <;> linarith only [i.hi,i.lo]
  exact ((c.add d).abs.continuousAt.eventually_lt_const (by simpa using b)).and
    ((c.sub d).abs.continuousAt.eventually_lt_const (by simpa using b))

lemma Arm.near_rho (i : Arm) (p : Row) (hp : p.x = 0) (hi : i.K 1 0 = i.θ-1/2) :
    ∀ᶠ y : ℝ in 𝓝 0,
      i.rho p 1 y 1 = 1/2+(i.K 1 y + p.y*y) ∧
      i.rho p (-1) (-y) (-1) = 1/2+(i.K 1 y - p.y*y) := by
  filter_upwards [i.near_mid p hi] with y h
  simp only [Arm.rho,Arm.center,Row.at2,hp,zero_mul,zero_add,abs_neg,abs_one,div_one,
    i.even 1 y,mul_neg,neg_zero,← sub_eq_add_neg]
  rw [zero_sub,← sub_eq_add_neg]
  exact ⟨clip_mid h.1.le,clip_mid h.2.le⟩

lemma Fit.near (h : Fit D z M) (hp : z.u.x=0) (hi : D.u.K 1 0=D.u.θ-1/2) :
    ∀ᶠ y : ℝ in 𝓝 0,
      D.f z 1 y = D.u.K 1 y+1/2-D.u.θ + y*(z.u.y+D.v.rho z.v 1 y y-D.v.θ) ∧
      D.f z (-1) (-y) = -(D.u.K 1 y+1/2-D.u.θ) +
        y*(z.u.y-D.v.rho z.v (-1) (-y) (-y)+D.v.θ) := by
  filter_upwards [D.u.near_rho z.u hp hi] with y e
  rw [h.rho,h.rho,e.1,e.2]
  constructor <;> ring

lemma Dry.near (dry : Dry D z) (h : Fit D z M) :
    ∀ᶠ y : ℝ in 𝓝[≠] 0,
      D.v.rho z.v 1 y y - D.v.rho z.v (-1) (-y) (-y) = -2*z.u.y ∧
      y * (D.v.rho z.v 1 y y + D.v.rho z.v (-1) (-y) (-y) - 2*D.v.θ) =
        -2*(D.u.K 1 y + 1/2 - D.u.θ) := by
  obtain ⟨hp,hi⟩ := dry.axis h
  have hn : ∀ᶠ y : ℝ in 𝓝[≠] 0, y ≠ 0 := eventually_mem_nhdsWithin
  filter_upwards [hn,(h.near hp hi).filter_mono nhdsWithin_le_nhds] with y hn e
  obtain ⟨p,n⟩ := e
  rw [dry] at p n
  constructor
  · apply mul_left_cancel₀ hn
    linarith only [p,n]
  · linarith only [p,n]

end MaxFive.TwinDup
end
end

/- TwinDupSigns -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

variable {D : Model} {z w : Site} {M : Bi}

variable {M' : Bi}

lemma Dry.vy (d : Dry D z) (h : Fit D z M) : z.v.y=0 := (d.swap.axis h.swap).1
lemma Dry.vk (d : Dry D z) (h : Fit D z M) : D.v.K 0 1 = D.v.θ-1/2 :=
  (d.swap.axis h.swap).2

lemma Arm.ncenter (i : Arm) (p : Row) (x y : ℝ) :
    i.center p (-x) (-y) = i.K x y - p.at2 x y := by
  rw [Arm.center,i.even x y,p.at2_neg,sub_eq_add_neg]

lemma Arm.slope_pos (i : Arm) (p : Row) :
    Continuous (fun y : ℝ => i.center p 1 y) := by
  unfold Arm.center Row.at2
  exact i.cont.slope.add (continuous_const.add (continuous_const.mul continuous_id))

lemma Arm.slope_neg (i : Arm) (p : Row) :
    Continuous (fun y : ℝ => i.center p (-1) (-y)) := by
  simp_rw [Arm.ncenter,Row.at2]
  exact i.cont.slope.sub (continuous_const.add (continuous_const.mul continuous_id))

lemma Arm.ends (i : Arm) (p : Row) :
    ∀ᶠ y : ℝ in 𝓝[≠] 0,
      (0 < i.K 1 0+p.x → i.rho p 1 y y=1) ∧
      (i.K 1 0+p.x < 0 → i.rho p 1 y y=0) ∧
      (0 < i.K 1 0-p.x → i.rho p (-1) (-y) (-y)=1) ∧
      (i.K 1 0-p.x < 0 → i.rho p (-1) (-y) (-y)=0) := by
  have h (f : ℝ → ℝ) (hf : Continuous f) :
      ∀ᶠ y : ℝ in 𝓝[≠] 0, (0 < f 0 → clip (f y / |y|)=1) ∧
        (f 0 < 0 → clip (f y / |y|)=0) := by
    have hne : ∀ᶠ y : ℝ in 𝓝[≠] 0, y ≠ 0 := eventually_mem_nhdsWithin
    apply Eventually.and
    · by_cases c : 0 < f 0
      · have g : Continuous (fun y : ℝ => 1/2*|y|) := continuous_const.mul continuous_id.abs
        have e : ∀ᶠ y : ℝ in 𝓝 0, 1/2*|y| < f y :=
          g.continuousAt.eventually_lt hf.continuousAt (by simpa using c)
        filter_upwards [hne,e.filter_mono nhdsWithin_le_nhds] with y hn hy
        exact fun _ => clip_top ((le_div_iff₀ (abs_pos.mpr hn)).mpr hy.le)
      · exact Eventually.of_forall (fun _ bad => (c bad).elim)
    · by_cases c : f 0 < 0
      · have g : Continuous (fun y : ℝ => -1/2*|y|) := continuous_const.mul continuous_id.abs
        have e : ∀ᶠ y : ℝ in 𝓝 0, f y < -1/2*|y| :=
          hf.continuousAt.eventually_lt g.continuousAt (by simpa using c)
        filter_upwards [hne,e.filter_mono nhdsWithin_le_nhds] with y hn hy
        exact fun _ => clip_bot ((div_le_iff₀ (abs_pos.mpr hn)).mpr hy.le)
      · exact Eventually.of_forall (fun _ bad => (c bad).elim)
  filter_upwards [h _ (i.slope_pos p),h _ (i.slope_neg p)] with y hp hn
  have h₁ : i.center p 1 0 = i.K 1 0 + p.x := by rw [Arm.center,Row.at2_x]
  have h₂ : i.center p (-1) (-0) = i.K 1 0 - p.x := by rw [i.ncenter,Row.at2_x]
  rw [h₁] at hp
  rw [h₂] at hn
  simp only [Arm.rho,abs_neg]
  exact ⟨hp.1,hp.2,hn⟩

lemma Arm.endpoint (i : Arm) (p : Row) (hn : i.K 1 0 ≠ 0 ∨ p.x ≠ 0) :
    ∀ᶠ y : ℝ in 𝓝[≠] 0, i.rho p 1 y y=0 ∨ i.rho p 1 y y=1 ∨
      i.rho p (-1) (-y) (-y)=0 ∨ i.rho p (-1) (-y) (-y)=1 := by
  filter_upwards [i.ends p] with y h
  rcases lt_trichotomy (i.K 1 0+p.x) 0 with a|a|a
  · exact .inl (h.2.1 a)
  · rcases lt_trichotomy (i.K 1 0-p.x) 0 with b|b|b
    · exact .inr (.inr (.inl (h.2.2.2 b)))
    · rcases hn with e|e <;> exact (e (by linarith only [a,b])).elim
    · exact .inr (.inr (.inr (h.2.2.1 b)))
  exact .inr (.inl (h.1 a))

lemma rho_bounds (i : Arm) (p : Row) (x y w : ℝ) :
    0 ≤ i.rho p x y w ∧ i.rho p x y w ≤ 1 := ⟨clip_nonneg _,clip_le _⟩

lemma Dry.off_bound (d : Dry D z) (h : Fit D z M) : |z.u.y| ≤ 1/2 := by
  obtain ⟨y,e,_⟩ := (d.near h).exists
  obtain ⟨a,b⟩ := rho_bounds D.v z.v 1 y y
  obtain ⟨c,f⟩ := rho_bounds D.v z.v (-1) (-y) (-y)
  rw [abs_le];constructor <;> linarith only [e,a,b,c,f]

lemma Dry.off_sign (d : Dry D z) (h : Fit D z M) :
    (0 ≤ z.v.x → z.u.y ≤ 0) ∧ (z.v.x ≤ 0 → 0 ≤ z.u.y) := by
  obtain ⟨y,e,_⟩ := (d.near h).exists
  rw [Arm.rho,Arm.rho,Arm.ncenter,Arm.center] at e
  simp only [Row.at2,d.vy h,zero_mul,add_zero,mul_one,abs_neg] at e
  constructor
  · intro hp
    have r := clip_mono (div_le_div_of_nonneg_right
      (show D.v.K 1 y - z.v.x ≤ D.v.K 1 y + z.v.x by linarith only [hp]) (abs_nonneg y))
    linarith only [r,e]
  · intro hn
    have r := clip_mono (div_le_div_of_nonneg_right
      (show D.v.K 1 y + z.v.x ≤ D.v.K 1 y - z.v.x by linarith only [hn]) (abs_nonneg y))
    linarith only [r,e]

lemma Dry.off_zero (d : Dry D z) (h : Fit D z M) : z.v.x = 0 ↔ z.u.y = 0 := by
  constructor
  · intro e
    exact le_antisymm ((d.off_sign h).1 e.ge) ((d.off_sign h).2 e.le)
  · intro e
    exact le_antisymm ((d.swap.off_sign h.swap).1 e.ge) ((d.swap.off_sign h.swap).2 e.le)

lemma Dry.off_large (d : Dry D z) (h : Fit D z M) (hn : z.v.x ≠ 0) : |D.v.K 1 0| ≤ |z.v.x| := by
  by_contra! e
  obtain ⟨y,⟨a,_⟩,b⟩ := ((d.near h).and (D.v.ends z.v)).exists
  apply hn
  apply (d.off_zero h).mpr
  rcases lt_abs.mp e with p|p
  · rw [b.1 (by linarith only [p,neg_le_abs z.v.x]),
        b.2.2.1 (by linarith only [p,le_abs_self z.v.x])] at a
    linarith only [a]
  · rw [b.2.1 (by linarith only [p,le_abs_self z.v.x]),
        b.2.2.2 (by linarith only [p,neg_le_abs z.v.x])] at a
    linarith only [a]

lemma Dry.off_strict (d : Dry D z) (h : Fit D z M) (hn : |D.v.K 1 0| < |z.v.x|) :
    |z.u.y| = 1/2 := by
  obtain ⟨y,⟨a,_⟩,b⟩ := ((d.near h).and (D.v.ends z.v)).exists
  rcases lt_abs.mp hn with p|p
  · rw [b.1 (by linarith only [p,neg_le_abs (D.v.K 1 0)]),
        b.2.2.2 (by linarith only [p,le_abs_self (D.v.K 1 0)])] at a
    rw [show z.u.y= -(1/2) by linarith only [a],abs_neg];norm_num
  · rw [b.2.1 (by linarith only [p,le_abs_self (D.v.K 1 0)]),
        b.2.2.1 (by linarith only [p,neg_le_abs (D.v.K 1 0)])] at a
    rw [show z.u.y= 1/2 by linarith only [a]];norm_num

end MaxFive.TwinDup
end
end

/- TwinDupCompare -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

variable {D : Model} {z w : Site} {M : Bi}


lemma Arm.sum_pos (i : Arm) (p : Row) (x y w : ℝ) :
    i.pos p x y w + i.pos p (-x) (-y) (-w) =
      i.s*(i.K x y + max |i.K x y| |p.at2 x y+i.s*w/2|) := by
  rw [Arm.pos,Arm.pos,Arm.center,Arm.center,i.even x y,Row.at2_neg,← mul_add,
    show i.K x y + -p.at2 x y + i.s*(-w)/2 = i.K x y - (p.at2 x y+i.s*w/2) by ring, add_assoc,rel_even]

lemma Arm.sum_neg (i : Arm) (p : Row) (x y w : ℝ) :
    i.neg p x y w + i.neg p (-x) (-y) (-w) =
      i.s*(i.K x y + max |i.K x y| |p.at2 x y-i.s*w/2|) := by
  rw [Arm.neg,Arm.neg,Arm.center,Arm.center,i.even x y,Row.at2_neg,← mul_add,
    show i.K x y + -p.at2 x y - i.s*(-w)/2 = i.K x y - (p.at2 x y-i.s*w/2) by ring,
    show i.K x y + p.at2 x y - i.s*w/2 = i.K x y + (p.at2 x y-i.s*w/2) by ring,
    rel_even]

lemma Fit.sum_pos (h : Fit D z M) (x y : ℝ) :
    M x y + M (-x) (-y) = 2 * D.H x y +
      D.u.s*(D.u.K x y + max |D.u.K x y| |z.u.at2 x y+D.u.s*x/2|) +
      D.v.s*(D.v.K x y + max |D.v.K x y| |z.v.at2 x y+D.v.s*y/2|) -
      D.A z x y - D.A z (-x) (-y) := by
  rw [h.plus,h.plus,D.h_even x y,Row.at2_neg,Row.at2_neg,← Arm.sum_pos,← Arm.sum_pos]
  ring

lemma Fit.sum_neg (h : Fit D z M) (x y : ℝ) :
    M x y + M (-x) (-y) = 2 * D.H x y +
      D.u.s*(D.u.K x y + max |D.u.K x y| |z.u.at2 x y-D.u.s*x/2|) +
      D.v.s*(D.v.K x y + max |D.v.K x y| |z.v.at2 x y-D.v.s*y/2|) +
      D.B z x y + D.B z (-x) (-y) := by
  rw [h.minus,h.minus,D.h_even x y,Row.at2_neg,Row.at2_neg,← Arm.sum_neg,← Arm.sum_neg]
  ring

lemma Model.Lsum (D : Model) (x y : ℝ) :
    D.L x y + D.L (-x) (-y) = 2*|D.X.at2 x y - D.Z.at2 x y| := by
  rw [Model.L,Model.L,Row.at2_neg,Row.at2_neg]
  rcases le_total (D.X.at2 x y) (D.Z.at2 x y) with e|e
  · rw [max_eq_right e,max_eq_left (neg_le_neg e),abs_of_nonpos (sub_nonpos.mpr e)];ring
  · rw [max_eq_left e,max_eq_right (neg_le_neg e),abs_of_nonneg (sub_nonneg.mpr e)];ring

lemma Arm.s_ne (i : Arm) : i.s ≠ 0 := by rcases i.sign with h|h <;> simp [h]

end MaxFive.TwinDup
end
end

/- TwinDupTwo -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

variable {D : Model} {z w : Site} {M : Bi}

variable {P : Bi}

lemma endpoint_abs {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (e : a=0 ∨ a=1 ∨ b=0 ∨ b=1) : |a-b| = min (a+b) (2-(a+b)) := by
  obtain ⟨al,au⟩ := ha
  obtain ⟨bl,bu⟩ := hb
  rcases e with rfl|rfl|rfl|rfl
  · rw [abs_of_nonpos (by linarith only [bl]),min_eq_left (by linarith only [bu])];ring
  · rw [abs_of_nonneg (by linarith only [bu]),min_eq_right (by linarith only [bl])];ring
  · rw [abs_of_nonneg (by linarith only [al]),min_eq_left (by linarith only [au])];ring
  · rw [abs_of_nonpos (by linarith only [au]),min_eq_right (by linarith only [al])];ring

lemma Dry.same_mag (dz : Dry D z) (hz : Fit D z M) (dw : Dry D w) (hw : Fit D w P)
    (e : D.v.K 1 0 ≠ 0 ∨ z.v.x ≠ 0) (f : D.v.K 1 0 ≠ 0 ∨ w.v.x ≠ 0) :
    |z.u.y| = |w.u.y| := by
  have nn : ∀ᶠ y : ℝ in 𝓝[≠] 0, y ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨y,hn,⟨a,b⟩,⟨c,d⟩,ez,ew⟩ := (nn.and ((dz.near hz).and ((dw.near hw).and
    ((D.v.endpoint _ e).and (D.v.endpoint _ f))))).exists
  have h := mul_left_cancel₀ hn (b.trans d.symm)
  have r := endpoint_abs (rho_bounds _ _ _ _ _) (rho_bounds _ _ _ _ _) ez
  have s := endpoint_abs (rho_bounds _ _ _ _ _) (rho_bounds _ _ _ _ _) ew
  rw [sub_left_inj.mp h,a] at r
  rw [c] at s
  have t := r.trans s.symm
  rw [abs_mul,abs_mul] at t
  exact mul_left_cancel₀ (by norm_num : |(-2:ℝ)| ≠ 0) t

lemma Dry.axis_diff (dz : Dry D z) (hz : Fit D z M) (dw : Dry D w) (hw : Fit D w P) :
    M 1 0 + M (-1) 0 - (P 1 0 + P (-1) 0) =
      D.v.s * (max |D.v.K 1 0| |z.v.x| - max |D.v.K 1 0| |w.v.x|) := by
  have a := hz.sum_pos 1 0
  have b := hw.sum_pos 1 0
  simp only [Row.at2_x,(dz.axis hz).1,(dw.axis hw).1,neg_zero,dz.A,dw.A,
    mul_zero,zero_div,add_zero] at a b
  linarith only [a,b]

lemma Dry.same_zero (dz : Dry D z) (hz : Fit D z 0) (dw : Dry D w) (hw : Fit D w 0) :
    |z.u.y| = |w.u.y| := by
  have e := dz.axis_diff hz dw hw
  simp only [Pi.zero_apply,add_zero,sub_zero] at e
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left D.v.s_ne)
  by_cases hk : D.v.K 1 0=0
  · rw [hk,abs_zero,max_eq_right (abs_nonneg _),max_eq_right (abs_nonneg _)] at eq
    by_cases hz₀ : z.v.x = 0
    · have hw₀ : w.v.x=0 := abs_eq_zero.mp (eq.symm.trans (by simp [hz₀]))
      rw [(dz.off_zero hz).mp hz₀,(dw.off_zero hw).mp hw₀]
    have hw₀ : w.v.x ≠ 0 := by
      intro e'
      exact hz₀ (abs_eq_zero.mp (eq.trans (by simp [e'])))
    exact dz.same_mag hz dw hw (.inr hz₀) (.inr hw₀)
  exact dz.same_mag hz dw hw (.inl hk) (.inl hk)

private lemma row_sign {a b c d : ℝ} (h : |a|=|c|) (k : |b|=|d|)
    (h₁ : (0 ≤ b → a ≤ 0) ∧ (b ≤ 0 → 0 ≤ a))
    (h₂ : (0 ≤ d → c ≤ 0) ∧ (d ≤ 0 → 0 ≤ c)) :
    (a=c ∧ b=d) ∨ (a= -c ∧ b= -d) := by
  rcases le_total 0 b with hb|hb <;> rcases le_total 0 d with hd|hd
  · rw [abs_of_nonpos (h₁.1 hb),abs_of_nonpos (h₂.1 hd)] at h
    rw [abs_of_nonneg hb,abs_of_nonneg hd] at k
    exact .inl ⟨neg_injective h,k⟩
  · rw [abs_of_nonpos (h₁.1 hb),abs_of_nonneg (h₂.2 hd)] at h
    rw [abs_of_nonneg hb,abs_of_nonpos hd] at k
    exact .inr ⟨by linarith only [h],k⟩
  · rw [abs_of_nonneg (h₁.2 hb),abs_of_nonpos (h₂.1 hd)] at h
    rw [abs_of_nonpos hb,abs_of_nonneg hd] at k
    exact .inr ⟨h,by linarith only [k]⟩
  · rw [abs_of_nonneg (h₁.2 hb),abs_of_nonneg (h₂.2 hd)] at h
    rw [abs_of_nonpos hb,abs_of_nonpos hd] at k
    exact .inl ⟨h,neg_injective k⟩

theorem dry_same {u v : Site} (hu : Fit D u 0) (hv : Fit D v 0)
    (du : Dry D u) (dv : Dry D v) :
    (u.u=v.u ∧ u.v=v.v) ∨ (u.u=v.u.neg ∧ u.v=v.v.neg) := by
  have a := du.same_zero hu dv hv
  have b : |u.v.x|=|v.v.x| := du.swap.same_zero hu.swap dv.swap hv.swap
  have ux := (du.axis hu).1
  have vx := (dv.axis hv).1
  have uy := du.vy hu
  have vy := dv.vy hv
  rcases row_sign a b (du.off_sign hu) (dv.off_sign hv) with ⟨p,q⟩|⟨p,q⟩
  · exact .inl ⟨Row.ext (ux.trans vx.symm) p,Row.ext q (uy.trans vy.symm)⟩
  exact .inr ⟨Row.ext (by simp [Row.neg,ux,vx]) p,Row.ext q (by simp [Row.neg,uy,vy])⟩

end MaxFive.TwinDup
end
end

/- CaseCrossFlip -/
section
noncomputable section
namespace MaxFive.TwinDup

def Row.turn (p : Row) : Row := ⟨p.x,-p.y⟩
def Row.reverseTurn (p : Row) : Row := ⟨-p.x,p.y⟩
def Row.correctTurn (p q : Row) (s : ℝ) : Row := ⟨p.x+s*q.x,-p.y-s*q.y⟩
def Row.tilt (p : Row) (a : ℝ) : Row := ⟨p.x,-p.y+a⟩

lemma Row.turn_at (p : Row) (x y : ℝ) : p.turn.at2 x y = p.at2 x (-y) := by
  simp only [turn,at2]; ring

lemma Row.reverseTurn_at (p : Row) (x y : ℝ) :
    p.reverseTurn.at2 x y = -p.at2 x (-y) := by
  simp only [reverseTurn,at2]; ring

lemma Row.correctTurn_at (p q : Row) (s x y : ℝ) :
    (p.correctTurn q s).at2 x y = p.at2 x (-y) + s * q.at2 x (-y) := by
  simp only [correctTurn,at2]; ring

lemma Row.tilt_at (p : Row) (a x y : ℝ) :
    (p.tilt a).at2 x y = p.at2 x (-y) + a*y := by
  simp only [tilt,at2]; ring

def Arm.turn (a : Arm) : Arm where
  s := a.s
  θ := a.θ
  b := a.b.turn
  K x y := a.K x (-y)
  sign := a.sign
  lo := a.lo
  hi := a.hi
  even x y := a.even x (-y)
  cont := a.cont.comp (show Continuous (fun p : ℝ × ℝ => (p.1,-p.2)) by fun_prop)

def Arm.reverseTurn (a : Arm) : Arm where
  s := a.s
  θ := 1-a.θ
  b := a.b.reverseTurn
  K x y := -a.K x (-y)
  sign := a.sign
  lo := sub_pos.mpr a.hi
  hi := sub_lt_self _ a.lo
  even x y := congrArg Neg.neg (a.even x (-y))
  cont := (a.cont.comp (show Continuous (fun p : ℝ × ℝ => (p.1,-p.2)) by fun_prop)).neg

def Model.flip (D : Model) : Model where
  u := D.u.turn
  v := D.v.reverseTurn
  X := D.X.turn
  Z := D.Z.turn
  H x y := D.H x (-y) + D.v.s * D.v.K x (-y)
  kt x y := D.kt x (-y)
  kn x y := D.kn x (-y)
  ap := D.ap.tilt (-1/2)
  am := D.am.tilt (1/2)
  r := D.r.correctTurn D.v.b D.v.s
  t := D.t.turn
  n := D.n.turn
  ind := by
    rw [show D.X.turn.det D.Z.turn = -D.X.det D.Z by simp only [Row.turn,Row.det]; ring]
    exact neg_ne_zero.mpr D.ind
  free := by
    change D.u.b.turn.det D.v.b.reverseTurn ≠ 0
    rw [show D.u.b.turn.det D.v.b.reverseTurn = D.u.b.det D.v.b by
      simp only [Row.turn,Row.reverseTurn,Row.det]; ring]
    exact D.free
  h_even x y := by simp only [D.h_even x (-y),D.v.even x (-y)]
  t_even x y := D.t_even x (-y)
  n_even x y := D.n_even x (-y)
  t_cont := D.t_cont.comp (show Continuous (fun p : ℝ × ℝ => (p.1,-p.2)) by fun_prop)
  n_cont := D.n_cont.comp (show Continuous (fun p : ℝ × ℝ => (p.1,-p.2)) by fun_prop)

def Site.flip (z : Site) (D : Model) : Site where
  u := z.u.turn
  v := z.v.reverseTurn
  r := z.r.correctTurn z.v D.v.s
  t := z.t.turn
  n := z.n.turn
  T := z.T
  N := z.N

lemma Model.flip_L (D : Model) : D.flip.L = fun x y => D.L x (-y) := by
  funext x y
  simp only [Model.L,Model.flip,Row.turn_at]

lemma Model.flip_A (D : Model) (z : Site) (x y : ℝ) :
    D.flip.A (z.flip D) x y = D.A z x (-y) := by
  simp only [Model.A,Model.flip,Site.flip,Row.turn_at]

lemma Model.flip_B (D : Model) (z : Site) (x y : ℝ) :
    D.flip.B (z.flip D) x y = D.B z x (-y) := by
  simp only [Model.B,Model.flip,Site.flip,Row.turn_at]

lemma Model.flip_f (D : Model) (z : Site) (x y : ℝ) :
    D.flip.f (z.flip D) x y = D.f z x (-y) := by
  rw [Model.f,Model.f,D.flip_A,D.flip_B]

variable {D : Model} {z w : Site} {M : Bi}

lemma Dry.flip (h : Dry D z) : Dry D.flip (z.flip D) := by
  intro x y
  rw [D.flip_f,h]

lemma Pair.flip (h : Pair D z w) : Pair D.flip (z.flip D) (w.flip D) where
  u x y := by simp only [Model.flip,Site.flip,Arm.turn,Row.turn_at,h.u]
  v x y := by simp only [Model.flip,Site.flip,Arm.reverseTurn,Row.reverseTurn_at,← neg_add,h.v]
  r x y := by
    simp only [Model.flip,Site.flip,Row.correctTurn_at,← h.r,← h.v]
    ring
  t x y := by simp only [Model.flip,Site.flip,Row.turn_at,h.t]
  n x y := by simp only [Model.flip,Site.flip,Row.turn_at,h.n]

private lemma flipped_rel (s q y : ℝ) (hs : s=1 ∨ s=-1) :
    s * rel (-q + s*y/2) = s * rel (q + s*(-y)/2) - s*q + y/2 := by
  rw [show -q + s*y/2 = -(q + s*(-y)/2) by ring]
  rcases hs with h|h <;> rw [h] <;>
    linarith only [rel_sub_neg (q + 1*(-y)/2),rel_sub_neg (q + (-1)*(-y)/2)]

private lemma flipped_step (q y : ℝ) : step y (-q) = step (-y) q + y := by
  rw [step,step,show -q+y/2 = -(q-y/2) by ring,show -q-y/2 = -(q+y/2) by ring,
    show q+ -y/2 = q-y/2 by ring,show q- -y/2 = q+y/2 by ring]
  linarith only [rel_sub_neg (q+y/2),rel_sub_neg (q-y/2)]

lemma Fit.flip (h : Fit D z M) : Fit D.flip (z.flip D) (fun x y => M x (-y)) where
  ht := h.ht
  hn := h.hn
  plus x y := by
    rw [h.plus,D.flip_A]
    simp only [Model.flip,Site.flip,Arm.pos,Arm.center,Arm.turn,Arm.reverseTurn,
      Row.turn_at,Row.correctTurn_at,Row.reverseTurn_at,Row.tilt_at,← neg_add]
    rw [flipped_rel _ _ _ D.v.sign]
    ring
  minus x y := by
    rw [h.minus,D.flip_B]
    simp only [Model.flip,Site.flip,Arm.neg,Arm.center,Arm.turn,Arm.reverseTurn,
      Row.turn_at,Row.correctTurn_at,Row.reverseTurn_at,Row.tilt_at,← neg_add]
    have e := flipped_rel D.v.s (D.v.K x (-y) + z.v.at2 x (-y)) (-y) D.v.sign
    rw [neg_neg, mul_neg, neg_div, ← sub_eq_add_neg] at e
    rw [e,show D.v.s * -y / 2 = -(D.v.s * y / 2) by ring,sub_neg_eq_add]
    ring
  bal x y := by
    rw [D.flip_f,h.bal]
    simp only [Model.flip,Site.flip,Arm.term,Arm.center,Arm.turn,Arm.reverseTurn,
      Row.turn_at,Row.reverseTurn_at,← neg_add]
    rw [flipped_step]; ring

lemma Fit.flip_L (h : Fit D z D.L) : Fit D.flip (z.flip D) D.flip.L := by
  rw [D.flip_L]; exact h.flip

end MaxFive.TwinDup
end
end

/- CaseCrossCore -/
section
noncomputable section
namespace MaxFive.TwinDup.Cross

structure Block (D : Model) (u v w r : Site) : Prop where
  hu : Fit D u 0
  hv : Fit D v 0
  hw : Fit D w 0
  hr : Fit D r D.L
  uw : Pair D u w
  vr : Pair D v r
  du : Dry D u
  dv : Dry D v
  nw : 0 < w.N
  nr : 0 < r.N
  opp₁ : v.u.y = -u.u.y
  opp₂ : v.v.x = -u.v.x

variable {D : Model} {u v w r : Site}

namespace Block

lemma swap (h : Block D u v w r) : Block D.swap u.swap v.swap w.swap r.swap :=
  ⟨h.hu.swap,h.hv.swap,h.hw.swap,h.hr.swapL,h.uw.swap,h.vr.swap,h.du.swap,h.dv.swap,
    h.nw,h.nr,h.opp₂,h.opp₁⟩

lemma flip (h : Block D u v w r) :
    Block D.flip (u.flip D) (v.flip D) (w.flip D) (r.flip D) :=
  ⟨h.hu.flip,h.hv.flip,h.hw.flip,h.hr.flip_L,h.uw.flip,h.vr.flip,h.du.flip,h.dv.flip,
    h.nw,h.nr,congrArg Neg.neg h.opp₁,congrArg Neg.neg h.opp₂⟩

lemma ux (h : Block D u v w r) : u.u.x = 0 := (h.du.axis h.hu).1
lemma vx (h : Block D u v w r) : v.u.x = 0 := (h.dv.axis h.hv).1
lemma kval (h : Block D u v w r) : D.u.K 1 0 = D.u.θ-1/2 := (h.du.axis h.hu).2
lemma ksmall (h : Block D u v w r) : |D.u.K 1 0| < 1/2 := by
  rw [h.kval,abs_lt]; constructor <;> linarith only [D.u.lo,D.u.hi]

lemma wx (h : Block D u v w r) : w.u.x = D.u.b.x := by
  simpa only [Row.at2_x,h.ux,zero_add] using h.uw.u 1 0

lemma rx (h : Block D u v w r) : r.u.x = D.u.b.x := by
  simpa only [Row.at2_x,h.vx,zero_add] using h.vr.u 1 0

lemma wy (h : Block D u v w r) : w.u.y = D.u.b.y - u.u.y := by
  have e := h.uw.u 0 1
  simp only [Row.at2_y] at e
  linarith only [e]

lemma ry (h : Block D u v w r) : r.u.y = D.u.b.y + u.u.y := by
  have e := h.vr.u 0 1
  simp only [Row.at2_y,h.opp₁] at e
  linarith only [e]

lemma uy (h : Block D u v w r) : u.v.y = 0 := h.swap.ux
lemma vy (h : Block D u v w r) : v.v.y = 0 := h.swap.vx
lemma wz (h : Block D u v w r) : w.v.x = D.v.b.x - u.v.x := h.swap.wy
lemma rz (h : Block D u v w r) : r.v.x = D.v.b.x + u.v.x := h.swap.ry
lemma wt (h : Block D u v w r) : w.v.y = D.v.b.y := h.swap.wx
lemma rt (h : Block D u v w r) : r.v.y = D.v.b.y := h.swap.rx

lemma nonneg (h : Block D u v w r) : 0 ≤ D.u.b.x := by
  rw [← h.wx]; exact (abs_nonneg _).trans h.hw.axis_nonneg

end Block

def inc (s b p c : ℝ) := s*(rel (c+b+p)-rel (c+b-p)-rel (c+p)+rel (c-p))

lemma inc_max (s b p c : ℝ) : inc s b p c =
    s * (max |c+b/2| |b/2+p| - max |c+b/2| |b/2-p|) := by
  have a := rel_even (c+b/2) (b/2+p)
  have d := rel_even (c+b/2) (b/2-p)
  rw [show c+b/2+(b/2+p)=c+b+p by ring,show c+b/2-(b/2+p)=c-p by ring] at a
  rw [show c+b/2+(b/2-p)=c+b-p by ring,show c+b/2-(b/2-p)=c+p by ring] at d
  rw [inc]; congr 1; linarith only [a,d]

lemma inc_ge {s b p : ℝ} (hs : s=1 ∨ s= -1) (hb : 0 ≤ s*b*p) (c : ℝ) :
    0 ≤ inc s b p c := by
  rw [inc_max]
  rcases hs with e|e <;> rw [e] at hb ⊢
  · rw [one_mul]
    exact sub_nonneg.mpr (max_le_max le_rfl (sq_le_sq.mp (by nlinarith only [hb])))
  · rw [neg_one_mul,neg_nonneg]
    exact sub_nonpos.mpr (max_le_max le_rfl (sq_le_sq.mp (by nlinarith only [hb])))

lemma inc_le {s b p : ℝ} (hs : s=1 ∨ s= -1) (hb : s*b*p ≤ 0) (c : ℝ) :
    inc s b p c ≤ 0 := by
  have e := inc_ge (s := -s) (b := b) (p := p)
    (by rcases hs with h|h <;> simp [h]) (by linarith only [hb]) c
  rw [inc,neg_mul,neg_nonneg] at e
  exact e

lemma sep (D : Model) {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    0 < D.L x y ∨ 0 < D.L (-x) (-y) := by
  by_contra! bad
  simp only [Model.L,Row.at2_neg] at bad
  have a : D.X.at2 x y = 0 := by
    linarith only [bad.1,bad.2,le_max_left (D.X.at2 x y) (D.Z.at2 x y),
      le_max_left (-D.X.at2 x y) (-D.Z.at2 x y)]
  have b : D.Z.at2 x y = 0 := by
    linarith only [bad.1,bad.2,le_max_right (D.X.at2 x y) (D.Z.at2 x y),
      le_max_right (-D.X.at2 x y) (-D.Z.at2 x y)]
  unfold Row.at2 at a b
  rcases h with h|h
  · apply mul_ne_zero D.ind h; unfold Row.det; linear_combination D.Z.y*a - D.X.y*b
  · apply mul_ne_zero D.ind h; unfold Row.det; linear_combination D.X.x*b - D.Z.x*a

namespace Block

lemma paired (h : Block D u v w r) (x y : ℝ) :
    D.L x y = inc D.u.s (D.u.b.at2 x y) (u.u.y*y) (D.u.K x y-D.u.s*x/2) +
      inc D.v.s (D.v.b.at2 x y) (u.v.x*x) (D.v.K x y-D.v.s*y/2) := by
  have a := h.hu.minus x y
  have b := h.hv.minus x y
  have c := h.hw.minus x y
  have d := h.hr.minus x y
  rw [h.du.B] at a
  rw [h.dv.B] at b
  rw [D.B_zero h.nw] at c
  rw [D.B_zero h.nr] at d
  have m : D.L x y =
      (D.u.neg r.u x y x - D.u.neg w.u x y x - D.u.neg u.u x y x + D.u.neg v.u x y x) +
      (D.v.neg r.v x y y - D.v.neg w.v x y y - D.v.neg u.v x y y + D.v.neg v.v x y y) := by
    change (0:ℝ) = _ at a b c
    linarith only [a,b,c,d,h.uw.r x y,h.vr.r x y]
  rw [m]
  simp only [Arm.neg,Arm.center,Row.at2,h.ux,h.vx,h.uy,h.vy,h.opp₁,h.opp₂,
    h.wx,h.rx,h.wy,h.ry,h.wz,h.rz,h.wt,h.rt,inc]
  ring

lemma sign_at (h : Block D u v w r) {x y : ℝ} (ne : x ≠ 0 ∨ y ≠ 0)
    (z : D.u.b.at2 x y * (u.u.y*y) = 0) :
    0 < D.v.s * D.v.b.at2 x y * (u.v.x*x) ∧ 0 ≤ D.L x y ∧ 0 ≤ D.L (-x) (-y) := by
  have a : D.u.s * D.u.b.at2 x y * (u.u.y*y) = 0 := by rw [mul_assoc,z,mul_zero]
  have b : D.u.s * D.u.b.at2 (-x) (-y) * (u.u.y*(-y)) = 0 := by
    rw [Row.at2_neg]; linarith only [a]
  have c : D.v.s * D.v.b.at2 (-x) (-y) * (u.v.x*(-x)) =
      D.v.s * D.v.b.at2 x y * (u.v.x*x) := by rw [Row.at2_neg]; ring
  have p : 0 < D.v.s * D.v.b.at2 x y * (u.v.x*x) := by
    by_contra! bad
    rcases sep D ne with e|e <;> rw [h.paired] at e
    · exact e.not_ge (add_nonpos (inc_le D.u.sign a.le _) (inc_le D.v.sign bad _))
    · exact e.not_ge (add_nonpos (inc_le D.u.sign b.le _) (inc_le D.v.sign (c.trans_le bad) _))
  refine ⟨p,?_,?_⟩ <;> rw [h.paired]
  · exact add_nonneg (inc_ge D.u.sign a.ge _) (inc_ge D.v.sign p.le _)
  · exact add_nonneg (inc_ge D.u.sign b.ge _) (inc_ge D.v.sign (p.le.trans_eq c.symm) _)

lemma sign (h : Block D u v w r) : 0 < D.v.s * D.v.b.x * u.v.x := by
  simpa using (h.sign_at (x:=1) (y:=0) (.inl one_ne_zero) (by simp)).1

lemma dn (h : Block D u v w r) : u.v.x ≠ 0 := right_ne_zero_of_mul h.sign.ne'
lemma bn (h : Block D u v w r) : D.v.b.x ≠ 0 :=
  right_ne_zero_of_mul (left_ne_zero_of_mul h.sign.ne')
lemma an (h : Block D u v w r) : u.u.y ≠ 0 := h.swap.dn
lemma cn (h : Block D u v w r) : D.u.b.y ≠ 0 := h.swap.bn

end Block
end MaxFive.TwinDup.Cross
end
end

/- CaseCrossNear -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.Cross

variable {D : Model} {u v w r : Site}

lemma signed_limit {f : ℝ → ℝ} (h : Continuous f) :
    ∀ᶠ y : ℝ in 𝓝[≠] 0,
      (0 < f 0 → clip (f y / |y|) = 1) ∧ (f 0 < 0 → clip (f y / |y|) = 0) := by
  have hn : ∀ᶠ y : ℝ in 𝓝[≠] 0, y ≠ 0 := eventually_mem_nhdsWithin
  have c : Continuous (fun y : ℝ => 1/2*|y|) := continuous_const.mul continuous_id.abs
  have d : Continuous (fun y : ℝ => -1/2*|y|) := continuous_const.mul continuous_id.abs
  apply Eventually.and
  · by_cases a : 0 < f 0
    · have q : ∀ᶠ y in 𝓝 (0:ℝ), 1/2*|y| < f y :=
        (c.continuousAt.eventually_lt h.continuousAt (by simpa using a))
      filter_upwards [q.filter_mono nhdsWithin_le_nhds,hn] with y k hy
      exact fun _ => clip_top ((le_div_iff₀ (abs_pos.mpr hy)).mpr k.le)
    exact Eventually.of_forall fun _ hk => (a hk).elim
  · by_cases a : f 0 < 0
    · have q : ∀ᶠ y in 𝓝 (0:ℝ), f y < -1/2*|y| :=
        (h.continuousAt.eventually_lt d.continuousAt (by simpa using a))
      filter_upwards [q.filter_mono nhdsWithin_le_nhds,hn] with y k hy
      exact fun _ => clip_bot ((div_le_iff₀ (abs_pos.mpr hy)).mpr k.le)
    exact Eventually.of_forall fun _ hk => (a hk).elim

lemma limits (i : Arm) (p : Row) :
    ∀ᶠ y : ℝ in 𝓝[≠] 0,
      ((0 < i.K 1 0 + p.x → i.rho p 1 y y = 1) ∧
       (i.K 1 0 + p.x < 0 → i.rho p 1 y y = 0)) ∧
      ((0 < i.K 1 0 - p.x → i.rho p (-1) (-y) (-y) = 1) ∧
       (i.K 1 0 - p.x < 0 → i.rho p (-1) (-y) (-y) = 0)) := by
  have d : Continuous (fun y : ℝ => p.at2 1 y) := by unfold Row.at2; fun_prop
  filter_upwards [signed_limit (i.cont.slope.add d),signed_limit (i.cont.slope.sub d)]
    with y a b
  simp only [Arm.rho,Arm.center,Row.at2_neg,i.even 1 y,abs_neg,← sub_eq_add_neg]
  simpa only [Pi.add_apply,Pi.sub_apply,Row.at2_x] using And.intro a b

lemma linear_zero {c : ℝ} (h : ∀ᶠ y : ℝ in 𝓝[≠] 0, 0 ≤ c*y) : c = 0 := by
  have a : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 ≤ c*y := h.filter_mono
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 by
      apply nhdsWithin_mono
      intro y hy; exact (show 0 < y from hy).ne')
  have b : ∀ᶠ y : ℝ in 𝓝[<] 0, 0 ≤ c*y := h.filter_mono
    (show 𝓝[<] (0:ℝ) ≤ 𝓝[≠] 0 by
      apply nhdsWithin_mono
      intro y hy; exact (show y < 0 from hy).ne)
  obtain ⟨x,hx,hx'⟩ := (a.and (show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from eventually_mem_nhdsWithin)).exists
  obtain ⟨y,hy,hy'⟩ := (b.and (show ∀ᶠ y : ℝ in 𝓝[<] 0, y < 0 from eventually_mem_nhdsWithin)).exists
  exact le_antisymm (le_of_not_gt fun e => (mul_neg_of_pos_of_neg e hy').not_ge hy)
    (le_of_not_gt fun e => (mul_neg_of_neg_of_pos e hx').not_ge hx)

lemma same_edge {M : Bi} (hu : Fit D u 0) (du : Dry D u) (hw : Fit D w M)
    (hx : w.u.x=0) (hd : 0 < u.v.x) (he : 0 < w.v.x) : w.u.y=u.u.y := by
  obtain ⟨ux,k⟩ := du.axis hu
  apply sub_eq_zero.mp
  apply linear_zero
  filter_upwards [(hu.near ux k).filter_mono nhdsWithin_le_nhds,
    (hw.near hx k).filter_mono nhdsWithin_le_nhds,limits D.v u.v,limits D.v w.v]
    with y a b c d
  rcases le_total 0 (D.v.K 1 0) with hp|hp
  · have a' := a.1
    have b' := b.1
    rw [du,c.1.1 (by linarith only [hd,hp])] at a'
    rw [d.1.1 (by linarith only [he,hp])] at b'
    linarith only [a',b',D.f_nonneg w 1 y]
  · have a' := a.2
    have b' := b.2
    rw [du,c.2.2 (by linarith only [hd,hp])] at a'
    rw [d.2.2 (by linarith only [he,hp])] at b'
    linarith only [a',b',D.f_nonneg w (-1) (-y)]

namespace Block

lemma pos_if (h : Block D u v w r) (hb : 0 < D.v.b.x) : 0 < D.u.b.x := by
  refine lt_of_le_of_ne h.nonneg ?_
  intro he
  apply h.cn
  rcases h.dn.lt_or_gt with d|d
  · have e := same_edge h.hv h.dv h.hw (h.wx.trans he.symm)
      (by rw [h.opp₂]; exact neg_pos.mpr d) (by rw [h.wz]; linarith only [hb,d])
    rw [h.wy,h.opp₁] at e
    linarith only [e]
  · have e := same_edge h.hu h.du h.hr (h.rx.trans he.symm)
      d (by rw [h.rz]; linarith only [hb,d])
    rw [h.ry] at e
    linarith only [e]

lemma pos (h : Block D u v w r) : 0 < D.u.b.x := by
  rcases h.bn.lt_or_gt with e|e
  · exact h.flip.pos_if (neg_pos.mpr e)
  · exact h.pos_if e

lemma a_bound (h : Block D u v w r) : |u.u.y| ≤ 1/2 := by
  obtain ⟨y,e,_⟩ := (h.du.near h.hu).exists
  simp only [Arm.rho] at e
  rw [abs_le]; constructor <;>
    linarith only [e,clip_nonneg (D.v.center u.v 1 y/|y|),clip_le (D.v.center u.v 1 y/|y|),
      clip_nonneg (D.v.center u.v (-1) (-y)/|-y|),clip_le (D.v.center u.v (-1) (-y)/|-y|)]

lemma d_bound (h : Block D u v w r) : |u.v.x| ≤ 1/2 := h.swap.a_bound

lemma a_neg (h : Block D u v w r) (d : 0 < u.v.x) : u.u.y < 0 := by
  obtain ⟨y,e,_⟩ := (h.du.near h.hu).exists
  have l : D.v.rho u.v (-1) (-y) (-y) ≤ D.v.rho u.v 1 y y := by
    simp only [Arm.rho,Arm.center,D.v.even 1 y,Row.at2_neg,abs_neg]
    apply clip_mono
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    simp only [Row.at2,mul_one,h.uy,zero_mul,add_zero]; linarith only [d]
  exact lt_of_le_of_ne (by linarith only [e,l]) h.an

lemma k_bound (h : Block D u v w r) : |D.v.K 1 0| ≤ |u.v.x| := by
  obtain ⟨y,⟨e,_⟩,a,b⟩ := ((h.du.near h.hu).and (limits D.v u.v)).exists
  have x := le_abs_self u.v.x
  have z := neg_le_abs u.v.x
  rw [abs_le]
  constructor
  · by_contra! l
    rw [a.2 (by linarith only [x,l]),b.2 (by linarith only [z,l])] at e
    exact h.an (by linarith only [e])
  · by_contra! l
    rw [a.1 (by linarith only [z,l]),b.1 (by linarith only [x,l])] at e
    exact h.an (by linarith only [e])

lemma full_of_lt (h : Block D u v w r) (h₀ : |D.v.K 1 0| < |u.v.x|) : |u.u.y| = 1/2 := by
  obtain ⟨y,⟨e,_⟩,a,b⟩ := ((h.du.near h.hu).and (limits D.v u.v)).exists
  rcases h.dn.lt_or_gt with d|d
  · rw [abs_of_neg d,abs_lt] at h₀
    rw [a.2 (by linarith only [h₀.2]),b.1 (by linarith only [h₀.1])] at e
    rw [abs_of_pos (show 0 < u.u.y by linarith only [e])]
    linarith only [e]
  · rw [abs_of_pos d,abs_lt] at h₀
    rw [a.1 (by linarith only [h₀.1]),b.2 (by linarith only [h₀.2])] at e
    rw [abs_of_neg (h.a_neg d)]
    linarith only [e]

end Block
end MaxFive.TwinDup.Cross
end
end

/- CaseBothDry -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.TwinDup

private lemma shift_pair (k d c : ℝ) :
    rel (k+d+c) - rel (k+ -d+c) = d + psi (k+c) d := by
  rw [show k+d+c = k+c+d by ring, show k+ -d+c = k+c-d by ring, rel_odd]

/-- At a clipped endpoint, a locally affine difference must be constant. -/
private lemma endpoint_slope {K C : ℝ → ℝ} {a b s d : ℝ} (hs : s=1 ∨ s= -1)
    (hd : 0 < d) (hk : d ≤ |K 0|) (hc : C 0 = 0)
    (h : ∀ᶠ t : ℝ in 𝓝 0, a+b*t+s*(rel (K t+d+C t)-rel (K t+ -d+C t)) = 0) :
    b = 0 := by
  have h₀ := h.self_of_nhds
  rw [shift_pair,hc,add_zero,mul_zero,add_zero] at h₀
  have h' : ∀ᶠ t : ℝ in 𝓝[≠] 0, s*b*t = psi (K 0) d - psi (K t+C t) d := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
    rw [shift_pair] at ht
    rcases hs with e | e <;> rw [e] at ht h₀ ⊢ <;> linarith only [ht,h₀]
  apply (mul_eq_zero.mp (show s*b = 0 from ?_)).resolve_left
    (by rcases hs with e|e <;> norm_num [e])
  rcases le_abs.mp hk with hpos | hneg
  · apply Cross.linear_zero
    filter_upwards [h'] with t ht
    rw [ht, psi_of_ge hd.le hpos]
    simpa only [sub_nonneg,abs_of_pos hd] using psi_le (K t+C t) d
  · apply neg_eq_zero.mp
    apply Cross.linear_zero
    filter_upwards [h'] with t ht
    rw [neg_mul, ht, psi_of_le hd.le (by linarith only [hneg])]
    have hl := neg_le_psi (K t+C t) d
    rw [abs_of_pos hd] at hl
    linarith only [hl]

variable {D : Model} {u v : Site}

private lemma inner_pair {i : Arm} {p q : Row}
    (hi : i.K 1 0 = i.θ-1/2) (hp : p.x = 0) (hq : q.x = 0) :
    ∀ᶠ t : ℝ in 𝓝 0,
      i.pos p 1 t 1 - i.pos q 1 t 1 = (i.s+1)/2 * (p.y-q.y)*t ∧
      i.neg p 1 t 1 - i.neg q 1 t 1 = (i.s-1)/2 * (p.y-q.y)*t := by
  filter_upwards [i.near_mid p hi,i.near_mid q hi] with t ht ht'
  have h₁ := abs_lt.mp ht.1
  have h₂ := abs_lt.mp ht'.1
  simp only [Arm.pos,Arm.neg,Arm.center,Row.at2,hp,hq,zero_add,mul_one]
  rcases i.sign with hs | hs
  · rw [hs,rel_of_nonneg (by linarith only [h₁.1]),rel_of_nonneg (by linarith only [h₂.1]),
      rel_of_nonpos (by linarith only [h₁.2]),rel_of_nonpos (by linarith only [h₂.2])]
    constructor <;> ring
  · rw [hs,rel_of_nonpos (by linarith only [h₁.2]),rel_of_nonpos (by linarith only [h₂.2]),
      rel_of_nonneg (by linarith only [h₁.1]),rel_of_nonneg (by linarith only [h₂.1])]
    constructor <;> ring

private lemma positive_strict (du : Dry D u) (hu : Fit D u 0) (dv : Dry D v)
    (hv : Fit D v 0) (op : v.v.x = -u.v.x) (hd : 0 < u.v.x) :
    |D.v.K 1 0| < u.v.x := by
  by_contra! hk
  have hi := inner_pair (du.axis hu).2 (du.axis hu).1 (dv.axis hv).1
  have h₁ : (u.r.y-v.r.y) + (D.u.s+1)/2 * (u.u.y-v.u.y) = 0 := by
    apply endpoint_slope (K := D.v.K 1) (C := fun t => D.v.s*t/2) (a := u.r.x-v.r.x)
      D.v.sign hd hk (by ring)
    filter_upwards [hi] with t ht
    have hp := hu.plus 1 t
    have hq := hv.plus 1 t
    have own := ht.1
    simp only [Pi.zero_apply,du.A,dv.A,Arm.pos,Arm.center,Row.at2,
      du.vy hu,dv.vy hv,op,zero_mul,add_zero,mul_one] at hp hq own
    linarith only [hp,hq,own]
  have h₂ : (u.r.y-v.r.y) + (D.u.s-1)/2 * (u.u.y-v.u.y) = 0 := by
    apply endpoint_slope (K := D.v.K 1) (C := fun t => -(D.v.s*t/2)) (a := u.r.x-v.r.x)
      D.v.sign hd hk (by ring)
    filter_upwards [hi] with t ht
    have hp := hu.minus 1 t
    have hq := hv.minus 1 t
    have own := ht.2
    simp only [Pi.zero_apply,du.B,dv.B,Arm.neg,Arm.center,Row.at2,
      du.vy hu,dv.vy hv,op,zero_mul,add_zero,mul_one,sub_eq_add_neg] at hp hq own
    linarith only [hp,hq,own]
  apply hd.ne'
  apply (du.off_zero hu).mpr
  have hl := (du.off_sign hu).1 hd.le
  have hr := (dv.off_sign hv).2 (by rw [op]; exact neg_nonpos.mpr hd.le)
  linarith only [h₁,h₂,hl,hr]

/-- At two dry sites with opposite, nonzero cross coefficients, both tails
force strict separation on the transverse axis. -/
theorem Dry.opposite_strict (du : Dry D u) (hu : Fit D u 0) (dv : Dry D v)
    (hv : Fit D v 0) (op : v.v.x = -u.v.x) (hd : u.v.x ≠ 0) :
    |D.v.K 1 0| < |u.v.x| := by
  rcases hd.lt_or_gt with h | h
  · rw [abs_of_neg h, ← op]
    exact positive_strict dv hv du hu (by rw [op,neg_neg]) (by rw [op];exact neg_pos.mpr h)
  · rw [abs_of_pos h]
    exact positive_strict du hu dv hv op h

theorem Dry.opposite_half (du : Dry D u) (hu : Fit D u 0) (dv : Dry D v)
    (hv : Fit D v 0) (op : v.v.x = -u.v.x) (hd : u.v.x ≠ 0) :
    |u.u.y| = 1/2 := du.off_strict hu (du.opposite_strict hu dv hv op hd)

end MaxFive.TwinDup
end
end

/- CaseSpareCore -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup


structure Quartet (D : Model) (u v w r : Site) (U V W R : Bi) : Prop where
  hu : Fit D u U
  hv : Fit D v V
  hw : Fit D w W
  hr : Fit D r R
  huw : Pair D u w
  hvr : Pair D v r
  du : Dual u
  tv : 0 < v.T
  nv : v.N = 0
  tw : w.T = 0
  nw : 0 < w.N
  tr : r.T = 0
  nr : 0 < r.N

def Gap (D : Model) (U V W R : Bi) :=
  ∀ x y, V x y + R x y - U x y - W x y = D.L x y ∨
    V x y + R x y - U x y - W x y = -D.L x y

def Changes (u v : Site) :=
  ∀ x y, v.u.at2 x y = u.u.at2 x y → v.v.at2 x y = u.v.at2 x y → x = 0 ∧ y = 0

variable {D : Model} {u v w r : Site} {U V W R : Bi}

theorem Quartet.swap (q : Quartet D u v w r U V W R) :
    Quartet D.swap u.swap v.swap w.swap r.swap (sw U) (sw V) (sw W) (sw R) :=
  ⟨q.hu.swap,q.hv.swap,q.hw.swap,q.hr.swap,q.huw.swap,q.hvr.swap,q.du.swap,
    q.tv,q.nv,q.tw,q.nw,q.tr,q.nr⟩

theorem Gap.swap (g : Gap D U V W R) : Gap D.swap (sw U) (sw V) (sw W) (sw R) := by
  intro x y
  rw [← D.L_swap]
  exact g y x

theorem Changes.swap (c : Changes u v) : Changes u.swap v.swap := by
  intro x y e f
  simp only [Site.swap, Row.swap_at2] at e f
  exact (c y x f e).symm

theorem Changes.cross (c : Changes u v) (h : v.u.x = u.u.x) : v.v.x ≠ u.v.x := by
  intro e
  have p := c 1 0 (by simpa only [Row.at2_x] using h) (by simpa only [Row.at2_x] using e)
  exact one_ne_zero p.1

theorem Changes.off (c : Changes u v) (h : v.u.x = u.u.x) : v.u.y ≠ u.u.y := by
  intro e
  have k := c.cross h
  have p := c (v.v.y-u.v.y) (u.v.x-v.v.x) (by rw [Row.ext h e])
    (by unfold Row.at2;ring)
  exact k (sub_eq_zero.mp p.2).symm

theorem Model.both_zeros (D : Model) {x y : ℝ} (e : D.L x y = 0) (f : D.L (-x) (-y) = 0) :
    x = 0 ∧ y = 0 := by
  rw [Model.L] at e
  rw [Model.L, Row.at2_neg, Row.at2_neg] at f
  have hx : D.X.at2 x y = 0 := by
    linarith only [e,f,le_max_left (D.X.at2 x y) (D.Z.at2 x y),
      le_max_left (-D.X.at2 x y) (-D.Z.at2 x y)]
  have hz : D.Z.at2 x y = 0 := by
    linarith only [e,f,le_max_right (D.X.at2 x y) (D.Z.at2 x y),
      le_max_right (-D.X.at2 x y) (-D.Z.at2 x y)]
  unfold Row.at2 at hx hz
  constructor
  · apply (mul_eq_zero.mp (show D.X.det D.Z * x = 0 by
      unfold Row.det
      linear_combination D.Z.y * hx - D.X.y * hz)).resolve_left D.ind
  · apply (mul_eq_zero.mp (show D.X.det D.Z * y = 0 by
      unfold Row.det
      linear_combination D.X.x * hz - D.Z.x * hx)).resolve_left D.ind

theorem Quartet.joint (q : Quartet D u v w r U V W R) (x y : ℝ) :
    V x y + R x y - U x y - W x y =
    D.u.pos v.u x y x + D.u.neg r.u x y x - D.u.pos u.u x y x - D.u.neg w.u x y x +
    (D.v.pos v.v x y y + D.v.neg r.v x y y - D.v.pos u.v x y y - D.v.neg w.v x y y) := by
  rw [q.hu.plus, q.hv.plus, q.hw.minus, q.hr.minus,
    D.A_zero q.du.1, D.A_zero q.tv, D.B_zero q.nw, D.B_zero q.nr]
  linear_combination q.hvr.r x y - q.huw.r x y

theorem Quartet.changes (q : Quartet D u v w r U V W R) (g : Gap D U V W R) :
    Changes u v := by
  have h : ∀ x y, v.u.at2 x y = u.u.at2 x y → v.v.at2 x y = u.v.at2 x y → D.L x y = 0 := by
    intro x y e f
    have eq := q.joint x y
    have er : r.u.at2 x y = w.u.at2 x y := by
      linarith only [e,q.hvr.u x y,q.huw.u x y]
    have fr : r.v.at2 x y = w.v.at2 x y := by
      linarith only [f,q.hvr.v x y,q.huw.v x y]
    simp only [Arm.pos,Arm.neg,Arm.center,e,f,er,fr] at eq
    rcases g x y with p | p <;> linarith only [p,eq]
  intro x y e f
  exact D.both_zeros (h x y e f) (h (-x) (-y)
    (by rw [Row.at2_neg,Row.at2_neg,e]) (by rw [Row.at2_neg,Row.at2_neg,f]))

lemma Quartet.wx (q : Quartet D u v w r U V W R) : w.u.x = D.u.b.x - u.u.x := by
  have h := q.huw.u 1 0
  simp only [Row.at2_x] at h
  linarith only [h]

lemma Quartet.rx (q : Quartet D u v w r U V W R) : r.u.x = D.u.b.x - v.u.x := by
  have h := q.hvr.u 1 0
  simp only [Row.at2_x] at h
  linarith only [h]

lemma Quartet.wv (q : Quartet D u v w r U V W R) : w.v.x = D.v.b.x - u.v.x := by
  have h := q.huw.v 1 0
  simp only [Row.at2_x] at h
  linarith only [h]

lemma Quartet.rv (q : Quartet D u v w r U V W R) : r.v.x = D.v.b.x - v.v.x := by
  have h := q.hvr.v 1 0
  simp only [Row.at2_x] at h
  linarith only [h]

end MaxFive.TwinDup
end
end

/- CaseSpareAxis -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

variable {D : Model} {u v w r : Site} {U V W R : Bi}

def gain (i : Arm) (a : ℝ) := min (1-i.θ) a + min i.θ a

lemma rel_strict_of_pos {x : ℝ} (h : 0 < rel x) : rel x = x :=
  rel_of_nonneg ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le

lemma Fit.u_nonneg (h : Fit D u U) : 0 ≤ u.u.x :=
  (abs_nonneg _).trans h.axis_nonneg

lemma Fit.axis_mid (h : Fit D u U) (k : D.u.K 1 0 = D.u.θ-1/2) :
    D.f u 1 0 = min (1-D.u.θ) u.u.x ∧ D.f u (-1) 0 = min D.u.θ u.u.x := by
  have a := h.axis
  rw [show D.u.K 1 0+1/2-D.u.θ = 0 by linarith only [k],add_zero,sub_zero] at a
  exact a

lemma Fit.axis_active (h : Fit D u U) (k : D.u.K 1 0 = D.u.θ-1/2) (a : 0 < u.u.x) :
    0 < D.f u 1 0 ∧ 0 < D.f u (-1) 0 := by
  rw [(h.axis_mid k).1,(h.axis_mid k).2]
  exact ⟨lt_min (sub_pos.mpr D.u.hi) a,lt_min D.u.lo a⟩

lemma Fit.axis_sum (h : Fit D u U) (k : D.u.K 1 0 = D.u.θ-1/2) :
    D.f u 1 0 + D.f u (-1) 0 = gain D.u u.u.x := by
  rw [(h.axis_mid k).1,(h.axis_mid k).2,gain]

lemma t_only (D : Model) {z : Site} (t : z.T = 0) (n : 0 < z.N) (x y : ℝ) :
    D.f z x y = rel (-(D.kt x y + z.t.at2 x y)) := by
  rw [Model.f,D.B_zero n,add_zero,Model.A,if_pos t]

lemma n_only (D : Model) {z : Site} (t : 0 < z.T) (n : z.N = 0) (x y : ℝ) :
    D.f z x y = rel (-(D.kn x y + z.n.at2 x y)) := by
  rw [Model.f,D.A_zero t,zero_add,Model.B,if_pos n]

lemma t_sum (D : Model) {z : Site} (t : z.T = 0) (n : 0 < z.N) (x y : ℝ)
    (a : 0 < D.f z x y) (b : 0 < D.f z (-x) (-y)) :
    D.f z x y + D.f z (-x) (-y) = -2*D.kt x y := by
  rw [t_only D t n] at a b
  rw [t_only D t n,t_only D t n,rel_strict_of_pos a,rel_strict_of_pos b,D.t_even,Row.at2_neg]
  ring

lemma t_lower (D : Model) {z : Site} (t : z.T = 0) (n : 0 < z.N) (x y : ℝ) :
    -2*D.kt x y ≤ D.f z x y + D.f z (-x) (-y) := by
  rw [t_only D t n,t_only D t n,D.t_even,Row.at2_neg]
  linarith only [le_rel (-(D.kt x y + z.t.at2 x y)),le_rel (-(D.kt x y + -z.t.at2 x y))]

lemma n_sum (D : Model) {z : Site} (t : 0 < z.T) (n : z.N = 0) (x y : ℝ)
    (a : 0 < D.f z x y) (b : 0 < D.f z (-x) (-y)) :
    D.f z x y + D.f z (-x) (-y) = -2*D.kn x y := by
  rw [n_only D t n] at a b
  rw [n_only D t n,n_only D t n,rel_strict_of_pos a,rel_strict_of_pos b,D.n_even,Row.at2_neg]
  ring

lemma gain_flat {i : Arm} {p q : ℝ} (lt : p < q) (e : gain i q ≤ gain i p) :
    max i.θ (1-i.θ) ≤ p := by
  unfold gain at e
  have h (b : ℝ) (l : p < b) : min b p < min b q :=
    lt_min ((min_le_right _ _).trans_lt l) ((min_le_right _ _).trans_lt lt)
  apply max_le
  · by_contra! bad
    linarith only [h _ bad,e,min_le_min (le_refl (1-i.θ)) lt.le]
  · by_contra! bad
    linarith only [h _ bad,e,min_le_min (le_refl i.θ) lt.le]

lemma gain_full {i : Arm} {a : ℝ} (h : max i.θ (1-i.θ) ≤ a) : gain i a = 1 := by
  rw [gain,min_eq_left ((max_le_iff.mp h).2),min_eq_left ((max_le_iff.mp h).1)]
  ring

namespace Quartet
variable (q : Quartet D u v w r U V W R)
include q

lemma ux : u.u.x = 0 := ((q.du.dry D).axis q.hu).1
lemma ku : D.u.K 1 0 = D.u.θ-1/2 := ((q.du.dry D).axis q.hu).2
lemma wx0 : w.u.x = D.u.b.x := by rw [q.wx,q.ux,sub_zero]
lemma b_nonneg : 0 ≤ D.u.b.x := q.hw.u_nonneg.trans_eq q.wx0
lemma top_bound : v.u.x ≤ D.u.b.x := by linarith only [q.hr.u_nonneg,q.rx]

lemma kt_sum (h : 0 < D.u.b.x) : -2*D.kt 1 0 = gain D.u D.u.b.x := by
  obtain ⟨a,b⟩ := q.hw.axis_active q.ku (h.trans_eq q.wx0.symm)
  have s := t_sum D q.tw q.nw 1 0 a (by simpa only [neg_zero] using b)
  rw [neg_zero,q.hw.axis_sum q.ku,q.wx0] at s
  exact s.symm

lemma kn_sum (h : 0 < v.u.x) : -2*D.kn 1 0 = gain D.u v.u.x := by
  obtain ⟨a,b⟩ := q.hv.axis_active q.ku h
  have s := n_sum D q.tv q.nv 1 0 a (by simpa only [neg_zero] using b)
  rw [neg_zero,q.hv.axis_sum q.ku] at s
  exact s.symm

lemma kn_nonneg (h : v.u.x=0) : 0 ≤ D.kn 1 0 := by
  obtain ⟨a,b⟩ := q.hv.axis_mid q.ku
  have e : D.kn (-1) 0 = D.kn 1 0 := by simpa only [neg_zero] using D.n_even 1 0
  rw [h,min_eq_right (sub_nonneg.mpr D.u.hi.le), n_only D q.tv q.nv] at a
  rw [h,min_eq_right D.u.lo.le,n_only D q.tv q.nv,e,
    show v.n.at2 (-1) 0 = -v.n.at2 1 0 by simpa only [neg_zero] using v.n.at2_neg 1 0] at b
  linarith only [a,b,le_rel (-(D.kn 1 0 + v.n.at2 1 0)),le_rel (-(D.kn 1 0 + -v.n.at2 1 0))]

theorem floor (a : 0 < v.u.x) : max D.u.θ (1-D.u.θ) ≤ D.u.b.x-v.u.x ∧
    2*D.kt 1 0 = -1 ∧ 2*D.kn 1 0 = -(min (1-D.u.θ) v.u.x + min D.u.θ v.u.x) := by
  have k := q.kt_sum (a.trans_le q.top_bound)
  have l := t_lower D q.tr q.nr 1 0
  rw [neg_zero,q.hr.axis_sum q.ku,q.rx,k] at l
  have low := gain_flat (sub_lt_self _ a) l
  rw [gain_full (low.trans (sub_le_self _ a.le))] at k
  have nk := q.kn_sum a
  unfold gain at nk
  exact ⟨low,by linarith only [k],by linarith only [nk]⟩

lemma same_reverse : D.f w 1 0 = D.f r 1 0 ∧ D.f w (-1) 0 = D.f r (-1) 0 := by
  rw [(q.hw.axis_mid q.ku).1,(q.hw.axis_mid q.ku).2,(q.hr.axis_mid q.ku).1,
    (q.hr.axis_mid q.ku).2,q.wx0,q.rx]
  rcases q.hv.u_nonneg.eq_or_lt with h | h
  · rw [← h,sub_zero]
    exact ⟨rfl,rfl⟩
  obtain ⟨a,b⟩ := max_le_iff.mp (q.floor h).1
  rw [min_eq_left b,min_eq_left a,min_eq_left (b.trans (sub_le_self _ h.le)),
    min_eq_left (a.trans (sub_le_self _ h.le))]
  exact ⟨rfl,rfl⟩

end Quartet

end MaxFive.TwinDup
end
end

/- CaseBothAxis -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.Both

structure Data (D : Model) (u v w r : Site) : Prop where
  ex : D.Exact
  hu : Fit D u 0
  hv : Fit D v 0
  hw : Fit D w 0
  hr : Fit D r D.L
  uw : Pair D u w
  vr : Pair D v r
  du : Dry D u
  dv : Dry D v
  fork : (0<w.T ∧ w.N=0 ∧ r.T=0 ∧ 0<r.N) ∨ (w.T=0 ∧ 0<w.N ∧ 0<r.T ∧ r.N=0)

variable {D : Model} {u v w r : Site}

private lemma sign_change (D : Model) :
    ∃ x y, D.L x y = 2 * D.X.det D.Z ∧ D.L (-x) (-y) = -2 * D.X.det D.Z := by
  let x := D.Z.y-D.X.y
  let y := D.X.x-D.Z.x
  have hx : D.X.at2 x y = D.X.det D.Z := by unfold Row.at2 Row.det x y; ring
  have hz : D.Z.at2 x y = D.X.det D.Z := by unfold Row.at2 Row.det x y; ring
  refine ⟨x,y,?_⟩
  rw [Model.L,Model.L,Row.at2_neg,Row.at2_neg,hx,hz,max_self,max_self]
  exact ⟨rfl, by ring⟩

private lemma same_side {M : Bi} (hu : Fit D u 0) (du : Dry D u) (hw : Fit D w M)
    (hx : w.u.x = 0)
    (h : (|D.v.K 1 0| < u.v.x ∧ u.v.x ≤ w.v.x) ∨
      (|D.v.K 1 0| < -u.v.x ∧ w.v.x ≤ u.v.x)) : w.u.y=u.u.y := by
  obtain ⟨ux,k⟩ := du.axis hu
  apply sub_eq_zero.mp
  apply Cross.linear_zero
  filter_upwards [(hu.near ux k).filter_mono nhdsWithin_le_nhds,
    (hw.near hx k).filter_mono nhdsWithin_le_nhds,D.v.ends u.v,D.v.ends w.v]
    with t ⟨a,_⟩ ⟨b,_⟩ c d
  rw [du] at a
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [c.1 (by linarith only [h₁,neg_le_abs (D.v.K 1 0)])] at a
    rw [d.1 (by linarith only [h₁,h₂,neg_le_abs (D.v.K 1 0)])] at b
    linarith only [a,b,D.f_nonneg w 1 t]
  · rw [c.2.1 (by linarith only [h₁,le_abs_self (D.v.K 1 0)])] at a
    rw [d.2.1 (by linarith only [h₁,h₂,le_abs_self (D.v.K 1 0)])] at b
    linarith only [a,b,D.f_nonneg w 1 t]

namespace Data

variable (h : Data D u v w r)
include h

lemma ux : u.u.x = 0 := (h.du.axis h.hu).1
lemma vx : v.u.x = 0 := (h.dv.axis h.hv).1
lemma kval : D.u.K 1 0 = D.u.θ-1/2 := (h.du.axis h.hu).2

lemma wx : w.u.x = D.u.b.x := by
  have e := h.uw.u 1 0
  simpa only [Row.at2_x,h.ux,zero_add] using e

lemma rx : r.u.x = D.u.b.x := by
  have e := h.vr.u 1 0
  simpa only [Row.at2_x,h.vx,zero_add] using e

lemma changes : ¬ (u.u=v.u ∧ u.v=v.v) := by
  rintro ⟨eu,ev⟩
  have eq (x y : ℝ) : D.L x y = D.A w x y - D.A r x y := by
    have a := h.hu.plus x y
    have b := h.hv.plus x y
    have c := h.hw.plus x y
    have d := h.hr.plus x y
    have p : w.u.at2 x y = r.u.at2 x y := by
      have e := h.uw.u x y
      rw [eu] at e
      linarith only [e,h.vr.u x y]
    have q : w.v.at2 x y = r.v.at2 x y := by
      have e := h.uw.v x y
      rw [ev] at e
      linarith only [e,h.vr.v x y]
    simp only [Pi.zero_apply,eu,ev,h.du.A,h.dv.A,Arm.pos,Arm.center,p,q] at a b c d
    linarith only [a,b,c,d,h.uw.r x y,h.vr.r x y]
  obtain ⟨x,y,a,b⟩ := sign_change D
  rw [eq] at a b
  apply D.ind
  rcases h.fork with ⟨hw,_,_,_⟩ | ⟨_,_,hr,_⟩
  · rw [D.A_zero hw] at a b
    linarith only [a,b,D.A_nonneg r x y,D.A_nonneg r (-x) (-y)]
  · rw [D.A_zero hr] at a b
    linarith only [a,b,D.A_nonneg w x y,D.A_nonneg w (-x) (-y)]

lemma opposite : v.u.y = -u.u.y ∧ v.v.x = -u.v.x := by
  obtain ⟨a,b⟩ := (dry_same h.hu h.hv h.du h.dv).resolve_left h.changes
  rw [a,b]
  simp [Row.neg]

lemma dn : u.v.x ≠ 0 := by
  intro e
  have a := (h.du.off_zero h.hu).mp e
  apply h.changes
  exact ⟨Row.ext (h.ux.trans h.vx.symm) (by rw [h.opposite.1,a,neg_zero]),
    Row.ext (by rw [h.opposite.2,e,neg_zero]) ((h.du.vy h.hu).trans (h.dv.vy h.hv).symm)⟩

lemma small : |D.v.K 1 0| < |u.v.x| :=
  h.du.opposite_strict h.hu h.dv h.hv h.opposite.2 h.dn

lemma positive : 0 < D.u.b.x := by
  refine lt_of_le_of_ne (h.hw.u_nonneg.trans_eq h.wx) ?_
  intro hx
  have a := h.uw.u 0 1
  have b := h.vr.u 0 1
  have c := h.uw.v 1 0
  have d := h.vr.v 1 0
  simp only [Row.at2_x,Row.at2_y,h.opposite.1,h.opposite.2] at a b c d
  have wx := h.wx.trans hx.symm
  have rx := h.rx.trans hx.symm
  have hy : D.u.b.y = 0 := by
    rcases lt_abs.mp h.small with e | e <;> rcases le_total 0 D.v.b.x with p | p
    · have s := same_side h.hu h.du h.hr rx (.inl ⟨e,by linarith only [d,p]⟩)
      linarith only [s,b]
    · have s := same_side h.hv h.dv h.hw wx
        (.inr ⟨by rw [h.opposite.2,neg_neg]; exact e,by linarith only [h.opposite.2,c,p]⟩)
      linarith only [s,a,h.opposite.1]
    · have s := same_side h.hv h.dv h.hw wx
        (.inl ⟨by rw [h.opposite.2]; exact e,by linarith only [h.opposite.2,c,p]⟩)
      linarith only [s,a,h.opposite.1]
    · have s := same_side h.hu h.du h.hr rx (.inr ⟨e,by linarith only [d,p]⟩)
      linarith only [s,b]
  apply D.free
  rw [Row.det,← hx,hy]
  ring

lemma zero_axis : D.H 1 0 = 0 := by
  have wp := h.hw.axis_active h.kval (h.positive.trans_eq h.wx.symm)
  have rp := h.hr.axis_active h.kval (h.positive.trans_eq h.rx.symm)
  have eq : D.f w 1 0 + D.f w (-1) (-0) = D.f r 1 0 + D.f r (-1) (-0) := by
    rw [neg_zero,h.hw.axis_sum h.kval,h.hr.axis_sum h.kval,h.wx,h.rx]
  have wn : 0 < D.f w (-1) (-0) := by simpa only [neg_zero] using wp.2
  have rn : 0 < D.f r (-1) (-0) := by simpa only [neg_zero] using rp.2
  rw [h.ex]
  rcases h.fork with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
  · rw [n_sum D a b _ _ wp.1 wn,t_sum D c d _ _ rp.1 rn] at eq
    linarith only [eq]
  · rw [t_sum D a b _ _ wp.1 wn,n_sum D c d _ _ rp.1 rn] at eq
    linarith only [eq]

lemma signs : D.v.s = -D.u.s := by
  have e := h.hu.sum_pos 1 0
  simp only [Pi.zero_apply,Row.at2_x,h.du.A,h.ux,zero_add,h.zero_axis,
    mul_zero,zero_div,add_zero,mul_one,sub_zero] at e
  have p : 0 < D.u.K 1 0 + max |D.u.K 1 0| |D.u.s/2| := by
    have hm := le_max_right |D.u.K 1 0| |D.u.s/2|
    have av : |D.u.s/2| = 1/2 := by rcases D.u.sign with hu | hu <;> norm_num [hu]
    linarith only [hm,h.kval,D.u.lo,av]
  have n : 0 ≤ D.v.K 1 0 + max |D.v.K 1 0| |u.v.x| := by
    linarith only [neg_le_abs (D.v.K 1 0),le_max_left |D.v.K 1 0| |u.v.x|]
  have ne : D.u.s ≠ D.v.s := by
    intro se
    rw [← se,← mul_add] at e
    exact (add_pos_of_pos_of_nonneg p n).ne' ((mul_eq_zero.mp e.symm).resolve_left D.u.s_ne)
  rcases D.u.sign with su | su <;> rcases D.v.sign with sv | sv <;>
    rw [su,sv] at ne ⊢ <;> first | exact (ne rfl).elim | norm_num

end Data
end MaxFive.TwinDup.Both
end
end


import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup010
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup011
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup006

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Chart
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Real

structure Chart where
  x : ℝ
  y : ℝ
  z : ℝ

namespace Chart

def pt (p : Chart) : Point := (p.z,log p.x,log p.y)
def r (p : Chart) := log p.z - log (p.y-p.x)
def l (p : Chart) := p.r + log p.x + log p.x
def m (p : Chart) := p.r + log p.x + log p.y
def n (p : Chart) := p.r + log p.y + log p.y
def tail (p : Chart) (C : ℝ) := log (p.x+C) - log p.x - log p.z

structure Regular (A Z : ℝ) (p : Chart) : Prop where
  px : 1 ≤ p.x
  gap : 0 < p.y-p.x
  sep : 1 ≤ A*(p.y-p.x)
  upper : p.y≤A
  pz : 0 < p.z
  zlo : Z≤A*p.z
  zhi : p.z<Z
  log_bound : log p.y < 2*π

variable {p q : Chart} {A Z δ h C : ℝ} {i : Index}

theorem Regular.xp (hp : Regular A Z p) : 0<p.x := lt_of_lt_of_le zero_lt_one hp.px
theorem Regular.xy (hp : Regular A Z p) : p.x < p.y := sub_pos.mp hp.gap
theorem Regular.yp (hp : Regular A Z p) : 0<p.y := hp.xp.trans hp.xy
theorem Regular.xu (hp : Regular A Z p) : p.x≤A := hp.xy.le.trans hp.upper

theorem Regular.inside (hp : Regular A Z p) : InBox Z p.pt :=
  ⟨⟨hp.pz.le,hp.zhi⟩,⟨log_nonneg hp.px,
      (log_lt_log hp.xp hp.xy).trans hp.log_bound⟩,
    log_nonneg (hp.px.trans hp.xy.le),hp.log_bound⟩

theorem z_near (hp : Regular A Z p) (hq : Regular A Z q) (hd : δ ≤ Z*h)
    (hd' : |p.z-q.z|≤δ) : |log p.z-log q.z| ≤ A*h := by
  have hz := hp.pz.trans hp.zhi
  have lo {w} (hw : Z≤A*w) : 1≤A/Z*w := by
    rw [div_mul_eq_mul_div,one_le_div hz]
    exact hw
  have hw := log_diff hp.pz hq.pz (lo hp.zlo) (lo hq.zlo) (hd'.trans hd)
  rw [←mul_assoc,div_mul_cancel₀ _ hz.ne'] at hw
  exact hw

def ratio (A : ℝ) := A+2*A^2+2

theorem near (hp : Regular A Z p) (hq : Regular A Z q)
    (hd : δ≤Z*h) (hc : 0≤C) (ha : 1≤A) (hh : 0<h)
    (hi : Cell δ h i p.pt) (hi' : Cell δ h i q.pt) :
    |p.l-q.l|≤ratio A*h ∧ |p.m-q.m|≤ratio A*h ∧ |p.n-q.n|≤ratio A*h ∧
      |p.tail C-q.tail C|≤ratio A*h := by
  obtain ⟨hz,hx,hy⟩ := cell_dist hi hi'
  simp only [pt] at hz hx hy
  have hw := z_near hp hq hd hz
  have hx' := diff_log hp.xp hq.xp hp.xu hq.xu hx
  have hy' := diff_log hp.yp hq.yp hp.upper hq.upper hy
  have hg : |(p.y-p.x)-(q.y-q.x)|≤2*A*h := by
    rw [abs_le] at *
    constructor <;> linarith only [hx',hy']
  have hgap := log_diff hp.gap hq.gap hp.sep hq.sep hg
  have hg' := log_diff (B:=1) (add_pos_of_pos_of_nonneg hp.xp hc)
    (add_pos_of_pos_of_nonneg hq.xp hc) (by linarith only [hp.px,hc])
    (by linarith only [hq.px,hc]) (show |(p.x+C)-(q.x+C)|≤A*h by
      rwa [add_sub_add_right_eq_sub])
  simp only [l,m,n,r,ratio,tail,abs_le] at *
  have he := mul_le_mul_of_nonneg_right (show A ≤ A^2 by nlinarith) hh.le
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [hw,hx,hy,hgap,hg',hh,he]

end Chart

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Physical
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Real ChenMoving.Box

def top (p : Lift) := p.n^2*p.t*p.s
def bot (p : Lift) := p.v^2*p.t*p.s

structure Physical (G : Grid) (k : ℤ) (Z C α β L : ℝ) (p : Lift)
    (dta : Chart) : Prop extends Lift.Inside G k p where
  reg : Chart.Regular G.A Z dta
  pos : 0<p.c
  upper : p.c≤L
  left : log (top p:ℝ) = dta.l + α
  mid : log (p.size:ℝ) = dta.m + α
  right : log (bot p:ℝ) = dta.n + α
  ratio : log (p.c:ℝ) - log (p.a:ℝ) = dta.tail C + β

def lowD (G : Grid) := G.R*G.S
def highD (G : Grid) := G.A*G.R*(G.A*G.S)

variable {G : Grid} {k : ℤ} {Z C α β L : ℝ} {p q : Lift} {t u : Chart}

theorem topBound {x : ℤ} (hx : 0<x) (ha : x≤G.A*G.R) (hp : Lift.Inside G k p) :
    0<x^2*p.t*p.s ∧ x^2*p.t*p.s≤highD G ^ 2 := by
  have ht := hp.t
  have hs := hp.s
  have hr := G.pr
  have hw := G.pt
  have hv := G.ps
  refine ⟨by positivity,?_⟩
  rw [highD,mul_pow,mul_assoc (x^2)]
  exact mul_le_mul (pow_le_pow_left₀ hx.le ha 2)
    (by rw [sq]; exact mul_le_mul hp.ta hp.sa hs.le (by positivity))
    (by positivity) (by positivity)

theorem highA (hp : Lift.Inside G k p) : p.a ≤ highD G :=
  mul_le_mul hp.na hp.ta hp.t.le (hp.n.le.trans hp.na)

theorem lowA (hp : Lift.Inside G k p) : lowD G ≤ p.a :=
  mul_le_mul hp.nr hp.ts G.ps.le hp.n.le

theorem sizeHigh (hp : Lift.Inside G k p) : p.size ≤ highD G ^ 2 := by
  rw [sq]
  exact mul_le_mul (highA hp) (mul_le_mul hp.va hp.sa hp.s.le (hp.v.le.trans hp.va))
    hp.toData.pb.le (hp.toData.pa.le.trans (highA hp))

theorem productHigh (hp : Physical G k Z C α β L p t)
    (hq : Physical G k Z C α β L q u) :
    ((p.a*q.c:ℤ):ℝ) ≤ (highD G:ℝ)*L := by
  rw [Int.cast_mul]
  exact mul_le_mul (Int.cast_le.mpr (highA hp.toInside)) hq.upper
    (Int.cast_nonneg hq.pos.le)
    (Int.cast_nonneg (hp.toData.pa.le.trans (highA hp.toInside)))

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Residue
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Real ChenMoving.Box

structure Dot where
  m : ℕ
  n : ℕ
  r : ℕ
  s : ℕ
  t : ℕ
  deriving DecidableEq

theorem Dot.ext {x y : Dot} (h0 : x.m=y.m) (h1 : x.n=y.n) (h2 : x.r=y.r) (h3 : x.s=y.s) (h4 : x.t=y.t) : x=y := by
  cases x
  cases y
  simp_all

namespace Dot

def v (k : ℕ) (p : Dot) := p.n+k*p.r
def c (p : Dot) := (p.m*p.n+2)/(p.r*p.s)
def d (k : ℕ) (p : Dot) := (p.m*(p.v k)+2)/(p.r*p.t)
def step (p : Dot) := p.r*p.s*p.t
def lift (k : ℕ) (p : Dot) : Lift := ⟨p.n,p.v k,p.t,p.s,p.c,p.d k⟩
def chart (X : ℝ) (k : ℕ) (p : Dot) : Chart :=
  ⟨(p.m:ℝ)*p.n/X, (p.m:ℝ)*(p.v k)/X,(p.step:ℝ)/p.m⟩

structure Valid (k : ℕ) (p : Dot) : Prop where
  m : 0<p.m
  n : 0<p.n
  r : 0<p.r
  s : 0<p.s
  t : 0<p.t
  left : p.r*p.s ∣ p.m*p.n+2
  right : p.r*p.t ∣ p.m*p.v k+2

variable {k : ℕ} {p q : Dot}

theorem Valid.ec (hp : Valid k p) : p.r*p.s*p.c = p.m*p.n+2 :=
  Nat.mul_div_cancel' hp.left

theorem Valid.ed (hp : Valid k p) : p.r*p.t*p.d k = p.m*p.v k+2 :=
  Nat.mul_div_cancel' hp.right

theorem Valid.pc (hp : Valid k p) : 0<p.c := by
  by_contra! hz
  have he := hp.ec
  rw [Nat.eq_zero_of_le_zero hz,mul_zero] at he
  omega

theorem Valid.pv (hp : Valid k p) : 0<p.v k :=
  hp.n.trans_le (Nat.le_add_right _ _)

theorem Valid.det (hp : Valid k p) : (p.lift k).value = -2*(k:ℤ) := by
  have he : (p.r:ℤ)*p.s*p.c = (p.m:ℤ)*p.n+2 := by exact_mod_cast hp.ec
  have hf : (p.r:ℤ)*p.t*(p.d k) = (p.m:ℤ)*(p.v k)+2 := by exact_mod_cast hp.ed
  have hr : 0<(p.r:ℤ) := by exact_mod_cast hp.r
  have hv : (p.v k:ℤ)= p.n+(k:ℤ)*p.r := by simp [v]
  apply mul_left_cancel₀ hr.ne'
  unfold Lift.value Lift.a Lift.b
  simp only [lift]
  linear_combination (p.n:ℤ)*hf - (p.v k:ℤ)*he - 2*hv

theorem Valid.data (hp : Valid k p) : Lift.Data (-2*(k:ℤ)) (p.lift k) :=
  ⟨Int.natCast_pos.mpr hp.n,Int.natCast_pos.mpr hp.pv,Int.natCast_pos.mpr hp.t,
    Int.natCast_pos.mpr hp.s,hp.det⟩

theorem lift_inj (hk : 0<k) (hp : Valid k p) (hq : Valid k q)
    (h : p.lift k=q.lift k) : p=q := by
  simp only [lift,Lift.mk.injEq,Int.natCast_inj] at h
  obtain ⟨hn,hv,ht,hs,hc,_⟩ := h
  unfold v at hv
  rw [hn] at hv
  have hr := Nat.eq_of_mul_eq_mul_left hk (Nat.add_left_cancel hv)
  have hm := hp.ec
  rw [hr,hs,hc,hq.ec,hn] at hm
  exact Dot.ext (Nat.eq_of_mul_eq_mul_right hq.n
    (Nat.add_right_cancel hm).symm) hn hr hs ht

end Dot

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.DotLog
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Real ChenMoving.Box

namespace Dot

variable {k : ℕ} {p : Dot} {X : ℝ}

theorem chart_gap (X : ℝ) (p : Dot) (k : ℕ) :
    (p.chart X k).y-(p.chart X k).x = (p.m:ℝ)*k*p.r/X := by
  simp only [chart,v,Nat.cast_add,Nat.cast_mul]
  ring

theorem Valid.logX (hp : Valid k p) (hx : 0<X) :
    log (p.chart X k).x = log p.m + log p.n - log X := by
  have := hp.m
  have := hp.n
  simp only [chart]
  rw [log_div (by positivity) hx.ne',log_mul (by positivity) (by positivity)]

theorem Valid.logY (hp : Valid k p) (hx : 0<X) :
    log (p.chart X k).y = log p.m + log (p.v k) - log X := by
  have := hp.m
  have := hp.pv
  simp only [chart]
  rw [log_div (by positivity) hx.ne',log_mul (by positivity) (by positivity)]

theorem Valid.logZ (hp : Valid k p) (X : ℝ) :
    log (p.chart X k).z = log p.r + log p.s + log p.t - log p.m := by
  have hr := hp.r
  have hs := hp.s
  have ht := hp.t
  have hm := hp.m
  simp only [chart,step,Nat.cast_mul]
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]

theorem Valid.logR (hp : Valid k p) (hx : 0<X) (hk : 0<k) :
    (p.chart X k).r = log p.s + log p.t - 2 * log p.m - log k + log X := by
  have hr := hp.r
  have hm := hp.m
  rw [Chart.r,hp.logZ,chart_gap,log_div (by positivity) hx.ne',
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  ring

theorem Valid.logC (hp : Valid k p) (hx : 0<X) :
    log ((p.chart X k).x+2/X) = log p.r + log p.s + log p.c - log X := by
  have hr := hp.r
  have hs := hp.s
  have hc := hp.pc
  have he : (p.m:ℝ)*p.n+2=(p.r:ℝ)*p.s*p.c := by exact_mod_cast hp.ec.symm
  simp only [chart,←add_div,he]
  rw [log_div (by positivity) hx.ne',log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]

end Dot

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.DotFit
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Real ChenMoving.Box

namespace Dot

structure Bounds (G : Grid) (k : ℕ) (p : Dot) : Prop extends Valid k p where
  nr : G.R≤p.n
  vr : (p.v k:ℤ) ≤ G.A*G.R
  ts : G.S≤p.t
  ss : G.S≤p.s
  ta : (p.t:ℤ)≤G.A*G.S
  sa : (p.s:ℤ)≤G.A*G.S

structure Fit (G : Grid) (k : ℕ) (X Z L : ℝ) (p : Dot) : Prop extends Bounds G k p where
  reg : Chart.Regular G.A Z (p.chart X k)
  upper : p.c≤L

variable {G : Grid} {k : ℕ} {p : Dot} {X Z L : ℝ}

theorem Bounds.inside (hp : Bounds G k p) : Lift.Inside G (-2*(k:ℤ)) (p.lift k) := by
  have hv : (p.n:ℤ) ≤ p.v k := by exact_mod_cast Nat.le_add_right p.n (k*p.r)
  exact ⟨hp.toValid.data,hp.nr,hp.nr.trans hv,hp.ts,hp.ss,hv.trans hp.vr,
    hp.vr,hp.ta,hp.sa⟩

theorem Fit.physical (hp : Fit G k X Z L p) (hx : 0<X) (hk : 0<k) :
    Physical G (-2*(k:ℤ)) Z (2/X) (log k + log X) 0 L (p.lift k) (p.chart X k) := by
  have h := hp.toValid
  have hn := h.n
  have hv := h.pv
  have ht := h.t
  have hs := h.s
  refine ⟨hp.toBounds.inside,hp.reg,Int.natCast_pos.mpr h.pc,by simpa [lift] using hp.upper,
    ?_,?_,?_,?_⟩
  · rw [Chart.l,h.logR hx hk,h.logX hx]
    simp only [top,lift]
    push_cast
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    push_cast
    ring
  · rw [Chart.m,h.logR hx hk,h.logX hx,h.logY hx]
    simp only [Lift.size,Lift.a,Lift.b,lift]
    push_cast
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    ring
  · rw [Chart.n,h.logR hx hk,h.logY hx]
    simp only [bot,lift]
    push_cast
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    push_cast
    ring
  · rw [Chart.tail,h.logC hx,h.logX hx,h.logZ]
    simp only [Lift.a,lift]
    push_cast
    rw [log_mul (by positivity) (by positivity)]
    ring

end Dot

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrefixAlgebra
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box

variable {α β : Type*}

theorem pair_mono {U V : Finset α} (f : α → β) (h : U⊆V) :
    pairs U f ⊆ pairs V f := by
  intro x hx
  obtain ⟨a,b,c⟩ := mem_pairs.mp hx
  exact mem_pairs.mpr ⟨h a,h b,c⟩

theorem pair_disjoint {U V : Finset α} (f : α → β) (h : Disjoint U V) :
    Disjoint (pairs U f) (pairs V f) :=
  disjoint_left.mpr fun _ hx hy => disjoint_left.mp h (mem_pairs.mp hx).1 (mem_pairs.mp hy).1

theorem pair_add {U V W : Finset α} (f : α → β) (hv : V⊆U) (hw : W⊆U)
    (hd : Disjoint V W) :
    ((pairs V f).card:ℝ)+(pairs W f).card≤(pairs U f).card := by
  have hu := card_le_card (union_subset (pair_mono f hv) (pair_mono f hw))
  rw [card_union_of_disjoint (pair_disjoint f hd)] at hu
  exact_mod_cast hu

theorem two_scale {x y M s : ℝ} (hx : x^2 ≤ M*s^2)
    (hy : y^2 ≤ M) (hs : 0< s) : (x+y)^2 ≤ M*(s+1)^2 := by
  apply le_of_mul_le_mul_left _ hs
  linarith only [sq_nonneg (x-s*y),
    mul_le_mul_of_nonneg_left hx (show 0≤ s+1 by positivity),
    mul_le_mul_of_nonneg_left hy (show 0≤ s*(s+1) by positivity)]

theorem join_prefix {x y z L R P H s m : ℝ} (hx : x^2 ≤ L*H*s^2)
    (hy : y^2 ≤ R*H*s^2) (hz : z^2 ≤ R*H) (he : L+R≤P)
    (hp : 0≤H) (hl : 0≤L) (hr : 0≤R) (hs : 0< s)
    (hm : 0≤ m) (h : m≤x+(y+z)) :
    m^2 ≤ P*(H*2)*(s+1)^2 := by
  rw [←add_assoc] at h
  apply (pow_le_pow_left₀ hm h 2).trans
  refine two_scale ?_ ?_ hs
  · linarith only [sq_nonneg (x-y),hx,hy,
      mul_le_mul_of_nonneg_right he (show 0≤H*s^2 by positivity)]
  · linarith only [hz,mul_le_mul_of_nonneg_right he hp,
      mul_nonneg hl hp,mul_nonneg hr hp]

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Prefix
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box

variable {α β : Type*} {U : Finset α} {f : α → β} {w : α → ℕ → ℂ}
  {K : ℝ} {J : ℕ}

def pref (U : Finset α) (w : α → ℕ → ℂ) (a : ℕ) (b : α → ℕ) :=
  ∑ x∈U,‖∑ n∈Ico a (b x),w x n‖

def Blocks (U : Finset α) (f : α → β) (w : α → ℕ → ℂ) (K : ℝ) (J : ℕ) :=
  ∀ V : Finset α,V ⊆ U → ∀ a b : ℕ,a≤b → b≤J →
    pref V w a (fun _ => b)^2 ≤ (pairs V f).card*(K*((b:ℝ)-a))

theorem pref_pos (U : Finset α) (w : α → ℕ → ℂ) (a : ℕ) (b : α → ℕ) :
    0 ≤ pref U w a b := sum_nonneg fun _ _ => norm_nonneg _

theorem pref_split (U : Finset α) (w : α → ℕ → ℂ) (b : α → ℕ)
    {a d : ℕ} (had : a≤d) (he : ∀ x∈U,d ≤ b x) :
    pref U w a b ≤ pref U w d b + pref U w a (fun _ => d) := by
  unfold pref
  rw [←sum_add_distrib]
  refine sum_le_sum (fun x hx => ?_)
  rw [←sum_Ico_consecutive _ had (he x hx),add_comm]
  exact norm_add_le _ _

theorem pref_bound (hk : 0≤K) (hw : Blocks U f w K J)
    (b : α → ℕ) {V : Finset α} (hu : V⊆U) (s a : ℕ)
    (he : a+2^s≤J) (hb : ∀ x∈V,a≤b x ∧ b x≤a+2^s) :
    pref V w a b^2 ≤ (pairs V f).card*(K*2^s)*((s:ℝ)+1)^2 := by
  induction s generalizing V a with
  | zero =>
    have h : pref V w a b ≤ pref V w a (fun _ => a+1) := by
      refine sum_le_sum fun x hx => ?_
      have hx' := hb x hx
      by_cases hm : b x=a+1
      · rw [hm]
      · rw [show b x=a by simp only [pow_zero] at hx'; omega]
        simp
    apply (pow_le_pow_left₀ (pref_pos ..) h 2).trans
    simpa using hw V hu a (a+1) le_self_add (by simpa using he)
  | succ s ih =>
    let d := a+2^s
    let A := fun x => b x≤d
    let V₁ := V.filter A
    let V₂ := V.filter (fun x => ¬ A x)
    have ha : a≤d := Nat.le_add_right _ _
    have hJ : d+2^s ≤ J := by unfold d; rw [pow_succ] at he; omega
    have hd := (Nat.le_add_right d (2^s)).trans hJ
    have hv₁ : V₁⊆V := filter_subset .. 
    have hv₂ : V₂⊆V := filter_subset ..
    have dd : Disjoint V₁ V₂ := by
      exact disjoint_left.mpr fun _ hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2
    have hm (x) (hx : x∈V₂) : d≤b x := le_of_not_ge (mem_filter.mp hx).2
    have hl := ih (hv₁.trans hu) a hd (fun x hx =>
      ⟨(hb _ (hv₁ hx)).1,(mem_filter.mp hx).2⟩)
    have hr := ih (hv₂.trans hu) d hJ (fun x hx => by
      refine ⟨hm _ hx,?_⟩
      have := (hb _ (hv₂ hx)).2
      rw [pow_succ] at this
      unfold d
      omega)
    have hz := hw V₂ (hv₂.trans hu) a d ha hd
    rw [show (d:ℝ)-a=2^s by unfold d;push_cast;ring] at hz
    have ht : pref V w a b = pref V₁ w a b + pref V₂ w a b :=
      (sum_filter_add_sum_filter_not V A _).symm
    rw [Nat.cast_succ,pow_succ (2:ℝ),←mul_assoc K]
    exact join_prefix hl hr hz (pair_add f hv₁ hv₂ dd) (by positivity)
      (by positivity) (by positivity) (by positivity) (pref_pos ..)
      (ht.le.trans (add_le_add le_rfl (pref_split V₂ w b ha hm)))

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Window
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box

variable {α β : Type*} {U : Finset α} {f : α → β} {w : α → ℕ → ℂ}
  {K : ℝ} {s : ℕ}

def window (U : Finset α) (w : α → ℕ → ℂ) (a b : α → ℕ) :=
  ∑ x∈U,‖∑ n∈Ico (a x) (b x),w x n‖

theorem window_bound (hk : 0≤K) (hw : Blocks U f w K (2^s))
    (a b : α → ℕ) (ha : ∀ x∈U,a x≤b x) (hb : ∀ x∈U,b x≤2^s) :
    window U w a b ^ 2 ≤ (pairs U f).card*(K*2^s)*((s:ℝ)+1)^2*4 := by
  have he : 0+2^s≤2^s := by omega
  have hl := pref_bound hk hw a (Subset.refl U) s 0 he
    (fun x hx => ⟨Nat.zero_le _,by simpa using (ha _ hx).trans (hb _ hx)⟩)
  have hr := pref_bound hk hw b (Subset.refl U) s 0 he
    (fun x hx => ⟨Nat.zero_le _,by simpa using hb _ hx⟩)
  have h : window U w a b ≤ pref U w 0 a+pref U w 0 b := by
    unfold pref window
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro x hx
    rw [←sum_Ico_consecutive _ (Nat.zero_le _) (ha x hx)]
    exact le_trans (le_of_eq (by
      rw [show (∑ n∈Ico (a x) (b x),w x n) =
        -(∑ n∈Ico 0 (a x),w x n)+((∑ n∈Ico 0 (a x),w x n)+
          (∑ n∈Ico (a x) (b x),w x n)) from (neg_add_cancel_left ..).symm]))
      ((norm_add_le _ _).trans_eq (by rw [norm_neg]))
  apply (pow_le_pow_left₀ (sum_nonneg (fun _ _ => norm_nonneg _)) h 2).trans
  linarith only [hl,hr,sq_nonneg (pref U w 0 a-pref U w 0 b)]

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Widths
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Real ChenMoving.Box

def width (G : Grid) (h : ℝ) := Chart.ratio (G.A:ℝ) * h

structure Narrow (G : Grid) (k : ℤ) (B : ℕ) (L h : ℝ) : Prop where
  shape : ((highD G ^ 2:ℤ):ℝ)*width G h ≤
    (((B:ℤ)*(G.K*G.R*G.S)*G.S:ℤ):ℝ)
  singular : (|k|:ℝ) * (((highD G ^ 2:ℤ):ℝ)*width G h) < ((lowD G ^ 2:ℤ):ℝ)
  diagonal : (highD G:ℝ)*L*width G h ≤ (((B:ℤ)*(G.R*G.V):ℤ):ℝ)

variable {G : Grid} {k : ℤ} {Z C α β L h : ℝ} {p q : Lift} {t u : Chart} {B : ℕ}

theorem int_log {m n H : ℤ} (hm : 0< m) (hn : 0<n) (ha : m≤H) (hb : n≤H)
    {x y : ℝ} (hx : log (m:ℝ) = x+α) (hy : log (n:ℝ) = y+α)
    (hu : |x-y| ≤ h) : ((|m-n|:ℤ):ℝ) ≤ (H:ℝ)*h := by
  rw [Int.cast_abs,Int.cast_sub]
  apply diff_log (by exact_mod_cast hm) (by exact_mod_cast hn)
    (Int.cast_le.mpr ha) (Int.cast_le.mpr hb)
  rwa [hx,hy,add_sub_add_right_eq_sub]

theorem cross_le (hp : Physical G k Z C α β L p t)
    (hq : Physical G k Z C α β L q u) (hw : Narrow G k B L h)
    (hc : |t.tail C-u.tail C|≤width G h) :
    |Lift.cross (p,q)| ≤ (B:ℤ)*(G.R*G.V) := by
  have ha := hp.toData.pa
  have hb := hq.toData.pa
  have hx := hp.pos
  have hy := hq.pos
  change |p.a*q.c-q.a*p.c|≤_
  apply (Int.cast_le (R:=ℝ)).mp
  rw [Int.cast_abs,Int.cast_sub]
  apply le_trans _ hw.diagonal
  apply diff_log (by positivity) (by positivity) (productHigh hp hq) (productHigh hq hp)
  rw [Int.cast_mul,Int.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),abs_le]
  rw [abs_le] at hc
  constructor <;> linarith only [hp.ratio,hq.ratio,hc]

theorem regular_size (hp : Physical G k Z C α β L p t)
    (hq : Physical G k Z C α β L q u) (hw : Narrow G k B L h)
    (hc : |t.m-u.m|≤width G h) :
    |k*(p.size-q.size)|<p.a*q.a := by
  have hz := int_log hp.toData.sz hq.toData.sz (sizeHigh hp.toInside) (sizeHigh hq.toInside)
    hp.mid hq.mid hc
  have hi : lowD G ^ 2 ≤ p.a*q.a := by
    rw [sq]
    exact mul_le_mul (lowA hp.toInside) (lowA hq.toInside)
      (mul_pos G.pr G.ps).le hp.toData.pa.le
  rw [abs_mul]
  apply (Int.cast_lt (R:=ℝ)).mp
  rw [Int.cast_mul,Int.cast_abs]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz (abs_nonneg _))
    (hw.singular.trans_le (Int.cast_le.mpr hi))

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChartEnergy
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Real ChenMoving.Box

variable {G : Grid} {k : ℤ} {Z C α β L h δ : ℝ} {p q : Lift} {t u : Chart} {B : ℕ}

theorem close {i : Index} (hp : Physical G k Z C α β L p t)
    (hq : Physical G k Z C α β L q u) (hw : Narrow G k B L h)
    (hh : 0<h) (hd : δ≤Z*h) (hc : 0≤C)
    (hi : Cell δ h i t.pt) (hi' : Cell δ h i u.pt) :
    Lift.Close G k B (p,q) := by
  obtain ⟨hl,hm,hr,ht⟩ := Chart.near hp.reg hq.reg hd hc (by exact_mod_cast G.pa) hh hi hi'
  refine ⟨?_,?_,cross_le hp hq hw ht,regular_size hp hq hw hm⟩
  · have hp' := topBound hp.n hp.na hp.toInside
    have hq' := topBound hq.n hq.na hq.toInside
    exact (Int.cast_le (R:=ℝ)).mp
      ((int_log hp'.1 hq'.1 hp'.2 hq'.2 hp.left hq.left hl).trans hw.shape)
  · have hp' := topBound hp.v hp.va hp.toInside
    have hq' := topBound hq.v hq.va hq.toInside
    exact (Int.cast_le (R:=ℝ)).mp
      ((int_log hp'.1 hq'.1 hp'.2 hq'.2 hp.right hq.right hr).trans hw.shape)

theorem mesh {N : ℕ} (he : h*N=2*π) (hd : 0<δ) (he' : δ*N=Z) :
    δ≤Z*h := by
  rw [←he',mul_assoc,mul_comm (N:ℝ),he]
  exact le_mul_of_one_le_right hd.le (by linarith only [Real.pi_gt_three])

def bins (δ h : ℝ) (y : Lift → Chart) (p : Lift) := tile δ h (y p).pt

theorem chart_energy {U : Finset Lift} {D M N J : ℕ} {y : Lift → Chart}
    (hk : k≠0) (hg : G.admissible k)
    (hd : Mat.tauBound (max (G.need k) M) D)
    (hh : 0<h) (he : h*N=2*π) (hδ : 0<δ) (he' : δ*N=Z)
    (hw : Narrow G k B L h) (hc : 0≤C)
    (hp : ∀ p∈U,Physical G k Z C α β L p (y p))
    (hj : ∀ p∈U, |Lift.level k p|≤(J:ℤ))
    (hm : ∀ p∈U, p.size.natAbs≤M)
    (hv : ∀ p∈U,∀ q∈U, (Lift.multiple (p,q)).natAbs≤M) :
    (pairs U (bins δ h y)).card ≤ Lift.complexity G k B D J U.card := by
  have hi (p) (hu : p∈U) := (tile_ok hh he hδ he' (hp p hu).reg.inside).2
  refine Lift.energy _ hk hg hd (fun p hu => (hp p hu).toInside) hj hm ?_ ?_
  · intro r hr
    obtain ⟨a,b,_⟩ := Lift.together_iff.mp hr
    exact hv r.1 a r.2 b
  · intro r hr
    obtain ⟨a,b,heq,_⟩ := Lift.together_iff.mp hr
    apply close (hp _ a) (hp _ b) hw hh (mesh he hδ he') hc (hi _ a)
    unfold bins at heq
    rw [heq]
    exact hi _ b

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ArithmeticMean
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Real ChenMoving.Box

theorem cost_nonneg {Z A : ℝ} (hz : 0≤Z) (ha : 0≤A) (S : Finset ℕ) (J : ℕ) (P : ℝ) :
    0 ≤ cost S J Z A P := by
  have hh : 0 ≤ (harmonic J:ℝ) := by unfold harmonic; positivity
  unfold cost
  positivity

theorem arithmetic {G : Grid} {k : ℤ} {U : Finset Lift} {y : Lift → Chart}
    {Z C α β L h δ : ℝ} {D M N I B : ℕ}
    {F : Finset ℤ} {a b : ℤ → ℂ} {S : Finset ℕ} {J : ℕ} {A P : ℝ} {c : ℕ → ℂ}
    (hk : k≠0) (hg : G.admissible k)
    (hd : Mat.tauBound (max (G.need k) M) D)
    (hh : 0<h) (he : h*N=2*π) (hδ : 0<δ) (he' : δ*N=Z)
    (hw : Narrow G k B L h) (hc : 0≤C)
    (hp : ∀ p∈U,Physical G k Z C α β L p (y p))
    (hi : ∀ p∈U, |Lift.level k p|≤(I:ℤ))
    (hm : ∀ p∈U, p.size.natAbs≤M)
    (hv : ∀ p∈U,∀ q∈U, (Lift.multiple (p,q)).natAbs≤M)
    (hS : ∀ n∈S,n≤J) (hz : ∀ n∈S,Z*n≤1) (hw' : band F h)
    (ha : Budget F A P a) (hb : Budget F A P b) (hc' : ∀ j∈S,‖c j‖≤1) :
    δ*h^2*(∑ p∈U,‖eval F a b S c (y p).pt‖)^2 ≤
      (Lift.complexity G k B D I U.card:ℝ)*(54*cost S J Z A P) := by
  have hZ : 0≤Z := by rw [←he']; positivity
  have hu (p) (h : p∈U) := tile_ok hh he hδ he' (hp p h).reg.inside
  have hj (j) (hs : j∈S) : δ*j≤h := by
    calc
      _ ≤ Z*h*j := mul_le_mul_of_nonneg_right (mesh he hδ he') (by positivity)
      _ = Z*j*h := by ring
      _ ≤ h := mul_le_of_le_one_left hh.le (hz j hs)
  apply (sample_box U (fun p => (y p).pt) (bins δ h y)
    hZ hS hz hw' hh he hδ he' hj ha hb hc' (fun p h => (hu p h).1)
    (fun p h => (hu p h).2)).trans
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (chart_energy hk hg hd hh he hδ he' hw hc hp hi hm hv))
    (mul_nonneg (by norm_num) (cost_nonneg hZ
      ((show 0≤ mass F a by unfold mass; positivity).trans ha.l2) S J P))

end ChenMoving.Mellin
end
end

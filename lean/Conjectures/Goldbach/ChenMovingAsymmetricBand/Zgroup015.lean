import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup014

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoxShape
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ}

structure Shape (s : Scale ι) (r : ι → Ranges) (b d : ℝ) : Prop where
  m₀ : Count s (fun i => (r i).m₀) (1-b)
  m₁ : Count s (fun i => (r i).m₁) (1-b)
  n₀ : Count s (fun i => (r i).n₀) b
  n₁ : Count s (fun i => (r i).n₁) b
  r₀ : Count s (fun i => (r i).r₀) b
  r₁ : Count s (fun i => (r i).r₁) b
  s₀ : Count s (fun i => (r i).s₀) (d-b)
  s₁ : Count s (fun i => (r i).s₁) (d-b)
  low : 1/3 ≤ b
  mid : b≤d
  high : d<1/2

namespace Ranges
def depth (r : Ranges) := Nat.log 2 (r.m₀ / r.hi)
def span (r : Ranges) := (r.hi:ℝ)/r.m₀
def length (r : Ranges) := ⌈(r.y+2:ℝ)/(r.r₀*r.s₀)+1⌉₊
def index (r : Ranges) (k : ℕ) := ⌈2*(k:ℝ)*r.length/(r.n₀*r.s₀)+1⌉₊

theorem shifts {r : Ranges} (h : 0<r.hi) (hm : r.hi≤r.m₀) :
    r.hi*2^r.depth≤r.m₀ := by
  rw [mul_comm]
  apply (Nat.le_div_iff_mul_le h).mp
  exact Nat.pow_log_le_self _ (Nat.div_pos hm h).ne'

theorem span_le {r : Ranges} (h : 0<r.hi) (hm : r.hi≤r.m₀) :
    r.span*((2^r.depth:ℕ):ℝ)≤1 := by
  have ht := h.trans_le hm
  rw [span,div_mul_eq_mul_div,div_le_one (by positivity)]
  exact_mod_cast shifts h hm

end Ranges

namespace Shape

theorem y (hr : Shape s r b d) : Count s (fun i => (r i).y) 1 :=
  (hr.m₁.mul hr.n₁).adjust (by ring)
theorem lo (hr : Shape s r b d) : Count s (fun i => (r i).lo) (2*d-b) :=
  ((hr.r₀.mul hr.s₀).mul hr.s₀).adjust (by ring)
theorem hi (hr : Shape s r b d) : Count s (fun i => (r i).hi) (2*d-b) :=
  ((hr.r₁.mul hr.s₁).mul hr.s₁).adjust (by ring)
theorem depth (hr : Shape s r b d) : Count s (fun i => 2^(r i).depth) (1-2*d) :=
  ((hr.m₀.div hr.hi (by linarith only [hr.high])).dyadic).adjust (by ring)
theorem span (hr : Shape s r b d) : Rate s (fun i => (r i).span) (-(1-2*d)) :=
  (hr.hi.rate.div hr.m₀.rate).adjust (by ring)
theorem length (hr : Shape s r b d) : Count s (fun i => (r i).length) (1-d) := by
  have h₂ := (s.fixed (by norm_num : (0:ℝ)<2))
  exact (((hr.y.rate.add h₂).div (hr.r₀.rate.mul hr.s₀.rate)).adjust
    (show max (1:ℝ) 0-(b+(d-b))=1-d by norm_num)).integer (by linarith only [hr.high])
theorem index (hr : Shape s r b d) (hk : Count s k 0) :
    Count s (fun i => (r i).index (k i)) (1-2*d) := by
  have hu := ((hk.rate.smul (by norm_num : (0:ℝ)<2)).mul hr.length.rate).div
    (hr.n₀.rate.mul hr.s₀.rate)
  exact (hu.adjust (show 0+(1-d)-(b+(d-b))=1-2*d by ring)).integer (by linarith only [hr.high])

end Shape

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SizeFactor
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ}

namespace Ranges

def amp (r : Ranges) (k : ℕ) (X : ℝ) : ℕ :=
  ⌈max (max (max ((r.n₁:ℝ)/r.n₀) ((r.s₁:ℝ)/r.s₀))
      (max (X/((r.m₀*r.r₀:ℕ):ℝ)) ((r.y:ℝ)/X)))
    (max (r.span*r.m₁/r.lo) (2*(k:ℝ))) + 1⌉₊

def widthK (r : Ranges) (h : ℝ) := ⌈(r.n₀:ℝ)*h+1⌉₊

def shrink (r : Ranges) (k : ℕ) (X h : ℝ) :=
  r.amp k X ^ 7 * r.widthK h ^ 2

def widthV (r : Ranges) (k : ℕ) (X h : ℝ) :=
  r.n₀ / r.shrink k X h

structure Enough (r : Ranges) (k : ℕ) (X : ℝ) (W : ℕ) : Prop where
  nr : r.n₁≤W*r.n₀
  sr : r.s₁≤W*r.s₀
  gap : X ≤ (W:ℝ)*((r.m₀*r.r₀:ℕ):ℝ)
  high : (r.y:ℝ)≤W*X
  step : r.span*r.m₁ ≤ W*(r.lo:ℝ)
  broad : 2*k≤W

theorem amp_ok (r : Ranges) (k : ℕ) {X : ℝ} (hx : 0<X)
    (hm : 0<r.m₀) (hn : 0<r.n₀) : Enough r k X (r.amp k X) := by
  have hs := r.spos
  have hr := r.rpos
  have hu : 0<r.lo := by unfold lo;positivity
  have ht := ceil_large (max (max (max ((r.n₁:ℝ)/r.n₀) ((r.s₁:ℝ)/r.s₀))
      (max (X/((r.m₀*r.r₀:ℕ):ℝ)) ((r.y:ℝ)/X))) (max (r.span*r.m₁/r.lo) (2*(k:ℝ))))
  simp only [max_le_iff] at ht
  refine ⟨?_,?_,(div_le_iff₀ (by positivity)).mp ht.1.2.1,
    (div_le_iff₀ hx).mp ht.1.2.2,(div_le_iff₀ (by positivity)).mp ht.2.1,?_⟩
  · unfold amp
    exact_mod_cast (div_le_iff₀ (by positivity)).mp ht.1.1.1
  · unfold amp
    exact_mod_cast (div_le_iff₀ (by positivity)).mp ht.1.1.2
  · unfold amp
    exact_mod_cast ht.2.2

end Ranges

namespace Shape
theorem amp (hr : Shape s r b d) (hk : Count s k 0) :
    Count s (fun i => (r i).amp (k i) (s.X i)) 0 := by
  have h₁ := (hr.n₁.rate.div hr.n₀.rate).maximum (hr.s₁.rate.div hr.s₀.rate)
  have h₂ := (s.rate.div (hr.m₀.mul hr.r₀).rate).maximum (hr.y.rate.div s.rate)
  have h₃ := ((hr.span.mul hr.m₁.rate).div hr.lo.rate).maximum
    (hk.rate.smul (by norm_num : (0:ℝ)<2))
  refine (((h₁.maximum h₂).maximum h₃).adjust ?_).integer le_rfl
  simp only [sub_self,max_self]
  rw [show 1-b+b=1 by ring,show -(1-2*d)+(1-b)=2*d-b by ring]
  simp

theorem widthK (hr : Shape s r b d) (hh : Rate s h (-(1/3))) :
    Count s (fun i => (r i).widthK (h i)) (b-1/3) :=
  ((hr.n₀.rate.mul hh).adjust (show b + -(1/3)=b-1/3 by ring)).integer
    (sub_nonneg.mpr hr.low)

theorem widthV (hr : Shape s r b d) (hk : Count s k 0) (hh : Rate s h (-(1/3))) :
    Count s (fun i => (r i).widthV (k i) (s.X i) (h i)) (2/3-b) := by
  have hs := ((hr.amp hk).pow 7).mul ((hr.widthK hh).pow 2)
  exact (hr.n₀.div hs (by push_cast;linarith only [hr.mid,hr.high])).adjust
    (by push_cast;ring)

end Shape

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.AdmitGrid
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box

theorem growth_admits (g : Grid) {k : ℤ}
    (ha : 2≤g.A) (hk : |k|≤g.A) (hu : g.A^7*g.V≤g.R) : g.admissible k := by
  have ha₂ : (2:ℤ)^2≤g.A^2 := pow_le_pow_left₀ (by norm_num) ha 2
  have ha₃ : (2:ℤ)^3≤g.A^3 := pow_le_pow_left₀ (by norm_num) ha 3
  have he : g.A^3+10 < g.A^5 := by
    rw [show g.A^5=g.A^3*g.A^2 by ring]
    linarith only [ha₃,mul_le_mul_of_nonneg_left ha₂ (show 0≤g.A^3 by linarith)]
  have hv := g.pv
  have ht := g.pt
  unfold Grid.admissible Grid.width
  calc
    _ ≤ g.A*(g.A*(g.A^3+10)*g.V) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ < g.A*(g.A*g.A^5*g.V) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left he ht) hv) ht
    _ = g.A^7*g.V := by ring
    _ ≤ _ := hu

namespace Ranges

structure Spec (r : Ranges) (k : ℕ) (X h : ℝ) (g : Grid) : Prop where
  amp : g.A=r.amp k X
  row : g.R=r.n₀
  col : g.S=r.s₀
  up : g.K=r.widthK h
  down : g.V=r.widthV k X h

def grid (r : Ranges) (k : ℕ) (X h : ℝ) : Grid :=
  if h₁ : 1≤r.amp k X then
    if h₂ : 0<r.n₀ then
      if h₃ : 0<r.widthK h then
        if h₄ : r.widthK h≤r.widthV k X h then
          ⟨r.amp k X,r.n₀,r.s₀,r.widthK h,r.widthV k X h,
            by exact_mod_cast h₁,by exact_mod_cast h₂,by exact_mod_cast r.spos,
            by exact_mod_cast h₃,by exact_mod_cast h₄,
            by exact_mod_cast Nat.div_le_self r.n₀ (r.shrink k X h)⟩
        else ⟨1,1,1,1,1,by decide,by decide,by decide,by decide,le_rfl,le_rfl⟩
      else ⟨1,1,1,1,1,by decide,by decide,by decide,by decide,le_rfl,le_rfl⟩
    else ⟨1,1,1,1,1,by decide,by decide,by decide,by decide,le_rfl,le_rfl⟩
  else ⟨1,1,1,1,1,by decide,by decide,by decide,by decide,le_rfl,le_rfl⟩

theorem grid_ok {r : Ranges} {k : ℕ} {X h : ℝ}
    (h₁ : 0<r.amp k X) (h₂ : 0<r.n₀) (h₃ : 0<r.widthK h)
    (h₄ : r.widthK h≤r.widthV k X h) :
    Spec r k X h (r.grid k X h) := by
  simp only [grid,dite_eq_left (show 1≤r.amp k X from h₁),dite_eq_left h₂,dite_eq_left h₃,
    dite_eq_left h₄]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Spec.room_of_spec {r : Ranges} {k : ℕ} {X h : ℝ} {g : Grid} (e : Spec r k X h g)
    (hk : 0<k) (hc : 2*k≤r.amp k X) : g.admissible (Dot.det k) := by
  apply growth_admits
  · rw [e.amp]; omega
  · rw [Dot.det,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℤ)<2),
      abs_of_nonneg (by positivity),e.amp]
    exact_mod_cast hc
  · rw [e.amp,e.down,e.row]
    have h₁ := g.pk
    rw [e.up] at h₁
    have ht : 0<r.widthK h := by exact_mod_cast h₁
    have hu : (r.amp k X)^7≤r.shrink k X h :=
      Nat.le_mul_of_pos_right _ (by positivity)
    exact_mod_cast (Nat.mul_le_mul_right (r.widthV k X h) hu).trans
      (Nat.mul_div_le r.n₀ (r.shrink k X h))

end Ranges

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GridSpec
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ}

theorem Shape.spec (hr : Shape s r b d) (hk : Count s k 0) (hh : Rate s h (-(1/3))) :
    ∀ᶠ i in s.l,(r i).Spec (k i) (s.X i) (h i) ((r i).grid (k i) (s.X i) (h i)) := by
  have hv := (hr.widthK hh).le (hr.widthV hk hh) (by linarith only [hr.mid,hr.high])
  filter_upwards [(hr.amp hk).pos,hr.n₀.pos,(hr.widthK hh).pos,hv] with i ha hn hu hd
  exact Ranges.grid_ok ha hn hu hd

theorem Shape.grid (hr : Shape s r b d) (hk : Count s k 0) (hh : Rate s h (-(1/3))) :
    GridRate s (fun i => (r i).grid (k i) (s.X i) (h i)) b d := by
  have he := hr.spec hk hh
  refine ⟨(hr.amp hk).equiv ?_,hr.n₀.equiv ?_,hr.s₀.equiv ?_,
    (hr.widthK hh).equiv ?_,(hr.widthV hk hh).equiv ?_,hr.low,hr.mid,hr.high⟩
  · filter_upwards [he] with i hi using by rw [hi.amp,Int.natAbs_natCast]
  · filter_upwards [he] with i hi using by rw [hi.row,Int.natAbs_natCast]
  · filter_upwards [he] with i hi using by rw [hi.col,Int.natAbs_natCast]
  · filter_upwards [he] with i hi using by rw [hi.up,Int.natAbs_natCast]
  · filter_upwards [he] with i hi using by rw [hi.down,Int.natAbs_natCast]

theorem Count.of_int_pos {a : ℝ} {f : ι → ℤ}
    (hf : Count s (fun i => (f i).natAbs) a) (hp : ∀ i,0<f i) :
    Rate s (fun i => (f i:ℝ)) a := by
  apply hf.rate.congr
  exact Eventually.of_forall fun i => by
    dsimp only
    rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (hp i)]

variable {G : ι → Grid}
namespace GridRate

theorem reA (g : GridRate s G b d) : Rate s (fun i => ((G i).A:ℝ)) 0 :=
  g.amp.of_int_pos fun i => (G i).pt
theorem reR (g : GridRate s G b d) : Rate s (fun i => ((G i).R:ℝ)) b :=
  g.row.of_int_pos fun i => (G i).pr
theorem reS (g : GridRate s G b d) : Rate s (fun i => ((G i).S:ℝ)) (d-b) :=
  g.col.of_int_pos fun i => (G i).ps
theorem reK (g : GridRate s G b d) : Rate s (fun i => ((G i).K:ℝ)) (b-1/3) :=
  g.up.of_int_pos fun i => (G i).pk
theorem reV (g : GridRate s G b d) : Rate s (fun i => ((G i).V:ℝ)) (2/3-b) :=
  g.down.of_int_pos fun i => (G i).pv

end GridRate

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.NarrowRate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box

def allowance (g : Grid) (L : ℕ) (h : ℝ) :=
  ⌈max (((highD g:ℝ)^2*width g h)/((g.K:ℝ)*g.R*g.S*g.S))
    ((highD g:ℝ)*L*width g h/((g.R:ℝ)*g.V))+1⌉₊

theorem allow {g : Grid} {L : ℕ} {k : ℤ} {h : ℝ}
    (he : |(k:ℝ)| *(((highD g:ℝ)^2)*width g h) < (lowD g:ℝ)^2) :
    Narrow g k (allowance g L h) L h := by
  have hr := g.pr;have hv := g.pv;have hk := g.pk;have hs := g.ps
  have ht := max_le_iff.mp (ceil_large
    (max (((highD g:ℝ)^2*width g h)/((g.K:ℝ)*g.R*g.S*g.S))
      ((highD g:ℝ)*L*width g h/((g.R:ℝ)*g.V))))
  constructor
  · push_cast
    rw [mul_assoc (↑(allowance g L h):ℝ)]
    exact (div_le_iff₀ (by positivity)).mp ht.1
  · push_cast
    exact he
  · push_cast
    exact (div_le_iff₀ (by positivity)).mp ht.2

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ}
variable {G : ι → Grid} {L : ι → ℕ}

namespace GridRate

theorem bottom (g : GridRate s G b d) :
    Rate s (fun i => (lowD (G i):ℝ)) d := by
  simp only [lowD,Int.cast_mul]
  exact (g.reR.mul g.reS).adjust (by ring)

theorem ceiling (g : GridRate s G b d) :
    Rate s (fun i => (highD (G i):ℝ)) d := by
  simp only [highD,Int.cast_mul]
  exact ((g.reA.mul g.reR).mul (g.reA.mul g.reS)).adjust (by ring)

theorem width_rate (g : GridRate s G b d) (hh : Rate s h (-(1/3))) :
    Rate s (fun i => width (G i) (h i)) (-(1/3)) := by
  have hx := (g.reA.pow 2).smul (by norm_num : (0:ℝ)<2)
  have hu := (g.reA.add hx).add (s.fixed (by norm_num : (0:ℝ)<2))
  exact (hu.mul hh).adjust (by norm_num)

theorem budget (g : GridRate s G b d) (hl : Count s L (1-d)) (hh : Rate s h (-(1/3))) :
    Count s (fun i => allowance (G i) (L i) (h i)) 0 := by
  have hv := g.width_rate hh
  have hw := ((g.ceiling.pow 2).mul hv).div (((g.reK.mul g.reR).mul g.reS).mul g.reS)
  have hq := ((g.ceiling.mul hl.rate).mul hv).div (g.reR.mul g.reV)
  refine ((hw.maximum hq).adjust ?_).integer le_rfl
  push_cast
  rw [show 2*d+-(1/3)-(b-1/3+b+(d-b)+(d-b))=0 by ring,
    show d+(1-d)+-(1/3)-(b+(2/3-b))=0 by ring,max_self]

theorem narrow (g : GridRate s G b d) (hk : Count s k 0) (L : ι → ℕ)
    (hh : Rate s h (-(1/3))) :
    ∀ᶠ i in s.l,Narrow (G i) (Dot.det (k i)) (allowance (G i) (L i) (h i)) (L i) (h i) := by
  have ht : Rate s (fun i => |(Dot.det (k i):ℝ)|) 0 := by
    apply (hk.rate.smul (by norm_num : (0:ℝ)<2)).congr
    exact Eventually.of_forall fun i => by simp [Dot.det,abs_mul]
  have ho := ht.mul ((g.ceiling.pow 2).mul (g.width_rate hh))
  filter_upwards [ho.lt (g.bottom.pow 2) (by push_cast;linarith)] with i hi using allow hi

end GridRate

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SelectPlan
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Ranges
def limit (r : Ranges) := max ((r.n₁*r.s₁)^2) (r.n₁*r.s₁*(r.s₁*r.length))

def arg (r : Ranges) (g : Grid) (k : ℕ) :=
  max (r.y+2) (max (g.need (Dot.det k)) r.limit)

def plan (r : Ranges) (k N : ℕ) (X h : ℝ) : Plan :=
  let g := r.grid k X h
  ⟨g,r.span,r.span/N,r.depth,tau (r.arg g k),r.limit,N,r.index k,
    allowance g r.length h,r.length⟩

end Ranges

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ}
namespace Shape

theorem limit (hr : Shape s r b d) :
    Count s (fun i => (r i).limit) (1+d-b) := by
  have hd := (hr.n₁.mul hr.s₁).adjust (show b+(d-b)=d by ring)
  refine ((hd.pow 2).maximum (hd.mul (hr.s₁.mul hr.length))).adjust ?_
  push_cast
  rw [max_eq_right (by linarith only [hr.mid,hr.high])]
  ring

theorem divisors (hr : Shape s r b d) (hk : Count s k 0) (hh : Rate s h (-(1/3))) :
    Count s (fun i => tau ((r i).arg ((r i).grid (k i) (s.X i) (h i)) (k i))) 0 := by
  have ht : Count s (fun i => (Dot.det (k i)).natAbs) 0 := by
    simp only [Dot.det,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    exact hk.twice
  have hq := (hr.grid hk hh).need ht
  exact ((hr.y.add (s.c 2)).maximum (hq.maximum hr.limit)).tau_rate

theorem nominal (hr : Shape s r b d) (hk : Count s k 0) (hh : Rate s h (-(1/3)))
    (hn : Count s N (1/3)) :
    Nominal s (fun i => (r i).plan (k i) (N i) (s.X i) (h i)) b d :=
  ⟨hr.grid hk hh,hr.divisors hk hh,(hr.grid hk hh).budget hr.length hh,
    hr.index hk,hr.depth,hr.span,hr.span.div hn.rate⟩

end Shape

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PlanGeometry
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box

namespace Ranges

variable {r : Ranges} {k H N : ℕ} {g : Grid} {X h : ℝ}

theorem length_ok (r : Ranges) : r.y+2≤r.r₀*r.s₀*r.length := by
  have hr := r.rpos
  have hs := r.spos
  have hh : (r.y+2:ℝ) ≤ (r.length:ℝ)*(r.r₀*r.s₀:ℝ) :=
    (div_le_iff₀ (by positivity)).mp (ceil_large _)
  rw [mul_comm] at hh
  exact_mod_cast hh

theorem index_ok (hn : 0<r.n₀) (k : ℕ) : 2*k*r.length ≤ (r.index k)*(r.n₀*r.s₀) := by
  have hs := r.spos
  have hh : 2*(k:ℝ)*r.length ≤ (r.index k:ℝ)*(r.n₀*r.s₀:ℝ) :=
    (div_le_iff₀ (by positivity)).mp (ceil_large _)
  exact_mod_cast hh

structure Positioned (r : Ranges) (H : ℕ) (X : ℝ) : Prop where
  lowM : 2*r.m₀≤H
  low : X≤((r.m₀*r.n₀:ℕ):ℝ)
  log : Real.log (r.y/X)<2*π

theorem Positioned.geom (he : r.Positioned H X) (e : r.Spec k X h g)
    (hx : 0<X) (hm : 0<r.m₀) (hn : 0<r.n₀) (hh : 0<r.hi) :
    Geometry r g X r.span r.length := by
  have hu := r.amp_ok k hx hm hn
  refine ⟨hx,by unfold span; positivity,e.row.le,?_,e.col.le,?_,he.low,?_,?_,
    he.log,?_,?_,r.length_ok⟩
  · rw [e.amp,e.row]; exact_mod_cast hu.nr
  · rw [e.amp,e.col]; exact_mod_cast hu.sr
  · rw [e.amp,Int.cast_natCast]; exact hu.gap
  · rw [e.amp,Int.cast_natCast]; exact hu.high
  · rw [e.amp,Int.cast_natCast]; exact hu.step
  · rw [span,div_mul_cancel₀ _ (by positivity)]

theorem Positioned.prepare {A P E : ℝ} (he : r.Positioned H X)
    (e : r.Spec k X h (r.grid k X h)) (hk : 0<k)
    (hx : 0<X) (hn : 0<r.n₀) (hu : 0<r.hi) (hm : r.hi≤r.m₀)
    (ha : 0≤A) (hh : 0<h) (hp : 0<N) (ht : h*N=2*π)
    (hw : Narrow (r.grid k X h) (Dot.det k) (allowance (r.grid k X h) r.length h) r.length h)
    (hb : ((r.plan k N X h).volume r k:ℝ)*
      flexCost (r.span/N) h r.depth r.span A P ≤ ((2:ℝ)^r.depth*E)^2) :
    Works (r.plan k N X h) r k H X h A P E := by
  have h₀ := hu.trans_le hm
  have hg := he.geom e hx h₀ hn hu
  have ha' := e.room_of_spec hk (r.amp_ok k hx h₀ hn).broad
  have hz : 0<r.span := hg.zp
  refine ⟨hg,?_,ha',tau_bound _,ha,hh,ht,?_,div_mul_cancel₀ _ (by positivity : (N:ℝ)≠0),
    hw,index_ok hn k,le_max_left ..,le_max_right ..,span_le hu hm,hb⟩
  · change r.m₀+r.hi*2^r.depth ≤ H
    have ht := he.lowM
    have := shifts hu hm
    omega
  · change 0<r.span/N
    positivity

end Ranges

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.AsymptoticPlan
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ}

structure Regime (s : Scale ι) (r : ι → Ranges) (H N : ι → ℕ)
    (h A P E : ι → ℝ) (b d u e : ℝ) : Prop extends Shape s r b d where
  location : ∀ᶠ i in s.l,(r i).Positioned (H i) (s.X i)
  mesh : ∀ᶠ i in s.l,h i*N i=2*π
  inverse : Rate s h (-(1/3))
  gridN : Count s N (1/3)
  l2 : Rate s A 0
  peak : Rate s P (-u)
  cost : Rate s E (1-e)
  saving : e<gap b d u

namespace Regime

theorem works (r₀ : Regime s r H N h A P E b d u e) (hk : Count s k 0) :
    ∀ᶠ i in s.l, Ranges.Works ((r i).plan (k i) (N i) (s.X i) (h i))
      (r i) (k i) (H i) (s.X i) (h i) (A i) (P i) (E i) := by
  have hr := r₀.toShape
  have hh := r₀.inverse
  have hg := hr.nominal hk hh r₀.gridN
  have hw := (hr.grid hk hh).narrow hk (fun i => (r i).length) hh
  have hb := hg.gain hk hr.y hh r₀.l2 r₀.peak r₀.cost r₀.saving
  have he := hr.hi.le hr.m₀ (by linarith only [hr.high])
  filter_upwards [r₀.location,hr.spec hk hh,hk.pos,s.rate.pos,hr.n₀.pos,hr.hi.pos,he,
    r₀.l2.pos,hh.pos,r₀.gridN.pos,r₀.mesh,hw,hb] with i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
      h₁₀ h₁₁ h₁₂ h₁₃
  exact h₁.prepare h₂ h₃ h₄ h₅ h₆ h₇ h₈.le h₉ h₁₀ h₁₁ h₁₂ h₁₃

theorem all {K : ι → ℕ} (r₀ : Regime s r H N h A P E b d u e)
    (hk : Count s K 0) :
    ∀ᶠ i in s.l, ∀ j∈Icc 1 (K i), Ranges.Works ((r i).plan j (N i) (s.X i) (h i))
      (r i) j (H i) (s.X i) (h i) (A i) (P i) (E i) := by
  let good := fun i j => Ranges.Works ((r i).plan j (N i) (s.X i) (h i))
    (r i) j (H i) (s.X i) (h i) (A i) (P i) (E i)
  have pick (i) : ∃ j : ℕ,1≤j ∧ j≤ max (K i) 1 ∧
      (good i j → ∀ a∈Icc 1 (K i),good i a) := by
    by_cases he : ∀ a∈Icc 1 (K i),good i a
    · exact ⟨1,le_rfl,le_max_right ..,fun _ => he⟩
    push Not at he
    obtain ⟨j,hj,hn⟩ := he
    exact ⟨j,(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans (le_max_left ..),fun h => (hn h).elim⟩
  choose z hz hw he using pick
  have hc : Count s z 0 := by
    apply (s.c 1).rate.squeeze ((hk.maximum (s.c 1)).adjust (max_self _)).rate
    · exact Eventually.of_forall fun i => Nat.cast_le.mpr (hz i)
    · exact Eventually.of_forall fun i => Nat.cast_le.mpr (hw i)
  exact (r₀.works hc).mono he

end Regime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SequenceBound
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box

def fine (r : Ranges) := 2*π/(10*r.y:ℕ)

def info (r : Ranges) (H K : ℕ) (X h A P E : ℝ) :=
  ∀ (U : Finset Hit) (F : Finset ℤ) (a : ℤ → ℂ) (w : ℕ → ℕ → ℕ → ℂ)
      (z : ℕ×ℕ → ℂ) (f : ℕ → ℕ → ℕ → Prop),
    r.Encloses f → Hit.Family U H r.m₁ f → (∀ n r s, f n r s → r.Coprime 2) →
    H≤r.m₁ → r.n₁≤K*r.r₀ → (∀ n r s,f n r s → ‖w n r s‖≤1) →
    (∀ y∈r.outer H,‖z y‖≤1) → band F h → Budget F A P a →
    ‖Hit.total U F a X w z‖^2 ≤ ((r.outer H).card:ℝ)*
      ((tau (r.y+2):ℝ)^4*(3*((10*r.y:ℕ):ℝ)*A)+2*(K*E))

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ}

theorem Shape.finer (hr : Shape s r b d) :
    Rate s (fun i => fine (r i)) (-1) :=
  ((s.fixed (by positivity : (0:ℝ)<2*π)).div ((s.c 10).mul hr.y).rate).adjust (by norm_num)

theorem fine_size {r : Ranges} (hy : 0<r.y) : r.y*fine r<1 := by
  rw [fine,←mul_div_assoc,div_lt_one (by positivity)]
  push_cast
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left
    (show 2*π<10 by linarith only [Real.pi_lt_four]) (by positivity : (0:ℝ)<r.y))
  exact (mul_comm ..).le

theorem Regime.estimate {K : ι → ℕ} (hr : Regime s r H N h A P E b d u e)
    (hk : Count s K 0) :
    ∀ᶠ i in s.l, info (r i) (H i) (K i) (s.X i) (h i) (A i) (P i) (E i) := by
  have hs := hr.toShape.finer
  filter_upwards [hr.all hk,hr.toShape.y.pos,hr.location,hs.pos,
    hs.lt hr.inverse (by norm_num),s.rate.pos,hr.inverse.pos,hr.cost.pos]
    with i hc hy hloc hb hf hx hh he
  intro U F a w z f hen hu ho ht hn hw hz hy' ha
  have hlo := hloc.lowM
  have hl : s.X i ≤ ((H i*(r i).n₀:ℕ):ℝ) := hloc.low.trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega)))
  have hj : fine (r i)*((10*(r i).y:ℕ):ℝ)=2*π := div_mul_cancel₀ _ (by positivity)
  exact Ranges.sieve hen hu ho ht hn hx hl hloc.log hh he.le (tau_bound _) hb hj
    (fine_size hy) hf.le hw hz hy' ha (fun a h => ⟨_,hc a h⟩)

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RateWindow
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
def Near (X ε y a : ℝ) := 0<y ∧ |log y/log X-a|≤ε

structure TestCase where
  r : Ranges
  X : ℝ
  H : ℕ
  N : ℕ
  K : ℕ
  h : ℝ
  A : ℝ
  P : ℝ
  E : ℝ

structure Tests (x : TestCase) (ε b d u e : ℝ) : Prop where
  m₀ : Near x.X ε x.r.m₀ (1-b)
  m₁ : Near x.X ε x.r.m₁ (1-b)
  n₀ : Near x.X ε x.r.n₀ b
  n₁ : Near x.X ε x.r.n₁ b
  r₀ : Near x.X ε x.r.r₀ b
  r₁ : Near x.X ε x.r.r₁ b
  s₀ : Near x.X ε x.r.s₀ (d-b)
  s₁ : Near x.X ε x.r.s₁ (d-b)
  location : x.r.Positioned x.H x.X
  mesh : x.h*x.N=2*π
  inverse : Near x.X ε x.h (-(1/3))
  gridN : Near x.X ε x.N (1/3)
  shifts : Near x.X ε x.K 0
  l2 : Near x.X ε x.A 0
  peak : Near x.X ε x.P (-u)
  cost : Near x.X ε x.E (1-e)

def TestCase.ok (x : TestCase) := info x.r x.H x.K x.X x.h x.A x.P x.E

variable {ι : Type*} {s : Scale ι} {ε y : ι → ℝ} {a b d u e : ℝ}

theorem rate_of_near (he : Tendsto ε s.l (𝓝 0))
    (h : ∀ i, Near (s.X i) (ε i) (y i) a) : Rate s y a := by
  refine ⟨Eventually.of_forall (fun i => (h i).1),?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun i => a-ε i) s.l (𝓝 a) by simpa using he.const_sub a)
    (show Tendsto (fun i => a+ε i) s.l (𝓝 a) by simpa using he.const_add a)
  · exact Eventually.of_forall fun i => by linarith only [(abs_le.mp (h i).2).1]
  · exact Eventually.of_forall fun i => by linarith only [(abs_le.mp (h i).2).2]

theorem eventual_info {x : ι → TestCase} {l : Filter ι} (hx : Tendsto (fun i => (x i).X) l atTop)
    (he : Tendsto ε l (𝓝 0)) (ht : ∀ i,Tests (x i) (ε i) b d u e)
    (hb : 1/3≤b) (hd : b≤d) (hd' : d<1/2) (hg : e<gap b d u) :
    ∀ᶠ i in l,(x i).ok := by
  let S : Scale ι := ⟨l,_,hx⟩
  have h {f : ι → ℝ} {c : ℝ} (hf : ∀ i, Near (x i).X (ε i) (f i) c) : Rate S f c :=
    rate_of_near he hf
  have rg : Regime S (fun i => (x i).r) (fun i => (x i).H) (fun i => (x i).N)
      (fun i => (x i).h) (fun i => (x i).A) (fun i => (x i).P) (fun i => (x i).E) b d u e :=
    ⟨⟨h (fun i => (ht i).m₀),h (fun i => (ht i).m₁),
      h (fun i => (ht i).n₀),h (fun i => (ht i).n₁),
      h (fun i => (ht i).r₀),h (fun i => (ht i).r₁),
      h (fun i => (ht i).s₀),h (fun i => (ht i).s₁),hb,hd,hd'⟩,
      Eventually.of_forall (fun i => (ht i).location),
      Eventually.of_forall (fun i => (ht i).mesh),
      h (fun i => (ht i).inverse),h (fun i => (ht i).gridN),
      h (fun i => (ht i).l2),h (fun i => (ht i).peak),h (fun i => (ht i).cost),hg⟩
  exact rg.estimate (K:=fun i => (x i).K) (h (fun i => (ht i).shifts))

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FixedWindow
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
variable {a b d u e : ℝ} {ε θ : ℝ}

theorem uniform_info (hb : 1/3≤b) (hd : b≤d) (hd' : d<1/2) (hg : e<gap b d u) :
    ∃ ε : ℝ,0<ε ∧ ∃ Y : ℝ,∀ x : TestCase,Y≤x.X → Tests x ε b d u e → x.ok := by
  by_contra! h
  choose x hx ht hn using fun n : ℕ =>
    h (1/((n:ℝ)+1)) (by positivity) (n:ℝ)
  have hu : Tendsto (fun n => (x n).X) atTop atTop := tendsto_atTop_mono hx
    tendsto_natCast_atTop_atTop
  have hw : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
  obtain ⟨n,hk⟩ := (eventual_info hu hw ht hb hd hd' hg).exists
  exact hn n hk

theorem Near.mono {X y : ℝ} (hx : Near X ε y a) (he : ε≤θ) : Near X θ y a :=
  ⟨hx.1,hx.2.trans he⟩

theorem Near.of_dist {X y : ℝ} (hx : Near X ε y a) (hab : |a-b|+ε≤θ) :
    Near X θ y b := by
  refine ⟨hx.1,(abs_sub_le _ a _).trans ?_⟩
  linarith only [hab,hx.2]

theorem Tests.mono {x : TestCase} (ht : Tests x ε b d u e) (he : ε≤θ) :
    Tests x θ b d u e :=
  ⟨ht.m₀.mono he,ht.m₁.mono he,ht.n₀.mono he,ht.n₁.mono he,
    ht.r₀.mono he,ht.r₁.mono he,ht.s₀.mono he,ht.s₁.mono he,
    ht.location,ht.mesh,ht.inverse.mono he,ht.gridN.mono he,ht.shifts.mono he,
    ht.l2.mono he,ht.peak.mono he,ht.cost.mono he⟩

end ChenMoving.Mellin
end
end

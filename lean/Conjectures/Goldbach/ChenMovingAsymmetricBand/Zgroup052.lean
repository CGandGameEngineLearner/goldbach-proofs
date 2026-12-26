import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup051
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup010
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup003
import Mathlib

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerFar
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N J Y : ι → ℕ}
  {h A P E : ι → ℝ} {b x y u t : ℝ} {d : ℤ}
variable {G : ι → Grid} {o : Bool} {v : ℝ} {B D : ι → ℕ}
open Pin
theorem const_d (s : Scale ι) (hd : |d|=2) : Count s (fun _ => d.natAbs) 0 :=
  (s.c 2).equiv (Eventually.of_forall fun _ => Int.ofNat_inj.mp
    (by rw [Int.natCast_natAbs,hd];norm_num))

namespace Sizes
variable (g : Sizes s G b y (2/3-x))
include g

theorem det : Count s (fun i => detSize (G i)) (1/3+b-x) :=
  (g.up.twice.twice.mul g.movement.twice).adjust (by ring)

theorem divisors (a : Zone b x y) (hk : Count s k (b-x)) (hd : |d|=2) :
    Count s (fun i => tau (need (G i) (k i) d)) 0 := by
  have hl := g.limit a hk
  have he := const_d s hd
  have h₁ := (hl.mul (g.det.add hl)).add (g.det.mul he)
  have h₂ := (g.up.twice.mul g.movement.twice).add ((g.up.twice.pow 2).mul he)
  exact (h₁.maximum h₂).tau_rate

theorem far (a : Zone b x y) (hk : Count s k (b-x)) (hd : |d|=2)
    (hd' : Count s D 0) (hx : 1/3<x) :
    Count s (fun i => Pin.far (G i) (k i) d (D i)) (2*b) := by
  have hc := const_d s hd
  have hl := g.limit a hk
  have hz := g.det
  have hr := g.top
  have hu := g.up.twice
  have hv := g.movement.twice
  have hp := (s.c 4).mul hc.parallel
  have hq := (((hz.log2 2).mul ((hc.mul hu).mul hv)).twice).add (hz.mul (s.c 3))
  have hq' := hq.adjust (show max (0+(0+(b-1/3)+(2/3-x))) (1/3+b-x+0)=1/3+b-x by
    rw [max_eq_right (by linarith)];ring)
  have ho := (((hp.mul hq').mul (hd'.twice.mul
    (hl.cube (by linarith only [a.base,hx])))).twice).adjust
    (show 0+0+(1/3+b-x)+(0+(b+x-1/3))=2*b by ring)
  have h₀ := ((s.c 8).mul hd'.twice).mul hd'.twice
  have h₁ := (hu.log2 2).mul ((s.c 3).mul hr)
  have hs := ((h₀.mul h₁).mul ((hu.log2 2).mul hv)).adjust
    (show 0+0+0+(0+(0+b))+(0+(2/3-x))=2/3+b-x by ring)
  have hi := (ho.add hs).adjust (max_eq_left (by linarith only [hx,a.base]))
  have hh := ((g.top.cube (by linarith only [a.base])).pow 2).adjust
    (show (2:ℕ)*b=(2:ℝ)*b by norm_num)
  exact (hh.add hi).adjust (max_self _)

theorem large (a : Form s r b x y) (hk : Count s k (b-x)) (hd : |d|=2) (hx : 1/3<x) :
    ∀ᶠ i in s.l, Pin.large (G i) d (r i).r₀ ∧ |(k i:ℤ)*d|≤(G i).R ∧
      2*(G i).K.natAbs≤(G i).top := by
  have h₁ := ((const_d s hd).mul g.movement.twice).lt a.r₀ (by linarith)
  have h₂ := a.r₀.le g.row a.lt
  have h₃ := (hk.mul (const_d s hd)).le g.row (by linarith)
  filter_upwards [h₁,h₂,h₃,g.up.twice.le g.top (by linarith)] with i hl hr hu ht
  have hh := Int.ofNat_lt.mpr hl
  have he := Int.ofNat_le.mpr hr
  have hq := Int.ofNat_le.mpr hu
  push_cast at hh he hq
  rw [abs_of_pos (G i).pr] at he hq
  rw [abs_of_pos ((G i).pk.trans_le (G i).kw)] at hh
  exact ⟨⟨hh,he⟩,by rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)];exact hq,ht⟩
end Sizes
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerPrices
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N J Y : ι → ℕ}
  {h A P E : ι → ℝ} {b x y u t : ℝ} {d : ℤ}
variable {G : ι → Grid} {o : Bool} {v : ℝ} {B D : ι → ℕ}
open Pin

def loss (b x y : ℝ) := y+min (b-x) (b-1/3)

namespace Sizes
variable (g : Sizes s G b y v)
include g

theorem enlarge (hb : Count s B 0) :
    Count s (fun i => Lift.enlarge (G i) (B i)) 0 :=
  (hb.mul g.amp).adjust (by norm_num)

theorem projection (a : Zone b x y) (hb : Count s B 0) (hd : |d|=2)
    (hq : Count s (fun i => Pin.quote (G i) o (k i) d (D i)) t) :
    Count s (fun i => Pin.projection (G i) o (k i) d (D i) (B i)) (2*y+t) := by
  have he := g.enlarge hb
  have hc := (const_d s hd).mul (he.inc le_rfl)
  have hz := (g.label.cube a.yp.le).mul (hc.cube (by norm_num))
  exact (((hz.pow 2).mul hq).mul ((he.cube le_rfl).pow 3)).adjust (by push_cast;ring)

theorem price (a : Form s r b x y) (hb : Count s B 0) (hd : |d|=2) (hD : Count s D 0)
    (hq : Count s (fun i => Pin.quote (G i) o (k i) d (D i)) (2*b+min 0 (x-1/3))) :
    Count s (fun i => Pin.price (G i) o (k i) d (D i) (B i)
      ((r i).index 1) (sites (r i))) (1+loss b x y) := by
  have hu := g.projection a.toZone hb hd hq
  have h₁ := (hD.twice.mul hD.twice).mul a.sites
  have h₂ := (((a.index.cube a.room.le).mul hD.twice).mul
    ((g.enlarge hb).cube le_rfl)).mul hu
  have hs := (s.c 3).mul g.label
  refine ((hD.pow 2).mul (hs.mul (h₁.add h₂))).adjust ?_
  push_cast
  unfold loss
  have := a.base
  have := a.lt
  simp only [min_def,max_def]
  split_ifs <;> linarith
end Sizes

def Standard (s : Scale ι) (r : ι → Ranges) (k : ι → ℕ) (d : ℤ)
    (b x : ℝ) (o : Bool) (G : ι → Grid) :=
  ∃ D : ι → ℕ, Count s D 0 ∧
    Count s (fun i => Pin.quote (G i) o (k i) d (D i)) (2*b+min 0 (x-1/3)) ∧
    ∀ᶠ i in s.l, Pin.Allowed (G i) o (k i) d (r i).r₀ (D i) ∧
      Mat.tauBound (r i).limit (D i) ∧ ((k i:ℤ)*d).natAbs≤(r i).limit

theorem Form.bound (a : Form s r b x y) (hk : Count s k (b-x)) (hd : |d|=2) :
    ∀ᶠ i in s.l,((k i:ℤ)*d).natAbs≤(r i).limit := by
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  exact (hk.mul (const_d s hd)).le a.limit (by linarith only [a.toZone.yp])

theorem standard_low (a : Form s r b x y) (hk : Count s k (b-x)) (hd : |d|=2)
    (g : Sizes s G b y v) (hx : x≤1/3) : Standard s r k d b x false G := by
  refine ⟨_,a.limit.tau_rate,?_,(a.bound hk hd).mono (fun i hi =>
    ⟨(by intro h; cases h),tau_bound _,hi⟩)⟩
  exact (g.cheap a.toZone hk hx).adjust (by rw [min_eq_right (by linarith)];ring)

theorem standard_high (a : Form s r b x y) (hk : Count s k (b-x)) (hd : |d|=2)
    (g : Sizes s G b y (2/3-x)) (hx : 1/3<x) : Standard s r k d b x true G := by
  have hD := (a.limit.tau_rate.maximum (g.divisors a.toZone hk hd)).adjust (max_self _)
  refine ⟨_,hD,(g.far a.toZone hk hd hD hx).adjust (by rw [min_eq_left (by linarith),add_zero]),?_⟩
  filter_upwards [a.bound hk hd,g.large a hk hd hx] with i hi hm
  exact ⟨fun _ => ⟨hm.1,hm.2.1,hm.2.2,fun n hn =>
    (tau_bound _ n hn).trans (le_max_right ..)⟩,fun n hn =>
    (tau_bound _ n hn).trans (le_max_left ..),hi⟩
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerWork
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N J Y : ι → ℕ}
  {h A P E : ι → ℝ} {b x y u t : ℝ} {d : ℤ}
variable {G : ι → Grid} {o : Bool} {v : ℝ} {B D : ι → ℕ}

theorem obtain_grid (a : Form s r b x y) (hk : Count s k (b-x)) (hd : |d|=2)
    (hh : Rate s h (-(1/3))) :
    ∃ (v : ℝ) (G : ι → Grid) (o : Bool), Sizes s G b y v ∧
      (o=true → 2/3-x≤v) ∧ Standard s r k d b x o G ∧
      ∀ᶠ i in s.l, Frame (r i) (k i) (s.X i) (G i) := by
  rcases le_or_gt x (1/3) with hx|hx
  · obtain ⟨G,hg,hp⟩ := a.grid (v:=b-1/6) hk hh (by linarith) (by linarith)
    exact ⟨_,G,false,hg,by simp,standard_low a hk hd hg hx,hp⟩
  · obtain ⟨G,hg,hp⟩ := a.grid (v:=2/3-x) hk hh
      (by linarith only [a.lt,a.toZone.max]) (by linarith only [hx,a.base])
    exact ⟨_,G,true,hg,fun _ => le_rfl,standard_high a hk hd hg hx,hp⟩

theorem known (a : Form s r b x y) (hh : Rate s h (-(1/3))) (hd : |d|=2)
    (hgap : loss b x y< min (1-b-x-2*y) (2*u)) : Known s r h b x y u d := by
  intro k hk
  obtain ⟨v,G,o,g,ho,⟨D,hD,hq,hp⟩,hf⟩ := obtain_grid a hk hd hh
  have hb := g.budget a hk hd ho hh
  refine ⟨_,_,add_lt_add_right hgap _,g.price a hb hd hD hq,?_⟩
  filter_upwards [hp,hf,hk.pos,g.narrow (o:=o) a hk hh hd] with i hp hf hk hn
  exact ⟨⟨_,_,_,hf,hn,raw (Int.natCast_pos.mpr hk)
    (abs_pos.mp (by rw [hd];norm_num)) (Int.natCast_pos.mpr (r i).rpos) hp.1 hp.2.1 hp.2.2⟩⟩

open Rect Kernel
variable {D' : ι → Domain} {V : ι → Finset ℕ} {Q : ι → Factors} {σ : Bool}

theorem complete (hs : s.Ultra) (h : Work s D' V σ N A P b u)
    (hq : Split s V Q x y) (hz : Zone b x y)
    (hgap : loss b x y< min (1-b-x-2*y) (2*u)) :
    Goal s D' V σ N A P := by
  have ha := Tower.test h hq hz
  exact goal hs h hq hz (known ha.toForm ha.inverse (by cases σ <;> norm_num [sign]) hgap)
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothForm
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower
namespace Smooth
open Chisel

variable {ι : Type*} {s : Scale ι} {G : ι → Grid} {o : Bool} {d : ℤ}
    {K R F S B T J Z P Y D A W : ι → ℕ} {k : ι → ℤ} {i m : ℕ} {a c : ι → ℝ}
    {b x y u v w z l r e t : ℝ}

structure World (s : Scale ι) (G : ι → Grid) (o : Bool) (K R Z : ι → ℕ) (d : ℤ)
    (b x y v z : ℝ) : Prop extends Zone b x y where
  ultra : s.Ultra
  extra : b-x+y<1/3
  sizes : Sizes s G b y v
  ang : o=true → 2/3-x≤v
  factors : Count s K (b-x)
  roots : Count s R x
  chunk : Count s Z z
  zp : 0≤z
  shift : |d|=2
  standard : ∃ D : ι → ℕ, Count s D 0 ∧
    Count s (fun j => Pin.quote (G j) o (K j) d (D j)) (2*b+min 0 (x-1/3)) ∧
    ∀ᶠ j in s.l,Pin.Allowed (G j) o (K j) d (R j) (D j)

def order (i m : ℕ) (k : ℤ) (K : ℕ) :=
  (i=m ∧ k=(K:ℤ)) ∨ (i=m+1 ∧ k=-(K:ℤ))

structure Stage (s : Scale ι) (K : ι → ℕ) (k : ι → ℤ)
    (F S B T J : ι → ℕ) (a c : ι → ℝ)
    (b x y u w l z : ℝ) (i m : ℕ) : Prop where
  ord : ∀ᶠ j in s.l,order i m (k j) (K j)
  s₀ : Count s F u
  s₁ : Count s S u
  t₀ : Count s B w
  t₁ : Count s T w
  height : Count s J l
  width : Rate s a (2*b+u+w-1/3)
  angle : Rate s c (2/3-b-x-u-w)
  lo : 0≤u
  low : 0≤w
  high : u≤y
  hi : w≤y
  level : 0≤l
  crossing : 2/3-b-x-u-w≤z
  paid : 0<2/3-b-x-u-w → l≤2/3-b-x-u-w
  stop : i=0 → l≤ max 0 (2/3-b-x-u-w)

def Cost (s : Scale ι) (p : ι → ℕ → Prop) (r : ℝ) :=
  ∀ {Y : ι → ℕ} {t : ℝ},r<t → Count s Y t → ∀ᶠ j in s.l,p j (Y j)

def priceAt (b x u w l z : ℝ) := b+x+u+w+l+(b-x+z)

def Limit (s : Scale ι) (G : ι → Grid) (k : ι → ℤ) (d : ℤ)
    (R F S B T J Z : ι → ℕ) (i m : ℕ) (a c : ι → ℝ) (r : ℝ) :=
  Cost s (fun j => MaxPairs (k j) d (R j) (Low (G j)) (G j).top (F j) (S j)
    (B j) (T j) (J j) (Z j) i m (a j) (c j)) r

theorem every {α : Type*} [Nonempty α] {P : ι → α → Prop}
    (hs : s.Ultra) (U : ι → Finset α)
    (h : ∀ j : ι → α, (∀ᶠ n in s.l,j n∈U n) → ∀ᶠ n in s.l,P n (j n)) :
    ∀ᶠ n in s.l,∀ j∈U n,P n j := by
  rcases hs.either (fun n => ∀ j∈U n,P n j) with ha|ha
  · exact ha
  exfalso
  have hh (n) : ∃ j, (¬ ∀ j∈U n,P n j) → j∈U n ∧ ¬P n j := by
    by_cases hn : ∀ j∈U n,P n j
    · exact ⟨Classical.arbitrary _,fun h => (h hn).elim⟩
    have hr := hn
    push Not at hr
    obtain ⟨j,hj⟩ := hr
    exact ⟨j,fun _ => hj⟩
  choose f hf using hh
  have := hs.ne
  obtain ⟨n,h₁,h₂⟩ := (ha.and (h f (ha.mono fun n h => (hf n h).1))).exists
  exact (hf n h₁).2 h₂

end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundSteps
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}

variable {G J : ℝ → ℝ}

def marks (m n : ℕ) := (Ico m n).filter Nat.Prime

def Strict (s : Scale ι) (f : ι → ℝ) (a : ℝ) :=
  ∃ b : ℝ,Below s f b ∧ b<a

theorem Path.telescopes (G : ℝ → ℝ) (X : ℝ) {m n : ℕ} (hm : 0< m) (hn : m≤n) :
    (∑ p∈marks m n, step G X p) = G (theta X n) - G (theta X m) := by
  rw [← sum_Ico_sub (fun p => G (theta X p)) hn]
  apply sum_subset (filter_subset ..)
  intro p hp hq
  have h := hm.trans_le (mem_Ico.mp hp).1
  have ht : ¬p.Prime := fun h => hq (mem_filter.mpr ⟨hp,h⟩)
  rw [step,sub_eq_zero,sub_eq_zero.mp ((jump X h).trans (if_neg ht))]

theorem Path.integrate (h : Path G J) (hs : s.Ultra) (hm : Count s m a) (hn : Count s n b)
    (ha : 0<a) (hb : 0<b) (he : ∀ᶠ i in s.l,m i≤n i) {F : ι → ℕ → ℝ}
    (hh : ∀ p : ι → ℕ,(∀ᶠ i in s.l,p i∈marks (m i) (n i)) →
      ∀ c : ℝ,a≤c → c≤b → Count s p c → Strict s (fun i => F i (p i)) (c*J c)) :
    Below s (fun i => ∑ p∈marks (m i) (n i), F i p / ((p:ℝ)-1)) (G b-G a) := by
  have hlo := (h.slope _ ha).continuousAt.tendsto.comp (theta_limit hm ha)
  have hhi := (h.slope _ hb).continuousAt.tendsto.comp (theta_limit hn hb)
  refine (limit (hhi.sub hlo)).le ?_
  have hk : ∀ᶠ i in s.l,∀ p∈marks (m i) (n i),F i p / ((p:ℝ)-1) ≤ step G (s.X i) p := by
    apply Tower.Smooth.every hs
    intro p hp
    have hf := hp.mono fun _ hi => (mem_filter.mp hi).2
    obtain ⟨c,hc,hc',hr⟩ := hs.between (v:=fun i => (p i:ℝ)) hm.rate hn.rate
      (hp.mono fun _ hi => Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp hi).1).1)
      (hp.mono fun _ hi => Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp hi).1).2.le)
    obtain ⟨y,hy,hy'⟩ := hh p hp c hc hc' hr
    filter_upwards [hf,hy.tight (h.rate hr (ha.trans_le hc) hf) hy'] with i h₁ h₂
    exact (div_le_iff₀' (sub_pos.mpr (by exact_mod_cast h₁.one_lt))).mpr h₂.le
  filter_upwards [hk,hm.pos,he] with i hi h₁ h₂
  exact (sum_le_sum hi).trans_eq (Path.telescopes _ _ h₁ h₂)

theorem Path.start (h : Path G J) (ha : 0<a) (hm : Count s m a) :
    Tendsto (fun i => G (theta (s.X i) (m i))) s.l (𝓝 (G a)) :=
  (h.slope _ ha).continuousAt.tendsto.comp (theta_limit hm ha)


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.JetBase
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
abbrev Jet := List ℤ

namespace Jet
def raw : Jet → ℝ → ℝ
  | [],_ => 0
  | a::p,x => (a:ℝ) + raw p x * x

def slope : ℤ → Jet → Jet
  | _,[] => []
  | n,a::p => (n*a)::slope (n+1) p

def der (p : Jet) := slope 1 p.tail

def plus : Jet → Jet → Jet
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::plus p q

def times (a : ℤ) (p : Jet) := p.map (a*·)

def sub (p q : Jet) := plus p (times (-1) q)

def lin (a b : ℤ) (p : Jet) := plus (times a p) (0::times b p)

def err : Jet → ℤ
  | [] => 0
  | a::p => |a|+err p

def floorVal : Jet → ℤ
  | [] => 0
  | a::p => a-err p

def read (z : ℤ) : Jet → ℤ
  | [] => 0
  | a::p => a + read z p * z

theorem raw_plus (p q : Jet) (x : ℝ) : raw (plus p q) x = raw p x + raw q x := by
  induction p generalizing q with
  | nil => simp [raw,plus]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,raw]
    | cons b q => rw [plus,raw,raw,raw,ih,Int.cast_add];ring

theorem raw_times (a : ℤ) (p : Jet) (x : ℝ) :
    raw (times a p) x = a*raw p x := by
  unfold times
  induction p with
  | nil => simp [raw]
  | cons b p ih => rw [List.map_cons,raw,raw,ih,Int.cast_mul];ring

theorem raw_sub (p q : Jet) (x : ℝ) : raw (sub p q) x=raw p x-raw q x := by
  simp [sub,raw_plus,raw_times,sub_eq_add_neg]

theorem raw_lin (a b : ℤ) (p : Jet) (x : ℝ) :
    raw (lin a b p) x = (a+b*x)*raw p x := by
  rw [lin,raw_plus,raw_times,raw,raw_times,Int.cast_zero]
  ring

theorem raw_read (z : ℤ) (p : Jet) : raw p z = read z p := by
  induction p with
  | nil => simp [raw,read]
  | cons a p ih => rw [raw,ih,read,Int.cast_add,Int.cast_mul]

theorem raw_err (p : Jet) {x : ℝ} (hx : |x|≤1) : |raw p x| ≤ err p := by
  induction p with
  | nil => simp [raw,err]
  | cons a p ih =>
    rw [raw,err,Int.cast_add,Int.cast_abs]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add le_rfl ((mul_le_of_le_one_right (abs_nonneg _) hx).trans ih)

theorem raw_floor (p : Jet) {x : ℝ} (hx : |x|≤1) : (floorVal p:ℝ) ≤ raw p x := by
  cases p with
  | nil => simp [floorVal,raw]
  | cons a p =>
    have h : |raw p x*x|≤err p := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (raw_err p hx)
    rw [floorVal,Int.cast_sub,raw]
    linarith only [(abs_le.mp h).1]

theorem mono {p q : Jet} (h : 0≤floorVal (sub q p)) {x : ℝ} (hx : |x|≤1) :
    raw p x≤raw q x := by
  have hl := (show (0:ℝ)≤floorVal (sub q p) by exact_mod_cast h).trans (raw_floor _ hx)
  rwa [raw_sub,sub_nonneg] at hl

theorem raw_slope (p : Jet) (n : ℤ) (x : ℝ) :
    raw (slope n p) x = n*raw p x + raw (der p) x*x := by
  induction p generalizing n with
  | nil => simp [slope,raw,der]
  | cons a p ih =>
    simp only [slope,raw,der,List.tail_cons]
    rw [ih (n+1),ih 1]
    push_cast
    ring

theorem deriv (p : Jet) (x : ℝ) : HasDerivAt (raw p) (raw (der p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a p ih =>
    have hh := (ih.mul (hasDerivAt_id' x)).const_add (a:ℝ)
    change HasDerivAt (raw (a::p)) (raw (slope 1 p) x) x
    rw [raw_slope,Int.cast_one,one_mul,add_comm]
    rw [show raw (a::p)=(fun y => a + raw p y*y) by funext y;rw [raw]]
    simpa only [mul_one,Pi.mul_apply] using hh

end Jet

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.JetCompare
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Jet
def scale : ℤ := 100000000000000
def val (p : Jet) (x : ℝ) := raw p (2*x-1)/(scale:ℝ)
def grad (p : Jet) (x : ℝ) := 2*val (der p) x

theorem positive : 0<(scale:ℝ) := by norm_num [scale]

theorem at_zero (p : Jet) : val p 0=(read (-1) p:ℝ)/scale := by
  simp only [val,mul_zero,zero_sub]
  rw [← raw_read]
  norm_num

theorem at_one (p : Jet) : val p 1=(read 1 p:ℝ)/scale := by
  rw [val,←raw_read]
  norm_num

theorem deriv_val (p : Jet) (x : ℝ) : HasDerivAt (val p) (grad p x) x := by
  have hd := ((hasDerivAt_id' x).const_mul 2).sub_const 1
  have he := ((deriv p _).comp x hd).div_const (scale:ℝ)
  convert he using 1
  · rfl
  unfold grad val
  ring

theorem cont (p : Jet) : Continuous (val p) :=
  continuous_iff_continuousAt.mpr fun x => (deriv_val p x).continuousAt

theorem grad_cont (p : Jet) : Continuous (grad p) := continuous_const.mul (cont _)

variable {p q : Jet} {j : ℤ} {x : ℝ}

theorem test (h : 0≤floorVal (sub q p)) (hx : x∈Set.Icc (0:ℝ) 1) :
    val p x≤val q x :=
  div_le_div_of_nonneg_right (mono h (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)) positive.le

def fac (j : ℤ) (x : ℝ) := ((j:ℝ)-1)/2+x

theorem identity (j : ℤ) (p : Jet) (x : ℝ) :
    val (lin j 1 (der p)) x = grad p x * fac j x := by
  rw [grad,val,raw_lin,Int.cast_one,val,fac]
  ring

theorem below (h : 0≤floorVal (sub q (lin j 1 (der p))))
    (hx : x∈Set.Icc (0:ℝ) 1) :
    grad p x * fac j x ≤ val q x := (identity _ _ _).ge.trans (test h hx)

theorem above (h : 0≤floorVal (sub (lin j 1 (der p)) q))
    (hx : x∈Set.Icc (0:ℝ) 1) :
    val q x ≤ grad p x * fac j x := (test h hx).trans (identity _ _ _).le

theorem start_le (h : read (-1) p ≤ read (-1) q) : val p 0≤val q 0 := by
  rw [at_zero,at_zero]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) positive.le

theorem seam (h : read 1 p ≤ read (-1) q) : val p 1≤val q 0 := by
  rw [at_one,at_zero]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) positive.le

theorem back (h : read (-1) q ≤ read 1 p) : val q 0≤val p 1 := by
  rw [at_one,at_zero]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) positive.le

theorem last (h : read 1 p ≤ read 1 q) : val p 1≤val q 1 := by
  rw [at_one,at_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) positive.le
end Jet

end ChenMoving.Bound
end
end

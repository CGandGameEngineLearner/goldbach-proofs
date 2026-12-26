import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup049
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup024

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RectMap
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Rect

namespace Plus
variable {d : Domain} {V : Finset ℕ} {q : Factors} {σ : Bool}
  {X h A P B : ℝ} {m n r s j : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w : ℕ → ℕ → ℕ → ℂ}

def box (d : Domain) (q : Factors) : Ranges :=
  ⟨d.H/2,d.M,d.L,d.U,q.lo,q.hi,q.low,q.high,q.pos,q.small⟩

def pack (q : Factors) (p : ℕ × ℕ × ℕ) : Hit :=
  ⟨p.1,p.2.1,q.left p.2.2,q.right p.2.2⟩

def hits (d : Domain) (V : Finset ℕ) (q : Factors) := (cells d V false).image (pack q)

theorem positioned (h : Fit d false X) (q : Factors) : (box d q).Positioned d.H X :=
  ⟨Nat.mul_div_le d.H 2,h.low,h.log_bound⟩

theorem enclosed (hv : Valid q V) (d : Domain) :
    (box d q).Encloses (allowed d V q) := by
  intro n r s hh
  obtain ⟨hn,hm,hl,hr⟩ := hh
  have hx := hv.left _ hm
  have hy := hv.right _ hm
  rw [hl] at hx
  rw [hr] at hy
  exact ⟨hn,hx,hy⟩

theorem inject (hv : Valid q V) (d : Domain) :
    Set.InjOn (pack q) (↑(cells d V false)) := by
  intro p hp t ht he
  have hu := hv.prod _ (mem_cells.mp hp).2.2.1
  have hw := hv.prod _ (mem_cells.mp ht).2.2.1
  simp only [pack,Hit.mk.injEq] at he
  exact Prod.ext he.1 (Prod.ext he.2.1 (hu.symm.trans
    ((congrArg₂ (·*·) he.2.2.1 he.2.2.2).trans hw)))

theorem family (hv : Valid q V) (hd : Fit d false X) :
    Hit.Family (hits d V q) d.H (box d q).m₁ (allowed d V q) := by
  intro p
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hn,hj,hy⟩ := mem_cells.mp hb
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    have he := hv.prod _ hj
    have ho : (q.left b.2.2).Coprime 2 :=
      Nat.Coprime.of_dvd_left (⟨q.right b.2.2,he.symm⟩) (hv.odd _ hj)
    have hrr := q.pos.trans_le (mem_Icc.mp (hv.left _ hj)).1
    have hss := q.small.trans_le (mem_Icc.mp (hv.right _ hj)).1
    have hmm : 0<b.1 := Nat.zero_lt_of_lt hl
    have hnn := hd.pos.trans_le (mem_Icc.mp hn).1
    
    simp only [side,Bool.false_eq_true,ite_false] at hy
    have hr : q.left b.2.2 ∣ b.1*b.2.1+2 := dvd_trans
      (show q.left b.2.2 ∣ b.2.2 from ⟨q.right b.2.2,he.symm⟩) hy
    have hc := Hit.cop ho hr 
    refine ⟨?_,hl,hu,hmm,hnn,hrr,hss,hc,?_⟩
    · simp only [allowed,pack,he,hn,hj,and_self]
    · simpa only [Hit.den,pack,he] using hy
  · rintro ⟨⟨hn,hj,hr,hs⟩,hl,hu,hh⟩
    apply mem_image.mpr
    refine ⟨(p.m,p.n,p.r*p.s),mem_cells.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,hn,hj,?_⟩,?_⟩
    · exact hh.2.2.2.2.2
    · exact Hit.ext rfl rfl hr hs

theorem tally (hv : Valid q V) (d : Domain) (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ)
    (w : ℕ → ℕ → ℕ → ℂ) :
    sum d V false F a X w =
      ∑ p∈hits d V q,w p.m p.n (p.r*p.s)*test F a X (p.m*p.n) := by
  rw [hits,sum_image (inject hv d),sum]
  apply sum_congr rfl
  intro p hp
  simp only [pack,hv.prod _ (mem_cells.mp hp).2.2.1]

end Plus

namespace Minus
variable {d : Domain} {V : Finset ℕ} {q : Factors} {σ : Bool}
  {X h A P B : ℝ} {m n r s j : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w : ℕ → ℕ → ℕ → ℂ}

def box (d : Domain) (q : Factors) : Back.Ranges :=
  ⟨d.H/2,d.M,d.L,d.U,q.lo,q.hi,q.low,q.high,q.pos,q.small⟩

def pack (q : Factors) (p : ℕ × ℕ × ℕ) : Back.Hit :=
  ⟨p.1,p.2.1,q.left p.2.2,q.right p.2.2⟩

def hits (d : Domain) (V : Finset ℕ) (q : Factors) := (cells d V true).image (pack q)

theorem positioned (h : Fit d true X) (q : Factors) : (box d q).Positioned d.H X :=
  ⟨Nat.mul_div_le d.H 2,h.low,h.log_bound⟩

theorem enclosed (hv : Valid q V) (d : Domain) :
    (box d q).Encloses (allowed d V q) := by
  intro n r s hh
  obtain ⟨hn,hm,hl,hr⟩ := hh
  have hx := hv.left _ hm
  have hy := hv.right _ hm
  rw [hl] at hx
  rw [hr] at hy
  exact ⟨hn,hx,hy⟩

theorem inject (hv : Valid q V) (d : Domain) :
    Set.InjOn (pack q) (↑(cells d V true)) := by
  intro p hp t ht he
  have hu := hv.prod _ (mem_cells.mp hp).2.2.1
  have hw := hv.prod _ (mem_cells.mp ht).2.2.1
  simp only [pack,Back.Hit.mk.injEq] at he
  exact Prod.ext he.1 (Prod.ext he.2.1 (hu.symm.trans
    ((congrArg₂ (·*·) he.2.2.1 he.2.2.2).trans hw)))

theorem family (hv : Valid q V) (hd : Fit d true X) :
    Back.Hit.Family (hits d V q) d.H (box d q).m₁ (allowed d V q) := by
  intro p
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hn,hj,hy⟩ := mem_cells.mp hb
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    have he := hv.prod _ hj
    have ho : (q.left b.2.2).Coprime 2 :=
      Nat.Coprime.of_dvd_left (⟨q.right b.2.2,he.symm⟩) (hv.odd _ hj)
    have hrr := q.pos.trans_le (mem_Icc.mp (hv.left _ hj)).1
    have hss := q.small.trans_le (mem_Icc.mp (hv.right _ hj)).1
    have hmm : 0<b.1 := Nat.zero_lt_of_lt hl
    have hnn := hd.pos.trans_le (mem_Icc.mp hn).1
    have hdeep := (hd.deep rfl).trans_le (mem_Icc.mp hn).1
    simp only [side,ite_true] at hy
    have hr : q.left b.2.2 ∣ b.1*b.2.1-2 := dvd_trans
      (show q.left b.2.2 ∣ b.2.2 from ⟨q.right b.2.2,he.symm⟩) hy
    have hc := Back.Hit.cop ho hr (hdeep.trans_le (Nat.le_mul_of_pos_left _ hmm))
    refine ⟨?_,hl,hu,hmm,hnn,hrr,hss,hc,?_,hdeep⟩
    · simp only [allowed,pack,he,hn,hj,and_self]
    · simpa only [Back.Hit.den,pack,he] using hy
  · rintro ⟨⟨hn,hj,hr,hs⟩,hl,hu,hh⟩
    apply mem_image.mpr
    refine ⟨(p.m,p.n,p.r*p.s),mem_cells.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,hn,hj,?_⟩,?_⟩
    · exact hh.2.2.2.2.2.1
    · exact Back.Hit.ext rfl rfl hr hs

theorem tally (hv : Valid q V) (d : Domain) (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ)
    (w : ℕ → ℕ → ℕ → ℂ) :
    sum d V true F a X w =
      ∑ p∈hits d V q,w p.m p.n (p.r*p.s)*test F a X (p.m*p.n) := by
  rw [hits,sum_image (inject hv d),sum]
  apply sum_congr rfl
  intro p hp
  simp only [pack,hv.prod _ (mem_cells.mp hp).2.2.1]

end Minus

end Rect

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RectTest
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Rect

def II (d : Domain) (V : Finset ℕ) (σ : Bool) (X h A P B : ℝ) :=
  ∀ (F : Finset ℤ) (a : ℤ → ℂ) (z : ℕ → ℂ) (w : ℕ → ℕ → ℂ),
    (∀ m, ‖z m‖≤1) → (∀ n j, j∈V → ‖w n j‖≤1) →
    band F h → Budget F A P a →
    ‖sum d V σ F a X (fun m n j => z m * w n j)‖≤B

def I (d : Domain) (V : Finset ℕ) (e : ℕ) (X h A P B : ℝ) :=
  ∀ (F : Finset ℤ) (a : ℤ → ℂ) (w : ℕ → ℕ → ℕ → ℂ),
    (∀ m n j k,w (m+e*k) n j=w m n j) →
    (∀ m n j,j∈V → ‖w m n j‖≤1) → band F h → Budget F A P a →
    ‖sum d V false F a X w‖≤B

variable {d : Domain} {V : Finset ℕ} {q : Factors} {σ : Bool}
  {X h A P B : ℝ} {m n r s j : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w : ℕ → ℕ → ℕ → ℂ}

theorem Plus.bilinear {ξ : ℝ} (hv : Valid q V) (hd : Fit d false X)
    (hh : Saving (Plus.box d q) d.H X h A P ξ) :
    II d V false X h A P (X^(1-ξ/4)) := by
  intro F a z w hz hw hb ha
  rw [Plus.tally hv]
  have he := hh (Plus.hits d V q) F a (fun n r s => w n (r*s))
    (fun y => z y.1) _ (Plus.enclosed hv _) (Plus.family hv hd) (fun _ _ _ => hv.odd_left)
    hd.range (fun _ _ _ h => hw _ _ h.2.1) (fun _ _ => hz _) hb ha
  simpa only [Hit.total,Hit.out,Hit.inner,test,mul_assoc] using he

theorem Minus.bilinear {ξ : ℝ} (hv : Valid q V) (hd : Fit d true X)
    (hh : Back.Saving (Minus.box d q) d.H X h A P ξ) :
    II d V true X h A P (X^(1-ξ/4)) := by
  intro F a z w hz hw hb ha
  rw [Minus.tally hv]
  have he := hh (Minus.hits d V q) F a (fun n r s => w n (r*s))
    (fun y => z y.1) _ (Minus.enclosed hv _) (Minus.family hv hd) (fun _ _ _ => hv.odd_left)
    hd.range (fun _ _ _ h => hw _ _ h.2.1) (fun _ _ => hz _) hb ha
  simpa only [Back.Hit.total,Back.Hit.out,Back.Hit.inner,Back.test,test,mul_assoc] using he
theorem Plus.free {e : ℕ} (hv : Valid q V) (hd : Fit d false X)
    (hh : Single.Stride.Saving (Plus.box d q) e d.H X h A P B) :
    I d V e X h A P B := by
  intro F a w hs hw hb ha
  rw [Plus.tally hv]
  exact hh (Plus.hits d V q) F a (fun p => w p.m p.n (p.r*p.s)) _
    (Plus.enclosed hv _) (Plus.family hv hd) (fun _ _ _ => hv.odd_left)
    hd.range (fun _ _ _ _ _ => hs ..) (fun _ h => hw _ _ _ h.2.1) hb ha

end Rect

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RectForm
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Rect

open Kernel

variable {ι : Type*}

structure Work (s : Scale ι) (D : ι → Domain) (V : ι → Finset ℕ)
    (σ : Bool) (N : ι → ℕ) (A P : ι → ℝ) (b u : ℝ) : Prop where
  left : Count s (fun i => (D i).H/2) (1-b)
  right : Count s (fun i => (D i).M) (1-b)
  lo : Count s (fun i => (D i).L) b
  hi : Count s (fun i => (D i).U) b
  fit : ∀ᶠ i in s.l, Fit (D i) σ (s.X i)
  odd : ∀ᶠ i in s.l,∀ j∈V i,j.Coprime 2
  freq : Count s N (1/3)
  l2 : Rate s A 0
  peak : Rate s P (-u)

structure Split (s : Scale ι) (V : ι → Finset ℕ) (Q : ι → Factors) (x y : ℝ) : Prop where
  valid : ∀ᶠ i in s.l,Valid (Q i) (V i)
  lo : Count s (fun i => (Q i).lo) x
  hi : Count s (fun i => (Q i).hi) x
  low : Count s (fun i => (Q i).low) y
  high : Count s (fun i => (Q i).high) y

def Plain (s : Scale ι) (V : ι → Finset ℕ) (Q : ι → Factors) (d : ℝ) :=
  Split s V Q d 0 ∧ ∀ᶠ i in s.l,(Q i).low=1 ∧ (Q i).high=1

def mesh (N : ℕ) : ℝ := 1/(2*(N:ℝ))

def Goal (s : Scale ι) (D : ι → Domain) (V : ι → Finset ℕ) (σ : Bool)
    (N : ι → ℕ) (A P : ι → ℝ) :=
  Economy s fun i => II (D i) (V i) σ (s.X i) (mesh (N i)) (A i) (P i)

def Direct (s : Scale ι) (D : ι → Domain) (V : ι → Finset ℕ) (G N : ι → ℕ)
    (A P : ι → ℝ) :=
  Economy s fun i => I (D i) (V i) (G i) (s.X i) (mesh (N i)) (A i) (P i)

variable {ι : Type*} {s : Scale ι} {D : ι → Domain} {V : ι → Finset ℕ} {N G : ι → ℕ}
  {Q : ι → Factors} {σ : Bool} {A P : ι → ℝ} {b d u ξ : ℝ}

theorem Work.finish (h : Work s D V σ N A P b u) (hξ : 0<ξ)
    (hc : ∀ᶠ i in s.l, II (D i) (V i) σ (s.X i) (delta (N i)) (A i) (P i)
      (s.X i ^ (1-ξ/4))) : Goal s D V σ N A P := by
  refine ⟨1-ξ/4,_,by linarith,s.rpower _,?_⟩
  filter_upwards [h.freq.pos,hc] with i hn ht F a z w hz hw hb ha
  exact ht F a z w hz hw (fun m hm => (mul_le_mul_of_nonneg_right
    (Kernel.fine hn).2.2 (abs_nonneg _)).trans (hb m hm)) ha

theorem Work.mesh_eq (h : Work s D V σ N A P b u) :
    ∀ᶠ i in s.l, delta (N i)*finer (N i)=2*π :=
  h.freq.pos.mono fun _ hi => (Kernel.fine hi).1

end Rect

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RectUse
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Rect
open Kernel

namespace Plus
variable {ι : Type*} {s : Scale ι} {D : ι → Domain} {V : ι → Finset ℕ} {N G : ι → ℕ}
  {Q : ι → Factors} {σ : Bool} {A P : ι → ℝ} {b d u ξ : ℝ}

theorem shifted (h : Work s D V false N A P b u)
    (hq : Split s V Q (b-ξ) (d-b+ξ)) :
    Shifted s (fun i => box (D i) (Q i)) (fun i => (D i).H)
      (fun i => finer (N i)) (fun i => delta (N i)) A P b d u ξ :=
  ⟨h.left,h.right,h.lo,h.hi,hq.lo,hq.hi,hq.low,hq.high,
    h.fit.mono (fun _ he => positioned he _),h.mesh_eq,(fine_rate h.freq).2,
    (fine_rate h.freq).1,h.l2,h.peak⟩

theorem long (h : Work s D V false N A P b u)
    (hb : 1/3≤b) (hd : b≤d) (hd' : d<1/2)
    (h₁ : d<(1+b)/3) (h₂ : (d-b)/2<u)
    (hg : ∀ η : ℝ,0<η → ∃ (ξ : ℝ) (Q : ι → Factors),
      0<ξ ∧ ξ<η ∧ Split s V Q (b-ξ) (d-b+ξ)) :
    Goal s D V false N A P := by
  obtain ⟨η,hη,hh⟩ := unbalanced hb hd hd' h₁ h₂
  obtain ⟨ξ,Q,hξ,he,hq⟩ := hg η hη
  refine h.finish hξ ?_
  filter_upwards [h.fit,hq.valid,hh ξ hξ he (shifted h hq)] with i hi hj hk
  exact bilinear hj hi hk

theorem flat (h : Work s D V false N A P b u) (hq : Plain s V Q d)
    (hd : 1/3≤d) (hb : d<b) (he : b≤1/2) :
    Bal.Form s (fun i => box (D i) (Q i)) b d :=
  ⟨h.left,h.right,h.lo,h.hi,hq.1.lo,hq.1.hi,hq.2.mono (fun _ hh => ⟨hh.1,hh.2⟩),hd,hb,he⟩

theorem middle (h : Work s D V false N A P b u) (hq : Plain s V Q d)
    (hd : 1/3≤d) (hb : d<b) (he : b<1/2) (hu : (b-d)/2<u) :
    Goal s D V false N A P := by
  have ht : Bal.Setting s (fun i => box (D i) (Q i)) (fun i => (D i).H)
      (fun i => finer (N i)) (fun i => delta (N i)) A P b d u :=
    ⟨flat h hq hd hb he.le,h.fit.mono (fun _ hi => positioned hi _),h.mesh_eq,
      (fine_rate h.freq).2,(fine_rate h.freq).1,h.l2,h.peak⟩
  obtain ⟨ξ,hξ,hh⟩ := Bal.balanced hd hb he hu
  refine h.finish hξ ?_
  filter_upwards [h.fit,hq.1.valid,hh ht] with i hi hj hk using bilinear hj hi hk

theorem edge (h : Work s D V false N A P (1/2) u) (hq : Plain s V Q d)
    (hd : 1/3≤d) (he : d<1/2) (hu : 1/2-d≤2*u) :
    Goal s D V false N A P := by
  have hf := flat h hq hd he le_rfl
  obtain ⟨ξ,hξ,hh⟩ := Edge.endpoint he hu
  have hp := hh (H:=fun i => (D i).H) hf
    (h.fit.mono (fun _ hi => ⟨positioned hi _,hi.high⟩)) (fine_rate h.freq).2 h.l2 h.peak
  refine h.finish hξ ?_
  filter_upwards [h.fit,hq.1.valid,hp] with i hi hj hk using bilinear hj hi hk
end Plus

namespace Minus
variable {ι : Type*} {s : Scale ι} {D : ι → Domain} {V : ι → Finset ℕ} {N G : ι → ℕ}
  {Q : ι → Factors} {σ : Bool} {A P : ι → ℝ} {b d u ξ : ℝ}

theorem shifted (h : Work s D V true N A P b u)
    (hq : Split s V Q (b-ξ) (d-b+ξ)) :
    Back.Shifted s (fun i => box (D i) (Q i)) (fun i => (D i).H)
      (fun i => finer (N i)) (fun i => delta (N i)) A P b d u ξ :=
  ⟨h.left,h.right,h.lo,h.hi,hq.lo,hq.hi,hq.low,hq.high,
    h.fit.mono (fun _ he => positioned he _),h.mesh_eq,(fine_rate h.freq).2,
    (fine_rate h.freq).1,h.l2,h.peak⟩

theorem long (h : Work s D V true N A P b u)
    (hb : 1/3≤b) (hd : b≤d) (hd' : d<1/2)
    (h₁ : d<(1+b)/3) (h₂ : (d-b)/2<u)
    (hg : ∀ η : ℝ,0<η → ∃ (ξ : ℝ) (Q : ι → Factors),
      0<ξ ∧ ξ<η ∧ Split s V Q (b-ξ) (d-b+ξ)) :
    Goal s D V true N A P := by
  obtain ⟨η,hη,hh⟩ := Back.unbalanced hb hd hd' h₁ h₂
  obtain ⟨ξ,Q,hξ,he,hq⟩ := hg η hη
  refine h.finish hξ ?_
  filter_upwards [h.fit,hq.valid,hh ξ hξ he (shifted h hq)] with i hi hj hk
  exact bilinear hj hi hk

theorem flat (h : Work s D V true N A P b u) (hq : Plain s V Q d)
    (hd : 1/3≤d) (hb : d<b) (he : b≤1/2) :
    Back.Bal.Form s (fun i => box (D i) (Q i)) b d :=
  ⟨h.left,h.right,h.lo,h.hi,hq.1.lo,hq.1.hi,hq.2.mono (fun _ hh => ⟨hh.1,hh.2⟩),hd,hb,he⟩

theorem middle (h : Work s D V true N A P b u) (hq : Plain s V Q d)
    (hd : 1/3≤d) (hb : d<b) (he : b<1/2) (hu : (b-d)/2<u) :
    Goal s D V true N A P := by
  have ht : Back.Bal.Setting s (fun i => box (D i) (Q i)) (fun i => (D i).H)
      (fun i => finer (N i)) (fun i => delta (N i)) A P b d u :=
    ⟨flat h hq hd hb he.le,h.fit.mono (fun _ hi => positioned hi _),h.mesh_eq,
      (fine_rate h.freq).2,(fine_rate h.freq).1,h.l2,h.peak⟩
  obtain ⟨ξ,hξ,hh⟩ := Back.Bal.balanced hd hb he hu
  refine h.finish hξ ?_
  filter_upwards [h.fit,hq.1.valid,hh ht] with i hi hj hk using bilinear hj hi hk

theorem edge (h : Work s D V true N A P (1/2) u) (hq : Plain s V Q d)
    (hd : 1/3≤d) (he : d<1/2) (hu : 1/2-d≤2*u) :
    Goal s D V true N A P := by
  have hf := flat h hq hd he le_rfl
  obtain ⟨ξ,hξ,hh⟩ := Back.Edge.endpoint he hu
  have hp := hh (H:=fun i => (D i).H) hf
    (h.fit.mono (fun _ hi => ⟨positioned hi _,hi.high⟩)) (fine_rate h.freq).2 h.l2 h.peak
  refine h.finish hξ ?_
  filter_upwards [h.fit,hq.1.valid,hp] with i hi hj hk using bilinear hj hi hk
end Minus

end Rect

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RectPlain
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Rect

open Kernel
variable {ι : Type*} {s : Scale ι} {D : ι → Domain} {V : ι → Finset ℕ} {N G : ι → ℕ}
  {Q : ι → Factors} {σ : Bool} {A P : ι → ℝ} {b d u ξ : ℝ}

theorem Work.direct (h : Work s D V false N A P b u) (hq : Plain s V Q d)
    (hd : 1/3≤d) (hD : d<1/2) (hb : 0≤b) (he : b<1/2) (hu : 0<u)
    (hg : Count s G 0) :
    Direct s D V G N A P := by
  let r := fun i => Plus.box (D i) (Q i)
  have hr : Single.Form s r b d :=
    ⟨h.left,h.right,h.lo,h.hi,hq.1.lo,hq.1.hi,hq.2.mono (fun _ hh => ⟨hh.1,hh.2⟩),hd,hD,hb,he⟩
  have hloc : ∀ᶠ i in s.l,(r i).Positioned (D i).H (s.X i) :=
    h.fit.mono fun _ he => Plus.positioned he _
  have hx : 0<1/2-max b d := sub_pos.mpr (max_lt he hD)
  let e := min u (1/2-max b d)/2
  have hm := lt_min hu hx
  have hf : 0<e := half_pos hm
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (show e< min u (1/2-max b d) from half_lt_self hm)
  have ht := Single.Stride.type_one hr hg (fine_rate h.freq).1 (fine_rate h.freq).2 hloc
    h.mesh_eq h.l2 h.peak hf h₁ h₂
  refine ⟨1-e/2,_,by linarith,s.rpower _,?_⟩
  filter_upwards [h.freq.pos,h.fit,hq.1.valid,ht] with i hn hi hj ht F a w hs hw hb ha
  exact Plus.free hj hi ht F a w hs hw (fun m hm => (mul_le_mul_of_nonneg_right
    (Kernel.fine hn).2.2 (abs_nonneg _)).trans (hb m hm)) ha

theorem Work.balanced (h : Work s D V σ N A P b u) (hq : Plain s V Q d)
    (hd : 1/3≤d) (hb : d<b) (he : b≤1/2) (hu : (1/2-d)/2<u) :
    Goal s D V σ N A P := by
  rcases he.eq_or_lt with rfl|he
  · cases σ
    · exact Plus.edge h hq hd hb (by linarith)
    · exact Minus.edge h hq hd hb (by linarith)
  cases σ
  · exact Plus.middle h hq hd hb he (by linarith)
  · exact Minus.middle h hq hd hb he (by linarith)

theorem Work.unbalanced (h : Work s D V σ N A P b u)
    (hb : 1/3≤b) (hd : b≤d) (hd' : d<1/2)
    (h₁ : d<(1+b)/3) (h₂ : (d-b)/2<u)
    (hg : ∀ η : ℝ,0<η → ∃ (ξ : ℝ) (Q : ι → Factors),
      0<ξ ∧ ξ<η ∧ Split s V Q (b-ξ) (d-b+ξ)) :
    Goal s D V σ N A P := by
  cases σ
  · exact Plus.long h hb hd hd' h₁ h₂ hg
  · exact Minus.long h hb hd hd' h₁ h₂ hg

end Rect

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerPlan
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

def flip (r : Ranges) : Back.Ranges :=
  ⟨r.m₀,r.m₁,r.n₀,r.n₁,r.r₀,r.r₁,r.s₀,r.s₁,r.rpos,r.spos⟩

def sites (r : Ranges) := r.y*tau (r.y+2)^4

structure Frame (r : Ranges) (k : ℕ) (X : ℝ) (G : Grid) : Prop where
  row : G.R=(r.n₀:ℤ)
  col : G.S=(r.s₀:ℤ)
  high : (r.n₁:ℤ)≤G.A*G.R
  endS : (r.s₁:ℤ)≤G.A*G.S
  tilt : Bal.amp r X k≤(G.A:ℝ)

structure Plan (r : Ranges) (k : ℕ) (d : ℤ) (X h : ℝ) (Y : ℕ) where
  G : Grid
  o : Bool
  B : ℕ
  frame : Frame r k X G
  narrow : Narrow G o (k*d) B r.length h
  raw : Raw G o k d r.r₀ B (r.index 1) r.limit (sites r) Y

def Fit (r : Ranges) (k N : ℕ) (d : ℤ) (X h A P E : ℝ) :=
  ∃ Y : ℕ, Nonempty (Plan r k d X h Y) ∧
    (Y:ℝ)*flexCost (r.span/N) h r.depth r.span A P ≤ ((2:ℝ)^r.depth*E)^2

variable {G : Grid} {r : Ranges} {k H N Y : ℕ} {X h Z A P E : ℝ} {d : ℤ}

theorem incline {t : Chart} {a b : ℝ} (h : Chart.Regular a Z t)
    (ha : a≤b) : Chart.Regular b Z t :=
  ⟨h.px,h.gap,h.sep.trans (mul_le_mul_of_nonneg_right ha h.gap.le),
    h.upper.trans ha,h.pz,h.zlo.trans (mul_le_mul_of_nonneg_right ha h.pz.le),
    h.zhi,h.log_bound⟩

theorem common_pair {p q : Lift}
    (hn : p.n≤(r.n₁:ℤ)) (ht : p.t≤(r.s₁:ℤ))
    (hn' : q.n≤(r.n₁:ℤ)) (ht' : q.t≤(r.s₁:ℤ))
    (hs : p.s≤(r.s₁:ℤ)) (hs' : q.s≤(r.s₁:ℤ))
    (hp : Lift.Data d p) (hq : Lift.Data d q)
    (hc : p.c≤(r.length:ℤ)) (hc' : q.c≤(r.length:ℤ))
    (hz : 0≤p.c) (hz' : 0≤q.c) :
    (Lift.multiple (p,q)).natAbs≤r.limit := by
  have ha : p.a*(q.s*q.c)≤((r.n₁*r.s₁*(r.s₁*r.length):ℕ):ℤ) := by
    push_cast
    have := hp.n;have := hp.t;have := hq.s
    unfold Lift.a
    gcongr
  have hb : q.a*(p.s*p.c)≤((r.n₁*r.s₁*(r.s₁*r.length):ℕ):ℤ) := by
    push_cast
    have := hq.n;have := hq.t;have := hp.s
    unfold Lift.a
    gcongr
  apply le_trans _ (le_max_right ..)
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs,abs_le]
  simp only [Lift.multiple]
  have h₁ := mul_nonneg hp.pa.le (mul_nonneg hq.s.le hz')
  have h₂ := mul_nonneg hq.pa.le (mul_nonneg hp.s.le hz)
  constructor <;> linarith only [h₁,h₂,ha,hb]

theorem tier {p : Lift} (hd : |d|=2) (hn : (r.n₀:ℤ)≤p.n)
    (ht : (r.s₀:ℤ)≤p.t) (hn₀ : 0<r.n₀)
    (hc : p.c≤(r.length:ℤ)) (hz : 0≤p.c) :
    |d*p.c|≤(↑(r.index 1):ℤ)*p.a := by
  rw [abs_mul,hd,abs_of_nonneg hz]
  have he := Ranges.index_ok hn₀ 1
  simp only [mul_one] at he
  apply (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℤ)≤2)).trans
  apply le_trans (b:=(↑(r.index 1):ℤ)*(r.n₀*r.s₀:ℤ)) (by exact_mod_cast he)
  have h₁ : 0≤p.n := (Int.natCast_nonneg _).trans hn
  have hh : 0≤p.t := (Int.natCast_nonneg _).trans ht
  unfold Lift.a
  gcongr
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerRows
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

variable {G : Grid} {r : Ranges} {k H N Y : ℕ} {X h Z A P E : ℝ} {d : ℤ}

theorem natural {p : Lift} {k d R t m : ℤ} (h : Lift.Data (k*d) p) (ht : R≤t)
    (hv : p.v=p.n+k*t) (hm : p.n*m-t*(p.s*p.c)=d) :
    Pin.Natural k d R p := by
  refine ⟨h,t,m,ht,hv,hm,?_⟩
  have hh := h.det
  rw [Lift.value,Lift.a,Lift.b,hv] at hh
  apply mul_left_cancel₀ h.n.ne'
  linear_combination hh-k*hm

theorem convert {p : Lift} {C α β L : ℝ} {t : Chart} (hc : 0≤C)
    (hp : Physical G d Z C α β L p t) : Back.Physical G d Z C α β L p t :=
  ⟨hp.toInside,hp.reg,hp.pos,hp.upper,hp.left,hp.mid,hp.right,
    by linarith only [hp.reg.px,hc],hp.ratio⟩

namespace Plus
variable {p q : Dot}

theorem fixed (hp : r.InRow k p) : Pin.Natural k (-2) r.r₀ (p.lift k) := by
  refine natural (t:=p.r) (m:=p.m) ?_ (by exact_mod_cast (mem_Icc.mp hp.rIn).1) ?_ ?_
  · rw [mul_comm];exact hp.toValid.data
  · simp [Dot.lift,Dot.v]
  · have he : (p.r:ℤ)*p.s*p.c = (p.m:ℤ)*p.n+2 := by exact_mod_cast hp.toValid.ec
    simp only [Dot.lift]
    linear_combination -he

theorem c_limit (hp : r.InRow k p) : p.c≤r.length := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp.r hp.s)
  rw [hp.toValid.ec]
  exact (Nat.add_le_add_right hp.base 2).trans (r.length_ok.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (mem_Icc.mp hp.rIn).1 (mem_Icc.mp hp.sIn).1)))

theorem fit (hp : r.InRow k p) (he : r.Positioned H X)
    (hg : Frame r k X G) (hk : 0<k) (hx : 0<X) (hm : 0<r.m₀) (hu : 0<r.hi) :
    Dot.Fit G k X r.span r.length p := by
  refine ⟨⟨hp.toValid,hg.row.le.trans ?_,le_trans ?_ hg.high,hg.col.le.trans ?_,
    hg.col.le.trans ?_,le_trans ?_ hg.endS,le_trans ?_ hg.endS⟩,
    incline (Bal.reg hp he hk hx hm hu) hg.tilt,by exact_mod_cast c_limit hp⟩
  · exact_mod_cast (mem_Icc.mp hp.nIn).1
  · exact_mod_cast (mem_Icc.mp hp.vIn).2
  · exact_mod_cast (mem_Icc.mp hp.tIn).1
  · exact_mod_cast (mem_Icc.mp hp.sIn).1
  · exact_mod_cast (mem_Icc.mp hp.tIn).2
  · exact_mod_cast (mem_Icc.mp hp.sIn).2

theorem multi (hp : r.InRow k p) (hq : r.InRow k q) :
    (Lift.multiple (p.lift k,q.lift k)).natAbs≤r.limit := by
  apply common_pair _ _ _ _ _ _ hp.toValid.data hq.toValid.data _ _
    (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  all_goals simp only [Dot.lift]
  · exact_mod_cast (mem_Icc.mp hp.nIn).2
  · exact_mod_cast (mem_Icc.mp hp.tIn).2
  · exact_mod_cast (mem_Icc.mp hq.nIn).2
  · exact_mod_cast (mem_Icc.mp hq.tIn).2
  · exact_mod_cast (mem_Icc.mp hp.sIn).2
  · exact_mod_cast (mem_Icc.mp hq.sIn).2
  · exact_mod_cast c_limit hp
  · exact_mod_cast c_limit hq

theorem at_level (hp : r.InRow k p) (hn : 0<r.n₀) :
    |(-2:ℤ)*(p.lift k).c|≤(↑(r.index 1):ℤ)*(p.lift k).a := by
  apply tier (by norm_num) _ _ hn _ (Int.natCast_nonneg _)
  all_goals simp only [Dot.lift]
  · exact_mod_cast (mem_Icc.mp hp.nIn).1
  · exact_mod_cast (mem_Icc.mp hp.tIn).1
  · exact_mod_cast c_limit hp
end Plus
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerNegative
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower
variable {G : Grid} {r : Ranges} {k H N Y : ℕ} {X h Z A P E : ℝ} {d : ℤ}
namespace Minus
variable {p q : Back.Dot}

theorem fixed (hp : (flip r).InRow k p) : Pin.Natural k 2 r.r₀ (p.lift k) := by
  refine natural (t:=p.r) (m:=p.m) ?_ (by exact_mod_cast (mem_Icc.mp hp.rIn).1) ?_ ?_
  · rw [mul_comm];exact hp.toValid.data
  · simp [Back.Dot.lift,Back.Dot.v]
  · have he : (p.r:ℤ)*p.s*p.c = (p.m:ℤ)*p.n-2 := by
      have hz := congrArg (fun v : ℕ => (v:ℤ)) hp.toValid.ec
      simpa [Nat.cast_sub hp.toValid.big.le] using hz
    simp only [Back.Dot.lift]
    linear_combination -he

theorem c_limit (hp : (flip r).InRow k p) : p.c≤r.length := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp.r hp.s)
  rw [hp.toValid.ec]
  exact ((Nat.sub_le ..).trans ((hp.base).trans (Nat.le_add_right _ 2))).trans (r.length_ok.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (mem_Icc.mp hp.rIn).1 (mem_Icc.mp hp.sIn).1)))

theorem fit (hp : (flip r).InRow k p) (he : (flip r).Positioned H X)
    (hg : Frame r k X G) (hk : 0<k) (hx : 0<X) (hm : 0<r.m₀) (hu : 0<r.hi) :
    Back.Dot.Fit G k X r.span r.length p := by
  have hs := Back.Bal.reg (r:=flip r) hp he hk hx hm hu
  have ha : Back.Bal.amp (flip r) X k=Bal.amp r X k := rfl
  have hz : (flip r).span=r.span := rfl
  rw [ha,hz] at hs
  refine ⟨⟨hp.toValid,hg.row.le.trans ?_,le_trans ?_ hg.high,hg.col.le.trans ?_,
    hg.col.le.trans ?_,le_trans ?_ hg.endS,le_trans ?_ hg.endS⟩,
    incline hs hg.tilt,by exact_mod_cast c_limit hp⟩
  · exact_mod_cast (mem_Icc.mp hp.nIn).1
  · exact_mod_cast (mem_Icc.mp hp.vIn).2
  · exact_mod_cast (mem_Icc.mp hp.tIn).1
  · exact_mod_cast (mem_Icc.mp hp.sIn).1
  · exact_mod_cast (mem_Icc.mp hp.tIn).2
  · exact_mod_cast (mem_Icc.mp hp.sIn).2

theorem multi (hp : (flip r).InRow k p) (hq : (flip r).InRow k q) :
    (Lift.multiple (p.lift k,q.lift k)).natAbs≤r.limit := by
  apply common_pair _ _ _ _ _ _ hp.toValid.data hq.toValid.data _ _
    (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  all_goals simp only [Back.Dot.lift]
  · exact_mod_cast (mem_Icc.mp hp.nIn).2
  · exact_mod_cast (mem_Icc.mp hp.tIn).2
  · exact_mod_cast (mem_Icc.mp hq.nIn).2
  · exact_mod_cast (mem_Icc.mp hq.tIn).2
  · exact_mod_cast (mem_Icc.mp hp.sIn).2
  · exact_mod_cast (mem_Icc.mp hq.sIn).2
  · exact_mod_cast c_limit hp
  · exact_mod_cast c_limit hq

theorem at_level (hp : (flip r).InRow k p) (hn : 0<r.n₀) :
    |(2:ℤ)*(p.lift k).c|≤(↑(r.index 1):ℤ)*(p.lift k).a := by
  apply tier (by norm_num) _ _ hn _ (Int.natCast_nonneg _)
  all_goals simp only [Back.Dot.lift]
  · exact_mod_cast (mem_Icc.mp hp.nIn).1
  · exact_mod_cast (mem_Icc.mp hp.tIn).1
  · exact_mod_cast c_limit hp

end Minus
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerLayer
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower
namespace Plus
open Hit

theorem layer {U : Finset Hit} {r : Ranges} {H k N : ℕ}
    {f : ℕ → ℕ → ℕ → Prop} {F : Finset ℤ} {a : ℤ → ℂ} {X E h A P : ℝ}
    {w : ℕ → ℕ → ℕ → ℂ} (hr : r.Positioned H X) (hu : 0<r.n₀)
    (hn : 0<N) (he' : h*N=2*π) (hs : 0<r.hi) (hm : r.hi≤r.m₀)
    (ht : H≤r.m₁) (hk : 0<k) (hx : 0<X) (hh : 0<h) (he : 0≤E)
    (hf : Family U H r.m₁ f) (ho : ∀ n r s, f n r s → r.Coprime 2)
    (hw : ∀ n r s,f n r s → ‖w n r s‖≤1)
    (hw' : band F h) (ha : Budget F A P a)
    (hb : r.Encloses f) (hc : Fit r k N (-2) X h A P E) :
    ‖layerSum U F a X w k‖≤E := by
  obtain ⟨V,hv,hi⟩ := hb.rows k
  have hl (p) (h : p∈V) : ‖Dot.weight (coeff k w) p‖≤1 := by
    obtain ⟨⟨hp,hq⟩,_⟩ := (hv _).mp h
    unfold Dot.weight coeff
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw _ _ _ hq)).trans (hw _ _ _ hp)
  obtain ⟨Y,⟨c⟩,hc⟩ := hc
  have hp (p) (h : p∈V) := fit (hi p h) hr c.frame hk hx (hs.trans_le hm) hs
  have hz : 0<r.span := by have := hs.trans_le hm; unfold Ranges.span; positivity
  have hd : 0<r.span/N := by positivity
  have hd' := div_mul_cancel₀ r.span (by positivity : (N:ℝ)≠0)
  have hP : V.card≤ sites r := Ranges.count hi
    (fun p h => ho _ _ _ ((hv _).mp h).1.1) (tau_bound _)
  have hin : Set.InjOn (Dot.lift k) (↑V) := fun p h q g =>
    Dot.lift_inj hk (hi p h).toValid (hi q g).toValid
  have hphys (p) (h : p∈V) :
      Back.Physical c.G ((k:ℤ)*(-2)) r.span (2/X) (log k+log X) 0 r.length
        (p.lift k) (p.chart X k) := by
    rw [mul_comm (k:ℤ)]
    exact Tower.convert (by positivity) ((hp p h).physical hx hk)
  have hen := transfer hin c.raw hP hh he' hd hd' c.narrow hphys
    (fun p h => fixed (hi p h)) (fun p h => (hi p h).size (le_max_left ..))
    (fun p h q g => multi (hi p h) (hi q g)) (fun p h => at_level (hi p h) hu)
  have hm' := hr.lowM
  have hj (p) (h : p∈V) : r.m₀+p.step*2^r.depth≤H := by
    have h₀ := (Nat.mul_le_mul_right _ (hi p h).rstep).trans (Ranges.shifts hs hm)
    omega
  have e := (Bal.weighted hx hh he' hd hd' (fun p h => ⟨(hp p h).toValid,(hp p h).reg.inside⟩)
    hen (Ranges.span_le hs hm) hw' ha ha ht hv hj (coeff k w) hl).trans hc
  unfold layerSum
  rw [hf.layer_eq hv ho hk (by omega)]
  apply le_of_mul_le_mul_left _ (show 0<(2:ℝ)^r.depth by positivity)
  exact le_of_sq_le_sq e (by positivity)


end Plus
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerLeft
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower
namespace Minus
open Back.Hit

theorem layer {U : Finset Back.Hit} {r : Ranges} {H k N : ℕ}
    {f : ℕ → ℕ → ℕ → Prop} {F : Finset ℤ} {a : ℤ → ℂ} {X E h A P : ℝ}
    {w : ℕ → ℕ → ℕ → ℂ} (hr : (flip r).Positioned H X) (hu : 0<r.n₀)
    (hn : 0<N) (he' : h*N=2*π) (hs : 0<r.hi) (hm : r.hi≤r.m₀)
    (ht : H≤r.m₁) (hk : 0<k) (hx : 0<X) (hh : 0<h) (he : 0≤E)
    (hf : Family U H r.m₁ f) (ho : ∀ n r s, f n r s → r.Coprime 2)
    (hw : ∀ n r s,f n r s → ‖w n r s‖≤1)
    (hw' : band F h) (ha : Budget F A P a)
    (hb : (flip r).Encloses f) (hc : Fit r k N 2 X h A P E) :
    ‖layerSum U F a X w k‖≤E := by
  obtain ⟨V,hv,hi⟩ := hb.rows k
  have hl (p) (h : p∈V) : ‖Back.Dot.weight (coeff k w) p‖≤1 := by
    obtain ⟨⟨hp,hq⟩,_⟩ := (hv _).mp h
    unfold Back.Dot.weight coeff
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw _ _ _ hq)).trans (hw _ _ _ hp)
  obtain ⟨Y,⟨c⟩,hc⟩ := hc
  have hp (p) (h : p∈V) := fit (hi p h) hr c.frame hk hx (hs.trans_le hm) hs
  have hz : 0<r.span := by have := hs.trans_le hm; unfold Ranges.span; positivity
  have hd : 0<r.span/N := by positivity
  have hd' := div_mul_cancel₀ r.span (by positivity : (N:ℝ)≠0)
  have hP : V.card≤ sites r := Back.Ranges.count hi
    (fun p h => ho _ _ _ ((hv _).mp h).1.1) (tau_bound _)
  have hin : Set.InjOn (Back.Dot.lift k) (↑V) := fun p h q g =>
    Back.Dot.lift_inj hk (hi p h).toValid (hi q g).toValid
  have hphys (p) (h : p∈V) :
      Back.Physical c.G ((k:ℤ)*2) r.span (-2/X) (log k+log X) 0 r.length
        (p.lift k) (p.chart X k) := by
    rw [mul_comm (k:ℤ)]
    exact ((hp p h).physical hx hk)
  have hen := transfer hin c.raw hP hh he' hd hd' c.narrow hphys
    (fun p h => fixed (hi p h)) (fun p h => (hi p h).size (le_max_left ..))
    (fun p h q g => multi (hi p h) (hi q g)) (fun p h => at_level (hi p h) hu)
  have hm' : 2*r.m₀≤H := hr.lowM
  have hj (p) (h : p∈V) : r.m₀+p.step*2^r.depth≤H := by
    have h₀ := (Nat.mul_le_mul_right _ (hi p h).rstep).trans (Ranges.shifts hs hm)
    omega
  have e := (Back.Bal.weighted hx hh he' hd hd' (fun p h => ⟨(hp p h).toValid,(hp p h).reg.inside⟩)
    hen (Ranges.span_le hs hm) hw' ha ha ht hv hj (coeff k w) hl).trans hc
  unfold layerSum
  rw [hf.layer_eq hv ho hk (show r.m₀≤H by omega)]
  apply le_of_mul_le_mul_left _ (show 0<(2:ℝ)^r.depth by positivity)
  exact le_of_sq_le_sq e (by positivity)


end Minus
end Tower

end ChenMoving.Mellin
end
end

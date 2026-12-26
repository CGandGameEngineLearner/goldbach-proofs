import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup023
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup007
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup003

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BackChart
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back
open Chart Real
variable {p q : Chart} {A Z δ h C : ℝ} {i : Index}
theorem near_chart (hp : Regular A Z p) (hq : Regular A Z q)
    (hd : δ≤Z*h) (hc : 1≤3*(p.x+C)) (hc' : 1≤3*(q.x+C)) (ha : 1≤A) (hh : 0<h)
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
  have hg' := log_diff (B:=3) (by linarith only [hc] : 0<p.x+C)
    (by linarith only [hc'] : 0<q.x+C) hc hc'
    (show |(p.x+C)-(q.x+C)|≤A*h by rwa [add_sub_add_right_eq_sub])
  simp only [l,m,n,r,ratio,tail,abs_le] at *
  have he := mul_le_mul_of_nonneg_right (show A ≤ A^2 by nlinarith) hh.le
  have ht := mul_le_mul_of_nonneg_right (show 3*A ≤ 2*A^2+1 by nlinarith) hh.le
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [hw,hx,hy,hgap,hg',hh,he,ht]


end ChenMoving.Mellin.Back
end
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Real ChenMoving.Box

variable {G : Grid} {k : ℤ} {Z C α β L h δ : ℝ} {p q : Lift} {t u : Chart} {B : ℕ}

theorem close {i : Index} (hp : Physical G k Z C α β L p t)
    (hq : Physical G k Z C α β L q u) (hw : Narrow G k B L h)
    (hh : 0<h) (hd : δ≤Z*h) (hc : C≤0)
    (hi : Cell δ h i t.pt) (hi' : Cell δ h i u.pt) :
    Lift.Close G k B (p,q) := by
  obtain ⟨hl,hm,hr,ht⟩ := near_chart hp.reg hq.reg hd hp.room hq.room (by exact_mod_cast G.pa) hh hi hi'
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
    (hw : Narrow G k B L h) (hc : C≤0)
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

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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
    (hw : Narrow G k B L h) (hc : C≤0)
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

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open ChenMoving.Box

def flexCost (δ h : ℝ) (s : ℕ) (Z A P : ℝ) :=
  (localCost δ h (2^s) Z A P*2^s)*(((s:ℝ)+1)^2*4)

theorem flexible {G : Grid} {k : ℤ} {U : Finset Lift} {y : Lift → Chart}
    {Z C α β L h δ : ℝ} {D M N I B : ℕ}
    {F : Finset ℤ} {a b : ℤ → ℂ} {s : ℕ} {A P : ℝ}
    (hk : k≠0) (hg : G.admissible k)
    (hd : Mat.tauBound (max (G.need k) M) D)
    (hh : 0<h) (he : h*N=2*π) (hδ : 0<δ) (he' : δ*N=Z)
    (hw : Narrow G k B L h) (hc : C≤0)
    (hp : ∀ p∈U,Physical G k Z C α β L p (y p))
    (hi : ∀ p∈U, |Lift.level k p|≤(I:ℤ))
    (hm : ∀ p∈U, p.size.natAbs≤M)
    (hv : ∀ p∈U,∀ q∈U, (Lift.multiple (p,q)).natAbs≤M)
    (hz : Z*((2^s:ℕ):ℝ)≤1) (hw' : band F h)
    (ha : Budget F A P a) (hb : Budget F A P b)
    (l r : Lift → ℕ) (hl : ∀ p∈U,l p≤r p) (hr : ∀ p∈U,r p≤2^s) :
    window U (fun p => corrStep F a b (y p).pt) l r ^ 2 ≤
      (Lift.complexity G k B D I U.card:ℝ)*flexCost δ h s Z A P := by
  have hZ : 0≤Z := by rw [←he']; positivity
  have hk' : 0≤localCost δ h (2^s) Z A P := by
    unfold localCost
    have := cost_nonneg hZ ((show 0≤ mass F a by unfold mass; positivity).trans ha.l2)
      {0} (2^s) P
    positivity
  have hu := blocks (y:=fun p => (y p).pt) hh he hδ he'
    (fun p hp' => (hp p hp').reg.inside) hz hw' ha hb
  have ht := window_bound hk' hu l r hl hr
  rw [mul_assoc,mul_assoc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (chart_energy hk hg hd hh he hδ he' hw hc hp hi hm hv))
    (show 0≤flexCost δ h s Z A P by unfold flexCost; positivity))

end ChenMoving.Mellin.Back
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerTouch
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

variable {G : Grid} {o : Bool} {k d R : ℤ} {Z C α β L h δ : ℝ} {p q : Lift} {t u : Chart}
  {B N J M D P : ℕ}
structure Narrow (G : Grid) (o : Bool) (k : ℤ) (B : ℕ) (L h : ℝ) : Prop where
  shape : ((highD G ^ 2:ℤ):ℝ)*width G h ≤
    (((B:ℤ)*(G.K*G.R*G.S)*G.S:ℤ):ℝ)
  singular : (|k|:ℝ) * (((highD G ^ 2:ℤ):ℝ)*width G h) < ((lowD G ^ 2:ℤ):ℝ)
  diagonal : (highD G:ℝ)*L*width G h ≤ (((B:ℤ)*(G.R*Pin.radius G o):ℤ):ℝ)
  sharp : (highD G:ℝ)*L*width G h*(G.K:ℝ)^2 ≤
    (((B:ℤ)*|k| *G.R^2:ℤ):ℝ)

def Sharp (G : Grid) (k : ℤ) (B : ℕ) (p q : Lift) :=
  |Lift.cross (p,q)| *G.K^2 ≤ (B:ℤ)*|k| *G.R^2

theorem cross_le (hp : Back.Physical G k Z C α β L p t)
    (hq : Back.Physical G k Z C α β L q u)
    (hc : |t.tail C-u.tail C|≤width G h) :
    ((|Lift.cross (p,q)|:ℤ):ℝ) ≤ (highD G:ℝ)*L*width G h := by
  have ha := hp.toData.pa
  have hb := hq.toData.pa
  have hx := hp.pos
  have hy := hq.pos
  change ((|p.a*q.c-q.a*p.c|:ℤ):ℝ)≤_
  rw [Int.cast_abs,Int.cast_sub]
  apply diff_log (by positivity) (by positivity) (Back.productHigh hp hq) (Back.productHigh hq hp)
  rw [Int.cast_mul,Int.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),abs_le]
  rw [abs_le] at hc
  constructor <;> linarith only [hp.ratio,hq.ratio,hc]

theorem regular_size (hp : Back.Physical G k Z C α β L p t)
    (hq : Back.Physical G k Z C α β L q u) (hw : Narrow G o k B L h)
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

theorem close {i : Index} (hp : Back.Physical G k Z C α β L p t)
    (hq : Back.Physical G k Z C α β L q u) (hw : Narrow G o k B L h)
    (hh : 0<h) (hd : δ≤Z*h)
    (hi : Cell δ h i t.pt) (hi' : Cell δ h i u.pt) :
    Pin.Touch G o k B (p,q) ∧ Sharp G k B p q := by
  obtain ⟨hl,hm,hr,ht⟩ := Back.near_chart hp.reg hq.reg hd hp.room hq.room (by exact_mod_cast G.pa) hh hi hi'
  have h := cross_le hp hq ht
  refine ⟨⟨?_,?_,(Int.cast_le (R:=ℝ)).mp (h.trans hw.diagonal),regular_size hp hq hw hm⟩,?_⟩
  · have hp' := topBound hp.n hp.na hp.toInside
    have hq' := topBound hq.n hq.na hq.toInside
    exact (Int.cast_le (R:=ℝ)).mp
      ((int_log hp'.1 hq'.1 hp'.2 hq'.2 hp.left hq.left hl).trans hw.shape)
  · have hp' := topBound hp.v hp.va hp.toInside
    have hq' := topBound hq.v hq.va hq.toInside
    exact (Int.cast_le (R:=ℝ)).mp
      ((int_log hp'.1 hq'.1 hp'.2 hq'.2 hp.right hq.right hr).trans hw.shape)
  · apply (Int.cast_le (R:=ℝ)).mp
    rw [Int.cast_mul,Int.cast_pow]
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans hw.sharp

end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerPair
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

variable {G : Grid} {o : Bool} {k d R : ℤ} {Z C α β L h δ : ℝ} {p q : Lift} {t u : Chart}
  {B N J M D P : ℕ}

def Raw (G : Grid) (o : Bool) (k d R : ℤ) (B J M P Y : ℕ) :=
  ∀ (U : Finset Lift) (tag : Lift → Index),
    U.card≤P → (∀ p∈U, Pin.Valid G k d R p) → (∀ p∈U,p.size.natAbs≤M) →
    (∀ p∈U,∀ q∈U,(Lift.multiple (p,q)).natAbs≤M) →
    (∀ p∈U, |d*p.c|≤(J:ℤ)*p.a) →
    (∀ p∈U,∀ q∈U, tag p=tag q → Pin.Touch G o (k*d) B (p,q) ∧ Sharp G (k*d) B p q) →
      (pairs U tag).card≤Y

theorem raw (hk : 0<k) (hd : d≠0) (hr : 0<R)
    (ha : Pin.Allowed G o k d R D) (hD : Mat.tauBound M D)
    (hK : (k*d).natAbs≤M) :
    Raw G o k d R B J M P (Pin.price G o k d D B J P) :=
  fun _ tag hu hp hm hv hj hc => Pin.energy tag hk hd hr ha hD hK hu hp hm hv hj
    (fun p h₁ q h₂ ht => (hc p h₁ q h₂ ht).1)

theorem transfer {Y : ℕ} {γ : Type*} [Nonempty γ] {U : Finset γ} {y : γ → Chart}
    {f : γ → Lift} (hf : Set.InjOn f U)
    (ht : Raw G o k d R B J M P Y) (hu : U.card≤P)
    (hh : 0<h) (he : h*N=2*π) (hδ : 0<δ) (he' : δ*N=Z)
    (hw : Narrow G o (k*d) B L h)
    (hp : ∀ a∈U,Back.Physical G (k*d) Z C α β L (f a) (y a))
    (hn : ∀ a∈U, Pin.Natural k d R (f a))
    (hm : ∀ a∈U,(f a).size.natAbs≤M)
    (hv : ∀ a∈U,∀ b∈U,(Lift.multiple (f a,f b)).natAbs≤M)
    (hj : ∀ a∈U, |d*(f a).c|≤(J:ℤ)*(f a).a) :
    (pairs U (fun a => tile δ h (y a).pt)).card≤Y := by
  let V := U.image f
  let w := Function.invFunOn f (U : Set γ)
  have hleft (a) (ha : a∈U) : w (f a)=a := hf.leftInvOn_invFunOn ha
  let tag := fun p => tile δ h (y (w p)).pt
  have htag (a) (ha : a∈U) : tag (f a)=tile δ h (y a).pt := by
    rw [show tag (f a)=tile δ h (y (w (f a))).pt by rfl,hleft _ ha]
  apply le_trans (b:=(pairs V tag).card)
  · apply card_le_card_of_injOn (fun p : γ × γ => (f p.1,f p.2))
    · intro p h
      obtain ⟨h₁,h₂,ht⟩ := mem_pairs.mp h
      exact mem_pairs.mpr ⟨mem_image_of_mem _ h₁,mem_image_of_mem _ h₂,
        (htag _ h₁).trans (ht.trans (htag _ h₂).symm)⟩
    · intro a ha b hb he
      obtain ⟨h₁,h₂,_⟩ := mem_pairs.mp ha
      obtain ⟨h₃,h₄,_⟩ := mem_pairs.mp hb
      exact Prod.ext (hf h₁ h₃ (congrArg Prod.fst he)) (hf h₂ h₄ (congrArg Prod.snd he))
  refine ht V tag (card_image_le.trans hu) ?_ ?_ ?_ ?_ ?_
  all_goals
    intro p hq
    obtain ⟨a,ht,rfl⟩ := mem_image.mp hq
  · exact ⟨(hp _ ht).toInside, hn _ ht⟩
  · exact hm _ ht
  · intro q hq
    obtain ⟨b,ht',rfl⟩ := mem_image.mp hq
    exact hv _ ht _ ht'
  · exact hj _ ht
  · intro q hq h
    obtain ⟨b,ht',rfl⟩ := mem_image.mp hq
    rw [htag _ ht,htag _ ht'] at h
    have hy (a) (ht : a∈U) := (tile_ok hh he hδ he' (hp a ht).reg.inside).2
    apply close (hp _ ht) (hp _ ht') hw hh (mesh he hδ he') (hy _ ht)
    rw [h]
    exact hy _ ht'
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ShortMoment
section
/- Interval version of the four-form presieve. Adapted from
   Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d of chth1z, Apache-2.0. -/
noncomputable section
open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open ChenSquareSample.WindowModel SieveFourier ChenSieve
open scoped Classical Topology
namespace ChenMoving

private theorem tau_pos {n : ℕ} (hn : 0<n) : 0<n.divisors.card :=
  card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩

private theorem tau_mul_le {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    (a*b).divisors.card≤a.divisors.card*b.divisors.card := by
  let S := a.divisors ×ˢ b.divisors
  let f (i : ℕ×ℕ) := i.1*i.2
  have hh : (a*b).divisors⊆S.image f := by
    intro m hm
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hm).1
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨hv,hb.ne'⟩⟩,rfl⟩
  exact ((card_le_card hh).trans card_image_le).trans_eq (card_product ..)

private theorem tau_dvd {a b : ℕ} (hb : 0<b) (h : a∣b) : a.divisors.card≤b.divisors.card := by
  apply card_le_card
  intro n hn
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hn).1.trans h,hb.ne'⟩


private theorem shift_count (R : (p : ℕ) → Finset (ZMod p)) (y X Z a : ℕ)
    {d : ℕ} (hd : 0<d) (ha : Z ≤ a)
    (hr : ∀ p,p.Prime → (R p).card≤4 ∧ localMass R p≤4/5) :
    (((sifted R y Z (Z+X)).filter (fun n => Nat.ModEq d n a)).card:ℝ)≤
      4*((X:ℝ)/d+1)*(density R y*(d.divisors.card:ℝ)^3)+((y^(8*(128+2)):ℕ):ℝ)^2 := by
  let R' := fun (p : ℕ) => (R p).image (fun x => x - (Z:ZMod p))
  have hcard (p : ℕ) : (R' p).card = (R p).card :=
    card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have hl (p : ℕ) : localMass R' p = localMass R p := by rw [localMass,localMass,hcard]
  have hV : density R' y = density R y := by simp only [density,hl]
  have hR' : ∀ p,p.Prime → (R' p).card≤4 ∧ localMass R' p≤4/5 := by
    intro p hp
    rw [hcard,hl]
    exact hr p hp
  have h := sifted_progression R' y X (a-Z) hd hR'
  rw [hV] at h
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun n => n-Z)
  · intro n hn
    obtain ⟨hi,he⟩ := mem_filter.mp hn
    obtain ⟨hs,hR⟩ := mem_filter.mp hi
    obtain ⟨hnl,hnu⟩ := mem_Icc.mp hs
    dsimp only
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,?_⟩
    · intro p hp he
      obtain ⟨x,hx,hx'⟩ := mem_image.mp he
      rw [Nat.cast_sub hnl] at hx'
      exact hR p hp ((sub_left_inj.mp hx' : x = n) ▸ hx)
    · apply Nat.ModEq.add_right_cancel' Z
      rwa [Nat.sub_add_cancel hnl,Nat.sub_add_cancel ha]
  · intro n hn m hm he
    have hn' := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
    have hm' := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
    dsimp at he
    omega

theorem shifted_double_divisor_count (R : (p : ℕ) → Finset (ZMod p)) (y X Z d e : ℕ) (A : Finset ℕ)
    (hr : ∀ p,p.Prime → (R p).card≤4 ∧ localMass R p≤4/5) (hA : A⊆sifted R y Z (Z+X))
    (hd : 0<d) (he : 0<e) (ht : d*e≤X)
    (hcost : ((y^(8*(128+2)):ℕ):ℝ)^2≤(X:ℝ)/((d*e:ℕ):ℝ)*density R y) :
    ((A.filter (fun n => d∣n ∧ e∣n+2)).card:ℝ)≤17*((X:ℝ)/((d*e:ℕ):ℝ))*density R y*
      (d.divisors.card:ℝ)^3*(e.divisors.card:ℝ)^3 := by
  let B := A.filter (fun n => d∣n ∧ e∣n+2)
  let l := d.lcm e
  let g := d.gcd e
  let V := density R y
  let D := (d*e:ℕ)
  have hV : 0≤V := density_nonneg R y (fun p hp => (hr p hp).2)
  have hD : 0<D := Nat.mul_pos hd he
  have hD' : (0:ℝ)<D := Nat.cast_pos.mpr hD
  have hl : 0<l := Nat.lcm_pos hd he
  have hl' : (0:ℝ)<l := Nat.cast_pos.mpr hl
  have hld : l∣D := Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)
  have hτ := (tau_dvd hD hld).trans (tau_mul_le hd he)
  have hτ' : (l.divisors.card:ℝ)^3≤(d.divisors.card:ℝ)^3*(e.divisors.card:ℝ)^3 := by
    rw [←mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hτ) 3
  have htau : (1:ℝ)≤(l.divisors.card:ℝ)^3 := one_le_pow₀ (Nat.one_le_cast.mpr (tau_pos hl))
  change (B.card:ℝ)≤17*((X:ℝ)/D)*V*(d.divisors.card:ℝ)^3*(e.divisors.card:ℝ)^3
  rcases B.eq_empty_or_nonempty with hz|hne
  · rw [hz,card_empty,Nat.cast_zero]; positivity
  obtain ⟨n₀,hn₀⟩ := hne
  obtain ⟨ha₀,hd₀,he₀⟩ := mem_filter.mp hn₀
  have hg₁ : g∣n₀ := (Nat.gcd_dvd_left ..).trans hd₀
  have hg₂ : g∣n₀+2 := (Nat.gcd_dvd_right ..).trans he₀
  have hg2 := Nat.le_of_dvd (by decide : 0<2) ((Nat.dvd_add_right hg₁).mp hg₂)
  have hsub : B⊆(sifted R y Z (Z+X)).filter (fun n => Nat.ModEq l n n₀) := by
    intro n hn
    obtain ⟨ha,hd',he'⟩ := mem_filter.mp hn
    have h₁ := hd'.modEq_zero_nat.trans hd₀.modEq_zero_nat.symm
    have h₂ := he'.modEq_zero_nat.trans he₀.modEq_zero_nat.symm
    exact mem_filter.mpr ⟨hA ha,Nat.mod_lcm h₁ (Nat.ModEq.add_right_cancel' 2 h₂)⟩
  have hsum := (Nat.cast_le.mpr (card_le_card hsub)).trans (shift_count R y X Z n₀ hl (mem_Icc.mp (mem_filter.mp (hA ha₀)).1).1 hr)
  have hDX : (l:ℝ)≤X := Nat.cast_le.mpr ((Nat.le_of_dvd hD hld).trans ht)
  have h₁ : 1≤(X:ℝ)/l := (one_le_div hl').mpr hDX
  have hmul : (g:ℝ)*(l:ℝ)=D := by exact_mod_cast Nat.gcd_mul_lcm d e
  have hg' : (g:ℝ)≤2 := by exact_mod_cast hg2
  have hratio : (X:ℝ)/l≤2*((X:ℝ)/D) := by
    rw [←mul_div_assoc,div_le_div_iff₀ hl' hD']
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg' hl'.le) (Nat.cast_nonneg X)
    rw [hmul] at hh
    linarith only [hh]
  have hhead : 4*((X:ℝ)/l+1)≤16*((X:ℝ)/D) := by linarith only [h₁,hratio]
  have hc := hcost.trans (le_mul_of_one_le_right (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hD'.le) hV) htau)
  have hh := mul_le_mul_of_nonneg_right hhead (mul_nonneg hV (pow_nonneg (Nat.cast_nonneg (α:=ℝ) l.divisors.card) 3))
  have ht₃ : (B.card:ℝ)≤17*((X:ℝ)/D)*V*(l.divisors.card:ℝ)^3 := by
    change (B.card:ℝ)≤4*((X:ℝ)/l+1)*(V*(l.divisors.card:ℝ)^3)+_ at hsum
    change ((y^(8*(128+2)):ℕ):ℝ)^2≤((X:ℝ)/D)*V*(l.divisors.card:ℝ)^3 at hc
    linarith only [hsum,hc,hh]
  exact ht₃.trans ((mul_le_mul_of_nonneg_left hτ' (by positivity : 0≤17*((X:ℝ)/D)*V)).trans_eq (by ring))

private theorem primes_eq (z : ℕ) : FareyBrun.primes z = z.primesLE := by
  ext p
  simp only [FareyBrun.primes, mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩⟩

/-- For the small cutoff the sieve rounding is absorbed uniformly over
the short moduli in the divisor expansion. -/
private theorem absorb_progression_round :
    ∀ᶠ X : ℕ in atTop,∀ (R : (p : ℕ) → Finset (ZMod p)) (y D : ℕ),0<D →
      y≤FareyBrun.cut X 131072 → (D:ℝ)≤(X:ℝ)^(1/4:ℝ) →
      (∀ p,p.Prime → (R p).card≤4 ∧ localMass R p≤4/5) →
      ((y^(8*(128+2)):ℕ):ℝ)^2≤(X:ℝ)/D*density R y := by
  obtain ⟨c,hc,hfloor⟩ := euler_subpower (by norm_num : (0:ℝ)<1/8)
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [ht.eventually_ge_atTop (1/c),eventually_ge_atTop (2:ℕ)] with X hbig hX R y D hD hy hd hr
  have hx : 0<(X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hx₁ : 1≤(X:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hDX := Real.rpow_pos_of_pos hx (1/4:ℝ)
  have hyX := hy.trans ((FareyBrun.cut_le_sqrt X 131072 (by omega) (by decide)).trans (Nat.sqrt_le_self X))
  have hy₁ : (y:ℝ)≤(X:ℝ)^((1:ℝ)/131072) := (Nat.cast_le.mpr hy).trans (Nat.floor_le (Real.rpow_nonneg hx.le _))
  have hV := hfloor R X y hX hyX hr
  rw [primes_eq] at hV
  change c*(X:ℝ)^(-(1/8:ℝ))≤density R y at hV
  have hs : ((y^(8*(128+2)):ℕ):ℝ)^2≤(X:ℝ)^(1/8:ℝ) := by
    push_cast
    rw [←pow_mul]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hy₁ _).trans
    rw [←Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
  apply hs.trans
  have hbig' : 1≤c*(X:ℝ)^(1/2:ℝ) := by
    change 1/c≤(X:ℝ)^(1/2:ℝ) at hbig
    have h' := (div_le_iff₀ hc).mp hbig
    linarith only [h']
  calc
    _ ≤ (c*(X:ℝ)^(1/2:ℝ))*(X:ℝ)^(1/8:ℝ) := le_mul_of_one_le_left (Real.rpow_nonneg hx.le _) hbig'
    _ = ((X:ℝ)/(X:ℝ)^(1/4:ℝ))*(c*(X:ℝ)^(-(1/8:ℝ))) := by
      rw [show (X:ℝ)/(X:ℝ)^(1/4:ℝ)=(X:ℝ)^(1-1/4:ℝ) by rw [Real.rpow_sub hx,Real.rpow_one]]
      rw [mul_assoc,←Real.rpow_add hx,show (X:ℝ)^(1-1/4:ℝ)*(c*(X:ℝ)^(-(1/8:ℝ)))=c*((X:ℝ)^(1-1/4:ℝ)*(X:ℝ)^(-(1/8:ℝ))) by ring,
        ←Real.rpow_add hx]
      norm_num
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_left hx.le (Nat.cast_pos.mpr hD) hd) hV
      (mul_nonneg hc.le (Real.rpow_nonneg hx.le _)) (div_nonneg hx.le (Nat.cast_nonneg _))
private theorem expand_short_divisors (P : Finset ℕ) (n D : ℕ) (hn : 0<n) (hP : n.primeFactors⊆P)
    (F : ℕ → ℝ) :
    (∑ d ∈ n.divisors.filter (fun d => d≤D),F d)=
      ∑ d ∈ (Icc 1 D).filter (fun d => d.primeFactors⊆P),if d∣n then F d else 0 := by
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [mem_filter,mem_Icc,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd,_⟩,hd'⟩
    exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd hn,hd'⟩,(Nat.primeFactors_mono hd hn.ne').trans hP⟩,hd⟩
  · rintro ⟨⟨⟨_,hd⟩,_⟩,hd'⟩
    exact ⟨⟨hd',hn.ne'⟩,hd⟩

private theorem double_divisor_expand (A U : Finset ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ A,(∑ d ∈ U,if d∣n then F d else 0)*(∑ e ∈ U,if e∣n+2 then F e else 0))=
      ∑ d ∈ U,∑ e ∈ U,(F d*F e)*((A.filter (fun n => d∣n ∧ e∣n+2)).card:ℝ) := by
  simp_rw [sum_mul_sum]
  rw [sum_comm (s:=A) (t:=U)]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have he (n : ℕ) : (if d∣n then F d else 0)*(if e∣n+2 then F e else 0)=
      if d∣n ∧ e∣n+2 then F d*F e else 0 := by split_ifs <;> simp_all
  simp_rw [he]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]

set_option maxRecDepth 8192 in
/-- Rough four-form counts with divisor moments on both adjacent arguments,
uniformly over all admissible choices of the other local residues. -/
theorem shifted_rough_moment (m : ℕ) : ∃ (C : ℝ) (D : ℕ),0<C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (R : (p : ℕ) → Finset (ZMod p)) (A : Finset ℕ) (y Z : ℕ),Z+X+2<X^2 → y≤FareyBrun.cut X 131072 →
    (∀ p,p.Prime → (R p).card≤4 ∧ localMass R p≤4/5) → A⊆sifted R y Z (Z+X) →
    (∀ n ∈ A,0<n ∧ ∀ p ∈ y.primesLE,¬p∣n ∧ ¬p∣n+2) →
    (∑ n ∈ A,(n.divisors.card:ℝ)^m*((n+2).divisors.card:ℝ)^m)≤
      C*(X:ℝ)*density R y*(primeProduct ((X^2).primesLE\y.primesLE))^D := by
  let k := 64*m
  obtain ⟨D,hE⟩ := divisor_euler_bound (k+3)
  let c := (2:ℝ)^k
  refine ⟨17*c^2,2*D,by dsimp only [c]; positivity,?_⟩
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [absorb_progression_round,ht.eventually_ge_atTop 2,eventually_ge_atTop (4:ℕ)] with X hround hpow hX R A y Z hZ hy hr hA hrough
  let V := (X:ℝ)^(1/32:ℝ)
  let Y := ⌈V⌉₊
  let P := (X^2).primesLE\y.primesLE
  let U := (Icc 1 (Y^2)).filter (fun d => d.primeFactors⊆P)
  let F := fun n : ℕ => (n.divisors.card:ℝ)^k
  let G := fun n : ℕ => (n.divisors.card:ℝ)^(k+3)/n
  let Ω := density R y
  have hx : 0<(X:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ : 1≤(X:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hV : 2≤V := hpow
  have hY : 2≤Y := by exact_mod_cast hV.trans (Nat.le_ceil V)
  have hY' : (Y:ℝ)≤(X:ℝ)^(1/16:ℝ) := by
    have he : V^2=(X:ℝ)^(1/16:ℝ) := by dsimp only [V]; rw [←Real.rpow_mul_natCast hx.le]; norm_num
    rw [←he]
    nlinarith only [Nat.ceil_lt_add_one (show 0≤V by linarith only [hV]),hV,sq_nonneg (V-2)]
  have hlarge : X^2≤Y^64 := by
    have he : V^64=(X:ℝ)^2 := by dsimp only [V]; rw [←Real.rpow_mul_natCast hx.le]; norm_num
    have hh := pow_le_pow_left₀ (show 0≤V by linarith only [hV]) (Nat.le_ceil V) 64
    rw [he] at hh
    have hx' : (X:ℝ)+2<(X:ℝ)^2 := by nlinarith only [show (4:ℝ)≤X by exact_mod_cast hX,sq_nonneg ((X:ℝ)-3)]
    exact_mod_cast hh
  have hends (d : ℕ) (hd : d∈U) := mem_Icc.mp (mem_filter.mp hd).1
  have hlev (d e : ℕ) (hd : d∈U) (he : e∈U) : ((d*e:ℕ):ℝ)≤(X:ℝ)^(1/4:ℝ) := by
    have h₀ := Nat.mul_le_mul (hends d hd).2 (hends e he).2
    have hh : d*e≤Y^4 := h₀.trans_eq (by ring)
    apply (Nat.cast_le.mpr hh).trans
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg Y) hY' 4).trans_eq (by rw [←Real.rpow_mul_natCast hx.le];norm_num)
  have hC₀ : 0≤c := by dsimp only [c]; positivity
  have hΩ : 0≤Ω := density_nonneg R y (fun p hp => (hr p hp).2)
  have hs (n : ℕ) (hn : 0<n) (hbound : n<X^2) (hr' : ∀ p ∈ y.primesLE,¬p∣n) :
      (n.divisors.card:ℝ)^m≤c*∑ d ∈ U,if d∣n then F d else 0 := by
    have hp' : n.primeFactors⊆P := by
      intro p hp
      refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hbound.le,Nat.prime_of_mem_primeFactors hp⟩,
        fun hh => hr' p hh (Nat.dvd_of_mem_primeFactors hp)⟩
    have hh := short_divisor_sum hn hY (hbound.trans_le hlarge) m
    change _≤c*(∑ d ∈ n.divisors.filter (fun d => d≤Y^2),F d) at hh
    rwa [expand_short_divisors P n (Y^2) hn hp' F] at hh
  have hF (n : ℕ) : 0≤F n := pow_nonneg (Nat.cast_nonneg _) _
  have hpoint (n : ℕ) (hn : n∈A) :
      (n.divisors.card:ℝ)^m*((n+2).divisors.card:ℝ)^m≤
        c^2*((∑ d ∈ U,if d∣n then F d else 0)*(∑ e ∈ U,if e∣n+2 then F e else 0)) := by
    have hnx := (mem_Icc.mp (mem_filter.mp (hA hn)).1).2
    obtain ⟨hn₀,hh⟩ := hrough n hn
    exact (mul_le_mul (hs n hn₀ (by omega) (fun p hp => (hh p hp).1)) (hs (n+2) (by omega) (by omega) (fun p hp => (hh p hp).2))
      (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg hC₀ (sum_nonneg (fun d _ => by split_ifs; exact hF _; exact le_rfl)))).trans_eq (by ring)
  have hb (d e : ℕ) (hd : d∈U) (he : e∈U) :
      (F d*F e)*((A.filter (fun n => d∣n ∧ e∣n+2)).card:ℝ)≤(17*(X:ℝ)*Ω)*(G d*G e) := by
    have hd' : 0<d := (hends d hd).1
    have he' : 0<e := (hends e he).1
    have hDX : d*e≤X := Nat.cast_le.mp ((hlev d e hd he).trans
      ((Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1:ℝ)/4≤1)).trans_eq (Real.rpow_one _)))
    have hh := shifted_double_divisor_count R y X Z d e A hr hA hd' he' hDX
      (hround R y (d*e) (Nat.mul_pos hd' he') hy (hlev d e hd he) hr)
    apply (mul_le_mul_of_nonneg_left hh (mul_nonneg (hF d) (hF e))).trans_eq
    simp only [F,G,Ω,pow_add,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
    ring
  have hEuler := hE P U (Y^2) (fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
    (fun d hd => ⟨(hends d hd).1,(hends d hd).2,(mem_filter.mp hd).2⟩)
  change (∑ d ∈ U,G d)≤primeProduct P^D at hEuler
  have hSum := sum_le_sum (s:=U) (fun d hd => sum_le_sum (s:=U) (fun e he => hb d e hd he))
  simp only [←mul_sum,←sum_mul] at hSum
  apply (sum_le_sum hpoint).trans
  rw [←mul_sum,double_divisor_expand]
  have hsq := pow_le_pow_left₀ (sum_nonneg (fun d _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg d))) hEuler 2
  calc
    _ ≤ c^2*((17*(X:ℝ)*Ω)*((∑ d ∈ U,G d)^2)) := mul_le_mul_of_nonneg_left (hSum.trans_eq (by ring)) (sq_nonneg c)
    _ ≤ c^2*((17*(X:ℝ)*Ω)*(primeProduct P^D)^2) := by gcongr
    _ = _ := by rw [←pow_mul (primeProduct P),Nat.mul_comm D 2]; change c^2*(17*(X:ℝ)*Ω*primeProduct P^(2*D))=17*c^2*(X:ℝ)*Ω*primeProduct P^(2*D); ring


end ChenMoving
end
end

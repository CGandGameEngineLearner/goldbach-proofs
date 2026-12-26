import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup056

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChartPacket
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart

structure Packet where
  A : Finset ℕ
  w : ℕ → ℂ
  l : ℝ
  t : ℝ

namespace Packet
open Mellin
variable {p q : Packet} {n m : ℕ} {R S L : ℝ} {F : ℕ → ℂ}

def weight (p : Packet) (n : ℕ) := if n∈p.A then p.w n else 0
def read (p : Packet) (F : ℕ → ℂ) := ∑ n∈p.A,p.w n*F n
def pair (p q : Packet) (F : ℕ → ℂ) := p.read (fun n => q.read (fun m => F (n*m)))
def fibre (p q : Packet) (n : ℕ) :=
    (p.A ×ˢ q.A).filter fun x => x.1*x.2=n
def join (p q : Packet) : Packet :=
  ⟨(p.A ×ˢ q.A).image (fun x => x.1*x.2),
    fun n => ∑ x∈fibre p q n,p.w x.1*q.w x.2,p.l*q.l,p.t*q.t⟩

structure Valid (p : Packet) (R : ℝ) : Prop where
  lo : 1≤p.l
  hi : p.l≤p.t
  rang : ∀ n∈p.A,p.l≤n ∧ (n:ℝ)≤p.t
  zero : 0≤R
  wt : ∀ n∈p.A,‖p.w n‖≤R

theorem pair_eq (p q : Packet) (F : ℕ → ℂ) :
    pair p q F=∑ n∈p.A,∑ m∈q.A,p.w n*q.w m*F (n*m) := by
  simp only [pair,read,mul_sum,mul_assoc]

theorem swap (p q : Packet) (F : ℕ → ℂ) : pair p q F = pair q p F := by
  rw [pair_eq,pair_eq,sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by rw [mul_comm n m,mul_comm (p.w n)]

theorem read_join (p q : Packet) (F : ℕ → ℂ) : (p.join q).read F=pair p q F := by
  have h : ∀ x∈p.A ×ˢ q.A,x.1*x.2∈(p.join q).A := fun _ hx => mem_image_of_mem _ hx
  rw [pair_eq,←sum_product',←sum_fiberwise_of_maps_to (g:=fun x : ℕ × ℕ => x.1*x.2) h]
  refine sum_congr rfl fun n hn => ?_
  show (∑ x∈p.fibre q n,p.w x.1*q.w x.2)*F n=_
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem to_field {d : Rect.Domain} (hp : p.A⊆d.rows) (hq : q.A⊆d.cols) (F : ℕ → ℂ) :
    pair p q F=field d p.weight q.weight F := by
  simp only [pair_eq,field,weight]
  rw [←sum_subset hp (f:=fun n => ∑ m∈d.cols,(if n∈p.A then p.w n else 0)*
    (if m∈q.A then q.w m else 0)*F (n*m)) (by intro i _ hi;simp [hi])]
  apply sum_congr rfl
  intro n hn
  simp only [hn,ite_true]
  exact (sum_congr rfl (g:=fun m => p.w n*(if m∈q.A then q.w m else 0)*F (n*m))
    fun m hm => by simp [hm]).trans (sum_subset hq (by intro j _ hj;simp [hj]))

theorem Valid.pos (hp : p.Valid R) (hn : n∈p.A) : 0<n := by
  exact_mod_cast hp.lo.trans (hp.rang n hn).1

theorem Valid.small (hp : p.Valid R) (n : ℕ) : ‖p.weight n‖≤R := by
  unfold weight
  split
  · exact hp.wt _ ‹_›
  · simpa using hp.zero

end Packet
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChartFactors
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
namespace Packet
open Mellin
variable {p q : Packet} {n m : ℕ} {R S L : ℝ} {F : ℕ → ℂ}

theorem Valid.join (hp : p.Valid R) (hq : q.Valid S) :
    (p.join q).Valid (tau ⌊p.t*q.t⌋₊*(R*S)) := by
  have h₁ := zero_le_one.trans hp.lo
  have h₂ := zero_le_one.trans hq.lo
  have h₃ (n : ℕ) (hn : n∈(p.join q).A) : p.l*q.l≤n ∧ (n:ℝ)≤p.t*q.t := by
    obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨hi,hj⟩ := mem_product.mp hi
    have hi := hp.rang _ hi
    have hj := hq.rang _ hj
    simp only [Nat.cast_mul]
    exact ⟨mul_le_mul hi.1 hj.1 h₂ (by positivity),mul_le_mul hi.2 hj.2
      (by positivity) (h₁.trans hp.hi)⟩
  have h₄ := one_le_mul_of_one_le_of_one_le hp.lo hq.lo
  have h₅ := mul_nonneg hp.zero hq.zero
  refine ⟨h₄,mul_le_mul hp.hi hq.hi h₂ (h₁.trans hp.hi),h₃,
    mul_nonneg (Nat.cast_nonneg _) h₅,?_⟩
  intro n hn
  have hn' : n≠0 := Nat.ne_of_gt (by exact_mod_cast h₄.trans (h₃ n hn).1 : 0<n)
  have ht : (fibre p q n).card ≤ tau ⌊p.t*q.t⌋₊ := by
    refine le_trans ?_ (tau_bound _ n (Nat.le_floor (h₃ n hn).2))
    apply card_le_card_of_injOn Prod.fst
    · exact fun x hx => Nat.mem_divisors.mpr ⟨⟨x.2,(mem_filter.mp hx).2.symm⟩,hn'⟩
    · intro x hx y hy he
      have hk := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      rw [he] at hk
      exact Prod.ext he (Nat.eq_of_mul_eq_mul_left (hp.pos (mem_product.mp (mem_filter.mp hy).1).1) hk)
  apply (norm_sum_le ..).trans
  apply (sum_le_card_nsmul _ _ (R*S) ?_).trans
  · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) h₅
  intro x hx
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hx).1
  rw [norm_mul]
  exact mul_le_mul (hp.wt _ hi) (hq.wt _ hj) (norm_nonneg _) hp.zero

section
open Mellin
variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {a b d u : ℝ} {σ : Bool} {p q : ι → Packet}

structure Size (s : Scale ι) (p : ι → Packet) (a : ℝ) : Prop where
  left : Rate s (fun i => (p i).l) a
  right : Rate s (fun i => (p i).t) a
  coef : ∃ R : ι → ℝ,Rate s R 0 ∧ ∀ᶠ i in s.l,(p i).Valid (R i)

theorem Size.cheap (h : Size s p a) : Cheap s fun i => (p i).weight := by
  obtain ⟨R,hr,ht⟩ := h.coef
  exact ⟨_,hr,ht.mono fun _ hi => hi.small⟩

theorem Size.edges (h : Size s p a) : ∀ᶠ i in s.l,1≤(p i).l ∧ (p i).l≤(p i).t := by
  obtain ⟨_,_,ht⟩ := h.coef
  exact ht.mono fun _ hi => ⟨hi.lo,hi.hi⟩

theorem Size.join (hp : Size s p a) (hq : Size s q b) :
    Size s (fun i => (p i).join (q i)) (a+b) := by
  obtain ⟨R,hr,ht⟩ := hp.coef
  obtain ⟨S,hs,hu⟩ := hq.coef
  have h₁ := hp.right.mul hq.right
  have hc := h₁.floor ((hp.edges.and hq.edges).mono fun _ h =>
    one_le_mul_of_one_le_of_one_le (h.1.1.trans h.1.2) (h.2.1.trans h.2.2))
  refine ⟨hp.left.mul hq.left,h₁,_,(hc.tau_rate.rate.mul (hr.mul hs)).adjust (by norm_num),?_⟩
  filter_upwards [ht,hu] with i ht hu using ht.join hu

theorem Size.adjust (h : Size s p a) (he : a=b) : Size s p b := he ▸ h
end
end Packet
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChartFields
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
namespace Packet
open Mellin
variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {a b d u : ℝ} {σ : Bool} {p q : ι → Packet}
variable {G H : ι → (ℕ → ℂ) → ℂ}

theorem exchange (h : Power s c G)
    (he : ∀ᶠ i in s.l, ∀ g, G i g=H i g) : Power s c H := by
  refine Economy.weak h ?_
  filter_upwards [he] with i hi B hh F a hf ha
  rw [←hi];exact hh F a hf ha

def Fits (s : Scale ι) (p q : ι → Packet) :=
  ∀ᶠ i in s.l,4*s.X i≤(p i).l*(q i).l ∧ (p i).t*(q i).t≤160*s.X i

theorem Fits.swap (h : Fits s p q) : Fits s q p := by
  filter_upwards [h] with i hi
  rwa [mul_comm (q i).l,mul_comm (q i).t]

def domain (p q : Packet) := port p.l p.t q.l q.t

theorem Sized (hp : Size s p (1-b)) (hq : Size s q b)
    (hb : 0≤b) (he : b≤1/2) (hσ : σ=true → 0<b) (hl : Fits s p q) :
    Shape s (fun i => domain (p i) (q i)) σ b := by
  have hm := (hp.left.grow (by linarith)).eventually_ge_atTop 12
  have ht := hp.left.div (s.fixed (by norm_num : (0:ℝ)<3))
  have hn : ∀ᶠ i in s.l,σ=true → 3≤(q i).l := by
    by_cases hh : σ=true
    · exact ((hq.left.grow (hσ hh)).eventually_ge_atTop 3).mono fun _ hi _ => hi
    · exact Eventually.of_forall fun _ he => (hh he).elim
  refine ⟨?_,hp.right.floor (hp.edges.mono fun _ hi => hi.1.trans hi.2),
    hq.left.ceil (hq.edges.mono fun _ hi => hi.1),
    hq.right.floor (hq.edges.mono fun _ hi => hi.1.trans hi.2),?_⟩
  · have hc := (ht.adjust (sub_zero _)).floor (hm.mono fun _ hi => by linarith)
    exact hc.equiv (Eventually.of_forall fun i => (Nat.mul_div_cancel_left _ (by decide : 0<2)).symm)
  filter_upwards [hm,hn,hl,hp.edges,hq.edges,s.rate.pos] with i hm hn hl h₁ h₂ hx
  exact Room.fit ⟨hx,hm,h₂.1,hn,h₁.2,h₂.2,hl.1,hl.2⟩

theorem double_test (hp : Size s p (1-b)) (hq : Size s q b)
    (hb : 1/3≤b) (he : b≤1/2) (hl : Fits s p q) (hc : Live s c σ d u)
    (ht : Tests s c (fun i => domain (p i) (q i)) σ) :
    Power s c fun i => pair (p i) (q i) := by
  have hs := Sized hp hq (by linarith) he (σ:=σ) (fun _ => by linarith) hl
  apply exchange (hc.double hs ht hp.cheap hq.cheap)
  obtain ⟨_,_,ht⟩ := hp.coef
  obtain ⟨_,_,hu⟩ := hq.coef
  filter_upwards [ht,hu,(hp.left.grow (by linarith)).eventually_ge_atTop 12]
    with i ht hu hx g
  apply Eq.symm
  apply to_field
  · exact fun n hn => port_left hx (ht.rang _ hn).1 (ht.rang _ hn).2
  exact fun n hn => port_right (hu.rang _ hn).1 (hu.rang _ hn).2

theorem full (hp : Size s p (1-b)) (hq : Size s q b)
    (hb : 1/3≤b) (he : b≤1/2) (hl : Fits s p q) (hc : Live s c σ d u)
    (hg : Gap s c σ d) : Power s c fun i => pair (p i) (q i) :=
  double_test hp hq hb he hl hc
    (hc.test (Sized hp hq (by linarith) he (fun _ => by linarith) hl) hb he hg)

theorem either (hp : Size s p a) (hq : Size s q b)
    (ha : 1/3≤a) (hb : 1/3≤b) (he : a+b=1) (hl : Fits s p q)
    (hc : Live s c σ d u) (hg : Gap s c σ d) : Power s c fun i => pair (p i) (q i) := by
  rcases le_or_gt b (1/2) with ht|ht
  · exact full (hp.adjust (by linarith)) hq hb ht hl hc hg
  apply exchange (full (hq.adjust (by linarith)) hp ha (by linarith) hl.swap hc hg)
  exact Eventually.of_forall fun _ => swap _ _
end Packet
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChartThree
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
namespace Packet
open Mellin StepWindowExactEndpoints
variable {p q r : Packet} {g : ℕ → ℂ} {l t : Face}

def primes (l t : Face) (j : Fin 3) : Packet :=
  ⟨primeIco (l j) (t j),fun _ => 1,l j,t j⟩

theorem primes_valid {X D : ℕ} (h : Narrow X D l t) (j : Fin 3) :
    (primes l t j).Valid 1 :=
  ⟨h.low' j,(h.valid j).1,fun _ hn =>
    ⟨(mem_filter.mp hn).2.2.1,(mem_filter.mp hn).2.2.2.le⟩,
    zero_le_one,fun _ _ => norm_one.le⟩

theorem triple_eq (p q r : Packet) (g : ℕ → ℂ) :
    pair p (join q r) g = ∑ i∈p.A,∑ j∈q.A,∑ k∈r.A,
      p.w i*(q.w j*r.w k)*g (i*(j*k)) := by
  unfold pair
  simp only [read_join,pair_eq]
  unfold read
  simp only [mul_sum,mul_assoc]

theorem triple_rot (p q r : Packet) (g : ℕ → ℂ) :
    pair p (join q r) g = pair q (join p r) g := by
  rw [triple_eq,triple_eq,sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm,mul_left_comm (G:=ℕ)]

theorem triple_last (p q r : Packet) (g : ℕ → ℂ) :
    pair p (join q r) g = pair r (join p q) g := by
  rw [triple_rot r p]
  simp only [pair,read_join]
  congr 1
  funext x
  exact swap q r (fun n => g (x*n))

theorem cubes (l t : Face) (g : ℕ → ℂ) :
    series (Prime.block l t) Prime.item (fun _ => 1) g =
      pair (primes l t 0) (join (primes l t 1) (primes l t 2)) g := by
  rw [triple_eq,←sum_product',←sum_product']
  refine sum_bij' (fun i _ => ((i 0,i 1),i 2)) (fun x _ => ![x.1.1,x.1.2,x.2])
    ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have h := Fintype.mem_piFinset.mp hi
    exact mem_product.mpr ⟨mem_product.mpr ⟨h 0,h 1⟩,h 2⟩
  · intro x hx
    obtain ⟨h,h₃⟩ := mem_product.mp hx
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    apply Fintype.mem_piFinset.mpr
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
  · intro i hi
    funext j;fin_cases j <;> rfl
  · exact fun _ _ => rfl
  · intro i hi
    simp [primes,Prime.item,Fin.prod_univ_three,mul_assoc]
end Packet
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChartTriangle
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
namespace Packet
open Mellin
variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {a b d u : ℝ} {σ : Bool} {p q : ι → Packet}
variable {r : ι → Packet} {e : ℝ}

def Close (s : Scale ι) (p q r : ι → Packet) :=
  Fits s p (fun i => join (q i) (r i))

theorem Close.second (h : Close s p q r) : Close s q p r := by
  filter_upwards [h] with i hi
  simp only [join] at *
  rw [mul_left_comm (q i).l,mul_left_comm (q i).t]
  exact hi

theorem Close.last (h : Close s p q r) : Close s r p q := by
  filter_upwards [h] with i hi
  simp only [join] at *
  rw [mul_comm (r i).l,mul_comm (r i).t,mul_assoc (p i).l,mul_assoc (p i).t]
  exact hi

theorem Close.total (h : Close s p q r) (hs : s.Ultra) (hp : Size s p a)
    (hq : Size s q b) (hr : Size s r e) : a+(b+e)=1 := by
  have ht := (hp.join (hq.join hr))
  refine le_antisymm (hs.order ht.right (s.rate.smul (show (0:ℝ)<160 by norm_num)) ?_)
    (hs.order (s.rate.smul (show (0:ℝ)<4 by norm_num)) ht.left ?_)
  · exact h.mono fun _ hi => hi.2
  · exact h.mono fun _ hi => hi.1

theorem triangle (hp : Size s p a) (hq : Size s q b) (hr : Size s r e)
    (ha : 1/10≤a) (hb : 3/10≤b) (he : 3/10≤e) (hl : Close s p q r)
    (hs : s.Ultra) (hc : Live s c true d u) (hg : Gap s c true d) :
    Power s c fun i => pair (p i) (join (q i) (r i)) := by
  have ht := hl.total hs hp hq hr
  rcases le_or_gt (1/3) a with h|h
  · exact either hp (hq.join hr) h (by linarith) ht hl hc hg
  rcases le_or_gt (1/3) b with h'|h'
  · apply exchange (either hq (hp.join hr) h' (by linarith) (by linarith) hl.second hc hg)
    exact Eventually.of_forall fun _ g => (triple_rot _ _ _ g).symm
  apply exchange (either hr (hp.join hq) (by linarith) (by linarith) (by linarith)
    hl.last hc hg)
  exact Eventually.of_forall fun _ g => (triple_last _ _ _ g).symm
end Packet
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChartCubes
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}
variable {W : ι → ℕ → ℝ} {P : ι → Pick} {v : ι → Weight} {j : ℕ} {σ : Bool}
variable {α : Type*} {U : ι → Finset α} {n : ι → α → ℕ} {f : ι → α → ℂ}
  {M : ι → ℝ}
variable {J N : ι → ℕ} {Q : ι → ℝ}
variable {l t : ι → Face} {c : ι → Chart} {r : Scale ι}
open Chart Chart.Packet

def Pending (s : Scale ι) (X Z D : ι → ℕ) (W : ι → ℕ → ℝ) (σ : Bool) :=
  ∀ (P : ι → Pick), Allowed s X Z D P W →
    ∀ (J N : ι → ℕ) (d : ℝ), Count s N (1/3) →
      (∀ᶠ i in s.l,J i∈bins (D i)) → Count s (fun i => 2^(J i)) d →
      1/3≤d → d≤d0 →
      ∀ {r : Scale ι},r.l=s.l → (∀ i,r.X i=loc (X i)) →
      let c := fun i => chart (X i) (D i) (P i) (W i) σ (J i) (N i) (s.X i ^ (-peak d))
      Live r c σ d (peak d) → Gap r c σ d

theorem prime_sizes (hs : s.Ultra) (h : ScaleData s X H Z D)
    (ht : ∀ᶠ i in s.l,Narrow (X i) (D i) (l i) (t i))
    (hr : r.l=s.l) (hx : ∀ i,r.X i=loc (X i)) (j : Fin 3) :
    ∃ b : ℝ,(if j=0 then (1/10:ℝ) else 3/10)≤b ∧
      Size r (fun i => primes (l i) (t i) j) b := by
  let e := if j=0 then d0/4 else 2/3*d0
  have hd : Count s (fun i => entry (base (D i)).stop (pivot (D i)) j) e := by
    by_cases hj : j=0
    · simp only [e,entry,hj,ite_true];exact h.lower
    · simp only [e,entry,hj,ite_false];exact h.middle
  obtain ⟨b,hb,_,hl⟩ := hs.between (v:=fun i => l i j) hd.rate
    (h.n.rate.smul (show (0:ℝ)<3 by norm_num))
    (ht.mono fun i hi => (hi.floor j).2) (ht.mono fun i hi => hi.front j)
  have hu : Rate s (fun i => t i j) b :=
    hl.squeeze (hl.smul ratio_pos) (ht.mono fun _ hi => (hi.valid j).1)
      (ht.mono fun _ hi => (hi.valid j).2)
  have hv : r=⟨s.l,fun i => loc (X i),h.loc_rate.grow zero_lt_one⟩ := by
    cases r
    simp only [Scale.mk.injEq]
    exact ⟨hr,funext hx⟩
  subst r
  refine ⟨b,?_,hl.change h.loc_rate,hu.change h.loc_rate,_,
    s.fixed (show (0:ℝ)<1 by norm_num) |>.change h.loc_rate,?_⟩
  · refine le_trans ?_ hb
    unfold e
    split <;> norm_num [d0]
  exact ht.mono fun _ hi => primes_valid hi j

theorem Pending.cubes (h : ScaleData s X H Z D) (hs : s.Ultra)
    (hg : Pending s X Z D W true) : Cubes s X Z D W := by
  intro P l t ha ht
  apply chart_short h ha
  intro J N d hn hj hd h₁ h₂ r hr hx c hc
  have hgap : Gap r c true d := hg P ha J N d hn hj hd h₁ h₂ hr hx hc
  have hu : r.Ultra := by unfold Scale.Ultra;rw [hr]; exact hs
  let p := fun j i => primes (l i) (t i) j
  have hl : Close r (p 0) (p 1) (p 2) := by
    unfold Close Fits
    rw [hr]
    filter_upwards [ht] with i hi
    have h₁ := hi.low
    have h₂ := hi.high
    simp only [hx,loc,p,Packet.primes,Packet.join,Fin.prod_univ_three,mul_assoc] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂,Nat.cast_nonneg (α:=ℝ) (X i)]
  obtain ⟨a,ha,hp⟩ := prime_sizes hs h ht hr hx 0
  obtain ⟨b,hb,hq⟩ := prime_sizes hs h ht hr hx 1
  obtain ⟨e,he,hm⟩ := prime_sizes hs h ht hr hx 2
  apply exchange (triangle hp hq hm (by simpa using ha) (by simpa using hb) (by simpa using he)
    hl hu hc hgap)
  exact Eventually.of_forall fun _ g => (Packet.cubes _ _ g).symm
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CutForm
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
namespace Cut
open Mellin Real
variable {c : Chart} {d : Rect.Domain} {m n j k W Y l t : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w z g : ℕ → ℂ} {L B R : ℝ} {σ : Bool}

def segment (d : Rect.Domain) (j k : ℕ) : Rect.Domain :=
  let h := max d.H (min d.M j)
  ⟨h,max h (min d.M k),d.L,d.U⟩

theorem segment_sub (hd : d.H≤d.M) (j k : ℕ) :
    d.H≤(segment d j k).H ∧ (segment d j k).H≤(segment d j k).M ∧
      (segment d j k).M≤d.M := by
  simp only [segment]
  omega

theorem mem_segment (hd : d.H≤d.M) (j k m : ℕ) :
    m∈(segment d j k).rows ↔ m∈d.rows ∧ m∈Ioc j k := by
  simp only [segment,Rect.Domain.rows,mem_Ioc]
  omega

theorem field_segment (hd : d.H≤d.M) (j k : ℕ) (z w g : ℕ → ℂ) :
    field (segment d j k) z w g =
      ∑ m∈d.rows,if m∈Ioc j k then ∑ n∈d.cols,z m*w n*g (m*n) else 0 := by
  rw [←sum_filter]
  have ht : (segment d j k).rows=d.rows.filter fun m => m∈Ioc j k := by
    ext m
    rw [mem_filter,mem_segment hd]
  unfold field
  rw [ht]
  rfl

theorem fit_segment (hd : Rect.Fit d σ L) (j k : ℕ) : Rect.Fit (segment d j k) σ L := by
  obtain ⟨hl,hm,ht⟩ := segment_sub hd.range j k
  refine ⟨hd.base,hd.pos,hd.deep,hd.low.trans (Nat.cast_le.mpr
    (Nat.mul_le_mul_right _ (Nat.div_le_div_right hl))),?_,hm⟩
  by_cases h : (segment d j k).M*(segment d j k).U=0
  · rw [h];simp [pi_pos]
  have hp := hd.base
  have hv : 0<(segment d j k).M*(segment d j k).U := Nat.pos_of_ne_zero h
  refine lt_of_le_of_lt (log_le_log (by positivity) ?_) hd.high
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ ht))) hp.le

open Mellin Real
variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {b d u : ℝ} {σ : Bool} {z w : ι → ℕ → ℂ} {G : ι → (ℕ → ℂ) → ℂ}
  {i j k W Y l t : ι → ℕ}

theorem segment_shape (h : Shape s D σ b) (j k : ι → ℕ) :
    Shape s (fun i => segment (D i) (j i) (k i)) σ b := by
  refine ⟨h.left.rate.squeeze h.right.rate ?_ ?_,h.left.rate.squeeze h.right.rate ?_ ?_,
    h.lo,h.hi,h.fit.mono fun i hi => fit_segment hi _ _⟩
  all_goals
    filter_upwards [h.fit] with i hi
    obtain ⟨h₁,h₂,h₃⟩ := segment_sub hi.range (j i) (k i)
    apply Nat.cast_le.mpr
    omega
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CutLog
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
namespace Cut
open Mellin Real
variable {c : Chart} {d : Rect.Domain} {m n j k W Y l t : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w z g : ℕ → ℂ} {L B R : ℝ} {σ : Bool}

def logrow (n : ℕ) := (log n:ℂ)
def inc (n : ℕ) := log (↑(n+1:ℕ))-log n

theorem inc_nonneg (n : ℕ) : 0≤ inc n := by
  by_cases h : n=0
  · simp [inc,h]
  exact sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
    (Nat.cast_le.mpr (Nat.le_succ _)))

theorem inc_total (n : ℕ) : ∑ j∈range n,inc j=log n := by
  have h := sum_range_sub (fun j : ℕ => log (j:ℝ)) n
  simpa only [inc,Nat.cast_zero,log_zero,sub_zero] using h

theorem log_sum (hd : d.H≤d.M) (w g : ℕ → ℂ) :
    field d logrow w g = ∑ j∈range d.M,(inc j:ℂ)*field (segment d j d.M) (fun _ => 1) w g := by
  simp_rw [field_segment hd,mul_sum]
  rw [sum_comm (s:=range d.M)]
  apply sum_congr rfl
  intro m hm
  have hu := (mem_Ioc.mp hm).2
  have hg : (range d.M).filter (fun j => m∈Ioc j d.M)=range m := by
    ext; simp only [mem_filter,mem_Ioc,mem_range];omega
  simp only [mul_ite,mul_zero,←sum_filter,hg,one_mul,mul_sum,logrow,mul_assoc]
  rw [sum_comm (s:=range m)]
  simp only [←sum_mul,←Complex.ofReal_sum,inc_total]

theorem log_has (hd : d.H≤d.M)
    (h : ∀ j∈range (d.M+1), c.Has B (field (segment d j d.M) (fun _ => 1) w)) :
    c.Has (log d.M*B) (field d logrow w) := by
  intro F a hf ha
  rw [log_sum hd,←inc_total,sum_mul]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun j hj => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inc_nonneg j)]
  exact mul_le_mul_of_nonneg_left
    (h j (mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self _))) F a hf ha)
    (inc_nonneg _)

theorem has_mono {G : (ℕ → ℂ) → ℂ} (h : c.Has L G) (hle : L≤R) : c.Has R G :=
  fun _ _ hb ha => (h _ _ hb ha).trans hle

open Mellin Real
variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {b d u : ℝ} {σ : Bool} {z w : ι → ℕ → ℂ} {G : ι → (ℕ → ℂ) → ℂ}
  {i j k W Y l t : ι → ℕ}

def Strip (s : Scale ι) (c : ι → Chart) (D : ι → Rect.Domain) (z : ι → ℕ → ℂ) :=
  ∀ (j k : ι → ℕ) (w : ι → ℕ → ℂ),Cheap s w →
    Power s c fun i => field (segment (D i) (j i) (k i)) (z i) (w i)

theorem strip_one (hd : Shape s D false b) (hc : Live s c false d u)
    (hb : 0≤b) (he : b<1/2) : Strip s c D (fun _ _ => 1) :=
  fun j k _ hw => hc.single (segment_shape hd j k) hb he hw

theorem strip_log (hd : Shape s D false b) (hc : Live s c false d u)
    (hb : 0≤b) (he : b<1/2) : Strip s c D (fun _ => logrow) := by
  intro j k w hw
  let A := fun i => segment (D i) (j i) (k i)
  have ht : Shape s A false b := segment_shape hd _ _
  let f := fun i n => field (segment (A i) n (A i).M) (fun _ => 1) (w i)
  have hh : Economy s (fun i B => ∀ n∈range ((A i).M+1),(c i).Has B (f i n)) :=
    Economy.every (q:=fun i n B => (c i).Has B (f i n))
      (Eventually.of_forall fun _ => by simp)
      (fun _ _ _ _ h hk => has_mono hk h) (fun n _ => strip_one ht hc hb he n _ _ hw)
  obtain ⟨a,B,ha,hB,hh⟩ := hh
  have hl := ht.right.rate.log_base ((ht.right.rate.grow (by linarith)).eventually_ge_atTop 2)
  refine ⟨_,_,by simpa using ha,hl.mul hB,?_⟩
  exact (ht.fit.and hh).mono fun i hi => log_has hi.1.range hi.2
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CutSwap
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
namespace Cut
open Mellin Real
variable {c : Chart} {d : Rect.Domain} {m n j k W Y l t : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w z g : ℕ → ℂ} {L B R : ℝ} {σ : Bool}

def flip (d : Rect.Domain) : Rect.Domain := ⟨d.L-1,d.U,d.H+1,d.M⟩

structure Wide (d : Rect.Domain) (Y : ℝ) : Prop extends Rect.Fit d false Y where
  nonempty : d.L≤d.U
  room : 3*Y≤((d.H*d.L:ℕ):ℝ)

theorem flip_fit (hd : Wide d L) (hl : 6≤d.L) : Rect.Fit (flip d) false L := by
  refine ⟨hd.base,Nat.succ_pos _,fun he => by contradiction,?_,?_,?_⟩
  · have hh : d.H*d.L ≤ 3*((d.L-1)/2*(d.H+1)) := by
      rw [mul_comm d.H,←mul_assoc]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h' : ((d.H*d.L:ℕ):ℝ) ≤ 3*↑((d.L-1)/2*(d.H+1)) := by exact_mod_cast hh
    simp only [flip]
    linarith only [hd.room,h']
  · simpa only [flip,mul_comm d.U d.M] using hd.high
  · exact (Nat.sub_le _ _).trans hd.nonempty

def mask (z : ℕ → ℂ) (j k m : ℕ) := if m∈Ioc j k then z m else 0

theorem swapped (hd : d.H≤d.M) (hl : 0<d.L) (j k : ℕ) (z w g : ℕ → ℂ) :
    field (flip d) w (mask z j k) g = field (segment d j k) z w g := by
  have h₁ : (flip d).rows=d.cols := by
    ext; simp only [Rect.Domain.rows,Rect.Domain.cols,flip,mem_Icc,mem_Ioc];omega
  have h₂ : (flip d).cols=d.rows := by
    ext; simp only [Rect.Domain.rows,Rect.Domain.cols,flip,mem_Icc,mem_Ioc];omega
  rw [field_segment hd]
  unfold field
  rw [h₁,h₂,sum_comm]
  apply sum_congr rfl
  intro m hm
  by_cases h : m∈Ioc j k
  · rw [ite_eq_left h]
    exact sum_congr rfl fun n _ => by simp only [mask,h,ite_true,mul_comm n m,mul_comm (w n) (z m)]
  simp [mask,h]

open Mellin Real
variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {b d u : ℝ} {σ : Bool} {z w : ι → ℕ → ℂ} {G : ι → (ℕ → ℂ) → ℂ}
  {i j k W Y l t : ι → ℕ}

theorem flip_shape (h : Shape s D false b) (hw : ∀ᶠ i in s.l,Wide (D i) (s.X i))
    (hb : 0<b) (he : b<1) :
    Shape s (fun i => flip (D i)) false (1-b) := by
  have hh : Count s (fun i => (D i).H+1) (1-b) := by
    apply h.left.rate.squeeze ((h.right.add (s.c 1)).adjust (max_eq_left (by linarith))).rate
    · exact Eventually.of_forall fun i => Nat.cast_le.mpr ((Nat.div_le_self _ _).trans (Nat.le_succ _))
    exact h.fit.mono fun i hi => Nat.cast_le.mpr (Nat.succ_le_succ hi.range)
  have hl : ∀ᶠ i in s.l,6≤(D i).L :=
    ((h.lo.rate.grow hb).eventually_ge_atTop 6).mono fun _ hi => by exact_mod_cast hi
  refine ⟨?_,h.hi.adjust (by ring),hh,h.right,(hw.and hl).mono fun i hi => flip_fit hi.1 hi.2⟩
  refine (((h.lo.rate.smul (show (0:ℝ)<1/3 by norm_num)).squeeze h.lo.rate ?_ ?_).cast).adjust
    (show b=1-(1-b) by ring)
  · filter_upwards [hl] with i hi
    simp only [flip]
    have hf : ((D i).L:ℝ)≤3*↑(((D i).L-1)/2) := by
      exact_mod_cast (show (D i).L≤3*(((D i).L-1)/2) by omega)
    linarith
  · exact Eventually.of_forall fun i => Nat.cast_le.mpr (by simp only [flip];omega)

theorem strip_double (h : Shape s D false b) (hw : ∀ᶠ i in s.l,Wide (D i) (s.X i))
    (hc : Live s c false d u) (hg : Gap s c false d)
    (hb : 1/3≤b) (he : b≤2/3) (hz : Cheap s z) :
    Strip s c D z := by
  intro j k w hv
  rcases le_or_gt b (1/2) with hi|hi
  · have ht := segment_shape h j k
    exact hc.double ht (hc.test ht hb hi hg) hz hv
  have ht := flip_shape h hw (by linarith) (by linarith)
  have hm : Cheap s fun i => mask (z i) (j i) (k i) := by
    obtain ⟨R,hr,hz⟩ := hz
    refine ⟨_,hr,?_⟩
    filter_upwards [hr.pos,hz] with i hr hz m
    unfold mask
    split
    · exact hz m
    · simpa using hr.le
  apply Packet.exchange (hc.double ht (hc.test ht (by linarith) (by linarith) hg) hv hm)
  exact h.fit.mono fun i hi g => swapped hi.range hi.pos _ _ _ _ _
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

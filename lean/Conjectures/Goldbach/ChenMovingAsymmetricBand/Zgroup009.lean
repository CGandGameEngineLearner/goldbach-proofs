import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup008

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselSum
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}

variable {β : Type*} {f : Lift → ℤ} {U V : Finset Lift} {tag : Lift → β}

theorem mem_steps : z∈steps U tag f ↔
    z.1∈U ∧ z.2∈U ∧ tag z.1=tag z.2 ∧ f z.1=f z.2 ∧ cross z≠0 := by
  simp only [steps,same,mem_filter,mem_pairs,Prod.mk.injEq,and_assoc]

theorem steps_sub (hv : V⊆U) : steps V tag f ⊆ steps U tag f := by
  intro z hz
  obtain ⟨ha,hb,hc⟩ := mem_steps.mp hz
  exact mem_steps.mpr ⟨hv ha,hv hb,hc⟩

def price (H J M D Y : ℕ) := D^2*firstCost H J M D Y

theorem factor (hk : k≠0) (hK : k.natAbs≤M) (hD : Mat.tauBound M D)
    (hu : ∀ p∈U,Data k p ∧ 0<f p ∧ f p∣p.s ∧ |f p|≤(H:ℤ))
    (hm : ∀ p∈U,p.size.natAbs≤M)
    (hv : ∀ z∈steps U tag f,(cross (flow f z)).natAbs≤M)
    (hn : ∀ p∈U,∀ q∈U,tag p=tag q → |k*(p.size-q.size)|<p.a*q.a)
    (hj : ∀ p∈U,|p.c|≤(J:ℤ)*p.a)
    (hb : ( (steps U tag f).image (flow f)).card ≤Y) :
    (pairs U tag).card ≤ price H J U.card D Y := by
  have he (p) (hp : p∈U) : part (f p) p ∈ k.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨part_dvd (hu _ hp).1 (hu _ hp).2.2.1,(Int.natAbs_pos.mpr
      (abs_pos.mp (abs_pos.mpr hk))).ne'⟩
  apply le_trans (pair_cost U tag (fun p => part (f p) p) _ he ?_)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hD _ hK) _))
  intro g _
  let V := U.filter (fun p => part (f p) p=g)
  have hs : V⊆U := filter_subset .. 
  refine le_trans (one (g:=g) hk hD (fun p hp => hu _ (hs hp))
    (fun _ hp => (mem_filter.mp hp).2) (fun p hp => hm _ (hs hp))
    (fun z hz => hv z (steps_sub hs hz)) (fun p hp q hq => hn _ (hs hp) _ (hs hq))
    (fun p hp => hj _ (hs hp)) (Y:=Y) ?_) ?_
  · intro Z hz
    exact (card_le_card (image_mono _ (hz.trans (steps_sub hs)))).trans hb
  · unfold firstCost
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card hs)) le_rfl)

end Chisel

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselMetric
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

noncomputable section

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}
variable {a b u v x y : ℝ} {U : Finset Lift} {V : Finset (Lift × Lift)}

def fst (p : Lift) : ℝ := ((p.n^2*p.t*p.s:ℤ):ℝ)
def snd (p : Lift) : ℝ := ((p.v^2*p.t*p.s:ℤ):ℝ)
def mid (p : Lift) : ℝ := p.size
def θ (p : Lift) : ℝ := (p.c:ℝ)/p.a
def φ (p : Lift) : ℝ := (p.d:ℝ)/p.b

structure Next (a b : ℝ) (p q : Lift) : Prop where
  one : |fst p-fst q|≤a
  two : |snd p-snd q|≤a
  mid : |Chisel.mid p-Chisel.mid q|≤a
  start : |θ p-θ q|≤b
  last : |φ p-φ q|≤b

theorem Next.turn (h : Next a b p q) : Next a b (rev p) (rev q) := by
  have ha (p) : fst (rev p)=snd p := by unfold fst snd rev;push_cast;ring
  have hb (p) : snd (rev p)=fst p := by unfold fst snd rev;push_cast;ring
  have hc (p) : Chisel.mid (rev p)=Chisel.mid p := by
    change ((p.b*p.a:ℤ):ℝ)=((p.a*p.b:ℤ):ℝ)
    rw [mul_comm]
  exact ⟨by rw [ha,ha];exact h.two,by rw [hb,hb];exact h.one,
    by rw [hc,hc];exact h.mid,h.last,h.start⟩

abbrev Cell := ℤ × ℤ × ℤ × ℤ × ℤ

def place (a b : ℝ) (p : Lift) : Cell :=
  (⌊fst p/a⌋,⌊snd p/a⌋,⌊mid p/a⌋,⌊θ p/b⌋,⌊φ p/b⌋)

theorem ties (ha : 0<a) (h : ⌊x/a⌋=⌊y/a⌋) : |x-y|≤a := by
  have h₁ := (le_div_iff₀ ha).mp (Int.floor_le (x/a))
  have h₂ := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x/a))
  have h₃ := (le_div_iff₀ ha).mp (Int.floor_le (y/a))
  have h₄ := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (y/a))
  rw [h] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

theorem next_place (ha : 0<a) (hb : 0<b) (h : place a b p=place a b q) : Next a b p q := by
  simp only [place,Prod.mk.injEq] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨ties ha h₁,ties ha h₂,ties ha h₃,ties hb h₄,ties hb h₅⟩

theorem close (ha : 0<a) (h : |x-y|≤a) : ⌊y/a⌋-⌊x/a⌋ ∈ cube 2 := by
  have hh : |x/a-y/a|≤1 := by
    rw [←sub_div,abs_div,abs_of_pos ha,div_le_iff₀ ha,one_mul]
    exact h
  rw [mem_cube]
  apply (Int.cast_le (R:=ℝ)).mp
  rw [Int.cast_abs,Int.cast_sub,Int.cast_natCast]
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh, Int.floor_le (x/a), Int.lt_floor_add_one (x/a),
    Int.floor_le (y/a), Int.lt_floor_add_one (y/a)]

def ends (V : Finset (Lift × Lift)) := V.image Prod.fst ∪ V.image Prod.snd

theorem ends_all {P : Lift → Prop} (h : ∀ z∈V, P z.1 ∧ P z.2) (hp : p∈ends V) : P p := by
  rcases mem_union.mp hp with h₁|h₂
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h₁
    exact (h z hz).1
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h₂
    exact (h z hz).2

theorem nearby (ha : 0<a) (hb : 0<b) (h : ∀ z∈V,Next a b z.1 z.2) :
    V.card≤(pairs (ends V) (place a b)).card * 3125 := by
  let H := cube 2 ×ˢ (cube 2 ×ˢ (cube 2 ×ˢ (cube 2 ×ˢ cube 2)))
  have hh (z) (hz : z∈V) : place a b z.2-place a b z.1∈H := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h _ hz
    exact mem_product.mpr ⟨close ha h₁,mem_product.mpr ⟨close ha h₂,
      mem_product.mpr ⟨close ha h₃,mem_product.mpr ⟨close hb h₄,close hb h₅⟩⟩⟩⟩
  exact (ChenMoving.Box.nearby (ends V) _ _ V (fun z hz =>
    ⟨mem_union_left _ (mem_image_of_mem _ hz),mem_union_right _ (mem_image_of_mem _ hz)⟩)
    hh).trans_eq (by simp [H,card_cube])

end
end Chisel

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselCoord
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

noncomputable section

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}
variable {a b u v x y : ℝ} {U : Finset Lift} {V : Finset (Lift × Lift)}

theorem phase (hp : Data k p) : φ p=θ p+(k:ℝ)/mid p := by
  have ha : (p.a:ℝ)≠0 := by exact_mod_cast hp.pa.ne'
  have hb : (p.b:ℝ)≠0 := by exact_mod_cast hp.pb.ne'
  have he : (p.a:ℝ)*p.d-p.b*p.c=k := by exact_mod_cast hp.det
  rw [φ,θ,mid,size,Int.cast_mul]
  field_simp
  linarith

theorem wedge (hp : Data k p) (hq : Data k q) :
    |θ p-θ q|=|(cross (p,q):ℝ)|/((p.a:ℝ)*q.a) := by
  have ha : 0<(p.a:ℝ) := by exact_mod_cast hp.pa
  have hb : 0<(q.a:ℝ) := by exact_mod_cast hq.pa
  rw [θ,θ,div_sub_div _ _ ha.ne' hb.ne',abs_div,abs_of_pos (mul_pos ha hb),abs_sub_comm]
  simp only [cross,Int.cast_sub,Int.cast_mul]
  ring_nf

theorem shift (p : Lift) (hh : h∣p.s) (j : ℤ) :
    (h:ℝ)*fst (peel p h j)=fst p ∧ (h:ℝ)*snd (peel p h j)=snd p ∧
    (h:ℝ)*mid (peel p h j)=mid p := by
  have he : (h:ℝ)*((p.s/h:ℤ):ℝ)=p.s := by exact_mod_cast Int.mul_ediv_cancel' hh
  unfold fst snd mid size Lift.a Lift.b peel
  push_cast
  exact ⟨by linear_combination (p.n:ℝ)^2*p.t*he,
    by linear_combination (p.v:ℝ)^2*p.t*he,
    by linear_combination (p.n:ℝ)*p.t*p.v*he⟩

theorem shiftθ (hp : Data k p) (h j : ℤ) : θ (peel p h j)=(h:ℝ)*θ p-j := by
  have ha : (p.a:ℝ)≠0 := by exact_mod_cast hp.pa.ne'
  change ((h*p.c-p.a*j:ℤ):ℝ)/p.a=_
  rw [θ]
  push_cast
  field_simp

theorem shiftφ (hp : Data k p) (hh : h∣p.s) (j : ℤ) : φ (peel p h j)=(h:ℝ)*φ p-j := by
  let q := peel p h j
  have ha : 0<(p.b:ℝ) := by exact_mod_cast hp.pb
  have he : (h:ℝ)*q.b=(p.b:ℝ) := by exact_mod_cast peel_b hh j
  have hb : (q.b:ℝ)≠0 := right_ne_zero_of_mul (he.trans_ne ha.ne')
  change ((p.d-q.b*j:ℤ):ℝ)/q.b=_
  rw [φ]
  push_cast
  field_simp
  linear_combination -(p.d:ℝ)*he

theorem reset (hp : Data k p) (h : ℤ) : |θ (peel p h (mark h p))|≤1 := by
  have ha : 0<(p.a:ℝ) := by exact_mod_cast hp.pa
  have hc : (peel p h (mark h p)).c=h*p.c % p.a := (Int.emod_def ..).symm
  rw [θ,hc,abs_div,show (peel p h (mark h p)).a=p.a from rfl,abs_of_pos ha,
    div_le_iff₀ ha,one_mul,←Int.cast_abs,Int.cast_le,
    abs_of_nonneg (Int.emod_nonneg _ hp.pa.ne')]
  exact (Int.emod_lt_of_pos _ hp.pa).le

end
end Chisel

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselShrink
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

noncomputable section

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}
variable {a b u v x y : ℝ} {U : Finset Lift} {V : Finset (Lift × Lift)}

theorem narrow (hh : 0<u) (h₁ : u≤(h:ℝ))
    {x' y' : ℝ} (hx : (h:ℝ)*x'=x) (hy : (h:ℝ)*y'=y)
    (hxy : |x-y|≤a) : |x'-y'|≤a/u := by
  rw [le_div_iff₀ hh,mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
  rw [←abs_of_pos (hh.trans_le h₁),←abs_mul,mul_sub,hx,hy]
  exact hxy

theorem grow (hh : 0<h) (h₂ : (h:ℝ)≤v)
    {x' y' : ℝ} (hx : x'=(h:ℝ)*x-j) (hy : y'=(h:ℝ)*y-j)
    (hxy : |x-y|≤b) : |x'-y'|≤v*b := by
  rw [hx,hy,sub_sub_sub_cancel_right,←mul_sub,abs_mul,
    abs_of_pos (by exact_mod_cast hh : 0<(h:ℝ))]
  exact mul_le_mul h₂ hxy (abs_nonneg _) ((by exact_mod_cast hh.le : 0≤(h:ℝ)).trans h₂)

theorem shrink (hp : Data k p) (hq : Data k q) (hh : 0<u)
    (h₁ : u≤(h:ℝ)) (h₂ : (h:ℝ)≤v) (hl : h∣p.s) (hr : h∣q.s)
    (hn : Next a b p q) (j : ℤ) : Next (a/u) (v*b) (peel p h j) (peel q h j) := by
  obtain ⟨hl₁,hl₂,hl₃⟩ := shift _ hl j
  obtain ⟨hr₁,hr₂,hr₃⟩ := shift _ hr j
  have h₀ : 0<h := by exact_mod_cast hh.trans_le h₁
  exact ⟨narrow hh h₁ hl₁ hr₁ hn.one,narrow hh h₁ hl₂ hr₂ hn.two,
    narrow hh h₁ hl₃ hr₃ hn.mid,grow h₀ h₂ (shiftθ hp _ _) (shiftθ hq _ _) hn.start,
    grow h₀ h₂ (shiftφ hp hl _) (shiftφ hq hr _) hn.last⟩

theorem ceiling (hp : Data k p) (hq : Data k q) (hh : 0<u) (h₁ : u≤(h:ℝ))
    (h₂ : (h:ℝ)≤v) (hl : h∣p.s) (hr : h∣q.s)
    (hn : Next a b p q) :
    |θ (project h (p,q)).1|≤1+v*b ∧ |θ (project h (p,q)).2|≤1+v*b := by
  have hm := shrink hp hq hh h₁ h₂ hl hr hn (mark h p)
  have hx := (abs_nonneg _).trans hm.start
  have he : |θ (project h (p,q)).1|≤1 := reset hp _
  exact ⟨he.trans (le_add_of_nonneg_right hx),
    by
      change |θ (peel q h (mark h p))|≤_
      rw [←sub_sub_cancel (θ (project h (p,q)).1) (θ (peel q h (mark h p)))]
      exact (abs_sub ..).trans (add_le_add he hm.start)⟩

end
end Chisel

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselDegree
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

noncomputable section

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}
variable {a b u v x y : ℝ} {U : Finset Lift} {V : Finset (Lift × Lift)}

def scale (g : ℕ) (d : ℤ) := (g:ℤ)*d*d

theorem rows_unique (hk : k≠0) (hd : d≠0)
    (hp : Natural k d R p) (hq : Natural k d R q)
    (hn : p.n=q.n) (hv : p.v=q.v) (ht : p.t=q.t) (hs : p.s=q.s)
    (hl : level (scale (group p) d) p=level (scale (group p) d) q) : p=q := by
  obtain ⟨r,m,_,hu,hm,hd₁⟩ := hp.cert
  obtain ⟨r',m',_,hu',hm',hd₂⟩ := hq.cert
  rw [←hv,←hn] at hu'
  have hr : r=r' := mul_left_cancel₀ hk (add_left_cancel (hu.symm.trans hu'))
  rw [←hn,←hs,←hr] at hm'
  rw [←ht,←hs] at hd₂
  have he : p.a∣p.s*(d*(p.c-q.c)) := by
    refine ⟨p.d*m'-q.d*m,?_⟩
    unfold Lift.a
    linear_combination p.s*q.c*hm - p.s*p.c*hm' - p.n*m'*hd₁+p.n*m*hd₂
  have ha : p.a=q.a := by rw [a,a,hn,ht]
  unfold level at hl
  rw [←ha] at hl
  have hc : p.c=q.c := by
    have hg : (group p:ℤ)≠0 := by exact_mod_cast hp.group_pos.ne'
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hg hd) hd)
    apply Pin.restore _ hl
    rw [←mul_sub,scale,mul_assoc]
    exact hp.strip he
  have hh := hp.det.trans hq.det.symm
  rw [value,value,b,b,ha,hv,hs,hc] at hh
  exact Lift.ext hn hv ht hs hc (mul_left_cancel₀ hq.toData.pa.ne' (sub_left_inj.mp hh))

def height (d : ℤ) (J : ℕ) := d.natAbs*d.natAbs*J

theorem level_bound (hp : Data k p) (hj : |p.c|≤(J:ℤ)*p.a) (g : ℕ) (d : ℤ) :
    |level (scale g d) p|≤(↑(g*height d J):ℤ) := by
  apply ediv_bound hp.pa
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left hj (abs_nonneg _)).trans_eq
  simp only [height,scale,abs_mul,Nat.cast_mul,Int.natCast_natAbs,
    abs_of_nonneg (Int.natCast_nonneg _)]
  ring

def root (k : ℤ) (p : Lift) := (p.v-p.n)/k

theorem shift_eq (hp : Natural k d R p) (hk : k≠0) : p.v=p.n+k*root k p := by
  obtain ⟨r,m,hr,hv,_⟩ := hp.cert
  rw [root,hv,add_sub_cancel_left,Int.mul_ediv_cancel_left _ hk]

theorem root_bound (hp : Natural k d R p) (hk : k≠0) 
    (hv : p.v≤(W:ℤ)) (hn : p.n≤(W:ℤ)) :
    |root k p|≤(↑(W/k.natAbs+1):ℤ) := by
  have hl : |p.v-p.n|≤(W:ℤ) := by rw [abs_le]; have := hp.n;have := hp.v;omega
  rw [shift_eq hp hk,add_sub_cancel_left,abs_mul,mul_comm] at hl
  push_cast
  exact le_trans ((Int.le_ediv_iff_mul_le (abs_pos.mpr hk)).mpr hl)
    (le_add_of_nonneg_right zero_le_one)

end
end Chisel

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselCount
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

noncomputable section

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}
variable {a b u v x y : ℝ} {U : Finset Lift} {V : Finset (Lift × Lift)}
variable {S T N : ℕ}

structure Fits (k d R : ℤ) (S T J : ℕ) (p : Lift) : Prop extends Natural k d R p where
  hs : |p.s|≤(S:ℤ)
  ht : |p.t|≤(T:ℤ)
  hj : |p.c|≤(J:ℤ)*p.a

def Diameter (k : ℤ) (N W : ℕ) (U : Finset Lift) :=
  ∀ p∈U,∀ q∈U,p.s=q.s → p.t=q.t →
    |p.n-q.n|≤(N:ℤ) ∧ |root k p-root k q|≤(W:ℤ)

theorem small (hk : k≠0) (hd : d≠0)
    (hu : ∀ p∈U,Fits k d R S T J p)
    (hg : ∀ p∈U,group p=g)
    (hs : ∀ p∈U,∀ q∈U,p.s=q.s ∧ p.t=q.t ∧
      level (scale g d) p=level (scale g d) q)
    (hc : Diameter k N W U) :
    U.card≤(2*N+1)*(2*W+1) := by
  rcases U.eq_empty_or_nonempty with h₀|⟨r,hr⟩
  · simp [h₀]
  rw [←card_cube,←card_cube,←card_product]
  apply card_le_card_of_injOn (fun p => (p.n-r.n,root k p-root k r))
  · intro p hp
    obtain ⟨hs',ht,_⟩ := hs _ hp _ hr
    have ha := hc _ hp _ hr hs' ht
    exact mem_product.mpr ⟨mem_cube.mpr ha.1,mem_cube.mpr ha.2⟩
  · intro p hp q hq he
    obtain ⟨hs',ht,hl⟩ := hs _ hp _ hq
    have hn := sub_left_inj.mp (Prod.mk.inj he).1
    have hv := sub_left_inj.mp (Prod.mk.inj he).2
    have ha := (hu _ hp).toNatural
    have hb := (hu _ hq).toNatural
    exact rows_unique hk hd ha hb hn (by rw [shift_eq ha hk,shift_eq hb hk,hn,hv]) ht hs'
      (by rw [hg _ hp];exact hl)

def volume (d : ℤ) (S T J N W : ℕ) :=
  (3*S*(2*height d J+1))*(2*T+1)*((2*N+1)*(2*W+1))

theorem group_size (hk : k≠0) (hd : d≠0)
    (hu : ∀ p∈U,Fits k d R S T J p)
    (hg : ∀ p∈U,group p=g)
    (hc : Diameter k N W U) : U.card≤volume d S T J N W := by
  rcases U.eq_empty_or_nonempty with h₀|⟨p,hp⟩
  · simp [h₀]
  have hw : 0<g := hg p hp ▸ (hu _ hp).group_pos
  have hs : g≤S := by
    rw [←hg p hp]
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (hu _ hp).s.ne')
      (Int.natCast_dvd.mp (Int.gcd_dvd_left p.s p.t))).trans
      (Int.ofNat_le.mp (by rw [Int.natCast_natAbs];exact (hu _ hp).hs))
  let C := (labels g S ×ˢ cube (g*height d J)) ×ˢ cube T
  let f (p : Lift) := ((p.s,level (scale g d) p),p.t)
  have hb (q) (hq : q∈U) : f q∈C :=
    mem_product.mpr ⟨mem_product.mpr ⟨inside (hu _ hq).toNatural (hg _ hq) (hu _ hq).hs,
      mem_cube.mpr (level_bound (hu _ hq).toData (hu _ hq).hj _ _)⟩,
      mem_cube.mpr (hu _ hq).ht⟩
  have hC : C.card≤3*S*(2*height d J+1)*(2*T+1) := by
    simp only [C,card_product,card_cube]
    have he : 2*(g*height d J)+1≤g*(2*height d J+1) := by
      rw [mul_add,mul_one,mul_left_comm];omega
    refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ he).trans ?_)
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (labels_le hw hs)
  unfold volume
  rw [mul_comm]
  refine le_trans (card_le_mul_card_image_of_maps_to (f:=f) hb _ ?_)
    (Nat.mul_le_mul_left _ hC)
  intro y _
  refine small hk hd (fun q hq => hu q (mem_filter.mp hq).1)
    (fun q hq => hg q (mem_filter.mp hq).1) ?_ ?_
  · intro q hq r hr
    have ht := (mem_filter.mp hq).2.trans (mem_filter.mp hr).2.symm
    simp only [f,Prod.mk.injEq] at ht
    exact ⟨ht.1.1,ht.2,ht.1.2⟩
  · exact fun q hq r hr => hc q (mem_filter.mp hq).1 r (mem_filter.mp hr).1

theorem points (hk : k≠0) (hd : d≠0) (hD : (k*d).natAbs.divisors.card≤D)
    (hu : ∀ p∈U,Fits k d R S T J p)
    (hc : Diameter k N W U) : U.card≤D*volume d S T J N W := by
  have ha (p) (hp : p∈U) : group p∈(k*d).natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨(hu _ hp).group_dvd,(Int.natAbs_pos.mpr (mul_ne_zero hk hd)).ne'⟩
  rw [mul_comm]
  refine le_trans (card_le_mul_card_image_of_maps_to (f:=group) ha _ ?_)
    (Nat.mul_le_mul_left _ hD)
  intro g _
  exact group_size hk hd (fun p hp => hu p (mem_filter.mp hp).1)
    (g:=g) (fun p hp => (mem_filter.mp hp).2)
    fun p hp q hq => hc p (mem_filter.mp hp).1 q (mem_filter.mp hq).1

end
end Chisel

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselWidth
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

noncomputable section

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}
variable {a b u v x y : ℝ} {U : Finset Lift} {V : Finset (Lift × Lift)}
variable {S T N B L F : ℕ}

structure Site (k d R : ℤ) (L N F S B T J : ℕ) (p : Lift) : Prop
    extends Fits k d R S T J p where
  n₀ : (L:ℤ)≤p.n
  v₀ : (L:ℤ)≤p.v
  n₁ : p.n≤(N:ℤ)
  v₁ : p.v≤(N:ℤ)
  s₀ : (F:ℤ)≤p.s
  t₀ : (B:ℤ)≤p.t

theorem total (hk : k≠0) (hd : d≠0)
    (hD : (k*d).natAbs.divisors.card≤D) (hu : ∀ p∈U,Site k d R L N F S B T J p) :
    U.card≤D*volume d S T J (2*N) (2*(N/k.natAbs+1)) := by
  apply points hk hd hD (fun p hp => (hu _ hp).toFits)
  intro p hp q hq _ _
  have ha := hu _ hp
  have hb := hu _ hq
  have hn := ha.n
  have hn' := hb.n
  have hr := root_bound ha.toNatural hk ha.v₁ ha.n₁
  have hr' := root_bound hb.toNatural hk hb.v₁ hb.n₁
  have h₁ := ha.n₁
  have h₂ := hb.n₁
  rw [abs_le] at hr hr'
  constructor <;> rw [abs_le] <;> omega

theorem square_bound {m n s t : ℤ} (hm : 0< m) (hn : 0<n)
    (hl : 0<L) (hf : 0<F) (hb : 0<B)
    (hm' : (L:ℤ)≤ m) (hs : (F:ℤ)≤ s) (ht : (B:ℤ)≤t)
    (hg : |((m^2*t*s:ℤ):ℝ)-((n^2*t*s:ℤ):ℝ)|≤a)
    (hc : a≤(Q:ℝ)*L*B*F) : |m-n|≤(Q:ℤ) := by
  have he : |m^2*t*s-n^2*t*s|≤(Q:ℤ)*L*B*F := by
    rw [←Int.cast_sub,←Int.cast_abs] at hg
    exact_mod_cast hg.trans hc
  rw [←sub_mul,←sub_mul,sq_sub_sq,abs_mul,abs_mul,abs_mul,
    abs_of_pos (add_pos hm hn),abs_of_pos (lt_of_lt_of_le (by positivity) ht),
    abs_of_pos (lt_of_lt_of_le (by positivity) hs)] at he
  have h₁ : (L:ℤ)≤ m+n := by omega
  have hx : (L:ℤ)*|m-n| *B*F≤(m+n)*|m-n| *t*s := by
    have : 0≤t := by omega
    gcongr
  have hh := hx.trans he
  rw [mul_comm (L:ℤ)] at hh
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right
    (le_of_mul_le_mul_right hh (by positivity)) (by positivity)) (by positivity)

theorem diameter (hk : k≠0) (hl : 0<L) (hf : 0<F) (hb : 0<B)
    (hc : a≤(Q:ℝ)*L*B*F) (hu : ∀ p∈U,Site k d R L N F S B T J p)
    (he : ∀ p∈U,∀ q∈U,Next a b p q) :
    Diameter k Q (2*Q/k.natAbs+1) U := by
  intro p hp q hq hs ht
  have h₁ := hu _ hp
  have h₂ := hu _ hq
  have ha := he _ hp _ hq
  have hn := square_bound h₁.n h₂.n hl hf hb h₁.n₀ h₁.s₀ h₁.t₀
    (by simpa only [fst,←hs,←ht] using ha.one) hc
  have hv := square_bound h₁.v h₂.v hl hf hb h₁.v₀ h₁.s₀ h₁.t₀
    (by simpa only [snd,←hs,←ht] using ha.two) hc
  refine ⟨hn,?_⟩
  have hh : |root k p-root k q| *|k|≤(2:ℤ)*Q := by
    rw [mul_comm,←abs_mul,mul_sub,abs_le,←sub_eq_iff_eq_add'.mpr (shift_eq h₁.toNatural hk),
      ←sub_eq_iff_eq_add'.mpr (shift_eq h₂.toNatural hk)]
    rw [abs_le] at hn hv
    omega
  push_cast
  exact le_trans ((Int.le_ediv_iff_mul_le (abs_pos.mpr hk)).mpr hh)
    (le_add_of_nonneg_right zero_le_one)

end
end Chisel

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselCrude
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

noncomputable section

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}
variable {a b u v x y : ℝ} {U : Finset Lift} {V : Finset (Lift × Lift)}
variable {S T N B L F Z i l₁ : ℕ}

theorem crude (hk : k≠0) (hd : d≠0) (hD : (k*d).natAbs.divisors.card≤D)
    (hl : 0<L) (hf : 0<F) (hb : 0<B)
    (hc : a≤(Q:ℝ)*L*B*F) (hu : ∀ p∈U,Site k d R L N F S B T J p)
    (ha : 0<a) (hw : 0<b) :
    (pairs U (place a b)).card ≤ D*volume d S T J Q (2*Q/k.natAbs+1) *
      (D*volume d S T J (2*N) (2*(N/k.natAbs+1))) := by
  refine le_trans (card_le_mul_card_image_of_maps_to (f:=Prod.fst) (t:=U)
    (fun p hp => (mem_pairs.mp hp).1) _ ?_)
    (Nat.mul_le_mul_left _ (total hk hd hD hu))
  intro p hp
  let V := U.filter (fun q => place a b q=place a b p)
  have hv : V⊆U := filter_subset ..
  have hs := diameter hk hl hf hb hc (fun q hq => hu q (hv hq))
    (b:=b) (fun q hq r hr => next_place ha hw ((mem_filter.mp hq).2.trans (mem_filter.mp hr).2.symm))
  apply le_trans _ (points hk hd hD (fun q hq => (hu q (hv hq)).toFits) hs)
  apply card_le_card_of_injOn Prod.snd
  · intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨_,ht,hy⟩ := mem_pairs.mp hz
    exact mem_filter.mpr ⟨ht,hy.symm.trans (congrArg _ he)⟩
  · intro z hz w hw he
    exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he

def Chunks (Z : ℕ) : ℕ → ℤ → Prop
  | 0,p => p=1
  | n+1,p => ∃ h : ℤ,0<h ∧ h≤(Z:ℤ) ∧ h∣p ∧ Chunks Z n (p/h)

def Stack (k d R : ℤ) (L N F S B T J Z i l₁ : ℕ) (p : Lift) :=
  Site k d R L N F S B T J p ∧ Chunks Z i p.s ∧ Chunks Z l₁ p.t

theorem size_cap (hp : Site k d R L N F S B T J p) : p.size.natAbs≤N*T*(N*S) := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs,abs_of_pos hp.toData.sz,size,Lift.a,Lift.b]
  push_cast
  have := hp.s
  have := hp.n
  have := hp.t
  have := hp.v
  exact mul_le_mul (mul_le_mul hp.n₁ ((le_abs_self _).trans hp.ht) hp.t.le (by positivity))
    (mul_le_mul hp.v₁ ((le_abs_self _).trans hp.hs) hp.s.le (by positivity))
    hp.toData.pb.le (by positivity)

def crossCap (N T J H : ℕ) := H*(2*(N*T)*(J*(N*T)))

theorem cross_cap (hp : Site k d R L N F S B T J p)
    (hq : Site k d R L N F S B T J q) (hh : |h|≤(H:ℤ)) :
    (cross (project h (p,q))).natAbs≤crossCap N T J H := by
  have high (r) (hr : Site k d R L N F S B T J r) : r.a≤(N:ℤ)*T :=
    mul_le_mul hr.n₁ ((le_abs_self _).trans hr.ht) hr.t.le (by positivity)
  have one (p q) (hp : Site k d R L N F S B T J p)
      (hq : Site k d R L N F S B T J q) :
      |p.a*q.c|≤(N:ℤ)*T*(J*((N:ℤ)*T)) := by
    rw [abs_mul,abs_of_pos hp.toData.pa]
    exact mul_le_mul (high p hp) (hq.hj.trans (mul_le_mul_of_nonneg_left
      (high q hq) (by positivity))) (abs_nonneg _) (by positivity)
  rw [crossCap,project_cross]
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs,abs_mul]
  push_cast
  refine mul_le_mul hh ((abs_sub ..).trans ?_) (abs_nonneg _) (by positivity)
  linarith only [one p q hp hq,one q p hq hp]

end
end Chisel

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselTurn
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

noncomputable section

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}
variable {a b u v x y : ℝ} {U : Finset Lift} {V : Finset (Lift × Lift)}
variable {S T N B L F Z i l₁ : ℕ}
variable {P : ℕ}

theorem phi_le (hp : Data k p) (hK : |k|≤p.n) :
    |φ p|≤|θ p|+1 := by
  have hs : p.n≤p.size :=
    le_trans (le_mul_of_one_le_right hp.n.le hp.t)
      (le_mul_of_one_le_right hp.pa.le hp.pb)
  rw [phase hp]
  apply (abs_add_le ..).trans
  apply add_le_add le_rfl
  have hh : 0< mid p := by unfold mid;exact_mod_cast hp.sz
  rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,one_mul,mid]
  exact_mod_cast hK.trans hs

theorem c_bound (hp : Data k p) (h : |θ p|≤(J:ℝ)) : |p.c|≤(J:ℤ)*p.a := by
  have ha : 0<(p.a:ℝ) := by exact_mod_cast hp.pa
  rw [θ,abs_div,abs_of_pos ha,div_le_iff₀ ha] at h
  exact_mod_cast h

theorem theta_le (hp : Data k p) (h : |p.c|≤(J:ℤ)*p.a) : |θ p|≤(J:ℝ) := by
  have ha : 0<(p.a:ℝ) := by exact_mod_cast hp.pa
  rw [θ,abs_div,abs_of_pos ha,div_le_iff₀ ha]
  exact_mod_cast h

def shot (f : Lift → ℤ) (z : Lift × Lift) :=
  (rev (flow f z).1,rev (flow f z).2)

theorem next_stack (hp : Site k d R L N F S B T J p)
    (ht : Chunks Z l₁ p.t) (hs : Chunks Z i (p.s/h))
    (hK : |k*d|≤(L:ℤ)) (hh : h∣p.s)
    (ho : 0<A) (hl : (A:ℤ)≤h) (hu : h≤(H:ℤ))
    (hj : |θ (peel p h j)|+1≤(P:ℝ)) :
    Stack (-k) d R L N B T (max 1 (F/H)) (S/A+1) P Z l₁ i (rev (peel p h j)) := by
  have hh' : 0<h := lt_of_lt_of_le (by positivity) hl
  have hv := whole hp.toNatural hh' hh j
  have he := turn hv
  have ha : 0<H := by omega
  refine ⟨⟨⟨he,hp.ht,?_,c_bound he.toData ((phi_le hv.toData (hK.trans hp.n₀)).trans hj)⟩,
    hp.v₀,hp.n₀,hp.v₁,hp.n₁,hp.t₀,?_⟩,ht,hs⟩
  · rw [abs_of_pos he.t]
    push_cast
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    apply (Int.le_ediv_iff_mul_le (by positivity : 0<(A:ℤ))).mpr
    rw [mul_comm]
    apply (mul_le_mul_of_nonneg_right hl he.t.le).trans
    exact (peel_s hh j).le.trans ((le_abs_self _).trans hp.hs)
  · push_cast
    apply max_le he.t
    have hx : (F:ℤ)≤(H:ℤ)*(peel p h j).s := hp.s₀.trans
      ((peel_s hh j).symm.le.trans (mul_le_mul_of_nonneg_right hu hv.s.le))
    have h₁ := (Int.ediv_mul_le (F:ℤ) (by positivity : (H:ℤ)≠0)).trans hx
    rw [mul_comm (H:ℤ)] at h₁
    exact le_of_mul_le_mul_right h₁ (by positivity)

end
end Chisel

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselImage
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

noncomputable section

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}
variable {a b u v x y : ℝ} {U : Finset Lift} {V : Finset (Lift × Lift)}
variable {S T N B L F Z i l₁ : ℕ}
variable {P : ℕ} {f : Lift → ℤ}

def MaxPairs (k d R : ℤ) (L N F S B T J Z i l₁ : ℕ) (a b : ℝ) (Y : ℕ) :=
  ∀ U : Finset Lift,(∀ p∈U,Stack k d R L N F S B T J Z i l₁ p) →
    (pairs U (place a b)).card≤Y

def Guard (k d R : ℤ) (L N F S B T J Z i l₁ A H : ℕ) (p : Lift) (h : ℤ) :=
  Site k d R L N F S B T J p ∧ Chunks Z l₁ p.t ∧ Chunks Z i (p.s/h) ∧
    h∣p.s ∧ (A:ℤ)≤h ∧ h≤(H:ℤ)

theorem transfer (hk : |k*d|≤(L:ℤ)) (ho : 0<A)
    (ha : 0<a) (hb : 0<b) (hj : 2+H*b≤(P:ℝ))
    (hu : ∀ p∈U,Guard k d R L N F S B T J Z i l₁ A H p (f p))
    (hz : z∈steps U (place a b) f) :
    let test := Stack (-k) d R L N B T (max 1 (F/H)) (S/A+1) P Z l₁ i
    test (shot f z).1 ∧ test (shot f z).2 ∧ Next (a/A) (H*b) (shot f z).1 (shot f z).2 := by
  obtain ⟨h₁,h₂,he,he',_⟩ := mem_steps.mp hz
  obtain ⟨hp,ht,hs,hh,hl,hr⟩ := hu _ h₁
  have H' := hu _ h₂
  rw [←he'] at H'
  obtain ⟨hp',ht',hs',hh',hl',hr'⟩ := H'
  have hx : (A:ℝ)≤f z.1 := by exact_mod_cast hl
  have hy : (f z.1:ℝ)≤H := by exact_mod_cast hr
  have hn := next_place ha hb he
  have ht₀ := ceiling hp.toData hp'.toData (by positivity) hx hy hh hh' hn
  have hs₀ := shrink hp.toData hp'.toData (by positivity) hx hy hh hh' hn (mark (f z.1) z.1)
  exact ⟨next_stack hp ht hs hk hh ho hl hr
    ((add_le_add_left ht₀.1 1).trans (by linarith)),
    next_stack hp' ht' hs' hk hh' ho hl' hr'
      ((add_le_add_left ht₀.2 1).trans (by linarith)),hs₀.turn⟩

theorem next_image (hk : |k*d|≤(L:ℤ)) (ho : 0<A)
    (ha : 0<a) (hb : 0<b) (hj : 2+H*b≤(P:ℝ))
    (hu : ∀ p∈U,Guard k d R L N F S B T J Z i l₁ A H p (f p))
    (ht : MaxPairs (-k) d R L N B T (max 1 (F/H)) (S/A+1) P Z l₁ i
      (a/A) (H*b) Y) :
    ((steps U (place a b) f).image (flow f)).card≤Y*3125 := by
  let V := steps U (place a b) f
  let W := V.image (shot f)
  have he : (V.image (flow f)).card=W.card := by
    let flip (z : Lift × Lift) := (rev z.1,rev z.2)
    have hi : Function.Injective flip :=
      Function.LeftInverse.injective (g:=flip) fun _ => rfl
    rw [←card_image_of_injective (V.image (flow f)) hi,image_image]
    rfl
  have hi (w) (hw : w∈W) :
      let test := Stack (-k) d R L N B T (max 1 (F/H)) (S/A+1) P Z l₁ i
      test w.1 ∧ test w.2 ∧ Next (a/A) (H*b) w.1 w.2 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    exact transfer hk ho ha hb hj hu hz
  by_cases hh : H=0
  · have hV : V=∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨_,_,_,_,hl,hr⟩ := hu _ (mem_steps.mp hz).1
      omega
    change (V.image _).card≤_
    simp [hV]
  rw [he]
  refine (nearby (by positivity) (by positivity) (V:=W) (a:=a/A) (b:=H*b)
    (fun w hw => (hi _ hw).2.2)).trans (Nat.mul_le_mul_right _ (ht _ ?_))
  exact fun p hp => ends_all (fun z hz => ⟨(hi _ hz).1,(hi _ hz).2.1⟩) hp

end
end Chisel

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselLayer
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

noncomputable section

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}
variable {a b u v x y : ℝ} {U : Finset Lift} {V : Finset (Lift × Lift)}
variable {S T N B L F Z i l₁ : ℕ}
variable {P : ℕ} {f : Lift → ℤ}

def topCap (k d : ℤ) (N S T J H : ℕ) :=
  max (k*d).natAbs (max (N*T*(N*S)) (crossCap N T J H))

theorem regular (hp : Site k d R L N F S B T J p)
    (hq : Site k d R L N F S B T J q)
    (hc : |((k*d:ℤ):ℝ)| *a<((L:ℝ)*B)^2) (he : Next a b p q) :
    |k*d*(p.size-q.size)|<p.a*q.a := by
  have ha (p) (h : Site k d R L N F S B T J p) : (L:ℤ)*B≤p.a :=
    mul_le_mul h.n₀ h.t₀ (by positivity) h.n.le
  apply lt_of_lt_of_le _ (mul_le_mul (ha _ hp) (ha _ hq) (by positivity) hp.toData.pa.le)
  apply (Int.cast_lt (R:=ℝ)).mp
  rw [abs_mul];push_cast at hc ⊢
  rw [←sq]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left he.mid (abs_nonneg _)) hc

def layerCost (k d : ℤ) (N S T J H D Y : ℕ) :=
  price H J (D*volume d S T J (2*N) (2*(N/k.natAbs+1))) D (Y*3125)

theorem next_layer (hk : k≠0) (hd : d≠0)
    (hl : |k*d|≤(L:ℤ)) (ho : 0<A) (ha : 0<a) (hb : 0<b)
    (hj : 2+H*b≤(P:ℝ)) (hc : |((k*d:ℤ):ℝ)| *a<((L:ℝ)*B)^2)
    (hD : Mat.tauBound (topCap k d N S T J H) D)
    (hu : ∀ p∈U,Guard k d R L N F S B T J Z i l₁ A H p (f p))
    (ht : MaxPairs (-k) d R L N B T (max 1 (F/H)) (S/A+1) P Z l₁ i (a/A) (H*b) Y) :
    (pairs U (place a b)).card≤layerCost k d N S T J H D Y := by
  have he : (k*d).natAbs≤topCap k d N S T J H := le_max_left ..
  have hg (p) (hp : p∈U) :
      Data (k*d) p ∧ 0<f p ∧ f p∣p.s ∧ |f p|≤(H:ℤ) := by
    obtain ⟨hp,_,_,hh,hl,hr⟩ := hu p hp
    have hf : 0<f p := lt_of_lt_of_le (by positivity) hl
    exact ⟨hp.toData,hf,hh,by rw [abs_of_pos hf];exact hr⟩
  have ht' := total hk hd (hD _ he) (fun p hp => (hu p hp).1)
  apply le_trans (factor (mul_ne_zero hk hd) he hD hg
    (fun p hp => (size_cap (hu p hp).1).trans ((le_max_left ..).trans (le_max_right ..)))
    ?_ (fun p hp q hq h => regular (hu p hp).1 (hu q hq).1 hc (next_place ha hb h))
    (fun _ hp => (hu _ hp).1.hj) (next_image hl ho ha hb hj hu ht))
  · unfold layerCost price firstCost
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_left _ ht') le_rfl))
  intro z hz
  obtain ⟨h₁,h₂,_⟩ := mem_steps.mp hz
  exact (cross_cap (hu _ h₁).1 (hu _ h₂).1 (hg _ h₁).2.2.2).trans
    ((le_max_right ..).trans (le_max_right ..))

end
end Chisel

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselBranches
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

noncomputable section

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}
variable {a b u v x y : ℝ} {U : Finset Lift} {V : Finset (Lift × Lift)}
variable {S T N B L F Z i l₁ : ℕ}
variable {P : ℕ} {f : Lift → ℤ}

def length (Z : ℕ) := Nat.log 2 Z+1

def Branch (k d R : ℤ) (L N F S B T J Z i l₁ A : ℕ) (a b : ℝ) (Y : ℕ) :=
  ∀ (U : Finset Lift) (f : Lift → ℤ),
    (∀ p∈U,Guard k d R L N F S B T J Z i l₁ A (A*2) p (f p)) →
    (pairs U (place a b)).card≤Y

theorem split (ht : ∀ j∈range (length (min S Z)),
    Branch k d R L N F S B T J Z i l₁ (2^j) a b Y) :
    MaxPairs k d R L N F S B T J Z (i+1) l₁ a b ((length (min S Z))^2*Y) := by
  intro U hu
  have hh (p) : ∃ h : ℤ,p∈U → 0<h ∧ h≤(Z:ℤ) ∧ h∣p.s ∧ Chunks Z i (p.s/h) := by
    by_cases h : p∈U
    · have hc := (hu p h).2.1
      rw [Chunks] at hc
      obtain ⟨z,hz⟩ := hc
      exact ⟨z,fun _ => hz⟩
    · exact ⟨1,fun hp => (h hp).elim⟩
  choose f hf using hh
  let g := fun p => Nat.log 2 (f p).natAbs
  have hg (p) (hp : p∈U) : g p∈range (length (min S Z)) := by
    obtain ⟨hp',hz,hd,_⟩ := hf p hp
    rw [mem_range,length]
    apply Nat.lt_succ_of_le
    apply Nat.log_mono_right
    apply le_min
    · have hs := (hu _ hp).1
      exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hs.s.ne') (Int.natAbs_dvd_natAbs.mpr hd)).trans
        (Int.ofNat_le.mp (by rw [Int.natCast_natAbs];exact hs.hs))
    exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs,abs_of_pos hp'];exact hz)
  refine (pair_cost U (place a b) g _ hg (K:=Y) ?_).trans_eq (by rw [card_range])
  intro j hj
  apply ht j hj _ f
  intro p hp₀
  obtain ⟨hp,rfl⟩ := mem_filter.mp hp₀
  obtain ⟨hx,hz,hd,hc⟩ := hf p hp
  have hl := Nat.pow_log_le_self 2 (Int.natAbs_pos.mpr hx.ne').ne'
  have hr : (f p).natAbs≤2^g p*2 := by
    rw [←pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
  refine ⟨(hu _ hp).1,(hu _ hp).2.2,hc,hd,?_,?_⟩
  · rw [←abs_of_pos hx,←Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hl
  rw [←abs_of_pos hx,←Int.natCast_natAbs]
  exact Int.ofNat_le.mpr hr

end
end Chisel

end ChenMoving.Box
end

import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.V02
-- SPDX-License-Identifier: Apache-2.0
/-
Source: Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual,
contributed by @quietsmile, commit c2bccb448e7789569ae89675e0cd08da77cf2cee.
VioletProjection, VioletBook1, VioletBook2, VioletBook3, VioletBook4, VioletBook5,
VioletPrime11, VioletPrime13, VioletPrime17, VioletPrime19, VioletPrime31, VioletPrime43,
VioletPrime73, VioletPrime127.
The unequal-cell certificates are reused by a proved identity between
the two transforms. The original statements and their values are preserved.
-/

namespace Linnik2.Meranti.Violet
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
variable {D T : Type} [Add T] [Sub T]
variable {b₀ b₁ b₂ : D}

section
/- Ymatch MesquiteGate -/
def slotPair (g : D → D → T) (x y z s t u : D) :=
  let v := (g x s + g x t + g x u) + (g y s + g y t + g y u) + (g z s + g z t + g z u)
  v+v

def sumPair (g : ℕ → ℕ → T) (r a b : ℕ) :=
  let e := g (3*a) (3*b) + g (3*a) (3*b) + g (3*a) (3*b)
  slotPair g (3*a) (3*a+r) (3*a+2*r) (3*b) (3*b+r) (3*b+2*r) - (e+e)

def gridPair (w r h a b : ℕ) :=
  sumPair (common (3*r) h (orderRun (w:=w) (m:=3*r) h)) r a b

def readPair (r h a b : ℕ) [NeZero r] (t : ZMod (3*r)) :=
  sumPair (fun c d => exactCorr (3*r) h c d t) r a b

lemma grid_hold [NeZero r] (h a b : ℕ) :
    Holds (gridPair w r h a b) (readPair r h a b) := by
  have ho := corr_order (m:=3*r) (w:=w) h
  let c (x : ℕ) := ((ho x (3*b)).add (ho x (3*b+r))).add (ho x (3*b+2*r))
  let v := ((c (3*a)).add (c (3*a+r))).add (c (3*a+2*r))
  let t := ho (3*a) (3*b)
  let e := (t.add t).add t
  exact (v.add v).sub (e.add e)

theorem grid_mean [NeZero r] (a b : ℕ) (hv : (gridPair w r h a b).valid) :
    (𝔼 t, readPair r h a b t) = ((gridPair w r h a b).value:ℂ) :=
  (grid_hold h a b).mean hv

end
section
/- MesquiteCross -/
lemma phase_slot (x y z s t u : ℝ) :
    dot2 ((x:ℂ) + y + z) ((s:ℂ) + t + u) =
      slotPair (· * ·) x y z s t u := by
  apply Complex.ofReal_injective
  rw [cross_re]
  simp only [slotPair,map_add,Complex.conj_ofReal,Complex.ofReal_add,Complex.ofReal_mul]
  ring

end
section
/- MesquiteScaled -/
def ratePair (n Q : ℕ) [NeZero Q] (r a b : ℕ) :=
  slotPair (toll n)
    (letter n (3*Q) r a) (letter n (3*Q) (3*r) (Butternut.lift r a 1))
    (letter n (3*Q) (3*r) (Butternut.lift r a 2))
    (letter n (3*Q) r b) (letter n (3*Q) (3*r) (Butternut.lift r b 1))
    (letter n (3*Q) (3*r) (Butternut.lift r b 2))

omit [NeZero n] in
lemma scaled_pair (hr : r ∣ Q) (a b : ℕ) :
    scaled (finRotate n) (fun A => dot2 (band Q (Locust.Violet.flagged A) r a)
      (band Q (Locust.Violet.flagged A) r b)) = ratePair n Q r a b := by
  have he := Nat.mul_dvd_mul_left 3 hr
  have hq := hr.trans (right 3 Q)
  have ee (p q f g : Row n) (s : ℕ) := at_sym p q f g he s
  have ez (p q f g : Row n) (s : ℕ) := at_sym p q f g hq s
  simp only [scaled,probe0,probe1,probe2,probe3,soft2,soft3,Locust.Violet.flag_band hr,ez,ee,one_line,
    line_atom,line_wash,polar_zero]
  simp only [polar_one]
  simp only [polar_two]
  simp only [polar_three,phase_slot]
  unfold ratePair slotPair toll mainMix filterMix
  simp only [expect_add_distrib]
  ring

end
section
/- Ycharge MesquiteTurn -/
def gather (n r a b : ℕ) [NeZero r] (t : ZMod (3*r)) :=
  sumPair (fun i j => toll n (wave n (i:ℕ) t) (wave n (j:ℕ) t)) r a b

lemma gather_eq [NeZero r] (hc : (2:ZMod (3*r))^h = 1) (hd : h ∣ n)
    (a b : ℕ) (t : ZMod (3*r)) :
    readPair r h a b t = (normal h:ℂ)*Complex.ofReal (gather n r a b t) := by
  simp only [readPair,gather,sumPair,slotPair,exact_pair hc hd,Complex.ofReal_add,
    Complex.ofReal_sub,mul_sub,mul_add]
  rfl

end
section
/- MesquiteRotation -/
def sumAt (n Q r a b : ℕ) [NeZero Q] [NeZero r] (u : ZMod r) (j : ℕ) :=
  let x := ((a:ZMod r)*u).val
  let y := ((b:ZMod r)*u).val
  let z := toll n (letter n (3*Q) r x) (letter n (3*Q) r y)
  if j=0 then 12*z else ratePair n Q r x y - 6*z

omit [NeZero n] in
theorem gathering [NeZero r] (hr : r ∣ Q) (t : ZMod (3*r)) (a b : ℕ) :
    gather n r a b t =
    sumAt n Q r a b (down (right 3 r) t) (down (left 3 r) t).val := by
  have t0 (c : ℕ) := tap_gen (n:=n) hr t c 0
  have t1 (c : ℕ) := tap_gen (n:=n) hr t c 1
  have t2 (c : ℕ) := tap_gen (n:=n) hr t c 2
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_one,one_mul,Nat.cast_ofNat] at t0 t1 t2
  simp only [sumAt,gather,sumPair,slotPair,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,t2,t1,t0,
    ratePair,spell hr]
  have hg := ZMod.val_lt (down (left 3 r) t)
  generalize (down (left 3 r) t).val = j at *
  interval_cases j
  · simp only [ite_true,show 0 % 3 = 0 by rfl,duo_zero]
    ring
  · simp only [show 1 % 3 = 1 by rfl,show 2*1 % 3 = 2 by rfl,show 0 % 3 = 0 by rfl,duo_zero,
      ite_eq_right (by decide : ¬1=0)]
    ring
  · simp only [show 2 % 3 = 2 by rfl,show 2*2 % 3 = 1 by rfl,show 0 % 3 = 0 by rfl,duo_zero,
      ite_eq_right (by decide : ¬2=0)]
    ring

end
section
/- MesquiteCharged -/
open Briar (Point)

def fee (Q r a b : ℕ) [NeZero Q] [NeZero r] (A : Point n) : ℝ :=
  𝔼 u : ZMod r, dot2 (band Q (Locust.Violet.flagged A) r ((a:ZMod r)*u).val)
    (band Q (Locust.Violet.flagged A) r ((b:ZMod r)*u).val)

omit [NeZero n] in
lemma fee_mean [NeZero r] (hr : r ∣ Q) (hp : Nat.Coprime 3 r) (a b : ℕ) :
    (𝔼 t, gather n r a b t) = 2*scaled (finRotate n) (fee Q r a b)/3 := by
  unfold fee
  simp only [gathering hr,scale_avg,scaled_pair hr]
  rw [on_product (left 3 r) (right 3 r) hp
    (fun v u => sumAt n Q r a b u v.val)]
  rw [zavg (fun j => 𝔼 u : ZMod r, sumAt n Q r a b u j)]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.succ_ne_zero,sumAt,
    ↓reduceIte,expect_sub_distrib,←mul_expect,Nat.cast_ofNat]
  ring

theorem fee_eq [NeZero r] (hr : r ∣ Q) (hp : Nat.Coprime 3 r)
    (hc : (2:ZMod (3*r))^h = 1) (hd : h ∣ n) (a b : ℕ)
    (hv : (gridPair w r h a b).valid) :
    scaled (finRotate n) (fee Q r a b) = 3*((gridPair w r h a b).value:ℝ)/(2*normal h) := by
  have e : (normal h:ℝ) * (𝔼 t, gather n r a b t) = ((gridPair w r h a b).value:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_intCast,←grid_mean a b hv]
    rw [show ((𝔼 t, gather n r a b t : ℝ):ℂ) =
      𝔼 t, (gather n r a b t:ℂ) from RCLike.ofReal_expect (K:=ℂ) _ _]
    rw [mul_expect]
    exact expect_congr rfl fun t _ => (gather_eq hc hd a b t).symm
  rw [fee_mean hr hp] at e
  have hh := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have hz : (normal h:ℝ) ≠ 0 := by unfold normal; positivity
  rw [←e]
  field_simp

end
section
/- Ycoin MesquiteStamp -/
open Briar (Point)
open Caper (disp)

def stamp (A : Point n) (u : Note n) := Locust.Violet.flagged A u.1 u.2.1 u.2.2.1 u.2.2.2

omit [NeZero n] in
lemma stamp_band [NeZero r] (hr : r ∣ Q) (A : Point n) (a : ℕ) (t : ZMod r) :
    band Q (Locust.Violet.flagged A) r ((a:ZMod r)*t).val =
      𝔼 i, (stamp A i:ℂ)*char ((a:ZMod r)*distance r i) t := by
  simp only [Note,←univ_product_univ,expect_product]
  simp only [Locust.band,stamp,distance,char,slotChar_std hr,ZMod.natCast_zmod_val,down_disp]
  simp only [mul_right_comm (a:ZMod r) t]

end
section
/- MesquiteTransit -/
open Briar (Point)
open Caper (disp)

omit [NeZero n] in
lemma fee_transit [NeZero r] (hr : r ∣ Q) (a b : ℕ) (A : Point n) :
    fee Q r a b A =
    2*(𝔼 i, 𝔼 j, stamp A i * stamp A j *
      mark ((a:ZMod r)*distance r i) ((b:ZMod r)*distance r j)) := by
  simp only [fee,stamp_band hr,both_dot]
  rw [expect_comm]
  simp only [mul_expect]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm]
  simp only [dot_mark,mul_assoc]

end
section
/- MesquiteSplice -/
open Briar (Point)
open Caper (disp)

def sliced (A : Point n) (x : ZMod Q) (y : ZMod m) :=
  𝔼 i, stamp A i * baseWeight Q (x+distance Q i) * impulse (distance m i) y

omit [NeZero n] in
lemma stamp_read (A : Point n) (x : ZMod Q) :
    (Locust.Violet.read A).val Q x = 𝔼 i, stamp A i * baseWeight Q (x+distance Q i) := by
  rw [Locust.Violet.read_eq]
  simp only [Note,←univ_product_univ,expect_product,stamp,distance]

omit [NeZero n] in
lemma drop_slice (hc : Q.Coprime m) (A : Point n) (z : ZMod (Q*m)) :
    (Locust.Violet.read A).drop (left Q m) z = sliced A (down (left Q m) z) (down (right Q m) z) := by
  rw [Coherent.drop,stamp_read,stamp_read,←expect_sub_distrib,sliced]
  refine expect_congr rfl fun i _ => ?_
  have h := WheelCRT.baseWeight_mul hc (z+distance (Q*m) i)
  change baseWeight _ _ = baseWeight Q (down (left Q m) (z+distance _ i)) *
    baseWeight m (down (right Q m) (z+distance _ i)) at h
  rw [h,impulse,map_add,map_add,down_dist,down_dist]
  ring

omit [NeZero n] in
lemma removed_slice (hc : Q.Coprime m) (A : Point n) :
    (Locust.Violet.read A).removed Q m = 𝔼 x : ZMod Q, 𝔼 y : ZMod m, Locust.off x * sliced A x y ^ 2 := by
  simp only [Coherent.removed,drop_slice hc]
  exact on_product (left Q m) (right Q m) hc (fun x y => Locust.off x * sliced A x y ^ 2)

end
section
/- MesquiteConvert -/
open Briar (Point)
open Caper (disp)

omit [NeZero n] in
lemma removed_pair (hc : Q.Coprime m) (A : Point n) :
    (Locust.Violet.read A).removed Q m =
      𝔼 i, 𝔼 j, stamp A i * stamp A j * gapMass (distance Q i) (distance Q j) *
        primesMass (distance m i) (distance m j) := by
  rw [removed_slice hc]
  simp only [sliced,pow_two,expect_mul,mul_expect]
  rw [commute4]
  simp only [primesMass,gapMass,expect_mul,mul_expect]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun y _ => expect_congr rfl fun x _ => ?_
  ring

end
section
/- MesquiteFares -/
open Briar (Point)
open Caper (disp)

omit [NeZero n] in
lemma fee_mix [NeZero r] (hr : r ∣ Q) (a b : ℕ) (A : Point n) :
    fee Q r a b A = 𝔼 i, 𝔼 j, stamp A i * stamp A j * mix2 r a b i j := by
  rw [fee_transit hr,two_mul]
  simp only [mix2,mul_add,expect_add_distrib]
  congr 1
  rw [expect_comm]
  exact expect_congr rfl fun i _ => expect_congr rfl fun j _ => by
    rw [mul_comm (stamp A j)]
    rfl

end
section
/- MesquiteCoin -/
open Briar (Point)
open Caper (disp)

def coin (Q m : ℕ) [NeZero Q] [NeZero m] (e : Label) (A : Point n) : ℝ :=
  (e.coeff:ℝ)*((m:ℝ)*fee Q (e.modn*m) (e.fst*m+e.modn) (e.snd*m+e.modn) A -
    fee Q e.modn e.fst e.snd A)

omit [NeZero n] in
lemma coin_eq (hc : Nat.Coprime 35 m) (hq : 35*m ∣ Q) (e : Label) (A : Point n) :
    coin Q m e A = 𝔼 i, 𝔼 j, stamp A i*stamp A j*
      (twin e (distance 35 i) (distance 35 j)*((m:ℝ)*mark (distance m i) (distance m j)-1)) := by
  have hd := Nat.dvd_trans (Nat.mul_dvd_mul e.dvd (dvd_refl m)) hq
  have he := (left e.modn m).trans hd
  rw [coin,fee_mix hd,fee_mix he]
  simp only [mul_expect,←expect_sub_distrib,fused hc]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  ring

omit [NeZero n] in
theorem removed_total (hp : m.Prime) (hc : Nat.Coprime 35 m) (hq : 35*m ∣ Q) (A : Point n) :
    (1152*(m-1:ℝ)^2)*(Locust.Violet.read A).removed 35 m =
      ∑ j ∈ range 36, coin Q m (key j) A := by
  have hm : 1 < (m:ℝ) := by exact_mod_cast hp.one_lt
  simp only [removed_pair hc,coin_eq hc hq,←expect_sum_comm,mul_expect]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  rw [prime_eq hp,←mul_sum,←sum_mul,←grant]
  field_simp

end
section
/- Yticket MesquiteAlign -/
open Briar (Point)
open Caper (disp)
open Butternut.Myrtle (stride legit ord_group)

structure Aligned (m h : ℕ) : Prop where
  prime : m.Prime
  away : Nat.Coprime 35 m
  good : GBLin.AliasPack.good (35*m) = true
  third : Nat.Coprime 3 (35*m)
  period : stride (35*m) = h

def bits (h : ℕ) := Nat.log2 (h^8)+74

omit [NeZero m] in
lemma Aligned.cleared (ha : Aligned m h) (hw : Wide (3*Q) n)
    (hq : 35*m ∣ Q) [NeZero r] (hr : r ∣ 35*m)
    (a b : ℕ) (hv : (gridPair (bits h) r h a b).valid) :
    2*(normal h:ℝ)*scaled (finRotate n) (fee Q r a b) =
      3*((gridPair (bits h) r h a b).value:ℝ) := by
  let : NeZero (bits h) := ⟨by unfold bits; omega⟩
  have e := (ord_group ha.good ha.third).trans ha.period
  have hh : h ∣ n := by
    rw [←e]
    apply orderOf_dvd_of_pow_eq_one
    have h₁ := hw.cycle.of_dvd (Nat.mul_dvd_mul_left 3 hq)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h₁
  have ht : (2:ZMod (3*r))^h = 1 := by
    have hf : (2:ZMod (3*(35*m)))^h = 1 := by rw [←e,pow_orderOf_eq_one]
    simpa only [map_pow,map_ofNat,map_one] using
      congrArg (down (Nat.mul_dvd_mul_left 3 hr)) hf
  have hp := Nat.pos_of_dvd_of_pos hh (NeZero.pos n)
  rw [fee_eq (hr.trans hq) (ha.third.of_dvd_right hr) ht hh a b hv,mul_div_cancel₀ _ (by
    unfold normal; positivity)]

end
section
/- MesquiteRedeem -/
open Briar (Point)
open Caper (disp)

def margin (h : ℕ) (e : Label) := gridPair (bits h) e.modn h e.fst e.snd
def joinedRate (m h : ℕ) (e : Label) :=
  gridPair (bits h) (e.modn*m) h (e.fst*m+e.modn) (e.snd*m+e.modn)
def sound (m h : ℕ) (e : Label) := (joinedRate m h e).valid && (margin h e).valid
def units (m h : ℕ) (e : Label) :=
  e.coeff * ((m:ℤ)*(joinedRate m h e).value - (margin h e).value)

lemma Aligned.redeem (ha : Aligned m h) (hw : Wide (3*Q) n) (hq : 35*m ∣ Q)
    (e : Label) (hs : sound m h e) :
    2*(normal h:ℝ)*scaled (finRotate n) (coin Q m e) = 3*(units m h e:ℝ) := by
  have he := Bool.and_eq_true _ _ |>.mp hs
  have hd := Nat.mul_dvd_mul e.dvd (dvd_refl m)
  have h₁ := ha.cleared hw hq hd (e.fst*m+e.modn) (e.snd*m+e.modn) he.1
  have h₂ := ha.cleared hw hq ((left e.modn m).trans hd) e.fst e.snd he.2
  unfold coin
  simp only [scale_mul,scale_sub,units,joinedRate,margin,Int.cast_mul,Int.cast_sub,
    Int.cast_natCast]
  linear_combination ((e.coeff:ℝ)*m)*h₁ - (e.coeff:ℝ)*h₂

end
section
/- MesquiteSpan -/
open Briar (Point)
open Caper (disp)

def Interval (m h i j : ℕ) (v : ℤ) : Prop :=
  ∀ F : Label → ℝ, (∀ e, sound m h e → F e = 3*(units m h e:ℝ)) →
    (∑ t ∈ range j, F (key (i+t))) = 3*(v:ℝ)

omit [NeZero m] in
lemma ticket (m h i : ℕ) (v : ℤ)
    (hv : (sound m h (key i) && (units m h (key i) == v)) = true) :
    Interval m h i 1 v := by
  obtain ⟨hs,he⟩ := (Bool.and_eq_true _ _).mp hv
  intro F hf
  rw [sum_range_one,add_zero,hf _ hs,beq_iff_eq.mp he]

omit [NeZero m] in
lemma stackTickets {i j k : ℕ} {a b : ℤ}
    (ha : Interval m h i j a) (hb : Interval m h (i+j) k b) :
    Interval m h i (j+k) (a+b) := by
  intro F hf
  rw [sum_range_add,ha F hf]
  simp only [←Nat.add_assoc i j,hb F hf,Int.cast_add,mul_add]

lemma Aligned.close {v : ℤ} (ha : Aligned m h) (hv : Interval m h 0 36 v)
    (hw : Wide (3*Q) n) (hq : 35*m ∣ Q) :
    scaled (finRotate n) (fun A => (Locust.Violet.read A).removed 35 m) =
      3*(v:ℝ)/(2304*(normal h:ℝ)*(m-1:ℝ)^2) := by
  have e := hv (fun e => 2*(normal h:ℝ)*scaled (finRotate n) (coin Q m e))
    (ha.redeem hw hq)
  have hh' := Butternut.Myrtle.stride_pos ha.good
  rw [ha.period] at hh'
  have hm : 1 < (m:ℝ) := by exact_mod_cast ha.prime.one_lt
  have hn : 0 < (normal h:ℝ) := by unfold normal; positivity
  have hi := congrArg (scaled (finRotate n)) (funext (removed_total ha.prime ha.away hq (n:=n)))
  simp only [scale_mul,scale_sum] at hi
  simp only [zero_add,←mul_sum,←hi] at e
  apply (eq_div_iff (by positivity)).mpr
  rw [←e]
  ring

end
end
end Linnik2.Meranti.Violet

namespace Linnik2.Meranti.Violet
open Finset
noncomputable section
variable {w m : ℕ}

private lemma add_b (a b : Bar w m) : (a+b).b = a.b+b.b := rfl
private lemma sub_b (a b : Bar w m) : (a-b).b = a.b+b.b := rfl
private lemma mul_b (a b : Bar w m) : (a*b).b = a.b*b.b := rfl
private lemma num_b (a : ℕ) : (a : Bar w m).b = a := rfl
private lemma step_b (h a : ℕ) : (orderRun (w:=w) (m:=m) h a).b = h := by
  rw [orderRun,snap_eq]
  rfl

private def cap (h : ℕ) := 35175782154240000000*h^8
set_option maxHeartbeats 5000000 in
private lemma common_b (h a b : ℕ) :
    (common m h (orderRun (w:=w) (m:=m) h) a b).b = cap h := by
  simp only [common,combine,form,rawForm,softForm,quad,third,scale,ip,mv,swap,
    volume,build,times,blend,whisk,stir,sample,both,add_b,sub_b,mul_b,num_b,step_b,cap]
  ring

private lemma fitting (h : ℕ) (p : Bar w m)
    (hw : Nat.log2 (h^8)+72 ≤ w) (hb : p.b ≤ 24*cap h) : p.valid := by
  rw [Bar.valid,Nat.ble_eq,radix_eq]
  have h1 : h^8 < 2^(Nat.log2 (h^8)+1) := Nat.lt_log2_self
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  rw [show Nat.log2 (h^8)+72 = (Nat.log2 (h^8)+1)+71 by omega,pow_add]
  change 2*p.b+2 ≤ _
  unfold cap at hb
  norm_num
  omega

private lemma grid_b (r h a b : ℕ) : (gridPair (bits h) r h a b).valid := by
  refine fitting h _ (by unfold bits; omega) ?_
  simp only [gridPair,sumPair,slotPair,add_b,sub_b,common_b]
  omega

private lemma base_b (r h a b : ℕ) : (Meranti.gridPair (Meranti.bits h) r h a b).valid := by
  refine fitting h _ (by unfold Meranti.bits; omega) ?_
  simp only [Meranti.gridPair,Meranti.sumPair,Meranti.slotPair,add_b,sub_b,common_b]
  omega

end
end Linnik2.Meranti.Violet

namespace Linnik2.Butternut.Myrtle.Violet
open Meranti.Violet
private lemma full_b (r : ℕ) : (full r).valid := by
  refine fitting (stride r) _ (by unfold width; omega) ?_
  simp only [full,Meranti.Violet.thread,Meranti.Violet.valueAt,add_b,sub_b,common_b]
  omega
end Linnik2.Butternut.Myrtle.Violet

namespace Linnik2.Meranti.Violet
open Finset
open scoped BigOperators Classical
noncomputable section

variable {m r : ℕ}

private lemma swapFactor {r : ℕ} (hr : r % 3 ≠ 0) :
    ∃ z : ZMod (3*r), z*z = 1 ∧ z*3 = 3 ∧ z*r = -(r : ZMod (3*r)) := by
  have hd : 3 ∣ 2 + r*r := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mul_mod]
    have h : r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases h with h|h <;> rw [h]
  let a : ZMod (3*r) := r
  have hm : 3*a = 0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_self (3*r))
  have he : (2+a*a)*a = 0 := by
    have q := (ZMod.natCast_eq_zero_iff ((2+r*r)*r) (3*r)).mpr (Nat.mul_dvd_mul hd (dvd_refl r))
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using q
  refine ⟨1+a*a,?_,?_,?_⟩
  · rw [show (1+a*a)*(1+a*a) = 1+a*((2+a*a)*a) by ring,he,mul_zero,add_zero]
  · rw [show (1+a*a)*3 = 3+a*(3*a) by ring,hm,mul_zero,add_zero]
  · change (1+a*a)*a = -a
    rw [show (1+a*a)*a = (2+a*a)*a-a by ring,he,zero_sub]

private lemma swapExists {r : ℕ} (hr : r % 3 ≠ 0) :
    ∃ τ : Equiv.Perm (ZMod (3*r)), ∀ a : ℕ, 3 ∣ a → ∀ t,
      ((a+r:ℕ):ZMod (3*r))*τ t = ((a+2*r:ℕ):ZMod (3*r))*t := by
  obtain ⟨z,hz,h3,h1⟩ := swapFactor hr
  have hf : Function.Involutive (fun t => z*t) := by
    intro t
    change z*(z*t) = t
    rw [←mul_assoc,hz,one_mul]
  refine ⟨hf.toPerm _,?_⟩
  rintro _ ⟨b,rfl⟩ t
  change (((3*b+r:ℕ):ZMod (3*r))*(z*t)) = _
  have hm : 3*(r : ZMod (3*r)) = 0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_self (3*r))
  have h2 : -(r : ZMod (3*r)) = 2*r := by
    rw [show 2*(r : ZMod (3*r)) = 3*r-r by ring,hm,zero_sub]
  push_cast
  rw [mul_left_comm,←mul_assoc,mul_add,←mul_assoc,h3,h1,h2]

private def focus [NeZero m] (h : ℕ) (x : ZMod m) := both (walk x h 1) (walk (-x) h 1)

private lemma sample_focus [NeZero m] (h a : ℕ) (s : ZMod m) :
    sample m (fun v => walk v h s) a = focus h ((a:ZMod m)*s) := by
  change both (walk (((a % m:ℕ):ZMod m)) h s) (walk (reflAt m a) h s) = _
  rw [ZMod.natCast_mod,refl_cast]
  simp only [focus,walk,char,mul_one,mul_neg,neg_mul,mul_assoc]

private lemma exact_move [NeZero m] (h a b c d : ℕ) (s t : ZMod m)
    (ha : (a:ZMod m)*s = (c:ZMod m)*t) (hb : (b:ZMod m)*s = (d:ZMod m)*t) :
    exactCorr m h a b s = exactCorr m h c d t := by
  simp only [exactCorr,common,blend,sample_focus,Nat.cast_add,Nat.cast_mul,refl_cast,
    right_distrib,neg_mul,mul_assoc,ha,hb]

end
end Linnik2.Meranti.Violet

/- The already verified unequal table eliminates the three off-diagonal
   terms. Each shared conductor now needs just the two shifted diagonals. -/
namespace Linnik2.Meranti.Violet
open Finset
open scoped BigOperators Classical
noncomputable section
variable {w r h : ℕ}

private def spine (w m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ f a => snap (dub m a) (fun b => Nat.add (bead w b) (f b)))

private lemma spine_eq (w m h a : ℕ) : spine w m h a = trail w m h a := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    change snap (dub m a) (fun b => Nat.add (bead w b) (spine w m h b)) = _
    rw [snap_eq]
    simp only [ih,trail]

private def evalRun (w m h a : ℕ) : Bar w m :=
  snap a (fun t => ⟨Nat.mod (spine w m h t) (shelf w m),h⟩)

private lemma eval_eq (w m h : ℕ) : evalRun w m h = orderRun h := by
  funext a
  rw [evalRun,orderRun,snap_eq,snap_eq]
  simp only [spine_eq,exactRun]

private def strip (w r h a b : ℕ) : Bar w (3*r) :=
  let f := common (3*r) h (evalRun w (3*r) h)
  let j := f (a+r) (b+r)
  j + (if 3 ∣ a ∧ 3 ∣ b ∧ r % 3 ≠ 0 then j else f (a+2*r) (b+2*r))

private def stripPoint (r h a b : ℕ) [NeZero r] (t : ZMod (3*r)) :=
  exactCorr (3*r) h (a+r) (b+r) t + exactCorr (3*r) h (a+2*r) (b+2*r) t

private lemma strip_mean [NeZero r] [NeZero w] (a b : ℕ) (hv : (strip w r h a b).valid) :
    (𝔼 t, stripPoint r h a b t) = ((strip w r h a b).value:ℂ) := by
  have hA := corr_order (w:=w) (m:=3*r) h (a+r) (b+r)
  have hB := corr_order (w:=w) (m:=3*r) h (a+2*r) (b+2*r)
  by_cases e : 3 ∣ a ∧ 3 ∣ b ∧ r % 3 ≠ 0
  · obtain ⟨τ,ht⟩ := swapExists e.2.2
    have hm : (𝔼 t, exactCorr (3*r) h (a+2*r) (b+2*r) t) =
        𝔼 t, exactCorr (3*r) h (a+r) (b+r) t := by
      exact Fintype.expect_equiv τ _ _ fun t =>
        (exact_move _ _ _ _ _ _ _ (ht a e.1 t) (ht b e.2.1 t)).symm
    simp only [strip,eval_eq,ite_eq_left e] at hv ⊢
    simp only [stripPoint,expect_add_distrib,hm]
    rw [←expect_add_distrib]
    exact (hA.add hA).mean hv
  simp only [strip,eval_eq,ite_eq_right e] at hv ⊢
  exact (hA.add hB).mean hv

end
end Linnik2.Meranti.Violet

namespace Linnik2.Butternut.Myrtle.Violet
open Finset Meranti.Violet
open scoped BigOperators Classical
noncomputable section
variable {r : ℕ}

private def diag (r : ℕ) := strip (width r) r (stride r) 3 3

private lemma recover [NeZero r] (h : (full r).valid) (u : (Myrtle.full r).valid)
    (v : (diag r).valid) :
    (full r).value + 2*(Myrtle.full r).value = 3*(diag r).value := by
  let : NeZero (width r) := ⟨by unfold width; omega⟩
  have hd : (𝔼 t, stripPoint r (stride r) 3 3 t) = ((diag r).value:ℂ) :=
    strip_mean (w:=width r) (r:=r) (h:=stride r) 3 3 v
  apply Int.cast_injective (α:=ℂ)
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,←full_mean h,←Myrtle.full_mean u,←hd,
    mul_expect,mul_expect,←expect_add_distrib]
  refine expect_congr rfl fun t _ => ?_
  simp only [Meranti.Violet.target, Meranti.target, Meranti.Violet.valueAt, Meranti.valueAt,
    stripPoint,Int.cast_ofNat]
  ring

private def test (r : ℕ) :=
  ((diag r).valid &&
    (((3*r:ℕ):ℤ) * (3*(diag r).value) ==
      (tally scale rateBook r:ℤ) + 2*(tally scale Myrtle.rateBook r:ℤ))) &&
    (GBLin.AliasPack.divs r).all (fun d => rateBook d != 0)

private lemma test_ok (hr : legit r) (hL : Myrtle.rateBook r ≠ 0) (ht : test r) :
    matched rateBook r := by
  let : NeZero r := ⟨((GBLin.AliasPack.good_iff _).mp hr.1).2.1.pos.ne'⟩
  have hu := (Myrtle.all_valid Myrtle.bookBook (show chosen Myrtle.rateBook r from ⟨hr,hL⟩)).1
  simp only [test,Bool.and_eq_true,beq_iff_eq] at ht
  simp only [matched,Bool.and_eq_true,beq_iff_eq]
  refine ⟨⟨full_b r,?_⟩,ht.2⟩
  have e := ht.1.2
  rw [←recover (full_b r) hu.1 ht.1.1,←hu.2] at e
  linarith only [e]

private def check (r : ℕ) :=
  if (rateBook r != 0) && (r % 3 != 0) && GBLin.AliasPack.good r then
    if Myrtle.rateBook r = 0 then flag rateBook r else if test r then 0 else 1
  else 0

private lemma check_ok (r : ℕ) (hc : check r = 0) : flag rateBook r = 0 := by
  by_cases h : (rateBook r != 0) && (r % 3 != 0) && GBLin.AliasPack.good r
  · rw [check,ite_eq_left h] at hc
    by_cases hL : Myrtle.rateBook r = 0
    · rwa [ite_eq_left hL] at hc
    rw [ite_eq_right hL] at hc
    have ht : test r = true := by split at hc <;> simp_all
    simp only [Bool.and_eq_true,bne_iff_ne] at h
    have hr : legit r := ⟨h.2,Nat.prime_three.coprime_iff_not_dvd.mpr
      (fun hd => h.1.2 (Nat.mod_eq_zero_of_dvd hd))⟩
    simp [flag,h.1.1,h.1.2,h.2,test_ok hr hL ht]
  simp only [Bool.and_eq_true,bne_iff_ne] at h
  have e : ¬(GBLin.AliasPack.good r = true ∧ r % 3 ≠ 0 ∧ rateBook r ≠ 0) :=
    fun hu => h ⟨⟨hu.2.2,hu.2.1⟩,hu.1⟩
  simp only [flag,Bool.and_eq_true,bne_iff_ne,ite_eq_right_iff]
  intro a
  exact (e ⟨a.1.1,a.1.2,a.2⟩).elim

private def sweep : ℕ → ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ → ℕ)
  (fun _ => 0) (fun i f s => Nat.add (f s) (check (Nat.add s i)))

private lemma passed (s t : ℕ) (h : sweep (t-s) s = 0) : Certified rateBook s t := by
  have aux (n : ℕ) (hn : sweep n s = 0) : ∀ i < n, check (s+i) = 0 := by
    induction n with
    | zero => omega
    | succ n ih =>
      change sweep n s + check (s+n) = 0 at hn
      intro i hi
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e|e
      · subst i; omega
      exact ih (by omega) i e
  intro r hs ht
  apply check_ok
  simpa only [Nat.add_sub_of_le hs] using aux _ h (r-s) (by omega)

end
end Linnik2.Butternut.Myrtle.Violet


namespace Linnik2.Meranti.Violet
open Finset
open scoped BigOperators Classical
noncomputable section
variable {m h r i : ℕ} {u : ℤ}

private def band2 (r h a b : ℕ) := strip (bits h) r h (3*a) (3*b)
private def joined2 (m h : ℕ) (e : Label) :=
  band2 (e.modn*m) h (e.fst*m+e.modn) (e.snd*m+e.modn)
private def base2 (h : ℕ) (e : Label) := band2 e.modn h e.fst e.snd

private lemma grid2 [NeZero r] (a b : ℕ)
    (hv : (gridPair (bits h) r h a b).valid)
    (hu : (Meranti.gridPair (Meranti.bits h) r h a b).valid)
    (hd : (band2 r h a b).valid) :
    (gridPair (bits h) r h a b).value + 2*(Meranti.gridPair (Meranti.bits h) r h a b).value =
      6*(band2 r h a b).value := by
  let : NeZero (bits h) := ⟨by unfold bits; omega⟩
  let : NeZero (Meranti.bits h) := ⟨by unfold Meranti.bits; omega⟩
  have e : (𝔼 t, stripPoint r h (3*a) (3*b) t) = ((band2 r h a b).value:ℂ) :=
    strip_mean (w:=bits h) (r:=r) (h:=h) _ _ hd
  apply Int.cast_injective (α:=ℂ)
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,←grid_mean a b hv,←Meranti.grid_mean a b hu,
    ←e,mul_expect,mul_expect,←expect_add_distrib]
  refine expect_congr rfl fun t _ => ?_
  simp only [readPair,Meranti.readPair,sumPair,slotPair,Meranti.sumPair,
    Meranti.slotPair,stripPoint,Int.cast_ofNat]
  ring

private def check2 (m h : ℕ) (e : Label) (u v : ℤ) :=
  ((joined2 m h e).valid && (base2 h e).valid) &&
    (6*e.coeff*((m:ℤ)*(joined2 m h e).value-(base2 h e).value) == v+2*u)

private lemma pin [NeZero m] (old : Meranti.Interval m h i 1 u) (v : ℤ)
    (hv : check2 m h (key i) u v) : Interval m h i 1 v := by
  have hp := old (fun e => 3*(Meranti.units m h e:ℝ)) (fun _ _ => rfl)
  rw [sum_range_one,add_zero] at hp
  have hold : Meranti.units m h (key i) = u := by
    apply Int.cast_injective (α:=ℝ)
    linarith only [hp]
  set e := key i
  simp only [check2,Bool.and_eq_true,beq_iff_eq] at hv
  obtain ⟨⟨dj,dm⟩,eq⟩ := hv
  have hj : (joinedRate m h e).valid := grid_b _ _ _ _
  have hm : (margin h e).valid := grid_b _ _ _ _
  have uj : (Meranti.joinedRate m h e).valid := base_b _ _ _ _
  have um : (Meranti.margin h e).valid := base_b _ _ _ _
  have x := grid2 (r:=e.modn*m) (h:=h) (e.fst*m+e.modn) (e.snd*m+e.modn) hj uj dj
  have y := grid2 (r:=e.modn) (h:=h) e.fst e.snd hm um dm
  have rel : units m h e + 2*Meranti.units m h e =
      6*e.coeff*((m:ℤ)*(joined2 m h e).value-(base2 h e).value) := by
    unfold joined2 base2 units Meranti.units joinedRate margin Meranti.joinedRate Meranti.margin
    linear_combination e.coeff*m*x - e.coeff*y
  rw [hold,eq] at rel
  apply ticket
  change (sound m h e && (units m h e == v)) = true
  exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨hj,hm⟩,
    beq_iff_eq.mpr (add_right_cancel rel)⟩

end
end Linnik2.Meranti.Violet

namespace Linnik2.Butternut.Myrtle.Violet
noncomputable section

section
/- Ylines1 -/
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedBatch1 :
((((Certified rateBook 0 199) ∧
((Certified rateBook 199 271) ∧
(Certified rateBook 271 323))) ∧
(((Certified rateBook 323 367) ∧
(Certified rateBook 367 395)) ∧
((Certified rateBook 395 421) ∧
(Certified rateBook 421 451)))) ∧
((((Certified rateBook 451 479) ∧
(Certified rateBook 479 497)) ∧
((Certified rateBook 497 521) ∧
(Certified rateBook 521 569))) ∧
(((Certified rateBook 569 595) ∧
(Certified rateBook 595 643)) ∧
((Certified rateBook 643 689) ∧
(Certified rateBook 689 721))))) :=
⟨⟨⟨(passed 0 199 (by decide +kernel)),
⟨(passed 199 271 (by decide +kernel)),
(passed 271 323 (by decide +kernel))⟩⟩,
⟨⟨(passed 323 367 (by decide +kernel)),
(passed 367 395 (by decide +kernel))⟩,
⟨(passed 395 421 (by decide +kernel)),
(passed 421 451 (by decide +kernel))⟩⟩⟩,
⟨⟨⟨(passed 451 479 (by decide +kernel)),
(passed 479 497 (by decide +kernel))⟩,
⟨(passed 497 521 (by decide +kernel)),
(passed 521 569 (by decide +kernel))⟩⟩,
⟨⟨(passed 569 595 (by decide +kernel)),
(passed 595 643 (by decide +kernel))⟩,
⟨(passed 643 689 (by decide +kernel)),
(passed 689 721 (by decide +kernel))⟩⟩⟩⟩

theorem coupon0 : Certified rateBook 0 199 := verifiedBatch1.1.1.1
theorem coupon1 : Certified rateBook 199 271 := verifiedBatch1.1.1.2.1
theorem coupon2 : Certified rateBook 271 323 := verifiedBatch1.1.1.2.2
theorem coupon3 : Certified rateBook 323 367 := verifiedBatch1.1.2.1.1
theorem coupon4 : Certified rateBook 367 395 := verifiedBatch1.1.2.1.2
theorem coupon5 : Certified rateBook 395 421 := verifiedBatch1.1.2.2.1
theorem coupon6 : Certified rateBook 421 451 := verifiedBatch1.1.2.2.2
theorem coupon7 : Certified rateBook 451 479 := verifiedBatch1.2.1.1.1
theorem coupon8 : Certified rateBook 479 497 := verifiedBatch1.2.1.1.2
theorem coupon9 : Certified rateBook 497 521 := verifiedBatch1.2.1.2.1
theorem coupon10 : Certified rateBook 521 569 := verifiedBatch1.2.1.2.2
theorem coupon11 : Certified rateBook 569 595 := verifiedBatch1.2.2.1.1
theorem coupon12 : Certified rateBook 595 643 := verifiedBatch1.2.2.1.2
theorem coupon13 : Certified rateBook 643 689 := verifiedBatch1.2.2.2.1
theorem coupon14 : Certified rateBook 689 721 := verifiedBatch1.2.2.2.2

end
section
/- Ylines2 -/
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedBatch2 :
((((Certified rateBook 721 745) ∧
((Certified rateBook 745 785) ∧
(Certified rateBook 785 811))) ∧
(((Certified rateBook 811 889) ∧
(Certified rateBook 889 919)) ∧
((Certified rateBook 919 959) ∧
(Certified rateBook 959 979)))) ∧
((((Certified rateBook 979 1015) ∧
(Certified rateBook 1015 1049)) ∧
((Certified rateBook 1049 1099) ∧
(Certified rateBook 1099 1141))) ∧
(((Certified rateBook 1141 1163) ∧
(Certified rateBook 1163 1189)) ∧
((Certified rateBook 1189 1241) ∧
(Certified rateBook 1241 1255))))) :=
⟨⟨⟨(passed 721 745 (by decide +kernel)),
⟨(passed 745 785 (by decide +kernel)),
(passed 785 811 (by decide +kernel))⟩⟩,
⟨⟨(passed 811 889 (by decide +kernel)),
(passed 889 919 (by decide +kernel))⟩,
⟨(passed 919 959 (by decide +kernel)),
(passed 959 979 (by decide +kernel))⟩⟩⟩,
⟨⟨⟨(passed 979 1015 (by decide +kernel)),
(passed 1015 1049 (by decide +kernel))⟩,
⟨(passed 1049 1099 (by decide +kernel)),
(passed 1099 1141 (by decide +kernel))⟩⟩,
⟨⟨(passed 1141 1163 (by decide +kernel)),
(passed 1163 1189 (by decide +kernel))⟩,
⟨(passed 1189 1241 (by decide +kernel)),
(passed 1241 1255 (by decide +kernel))⟩⟩⟩⟩

theorem coupon15 : Certified rateBook 721 745 := verifiedBatch2.1.1.1
theorem coupon16 : Certified rateBook 745 785 := verifiedBatch2.1.1.2.1
theorem coupon17 : Certified rateBook 785 811 := verifiedBatch2.1.1.2.2
theorem coupon18 : Certified rateBook 811 889 := verifiedBatch2.1.2.1.1
theorem coupon19 : Certified rateBook 889 919 := verifiedBatch2.1.2.1.2
theorem coupon20 : Certified rateBook 919 959 := verifiedBatch2.1.2.2.1
theorem coupon21 : Certified rateBook 959 979 := verifiedBatch2.1.2.2.2
theorem coupon22 : Certified rateBook 979 1015 := verifiedBatch2.2.1.1.1
theorem coupon23 : Certified rateBook 1015 1049 := verifiedBatch2.2.1.1.2
theorem coupon24 : Certified rateBook 1049 1099 := verifiedBatch2.2.1.2.1
theorem coupon25 : Certified rateBook 1099 1141 := verifiedBatch2.2.1.2.2
theorem coupon26 : Certified rateBook 1141 1163 := verifiedBatch2.2.2.1.1
theorem coupon27 : Certified rateBook 1163 1189 := verifiedBatch2.2.2.1.2
theorem coupon28 : Certified rateBook 1189 1241 := verifiedBatch2.2.2.2.1
theorem coupon29 : Certified rateBook 1241 1255 := verifiedBatch2.2.2.2.2

end
section
/- Ylines3 -/
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedBatch3 :
((((Certified rateBook 1255 1273) ∧
((Certified rateBook 1273 1333) ∧
(Certified rateBook 1333 1393))) ∧
(((Certified rateBook 1393 1417) ∧
(Certified rateBook 1417 1463)) ∧
((Certified rateBook 1463 1505) ∧
(Certified rateBook 1505 1565)))) ∧
((((Certified rateBook 1565 1649) ∧
(Certified rateBook 1649 1657)) ∧
((Certified rateBook 1657 1705) ∧
(Certified rateBook 1705 1765))) ∧
(((Certified rateBook 1765 1801) ∧
(Certified rateBook 1801 1891)) ∧
((Certified rateBook 1891 1963) ∧
(Certified rateBook 1963 2047))))) :=
⟨⟨⟨(passed 1255 1273 (by decide +kernel)),
⟨(passed 1273 1333 (by decide +kernel)),
(passed 1333 1393 (by decide +kernel))⟩⟩,
⟨⟨(passed 1393 1417 (by decide +kernel)),
(passed 1417 1463 (by decide +kernel))⟩,
⟨(passed 1463 1505 (by decide +kernel)),
(passed 1505 1565 (by decide +kernel))⟩⟩⟩,
⟨⟨⟨(passed 1565 1649 (by decide +kernel)),
(passed 1649 1657 (by decide +kernel))⟩,
⟨(passed 1657 1705 (by decide +kernel)),
(passed 1705 1765 (by decide +kernel))⟩⟩,
⟨⟨(passed 1765 1801 (by decide +kernel)),
(passed 1801 1891 (by decide +kernel))⟩,
⟨(passed 1891 1963 (by decide +kernel)),
(passed 1963 2047 (by decide +kernel))⟩⟩⟩⟩

theorem coupon30 : Certified rateBook 1255 1273 := verifiedBatch3.1.1.1
theorem coupon31 : Certified rateBook 1273 1333 := verifiedBatch3.1.1.2.1
theorem coupon32 : Certified rateBook 1333 1393 := verifiedBatch3.1.1.2.2
theorem coupon33 : Certified rateBook 1393 1417 := verifiedBatch3.1.2.1.1
theorem coupon34 : Certified rateBook 1417 1463 := verifiedBatch3.1.2.1.2
theorem coupon35 : Certified rateBook 1463 1505 := verifiedBatch3.1.2.2.1
theorem coupon36 : Certified rateBook 1505 1565 := verifiedBatch3.1.2.2.2
theorem coupon37 : Certified rateBook 1565 1649 := verifiedBatch3.2.1.1.1
theorem coupon38 : Certified rateBook 1649 1657 := verifiedBatch3.2.1.1.2
theorem coupon39 : Certified rateBook 1657 1705 := verifiedBatch3.2.1.2.1
theorem coupon40 : Certified rateBook 1705 1765 := verifiedBatch3.2.1.2.2
theorem coupon41 : Certified rateBook 1765 1801 := verifiedBatch3.2.2.1.1
theorem coupon42 : Certified rateBook 1801 1891 := verifiedBatch3.2.2.1.2
theorem coupon43 : Certified rateBook 1891 1963 := verifiedBatch3.2.2.2.1
theorem coupon44 : Certified rateBook 1963 2047 := verifiedBatch3.2.2.2.2

end
section
/- Ylines4 -/
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedBatch4 :
(((((Certified rateBook 2047 2113) ∧
(Certified rateBook 2113 2149)) ∧
((Certified rateBook 2149 2165) ∧
(Certified rateBook 2165 2261))) ∧
(((Certified rateBook 2261 2317) ∧
(Certified rateBook 2317 2359)) ∧
((Certified rateBook 2359 2465) ∧
(Certified rateBook 2465 2555)))) ∧
((((Certified rateBook 2555 2665) ∧
(Certified rateBook 2665 2731)) ∧
((Certified rateBook 2731 2795) ∧
(Certified rateBook 2795 3031))) ∧
(((Certified rateBook 3031 3133) ∧
(Certified rateBook 3133 3277)) ∧
((Certified rateBook 3277 3355) ∧
(Certified rateBook 3355 3367))))) :=
⟨⟨⟨⟨(passed 2047 2113 (by decide +kernel)),
(passed 2113 2149 (by decide +kernel))⟩,
⟨(passed 2149 2165 (by decide +kernel)),
(passed 2165 2261 (by decide +kernel))⟩⟩,
⟨⟨(passed 2261 2317 (by decide +kernel)),
(passed 2317 2359 (by decide +kernel))⟩,
⟨(passed 2359 2465 (by decide +kernel)),
(passed 2465 2555 (by decide +kernel))⟩⟩⟩,
⟨⟨⟨(passed 2555 2665 (by decide +kernel)),
(passed 2665 2731 (by decide +kernel))⟩,
⟨(passed 2731 2795 (by decide +kernel)),
(passed 2795 3031 (by decide +kernel))⟩⟩,
⟨⟨(passed 3031 3133 (by decide +kernel)),
(passed 3133 3277 (by decide +kernel))⟩,
⟨(passed 3277 3355 (by decide +kernel)),
(passed 3355 3367 (by decide +kernel))⟩⟩⟩⟩

theorem coupon45 : Certified rateBook 2047 2113 := verifiedBatch4.1.1.1.1
theorem coupon46 : Certified rateBook 2113 2149 := verifiedBatch4.1.1.1.2
theorem coupon47 : Certified rateBook 2149 2165 := verifiedBatch4.1.1.2.1
theorem coupon48 : Certified rateBook 2165 2261 := verifiedBatch4.1.1.2.2
theorem coupon49 : Certified rateBook 2261 2317 := verifiedBatch4.1.2.1.1
theorem coupon50 : Certified rateBook 2317 2359 := verifiedBatch4.1.2.1.2
theorem coupon51 : Certified rateBook 2359 2465 := verifiedBatch4.1.2.2.1
theorem coupon52 : Certified rateBook 2465 2555 := verifiedBatch4.1.2.2.2
theorem coupon53 : Certified rateBook 2555 2665 := verifiedBatch4.2.1.1.1
theorem coupon54 : Certified rateBook 2665 2731 := verifiedBatch4.2.1.1.2
theorem coupon55 : Certified rateBook 2731 2795 := verifiedBatch4.2.1.2.1
theorem coupon56 : Certified rateBook 2795 3031 := verifiedBatch4.2.1.2.2
theorem coupon57 : Certified rateBook 3031 3133 := verifiedBatch4.2.2.1.1
theorem coupon58 : Certified rateBook 3133 3277 := verifiedBatch4.2.2.1.2
theorem coupon59 : Certified rateBook 3277 3355 := verifiedBatch4.2.2.2.1
theorem coupon60 : Certified rateBook 3355 3367 := verifiedBatch4.2.2.2.2

end
section
/- Ylines5 -/
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedBatch5 :
((((((Certified rateBook 3367 3415) ∧
((Certified rateBook 3415 3515) ∧
(Certified rateBook 3515 3655))) ∧
(((Certified rateBook 3655 3815) ∧
(Certified rateBook 3815 4033)) ∧
((Certified rateBook 4033 4051) ∧
(Certified rateBook 4051 4097)))) ∧
(((Certified rateBook 4097 4353) ∧
((Certified rateBook 4353 4445) ∧
(Certified rateBook 4445 4681))) ∧
(((Certified rateBook 4681 4745) ∧
(Certified rateBook 4745 4859)) ∧
((Certified rateBook 4859 4921) ∧
(Certified rateBook 4921 5177))))) ∧
((((Certified rateBook 5177 5433) ∧
((Certified rateBook 5433 5689) ∧
(Certified rateBook 5689 5945))) ∧
(((Certified rateBook 5945 6201) ∧
(Certified rateBook 6201 6355)) ∧
((Certified rateBook 6355 6611) ∧
(Certified rateBook 6611 6867)))) ∧
((((Certified rateBook 6867 7123) ∧
(Certified rateBook 7123 7379)) ∧
((Certified rateBook 7379 7635) ∧
(Certified rateBook 7635 7891))) ∧
(((Certified rateBook 7891 8147) ∧
(Certified rateBook 8147 8403)) ∧
((Certified rateBook 8403 8659) ∧
(Certified rateBook 8659 8915)))))) ∧
(((((Certified rateBook 8915 9171) ∧
((Certified rateBook 9171 9427) ∧
(Certified rateBook 9427 9683))) ∧
(((Certified rateBook 9683 9939) ∧
(Certified rateBook 9939 10195)) ∧
((Certified rateBook 10195 10451) ∧
(Certified rateBook 10451 10707)))) ∧
((((Certified rateBook 10707 10963) ∧
(Certified rateBook 10963 11219)) ∧
((Certified rateBook 11219 11475) ∧
(Certified rateBook 11475 11731))) ∧
(((Certified rateBook 11731 11987) ∧
(Certified rateBook 11987 12243)) ∧
((Certified rateBook 12243 12499) ∧
(Certified rateBook 12499 12755))))) ∧
((((Certified rateBook 12755 13011) ∧
((Certified rateBook 13011 13267) ∧
(Certified rateBook 13267 13523))) ∧
(((Certified rateBook 13523 13779) ∧
(Certified rateBook 13779 14035)) ∧
((Certified rateBook 14035 14291) ∧
(Certified rateBook 14291 14547)))) ∧
((((Certified rateBook 14547 14803) ∧
(Certified rateBook 14803 15059)) ∧
((Certified rateBook 15059 15315) ∧
(Certified rateBook 15315 15571))) ∧
(((Certified rateBook 15571 15827) ∧
(Certified rateBook 15827 16083)) ∧
((Certified rateBook 16083 16339) ∧
(Certified rateBook 16339 16384))))))) :=
⟨⟨⟨⟨⟨(passed 3367 3415 (by decide +kernel)),
⟨(passed 3415 3515 (by decide +kernel)),
(passed 3515 3655 (by decide +kernel))⟩⟩,
⟨⟨(passed 3655 3815 (by decide +kernel)),
(passed 3815 4033 (by decide +kernel))⟩,
⟨(passed 4033 4051 (by decide +kernel)),
(passed 4051 4097 (by decide +kernel))⟩⟩⟩,
⟨⟨(passed 4097 4353 (by decide +kernel)),
⟨(passed 4353 4445 (by decide +kernel)),
(passed 4445 4681 (by decide +kernel))⟩⟩,
⟨⟨(passed 4681 4745 (by decide +kernel)),
(passed 4745 4859 (by decide +kernel))⟩,
⟨(passed 4859 4921 (by decide +kernel)),
(passed 4921 5177 (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(passed 5177 5433 (by decide +kernel)),
⟨(passed 5433 5689 (by decide +kernel)),
(passed 5689 5945 (by decide +kernel))⟩⟩,
⟨⟨(passed 5945 6201 (by decide +kernel)),
(passed 6201 6355 (by decide +kernel))⟩,
⟨(passed 6355 6611 (by decide +kernel)),
(passed 6611 6867 (by decide +kernel))⟩⟩⟩,
⟨⟨⟨(passed 6867 7123 (by decide +kernel)),
(passed 7123 7379 (by decide +kernel))⟩,
⟨(passed 7379 7635 (by decide +kernel)),
(passed 7635 7891 (by decide +kernel))⟩⟩,
⟨⟨(passed 7891 8147 (by decide +kernel)),
(passed 8147 8403 (by decide +kernel))⟩,
⟨(passed 8403 8659 (by decide +kernel)),
(passed 8659 8915 (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(passed 8915 9171 (by decide +kernel)),
⟨(passed 9171 9427 (by decide +kernel)),
(passed 9427 9683 (by decide +kernel))⟩⟩,
⟨⟨(passed 9683 9939 (by decide +kernel)),
(passed 9939 10195 (by decide +kernel))⟩,
⟨(passed 10195 10451 (by decide +kernel)),
(passed 10451 10707 (by decide +kernel))⟩⟩⟩,
⟨⟨⟨(passed 10707 10963 (by decide +kernel)),
(passed 10963 11219 (by decide +kernel))⟩,
⟨(passed 11219 11475 (by decide +kernel)),
(passed 11475 11731 (by decide +kernel))⟩⟩,
⟨⟨(passed 11731 11987 (by decide +kernel)),
(passed 11987 12243 (by decide +kernel))⟩,
⟨(passed 12243 12499 (by decide +kernel)),
(passed 12499 12755 (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(passed 12755 13011 (by decide +kernel)),
⟨(passed 13011 13267 (by decide +kernel)),
(passed 13267 13523 (by decide +kernel))⟩⟩,
⟨⟨(passed 13523 13779 (by decide +kernel)),
(passed 13779 14035 (by decide +kernel))⟩,
⟨(passed 14035 14291 (by decide +kernel)),
(passed 14291 14547 (by decide +kernel))⟩⟩⟩,
⟨⟨⟨(passed 14547 14803 (by decide +kernel)),
(passed 14803 15059 (by decide +kernel))⟩,
⟨(passed 15059 15315 (by decide +kernel)),
(passed 15315 15571 (by decide +kernel))⟩⟩,
⟨⟨(passed 15571 15827 (by decide +kernel)),
(passed 15827 16083 (by decide +kernel))⟩,
⟨(passed 16083 16339 (by decide +kernel)),
(passed 16339 16384 (by decide +kernel))⟩⟩⟩⟩⟩⟩

theorem coupon61 : Certified rateBook 3367 3415 := verifiedBatch5.1.1.1.1.1
theorem coupon62 : Certified rateBook 3415 3515 := verifiedBatch5.1.1.1.1.2.1
theorem coupon63 : Certified rateBook 3515 3655 := verifiedBatch5.1.1.1.1.2.2
theorem coupon64 : Certified rateBook 3655 3815 := verifiedBatch5.1.1.1.2.1.1
theorem coupon65 : Certified rateBook 3815 4033 := verifiedBatch5.1.1.1.2.1.2
theorem coupon66 : Certified rateBook 4033 4051 := verifiedBatch5.1.1.1.2.2.1
theorem coupon67 : Certified rateBook 4051 4097 := verifiedBatch5.1.1.1.2.2.2
theorem coupon68 : Certified rateBook 4097 4353 := verifiedBatch5.1.1.2.1.1
theorem coupon69 : Certified rateBook 4353 4445 := verifiedBatch5.1.1.2.1.2.1
theorem coupon70 : Certified rateBook 4445 4681 := verifiedBatch5.1.1.2.1.2.2
theorem coupon71 : Certified rateBook 4681 4745 := verifiedBatch5.1.1.2.2.1.1
theorem coupon72 : Certified rateBook 4745 4859 := verifiedBatch5.1.1.2.2.1.2
theorem coupon73 : Certified rateBook 4859 4921 := verifiedBatch5.1.1.2.2.2.1
theorem coupon74 : Certified rateBook 4921 5177 := verifiedBatch5.1.1.2.2.2.2
theorem coupon75 : Certified rateBook 5177 5433 := verifiedBatch5.1.2.1.1.1
theorem coupon76 : Certified rateBook 5433 5689 := verifiedBatch5.1.2.1.1.2.1
theorem coupon77 : Certified rateBook 5689 5945 := verifiedBatch5.1.2.1.1.2.2
theorem coupon78 : Certified rateBook 5945 6201 := verifiedBatch5.1.2.1.2.1.1
theorem coupon79 : Certified rateBook 6201 6355 := verifiedBatch5.1.2.1.2.1.2
theorem coupon80 : Certified rateBook 6355 6611 := verifiedBatch5.1.2.1.2.2.1
theorem coupon81 : Certified rateBook 6611 6867 := verifiedBatch5.1.2.1.2.2.2
theorem coupon82 : Certified rateBook 6867 7123 := verifiedBatch5.1.2.2.1.1.1
theorem coupon83 : Certified rateBook 7123 7379 := verifiedBatch5.1.2.2.1.1.2
theorem coupon84 : Certified rateBook 7379 7635 := verifiedBatch5.1.2.2.1.2.1
theorem coupon85 : Certified rateBook 7635 7891 := verifiedBatch5.1.2.2.1.2.2
theorem coupon86 : Certified rateBook 7891 8147 := verifiedBatch5.1.2.2.2.1.1
theorem coupon87 : Certified rateBook 8147 8403 := verifiedBatch5.1.2.2.2.1.2
theorem coupon88 : Certified rateBook 8403 8659 := verifiedBatch5.1.2.2.2.2.1
theorem coupon89 : Certified rateBook 8659 8915 := verifiedBatch5.1.2.2.2.2.2
theorem coupon90 : Certified rateBook 8915 9171 := verifiedBatch5.2.1.1.1.1
theorem coupon91 : Certified rateBook 9171 9427 := verifiedBatch5.2.1.1.1.2.1
theorem coupon92 : Certified rateBook 9427 9683 := verifiedBatch5.2.1.1.1.2.2
theorem coupon93 : Certified rateBook 9683 9939 := verifiedBatch5.2.1.1.2.1.1
theorem coupon94 : Certified rateBook 9939 10195 := verifiedBatch5.2.1.1.2.1.2
theorem coupon95 : Certified rateBook 10195 10451 := verifiedBatch5.2.1.1.2.2.1
theorem coupon96 : Certified rateBook 10451 10707 := verifiedBatch5.2.1.1.2.2.2
theorem coupon97 : Certified rateBook 10707 10963 := verifiedBatch5.2.1.2.1.1.1
theorem coupon98 : Certified rateBook 10963 11219 := verifiedBatch5.2.1.2.1.1.2
theorem coupon99 : Certified rateBook 11219 11475 := verifiedBatch5.2.1.2.1.2.1
theorem coupon100 : Certified rateBook 11475 11731 := verifiedBatch5.2.1.2.1.2.2
theorem coupon101 : Certified rateBook 11731 11987 := verifiedBatch5.2.1.2.2.1.1
theorem coupon102 : Certified rateBook 11987 12243 := verifiedBatch5.2.1.2.2.1.2
theorem coupon103 : Certified rateBook 12243 12499 := verifiedBatch5.2.1.2.2.2.1
theorem coupon104 : Certified rateBook 12499 12755 := verifiedBatch5.2.1.2.2.2.2
theorem coupon105 : Certified rateBook 12755 13011 := verifiedBatch5.2.2.1.1.1
theorem coupon106 : Certified rateBook 13011 13267 := verifiedBatch5.2.2.1.1.2.1
theorem coupon107 : Certified rateBook 13267 13523 := verifiedBatch5.2.2.1.1.2.2
theorem coupon108 : Certified rateBook 13523 13779 := verifiedBatch5.2.2.1.2.1.1
theorem coupon109 : Certified rateBook 13779 14035 := verifiedBatch5.2.2.1.2.1.2
theorem coupon110 : Certified rateBook 14035 14291 := verifiedBatch5.2.2.1.2.2.1
theorem coupon111 : Certified rateBook 14291 14547 := verifiedBatch5.2.2.1.2.2.2
theorem coupon112 : Certified rateBook 14547 14803 := verifiedBatch5.2.2.2.1.1.1
theorem coupon113 : Certified rateBook 14803 15059 := verifiedBatch5.2.2.2.1.1.2
theorem coupon114 : Certified rateBook 15059 15315 := verifiedBatch5.2.2.2.1.2.1
theorem coupon115 : Certified rateBook 15315 15571 := verifiedBatch5.2.2.2.1.2.2
theorem coupon116 : Certified rateBook 15571 15827 := verifiedBatch5.2.2.2.2.1.1
theorem coupon117 : Certified rateBook 15827 16083 := verifiedBatch5.2.2.2.2.1.2
theorem coupon118 : Certified rateBook 16083 16339 := verifiedBatch5.2.2.2.2.2.1
theorem coupon119 : Certified rateBook 16339 16384 := verifiedBatch5.2.2.2.2.2.2

end
end
end Linnik2.Butternut.Myrtle.Violet

namespace Linnik2.Meranti.Violet
noncomputable section

section
/- Yrun11 -/
theorem period11 : Aligned 11 60 := by
  constructor <;> decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedRows11 :
((((((Interval 11 60 0 1 (697853087796396583329516748800000)) ∧
(Interval 11 60 1 1 (-233375465413672405660650700800000))) ∧
((Interval 11 60 2 1 (65586684459835118614531276800000)) ∧
(Interval 11 60 3 1 (43000409177834428514068070400000)))) ∧
(((Interval 11 60 4 1 (23465531655427761358818508800000)) ∧
(Interval 11 60 5 1 (-82808888519529260157763584000000))) ∧
((Interval 11 60 6 1 (27007111712469342018443673600000)) ∧
((Interval 11 60 7 1 (10881288830537746028376883200000)) ∧
(Interval 11 60 8 1 (11251008464070141185045299200000)))))) ∧
((((Interval 11 60 9 1 (5570501580729669757855334400000)) ∧
(Interval 11 60 10 1 (-8941588713167525121097728000000))) ∧
((Interval 11 60 11 1 (2766445821826677784077926400000)) ∧
(Interval 11 60 12 1 (-217598534998569928831795200000)))) ∧
(((Interval 11 60 13 1 (-224089525338120096369868800000)) ∧
(Interval 11 60 14 1 (-237733406929932176483942400000))) ∧
((Interval 11 60 15 1 (1215254639410679850939187200000)) ∧
((Interval 11 60 16 1 (654072238577358493817241600000)) ∧
(Interval 11 60 17 1 (1647525255855725230424064000000))))))) ∧
(((((Interval 11 60 18 1 (1806036383263103699543654400000)) ∧
(Interval 11 60 19 1 (1214357603470088967762739200000))) ∧
((Interval 11 60 20 1 (1286187515730835252287897600000)) ∧
(Interval 11 60 21 1 (-222747595323715978946150400000)))) ∧
(((Interval 11 60 22 1 (1798125031067261406806016000000)) ∧
(Interval 11 60 23 1 (-9829565681118006792211660800000))) ∧
((Interval 11 60 24 1 (-224087998443101208811929600000)) ∧
((Interval 11 60 25 1 (-243839631611509716654489600000)) ∧
(Interval 11 60 26 1 (1205539839097427735661772800000)))))) ∧
((((Interval 11 60 27 1 (-9881233063628643105767424000000)) ∧
(Interval 11 60 28 1 (-217295756974362529470873600000))) ∧
((Interval 11 60 29 1 (1176567419536864647000883200000)) ∧
(Interval 11 60 30 1 (1360436880853746059732582400000)))) ∧
(((Interval 11 60 31 1 (1647525255855725230424064000000)) ∧
(Interval 11 60 32 1 (977083808793159734290022400000))) ∧
((Interval 11 60 33 1 (1177406932060325920584499200000)) ∧
((Interval 11 60 34 1 (-123664181223533523134054400000)) ∧
(Interval 11 60 35 1 (-8941588713167525121097728000000)))))))) :=
⟨⟨⟨⟨⟨(pin Meranti.row11_0 (697853087796396583329516748800000) (by decide +kernel)),
(pin Meranti.row11_1 (-233375465413672405660650700800000) (by decide +kernel))⟩,
⟨(pin Meranti.row11_2 (65586684459835118614531276800000) (by decide +kernel)),
(pin Meranti.row11_3 (43000409177834428514068070400000) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row11_4 (23465531655427761358818508800000) (by decide +kernel)),
(pin Meranti.row11_5 (-82808888519529260157763584000000) (by decide +kernel))⟩,
⟨(pin Meranti.row11_6 (27007111712469342018443673600000) (by decide +kernel)),
⟨(pin Meranti.row11_7 (10881288830537746028376883200000) (by decide +kernel)),
(pin Meranti.row11_8 (11251008464070141185045299200000) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(pin Meranti.row11_9 (5570501580729669757855334400000) (by decide +kernel)),
(pin Meranti.row11_10 (-8941588713167525121097728000000) (by decide +kernel))⟩,
⟨(pin Meranti.row11_11 (2766445821826677784077926400000) (by decide +kernel)),
(pin Meranti.row11_12 (-217598534998569928831795200000) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row11_13 (-224089525338120096369868800000) (by decide +kernel)),
(pin Meranti.row11_14 (-237733406929932176483942400000) (by decide +kernel))⟩,
⟨(pin Meranti.row11_15 (1215254639410679850939187200000) (by decide +kernel)),
⟨(pin Meranti.row11_16 (654072238577358493817241600000) (by decide +kernel)),
(pin Meranti.row11_17 (1647525255855725230424064000000) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(pin Meranti.row11_18 (1806036383263103699543654400000) (by decide +kernel)),
(pin Meranti.row11_19 (1214357603470088967762739200000) (by decide +kernel))⟩,
⟨(pin Meranti.row11_20 (1286187515730835252287897600000) (by decide +kernel)),
(pin Meranti.row11_21 (-222747595323715978946150400000) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row11_22 (1798125031067261406806016000000) (by decide +kernel)),
(pin Meranti.row11_23 (-9829565681118006792211660800000) (by decide +kernel))⟩,
⟨(pin Meranti.row11_24 (-224087998443101208811929600000) (by decide +kernel)),
⟨(pin Meranti.row11_25 (-243839631611509716654489600000) (by decide +kernel)),
(pin Meranti.row11_26 (1205539839097427735661772800000) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(pin Meranti.row11_27 (-9881233063628643105767424000000) (by decide +kernel)),
(pin Meranti.row11_28 (-217295756974362529470873600000) (by decide +kernel))⟩,
⟨(pin Meranti.row11_29 (1176567419536864647000883200000) (by decide +kernel)),
(pin Meranti.row11_30 (1360436880853746059732582400000) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row11_31 (1647525255855725230424064000000) (by decide +kernel)),
(pin Meranti.row11_32 (977083808793159734290022400000) (by decide +kernel))⟩,
⟨(pin Meranti.row11_33 (1177406932060325920584499200000) (by decide +kernel)),
⟨(pin Meranti.row11_34 (-123664181223533523134054400000) (by decide +kernel)),
(pin Meranti.row11_35 (-8941588713167525121097728000000) (by decide +kernel))⟩⟩⟩⟩⟩⟩

theorem row11_0 : Interval 11 60 0 1 (697853087796396583329516748800000) := verifiedRows11.1.1.1.1.1
theorem row11_1 : Interval 11 60 1 1 (-233375465413672405660650700800000) := verifiedRows11.1.1.1.1.2
theorem row11_2 : Interval 11 60 2 1 (65586684459835118614531276800000) := verifiedRows11.1.1.1.2.1
theorem row11_3 : Interval 11 60 3 1 (43000409177834428514068070400000) := verifiedRows11.1.1.1.2.2
theorem row11_4 : Interval 11 60 4 1 (23465531655427761358818508800000) := verifiedRows11.1.1.2.1.1
theorem row11_5 : Interval 11 60 5 1 (-82808888519529260157763584000000) := verifiedRows11.1.1.2.1.2
theorem row11_6 : Interval 11 60 6 1 (27007111712469342018443673600000) := verifiedRows11.1.1.2.2.1
theorem row11_7 : Interval 11 60 7 1 (10881288830537746028376883200000) := verifiedRows11.1.1.2.2.2.1
theorem row11_8 : Interval 11 60 8 1 (11251008464070141185045299200000) := verifiedRows11.1.1.2.2.2.2
theorem row11_9 : Interval 11 60 9 1 (5570501580729669757855334400000) := verifiedRows11.1.2.1.1.1
theorem row11_10 : Interval 11 60 10 1 (-8941588713167525121097728000000) := verifiedRows11.1.2.1.1.2
theorem row11_11 : Interval 11 60 11 1 (2766445821826677784077926400000) := verifiedRows11.1.2.1.2.1
theorem row11_12 : Interval 11 60 12 1 (-217598534998569928831795200000) := verifiedRows11.1.2.1.2.2
theorem row11_13 : Interval 11 60 13 1 (-224089525338120096369868800000) := verifiedRows11.1.2.2.1.1
theorem row11_14 : Interval 11 60 14 1 (-237733406929932176483942400000) := verifiedRows11.1.2.2.1.2
theorem row11_15 : Interval 11 60 15 1 (1215254639410679850939187200000) := verifiedRows11.1.2.2.2.1
theorem row11_16 : Interval 11 60 16 1 (654072238577358493817241600000) := verifiedRows11.1.2.2.2.2.1
theorem row11_17 : Interval 11 60 17 1 (1647525255855725230424064000000) := verifiedRows11.1.2.2.2.2.2
theorem row11_18 : Interval 11 60 18 1 (1806036383263103699543654400000) := verifiedRows11.2.1.1.1.1
theorem row11_19 : Interval 11 60 19 1 (1214357603470088967762739200000) := verifiedRows11.2.1.1.1.2
theorem row11_20 : Interval 11 60 20 1 (1286187515730835252287897600000) := verifiedRows11.2.1.1.2.1
theorem row11_21 : Interval 11 60 21 1 (-222747595323715978946150400000) := verifiedRows11.2.1.1.2.2
theorem row11_22 : Interval 11 60 22 1 (1798125031067261406806016000000) := verifiedRows11.2.1.2.1.1
theorem row11_23 : Interval 11 60 23 1 (-9829565681118006792211660800000) := verifiedRows11.2.1.2.1.2
theorem row11_24 : Interval 11 60 24 1 (-224087998443101208811929600000) := verifiedRows11.2.1.2.2.1
theorem row11_25 : Interval 11 60 25 1 (-243839631611509716654489600000) := verifiedRows11.2.1.2.2.2.1
theorem row11_26 : Interval 11 60 26 1 (1205539839097427735661772800000) := verifiedRows11.2.1.2.2.2.2
theorem row11_27 : Interval 11 60 27 1 (-9881233063628643105767424000000) := verifiedRows11.2.2.1.1.1
theorem row11_28 : Interval 11 60 28 1 (-217295756974362529470873600000) := verifiedRows11.2.2.1.1.2
theorem row11_29 : Interval 11 60 29 1 (1176567419536864647000883200000) := verifiedRows11.2.2.1.2.1
theorem row11_30 : Interval 11 60 30 1 (1360436880853746059732582400000) := verifiedRows11.2.2.1.2.2
theorem row11_31 : Interval 11 60 31 1 (1647525255855725230424064000000) := verifiedRows11.2.2.2.1.1
theorem row11_32 : Interval 11 60 32 1 (977083808793159734290022400000) := verifiedRows11.2.2.2.1.2
theorem row11_33 : Interval 11 60 33 1 (1177406932060325920584499200000) := verifiedRows11.2.2.2.2.1
theorem row11_34 : Interval 11 60 34 1 (-123664181223533523134054400000) := verifiedRows11.2.2.2.2.2.1
theorem row11_35 : Interval 11 60 35 1 (-8941588713167525121097728000000) := verifiedRows11.2.2.2.2.2.2
theorem amount11 : Interval 11 60 0 36 549058801567573559702716416000000 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row11_0 row11_1) (stackTickets row11_2 row11_3)) (stackTickets (stackTickets row11_4 row11_5) (stackTickets row11_6 (stackTickets row11_7 row11_8)))) (stackTickets (stackTickets (stackTickets row11_9 row11_10) (stackTickets row11_11 row11_12)) (stackTickets (stackTickets row11_13 row11_14) (stackTickets row11_15 (stackTickets row11_16 row11_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row11_18 row11_19) (stackTickets row11_20 row11_21)) (stackTickets (stackTickets row11_22 row11_23) (stackTickets row11_24 (stackTickets row11_25 row11_26)))) (stackTickets (stackTickets (stackTickets row11_27 row11_28) (stackTickets row11_29 row11_30)) (stackTickets (stackTickets row11_31 row11_32) (stackTickets row11_33 (stackTickets row11_34 row11_35))))))

end
section
/- Yrun13 -/
theorem period13 : Aligned 13 12 := by
  constructor <;> decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedRows13 :
((((((Interval 13 12 0 1 (1166827030634195205488640000)) ∧
(Interval 13 12 1 1 (-809012236175106648393646080))) ∧
((Interval 13 12 2 1 (772085818717576169584066560)) ∧
(Interval 13 12 3 1 (200430706392247953386373120)))) ∧
(((Interval 13 12 4 1 (68443651079764128143769600)) ∧
(Interval 13 12 5 1 (-350811387432298187398840320))) ∧
((Interval 13 12 6 1 (589759584207635623182336000)) ∧
((Interval 13 12 7 1 (69738369916357549322403840)) ∧
(Interval 13 12 8 1 (64039531483822142584258560)))))) ∧
((((Interval 13 12 9 1 (32587755362710106312540160)) ∧
(Interval 13 12 10 1 (-77694228093548548325376000))) ∧
((Interval 13 12 11 1 (229098349988045823682805760)) ∧
(Interval 13 12 12 1 (-4137074644335779874078720)))) ∧
(((Interval 13 12 13 1 (-3311244091604098571304960)) ∧
(Interval 13 12 14 1 (-4076708612997091814277120))) ∧
((Interval 13 12 15 1 (16281789868186104055726080)) ∧
((Interval 13 12 16 1 (19725824199733257783214080)) ∧
(Interval 13 12 17 1 (21774371529291824155852800))))))) ∧
(((((Interval 13 12 18 1 (87719631470192605286891520)) ∧
(Interval 13 12 19 1 (16405855226783193303613440))) ∧
((Interval 13 12 20 1 (39753749369591398787973120)) ∧
(Interval 13 12 21 1 (-4152252824396406215147520)))) ∧
(((Interval 13 12 22 1 (17837262907132153430016000)) ∧
(Interval 13 12 23 1 (-316721047725599280039198720))) ∧
((Interval 13 12 24 1 (-3565876143363586711879680)) ∧
((Interval 13 12 25 1 (-3685447458354416509255680)) ∧
(Interval 13 12 26 1 (15340851710556736554270720)))))) ∧
((((Interval 13 12 27 1 (-190138832314522960574545920)) ∧
(Interval 13 12 28 1 (-4531181236150231168450560))) ∧
((Interval 13 12 29 1 (16785816619509631502254080)) ∧
(Interval 13 12 30 1 (33810650221544019842826240)))) ∧
(((Interval 13 12 31 1 (22503779535936012649758720)) ∧
(Interval 13 12 32 1 (42636638033980294000803840))) ∧
((Interval 13 12 33 1 (16726901251163012475125760)) ∧
((Interval 13 12 34 1 (-1393616189107843041853440)) ∧
(Interval 13 12 35 1 (-118405625072488768685998080)))))))) :=
⟨⟨⟨⟨⟨(pin Meranti.row13_0 (1166827030634195205488640000) (by decide +kernel)),
(pin Meranti.row13_1 (-809012236175106648393646080) (by decide +kernel))⟩,
⟨(pin Meranti.row13_2 (772085818717576169584066560) (by decide +kernel)),
(pin Meranti.row13_3 (200430706392247953386373120) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row13_4 (68443651079764128143769600) (by decide +kernel)),
(pin Meranti.row13_5 (-350811387432298187398840320) (by decide +kernel))⟩,
⟨(pin Meranti.row13_6 (589759584207635623182336000) (by decide +kernel)),
⟨(pin Meranti.row13_7 (69738369916357549322403840) (by decide +kernel)),
(pin Meranti.row13_8 (64039531483822142584258560) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(pin Meranti.row13_9 (32587755362710106312540160) (by decide +kernel)),
(pin Meranti.row13_10 (-77694228093548548325376000) (by decide +kernel))⟩,
⟨(pin Meranti.row13_11 (229098349988045823682805760) (by decide +kernel)),
(pin Meranti.row13_12 (-4137074644335779874078720) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row13_13 (-3311244091604098571304960) (by decide +kernel)),
(pin Meranti.row13_14 (-4076708612997091814277120) (by decide +kernel))⟩,
⟨(pin Meranti.row13_15 (16281789868186104055726080) (by decide +kernel)),
⟨(pin Meranti.row13_16 (19725824199733257783214080) (by decide +kernel)),
(pin Meranti.row13_17 (21774371529291824155852800) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(pin Meranti.row13_18 (87719631470192605286891520) (by decide +kernel)),
(pin Meranti.row13_19 (16405855226783193303613440) (by decide +kernel))⟩,
⟨(pin Meranti.row13_20 (39753749369591398787973120) (by decide +kernel)),
(pin Meranti.row13_21 (-4152252824396406215147520) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row13_22 (17837262907132153430016000) (by decide +kernel)),
(pin Meranti.row13_23 (-316721047725599280039198720) (by decide +kernel))⟩,
⟨(pin Meranti.row13_24 (-3565876143363586711879680) (by decide +kernel)),
⟨(pin Meranti.row13_25 (-3685447458354416509255680) (by decide +kernel)),
(pin Meranti.row13_26 (15340851710556736554270720) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(pin Meranti.row13_27 (-190138832314522960574545920) (by decide +kernel)),
(pin Meranti.row13_28 (-4531181236150231168450560) (by decide +kernel))⟩,
⟨(pin Meranti.row13_29 (16785816619509631502254080) (by decide +kernel)),
(pin Meranti.row13_30 (33810650221544019842826240) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row13_31 (22503779535936012649758720) (by decide +kernel)),
(pin Meranti.row13_32 (42636638033980294000803840) (by decide +kernel))⟩,
⟨(pin Meranti.row13_33 (16726901251163012475125760) (by decide +kernel)),
⟨(pin Meranti.row13_34 (-1393616189107843041853440) (by decide +kernel)),
(pin Meranti.row13_35 (-118405625072488768685998080) (by decide +kernel))⟩⟩⟩⟩⟩⟩

theorem row13_0 : Interval 13 12 0 1 (1166827030634195205488640000) := verifiedRows13.1.1.1.1.1
theorem row13_1 : Interval 13 12 1 1 (-809012236175106648393646080) := verifiedRows13.1.1.1.1.2
theorem row13_2 : Interval 13 12 2 1 (772085818717576169584066560) := verifiedRows13.1.1.1.2.1
theorem row13_3 : Interval 13 12 3 1 (200430706392247953386373120) := verifiedRows13.1.1.1.2.2
theorem row13_4 : Interval 13 12 4 1 (68443651079764128143769600) := verifiedRows13.1.1.2.1.1
theorem row13_5 : Interval 13 12 5 1 (-350811387432298187398840320) := verifiedRows13.1.1.2.1.2
theorem row13_6 : Interval 13 12 6 1 (589759584207635623182336000) := verifiedRows13.1.1.2.2.1
theorem row13_7 : Interval 13 12 7 1 (69738369916357549322403840) := verifiedRows13.1.1.2.2.2.1
theorem row13_8 : Interval 13 12 8 1 (64039531483822142584258560) := verifiedRows13.1.1.2.2.2.2
theorem row13_9 : Interval 13 12 9 1 (32587755362710106312540160) := verifiedRows13.1.2.1.1.1
theorem row13_10 : Interval 13 12 10 1 (-77694228093548548325376000) := verifiedRows13.1.2.1.1.2
theorem row13_11 : Interval 13 12 11 1 (229098349988045823682805760) := verifiedRows13.1.2.1.2.1
theorem row13_12 : Interval 13 12 12 1 (-4137074644335779874078720) := verifiedRows13.1.2.1.2.2
theorem row13_13 : Interval 13 12 13 1 (-3311244091604098571304960) := verifiedRows13.1.2.2.1.1
theorem row13_14 : Interval 13 12 14 1 (-4076708612997091814277120) := verifiedRows13.1.2.2.1.2
theorem row13_15 : Interval 13 12 15 1 (16281789868186104055726080) := verifiedRows13.1.2.2.2.1
theorem row13_16 : Interval 13 12 16 1 (19725824199733257783214080) := verifiedRows13.1.2.2.2.2.1
theorem row13_17 : Interval 13 12 17 1 (21774371529291824155852800) := verifiedRows13.1.2.2.2.2.2
theorem row13_18 : Interval 13 12 18 1 (87719631470192605286891520) := verifiedRows13.2.1.1.1.1
theorem row13_19 : Interval 13 12 19 1 (16405855226783193303613440) := verifiedRows13.2.1.1.1.2
theorem row13_20 : Interval 13 12 20 1 (39753749369591398787973120) := verifiedRows13.2.1.1.2.1
theorem row13_21 : Interval 13 12 21 1 (-4152252824396406215147520) := verifiedRows13.2.1.1.2.2
theorem row13_22 : Interval 13 12 22 1 (17837262907132153430016000) := verifiedRows13.2.1.2.1.1
theorem row13_23 : Interval 13 12 23 1 (-316721047725599280039198720) := verifiedRows13.2.1.2.1.2
theorem row13_24 : Interval 13 12 24 1 (-3565876143363586711879680) := verifiedRows13.2.1.2.2.1
theorem row13_25 : Interval 13 12 25 1 (-3685447458354416509255680) := verifiedRows13.2.1.2.2.2.1
theorem row13_26 : Interval 13 12 26 1 (15340851710556736554270720) := verifiedRows13.2.1.2.2.2.2
theorem row13_27 : Interval 13 12 27 1 (-190138832314522960574545920) := verifiedRows13.2.2.1.1.1
theorem row13_28 : Interval 13 12 28 1 (-4531181236150231168450560) := verifiedRows13.2.2.1.1.2
theorem row13_29 : Interval 13 12 29 1 (16785816619509631502254080) := verifiedRows13.2.2.1.2.1
theorem row13_30 : Interval 13 12 30 1 (33810650221544019842826240) := verifiedRows13.2.2.1.2.2
theorem row13_31 : Interval 13 12 31 1 (22503779535936012649758720) := verifiedRows13.2.2.2.1.1
theorem row13_32 : Interval 13 12 32 1 (42636638033980294000803840) := verifiedRows13.2.2.2.1.2
theorem row13_33 : Interval 13 12 33 1 (16726901251163012475125760) := verifiedRows13.2.2.2.2.1
theorem row13_34 : Interval 13 12 34 1 (-1393616189107843041853440) := verifiedRows13.2.2.2.2.2.1
theorem row13_35 : Interval 13 12 35 1 (-118405625072488768685998080) := verifiedRows13.2.2.2.2.2.2
theorem amount13 : Interval 13 12 0 36 1668677161712081098191667200 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row13_0 row13_1) (stackTickets row13_2 row13_3)) (stackTickets (stackTickets row13_4 row13_5) (stackTickets row13_6 (stackTickets row13_7 row13_8)))) (stackTickets (stackTickets (stackTickets row13_9 row13_10) (stackTickets row13_11 row13_12)) (stackTickets (stackTickets row13_13 row13_14) (stackTickets row13_15 (stackTickets row13_16 row13_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row13_18 row13_19) (stackTickets row13_20 row13_21)) (stackTickets (stackTickets row13_22 row13_23) (stackTickets row13_24 (stackTickets row13_25 row13_26)))) (stackTickets (stackTickets (stackTickets row13_27 row13_28) (stackTickets row13_29 row13_30)) (stackTickets (stackTickets row13_31 row13_32) (stackTickets row13_33 (stackTickets row13_34 row13_35))))))

end
section
/- Yrun17 -/
theorem period17 : Aligned 17 24 := by
  constructor <;> decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedRows17 :
((((((Interval 17 24 0 1 (1324377773009263154982341836800)) ∧
(Interval 17 24 1 1 (-721819328709082010307526656000))) ∧
((Interval 17 24 2 1 (734685716394918666829572341760)) ∧
(Interval 17 24 3 1 (260253345746308346299809792000)))) ∧
(((Interval 17 24 4 1 (99192505273059646896749936640)) ∧
(Interval 17 24 5 1 (-157153781047485379771367424000))) ∧
((Interval 17 24 6 1 (54265046468438487143106478080)) ∧
((Interval 17 24 7 1 (21064722671326813171608453120)) ∧
(Interval 17 24 8 1 (21973645511106723971617259520)))))) ∧
((((Interval 17 24 9 1 (10787892293977058513434705920)) ∧
(Interval 17 24 10 1 (-27655912977359463996456960000))) ∧
((Interval 17 24 11 1 (26919114087208723386602618880)) ∧
(Interval 17 24 12 1 (-1352839951163519260384296960)))) ∧
(((Interval 17 24 13 1 (-1372733270825116861307289600)) ∧
(Interval 17 24 14 1 (-1046699592936659418108395520))) ∧
((Interval 17 24 15 1 (3859861244101659347260538880)) ∧
((Interval 17 24 16 1 (7763402462264489431699292160)) ∧
(Interval 17 24 17 1 (9971392557329821697310720000))))))) ∧
(((((Interval 17 24 18 1 (10081400530569577089434910720)) ∧
(Interval 17 24 19 1 (3856084721627098667758387200))) ∧
((Interval 17 24 20 1 (14823833420216434075883274240)) ∧
(Interval 17 24 21 1 (-1493517997120735793066803200)))) ∧
(((Interval 17 24 22 1 (7600958258472003593620684800)) ∧
(Interval 17 24 23 1 (-29696594675342728920154767360))) ∧
((Interval 17 24 24 1 (-1373182797222371102199644160)) ∧
((Interval 17 24 25 1 (-1064182583937633839512289280)) ∧
(Interval 17 24 26 1 (4101883597839973308684042240)))))) ∧
((((Interval 17 24 27 1 (-110687113581155354701253836800)) ∧
(Interval 17 24 28 1 (-1355378356855608426186670080))) ∧
((Interval 17 24 29 1 (3788354615934884065553940480)) ∧
(Interval 17 24 30 1 (15170662914408528734312202240)))) ∧
(((Interval 17 24 31 1 (9971392557329821697310720000)) ∧
(Interval 17 24 32 1 (4203998276850221205820538880))) ∧
((Interval 17 24 33 1 (3797657319168517964373688320)) ∧
((Interval 17 24 34 1 (-551185797697060157805035520)) ∧
(Interval 17 24 35 1 (-27655912977359463996456960000)))))))) :=
⟨⟨⟨⟨⟨(pin Meranti.row17_0 (1324377773009263154982341836800) (by decide +kernel)),
(pin Meranti.row17_1 (-721819328709082010307526656000) (by decide +kernel))⟩,
⟨(pin Meranti.row17_2 (734685716394918666829572341760) (by decide +kernel)),
(pin Meranti.row17_3 (260253345746308346299809792000) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row17_4 (99192505273059646896749936640) (by decide +kernel)),
(pin Meranti.row17_5 (-157153781047485379771367424000) (by decide +kernel))⟩,
⟨(pin Meranti.row17_6 (54265046468438487143106478080) (by decide +kernel)),
⟨(pin Meranti.row17_7 (21064722671326813171608453120) (by decide +kernel)),
(pin Meranti.row17_8 (21973645511106723971617259520) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(pin Meranti.row17_9 (10787892293977058513434705920) (by decide +kernel)),
(pin Meranti.row17_10 (-27655912977359463996456960000) (by decide +kernel))⟩,
⟨(pin Meranti.row17_11 (26919114087208723386602618880) (by decide +kernel)),
(pin Meranti.row17_12 (-1352839951163519260384296960) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row17_13 (-1372733270825116861307289600) (by decide +kernel)),
(pin Meranti.row17_14 (-1046699592936659418108395520) (by decide +kernel))⟩,
⟨(pin Meranti.row17_15 (3859861244101659347260538880) (by decide +kernel)),
⟨(pin Meranti.row17_16 (7763402462264489431699292160) (by decide +kernel)),
(pin Meranti.row17_17 (9971392557329821697310720000) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(pin Meranti.row17_18 (10081400530569577089434910720) (by decide +kernel)),
(pin Meranti.row17_19 (3856084721627098667758387200) (by decide +kernel))⟩,
⟨(pin Meranti.row17_20 (14823833420216434075883274240) (by decide +kernel)),
(pin Meranti.row17_21 (-1493517997120735793066803200) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row17_22 (7600958258472003593620684800) (by decide +kernel)),
(pin Meranti.row17_23 (-29696594675342728920154767360) (by decide +kernel))⟩,
⟨(pin Meranti.row17_24 (-1373182797222371102199644160) (by decide +kernel)),
⟨(pin Meranti.row17_25 (-1064182583937633839512289280) (by decide +kernel)),
(pin Meranti.row17_26 (4101883597839973308684042240) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(pin Meranti.row17_27 (-110687113581155354701253836800) (by decide +kernel)),
(pin Meranti.row17_28 (-1355378356855608426186670080) (by decide +kernel))⟩,
⟨(pin Meranti.row17_29 (3788354615934884065553940480) (by decide +kernel)),
(pin Meranti.row17_30 (15170662914408528734312202240) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row17_31 (9971392557329821697310720000) (by decide +kernel)),
(pin Meranti.row17_32 (4203998276850221205820538880) (by decide +kernel))⟩,
⟨(pin Meranti.row17_33 (3797657319168517964373688320) (by decide +kernel)),
⟨(pin Meranti.row17_34 (-551185797697060157805035520) (by decide +kernel)),
(pin Meranti.row17_35 (-27655912977359463996456960000) (by decide +kernel))⟩⟩⟩⟩⟩⟩

theorem row17_0 : Interval 17 24 0 1 (1324377773009263154982341836800) := verifiedRows17.1.1.1.1.1
theorem row17_1 : Interval 17 24 1 1 (-721819328709082010307526656000) := verifiedRows17.1.1.1.1.2
theorem row17_2 : Interval 17 24 2 1 (734685716394918666829572341760) := verifiedRows17.1.1.1.2.1
theorem row17_3 : Interval 17 24 3 1 (260253345746308346299809792000) := verifiedRows17.1.1.1.2.2
theorem row17_4 : Interval 17 24 4 1 (99192505273059646896749936640) := verifiedRows17.1.1.2.1.1
theorem row17_5 : Interval 17 24 5 1 (-157153781047485379771367424000) := verifiedRows17.1.1.2.1.2
theorem row17_6 : Interval 17 24 6 1 (54265046468438487143106478080) := verifiedRows17.1.1.2.2.1
theorem row17_7 : Interval 17 24 7 1 (21064722671326813171608453120) := verifiedRows17.1.1.2.2.2.1
theorem row17_8 : Interval 17 24 8 1 (21973645511106723971617259520) := verifiedRows17.1.1.2.2.2.2
theorem row17_9 : Interval 17 24 9 1 (10787892293977058513434705920) := verifiedRows17.1.2.1.1.1
theorem row17_10 : Interval 17 24 10 1 (-27655912977359463996456960000) := verifiedRows17.1.2.1.1.2
theorem row17_11 : Interval 17 24 11 1 (26919114087208723386602618880) := verifiedRows17.1.2.1.2.1
theorem row17_12 : Interval 17 24 12 1 (-1352839951163519260384296960) := verifiedRows17.1.2.1.2.2
theorem row17_13 : Interval 17 24 13 1 (-1372733270825116861307289600) := verifiedRows17.1.2.2.1.1
theorem row17_14 : Interval 17 24 14 1 (-1046699592936659418108395520) := verifiedRows17.1.2.2.1.2
theorem row17_15 : Interval 17 24 15 1 (3859861244101659347260538880) := verifiedRows17.1.2.2.2.1
theorem row17_16 : Interval 17 24 16 1 (7763402462264489431699292160) := verifiedRows17.1.2.2.2.2.1
theorem row17_17 : Interval 17 24 17 1 (9971392557329821697310720000) := verifiedRows17.1.2.2.2.2.2
theorem row17_18 : Interval 17 24 18 1 (10081400530569577089434910720) := verifiedRows17.2.1.1.1.1
theorem row17_19 : Interval 17 24 19 1 (3856084721627098667758387200) := verifiedRows17.2.1.1.1.2
theorem row17_20 : Interval 17 24 20 1 (14823833420216434075883274240) := verifiedRows17.2.1.1.2.1
theorem row17_21 : Interval 17 24 21 1 (-1493517997120735793066803200) := verifiedRows17.2.1.1.2.2
theorem row17_22 : Interval 17 24 22 1 (7600958258472003593620684800) := verifiedRows17.2.1.2.1.1
theorem row17_23 : Interval 17 24 23 1 (-29696594675342728920154767360) := verifiedRows17.2.1.2.1.2
theorem row17_24 : Interval 17 24 24 1 (-1373182797222371102199644160) := verifiedRows17.2.1.2.2.1
theorem row17_25 : Interval 17 24 25 1 (-1064182583937633839512289280) := verifiedRows17.2.1.2.2.2.1
theorem row17_26 : Interval 17 24 26 1 (4101883597839973308684042240) := verifiedRows17.2.1.2.2.2.2
theorem row17_27 : Interval 17 24 27 1 (-110687113581155354701253836800) := verifiedRows17.2.2.1.1.1
theorem row17_28 : Interval 17 24 28 1 (-1355378356855608426186670080) := verifiedRows17.2.2.1.1.2
theorem row17_29 : Interval 17 24 29 1 (3788354615934884065553940480) := verifiedRows17.2.2.1.2.1
theorem row17_30 : Interval 17 24 30 1 (15170662914408528734312202240) := verifiedRows17.2.2.1.2.2
theorem row17_31 : Interval 17 24 31 1 (9971392557329821697310720000) := verifiedRows17.2.2.2.1.1
theorem row17_32 : Interval 17 24 32 1 (4203998276850221205820538880) := verifiedRows17.2.2.2.1.2
theorem row17_33 : Interval 17 24 33 1 (3797657319168517964373688320) := verifiedRows17.2.2.2.2.1
theorem row17_34 : Interval 17 24 34 1 (-551185797697060157805035520) := verifiedRows17.2.2.2.2.2.1
theorem row17_35 : Interval 17 24 35 1 (-27655912977359463996456960000) := verifiedRows17.2.2.2.2.2.2
theorem amount17 : Interval 17 24 0 36 1568232279616177545522079334400 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row17_0 row17_1) (stackTickets row17_2 row17_3)) (stackTickets (stackTickets row17_4 row17_5) (stackTickets row17_6 (stackTickets row17_7 row17_8)))) (stackTickets (stackTickets (stackTickets row17_9 row17_10) (stackTickets row17_11 row17_12)) (stackTickets (stackTickets row17_13 row17_14) (stackTickets row17_15 (stackTickets row17_16 row17_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row17_18 row17_19) (stackTickets row17_20 row17_21)) (stackTickets (stackTickets row17_22 row17_23) (stackTickets row17_24 (stackTickets row17_25 row17_26)))) (stackTickets (stackTickets (stackTickets row17_27 row17_28) (stackTickets row17_29 row17_30)) (stackTickets (stackTickets row17_31 row17_32) (stackTickets row17_33 (stackTickets row17_34 row17_35))))))

end
section
/- Yrun19 -/
theorem period19 : Aligned 19 36 := by
  constructor <;> decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedRows19 :
((((((Interval 19 36 0 1 (6803528366323668457629941760000)) ∧
(Interval 19 36 1 1 (-2266170055425504526246871040000))) ∧
((Interval 19 36 2 1 (700462070035303436868648960000)) ∧
(Interval 19 36 3 1 (415054770869778286840381440000)))) ∧
(((Interval 19 36 4 1 (225122960138612692934983680000)) ∧
(Interval 19 36 5 1 (-1198473719853563673437766942720))) ∧
((Interval 19 36 6 1 (2918052600259085416992551731200)) ∧
((Interval 19 36 7 1 (325209664934329956571325399040)) ∧
(Interval 19 36 8 1 (278564723625760531132931112960)))))) ∧
((((Interval 19 36 9 1 (207435418706946565802557440000)) ∧
(Interval 19 36 10 1 (-130071509368225500350581309440))) ∧
((Interval 19 36 11 1 (288797639347624736729082101760)) ∧
(Interval 19 36 12 1 (-6697036343316313858501509120)))) ∧
(((Interval 19 36 13 1 (-5801905291488780231817297920)) ∧
(Interval 19 36 14 1 (-7721094639100000809233940480))) ∧
((Interval 19 36 15 1 (30995312390606387533452410880)) ∧
((Interval 19 36 16 1 (23235984626583004377702727680)) ∧
(Interval 19 36 17 1 (25338968104730675472834232320))))))) ∧
(((((Interval 19 36 18 1 (198549643157725595171479879680)) ∧
(Interval 19 36 19 1 (29893060530759877239955783680))) ∧
((Interval 19 36 20 1 (38146261790221685437570744320)) ∧
(Interval 19 36 21 1 (-8405807695712577781046968320)))) ∧
(((Interval 19 36 22 1 (26948815785852905085342842880)) ∧
(Interval 19 36 23 1 (-1067784176485098897832673280000))) ∧
((Interval 19 36 24 1 (-5877031514026911501291356160)) ∧
((Interval 19 36 25 1 (-6349538082559316134377553920)) ∧
(Interval 19 36 26 1 (45089841666942651396060610560)))))) ∧
((((Interval 19 36 27 1 (-151116599393308106309102469120)) ∧
(Interval 19 36 28 1 (-6684793812413264103494123520))) ∧
((Interval 19 36 29 1 (36262129294062417715742638080)) ∧
(Interval 19 36 30 1 (33207282055849313594486292480)))) ∧
(((Interval 19 36 31 1 (25629180181256831446517022720)) ∧
(Interval 19 36 32 1 (107416523221528925964085493760))) ∧
((Interval 19 36 33 1 (35814793585343708233444884480)) ∧
((Interval 19 36 34 1 (-4632334190216647559526481920)) ∧
(Interval 19 36 35 1 (-132689693401977530210939043840)))))))) :=
⟨⟨⟨⟨⟨(pin Meranti.row19_0 (6803528366323668457629941760000) (by decide +kernel)),
(pin Meranti.row19_1 (-2266170055425504526246871040000) (by decide +kernel))⟩,
⟨(pin Meranti.row19_2 (700462070035303436868648960000) (by decide +kernel)),
(pin Meranti.row19_3 (415054770869778286840381440000) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row19_4 (225122960138612692934983680000) (by decide +kernel)),
(pin Meranti.row19_5 (-1198473719853563673437766942720) (by decide +kernel))⟩,
⟨(pin Meranti.row19_6 (2918052600259085416992551731200) (by decide +kernel)),
⟨(pin Meranti.row19_7 (325209664934329956571325399040) (by decide +kernel)),
(pin Meranti.row19_8 (278564723625760531132931112960) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(pin Meranti.row19_9 (207435418706946565802557440000) (by decide +kernel)),
(pin Meranti.row19_10 (-130071509368225500350581309440) (by decide +kernel))⟩,
⟨(pin Meranti.row19_11 (288797639347624736729082101760) (by decide +kernel)),
(pin Meranti.row19_12 (-6697036343316313858501509120) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row19_13 (-5801905291488780231817297920) (by decide +kernel)),
(pin Meranti.row19_14 (-7721094639100000809233940480) (by decide +kernel))⟩,
⟨(pin Meranti.row19_15 (30995312390606387533452410880) (by decide +kernel)),
⟨(pin Meranti.row19_16 (23235984626583004377702727680) (by decide +kernel)),
(pin Meranti.row19_17 (25338968104730675472834232320) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(pin Meranti.row19_18 (198549643157725595171479879680) (by decide +kernel)),
(pin Meranti.row19_19 (29893060530759877239955783680) (by decide +kernel))⟩,
⟨(pin Meranti.row19_20 (38146261790221685437570744320) (by decide +kernel)),
(pin Meranti.row19_21 (-8405807695712577781046968320) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row19_22 (26948815785852905085342842880) (by decide +kernel)),
(pin Meranti.row19_23 (-1067784176485098897832673280000) (by decide +kernel))⟩,
⟨(pin Meranti.row19_24 (-5877031514026911501291356160) (by decide +kernel)),
⟨(pin Meranti.row19_25 (-6349538082559316134377553920) (by decide +kernel)),
(pin Meranti.row19_26 (45089841666942651396060610560) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(pin Meranti.row19_27 (-151116599393308106309102469120) (by decide +kernel)),
(pin Meranti.row19_28 (-6684793812413264103494123520) (by decide +kernel))⟩,
⟨(pin Meranti.row19_29 (36262129294062417715742638080) (by decide +kernel)),
(pin Meranti.row19_30 (33207282055849313594486292480) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row19_31 (25629180181256831446517022720) (by decide +kernel)),
(pin Meranti.row19_32 (107416523221528925964085493760) (by decide +kernel))⟩,
⟨(pin Meranti.row19_33 (35814793585343708233444884480) (by decide +kernel)),
⟨(pin Meranti.row19_34 (-4632334190216647559526481920) (by decide +kernel)),
(pin Meranti.row19_35 (-132689693401977530210939043840) (by decide +kernel))⟩⟩⟩⟩⟩⟩

theorem row19_0 : Interval 19 36 0 1 (6803528366323668457629941760000) := verifiedRows19.1.1.1.1.1
theorem row19_1 : Interval 19 36 1 1 (-2266170055425504526246871040000) := verifiedRows19.1.1.1.1.2
theorem row19_2 : Interval 19 36 2 1 (700462070035303436868648960000) := verifiedRows19.1.1.1.2.1
theorem row19_3 : Interval 19 36 3 1 (415054770869778286840381440000) := verifiedRows19.1.1.1.2.2
theorem row19_4 : Interval 19 36 4 1 (225122960138612692934983680000) := verifiedRows19.1.1.2.1.1
theorem row19_5 : Interval 19 36 5 1 (-1198473719853563673437766942720) := verifiedRows19.1.1.2.1.2
theorem row19_6 : Interval 19 36 6 1 (2918052600259085416992551731200) := verifiedRows19.1.1.2.2.1
theorem row19_7 : Interval 19 36 7 1 (325209664934329956571325399040) := verifiedRows19.1.1.2.2.2.1
theorem row19_8 : Interval 19 36 8 1 (278564723625760531132931112960) := verifiedRows19.1.1.2.2.2.2
theorem row19_9 : Interval 19 36 9 1 (207435418706946565802557440000) := verifiedRows19.1.2.1.1.1
theorem row19_10 : Interval 19 36 10 1 (-130071509368225500350581309440) := verifiedRows19.1.2.1.1.2
theorem row19_11 : Interval 19 36 11 1 (288797639347624736729082101760) := verifiedRows19.1.2.1.2.1
theorem row19_12 : Interval 19 36 12 1 (-6697036343316313858501509120) := verifiedRows19.1.2.1.2.2
theorem row19_13 : Interval 19 36 13 1 (-5801905291488780231817297920) := verifiedRows19.1.2.2.1.1
theorem row19_14 : Interval 19 36 14 1 (-7721094639100000809233940480) := verifiedRows19.1.2.2.1.2
theorem row19_15 : Interval 19 36 15 1 (30995312390606387533452410880) := verifiedRows19.1.2.2.2.1
theorem row19_16 : Interval 19 36 16 1 (23235984626583004377702727680) := verifiedRows19.1.2.2.2.2.1
theorem row19_17 : Interval 19 36 17 1 (25338968104730675472834232320) := verifiedRows19.1.2.2.2.2.2
theorem row19_18 : Interval 19 36 18 1 (198549643157725595171479879680) := verifiedRows19.2.1.1.1.1
theorem row19_19 : Interval 19 36 19 1 (29893060530759877239955783680) := verifiedRows19.2.1.1.1.2
theorem row19_20 : Interval 19 36 20 1 (38146261790221685437570744320) := verifiedRows19.2.1.1.2.1
theorem row19_21 : Interval 19 36 21 1 (-8405807695712577781046968320) := verifiedRows19.2.1.1.2.2
theorem row19_22 : Interval 19 36 22 1 (26948815785852905085342842880) := verifiedRows19.2.1.2.1.1
theorem row19_23 : Interval 19 36 23 1 (-1067784176485098897832673280000) := verifiedRows19.2.1.2.1.2
theorem row19_24 : Interval 19 36 24 1 (-5877031514026911501291356160) := verifiedRows19.2.1.2.2.1
theorem row19_25 : Interval 19 36 25 1 (-6349538082559316134377553920) := verifiedRows19.2.1.2.2.2.1
theorem row19_26 : Interval 19 36 26 1 (45089841666942651396060610560) := verifiedRows19.2.1.2.2.2.2
theorem row19_27 : Interval 19 36 27 1 (-151116599393308106309102469120) := verifiedRows19.2.2.1.1.1
theorem row19_28 : Interval 19 36 28 1 (-6684793812413264103494123520) := verifiedRows19.2.2.1.1.2
theorem row19_29 : Interval 19 36 29 1 (36262129294062417715742638080) := verifiedRows19.2.2.1.2.1
theorem row19_30 : Interval 19 36 30 1 (33207282055849313594486292480) := verifiedRows19.2.2.1.2.2
theorem row19_31 : Interval 19 36 31 1 (25629180181256831446517022720) := verifiedRows19.2.2.2.1.1
theorem row19_32 : Interval 19 36 32 1 (107416523221528925964085493760) := verifiedRows19.2.2.2.1.2
theorem row19_33 : Interval 19 36 33 1 (35814793585343708233444884480) := verifiedRows19.2.2.2.2.1
theorem row19_34 : Interval 19 36 34 1 (-4632334190216647559526481920) := verifiedRows19.2.2.2.2.2.1
theorem row19_35 : Interval 19 36 35 1 (-132689693401977530210939043840) := verifiedRows19.2.2.2.2.2.2
theorem amount19 : Interval 19 36 0 36 7820280715136062013803855872000 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row19_0 row19_1) (stackTickets row19_2 row19_3)) (stackTickets (stackTickets row19_4 row19_5) (stackTickets row19_6 (stackTickets row19_7 row19_8)))) (stackTickets (stackTickets (stackTickets row19_9 row19_10) (stackTickets row19_11 row19_12)) (stackTickets (stackTickets row19_13 row19_14) (stackTickets row19_15 (stackTickets row19_16 row19_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row19_18 row19_19) (stackTickets row19_20 row19_21)) (stackTickets (stackTickets row19_22 row19_23) (stackTickets row19_24 (stackTickets row19_25 row19_26)))) (stackTickets (stackTickets (stackTickets row19_27 row19_28) (stackTickets row19_29 row19_30)) (stackTickets (stackTickets row19_31 row19_32) (stackTickets row19_33 (stackTickets row19_34 row19_35))))))

end
section
/- Yrun31 -/
theorem period31 : Aligned 31 60 := by
  constructor <;> decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedRows31 :
((((((Interval 31 60 0 1 (3942186566926213947558828441600000)) ∧
(Interval 31 60 1 1 (-1322746057353077891956054425600000))) ∧
((Interval 31 60 2 1 (383665744780741507610994278400000)) ∧
(Interval 31 60 3 1 (251937913885377214288704307200000)))) ∧
(((Interval 31 60 4 1 (137974841367271805846185574400000)) ∧
(Interval 31 60 5 1 (-467789128761470910713561088000000))) ∧
((Interval 31 60 6 1 (160450075253128270823659929600000)) ∧
((Interval 31 60 7 1 (62751263705986444488710553600000)) ∧
(Interval 31 60 8 1 (65166322128879108992532480000000)))))) ∧
((((Interval 31 60 9 1 (32315072406943389690573619200000)) ∧
(Interval 31 60 10 1 (-50679925569083444136247296000000))) ∧
((Interval 31 60 11 1 (16131484866843493207533158400000)) ∧
(Interval 31 60 12 1 (-1300552837535757662001561600000)))) ∧
(((Interval 31 60 13 1 (-1344332669590039177986048000000)) ∧
(Interval 31 60 14 1 (-1421412457835128241730355200000))) ∧
((Interval 31 60 15 1 (7061058141230576208288153600000)) ∧
((Interval 31 60 16 1 (3903641781502920989501030400000)) ∧
(Interval 31 60 17 1 (9652793635455065681559552000000))))))) ∧
(((((Interval 31 60 18 1 (11053716956214759214232371200000)) ∧
(Interval 31 60 19 1 (7058967401014176834492825600000))) ∧
((Interval 31 60 20 1 (7659891413632442914622668800000)) ∧
(Interval 31 60 21 1 (-1339935794212479934817894400000)))) ∧
(((Interval 31 60 22 1 (10572784779101287804305408000000)) ∧
(Interval 31 60 23 1 (-58573569241713098610022809600000))) ∧
((Interval 31 60 24 1 (-1345978520587254144643891200000)) ∧
((Interval 31 60 25 1 (-1470590554312940285067264000000)) ∧
(Interval 31 60 26 1 (7010405397194549957650022400000)))))) ∧
((((Interval 31 60 27 1 (-57802748742861244084518912000000)) ∧
(Interval 31 60 28 1 (-1300074306339286123492147200000))) ∧
((Interval 31 60 29 1 (6806685134260986318736588800000)) ∧
(Interval 31 60 30 1 (8072377833911842982854656000000)))) ∧
(((Interval 31 60 31 1 (9652793635455065681559552000000)) ∧
(Interval 31 60 32 1 (5975250388240648428217958400000))) ∧
((Interval 31 60 33 1 (6807527021479178034531532800000)) ∧
((Interval 31 60 34 1 (-742268290288309750569369600000)) ∧
(Interval 31 60 35 1 (-50679925569083444136247296000000)))))))) :=
⟨⟨⟨⟨⟨(pin Meranti.row31_0 (3942186566926213947558828441600000) (by decide +kernel)),
(pin Meranti.row31_1 (-1322746057353077891956054425600000) (by decide +kernel))⟩,
⟨(pin Meranti.row31_2 (383665744780741507610994278400000) (by decide +kernel)),
(pin Meranti.row31_3 (251937913885377214288704307200000) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row31_4 (137974841367271805846185574400000) (by decide +kernel)),
(pin Meranti.row31_5 (-467789128761470910713561088000000) (by decide +kernel))⟩,
⟨(pin Meranti.row31_6 (160450075253128270823659929600000) (by decide +kernel)),
⟨(pin Meranti.row31_7 (62751263705986444488710553600000) (by decide +kernel)),
(pin Meranti.row31_8 (65166322128879108992532480000000) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(pin Meranti.row31_9 (32315072406943389690573619200000) (by decide +kernel)),
(pin Meranti.row31_10 (-50679925569083444136247296000000) (by decide +kernel))⟩,
⟨(pin Meranti.row31_11 (16131484866843493207533158400000) (by decide +kernel)),
(pin Meranti.row31_12 (-1300552837535757662001561600000) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row31_13 (-1344332669590039177986048000000) (by decide +kernel)),
(pin Meranti.row31_14 (-1421412457835128241730355200000) (by decide +kernel))⟩,
⟨(pin Meranti.row31_15 (7061058141230576208288153600000) (by decide +kernel)),
⟨(pin Meranti.row31_16 (3903641781502920989501030400000) (by decide +kernel)),
(pin Meranti.row31_17 (9652793635455065681559552000000) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(pin Meranti.row31_18 (11053716956214759214232371200000) (by decide +kernel)),
(pin Meranti.row31_19 (7058967401014176834492825600000) (by decide +kernel))⟩,
⟨(pin Meranti.row31_20 (7659891413632442914622668800000) (by decide +kernel)),
(pin Meranti.row31_21 (-1339935794212479934817894400000) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row31_22 (10572784779101287804305408000000) (by decide +kernel)),
(pin Meranti.row31_23 (-58573569241713098610022809600000) (by decide +kernel))⟩,
⟨(pin Meranti.row31_24 (-1345978520587254144643891200000) (by decide +kernel)),
⟨(pin Meranti.row31_25 (-1470590554312940285067264000000) (by decide +kernel)),
(pin Meranti.row31_26 (7010405397194549957650022400000) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(pin Meranti.row31_27 (-57802748742861244084518912000000) (by decide +kernel)),
(pin Meranti.row31_28 (-1300074306339286123492147200000) (by decide +kernel))⟩,
⟨(pin Meranti.row31_29 (6806685134260986318736588800000) (by decide +kernel)),
(pin Meranti.row31_30 (8072377833911842982854656000000) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row31_31 (9652793635455065681559552000000) (by decide +kernel)),
(pin Meranti.row31_32 (5975250388240648428217958400000) (by decide +kernel))⟩,
⟨(pin Meranti.row31_33 (6807527021479178034531532800000) (by decide +kernel)),
⟨(pin Meranti.row31_34 (-742268290288309750569369600000) (by decide +kernel)),
(pin Meranti.row31_35 (-50679925569083444136247296000000) (by decide +kernel))⟩⟩⟩⟩⟩⟩

theorem row31_0 : Interval 31 60 0 1 (3942186566926213947558828441600000) := verifiedRows31.1.1.1.1.1
theorem row31_1 : Interval 31 60 1 1 (-1322746057353077891956054425600000) := verifiedRows31.1.1.1.1.2
theorem row31_2 : Interval 31 60 2 1 (383665744780741507610994278400000) := verifiedRows31.1.1.1.2.1
theorem row31_3 : Interval 31 60 3 1 (251937913885377214288704307200000) := verifiedRows31.1.1.1.2.2
theorem row31_4 : Interval 31 60 4 1 (137974841367271805846185574400000) := verifiedRows31.1.1.2.1.1
theorem row31_5 : Interval 31 60 5 1 (-467789128761470910713561088000000) := verifiedRows31.1.1.2.1.2
theorem row31_6 : Interval 31 60 6 1 (160450075253128270823659929600000) := verifiedRows31.1.1.2.2.1
theorem row31_7 : Interval 31 60 7 1 (62751263705986444488710553600000) := verifiedRows31.1.1.2.2.2.1
theorem row31_8 : Interval 31 60 8 1 (65166322128879108992532480000000) := verifiedRows31.1.1.2.2.2.2
theorem row31_9 : Interval 31 60 9 1 (32315072406943389690573619200000) := verifiedRows31.1.2.1.1.1
theorem row31_10 : Interval 31 60 10 1 (-50679925569083444136247296000000) := verifiedRows31.1.2.1.1.2
theorem row31_11 : Interval 31 60 11 1 (16131484866843493207533158400000) := verifiedRows31.1.2.1.2.1
theorem row31_12 : Interval 31 60 12 1 (-1300552837535757662001561600000) := verifiedRows31.1.2.1.2.2
theorem row31_13 : Interval 31 60 13 1 (-1344332669590039177986048000000) := verifiedRows31.1.2.2.1.1
theorem row31_14 : Interval 31 60 14 1 (-1421412457835128241730355200000) := verifiedRows31.1.2.2.1.2
theorem row31_15 : Interval 31 60 15 1 (7061058141230576208288153600000) := verifiedRows31.1.2.2.2.1
theorem row31_16 : Interval 31 60 16 1 (3903641781502920989501030400000) := verifiedRows31.1.2.2.2.2.1
theorem row31_17 : Interval 31 60 17 1 (9652793635455065681559552000000) := verifiedRows31.1.2.2.2.2.2
theorem row31_18 : Interval 31 60 18 1 (11053716956214759214232371200000) := verifiedRows31.2.1.1.1.1
theorem row31_19 : Interval 31 60 19 1 (7058967401014176834492825600000) := verifiedRows31.2.1.1.1.2
theorem row31_20 : Interval 31 60 20 1 (7659891413632442914622668800000) := verifiedRows31.2.1.1.2.1
theorem row31_21 : Interval 31 60 21 1 (-1339935794212479934817894400000) := verifiedRows31.2.1.1.2.2
theorem row31_22 : Interval 31 60 22 1 (10572784779101287804305408000000) := verifiedRows31.2.1.2.1.1
theorem row31_23 : Interval 31 60 23 1 (-58573569241713098610022809600000) := verifiedRows31.2.1.2.1.2
theorem row31_24 : Interval 31 60 24 1 (-1345978520587254144643891200000) := verifiedRows31.2.1.2.2.1
theorem row31_25 : Interval 31 60 25 1 (-1470590554312940285067264000000) := verifiedRows31.2.1.2.2.2.1
theorem row31_26 : Interval 31 60 26 1 (7010405397194549957650022400000) := verifiedRows31.2.1.2.2.2.2
theorem row31_27 : Interval 31 60 27 1 (-57802748742861244084518912000000) := verifiedRows31.2.2.1.1.1
theorem row31_28 : Interval 31 60 28 1 (-1300074306339286123492147200000) := verifiedRows31.2.2.1.1.2
theorem row31_29 : Interval 31 60 29 1 (6806685134260986318736588800000) := verifiedRows31.2.2.1.2.1
theorem row31_30 : Interval 31 60 30 1 (8072377833911842982854656000000) := verifiedRows31.2.2.1.2.2
theorem row31_31 : Interval 31 60 31 1 (9652793635455065681559552000000) := verifiedRows31.2.2.2.1.1
theorem row31_32 : Interval 31 60 32 1 (5975250388240648428217958400000) := verifiedRows31.2.2.2.1.2
theorem row31_33 : Interval 31 60 33 1 (6807527021479178034531532800000) := verifiedRows31.2.2.2.2.1
theorem row31_34 : Interval 31 60 34 1 (-742268290288309750569369600000) := verifiedRows31.2.2.2.2.2.1
theorem row31_35 : Interval 31 60 35 1 (-50679925569083444136247296000000) := verifiedRows31.2.2.2.2.2.2
theorem amount31 : Interval 31 60 0 36 3135330678172087454601314304000000 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row31_0 row31_1) (stackTickets row31_2 row31_3)) (stackTickets (stackTickets row31_4 row31_5) (stackTickets row31_6 (stackTickets row31_7 row31_8)))) (stackTickets (stackTickets (stackTickets row31_9 row31_10) (stackTickets row31_11 row31_12)) (stackTickets (stackTickets row31_13 row31_14) (stackTickets row31_15 (stackTickets row31_16 row31_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row31_18 row31_19) (stackTickets row31_20 row31_21)) (stackTickets (stackTickets row31_22 row31_23) (stackTickets row31_24 (stackTickets row31_25 row31_26)))) (stackTickets (stackTickets (stackTickets row31_27 row31_28) (stackTickets row31_29 row31_30)) (stackTickets (stackTickets row31_31 row31_32) (stackTickets row31_33 (stackTickets row31_34 row31_35))))))

end
section
/- Yrun43 -/
theorem period43 : Aligned 43 84 := by
  constructor <;> decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedRows43 :
((((((Interval 43 84 0 1 (79072205378822691497849384274493440)) ∧
(Interval 43 84 1 1 (-26447671053937795454893213876224000))) ∧
((Interval 43 84 2 1 (6738553879124269490950376899215360)) ∧
(Interval 43 84 3 1 (4847427740360646144255647274762240)))) ∧
(((Interval 43 84 4 1 (2671692257107153769134127484764160)) ∧
(Interval 43 84 5 1 (-9382893842147244945807370302259200))) ∧
((Interval 43 84 6 1 (2798647362534857854672624901160960)) ∧
((Interval 43 84 7 1 (1237303573887489179308431161425920)) ∧
(Interval 43 84 8 1 (1262926645533770554380269282918400)))))) ∧
((((Interval 43 84 9 1 (641420247542792140050333129768960)) ∧
(Interval 43 84 10 1 (-1013320730035930860340736163840000))) ∧
((Interval 43 84 11 1 (257390896766368397180438147235840)) ∧
(Interval 43 84 12 1 (-24648128276884829219774540021760)))) ∧
(((Interval 43 84 13 1 (-25074419052894292216723695206400)) ∧
(Interval 43 84 14 1 (-27198107889693276897619570851840))) ∧
((Interval 43 84 15 1 (136518958374060719886976501678080)) ∧
((Interval 43 84 16 1 (68562289391872292857619498926080)) ∧
(Interval 43 84 17 1 (185725200780101384837381121638400))))))) ∧
(((((Interval 43 84 18 1 (187673268003181272826806093742080)) ∧
(Interval 43 84 19 1 (136352890114510578659786993172480))) ∧
((Interval 43 84 20 1 (133370986010789252228367054274560)) ∧
(Interval 43 84 21 1 (-25543959649523722259144607006720)))) ∧
(((Interval 43 84 22 1 (204727376023536687289971454771200)) ∧
(Interval 43 84 23 1 (-1020380610248927490945112048926720))) ∧
((Interval 43 84 24 1 (-25093322137210441767867446722560)) ∧
((Interval 43 84 25 1 (-27563715462662275897641192652800)) ∧
(Interval 43 84 26 1 (138705612072433009317230778777600)))))) ∧
((((Interval 43 84 27 1 (-1015224689886895591856930606284800)) ∧
(Interval 43 84 28 1 (-24608510364453165705984957480960))) ∧
((Interval 43 84 29 1 (133729748660066794186321050992640)) ∧
(Interval 43 84 30 1 (138411868487962937861989623398400)))) ∧
(((Interval 43 84 31 1 (185725200780101384837381121638400)) ∧
(Interval 43 84 32 1 (102184129353815607211914732503040))) ∧
((Interval 43 84 33 1 (133903213266352366919480078499840)) ∧
((Interval 43 84 34 1 (-14465417864335678631282705694720)) ∧
(Interval 43 84 35 1 (-1013320730035930860340736163840000)))))))) :=
⟨⟨⟨⟨⟨(pin Meranti.row43_0 (79072205378822691497849384274493440) (by decide +kernel)),
(pin Meranti.row43_1 (-26447671053937795454893213876224000) (by decide +kernel))⟩,
⟨(pin Meranti.row43_2 (6738553879124269490950376899215360) (by decide +kernel)),
(pin Meranti.row43_3 (4847427740360646144255647274762240) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row43_4 (2671692257107153769134127484764160) (by decide +kernel)),
(pin Meranti.row43_5 (-9382893842147244945807370302259200) (by decide +kernel))⟩,
⟨(pin Meranti.row43_6 (2798647362534857854672624901160960) (by decide +kernel)),
⟨(pin Meranti.row43_7 (1237303573887489179308431161425920) (by decide +kernel)),
(pin Meranti.row43_8 (1262926645533770554380269282918400) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(pin Meranti.row43_9 (641420247542792140050333129768960) (by decide +kernel)),
(pin Meranti.row43_10 (-1013320730035930860340736163840000) (by decide +kernel))⟩,
⟨(pin Meranti.row43_11 (257390896766368397180438147235840) (by decide +kernel)),
(pin Meranti.row43_12 (-24648128276884829219774540021760) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row43_13 (-25074419052894292216723695206400) (by decide +kernel)),
(pin Meranti.row43_14 (-27198107889693276897619570851840) (by decide +kernel))⟩,
⟨(pin Meranti.row43_15 (136518958374060719886976501678080) (by decide +kernel)),
⟨(pin Meranti.row43_16 (68562289391872292857619498926080) (by decide +kernel)),
(pin Meranti.row43_17 (185725200780101384837381121638400) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(pin Meranti.row43_18 (187673268003181272826806093742080) (by decide +kernel)),
(pin Meranti.row43_19 (136352890114510578659786993172480) (by decide +kernel))⟩,
⟨(pin Meranti.row43_20 (133370986010789252228367054274560) (by decide +kernel)),
(pin Meranti.row43_21 (-25543959649523722259144607006720) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row43_22 (204727376023536687289971454771200) (by decide +kernel)),
(pin Meranti.row43_23 (-1020380610248927490945112048926720) (by decide +kernel))⟩,
⟨(pin Meranti.row43_24 (-25093322137210441767867446722560) (by decide +kernel)),
⟨(pin Meranti.row43_25 (-27563715462662275897641192652800) (by decide +kernel)),
(pin Meranti.row43_26 (138705612072433009317230778777600) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(pin Meranti.row43_27 (-1015224689886895591856930606284800) (by decide +kernel)),
(pin Meranti.row43_28 (-24608510364453165705984957480960) (by decide +kernel))⟩,
⟨(pin Meranti.row43_29 (133729748660066794186321050992640) (by decide +kernel)),
(pin Meranti.row43_30 (138411868487962937861989623398400) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row43_31 (185725200780101384837381121638400) (by decide +kernel)),
(pin Meranti.row43_32 (102184129353815607211914732503040) (by decide +kernel))⟩,
⟨(pin Meranti.row43_33 (133903213266352366919480078499840) (by decide +kernel)),
⟨(pin Meranti.row43_34 (-14465417864335678631282705694720) (by decide +kernel)),
(pin Meranti.row43_35 (-1013320730035930860340736163840000) (by decide +kernel))⟩⟩⟩⟩⟩⟩

theorem row43_0 : Interval 43 84 0 1 (79072205378822691497849384274493440) := verifiedRows43.1.1.1.1.1
theorem row43_1 : Interval 43 84 1 1 (-26447671053937795454893213876224000) := verifiedRows43.1.1.1.1.2
theorem row43_2 : Interval 43 84 2 1 (6738553879124269490950376899215360) := verifiedRows43.1.1.1.2.1
theorem row43_3 : Interval 43 84 3 1 (4847427740360646144255647274762240) := verifiedRows43.1.1.1.2.2
theorem row43_4 : Interval 43 84 4 1 (2671692257107153769134127484764160) := verifiedRows43.1.1.2.1.1
theorem row43_5 : Interval 43 84 5 1 (-9382893842147244945807370302259200) := verifiedRows43.1.1.2.1.2
theorem row43_6 : Interval 43 84 6 1 (2798647362534857854672624901160960) := verifiedRows43.1.1.2.2.1
theorem row43_7 : Interval 43 84 7 1 (1237303573887489179308431161425920) := verifiedRows43.1.1.2.2.2.1
theorem row43_8 : Interval 43 84 8 1 (1262926645533770554380269282918400) := verifiedRows43.1.1.2.2.2.2
theorem row43_9 : Interval 43 84 9 1 (641420247542792140050333129768960) := verifiedRows43.1.2.1.1.1
theorem row43_10 : Interval 43 84 10 1 (-1013320730035930860340736163840000) := verifiedRows43.1.2.1.1.2
theorem row43_11 : Interval 43 84 11 1 (257390896766368397180438147235840) := verifiedRows43.1.2.1.2.1
theorem row43_12 : Interval 43 84 12 1 (-24648128276884829219774540021760) := verifiedRows43.1.2.1.2.2
theorem row43_13 : Interval 43 84 13 1 (-25074419052894292216723695206400) := verifiedRows43.1.2.2.1.1
theorem row43_14 : Interval 43 84 14 1 (-27198107889693276897619570851840) := verifiedRows43.1.2.2.1.2
theorem row43_15 : Interval 43 84 15 1 (136518958374060719886976501678080) := verifiedRows43.1.2.2.2.1
theorem row43_16 : Interval 43 84 16 1 (68562289391872292857619498926080) := verifiedRows43.1.2.2.2.2.1
theorem row43_17 : Interval 43 84 17 1 (185725200780101384837381121638400) := verifiedRows43.1.2.2.2.2.2
theorem row43_18 : Interval 43 84 18 1 (187673268003181272826806093742080) := verifiedRows43.2.1.1.1.1
theorem row43_19 : Interval 43 84 19 1 (136352890114510578659786993172480) := verifiedRows43.2.1.1.1.2
theorem row43_20 : Interval 43 84 20 1 (133370986010789252228367054274560) := verifiedRows43.2.1.1.2.1
theorem row43_21 : Interval 43 84 21 1 (-25543959649523722259144607006720) := verifiedRows43.2.1.1.2.2
theorem row43_22 : Interval 43 84 22 1 (204727376023536687289971454771200) := verifiedRows43.2.1.2.1.1
theorem row43_23 : Interval 43 84 23 1 (-1020380610248927490945112048926720) := verifiedRows43.2.1.2.1.2
theorem row43_24 : Interval 43 84 24 1 (-25093322137210441767867446722560) := verifiedRows43.2.1.2.2.1
theorem row43_25 : Interval 43 84 25 1 (-27563715462662275897641192652800) := verifiedRows43.2.1.2.2.2.1
theorem row43_26 : Interval 43 84 26 1 (138705612072433009317230778777600) := verifiedRows43.2.1.2.2.2.2
theorem row43_27 : Interval 43 84 27 1 (-1015224689886895591856930606284800) := verifiedRows43.2.2.1.1.1
theorem row43_28 : Interval 43 84 28 1 (-24608510364453165705984957480960) := verifiedRows43.2.2.1.1.2
theorem row43_29 : Interval 43 84 29 1 (133729748660066794186321050992640) := verifiedRows43.2.2.1.2.1
theorem row43_30 : Interval 43 84 30 1 (138411868487962937861989623398400) := verifiedRows43.2.2.1.2.2
theorem row43_31 : Interval 43 84 31 1 (185725200780101384837381121638400) := verifiedRows43.2.2.2.1.1
theorem row43_32 : Interval 43 84 32 1 (102184129353815607211914732503040) := verifiedRows43.2.2.2.1.2
theorem row43_33 : Interval 43 84 33 1 (133903213266352366919480078499840) := verifiedRows43.2.2.2.2.1
theorem row43_34 : Interval 43 84 34 1 (-14465417864335678631282705694720) := verifiedRows43.2.2.2.2.2.1
theorem row43_35 : Interval 43 84 35 1 (-1013320730035930860340736163840000) := verifiedRows43.2.2.2.2.2.2
theorem amount43 : Interval 43 84 0 36 61326151486008440429922720782745600 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row43_0 row43_1) (stackTickets row43_2 row43_3)) (stackTickets (stackTickets row43_4 row43_5) (stackTickets row43_6 (stackTickets row43_7 row43_8)))) (stackTickets (stackTickets (stackTickets row43_9 row43_10) (stackTickets row43_11 row43_12)) (stackTickets (stackTickets row43_13 row43_14) (stackTickets row43_15 (stackTickets row43_16 row43_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row43_18 row43_19) (stackTickets row43_20 row43_21)) (stackTickets (stackTickets row43_22 row43_23) (stackTickets row43_24 (stackTickets row43_25 row43_26)))) (stackTickets (stackTickets (stackTickets row43_27 row43_28) (stackTickets row43_29 row43_30)) (stackTickets (stackTickets row43_31 row43_32) (stackTickets row43_33 (stackTickets row43_34 row43_35))))))

end
section
/- Yrun73 -/
theorem period73 : Aligned 73 36 := by
  constructor <;> decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedRows73 :
((((((Interval 73 36 0 1 (47562624721569476653015703224320)) ∧
(Interval 73 36 1 1 (-15810813788998716876558591590400))) ∧
((Interval 73 36 2 1 (5023359052064688250698785095680)) ∧
(Interval 73 36 3 1 (2969119590963681679419082014720)))) ∧
(((Interval 73 36 4 1 (1562809137272144551674044743680)) ∧
(Interval 73 36 5 1 (-9856592601561699095044643880960))) ∧
((Interval 73 36 6 1 (18529412591299917147078131712000)) ∧
((Interval 73 36 7 1 (1835685270195811146412956057600)) ∧
(Interval 73 36 8 1 (1706130093751641660751903457280)))))) ∧
((((Interval 73 36 9 1 (873764337244018094027204198400)) ∧
(Interval 73 36 10 1 (-1072950337083978516644663132160))) ∧
((Interval 73 36 11 1 (1697550285697213807023473295360)) ∧
(Interval 73 36 12 1 (-37876303673688595015328071680)))) ∧
(((Interval 73 36 13 1 (-35726139637606972171474698240)) ∧
(Interval 73 36 14 1 (-42824984546511968887772282880))) ∧
((Interval 73 36 15 1 (186344311089169314408699002880)) ∧
((Interval 73 36 16 1 (105730751484990356218781368320)) ∧
(Interval 73 36 17 1 (206026518365317076053382922240))))))) ∧
(((((Interval 73 36 18 1 (1264135957337915828725025341440)) ∧
(Interval 73 36 19 1 (184945195413617508594934087680))) ∧
((Interval 73 36 20 1 (218195734963035281150202347520)) ∧
(Interval 73 36 21 1 (-36356427234947841866260807680)))) ∧
(((Interval 73 36 22 1 (231204640379122197173297479680)) ∧
(Interval 73 36 23 1 (-6779539350167568298175480463360))) ∧
((Interval 73 36 24 1 (-35669076997071341313400504320)) ∧
((Interval 73 36 25 1 (-41170525773845109740603965440)) ∧
(Interval 73 36 26 1 (189856621184255172388784701440)))))) ∧
((((Interval 73 36 27 1 (-1192405778666481410812642590720)) ∧
(Interval 73 36 28 1 (-37917086554629767239890370560))) ∧
((Interval 73 36 29 1 (199810800137031811494366412800)) ∧
(Interval 73 36 30 1 (208107577873909249814046965760)))) ∧
(((Interval 73 36 31 1 (205669286211289576891094138880)) ∧
(Interval 73 36 32 1 (696472920504216444358266716160))) ∧
((Interval 73 36 33 1 (199113492402112913382939033600)) ∧
((Interval 73 36 34 1 (-19925396445566834263436820480)) ∧
(Interval 73 36 35 1 (-1068075928829530341158902824960)))))))) :=
⟨⟨⟨⟨⟨(pin Meranti.row73_0 (47562624721569476653015703224320) (by decide +kernel)),
(pin Meranti.row73_1 (-15810813788998716876558591590400) (by decide +kernel))⟩,
⟨(pin Meranti.row73_2 (5023359052064688250698785095680) (by decide +kernel)),
(pin Meranti.row73_3 (2969119590963681679419082014720) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row73_4 (1562809137272144551674044743680) (by decide +kernel)),
(pin Meranti.row73_5 (-9856592601561699095044643880960) (by decide +kernel))⟩,
⟨(pin Meranti.row73_6 (18529412591299917147078131712000) (by decide +kernel)),
⟨(pin Meranti.row73_7 (1835685270195811146412956057600) (by decide +kernel)),
(pin Meranti.row73_8 (1706130093751641660751903457280) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(pin Meranti.row73_9 (873764337244018094027204198400) (by decide +kernel)),
(pin Meranti.row73_10 (-1072950337083978516644663132160) (by decide +kernel))⟩,
⟨(pin Meranti.row73_11 (1697550285697213807023473295360) (by decide +kernel)),
(pin Meranti.row73_12 (-37876303673688595015328071680) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row73_13 (-35726139637606972171474698240) (by decide +kernel)),
(pin Meranti.row73_14 (-42824984546511968887772282880) (by decide +kernel))⟩,
⟨(pin Meranti.row73_15 (186344311089169314408699002880) (by decide +kernel)),
⟨(pin Meranti.row73_16 (105730751484990356218781368320) (by decide +kernel)),
(pin Meranti.row73_17 (206026518365317076053382922240) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(pin Meranti.row73_18 (1264135957337915828725025341440) (by decide +kernel)),
(pin Meranti.row73_19 (184945195413617508594934087680) (by decide +kernel))⟩,
⟨(pin Meranti.row73_20 (218195734963035281150202347520) (by decide +kernel)),
(pin Meranti.row73_21 (-36356427234947841866260807680) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row73_22 (231204640379122197173297479680) (by decide +kernel)),
(pin Meranti.row73_23 (-6779539350167568298175480463360) (by decide +kernel))⟩,
⟨(pin Meranti.row73_24 (-35669076997071341313400504320) (by decide +kernel)),
⟨(pin Meranti.row73_25 (-41170525773845109740603965440) (by decide +kernel)),
(pin Meranti.row73_26 (189856621184255172388784701440) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(pin Meranti.row73_27 (-1192405778666481410812642590720) (by decide +kernel)),
(pin Meranti.row73_28 (-37917086554629767239890370560) (by decide +kernel))⟩,
⟨(pin Meranti.row73_29 (199810800137031811494366412800) (by decide +kernel)),
(pin Meranti.row73_30 (208107577873909249814046965760) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row73_31 (205669286211289576891094138880) (by decide +kernel)),
(pin Meranti.row73_32 (696472920504216444358266716160) (by decide +kernel))⟩,
⟨(pin Meranti.row73_33 (199113492402112913382939033600) (by decide +kernel)),
⟨(pin Meranti.row73_34 (-19925396445566834263436820480) (by decide +kernel)),
(pin Meranti.row73_35 (-1068075928829530341158902824960) (by decide +kernel))⟩⟩⟩⟩⟩⟩

theorem row73_0 : Interval 73 36 0 1 (47562624721569476653015703224320) := verifiedRows73.1.1.1.1.1
theorem row73_1 : Interval 73 36 1 1 (-15810813788998716876558591590400) := verifiedRows73.1.1.1.1.2
theorem row73_2 : Interval 73 36 2 1 (5023359052064688250698785095680) := verifiedRows73.1.1.1.2.1
theorem row73_3 : Interval 73 36 3 1 (2969119590963681679419082014720) := verifiedRows73.1.1.1.2.2
theorem row73_4 : Interval 73 36 4 1 (1562809137272144551674044743680) := verifiedRows73.1.1.2.1.1
theorem row73_5 : Interval 73 36 5 1 (-9856592601561699095044643880960) := verifiedRows73.1.1.2.1.2
theorem row73_6 : Interval 73 36 6 1 (18529412591299917147078131712000) := verifiedRows73.1.1.2.2.1
theorem row73_7 : Interval 73 36 7 1 (1835685270195811146412956057600) := verifiedRows73.1.1.2.2.2.1
theorem row73_8 : Interval 73 36 8 1 (1706130093751641660751903457280) := verifiedRows73.1.1.2.2.2.2
theorem row73_9 : Interval 73 36 9 1 (873764337244018094027204198400) := verifiedRows73.1.2.1.1.1
theorem row73_10 : Interval 73 36 10 1 (-1072950337083978516644663132160) := verifiedRows73.1.2.1.1.2
theorem row73_11 : Interval 73 36 11 1 (1697550285697213807023473295360) := verifiedRows73.1.2.1.2.1
theorem row73_12 : Interval 73 36 12 1 (-37876303673688595015328071680) := verifiedRows73.1.2.1.2.2
theorem row73_13 : Interval 73 36 13 1 (-35726139637606972171474698240) := verifiedRows73.1.2.2.1.1
theorem row73_14 : Interval 73 36 14 1 (-42824984546511968887772282880) := verifiedRows73.1.2.2.1.2
theorem row73_15 : Interval 73 36 15 1 (186344311089169314408699002880) := verifiedRows73.1.2.2.2.1
theorem row73_16 : Interval 73 36 16 1 (105730751484990356218781368320) := verifiedRows73.1.2.2.2.2.1
theorem row73_17 : Interval 73 36 17 1 (206026518365317076053382922240) := verifiedRows73.1.2.2.2.2.2
theorem row73_18 : Interval 73 36 18 1 (1264135957337915828725025341440) := verifiedRows73.2.1.1.1.1
theorem row73_19 : Interval 73 36 19 1 (184945195413617508594934087680) := verifiedRows73.2.1.1.1.2
theorem row73_20 : Interval 73 36 20 1 (218195734963035281150202347520) := verifiedRows73.2.1.1.2.1
theorem row73_21 : Interval 73 36 21 1 (-36356427234947841866260807680) := verifiedRows73.2.1.1.2.2
theorem row73_22 : Interval 73 36 22 1 (231204640379122197173297479680) := verifiedRows73.2.1.2.1.1
theorem row73_23 : Interval 73 36 23 1 (-6779539350167568298175480463360) := verifiedRows73.2.1.2.1.2
theorem row73_24 : Interval 73 36 24 1 (-35669076997071341313400504320) := verifiedRows73.2.1.2.2.1
theorem row73_25 : Interval 73 36 25 1 (-41170525773845109740603965440) := verifiedRows73.2.1.2.2.2.1
theorem row73_26 : Interval 73 36 26 1 (189856621184255172388784701440) := verifiedRows73.2.1.2.2.2.2
theorem row73_27 : Interval 73 36 27 1 (-1192405778666481410812642590720) := verifiedRows73.2.2.1.1.1
theorem row73_28 : Interval 73 36 28 1 (-37917086554629767239890370560) := verifiedRows73.2.2.1.1.2
theorem row73_29 : Interval 73 36 29 1 (199810800137031811494366412800) := verifiedRows73.2.2.1.2.1
theorem row73_30 : Interval 73 36 30 1 (208107577873909249814046965760) := verifiedRows73.2.2.1.2.2
theorem row73_31 : Interval 73 36 31 1 (205669286211289576891094138880) := verifiedRows73.2.2.2.1.1
theorem row73_32 : Interval 73 36 32 1 (696472920504216444358266716160) := verifiedRows73.2.2.2.1.2
theorem row73_33 : Interval 73 36 33 1 (199113492402112913382939033600) := verifiedRows73.2.2.2.2.1
theorem row73_34 : Interval 73 36 34 1 (-19925396445566834263436820480) := verifiedRows73.2.2.2.2.2.1
theorem row73_35 : Interval 73 36 35 1 (-1068075928829530341158902824960) := verifiedRows73.2.2.2.2.2.2
theorem amount73 : Interval 73 36 0 36 49788225161232732751862012313600 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row73_0 row73_1) (stackTickets row73_2 row73_3)) (stackTickets (stackTickets row73_4 row73_5) (stackTickets row73_6 (stackTickets row73_7 row73_8)))) (stackTickets (stackTickets (stackTickets row73_9 row73_10) (stackTickets row73_11 row73_12)) (stackTickets (stackTickets row73_13 row73_14) (stackTickets row73_15 (stackTickets row73_16 row73_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row73_18 row73_19) (stackTickets row73_20 row73_21)) (stackTickets (stackTickets row73_22 row73_23) (stackTickets row73_24 (stackTickets row73_25 row73_26)))) (stackTickets (stackTickets (stackTickets row73_27 row73_28) (stackTickets row73_29 row73_30)) (stackTickets (stackTickets row73_31 row73_32) (stackTickets row73_33 (stackTickets row73_34 row73_35))))))

end
section
/- Yrun127 -/
theorem period127 : Aligned 127 84 := by
  constructor <;> decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedRows127 :
((((((Interval 127 84 0 1 (202401290158517570139175006167367680)) ∧
(Interval 127 84 1 1 (-67836249061598189175120125818306560))) ∧
((Interval 127 84 2 1 (18928080803305526292503452786360320)) ∧
(Interval 127 84 3 1 (12730324472607367183816030672650240)))) ∧
(((Interval 127 84 4 1 (7023099370527000218314514072862720)) ∧
(Interval 127 84 5 1 (-24017413071668751580700378293862400))) ∧
((Interval 127 84 6 1 (7916666963404885919473766152273920)) ∧
((Interval 127 84 7 1 (3200094096558143116703408880353280)) ∧
(Interval 127 84 8 1 (3309444239162997817666562445803520)))))) ∧
((((Interval 127 84 9 1 (1656966236375469008360940314296320)) ∧
(Interval 127 84 10 1 (-2599090002360083876441384130969600))) ∧
((Interval 127 84 11 1 (779135985335611208958002834964480)) ∧
(Interval 127 84 12 1 (-65358762590579291628687253831680)))) ∧
(((Interval 127 84 13 1 (-67312529849880592426231104798720)) ∧
(Interval 127 84 14 1 (-72029443146415654080759201792000))) ∧
((Interval 127 84 15 1 (358306180104912920329757613096960)) ∧
((Interval 127 84 16 1 (192851341433336176576724226539520)) ∧
(Interval 127 84 17 1 (487751895502197976391418799718400))))))) ∧
(((((Interval 127 84 18 1 (540141107962857278724851336478720)) ∧
(Interval 127 84 19 1 (358066032704688202360794812252160))) ∧
((Interval 127 84 20 1 (376557282650735679430985357721600)) ∧
(Interval 127 84 21 1 (-67685197554784606485341011968000)))) ∧
(((Interval 127 84 22 1 (538168534140000016729081538150400)) ∧
(Interval 127 84 23 1 (-2888623482033722067854833169203200))) ∧
((Interval 127 84 24 1 (-67394471891941660423060885340160)) ∧
((Interval 127 84 25 1 (-74131437918764422010592590561280)) ∧
(Interval 127 84 26 1 (358996728847326296654360912855040)))))) ∧
((((Interval 127 84 27 1 (-2851688256618535034652120947097600)) ∧
(Interval 127 84 28 1 (-65303343292988816217156731535360))) ∧
((Interval 127 84 29 1 (346650508593041117377438867783680)) ∧
(Interval 127 84 30 1 (395704401224975597637917705502720)))) ∧
(((Interval 127 84 31 1 (487751895502197976391418799718400)) ∧
(Interval 127 84 32 1 (293867859394472218515945585377280))) ∧
((Interval 127 84 33 1 (346852505883272712782344177582080)) ∧
((Interval 127 84 34 1 (-38051025614690653300006877921280)) ∧
(Interval 127 84 35 1 (-2599090002360083876441384130969600)))))))) :=
⟨⟨⟨⟨⟨(pin Meranti.row127_0 (202401290158517570139175006167367680) (by decide +kernel)),
(pin Meranti.row127_1 (-67836249061598189175120125818306560) (by decide +kernel))⟩,
⟨(pin Meranti.row127_2 (18928080803305526292503452786360320) (by decide +kernel)),
(pin Meranti.row127_3 (12730324472607367183816030672650240) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row127_4 (7023099370527000218314514072862720) (by decide +kernel)),
(pin Meranti.row127_5 (-24017413071668751580700378293862400) (by decide +kernel))⟩,
⟨(pin Meranti.row127_6 (7916666963404885919473766152273920) (by decide +kernel)),
⟨(pin Meranti.row127_7 (3200094096558143116703408880353280) (by decide +kernel)),
(pin Meranti.row127_8 (3309444239162997817666562445803520) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(pin Meranti.row127_9 (1656966236375469008360940314296320) (by decide +kernel)),
(pin Meranti.row127_10 (-2599090002360083876441384130969600) (by decide +kernel))⟩,
⟨(pin Meranti.row127_11 (779135985335611208958002834964480) (by decide +kernel)),
(pin Meranti.row127_12 (-65358762590579291628687253831680) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row127_13 (-67312529849880592426231104798720) (by decide +kernel)),
(pin Meranti.row127_14 (-72029443146415654080759201792000) (by decide +kernel))⟩,
⟨(pin Meranti.row127_15 (358306180104912920329757613096960) (by decide +kernel)),
⟨(pin Meranti.row127_16 (192851341433336176576724226539520) (by decide +kernel)),
(pin Meranti.row127_17 (487751895502197976391418799718400) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(pin Meranti.row127_18 (540141107962857278724851336478720) (by decide +kernel)),
(pin Meranti.row127_19 (358066032704688202360794812252160) (by decide +kernel))⟩,
⟨(pin Meranti.row127_20 (376557282650735679430985357721600) (by decide +kernel)),
(pin Meranti.row127_21 (-67685197554784606485341011968000) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row127_22 (538168534140000016729081538150400) (by decide +kernel)),
(pin Meranti.row127_23 (-2888623482033722067854833169203200) (by decide +kernel))⟩,
⟨(pin Meranti.row127_24 (-67394471891941660423060885340160) (by decide +kernel)),
⟨(pin Meranti.row127_25 (-74131437918764422010592590561280) (by decide +kernel)),
(pin Meranti.row127_26 (358996728847326296654360912855040) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(pin Meranti.row127_27 (-2851688256618535034652120947097600) (by decide +kernel)),
(pin Meranti.row127_28 (-65303343292988816217156731535360) (by decide +kernel))⟩,
⟨(pin Meranti.row127_29 (346650508593041117377438867783680) (by decide +kernel)),
(pin Meranti.row127_30 (395704401224975597637917705502720) (by decide +kernel))⟩⟩,
⟨⟨(pin Meranti.row127_31 (487751895502197976391418799718400) (by decide +kernel)),
(pin Meranti.row127_32 (293867859394472218515945585377280) (by decide +kernel))⟩,
⟨(pin Meranti.row127_33 (346852505883272712782344177582080) (by decide +kernel)),
⟨(pin Meranti.row127_34 (-38051025614690653300006877921280) (by decide +kernel)),
(pin Meranti.row127_35 (-2599090002360083876441384130969600) (by decide +kernel))⟩⟩⟩⟩⟩⟩

theorem row127_0 : Interval 127 84 0 1 (202401290158517570139175006167367680) := verifiedRows127.1.1.1.1.1
theorem row127_1 : Interval 127 84 1 1 (-67836249061598189175120125818306560) := verifiedRows127.1.1.1.1.2
theorem row127_2 : Interval 127 84 2 1 (18928080803305526292503452786360320) := verifiedRows127.1.1.1.2.1
theorem row127_3 : Interval 127 84 3 1 (12730324472607367183816030672650240) := verifiedRows127.1.1.1.2.2
theorem row127_4 : Interval 127 84 4 1 (7023099370527000218314514072862720) := verifiedRows127.1.1.2.1.1
theorem row127_5 : Interval 127 84 5 1 (-24017413071668751580700378293862400) := verifiedRows127.1.1.2.1.2
theorem row127_6 : Interval 127 84 6 1 (7916666963404885919473766152273920) := verifiedRows127.1.1.2.2.1
theorem row127_7 : Interval 127 84 7 1 (3200094096558143116703408880353280) := verifiedRows127.1.1.2.2.2.1
theorem row127_8 : Interval 127 84 8 1 (3309444239162997817666562445803520) := verifiedRows127.1.1.2.2.2.2
theorem row127_9 : Interval 127 84 9 1 (1656966236375469008360940314296320) := verifiedRows127.1.2.1.1.1
theorem row127_10 : Interval 127 84 10 1 (-2599090002360083876441384130969600) := verifiedRows127.1.2.1.1.2
theorem row127_11 : Interval 127 84 11 1 (779135985335611208958002834964480) := verifiedRows127.1.2.1.2.1
theorem row127_12 : Interval 127 84 12 1 (-65358762590579291628687253831680) := verifiedRows127.1.2.1.2.2
theorem row127_13 : Interval 127 84 13 1 (-67312529849880592426231104798720) := verifiedRows127.1.2.2.1.1
theorem row127_14 : Interval 127 84 14 1 (-72029443146415654080759201792000) := verifiedRows127.1.2.2.1.2
theorem row127_15 : Interval 127 84 15 1 (358306180104912920329757613096960) := verifiedRows127.1.2.2.2.1
theorem row127_16 : Interval 127 84 16 1 (192851341433336176576724226539520) := verifiedRows127.1.2.2.2.2.1
theorem row127_17 : Interval 127 84 17 1 (487751895502197976391418799718400) := verifiedRows127.1.2.2.2.2.2
theorem row127_18 : Interval 127 84 18 1 (540141107962857278724851336478720) := verifiedRows127.2.1.1.1.1
theorem row127_19 : Interval 127 84 19 1 (358066032704688202360794812252160) := verifiedRows127.2.1.1.1.2
theorem row127_20 : Interval 127 84 20 1 (376557282650735679430985357721600) := verifiedRows127.2.1.1.2.1
theorem row127_21 : Interval 127 84 21 1 (-67685197554784606485341011968000) := verifiedRows127.2.1.1.2.2
theorem row127_22 : Interval 127 84 22 1 (538168534140000016729081538150400) := verifiedRows127.2.1.2.1.1
theorem row127_23 : Interval 127 84 23 1 (-2888623482033722067854833169203200) := verifiedRows127.2.1.2.1.2
theorem row127_24 : Interval 127 84 24 1 (-67394471891941660423060885340160) := verifiedRows127.2.1.2.2.1
theorem row127_25 : Interval 127 84 25 1 (-74131437918764422010592590561280) := verifiedRows127.2.1.2.2.2.1
theorem row127_26 : Interval 127 84 26 1 (358996728847326296654360912855040) := verifiedRows127.2.1.2.2.2.2
theorem row127_27 : Interval 127 84 27 1 (-2851688256618535034652120947097600) := verifiedRows127.2.2.1.1.1
theorem row127_28 : Interval 127 84 28 1 (-65303343292988816217156731535360) := verifiedRows127.2.2.1.1.2
theorem row127_29 : Interval 127 84 29 1 (346650508593041117377438867783680) := verifiedRows127.2.2.1.2.1
theorem row127_30 : Interval 127 84 30 1 (395704401224975597637917705502720) := verifiedRows127.2.2.1.2.2
theorem row127_31 : Interval 127 84 31 1 (487751895502197976391418799718400) := verifiedRows127.2.2.2.1.1
theorem row127_32 : Interval 127 84 32 1 (293867859394472218515945585377280) := verifiedRows127.2.2.2.1.2
theorem row127_33 : Interval 127 84 33 1 (346852505883272712782344177582080) := verifiedRows127.2.2.2.2.1
theorem row127_34 : Interval 127 84 34 1 (-38051025614690653300006877921280) := verifiedRows127.2.2.2.2.2.1
theorem row127_35 : Interval 127 84 35 1 (-2599090002360083876441384130969600) := verifiedRows127.2.2.2.2.2.2
theorem amount127 : Interval 127 84 0 36 159717348511239173767092661911552000 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row127_0 row127_1) (stackTickets row127_2 row127_3)) (stackTickets (stackTickets row127_4 row127_5) (stackTickets row127_6 (stackTickets row127_7 row127_8)))) (stackTickets (stackTickets (stackTickets row127_9 row127_10) (stackTickets row127_11 row127_12)) (stackTickets (stackTickets row127_13 row127_14) (stackTickets row127_15 (stackTickets row127_16 row127_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row127_18 row127_19) (stackTickets row127_20 row127_21)) (stackTickets (stackTickets row127_22 row127_23) (stackTickets row127_24 (stackTickets row127_25 row127_26)))) (stackTickets (stackTickets (stackTickets row127_27 row127_28) (stackTickets row127_29 row127_30)) (stackTickets (stackTickets row127_31 row127_32) (stackTickets row127_33 (stackTickets row127_34 row127_35))))))

end
end
end Linnik2.Meranti.Violet

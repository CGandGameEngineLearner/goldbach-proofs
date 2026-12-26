import Mathlib

/- For a point of order twenty-three the two cyclic traces give a
   rational point on the genus two curve with equation y^2 = F(x).
   The local configuration forces x to be nonzero with positive
   valuation at two. To rule this out we descend on quadratic
   polynomials representing pairs of points. The two cubic fields
   are isomorphic. Their norm classes and residues modulo four supply
   a common scalar making both evaluations squares. A sign choice and
   interpolation give the next quadratic. Its local depth drops by one.
   The arithmetic also uses the accepted level thirteen work and
   Michael Stoll's resultant formula in FieldMordellWeil.MathlibBasic.
   The norm and interpolation arguments are included below. -/

noncomputable section
namespace Level23
open Polynomial
def fa : ℚ[X] := 1-X^2+X^3
def fb : ℚ[X] := 1-8*X+3*X^2-7*X^3
def F : ℚ[X] := (1-X^2+X^3)*(1-8*X+3*X^2-7*X^3)
def U (r δ : ℚ) : ℚ[X] := (X - C r)^2 - C δ
def R (r A B : ℚ) : ℚ[X] := C A + C B * (X - C r)
end Level23
end

-- A local descent at two using the quadratic factor and cubic interpolant.

namespace Level23

def E (x : ℚ) (a : ℤ) := x ≠ 0 ∧ padicValRat 2 x = a
def V (x : ℚ) (a : ℤ) := x = 0 ∨ a ≤ padicValRat 2 x

variable {x y z : ℚ} {a b c : ℤ}

lemma E.ne (h : E x a) : x ≠ 0 := h.1
lemma E.eq (h : E x a) : padicValRat 2 x = a := h.2
lemma E.v (h : E x a) : V x a := Or.inr h.eq.ge
lemma V.w (h : V x a) (hb : b ≤ a) : V x b := h.imp_right (le_trans hb)
lemma E.w (h : E x a) (hb : b ≤ a) : V x b := h.v.w hb
lemma E.bound (h : E x a) (hv : V x b) : b ≤ a := by rw [← h.eq]; exact hv.resolve_left h.ne
lemma E.atEq (h : E x a) (hb : a = b) : E x b := hb ▸ h
lemma E.diff (h : E x a) (k : E x b) : a = b := h.eq.symm.trans k.eq
lemma vz (a : ℤ) : V 0 a := Or.inl rfl
lemma e1 : E 1 0 := ⟨one_ne_zero,padicValRat.one⟩
lemma e2 : E 2 1 := ⟨by norm_num, by simpa using padicValRat.self (p := 2) (by decide)⟩

lemma E.neg (h : E x a) : E (-x) a :=
  ⟨neg_ne_zero.mpr h.ne, by rw [padicValRat.neg,h.eq]⟩

lemma E.mul (h : E x a) (k : E y b) : E (x*y) (a+b) :=
  ⟨mul_ne_zero h.ne k.ne,by rw [padicValRat.mul h.ne k.ne,h.eq,k.eq]⟩

lemma E.div (h : E x a) (k : E y b) : E (x/y) (a-b) :=
  ⟨div_ne_zero h.ne k.ne,by rw [padicValRat.div h.ne k.ne,h.eq,k.eq]⟩

lemma E.sq (h : E x a) : E (x^2) (2*a) :=
  ⟨pow_ne_zero _ h.ne,by rw [padicValRat.pow,h.eq]; norm_num⟩

lemma V.next (h : V x a) : E x a ∨ V x (a+1) := by
  unfold V E at *
  by_cases hx : x=0 <;> simp [hx] at * <;> omega

lemma V.neg (h : V x a) : V (-x) a := by simpa [V,padicValRat.neg] using h

lemma V.mul (h : V x a) (k : V y b) : V (x*y) (a+b) := by
  by_cases he : x*y=0
  · exact Or.inl he
  have hx := left_ne_zero_of_mul he
  have hy := right_ne_zero_of_mul he
  right
  rw [padicValRat.mul hx hy]
  exact add_le_add (h.resolve_left hx) (k.resolve_left hy)

lemma V.div (h : V x a) (k : E y b) : V (x/y) (a-b) := by
  by_cases he : x=0
  · left; rw [he,zero_div]
  right
  rw [padicValRat.div he k.ne,k.eq]
  have := h.resolve_left he
  omega

lemma V.sq (h : V x a) : V (x^2) (2*a) := by
  rw [pow_two,two_mul]
  exact h.mul h

lemma V.unsq (h : V (x^2) a) (hh : 2*b ≤ a) : V x b := by
  by_cases he : x=0
  · exact Or.inl he
  have hv := h.resolve_left (pow_ne_zero _ he)
  rw [padicValRat.pow] at hv
  right
  omega

lemma V.add (h : V x a) (k : V y a) : V (x+y) a := by
  rcases h with rfl|h
  · rwa [zero_add]
  rcases k with rfl|k
  · rw [add_zero]; exact Or.inr h
  by_cases he : x+y=0
  · exact Or.inl he
  exact Or.inr (le_trans (le_min h k) (padicValRat.min_le_padicValRat_add he))

lemma V.sub (h : V x a) (k : V y a) : V (x-y) a := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma V.unmul (h : V (x*y) a) (k : E x b) : V y (a-b) := by
  have he := h.div k
  rwa [mul_div_cancel_left₀ _ k.ne] at he

lemma V.unmulR (h : V (x*y) a) (k : E y b) : V x (a-b) := by
  rw [mul_comm] at h
  exact h.unmul k

lemma E.add (h : E x a) (k : V y b) (hl : a < b) : E (x+y) a := by
  rcases k with rfl|k
  · rwa [add_zero]
  by_cases hy : y=0
  · rwa [hy,add_zero]
  have lt : padicValRat 2 x < padicValRat 2 y := by rw [h.eq]; omega
  have hn : x+y ≠ 0 := by
    intro he
    have hh : x = -y := by linarith
    rw [hh,padicValRat.neg] at lt
    omega
  exact ⟨hn, (padicValRat.add_eq_of_lt hn h.ne hy lt).trans h.eq⟩

lemma E.sub (h : E x a) (k : V y b) (hl : a < b) : E (x-y) a := by
  rw [sub_eq_add_neg]
  exact h.add k.neg hl

lemma E.addR (h : E y a) (k : V x b) (hl : a < b) : E (x+y) a := by
  rw [add_comm]
  exact h.add k hl

lemma e4 : E 4 2 := by
  rw [show (4:ℚ)=2*2 by norm_num]
  exact e2.mul e2

lemma e8 : E 8 3 := by
  rw [show (8:ℚ)=2*4 by norm_num]
  exact e2.mul e4

def Z : Subring ℚ :=
  Subring.mk' {x | V x 0}
    ⟨⟨{x | V x 0},fun a b => V.mul a b⟩,e1.v⟩
    ⟨⟨⟨{x | V x 0},fun a b => V.add a b⟩,vz 0⟩,fun a => V.neg a⟩
    rfl rfl

lemma odd_den (h : V x 0) : (x.den : ZMod 2) = 1 := by
  have hh : multiplicity 2 x.den = 0 := by
    rcases h with rfl|h
    · simp
    have hc := x.num_or_den_zero_padicVal Nat.prime_two
    rw [padicValRat_def] at h
    omega
  have hn : ¬2 ∣ x.den := mt (dvd_iff_multiplicity_ne_zero x.den_nz).mp (not_not.mpr hh)
  have hn' : (x.den:ZMod 2) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hn
  exact (show ∀ a : ZMod 2, a ≠ 0 → a=1 by decide +kernel) _ hn'

def red : Z →+* ZMod 2 where
  toFun x := ((x:ℚ).num : ZMod 2)
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by
    let z := x+y
    have h : ((z:ℚ).num : ℚ) / (z:ℚ).den =
        ((x:ℚ).num : ℚ) / (x:ℚ).den + ((y:ℚ).num : ℚ) / (y:ℚ).den := by
      simp [Rat.num_div_den,z]
    have hx := (x:ℚ).den_pos
    have hy := (y:ℚ).den_pos
    have hz := (z:ℚ).den_pos
    have hi : (z:ℚ).num*(x:ℚ).den*(y:ℚ).den =
        ((x:ℚ).num*(y:ℚ).den + (y:ℚ).num*(x:ℚ).den)*(z:ℚ).den := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      field_simp at h
      linear_combination h
    have hh := congrArg (Int.cast : ℤ → ZMod 2) hi
    push_cast at hh
    rw [odd_den x.property,odd_den y.property,odd_den z.property] at hh
    simpa only [mul_one] using hh
  map_mul' x y := by
    let z := x*y
    have h : ((z:ℚ).num : ℚ) / (z:ℚ).den =
        ((x:ℚ).num : ℚ) / (x:ℚ).den * (((y:ℚ).num : ℚ) / (y:ℚ).den) := by
      simp [Rat.num_div_den,z]
    have hx := (x:ℚ).den_pos
    have hy := (y:ℚ).den_pos
    have hz := (z:ℚ).den_pos
    have hi : (z:ℚ).num*(x:ℚ).den*(y:ℚ).den =
        (x:ℚ).num*(y:ℚ).num*(z:ℚ).den := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      field_simp at h
      linear_combination h
    have hh := congrArg (Int.cast : ℤ → ZMod 2) hi
    push_cast at hh
    rw [odd_den x.property,odd_den y.property,odd_den z.property] at hh
    simpa only [mul_one] using hh

lemma red1 (h : E x 0) : red ⟨x,h.v⟩ = 1 := by
  have hh := h.eq
  have hc := x.num_or_den_zero_padicVal Nat.prime_two
  rw [padicValRat_def] at hh
  have hn : padicValInt 2 x.num = 0 := by omega
  have hu : ¬(2:ℤ) ∣ x.num := by
    simpa [Rat.num_ne_zero.mpr h.ne] using padicValInt.eq_zero_iff.mp hn
  have hn' : (x.num:ZMod 2) ≠ 0 := by
    intro hh'
    have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd x.num 2).mp hh'
    exact hu (by simpa using hm)
  exact (show ∀ a : ZMod 2, a ≠ 0 → a=1 by decide +kernel) _ hn'

lemma red0 (h : V x 1) : red ⟨x,h.w (by decide)⟩ = 0 := by
  have hh := h.div e2
  let t : Z := ⟨x/2,hh⟩
  have he : (⟨x,h.w (by decide)⟩:Z) = 2*t := by
    apply Subtype.ext
    change x = 2*(x/2)
    ring
  rw [he,map_mul,map_ofNat,show (2:ZMod 2)=0 by decide,zero_mul]

lemma red_zero (h : V x 0) (hr : red ⟨x,h⟩=0) : V x 1 := by
  rcases h.next with he|he
  · rw [red1 he] at hr; exact False.elim (one_ne_zero hr)
  exact he

lemma red_one (h : V x 0) (hr : red ⟨x,h⟩=1) : E x 0 := by
  rcases h.next with he|he
  · exact he
  rw [red0 he] at hr; exact False.elim (zero_ne_one hr)

end Level23

namespace Level23
variable {n : ℤ} {d x y z a b c t : ℚ}

lemma vn (n : ℕ) : V n 0 := .inr (zero_le_padicValRat_of_nat n)

lemma left_aligned (hn : 2 ≤ n) (hd : E d 0)
    (hx : V x 0) (hy : V y 0) (hz : V z 0) (ha : E a 0) (hb : V b 0) (hc : V c 0)
    (h0 : V (x^2-d*a^2) n) (h1 : V (2*x*y-d*(2*a*b)) n)
    (h2 : V (y^2+2*x*z-d*(b^2+2*a*c)) n) :
    ∃ t : ℚ, E t 0 ∧ V (d-t^2) n ∧ V (x-t*a) (n-1) ∧ V (y-t*b) (n-1) ∧ V (z-t*c) (n-1) := by
  have hxu : E x 0 := by
    have he : E (x^2) 0 := by
      have hh := (hd.mul ha.sq).add h0 (by omega)
      rwa [show d*a^2+(x^2-d*a^2) = x^2 by ring] at hh
    rcases hx.next with hv | hv
    · exact hv
    have := he.bound hv.sq
    omega
  let t := x/a
  have ht : E t 0 := hxu.div ha
  have he : t*a=x := div_mul_cancel₀ _ ha.ne
  have hk : V (d-t^2) n := by
    have hi : V ((d-t^2)*a^2) n := by
      rw [show (d-t^2)*a^2= -(x^2-d*a^2) by rw [← he]; ring]
      exact h0.neg
    exact (hi.unmulR ha.sq).w (by omega)
  have hv : V (y-t*b) (n-1) := by
    have hi : V (2*x*(y-t*b)) n := by
      rw [show 2*x*(y-t*b)=2*x*y-d*(2*a*b)+(d-t^2)*(2*a*b) by rw [← he]; ring]
      exact h1.add ((hk.mul ((e2.v.mul ha.v).mul hb)).w (by omega))
    exact (hi.unmul (e2.mul hxu)).w (by omega)
  refine ⟨t,ht,hk,by rw [he,sub_self]; exact vz _,hv,?_⟩
  have hw : V (y+t*b) 1 := by
    rw [show y+t*b=y-t*b+2*t*b by ring]
    exact (hv.w (by omega)).add ((e2.v.mul ht.v).mul hb)
  have hi : V (2*x*(z-t*c)) n := by
    rw [show 2*x*(z-t*c)=y^2+2*x*z-d*(b^2+2*a*c)-(y-t*b)*(y+t*b)+
        (d-t^2)*(b^2+2*a*c) by rw [← he]; ring]
    exact (h2.sub ((hv.mul hw).w (by omega))).add
      ((hk.mul (hb.sq.add (((e2.v.mul ha.v).mul hc).w (by decide)))).w (by omega))
  exact (hi.unmul (e2.mul hxu)).w (by omega)

lemma aligned (hn : 2 ≤ n) (hd : E d 0)
    (hx : V x 0) (hy : V y 0) (hz : V z 0) (ha : V a 0) (hb : V b 0) (hc : V c 0)
    (hu : E a 0 ∨ E b 0 ∨ E c 0)
    (h0 : V (x^2-d*a^2) n) (h1 : V (2*x*y-d*(2*a*b)) n)
    (h2 : V (y^2+2*x*z-d*(b^2+2*a*c)) n) (h3 : V (2*y*z-d*(2*b*c)) n)
    (h4 : V (z^2-d*c^2) n) :
    ∃ t : ℚ, E t 0 ∧ V (d-t^2) n ∧ V (x-t*a) (n-1) ∧ V (y-t*b) (n-1) ∧ V (z-t*c) (n-1) := by
  rcases ha.next with ha'|ha'
  · exact left_aligned hn hd hx hy hz ha' hb hc h0 h1 h2
  rcases hc.next with hc'|hc'
  · rw [show 2*y*z-d*(2*b*c)=2*z*y-d*(2*c*b) by ring] at h3
    rw [show y^2+2*x*z-d*(b^2+2*a*c)=y^2+2*z*x-d*(b^2+2*c*a) by ring] at h2
    obtain ⟨t,ht,hk,hz',hy',hx'⟩ := left_aligned hn hd hz hy hx hc' hb ha h4 h3 h2
    exact ⟨t,ht,hk,hx',hy',hz'⟩
  have hb' : E b 0 := by
    rcases hu with hu|hu|hu
    · have := hu.bound ha'; omega
    · exact hu
    have := hu.bound hc'; omega
  have hu' := (hb'.addR ha' (by decide)).add hc' (by decide)
  have h3' := (show V 3 0 from vn 3)
  have h6' := (show V 6 0 from vn 6)
  have h0' : V ((x+y+z)^2-d*(a+b+c)^2) n := by
    convert (((h0.add h1).add h2).add h3).add h4 using 1
    ring
  have h1' : V (2*(x+y+z)*(y+2*z)-d*(2*(a+b+c)*(b+2*c))) n := by
    convert ((h1.add ((e2.v.mul h2).w (by omega))).add
      ((h3'.mul h3).w (by omega))).add ((e4.v.mul h4).w (by omega)) using 1
    ring
  have h2' : V ((y+2*z)^2+2*(x+y+z)*z-d*((b+2*c)^2+2*(a+b+c)*c)) n := by
    convert (h2.add ((h3'.mul h3).w (by omega))).add
      ((h6'.mul h4).w (by omega)) using 1
    ring
  obtain ⟨t,ht,hk,hx',hy',hz'⟩ := left_aligned hn hd ((hx.add hy).add hz)
    (hy.add ((e2.v.mul hz).w (by decide))) hz hu' (hb.add ((e2.v.mul hc).w (by decide)))
    hc h0' h1' h2'
  have hw : V (y-t*b) (n-1) := by
    convert hy'.sub ((e2.v.mul hz').w (by omega)) using 1
    ring
  refine ⟨t,ht,hk,?_,hw,hz'⟩
  convert (hx'.sub hw).sub hz' using 1
  ring

end Level23

namespace Level23

structure Fold (x y z a b c u v w m n j k p q r s t : ℚ) : Prop where
  eq0 : x*u=y^2-2*m*y+n*p+j*u^2+k*a^2
  eq1 : x*v+y*u=2*y*z-2*m*z+n*q+j*(2*u*v)+k*(2*a*b)
  eq2 : x*w+y*v+z*u=z^2+n*r+j*(v^2+2*u*w)+k*(b^2+2*a*c)
  eq3 : y*w+z*v=n*s+j*(2*v*w)+k*(2*b*c)
  eq4 : z*w=n*t+j*w^2+k*c^2

private def row (x y z u v w j k : ZMod 2) : Prop :=
    (x=1 ∨ y=1 ∨ z=1) →
    x*u=y^2+j*u^2+k*x^2 →
    x*v+y*u=0 →
    x*w+y*v+z*u=z^2+x+j*v^2+k*y^2 →
    y*w+z*v=0 →
    z*w=x+j*w^2+k*z^2 →
    (j=0 ∧ x=0 ∧ y=0 ∧ z=1 ∧ u=1 ∧ v=0) ∨
      (j=1 ∧ x=1 ∧ y=0 ∧ z=0 ∧ v=0)

private def all2 (f : ZMod 2 → Bool) : Bool := f 0 && f 1

private lemma pass {f : ZMod 2 → Bool} (hf : all2 f = true) (x : ZMod 2) : f x = true := by
  have pick : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide +kernel
  unfold all2 at hf
  rw [Bool.and_eq_true] at hf
  rcases pick x with rfl|rfl
  · exact hf.1
  exact hf.2

private instance row_dec (x y z u v w j k : ZMod 2) : Decidable (row x y z u v w j k) := by
  unfold row
  infer_instance

private lemma checkrow :
    (all2 fun x => all2 fun y => all2 fun z => all2 fun u => all2 fun v =>
      all2 fun w => all2 fun j => all2 fun k => decide (row x y z u v w j k)) = true := by
  decide +kernel

lemma possibilities : ∀ x y z u v w j k : ZMod 2,
    (x=1 ∨ y=1 ∨ z=1) →
    x*u=y^2+j*u^2+k*x^2 →
    x*v+y*u=0 →
    x*w+y*v+z*u=z^2+x+j*v^2+k*y^2 →
    y*w+z*v=0 →
    z*w=x+j*w^2+k*z^2 →
    (j=0 ∧ x=0 ∧ y=0 ∧ z=1 ∧ u=1 ∧ v=0) ∨
      (j=1 ∧ x=1 ∧ y=0 ∧ z=0 ∧ v=0) := by
  intro x y z u v w j k
  have h := pass (pass (pass (pass (pass (pass (pass (pass checkrow x) y) z) u) v) w) j) k
  exact of_decide_eq_true h

lemma red_lt {x y : ℚ} (hx : V x 0) (hy : V y 0) (h : V (x-y) 1) :
    red ⟨x,hx⟩ = red ⟨y,hy⟩ := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact red0 h

lemma red_mul_unit {x y t : ℚ} (hx : V x 0) (hy : V y 0)
    (ht : E t 0) (h : V (x-t*y) 1) : red ⟨x,hx⟩ = red ⟨y,hy⟩ := by
  have hh : red ⟨x,hx⟩ = red ((⟨t,ht.v⟩:Z)*⟨y,hy⟩) := red_lt hx (ht.v.mul hy) h
  rwa [map_mul,red1 ht,one_mul] at hh

lemma red_same {x y : ℚ} {l : ℤ} (hl : 0 ≤ l) (hx : E x l) (hy : E y (2*l)) :
    red ⟨y,hy.w (by omega)⟩ = red ⟨x,hx.w hl⟩ := by
  by_cases h : l=0
  · subst l
    rw [red1 hx,red1 (hy.atEq (by decide))]
  rw [red0 (hx.w (by omega : 1 ≤ l)),red0 (hy.w (by omega : 1 ≤ 2*l))]

variable {x y z a b c u v w m n j k p q r s t : ℚ}

set_option maxHeartbeats 700000 in
lemma Fold.classify (h : Fold x y z a b c u v w m n j k p q r s t)
    (hx : V x 0) (hy : V y 0) (hz : V z 0)
    (ha : V a 0) (hb : V b 0) (hc : V c 0)
    (hu : V u 0) (hv : V v 0) (hw : V w 0)
    (hm : V m 0) (hn : V n 0) (hj : V j 0) (hk : V k 0)
    (hp : V p 1) (hq : V q 1) (hr : E r 0) (hs : V s 1) (ht : E t 0)
    (hax : red ⟨x,hx⟩ = red ⟨a,ha⟩) (hby : red ⟨y,hy⟩ = red ⟨b,hb⟩)
    (hcz : red ⟨z,hz⟩ = red ⟨c,hc⟩) (hnx : red ⟨n,hn⟩ = red ⟨x,hx⟩)
    (hprim : E a 0 ∨ E b 0 ∨ E c 0) :
    (V j 1 ∧ V x 1 ∧ V y 1 ∧ E z 0 ∧ E u 0 ∧ V v 1) ∨
      (E j 0 ∧ E x 0 ∧ V y 1 ∧ V z 1 ∧ V v 1) := by
  let X : Z := ⟨x,hx⟩
  let Y : Z := ⟨y,hy⟩
  let T : Z := ⟨z,hz⟩
  let A : Z := ⟨a,ha⟩
  let B : Z := ⟨b,hb⟩
  let C : Z := ⟨c,hc⟩
  let I : Z := ⟨u,hu⟩
  let J : Z := ⟨v,hv⟩
  let K : Z := ⟨w,hw⟩
  let M : Z := ⟨m,hm⟩
  let N : Z := ⟨n,hn⟩
  let D : Z := ⟨j,hj⟩
  let H : Z := ⟨k,hk⟩
  let P : Z := ⟨p,hp.w (by decide)⟩
  let Q : Z := ⟨q,hq.w (by decide)⟩
  let R : Z := ⟨r,hr.v⟩
  let S : Z := ⟨s,hs.w (by decide)⟩
  let F : Z := ⟨t,ht.v⟩
  have h0 := congrArg red (show X*I=Y^2-2*M*Y+N*P+D*I^2+H*A^2 from Subtype.ext h.eq0)
  have h1 := congrArg red
    (show X*J+Y*I=2*Y*T-2*M*T+N*Q+D*(2*I*J)+H*(2*A*B) from Subtype.ext h.eq1)
  have h2 := congrArg red
    (show X*K+Y*J+T*I=T^2+N*R+D*(J^2+2*I*K)+H*(B^2+2*A*C) from Subtype.ext h.eq2)
  have h3 := congrArg red (show Y*K+T*J=N*S+D*(2*J*K)+H*(2*B*C) from Subtype.ext h.eq3)
  have h4 := congrArg red (show T*K=N*F+D*K^2+H*C^2 from Subtype.ext h.eq4)
  have hpr : red X=1 ∨ red Y=1 ∨ red T=1 := by
    rcases hprim with h|h|h
    · exact .inl (hax.trans (red1 h))
    · exact .inr (.inl (hby.trans (red1 h)))
    exact .inr (.inr (hcz.trans (red1 h)))
  have hA : red A=red X := hax.symm
  have hB : red B=red Y := hby.symm
  have hC : red C=red T := hcz.symm
  have hN : red N=red X := hnx
  have hP : red P=0 := red0 hp
  have hQ : red Q=0 := red0 hq
  have hR : red R=1 := red1 hr
  have hS : red S=0 := red0 hs
  have hF : red F=1 := red1 ht
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,show (2:ZMod 2)=0 by decide,
    hA,hB,hC,hN,hP,hQ,hR,hS,hF,mul_zero,zero_mul,mul_one,add_zero,sub_zero] at h0 h1 h2 h3 h4
  rcases possibilities (red X) (red Y) (red T) (red I) (red J) (red K) (red D) (red H)
    hpr h0 h1 h2 h3 h4 with ⟨a1,a2,a3,a4,a5,a6⟩|⟨a1,a2,a3,a4,a5⟩
  · exact .inl ⟨red_zero hj a1,red_zero hx a2,red_zero hy a3,red_one hz a4,
      red_one hu a5,red_zero hv a6⟩
  exact .inr ⟨red_one hj a1,red_one hx a2,red_zero hy a3,red_zero hz a4,red_zero hv a5⟩
end Level23


namespace Level23

structure Local (h i : ℤ) (δ d L A x y z a b c p q r s t : ℚ) : Prop where
  hh : 1 ≤ h
  hδ : E δ (2*h)
  hd : E d 0 ∨ E d 1
  hl : E L (i+h)
  hA : V A (h+2)
  hx : E x i
  ha : V a 0
  hb : V b 0
  hc : V c 0
  hp : V p 1
  hq : V q 1
  hr : E r 0
  hs : E s 1
  ht : E t 0
  prim : E a 0 ∨ E b 0 ∨ E c 0
  at4 : E a 0 → V b 1 → V c 1 → V b 2
  eq0 : d*a^2=x^2-δ*y^2+2*L*A*y-L^2*p
  eq1 : d*(2*a*b)=2*x*y-δ*(2*y*z)+2*L*A*z-L^2*q
  eq2 : d*(b^2+2*a*c)=y^2+2*x*z-δ*z^2-L^2*r
  eq3 : d*(2*b*c)=2*y*z-L^2*s
  eq4 : d*c^2=z^2-L^2*t

variable {h i : ℤ} {δ d L A x y z a b c p q r s t : ℚ}
variable (H : Local h i δ d L A x y z a b c p q r s t)

include H

lemma Local.nonneg : 0 ≤ i ∧ V y 0 ∧ V z 0 := by
  have hh := H.hh
  have hd : V d 0 := H.hd.elim E.v (fun k => k.w (by decide))
  have hz : V z (min 0 i) := by
    have he : V (z^2) (2*min 0 i) := by
      rw [show z^2=d*c^2+L^2*t by linear_combination -H.eq4]
      exact ((hd.mul H.hc.sq).w (by omega)).add ((H.hl.sq.mul H.ht).w (by omega))
    exact he.unsq (by omega)
  have hy : V y (min 0 i) := by
    have he : V (y^2) (2*min 0 i) := by
      rw [show y^2=d*(b^2+2*a*c)-2*x*z+δ*z^2+L^2*r by linear_combination -H.eq2]
      have hw : V (b^2+2*a*c) 0 := H.hb.sq.add (((e2.v.mul H.ha).mul H.hc).w (by decide))
      exact ((((hd.mul hw).w (by omega)).sub (((e2.mul H.hx).v.mul hz).w (by omega))).add
        ((H.hδ.v.mul hz.sq).w (by omega))).add ((H.hl.sq.mul H.hr).w (by omega))
    exact he.unsq (by omega)
  have hi : 0 ≤ i := by
    by_contra! hi
    have he : V (x^2) (2*i+1) := by
      rw [show x^2=d*a^2+δ*y^2-2*L*A*y+L^2*p by linear_combination -H.eq0]
      exact ((((hd.mul H.ha.sq).w (by omega)).add ((H.hδ.v.mul hy.sq).w (by omega))).sub
        ((((e2.mul H.hl).v.mul H.hA).mul hy).w (by omega))).add
        ((H.hl.sq.v.mul H.hp).w (by omega))
    have := H.hx.sq.bound he
    omega
  exact ⟨hi,hy.w (by omega),hz.w (by omega)⟩

lemma Local.scale :
    ∃ T : ℚ, E T 0 ∧ V (d-T^2) (2*h) ∧ V (x-T*a) (2*h-1) ∧
      V (y-T*b) (2*h-1) ∧ V (z-T*c) (2*h-1) := by
  obtain ⟨hi,hy,hz⟩ := H.nonneg
  have hh := H.hh
  have hx := H.hx.w hi
  have h0 : V (x^2-d*a^2) (2*h) := by
    rw [H.eq0,show x^2-(x^2-δ*y^2+2*L*A*y-L^2*p)=δ*y^2-2*L*A*y+L^2*p by ring]
    exact (((H.hδ.v.mul hy.sq).w (by omega)).sub
      ((((e2.mul H.hl).v.mul H.hA).mul hy).w (by omega))).add
      ((H.hl.sq.v.mul H.hp).w (by omega))
  have h1 : V (2*x*y-d*(2*a*b)) (2*h) := by
    rw [show 2*x*y-d*(2*a*b)=δ*(2*y*z)-2*L*A*z+L^2*q by linear_combination -H.eq1]
    exact (((H.hδ.v.mul ((e2.v.mul hy).mul hz)).w (by omega)).sub
      ((((e2.mul H.hl).v.mul H.hA).mul hz).w (by omega))).add
      ((H.hl.sq.v.mul H.hq).w (by omega))
  have h2 : V (y^2+2*x*z-d*(b^2+2*a*c)) (2*h) := by
    rw [show y^2+2*x*z-d*(b^2+2*a*c)=δ*z^2+L^2*r by linear_combination -H.eq2]
    exact ((H.hδ.v.mul hz.sq).w (by omega)).add ((H.hl.sq.mul H.hr).w (by omega))
  have h3 : V (2*y*z-d*(2*b*c)) (2*h) := by
    rw [show 2*y*z-d*(2*b*c)=L^2*s by linear_combination -H.eq3]
    exact (H.hl.sq.mul H.hs).w (by omega)
  have h4 : V (z^2-d*c^2) (2*h) := by
    rw [show z^2-d*c^2=L^2*t by linear_combination -H.eq4]
    exact (H.hl.sq.mul H.ht).w (by omega)
  have hd : E d 0 := by
    rcases H.hd with he|he
    · exact he
    have odd (u : ℚ) (h : E (u^2) 1) : False := by
      have ht := h.eq
      rw [padicValRat.pow] at ht
      omega
    rcases H.prim with ha|hb|hc
    · have hu := (he.mul ha.sq).add h0 (by omega)
      rw [add_comm, sub_add_cancel] at hu
      exact False.elim (odd x hu)
    · have hw : V (d*(2*a*c)) 2 := he.v.mul ((e2.v.mul H.ha).mul H.hc)
      have ht := (he.mul hb.sq).add hw (by decide)
      rw [← mul_add] at ht
      have hu := ht.add h2 (by omega)
      rw [add_comm, sub_add_cancel] at hu
      have hz' : V z 1 := by
        have hu' := (he.v.mul H.hc.sq).add (h4.w (by omega))
        rw [add_comm, sub_add_cancel] at hu'
        rcases hz.next with hh|hh
        · have := hh.sq.bound hu'; omega
        exact hh
      have hm := hu.sub ((e2.v.mul hx).mul hz') (by omega)
      rw [add_sub_cancel_right] at hm
      exact False.elim (odd y hm)
    have hu := (he.mul hc.sq).add h4 (by omega)
    rw [add_comm, sub_add_cancel] at hu
    exact False.elim (odd z hu)
  exact aligned (by omega) hd hx hy hz H.ha H.hb H.hc H.prim h0 h1 h2 h3 h4

end Level23

namespace Level23

variable {h i : ℤ} {δ d L A x y z a b c p q r s t T : ℚ}
variable (H : Local h i δ d L A x y z a b c p q r s t)
include H

set_option maxHeartbeats 700000 in
lemma Local.fold (T : ℚ) : Fold x y z a b c (2*(x-T*a)/δ) (2*(y-T*b)/δ) (2*(z-T*c)/δ)
    (L*A/δ) (L^2/δ) (δ/4) ((d-T^2)/δ) p q r s t := by
  have hd := H.hδ.ne
  constructor <;> field_simp
  · linear_combination -4*H.eq0
  · linear_combination -4*H.eq1
  · linear_combination -4*H.eq2
  · linear_combination -4*H.eq3
  · linear_combination -4*H.eq4

lemma Local.reduce (hu : E T 0) (hk : V (d-T^2) (2*h))
    (hx : V (x-T*a) (2*h-1)) (hy : V (y-T*b) (2*h-1)) (hz : V (z-T*c) (2*h-1)) :
    2 ≤ h ∧ 1 ≤ i ∧ E z 0 ∧ E c 0 ∧ E (x-T*a) (2*h-1) ∧ V (y-T*b) (2*h) := by
  have hh := H.hh
  obtain ⟨hi,ey,ez⟩ := H.nonneg
  have ex := H.hx.w hi
  have hx' := red_mul_unit ex H.ha hu (hx.w (by omega))
  have hy' := red_mul_unit ey H.hb hu (hy.w (by omega))
  have hz' := red_mul_unit ez H.hc hu (hz.w (by omega))
  have en : E (L^2/δ) (2*i) := (H.hl.sq.div H.hδ).atEq (by omega)
  have Hf := H.fold T
  have Hc := Hf.classify ex ey ez H.ha H.hb H.hc
    (((e2.v.mul hx).div H.hδ).w (by omega)) (((e2.v.mul hy).div H.hδ).w (by omega))
    (((e2.v.mul hz).div H.hδ).w (by omega)) (((H.hl.v.mul H.hA).div H.hδ).w (by omega))
    (en.w (by omega)) ((H.hδ.div e4).w (by omega)) ((hk.div H.hδ).w (by omega))
    H.hp H.hq H.hr H.hs.v H.ht hx' hy' hz' (red_same hi H.hx en) H.prim
  rcases Hc with ⟨hj,xx,_,gz,uu,vv⟩|⟨hj,xx,yy,zz,vv⟩
  · have hl := (H.hδ.div e4).bound hj
    have ix := H.hx.bound xx
    have cc := red_one H.hc (hz'.symm.trans (red1 gz))
    have tu := (H.hδ.mul uu).div e2
    have tv := (H.hδ.v.mul vv).div e2
    have hd := H.hδ.ne
    rw [show δ*(2*(x-T*a)/δ)/2=x-T*a by field_simp] at tu
    rw [show δ*(2*(y-T*b)/δ)/2=y-T*b by field_simp] at tv
    exact ⟨by omega,by omega,gz,cc,tu.atEq (by omega),tv.w (by omega)⟩
  have ht := (H.hδ.div e4).diff hj
  have it := H.hx.diff xx
  have aa := red_one H.ha (hx'.symm.trans (red1 xx))
  have bb := red_zero H.hb (hy'.symm.trans (red0 yy))
  have cc := red_zero H.hc (hz'.symm.trans (red0 zz))
  have bb' := H.at4 aa bb cc
  have tv := (H.hδ.v.mul vv).div e2
  have hd := H.hδ.ne
  rw [show δ*(2*(y-T*b)/δ)/2=y-T*b by field_simp] at tv
  have ey' : V y 2 := by
    have hm := (tv.w (by omega : 2 ≤ 2*h+1-1)).add (hu.v.mul bb')
    rwa [sub_add_cancel] at hm
  have hv : V (L^2*s) 4 := by
    rw [show L^2*s=2*y*z-d*(2*b*c) by linear_combination H.eq3]
    have dv := H.hd.elim E.v (fun h => h.w (by decide : (0:ℤ) ≤ 1))
    exact ((e2.v.mul ey').mul zz).sub (dv.mul ((e2.v.mul bb').mul cc))
  have := (H.hl.sq.mul H.hs).bound hv
  omega

end Level23

namespace Level23
lemma agree {x y : ℚ} {a b : ℤ} (hx : E x a) (hy : E y b) (h : V (x-y) (min a b+1)) :
    a=b := by
  rcases lt_trichotomy a b with hl|hl|hl
  · have hh := (hx.sub hy.v hl).bound h
    omega
  · exact hl
  have hh := (hy.neg.addR hx.v hl)
  rw [← sub_eq_add_neg] at hh
  have := hh.bound h
  omega

variable {h i : ℤ} {δ d L A x y z a b c p q r s t T : ℚ}

set_option maxHeartbeats 700000 in
lemma Local.rank (H : Local h i δ d L A x y z a b c p q r s t)
    (hu : E T 0) (hk : V (d-T^2) (2*h))
    (hx : V (x-T*a) (2*h-1)) (hy : V (y-T*b) (2*h-1)) (hz : V (z-T*c) (2*h-1)) :
    2 ≤ h ∧ i=2*h-2 ∧ E c 0 ∧ E a (2*h-2) ∧ V b (2*h-1) ∧ V y (2*h-1) ∧
      E (x-T*a) (2*h-1) := by
  obtain ⟨hh,hi,gz,cc,hh0,hh1⟩ := H.reduce hu hk hx hy hz
  let u := 2*(x-T*a)/δ
  let v := 2*(y-T*b)/δ
  let m := L*A/δ
  let n := L^2/δ
  let j := δ/4
  let k := (d-T^2)/δ
  have eu : E u 0 := ((e2.mul hh0).div H.hδ).atEq (by omega)
  have ev : V v 1 := ((e2.v.mul hh1).div H.hδ).w (by omega)
  have em : V m (i+2) := ((H.hl.v.mul H.hA).div H.hδ).w (by omega)
  have en : E n (2*i) := (H.hl.sq.div H.hδ).atEq (by omega)
  have ej : E j (2*h-2) := H.hδ.div e4
  have ek : V k 0 := (hk.div H.hδ).w (by omega)
  have ha : V a (min i (2*h-1)) := by
    have he : V (T*a) (min i (2*h-1)) := by
      rw [show T*a=x-(x-T*a) by ring]
      exact (H.hx.w (by omega)).sub (hh0.w (by omega))
    exact (he.unmul hu).w (by omega)
  have hf := H.fold T
  have hy' : V y (min (i+1) (2*h)) := by
    have he : V (y*(u-2*z)) (min (i+1) (2*h)) := by
      rw [show y*(u-2*z)= -(x*v)-2*m*z+n*q+j*(2*u*v)+k*(2*a*b) by
        unfold u v m n j k
        linear_combination hf.eq1]
      exact ((((((H.hx.v.mul ev).neg.w (by omega)).sub
        (((e2.v.mul em).mul gz.v).w (by omega))).add ((en.v.mul H.hq).w (by omega))).add
        ((ej.v.mul ((e2.v.mul eu.v).mul ev)).w (by omega))).add
        ((ek.mul ((e2.v.mul ha).mul H.hb)).w (by omega)))
    exact (he.unmulR (eu.sub (e2.mul gz).v (by decide))).w (by omega)
  have hi' : i=2*h-2 := by
    have he : V (x*u-j*u^2) (min i (2*h-2)+1) := by
      rw [show x*u-j*u^2=y^2-2*m*y+n*p+k*a^2 by
        unfold u j m n k
        linear_combination hf.eq0]
      exact (((hy'.sq.w (by omega)).sub (((e2.v.mul em).mul hy').w (by omega))).add
        ((en.v.mul H.hp).w (by omega))).add ((ek.mul ha.sq).w (by omega))
    exact agree ((H.hx.mul eu).atEq (by omega : i+0=i))
      ((ej.mul eu.sq).atEq (by omega : 2*h-2+2*0=2*h-2)) he
  have ha' : E a (2*h-2) := by
    have he := H.hx.sub hh0.v (by omega)
    rw [show x-(x-T*a)=T*a by ring] at he
    have hw := he.div hu
    rw [mul_div_cancel_left₀ _ hu.ne] at hw
    exact hw.atEq (by omega)
  have hb' : V b (2*h-1) := by
    have he : V (T*b) (2*h-1) := by
      rw [show T*b=y-(y-T*b) by ring]
      exact (hy'.w (by omega)).sub hy
    exact (he.unmul hu).w (by omega)
  exact ⟨hh,hi',cc,ha',hb',hy'.w (by omega),hh0⟩

set_option maxHeartbeats 600000 in
lemma Local.step (H : Local h i δ d L A x y z a b c p q r s t) :
    let v := -b/(2*c)
    let D := v^2-a/c
    2 ≤ h ∧ E c 0 ∧ V v 1 ∧ E D (2*(h-1)) ∧
      E ((x-δ*z+2*v*y+(3*v^2+D)*z)/L) (-(h-1)) := by
  obtain ⟨T,hu,hk,hx,hy,hz⟩ := H.scale
  obtain ⟨hh,hi,cc,ha,hb,ey,eu⟩ := H.rank hu hk hx hy hz
  intro v D
  have hv : V v (2*h-2) := (hb.neg.div (e2.mul cc)).w (by omega)
  have hac : E (a/c) (2*h-2) := (ha.div cc).atEq (by omega)
  have hd : E D (2*(h-1)) := by
    unfold D
    rw [sub_eq_add_neg]
    exact (hac.neg.addR hv.sq (by omega)).atEq (by omega)
  refine ⟨hh,cc,hv.w (by omega),hd,?_⟩
  have he : V ((-(z-T*c))*(a/c)-δ*z+2*v*y+4*v^2*z) (2*h) := by
    exact ((((hz.neg.mul hac.v).w (by omega)).sub ((H.hδ.v.mul H.nonneg.2.2).w (by omega))).add
      (((e2.v.mul hv).mul ey).w (by omega))).add
      (((e4.v.mul hv.sq).mul H.nonneg.2.2).w (by omega))
  have hc := cc.ne
  rw [show x-δ*z+2*v*y+(3*v^2+D)*z=x-T*a+((-(z-T*c))*(a/c)-δ*z+2*v*y+4*v^2*z) by
    unfold D
    field_simp
    ring]
  exact ((eu.add he (by omega)).div H.hl).atEq (by omega)

end Level23


namespace Level23
open Polynomial
variable {W L : ℚ[X]} {r δ A B a b c d x y : ℚ}

def Prim (W : ℚ[X]) : Prop :=
  V (W.coeff 0) 0 ∧ V (W.coeff 1) 0 ∧ V (W.coeff 2) 0 ∧
  (E (W.coeff 0) 0 ∨ E (W.coeff 1) 0 ∨ E (W.coeff 2) 0)

lemma rep2 (hw : W.natDegree ≤ 2) :
    W = C (W.coeff 0)+C (W.coeff 1)*X+C (W.coeff 2)*X^2 := by
  simpa [Finset.sum_range_succ] using W.as_sum_range_C_mul_X_pow' (by omega : W.natDegree < 3)

lemma prim_scale (hw : W.natDegree ≤ 2) (hn : W ≠ 0) :
    ∃ u : ℚ, u ≠ 0 ∧ Prim (C u * W) := by
  have hex : ∃ n : ℕ, n ≤ 2 ∧ W.coeff n ≠ 0 := by
    by_contra! hh
    have he := rep2 hw
    rw [hh 0 (by decide),hh 1 (by decide),hh 2 (by decide)] at he
    exact hn (by simpa using he)
  let S := (Finset.range 3).filter (fun i => W.coeff i ≠ 0)
  have hs : S.Nonempty := by
    obtain ⟨n,hn,hc⟩ := hex
    exact ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hc⟩⟩
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image S (fun i => padicValRat 2 (W.coeff i)) hs
  obtain ⟨hm3,hmc⟩ := Finset.mem_filter.mp hm
  have hu : (W.coeff m)⁻¹ ≠ 0 := inv_ne_zero hmc
  refine ⟨_,hu,?_⟩
  have h0 (n : ℕ) (hn : n < 3) : V ((C (W.coeff m)⁻¹ * W).coeff n) 0 := by
    rw [coeff_C_mul]
    by_cases hz : W.coeff n = 0
    · left; rw [hz,mul_zero]
    have hh := hmin n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,hz⟩)
    right
    rw [padicValRat.mul hu hz,padicValRat.inv]
    omega
  have hh : E ((C (W.coeff m)⁻¹ * W).coeff m) 0 := by
    rw [coeff_C_mul,inv_mul_cancel₀ hmc]; exact e1
  refine ⟨h0 _ (by decide),h0 _ (by decide),h0 _ (by decide),?_⟩
  have hm' := Finset.mem_range.mp hm3
  rcases (show m=0 ∨ m=1 ∨ m=2 by omega) with h | h | h
  · left; subst m; exact hh
  · right; left; subst m; exact hh
  right; right; subst m; exact hh

lemma moved (hr : V r 1) (hp : Prim W)
    (h4 : E (W.coeff 0) 0 → V (W.coeff 1) 1 → V (W.coeff 2) 1 → V (W.coeff 1) 2) :
    let a := W.coeff 0+W.coeff 1*r+W.coeff 2*r^2
    let b := W.coeff 1+2*r*W.coeff 2
    let c := W.coeff 2
    V a 0 ∧ V b 0 ∧ V c 0 ∧ (E a 0 ∨ E b 0 ∨ E c 0) ∧
      (E a 0 → V b 1 → V c 1 → V b 2) := by
  obtain ⟨ha,hb,hc,he⟩ := hp
  have h1 : V (W.coeff 1*r) 1 := hb.mul hr
  have h2 : V (W.coeff 2*r^2) 2 := hc.mul hr.sq
  have h3 : V (2*r*W.coeff 2) 2 := (e2.v.mul hr).mul hc
  refine ⟨(ha.add (h1.w (by decide))).add (h2.w (by decide)),
    hb.add (h3.w (by decide)),hc,?_,?_⟩
  · rcases he with he|he|he
    · exact .inl ((he.add h1 (by decide)).add h2 (by decide))
    · exact .inr (.inl (he.add h3 (by decide)))
    exact .inr (.inr he)
  intro he hv hw
  have hx := (he.sub h2 (by decide)).sub h1 (by decide)
  rw [add_sub_cancel_right,add_sub_cancel_right] at hx
  have hy := hv.sub (h3.w (by decide))
  rw [add_sub_cancel_right] at hy
  exact (h4 hx hy hw).add h3

end Level23


namespace Level23
open Polynomial
variable {W L : ℚ[X]} {r δ A B a b c d l y z : ℚ}

lemma quad_shift (hw : W.natDegree ≤ 2) (r : ℚ) :
    W = C (W.coeff 0+W.coeff 1*r+W.coeff 2*r^2)+
      C (W.coeff 1+2*r*W.coeff 2)*(X-C r)+C (W.coeff 2)*(X-C r)^2 := by
  refine (rep2 hw).trans ?_
  simp only [map_add,map_mul,map_pow,map_ofNat]
  ring

lemma linear_part (hL : L.natDegree ≤ 3) (hu : U r δ ∣ L-C l*R r A B) :
    ∃ y z : ℚ, L=C l*R r A B + U r δ*R r y z := by
  obtain ⟨T,hT⟩ := hu
  have hr : (C l*R r A B).natDegree ≤ 1 := by
    apply le_trans (natDegree_C_mul_le _ _)
    unfold R
    rw [add_comm,natDegree_add_C]
    apply le_trans (natDegree_C_mul_le _ _)
    rw [natDegree_X_sub_C]
  have hU : (U r δ).natDegree = 2 := by
    unfold U
    rw [natDegree_sub_C,natDegree_pow,natDegree_X_sub_C,mul_one]
  have hu0 : U r δ ≠ 0 := by intro hh; rw [hh,natDegree_zero] at hU; contradiction
  have ht : T.natDegree ≤ 1 := by
    by_cases hh : T = 0
    · rw [hh,natDegree_zero]; decide
    have he := natDegree_sub_le L (C l*R r A B)
    rw [hT,natDegree_mul hu0 hh,hU] at he
    omega
  have hrep : T = C (T.coeff 0)+C (T.coeff 1)*X := by
    simpa [Finset.sum_range_succ] using T.as_sum_range_C_mul_X_pow' (by omega : T.natDegree < 2)
  refine ⟨T.coeff 0+T.coeff 1*r,T.coeff 1,?_⟩
  have he : R r (T.coeff 0+T.coeff 1*r) (T.coeff 1) = T := by
    refine Eq.trans ?_ hrep.symm
    unfold R
    rw [map_add,map_mul]
    ring
  rw [he,← hT]
  ring

def g0 (r : ℚ) := (1-r^2+r^3)*(1-8*r+3*r^2-7*r^3)
def g1 (r : ℚ) := -8+4*r+2*3*r^2+r^2*r*(-44+r*(50-42*r))
def g5 (r : ℚ) := 2*(5-21*r)
def g4 (r δ : ℚ) := -11+r*(50-105*r)+δ*(-7)
def g3 (r δ : ℚ) := 2+r*(-44+r*(100-140*r))+δ*g5 r
def g2 (r δ : ℚ) := 2+r*(6+r*(-66+r*(100-105*r)))+δ*g4 r δ

lemma tower (r δ u : ℚ) :
    (1-(r+u)^2+(r+u)^3)*(1-8*(r+u)+3*(r+u)^2-7*(r+u)^3) =
    g0 r+δ*g2 r δ + (g1 r+δ*g3 r δ)*u +
    (u^2-δ)*(g2 r δ+g3 r δ*u+g4 r δ*u^2+g5 r*u^3+(-7)*u^4) := by
  unfold g0 g1 g2 g3 g4 g5
  ring

lemma vals (hr : V r 1) (hd : V δ 2) :
    V (g1 r) 3 ∧ V (g2 r δ) 1 ∧ V (g3 r δ) 1 ∧
      E (g4 r δ) 0 ∧ E (g5 r) 1 ∧ E (-7) 0 := by
  have hn : V r 0 := hr.w (by decide)
  have h7 : E (-7) 0 := by
    rw [show (-7:ℚ)=1-8 by norm_num]
    exact e1.sub e8.v (by decide)
  have h5 : E (g5 r) 1 := by
    have h : E 5 0 := by rw [show (5:ℚ)=1+4 by norm_num]; exact e1.add e4.v (by decide)
    exact e2.mul (h.sub ((show V 21 0 from vn 21).mul hr) (by decide))
  have h4 : E (g4 r δ) 0 := by
    have h : E (-11) 0 := by rw [show (-11:ℚ)= -7-4 by norm_num]; exact h7.sub e4.v (by decide)
    exact (h.add (hr.mul ((show V 50 0 from vn 50).sub ((show V 105 0 from vn 105).mul hn)))
      (by decide)).add (hd.mul h7.v) (by decide)
  refine ⟨?_,?_,?_,h4,h5,h7⟩
  · have h' := (show V 50 0 from vn 50).sub ((show V 42 0 from vn 42).mul hn)
    have hh := (show V 44 0 from vn 44).neg.add (hn.mul h')
    exact ((e8.neg.v.add (e4.v.mul hr)).add ((e2.v.mul (show V 3 0 from vn 3)).mul hr.sq)).add
      ((hr.sq.mul hr).mul hh)
  · have h' := (show V 100 0 from vn 100).sub ((show V 105 0 from vn 105).mul hn)
    have hh := (show V 66 0 from vn 66).neg.add (hn.mul h')
    exact (e2.v.add (hr.mul ((show V 6 0 from vn 6).add (hn.mul hh)))).add
      ((hd.mul h4.v).w (by decide))
  · have h' := (show V 100 0 from vn 100).sub ((show V 140 0 from vn 140).mul hn)
    have hh := (show V 44 0 from vn 44).neg.add (hn.mul h')
    exact (e2.v.add (hr.mul hh)).add ((hd.mul h5.v).w (by decide))

lemma coeff7 {a b c d e f g : ℚ}
    (h : ∀ t : ℚ, a+b*t+c*t^2+d*t^3+e*t^4+f*t^5+g*t^6=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have hm2 := h (-2)
  have h3 := h 3
  have hm3 := h (-3)
  norm_num at h0 h1 hm1 h2 hm2 h3 hm3
  exact ⟨h0,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma coeff_aux {u0 u1 d0 d1 d2 d3 d4 : ℚ}
    (h : ∀ t : ℚ, (t^2-δ)*(d0+d1*t+d2*t^2+d3*t^3+d4*t^4)=u0+u1*t) :
    u1=0 ∧ d0=0 ∧ d1=0 ∧ d2=0 ∧ d3=0 ∧ d4=0 := by
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩ := coeff7 (a := -δ*d0-u0) (b := -δ*d1-u1)
    (c := d0-δ*d2) (d := d1-δ*d3) (e := d2-δ*d4) (f := d3) (g := d4)
    (fun t => by linear_combination h t)
  rw [h5] at h3
  rw [h6] at h4
  have he1 : d1=0 := by linarith
  have he2 : d2=0 := by linarith
  rw [he1] at h1
  rw [he2] at h2
  exact ⟨by linarith,by linarith,he1,he2,h5,h6⟩

set_option maxHeartbeats 800000 in
lemma extract {p q f s t g j : ℚ} (hl : l ≠ 0)
    (h : ∀ u : ℚ, (l*(A+B*u)+(u^2-δ)*(y+z*u))^2-d*(u^2-δ)*(a+b*u+c*u^2)^2=
      l^2*(g+δ*p+j*u+(u^2-δ)*(p+q*u+f*u^2+s*u^3+t*u^4))) :
    2*A*B=j ∧
    d*a^2=(l*B)^2-δ*y^2+2*l*A*y-l^2*p ∧
    d*(2*a*b)=2*(l*B)*y-δ*(2*y*z)+2*l*A*z-l^2*q ∧
    d*(b^2+2*a*c)=y^2+2*(l*B)*z-δ*z^2-l^2*f ∧
    d*(2*b*c)=2*y*z-l^2*s ∧
    d*c^2=z^2-l^2*t := by
  obtain ⟨h1,a0,a1,a2,a3,a4⟩ := coeff_aux (δ := δ)
    (d0 := d*a^2-((l*B)^2-δ*y^2+2*l*A*y-l^2*p))
    (d1 := d*(2*a*b)-(2*(l*B)*y-δ*(2*y*z)+2*l*A*z-l^2*q))
    (d2 := d*(b^2+2*a*c)-(y^2+2*(l*B)*z-δ*z^2-l^2*f))
    (d3 := d*(2*b*c)-(2*y*z-l^2*s))
    (d4 := d*c^2-(z^2-l^2*t))
    (u0 := l^2*(A^2+δ*B^2-g-δ*p)) (u1 := l^2*(2*A*B-j))
    (fun u => by linear_combination -h u)
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hl)),
    sub_eq_zero.mp a0,sub_eq_zero.mp a1,sub_eq_zero.mp a2,sub_eq_zero.mp a3,sub_eq_zero.mp a4⟩

end Level23


namespace Level23
open Polynomial
variable {W L : ℚ[X]} {r δ A B a b c d l y z : ℚ}

set_option maxHeartbeats 800000 in
lemma local_coeff (hl : l ≠ 0)
    (he : L^2-C d*U r δ*W^2=C (l^2)*F)
    (hL : L=C l*R r A B+U r δ*R r y z)
    (hw : W=C a+C b*(X-C r)+C c*(X-C r)^2) :
    2*A*B=g1 r+δ*g3 r δ ∧
    d*a^2=(l*B)^2-δ*y^2+2*l*A*y-l^2*g2 r δ ∧
    d*(2*a*b)=2*(l*B)*y-δ*(2*y*z)+2*l*A*z-l^2*g3 r δ ∧
    d*(b^2+2*a*c)=y^2+2*(l*B)*z-δ*z^2-l^2*g4 r δ ∧
    d*(2*b*c)=2*y*z-l^2*g5 r ∧
    d*c^2=z^2-l^2*(-7) := by
  apply extract (g := g0 r) hl
  intro u
  rw [← tower]
  rw [hL,hw] at he
  have hh := congrArg (Polynomial.eval (r+u)) he
  simp [R,U,F,add_sub_cancel_left] at hh
  exact hh

lemma recenter (hc : c ≠ 0)
    (hw : W=C a+C b*(X-C r)+C c*(X-C r)^2) :
    W = C c*U (r+ -b/(2*c)) ((-b/(2*c))^2-a/c) := by
  let v := -b/(2*c)
  let D := v^2-a/c
  change W = C c*U (r+v) D
  have ha : c*(v^2-D)=a := by unfold D; field_simp; ring
  have hb : c*(-2*v)=b := by unfold v; field_simp
  rw [hw,← ha,← hb]
  unfold U
  simp only [map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat]
  ring

set_option maxHeartbeats 700000 in
lemma line_new (hc : c ≠ 0) (hl : l ≠ 0) {v D : ℚ}
    (hL : L=C l*R r A B+U r δ*R r y z)
    (hw : W=C c*U (r+v) D) :
    ∃ A' : ℚ, W ∣ L-C l*R (r+v) A' ((l*B-δ*z+2*v*y+(3*v^2+D)*z)/l) := by
  let S := l*A-δ*y+(l*B-δ*z)*v+y*v^2+z*v^3+D*(y+3*v*z)
  let T := l*B-δ*z+2*v*y+(3*v^2+D)*z
  refine ⟨S/l,C c⁻¹*R (r+v) (y+3*v*z) z,?_⟩
  have hd : C l*R (r+v) (S/l) (T/l)=R (r+v) S T := by
    unfold R
    rw [mul_add,← mul_assoc,← map_mul,← map_mul,mul_div_cancel₀ _ hl,mul_div_cancel₀ _ hl]
  have hh : C c*C c⁻¹=(1:ℚ[X]) := by rw [← map_mul,mul_inv_cancel₀ hc,map_one]
  rw [hL,hw,hd,mul_mul_mul_comm,hh,one_mul]
  unfold R U S T
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
  ring

set_option maxHeartbeats 900000 in
lemma local_step {h : ℤ} (hr : V r 1) (hδ : E δ (2*h)) (hh : 1 ≤ h)
    (hB : E B (-h)) (hd : E d 0 ∨ E d 1) (hl : l ≠ 0)
    (hw : W.natDegree ≤ 2) (hL : L.natDegree ≤ 3) (hprim : Prim W)
    (h4 : E (W.coeff 0) 0 → V (W.coeff 1) 1 → V (W.coeff 2) 1 → V (W.coeff 1) 2)
    (he : L^2-C d*U r δ*W^2 = C (l^2)*F) (hu : U r δ ∣ L-C l*R r A B) :
    2 ≤ h ∧ ∃ r' δ' A' B' : ℚ, V r' 1 ∧ E δ' (2*(h-1)) ∧ E B' (-(h-1)) ∧
      E (W.coeff 2) 0 ∧ W=C (W.coeff 2)*U r' δ' ∧ W ∣ L-C l*R r' A' B' := by
  let a := W.coeff 0+W.coeff 1*r+W.coeff 2*r^2
  let b := W.coeff 1+2*r*W.coeff 2
  let c := W.coeff 2
  obtain ⟨ha,hb,hc,hp,h4'⟩ := moved hr hprim h4
  obtain ⟨y,z,hL'⟩ := linear_part hL hu
  have hw' : W=C a+C b*(X-C r)+C c*(X-C r)^2 := quad_shift hw r
  obtain ⟨hj,e0,e1',e2',e3,e4'⟩ := local_coeff hl he hL' hw'
  obtain ⟨hf1,hf2,hf3,hf4,hf5,hf6⟩ := vals hr (hδ.w (by omega : 2 ≤ 2*h))
  have hA : V A (h+2) := by
    have ht : V (2*A*B) 3 := by rw [hj]; exact hf1.add ((hδ.v.mul hf3).w (by omega))
    exact ((ht.unmulR hB).unmul e2).w (by omega)
  let i := padicValRat 2 l-h
  have hl' : E l (i+h) := ⟨hl,by unfold i; omega⟩
  have hloc : Local h i δ d l A (l*B) y z a b c (g2 r δ) (g3 r δ) (g4 r δ) (g5 r) (-7) :=
    ⟨hh,hδ,hd,hl',hA,(hl'.mul hB).atEq (by omega),ha,hb,hc,hf2,hf3,hf4,hf5,hf6,
      hp,h4',e0,e1',e2',e3,e4'⟩
  obtain ⟨hh',ec,hv,hD,hB'⟩ := hloc.step
  have hw2 := recenter ec.ne hw'
  obtain ⟨A',hdiv⟩ := line_new ec.ne hl hL' hw2
  exact ⟨hh',_,_,A',_,hr.add hv,hD,hB',ec,hw2,hdiv⟩
end Level23


namespace Level23
open Polynomial
variable {W S : ℚ[X]} {d a b c x y z : ℚ}

lemma degfa : fa.natDegree = 3 := by
  have hl : (1-X^2 : ℚ[X]).natDegree < (X^3 : ℚ[X]).natDegree := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    simp
  unfold fa
  rw [natDegree_add_eq_right_of_natDegree_lt hl,natDegree_X_pow]

lemma monfa : fa.Monic := by
  change fa.coeff fa.natDegree=1
  rw [degfa]
  simp only [fa,coeff_add,coeff_sub,coeff_X_pow,coeff_one]; norm_num

lemma remainder (h : fa ∣ S^2-C d*W) :
    ∃ T : ℚ[X], T.natDegree ≤ 2 ∧ fa ∣ T^2-C d*W := by
  let T := modByMonic S fa
  have hn : fa ≠ 1 := by
    intro he
    have hd := degfa
    rw [he,natDegree_one] at hd
    contradiction
  have hd := natDegree_modByMonic_lt S monfa hn
  rw [degfa] at hd
  refine ⟨T,Nat.le_of_lt_succ hd,?_⟩
  have hu : T+fa*divByMonic S fa=S := modByMonic_add_div _ _
  obtain ⟨v,hv⟩ := h
  refine ⟨v-divByMonic S fa*(T+S),?_⟩
  linear_combination hv+(T+S)*hu

lemma sq_coeff (hw : W.natDegree ≤ 2) (hs : S.natDegree ≤ 2)
    (h : fa ∣ S^2-C d*W) :
    let x := S.coeff 0
    let y := S.coeff 1
    let z := S.coeff 2
    d*W.coeff 0=x^2-2*y*z-z^2 ∧ d*W.coeff 1=2*x*y-z^2 ∧
      d*W.coeff 2=y^2+2*x*z+2*y*z+z^2 := by
  intro x y z
  let T := C (x^2-2*y*z-z^2)+C (2*x*y-z^2)*X+C (y^2+2*x*z+2*y*z+z^2)*X^2
  have ht : fa ∣ S^2-T := by
    refine ⟨C (2*y*z+z^2)+C (z^2)*X,?_⟩
    rw [show S=C x+C y*X+C z*X^2 from rep2 hs]
    unfold T fa
    simp only [map_add,map_mul,map_sub,map_pow,map_ofNat]
    ring
  have hg := dvd_sub ht h
  rw [show S^2-T-(S^2-C d*W)=C d*W-T by ring] at hg
  have he : C d*W=T := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_natDegree_lt hg
    rw [degfa]
    have hT : T.natDegree ≤ 2 := by
      unfold T
      apply natDegree_add_le_of_degree_le
      · rw [add_comm,natDegree_add_C]
        exact le_trans (natDegree_C_mul_le _ _) (by simp)
      exact le_trans (natDegree_C_mul_le _ _) (by simp)
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (lt_of_le_of_lt
      (natDegree_C_mul_le _ _) (Nat.lt_succ_of_le hw)) (Nat.lt_succ_of_le hT))
  have hh (i : ℕ) := congrArg (fun p : ℚ[X] => p.coeff i) he
  have he0 := hh 0
  have he1 := hh 1
  have he2 := hh 2
  simp only [T,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X] at he0 he1 he2
  norm_num at he0 he1 he2
  exact ⟨he0,he1,he2⟩

lemma even_sq {x : ℚ} (hv : V x 0) (hs : V (x^2) 1) : V x 1 := by
  rcases hv.next with h|h
  · have := h.sq.bound hs
    omega
  exact h

lemma sq_norm (ha : V a 0) (hb : V b 0) (hc : V c 0)
    (hp : E a 0 ∨ E b 0 ∨ E c 0)
    (hx : V x 0) (hy : V y 0) (hz : V z 0) (hs : E x 0 ∨ E y 0 ∨ E z 0)
    (h0 : d*a=x^2-2*y*z-z^2) (h1 : d*b=2*x*y-z^2)
    (h2 : d*c=y^2+2*x*z+2*y*z+z^2) : E d 0 := by
  have hxy := (e2.v.mul hx).mul hy
  have hxz := (e2.v.mul hx).mul hz
  have hyz := (e2.v.mul hy).mul hz
  have hu : V d 0 := by
    rcases hp with he|he|he
    · have hh : V (d*a) 0 := by rw [h0]; exact (hx.sq.sub (hyz.w (by decide))).sub hz.sq
      exact hh.unmulR he
    · have hh : V (d*b) 0 := by rw [h1]; exact (hxy.w (by decide)).sub hz.sq
      exact hh.unmulR he
    have hh : V (d*c) 0 := by
      rw [h2]
      exact ((hy.sq.add (hxz.w (by decide))).add (hyz.w (by decide))).add hz.sq
    exact hh.unmulR he
  rcases hu.next with hu|hu
  · exact hu
  have hz' := even_sq hz (by rw [show z^2=2*x*y-d*b by linear_combination h1]; exact hxy.sub (hu.mul hb))
  have hx' := even_sq hx (by
    rw [show x^2=d*a+2*y*z+z^2 by linear_combination -h0]
    exact ((hu.mul ha).add hyz).add (hz'.sq.w (by decide)))
  have hy' := even_sq hy (by
    rw [show y^2=d*c-2*x*z-2*y*z-z^2 by linear_combination -h2]
    exact (((hu.mul hc).sub hxz).sub hyz).sub (hz'.sq.w (by decide)))
  rcases hs with he|he|he
  · have := he.bound hx'; omega
  · have := he.bound hy'; omega
  have := he.bound hz'; omega

lemma fa_four (hw : W.natDegree ≤ 2) (hp : Prim W)
    (hd : d ≠ 0) (h : fa ∣ S^2-C d*W)
    (he : V (W.coeff 0) 1 ∨ V (W.coeff 2) 1)
    (hb : V (W.coeff 1) 1) : V (W.coeff 1) 2 := by
  obtain ⟨T,ht,hT⟩ := remainder h
  obtain ⟨ha,hb0,hc,hp⟩ := hp
  have hw0 : W ≠ 0 := by
    intro he
    rw [he] at hp
    simp [E] at hp
  have ht0 : T ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0),zero_sub] at hT
    have hn := eq_zero_of_dvd_of_natDegree_lt hT (by
      rw [degfa,natDegree_neg]
      exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (Nat.lt_succ_of_le hw))
    exact neg_ne_zero.mpr (mul_ne_zero (C_ne_zero.mpr hd) hw0) hn
  obtain ⟨u,hu,hp'⟩ := prim_scale ht ht0
  have hdiv : fa ∣ (C u*T)^2-C (u^2*d)*W := by
    rw [map_mul,map_pow,mul_pow,mul_assoc,← mul_sub]
    exact dvd_mul_of_dvd_right hT _
  obtain ⟨h0,h1,h2⟩ := sq_coeff hw (le_trans (natDegree_C_mul_le _ _) ht) hdiv
  obtain ⟨hx,hy,hz,hs⟩ := hp'
  have hh := sq_norm ha hb0 hc hp hx hy hz hs h0 h1 h2
  let x := (C u*T).coeff 0
  let y := (C u*T).coeff 1
  let z := (C u*T).coeff 2
  have hz' := even_sq hz (by
    rw [show z^2=2*x*y-u^2*d*W.coeff 1 by linear_combination h1]
    exact ((e2.v.mul hx).mul hy).sub (hh.v.mul hb))
  have hv : V (2*x*y) 2 := by
    rcases he with he|he
    · have hx' := even_sq hx (by
        rw [show x^2=u^2*d*W.coeff 0+2*y*z+z^2 by linear_combination -h0]
        exact ((hh.v.mul he).add ((e2.v.mul hy).mul hz)).add (hz'.sq.w (by decide)))
      exact (e2.v.mul hx').mul hy
    have hy' := even_sq hy (by
      rw [show y^2=u^2*d*W.coeff 2-2*x*z-2*y*z-z^2 by linear_combination -h2]
      exact (((hh.v.mul he).sub ((e2.v.mul hx).mul hz)).sub
        ((e2.v.mul hy).mul hz)).sub (hz'.sq.w (by decide)))
    exact (e2.v.mul hx).mul hy'
  have hk : V (u^2*d*W.coeff 1) 2 := by rw [h1]; exact hv.sub hz'.sq
  exact hk.unmul hh

end Level23


namespace Level23
open Polynomial
variable {x y z r δ A B d : ℚ} {S W : ℚ[X]}

lemma yunit (hx : V x 1) (hy : y^2=F.eval x) : E y 0 := by
  have hu : E (1-x^2+x^3) 0 := by
    rw [show x^3=x^2*x by ring]
    exact (e1.sub hx.sq (by decide)).add (hx.sq.mul hx) (by decide)
  have hv : E (1-8*x+3*x^2-7*x^3) 0 := by
    rw [show x^3=x^2*x by ring]
    exact ((e1.sub (e8.v.mul hx) (by decide)).add
      ((show V 3 0 from vn 3).mul hx.sq) (by decide)).sub
        ((show V 7 0 from vn 7).mul (hx.sq.mul hx)) (by decide)
  have he : E (y^2) 0 := by
    rw [hy]
    simp [F]
    exact hu.mul hv
  have hh := he.eq
  rw [padicValRat.pow] at hh
  exact ⟨by intro h; exact he.ne (by rw [h]; norm_num),by omega⟩

lemma ysign (hy : E y 0) : ∃ z : ℚ, z^2=y^2 ∧ E (z-1) 1 := by
  have hh : V (y-1) 1 := by
    apply red_zero (hy.v.sub e1.v)
    change red ((⟨y,hy.v⟩ : Z)-⟨1,e1.v⟩) = 0
    rw [map_sub,red1 hy,red1 e1,sub_self]
  rcases hh.next with hh|hh
  · exact ⟨y,rfl,hh⟩
  exact ⟨-y,neg_sq y,by rw [show -y-1= -2-(y-1) by ring]; exact e2.neg.sub hh (by decide)⟩

lemma init_data (x : ℚ) (hx : V x 1) :
    (X*(X-C x)).natDegree ≤ 2 ∧ Prim (X*(X-C x)) ∧
    (X*(X-C x)).coeff 0=0 ∧ (X*(X-C x)).coeff 1= -x := by
  have hd : (X*(X-C x)).natDegree ≤ 2 := by
    apply le_trans natDegree_mul_le
    rw [natDegree_X_sub_C,natDegree_X]
  have he : X*(X-C x) = X^2-C x*X := by ring
  have h0 : (X*(X-C x)).coeff 0=0 := by rw [he]; simp [coeff_X_pow]
  have h1 : (X*(X-C x)).coeff 1= -x := by rw [he]; simp [coeff_X_pow]
  have h2 : (X*(X-C x)).coeff 2=1 := by rw [he]; simp [coeff_X_pow]
  refine ⟨hd,?_,h0,h1⟩
  unfold Prim
  rw [h0,h1,h2]
  exact ⟨vz _,hx.neg.w (by decide),e1.v,.inr (.inr e1)⟩

lemma init_div (hx : x ≠ 0) (hy : y^2=F.eval x) (hB : B*x=y-1) :
    X*(X-C x) ∣ (R r (1+B*r) B)^2-F := by
  let P := (R r (1+B*r) B)^2-F
  have h0 : P.eval 0=0 := by simp [P,R,F]
  have h1 : P.eval x=0 := by
    unfold P R
    rw [eval_sub,eval_pow,eval_add,eval_mul,eval_C,eval_C,eval_sub,eval_X,eval_C,← hy]
    rw [show 1+B*r+B*(x-r)=y by linear_combination hB,sub_self]
  have hd : X ∣ P := by simpa using (dvd_iff_isRoot.mpr (show P.IsRoot 0 from h0))
  obtain ⟨Q,hQ⟩ := hd
  rw [hQ,eval_mul,eval_X] at h1
  obtain ⟨T,hT⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot x from (mul_eq_zero.mp h1).resolve_left hx)
  exact ⟨T,by change P=_; rw [hQ,hT]; ring⟩

lemma initial_step (hx : x ≠ 0) (hv : V x 1) (hy : y^2=F.eval x)
    (hd : d ≠ 0) (hs : fa ∣ S^2-C d*(X*(X-C x))) :
    ∃ (h : ℤ) (r δ A B : ℚ), 1 ≤ h ∧ V r 1 ∧ E δ (2*h) ∧ E B (-h) ∧
      U r δ=X*(X-C x) ∧ U r δ ∣ (R r A B)^2-F := by
  obtain ⟨hw,hp,h0,h1⟩ := init_data x hv
  have h2 := fa_four hw hp hd hs (.inl (by rw [h0]; exact vz _)) (by rw [h1]; exact hv.neg)
  rw [h1] at h2
  have hx2 : 2 ≤ padicValRat 2 x := by
    have he := h2.resolve_left (neg_ne_zero.mpr hx)
    rwa [padicValRat.neg] at he
  let h := padicValRat 2 x-1
  let r := x/2
  have hr : E r h := E.div (show E x (padicValRat 2 x) from ⟨hx,rfl⟩) e2
  obtain ⟨z,hz,he⟩ := ysign (yunit hv hy)
  let B := (z-1)/x
  have hB : E B (-h) := (he.div (show E x (padicValRat 2 x) from ⟨hx,rfl⟩)).atEq (by unfold h; omega)
  have hu : U r (r^2)=X*(X-C x) := by
    have hh : x=2*r := by unfold r; ring
    unfold U
    rw [hh,map_mul,map_ofNat,map_pow]
    ring
  exact ⟨h,r,r^2,1+B*r,B,by unfold h; omega,hr.w (by unfold h; omega),hr.sq,hB,hu,
    by rw [hu]; exact init_div hx (hz.trans hy) (div_mul_cancel₀ _ hx)⟩

end Level23

namespace Level23
open Polynomial

variable {W L : ℚ[X]} {r δ d t : ℚ}

lemma usext : (U r δ).natDegree = 2 := by
  unfold U
  rw [natDegree_sub_C,natDegree_pow,natDegree_X_sub_C,mul_one]

lemma lead6 : F.coeff 6 = -7 := by
  have he : F = C 1-C 8*X+C 2*X^2+C 2*X^3-C 11*X^4+C 10*X^5-C 7*X^6 := by
    unfold F
    simp only [map_one,map_ofNat]
    ring
  rw [he]
  simp only [coeff_sub,coeff_add,coeff_C,coeff_C_mul,coeff_X_pow,coeff_X]
  norm_num

lemma exact_two (hL : L.natDegree ≤ 3) (hW : W.natDegree ≤ 2)
    (ht : t ≠ 0) (he : L^2-C d*U r δ*W^2=C (t^2)*F) : W.natDegree = 2 := by
  by_contra hn
  have hd : (C d*U r δ*W^2).natDegree < 6 := by
    have h1 := natDegree_C_mul_le d (U r δ)
    rw [usext] at h1
    have h2 := natDegree_pow_le (p := W) (n := 2)
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  have h6 : (L^2).coeff 6 = L.coeff 3 ^ 2 := coeff_pow_of_natDegree_le (m := 2) hL
  have hq := congrArg (fun P : ℚ[X] => P.coeff 6) he
  change (L^2-C d*U r δ*W^2).coeff 6 = (C (t^2)*F).coeff 6 at hq
  rw [coeff_sub,h6,coeff_eq_zero_of_natDegree_lt hd,coeff_C_mul,lead6] at hq
  linarith [sq_nonneg (L.coeff 3),sq_pos_of_ne_zero ht]

lemma mod_half (ht : t ≠ 0) (he : L^2-C d*U r δ*W^2=C (t^2)*F) :
    W ∣ F-(C t⁻¹*L)^2 := by
  have hinv : C t⁻¹ ^ 2*C (t^2) = (1 : ℚ[X]) := by
    rw [← map_pow,← map_mul,← mul_pow,inv_mul_cancel₀ ht,one_pow,map_one]
  refine ⟨-C t⁻¹ ^ 2*C d*U r δ*W,?_⟩
  rw [mul_pow]
  linear_combination -(C t⁻¹ ^ 2)*he-F*hinv

lemma mod_next {P : ℚ[X]} (ht : t ≠ 0)
    (he : W ∣ F-(C t⁻¹*L)^2) (hu : W ∣ L-C t*P) : W ∣ P^2-F := by
  have hd := dvd_mul_of_dvd_right hu (C t⁻¹)
  rw [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ ht,map_one,one_mul] at hd
  have hh := dvd_add he (dvd_mul_of_dvd_left hd (C t⁻¹*L+P))
  rw [show F-(C t⁻¹*L)^2+(C t⁻¹*L-P)*(C t⁻¹*L+P) = -(P^2-F) by ring] at hh
  exact dvd_neg.mp hh

lemma fa_factor : fa ∣ F := ⟨fb,rfl⟩

theorem no_point (x y : ℚ) (hx : x ≠ 0) (hv : V x 1) (hy : y^2=F.eval x)
    (hglobal : ∀ W V : ℚ[X], W.natDegree = 2 → W ∣ F-V^2 →
      ∃ (d : ℚ) (s : ℚ[X]), (E d 0 ∨ E d 1) ∧ F ∣ s^2-C d*W)
    (hhalf : ∀ (r δ A B d : ℚ) (s : ℚ[X]), δ ≠ 0 → d ≠ 0 → F ∣ s^2-C d*U r δ →
      U r δ ∣ (R r A B)^2-F → ∃ (l w : ℚ[X]) (t : ℚ), l.natDegree ≤ 3 ∧
        w.natDegree ≤ 2 ∧ Prim w ∧ t ≠ 0 ∧ l^2-C d*U r δ*w^2 = C (t^2)*F ∧
        U r δ ∣ l-C t*R r A B) : False := by
  classical
  let P (n : ℕ) := ∃ (h : ℤ) (r δ A B : ℚ), h.toNat=n ∧ 1 ≤ h ∧
    V r 1 ∧ E δ (2*h) ∧ E B (-h) ∧ U r δ ∣ (R r A B)^2-F
  have flip {W P : ℚ[X]} (h : W ∣ P^2-F) : W ∣ F-P^2 := by
    rw [← neg_sub]
    exact dvd_neg.mpr h
  have nz {d : ℚ} (h : E d 0 ∨ E d 1) : d ≠ 0 := h.elim E.ne E.ne
  have hex : ∃ n : ℕ, P n := by
    obtain ⟨z,hz,_⟩ := ysign (yunit hv hy)
    have hh := init_div (r := 0) hx (hz.trans hy) (div_mul_cancel₀ (z-1) hx)
    have hdeg : (X*(X-C x)).natDegree=2 := by
      rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero _),natDegree_X,natDegree_X_sub_C]
    obtain ⟨d,s,hd,hs⟩ := hglobal _ _ hdeg (flip hh)
    obtain ⟨h,r,δ,A,B,hh,hr,hδ,hB,_,hU⟩ := initial_step hx hv hy (nz hd) (fa_factor.trans hs)
    exact ⟨_,h,r,δ,A,B,rfl,hh,hr,hδ,hB,hU⟩
  obtain ⟨h,r,δ,A,B,hn,hh,hr,hδ,hB,hU⟩ := Nat.find_spec hex
  obtain ⟨d,s,hd,hs⟩ := hglobal _ _ usext (flip hU)
  obtain ⟨l,w,t,hl,hw,hp,ht,he,hu⟩ := hhalf r δ A B d s hδ.ne (nz hd) hs hU
  have hmod := mod_half ht he
  obtain ⟨d',s',hd',hs'⟩ := hglobal _ _ (exact_two hl hw ht he) hmod
  have h4 : E (w.coeff 0) 0 → V (w.coeff 1) 1 → V (w.coeff 2) 1 → V (w.coeff 1) 2 :=
    fun _ hb hc => fa_four hw hp (nz hd') (fa_factor.trans hs') (.inr hc) hb
  obtain ⟨hh',r',δ',A',B',hr',hδ',hB',_,hw',hu'⟩ :=
    local_step hr hδ hh hB hd ht hw hl hp h4 he hu
  have hdvd : U r' δ' ∣ w := by rw [hw']; exact dvd_mul_left _ _
  have hm := Nat.find_min' hex (m := (h-1).toNat)
    ⟨h-1,r',δ',A',B',rfl,by omega,hr',hδ',hB',hdvd.trans (mod_next ht hmod hu')⟩
  omega

end Level23

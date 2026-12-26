import Conjectures.CenterManuscripts.PlaneMazurBound.Models

namespace Level29
open Polynomial
open Level23 (V E Prim)

def Filters (W : ℚ[X]) : Prop :=
  let a := W.coeff 0
  let b := W.coeff 1
  let c := W.coeff 2
  (E a 0 → E c 0 → E b 1 ∧ V (a-c) 3) ∧
  (E b 0 → E (a+b+c) 1) ∧
  (V a 2 → V b 1 → E c 0 → V b 2)

end Level29

/- For even centres the ordinary branch has the same descent parameter
as at level 23. The additional branch has odd centre and requires a
second halving. The three possible valuation ranges for its scalar are
excluded by comparing coefficients at the prime 2. -/

namespace Level29
open Level23 (V E e1 e2 e4 e8 vn vz red red_zero red1 Z)
variable {x y : ℚ}

lemma odd_sub (h : E x 0) : V (x-1) 1 := by
  apply red_zero (h.v.sub e1.v)
  change red ((⟨x,h.v⟩ : Z)-⟨1,e1.v⟩) = 0
  rw [map_sub,red1 h,red1 e1,sub_self]

lemma odd_square (h : E x 0) : V (x^2-1) 3 := by
  obtain ⟨z,hz,he⟩ := Level23.ysign h
  have ht : E ((z-1)/2) 0 := he.div e2
  have hv := (odd_sub ht).add e2.v
  have hw := (e4.v.mul ht.v).mul hv
  rwa [show 4*((z-1)/2)*((z-1)/2-1+2)=z^2-1 by ring,hz] at hw

lemma sq_two (h : E x 1) : V (x^2-4) 5 := by
  have hv := e4.v.mul (odd_square (show E (x/2) 0 from h.div e2))
  rwa [show 4*((x/2)^2-1)=x^2-4 by ring] at hv

lemma sq_four (h : E x 2) : V (x^2-16) 7 := by
  have hv := e4.sq.v.mul (odd_square (show E (x/4) 0 from h.div e4))
  rwa [show 4^2*((x/4)^2-1)=x^2-16 by ring] at hv

lemma e16 : E 16 4 := by rw [show (16:ℚ)=4^2 by norm_num]; exact e4.sq

lemma vzero {x : ℚ} : V x (min 0 (padicValRat 2 x)) := .inr (min_le_right _ _)

lemma same_unit (hx : E x 0) (h : V (x-y) 1) : E y 0 := by
  have ht := hx.sub h (by decide)
  rwa [sub_sub_cancel] at ht

lemma unit_of_sub (h : V (x-1) 1) : E x 0 := by
  have ht := e1.addR h (by decide)
  rwa [sub_add_cancel] at ht

lemma mul_unit_sub (hx : V (x-1) 2) (hy : V (y-1) 2) : V (x*y-1) 2 := by
  rw [show x*y-1=(x-1)*y+(y-1) by ring]
  exact (hx.mul (unit_of_sub (hy.w (by decide))).v).add hy

lemma div_unit_sub (hx : V (x*y-1) 2) (hy : V (y-1) 2) : V (x-1) 2 := by
  have ht := hx.sub hy
  rw [show x*y-1-(y-1)=(x-1)*y by ring] at ht
  exact ht.unmulR (unit_of_sub (hy.w (by decide)))

lemma minus_bad (h : V (x-1) 2) (k : V (x+1) 2) : False := by
  have ht := k.sub h
  rw [show x+1-(x-1)=2 by ring] at ht
  have := e2.bound ht
  omega

lemma raise {i : ℤ} (hx : E x i) (hy : E y i) : V (x+y) (i+1) := by
  have hh := odd_sub ((hy.neg.div hx).atEq (sub_self i))
  have hw := (hx.v.mul hh).neg
  have hx0 := hx.ne
  rwa [show -(x*(-y/x-1))=x+y by field_simp; ring] at hw

lemma vsq {i : ℤ} (hx : V (x^2) (2*i-1)) : V x i := by
  have hv := hx.unsq (by omega : 2*(i-1) ≤ 2*i-1)
  rcases hv.next with h|h
  · have := h.sq.bound hx
    omega
  exact h.w (by omega)

lemma nonsq {i : ℤ} {d : ℚ} (hx : E x i) (hd : V (d-1) 2)
    (he : V (d*x^2+y^2) (2*i+2)) : False := by
  have h := he.div hx.sq
  have hn := hx.ne
  rw [show (d*x^2+y^2)/x^2=d+(y/x)^2 by field_simp] at h
  have hs := (h.w (by omega : 2 ≤ 2*i+2-2*i)).sub hd
  rw [show d+(y/x)^2-(d-1)=(y/x)^2+1 by ring] at hs
  have hu : V ((y/x)^2) 0 := by
    have hu := (hs.w (by decide : (0:ℤ) ≤ 2)).sub e1.v
    rwa [add_sub_cancel_right] at hu
  rcases (hu.unsq (by decide : (2:ℤ)*0 ≤ 0)).next with hh|hh
  · exact minus_bad ((odd_square hh).w (by decide)) hs
  have ht := hs.sub hh.sq
  rw [add_sub_cancel_left] at ht
  have := e1.bound ht
  omega

end Level29

namespace Level29
open Level23 (V E e1 e2 e4 e8 vn vz Prim prim_scale rep2 even_sq Fold aligned
  quad_shift linear_part recenter line_new extract ysign init_data
  Z red red_zero red_one red0 red1 red_mul_unit red_same agree)
private def row (x y z u v w j k : ZMod 2) : Prop :=
    (x=1 ∨ y=1 ∨ z=1) →
    x*u=y^2+j*u^2+k*x^2 →
    x*v+y*u=0 →
    x*w+y*v+z*u=z^2+j*v^2+k*y^2 →
    y*w+z*v=0 →
    z*w=x+j*w^2+k*z^2 →
    (j=0 ∧ x=0 ∧ y=0 ∧ z=1 ∧ u=1 ∧ v=0) ∨
      (x=1 ∧ z=1 ∧ (j=0 ∨ y=1))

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
    x*w+y*v+z*u=z^2+j*v^2+k*y^2 →
    y*w+z*v=0 →
    z*w=x+j*w^2+k*z^2 →
    (j=0 ∧ x=0 ∧ y=0 ∧ z=1 ∧ u=1 ∧ v=0) ∨
      (x=1 ∧ z=1 ∧ (j=0 ∨ y=1)) := by
  intro x y z u v w j k
  have h := pass (pass (pass (pass (pass (pass (pass (pass checkrow x) y) z) u) v) w) j) k
  exact of_decide_eq_true h

variable {x y z a b c u v w m n j k p q r s t : ℚ}

set_option maxHeartbeats 700000 in
lemma classify (h : Fold x y z a b c u v w m n j k p q r s t)
    (hx : V x 0) (hy : V y 0) (hz : V z 0)
    (ha : V a 0) (hb : V b 0) (hc : V c 0)
    (hu : V u 0) (hv : V v 0) (hw : V w 0)
    (hm : V m 0) (hn : V n 0) (hj : V j 0) (hk : V k 0)
    (hp : V p 1) (hq : V q 1) (hr : V r 1) (hs : V s 1) (ht : E t 0)
    (hax : red ⟨x,hx⟩ = red ⟨a,ha⟩) (hby : red ⟨y,hy⟩ = red ⟨b,hb⟩)
    (hcz : red ⟨z,hz⟩ = red ⟨c,hc⟩) (hnx : red ⟨n,hn⟩ = red ⟨x,hx⟩)
    (hprim : E a 0 ∨ E b 0 ∨ E c 0) :
    (V j 1 ∧ V x 1 ∧ V y 1 ∧ E z 0 ∧ E u 0 ∧ V v 1) ∨
      (E x 0 ∧ E z 0 ∧ (V j 1 ∨ E y 0)) := by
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
  let R : Z := ⟨r,hr.w (by decide)⟩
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
  have hR : red R=0 := red0 hr
  have hS : red S=0 := red0 hs
  have hF : red F=1 := red1 ht
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,show (2:ZMod 2)=0 by decide,
    hA,hB,hC,hN,hP,hQ,hR,hS,hF,mul_zero,zero_mul,mul_one,add_zero,sub_zero] at h0 h1 h2 h3 h4
  rcases possibilities (red X) (red Y) (red T) (red I) (red J) (red K) (red D) (red H)
    hpr h0 h1 h2 h3 h4 with ⟨a1,a2,a3,a4,a5,a6⟩|⟨a1,a2,a3⟩
  · exact .inl ⟨red_zero hj a1,red_zero hx a2,red_zero hy a3,red_one hz a4,
      red_one hu a5,red_zero hv a6⟩
  exact .inr ⟨red_one hx a1,red_one hz a2,a3.imp (red_zero hj) (red_one hy)⟩
end Level29

namespace Level29
open Level23 (V E e1 e2 e4 e8 vn vz Prim prim_scale rep2 even_sq Fold aligned
  quad_shift linear_part recenter line_new extract ysign init_data
  Z red red_zero red_one red0 red1 red_mul_unit red_same agree)

structure Local (h i : ℤ) (δ d L A x y z a b c p q r s t : ℚ) : Prop where
  hh : 1 ≤ h
  hδ : E δ (2*h)
  hd : E d 0 ∨ E d 1
  hl : E L (i+h)
  hA : V A (h+1)
  hx : E x i
  ha : V a 0
  hb : V b 0
  hc : V c 0
  hp : V p 1
  hq : V q 1
  hr : V r 1
  hs : V s 1
  ht : E t 0
  prim : E a 0 ∨ E b 0 ∨ E c 0
  at4 : E a 0 → E c 0 → V b 1
  eq0 : d*a^2=x^2-δ*y^2+2*L*A*y-L^2*p
  eq1 : d*(2*a*b)=2*x*y-δ*(2*y*z)+2*L*A*z-L^2*q
  eq2 : d*(b^2+2*a*c)=y^2+2*x*z-δ*z^2-L^2*r
  eq3 : d*(2*b*c)=2*y*z-L^2*s
  eq4 : d*c^2=z^2-L^2*t

variable {h i : ℤ} {δ d L A x y z a b c p q r s t : ℚ}
variable {T : ℚ}
section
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
        ((H.hδ.v.mul hz.sq).w (by omega))).add ((H.hl.sq.v.mul H.hr).w (by omega))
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
    exact ((H.hδ.v.mul hz.sq).w (by omega)).add ((H.hl.sq.v.mul H.hr).w (by omega))
  have h3 : V (2*y*z-d*(2*b*c)) (2*h) := by
    rw [show 2*y*z-d*(2*b*c)=L^2*s by linear_combination -H.eq3]
    exact (H.hl.sq.v.mul H.hs).w (by omega)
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

lemma Local.reduce (ha0 : ¬ E a 0) (hu : E T 0) (hk : V (d-T^2) (2*h))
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
  have Hc := classify Hf ex ey ez H.ha H.hb H.hc
    (((e2.v.mul hx).div H.hδ).w (by omega)) (((e2.v.mul hy).div H.hδ).w (by omega))
    (((e2.v.mul hz).div H.hδ).w (by omega)) (((H.hl.v.mul H.hA).div H.hδ).w (by omega))
    (en.w (by omega)) ((H.hδ.div e4).w (by omega)) ((hk.div H.hδ).w (by omega))
    H.hp H.hq H.hr H.hs H.ht hx' hy' hz' (red_same hi H.hx en) H.prim
  rcases Hc with ⟨hj,xx,_,gz,uu,vv⟩|⟨xx,zz,yy⟩
  · have hl := (H.hδ.div e4).bound hj
    have ix := H.hx.bound xx
    have cc := red_one H.hc (hz'.symm.trans (red1 gz))
    have tu := (H.hδ.mul uu).div e2
    have tv := (H.hδ.v.mul vv).div e2
    have hd := H.hδ.ne
    rw [show δ*(2*(x-T*a)/δ)/2=x-T*a by field_simp] at tu
    rw [show δ*(2*(y-T*b)/δ)/2=y-T*b by field_simp] at tv
    exact ⟨by omega,by omega,gz,cc,tu.atEq (by omega),tv.w (by omega)⟩
  exact False.elim (ha0 (red_one H.ha (hx'.symm.trans (red1 xx))))

lemma Local.other (ha0 : E a 0) (hu : E T 0) (hk : V (d-T^2) (2*h))
    (hx : V (x-T*a) (2*h-1)) (hy : V (y-T*b) (2*h-1)) (hz : V (z-T*c) (2*h-1)) :
    2 ≤ h ∧ i=0 ∧ E c 0 := by
  have hh := H.hh
  obtain ⟨hi,ey,ez⟩ := H.nonneg
  have ex := H.hx.w hi
  have hx' := red_mul_unit ex H.ha hu (hx.w (by omega))
  have hy' := red_mul_unit ey H.hb hu (hy.w (by omega))
  have hz' := red_mul_unit ez H.hc hu (hz.w (by omega))
  have en : E (L^2/δ) (2*i) := (H.hl.sq.div H.hδ).atEq (by omega)
  have Hf := H.fold T
  have Hc := classify Hf ex ey ez H.ha H.hb H.hc
    (((e2.v.mul hx).div H.hδ).w (by omega)) (((e2.v.mul hy).div H.hδ).w (by omega))
    (((e2.v.mul hz).div H.hδ).w (by omega)) (((H.hl.v.mul H.hA).div H.hδ).w (by omega))
    (en.w (by omega)) ((H.hδ.div e4).w (by omega)) ((hk.div H.hδ).w (by omega))
    H.hp H.hq H.hr H.hs H.ht hx' hy' hz' (red_same hi H.hx en) H.prim
  rcases Hc with ⟨hj,xx,_,gz,uu,vv⟩|⟨xx,zz,yy⟩
  · have aa := red1 ha0
    have hh1 := red0 xx
    have : (0:ZMod 2)=1 := hh1.symm.trans (hx'.trans aa)
    contradiction
  have cc := red_one H.hc (hz'.symm.trans (red1 zz))
  have it := H.hx.diff xx
  have vv := H.at4 ha0 cc
  rcases yy with hj|yy
  · have hl := (H.hδ.div e4).bound hj
    exact ⟨by omega,it,cc⟩
  have bb := red_one H.hb (hy'.symm.trans (red1 yy))
  have := bb.bound vv
  omega

end

set_option maxHeartbeats 700000 in
lemma Local.rank (ha0 : ¬ E a 0) (H : Local h i δ d L A x y z a b c p q r s t)
    (hu : E T 0) (hk : V (d-T^2) (2*h))
    (hx : V (x-T*a) (2*h-1)) (hy : V (y-T*b) (2*h-1)) (hz : V (z-T*c) (2*h-1)) :
    2 ≤ h ∧ i=2*h-2 ∧ E c 0 ∧ E a (2*h-2) ∧ V b (2*h-1) ∧ V y (2*h-1) ∧
      E (x-T*a) (2*h-1) := by
  obtain ⟨hh,hi,gz,cc,hh0,hh1⟩ := H.reduce ha0 hu hk hx hy hz
  let u := 2*(x-T*a)/δ
  let v := 2*(y-T*b)/δ
  let m := L*A/δ
  let n := L^2/δ
  let j := δ/4
  let k := (d-T^2)/δ
  have eu : E u 0 := ((e2.mul hh0).div H.hδ).atEq (by omega)
  have ev : V v 1 := ((e2.v.mul hh1).div H.hδ).w (by omega)
  have em : V m (i+1) := ((H.hl.v.mul H.hA).div H.hδ).w (by omega)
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
lemma Local.step (ha0 : ¬ E a 0) (H : Local h i δ d L A x y z a b c p q r s t) :
    let v := -b/(2*c)
    let D := v^2-a/c
    2 ≤ h ∧ E c 0 ∧ V v 1 ∧ E D (2*(h-1)) ∧
      E ((x-δ*z+2*v*y+(3*v^2+D)*z)/L) (-(h-1)) := by
  obtain ⟨T,hu,hk,hx,hy,hz⟩ := H.scale
  obtain ⟨hh,hi,cc,ha,hb,ey,eu⟩ := H.rank ha0 hu hk hx hy hz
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

end Level29

namespace Level29
open Polynomial
open Level23 (V E e1 e2 e4 e8 vn vz extract)
variable {r δ a b c d x y z A B l : ℚ} {W L : ℚ[X]}

def g0 (r : ℚ) := 1-4*r-12*r^2+2*r^3+8*r^4+8*r^5-7*r^6
def g1 (r : ℚ) := -4-24*r+2*3*r^2+r^2*r*(32+r*(40-42*r))
def g5 (r : ℚ) := 8-2*21*r
def g4 (r δ : ℚ) := 8+r*(40-105*r)+δ*(-7)
def g3 (r δ : ℚ) := 2+4*(r*(8+r*(20-35*r)))+δ*g5 r
def g2 (r δ : ℚ) := -2*6+2*3*r+r^2*(48+r*(80-105*r))+δ*g4 r δ

lemma tower (r δ u : ℚ) :
    g0 (r+u) = g0 r+δ*g2 r δ + (g1 r+δ*g3 r δ)*u +
    (u^2-δ)*(g2 r δ+g3 r δ*u+g4 r δ*u^2+g5 r*u^3+(-7)*u^4) := by
  unfold g0 g1 g2 g3 g4 g5
  ring

lemma common (hr : V r 0) (hd : V δ 2) :
    V (g2 r δ) 0 ∧ V (g3 r δ-2) 2 ∧ V (g3 r δ) 1 ∧ V (g4 r δ) 0 ∧
    V (g5 r) 1 ∧ E (-7) 0 := by
  have h7 : E (-7) 0 := by
    rw [show (-7:ℚ)=1-8 by norm_num]
    exact e1.sub e8.v (by decide)
  have h5 : V (g5 r) 1 :=
    (e8.w (by decide)).sub ((e2.v.mul (show V 21 0 from vn 21)).mul hr)
  have h4 : V (g4 r δ) 0 :=
    ((show V 8 0 from vn 8).add (hr.mul ((show V 40 0 from vn 40).sub
      ((show V 105 0 from vn 105).mul hr)))).add ((hd.mul h7.v).w (by decide))
  have h3 : V (g3 r δ-2) 2 := by
    have hm := (show V 20 0 from vn 20).sub ((show V 35 0 from vn 35).mul hr)
    have hu := (show V 8 0 from vn 8).add (hr.mul hm)
    unfold g3
    rw [add_assoc,add_sub_cancel_left]
    exact (e4.v.mul (hr.mul hu)).add ((hd.mul h5).w (by decide))
  have h3' : V (g3 r δ) 1 := by
    have hx := (h3.w (by decide : (1:ℤ) ≤ 2)).add e2.v
    rwa [sub_add_cancel] at hx
  refine ⟨?_,h3,h3',h4,h5,h7⟩
  have hm := (show V 80 0 from vn 80).sub ((show V 105 0 from vn 105).mul hr)
  have hu := (show V 48 0 from vn 48).add (hr.mul hm)
  have h2 := (show V 2 0 from vn 2)
  exact (((h2.neg.mul (show V 6 0 from vn 6)).add
    ((h2.mul (show V 3 0 from vn 3)).mul hr)).add (hr.sq.mul hu)).add
      ((hd.mul h4).w (by decide))

lemma even_vals (hr : V r 1) (hd : V δ 2) :
    V (g1 r) 2 ∧ V (g2 r δ) 1 ∧ V (g4 r δ) 1 := by
  have hn := hr.w (by decide : (0:ℤ) ≤ 1)
  obtain ⟨_,_,_,h4,_,h7⟩ := common hn hd
  refine ⟨?_,?_,?_⟩
  · have hm := (show V 40 0 from vn 40).sub ((show V 42 0 from vn 42).mul hn)
    have hu := (show V 32 0 from vn 32).add (hn.mul hm)
    have h24 : V 24 1 := by
      rw [show (24:ℚ)=2*12 by norm_num]
      exact e2.v.mul (show V 12 0 from vn 12)
    exact ((e4.neg.v.sub (h24.mul hr)).add (((e2.v.mul (show V 3 0 from vn 3)).mul
      hr.sq).w (by decide))).add (((hr.sq.mul hr).mul hu).w (by decide))
  · have hm := (show V 80 0 from vn 80).sub ((show V 105 0 from vn 105).mul hn)
    have hu := (show V 48 0 from vn 48).add (hn.mul hm)
    exact (((e2.neg.v.mul (show V 6 0 from vn 6)).add
      ((e2.v.mul (show V 3 0 from vn 3)).mul hn)).add ((hr.sq.mul hu).w (by decide))).add
      ((hd.mul h4).w (by decide))
  · exact ((e8.w (by decide)).add (hr.mul ((show V 40 0 from vn 40).sub
      ((show V 105 0 from vn 105).mul hn)))).add ((hd.mul h7.v).w (by decide))

lemma odd_f (hr : E r 0) {j : ℤ} (hj : V (r-1) j) (h1 : 1 ≤ j) (h2 : j ≤ 2) :
    V (g0 r+4) (2*j) := by
  have ht := (show V 6 0 from vn 6).add ((show V 7 0 from vn 7).mul hr.v)
  have hu := (show V 3 0 from vn 3).sub (hr.v.mul ht)
  have hv := (show V 14 0 from vn 14).add (hr.v.mul hu)
  have hw := (show V 13 0 from vn 13).add (hr.v.mul hv)
  rw [show g0 r+4=(r-1)*(8+(r-1)*(13+r*(14+r*(3-r*(6+7*r))))) by unfold g0; ring]
  exact (hj.mul ((e8.w (by omega : j ≤ 3)).add ((hj.mul hw).w (by omega)))).w (by omega)

lemma odd_g1 (hr : E r 0) : V (g1 r-2*(1-r)) 3 := by
  have hn := hr.v
  have ht := (show V 6 0 from vn 6).sub (((show V 42 0 from vn 42).mul hn).mul
    (hn.sq.add e1.v))
  have hu := (show V 4 0 from vn 4).add ((show V 5 0 from vn 5).mul hn)
  have hv := (show V 8 0 from vn 8).neg.add (hn.sq.mul hu)
  rw [show g1 r-2*(1-r)=(r^2-1)*(6-42*r*(r^2+1))+8*r*(-8+r^2*(4+5*r)) by unfold g1; ring]
  exact ((odd_square hr).mul ht).add ((e8.v.mul hn).mul hv)

lemma odd_g2 (hr : E r 0) (hd : V δ 2) : V (g2 r δ-1) 2 := by
  obtain ⟨_,_,_,h4,_,_⟩ := common hr.v hd
  have hh := (show V 105 0 from vn 105).mul (hr.v.sq.add e1.v)
  rw [show g2 r δ-1=2*3*(r-1)-(r^2-1)*(105*(r^2+1))+
      4*(-28+r^2*(12+20*r))+δ*g4 r δ by unfold g2; ring]
  have h28 := (show V 28 0 from vn 28).neg.add (hr.v.sq.mul
    ((show V 12 0 from vn 12).add ((show V 20 0 from vn 20).mul hr.v)))
  exact ((((e2.v.mul (show V 3 0 from vn 3)).mul (odd_sub hr)).sub
    (((odd_square hr).mul hh).w (by decide))).add (e4.v.mul h28)).add (hd.mul h4)

set_option maxHeartbeats 950000 in
lemma local_coeff (hl : l ≠ 0)
    (he : L^2-C d*U r δ*W^2=C (l^2)*F)
    (hL : L=C l*R r A B+U r δ*R r y z)
    (hw : W=C a+C b*(X-C r)+C c*(X-C r)^2) :
    A^2+δ*B^2=g0 r+δ*g2 r δ ∧
    2*A*B=g1 r+δ*g3 r δ ∧
    d*a^2=(l*B)^2-δ*y^2+2*l*A*y-l^2*g2 r δ ∧
    d*(2*a*b)=2*(l*B)*y-δ*(2*y*z)+2*l*A*z-l^2*g3 r δ ∧
    d*(b^2+2*a*c)=y^2+2*(l*B)*z-δ*z^2-l^2*g4 r δ ∧
    d*(2*b*c)=2*y*z-l^2*g5 r ∧
    d*c^2=z^2-l^2*(-7) := by
  have hh (u : ℚ) :
      (l*(A+B*u)+(u^2-δ)*(y+z*u))^2-d*(u^2-δ)*(a+b*u+c*u^2)^2=
      l^2*(g0 r+δ*g2 r δ+(g1 r+δ*g3 r δ)*u+
        (u^2-δ)*(g2 r δ+g3 r δ*u+g4 r δ*u^2+g5 r*u^3+(-7)*u^4)) := by
    rw [← tower]
    rw [hL,hw] at he
    have hh := congrArg (Polynomial.eval (r+u)) he
    simp [R,U,F,add_sub_cancel_left] at hh
    exact hh
  have hz := extract hl hh
  refine ⟨?_,hz⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hl)
  linear_combination hh 0 - δ*hz.2.1

end Level29

namespace Level29
open Polynomial
open Level23 (V E e1 e2 Prim)

variable {r a b c : ℚ} {W : ℚ[X]}

lemma shift0 (hr : V r 0) (hp : Prim W) :
    let a := W.coeff 0+W.coeff 1*r+W.coeff 2*r^2
    let b := W.coeff 1+2*r*W.coeff 2
    let c := W.coeff 2
    V a 0 ∧ V b 0 ∧ V c 0 ∧ (E a 0 ∨ E b 0 ∨ E c 0) := by
  intro a b c
  obtain ⟨ha,hb,hc,he⟩ := hp
  have ht := (e2.v.mul hr).mul hc
  refine ⟨(ha.add (hb.mul hr)).add (hc.mul hr.sq),hb.add (ht.w (by decide)),hc,?_⟩
  rcases hc.next with cc|cc
  · exact .inr (.inr cc)
  rcases hb.next with bb|bb
  · exact .inr (.inl (bb.add ht (by decide)))
  rcases he with aa|bb'|cc'
  · exact .inl ((aa.add (bb.mul hr) (by decide)).add (cc.mul hr.sq) (by decide))
  · have := bb'.bound bb
    omega
  have := cc'.bound cc
  omega

lemma aa0 (hr : V r 1) (hp : Prim W)
    (ha : E (W.coeff 0+W.coeff 1*r+W.coeff 2*r^2) 0) : E (W.coeff 0) 0 := by
  have ht := ha.sub (hp.2.2.1.mul hr.sq) (by decide)
  rw [add_sub_cancel_right] at ht
  have hu := ht.sub (hp.2.1.mul hr) (by decide)
  rwa [add_sub_cancel_right] at hu

lemma shifted_other (hr : V r 1) (hp : Prim W) (hf : Filters W) :
    let a := W.coeff 0+W.coeff 1*r+W.coeff 2*r^2
    let b := W.coeff 1+2*r*W.coeff 2
    let c := W.coeff 2
    let v := -b/(2*c)
    let D := v^2-a/c
    E a 0 → E c 0 → E b 1 ∧ E v 0 ∧ E (r+v) 0 ∧ V D 3 := by
  intro a b c v D ha hc
  obtain ⟨hb,hac⟩ := hf.1 (aa0 hr hp ha) hc
  have he : E b 1 := hb.add ((e2.v.mul hr).mul hc.v) (by decide)
  have hv : E v 0 := he.neg.div (e2.mul hc)
  have hm : V (W.coeff 1*r+c*r^2) 3 := by
    rw [show W.coeff 1*r+c*r^2=r*(W.coeff 1+c*r) by ring]
    rcases hr.next with rr|rr
    · exact rr.v.mul (raise hb (hc.mul rr))
    exact rr.mul (hb.v.add ((hc.v.mul rr).w (by decide)))
  have hh : V (a-c) 3 := by
    rw [show a-c=(W.coeff 0-c)+(W.coeff 1*r+c*r^2) by unfold a c; ring]
    exact hac.add hm
  have hn := hc.ne
  refine ⟨he,hv,hv.addR hr (by decide),?_⟩
  rw [show D=v^2-1-(a-c)/c by unfold D; field_simp; ring]
  exact (odd_square hv).sub (hh.div hc)

def Side (a b c : ℚ) : Prop :=
  (E b 0 → E a 1) ∧ (V a 1 → V b 1 → V a 2 ∧ V b 2 ∧ E c 0)

lemma side (hr : E r 0) (h1 : V (r-1) 2) (hp : Prim W) (hf : Filters W) :
    let a := W.coeff 0+W.coeff 1*r+W.coeff 2*r^2
    let b := W.coeff 1+2*r*W.coeff 2
    let c := W.coeff 2
    Side a b c := by
  intro a b c
  obtain ⟨ha,hb,hc,he⟩ := hp
  have ht := (e2.v.mul hr.v).mul hc
  constructor
  · intro hu
    have hv := hu.sub ht (by decide)
    unfold b at hv
    rw [add_sub_cancel_right] at hv
    have hw := (hf.2.1 hv).add
      ((hb.mul h1).add ((hc.mul (odd_square hr)).w (by decide))) (by decide)
    convert hw using 1
    unfold a
    ring
  intro hav hbv
  have hb' := hbv.sub ht
  unfold b at hb'
  rw [add_sub_cancel_right] at hb'
  have hh : V (W.coeff 0+W.coeff 2) 1 := by
    convert (hav.sub (hb'.mul hr.v)).sub ((hc.mul (odd_square hr)).w (by decide)) using 1
    unfold a
    ring
  have aa : E (W.coeff 0) 0 := by
    rcases he with hf|hf|hf
    · exact hf
    · have := hf.bound hb'
      omega
    have hu := hf.neg.addR hh (by decide)
    rwa [add_neg_cancel_right] at hu
  have cc := aa.neg.addR hh (by decide)
  rw [show W.coeff 0+W.coeff 2+ -W.coeff 0=W.coeff 2 by ring] at cc
  obtain ⟨bb,hac⟩ := hf.1 aa cc
  refine ⟨?_,raise bb ((e2.mul hr).mul cc),cc⟩
  have hw := (hac.w (by decide : (2:ℤ) ≤ 3)).add
    ((raise (bb.mul hr) (e2.mul cc)).add ((hc.mul (odd_square hr)).w (by decide)))
  convert hw using 1
  unfold a
  ring

end Level29

namespace Level29
open Level23 (V E e1 e2 e4 e8 agree)
variable {k : ℤ} {δ d l A B y z a b c p q r s : ℚ}

structure Next (k : ℤ) (δ d l A B y z a b c p q r s : ℚ) : Prop where
  hδ : E δ 3
  hd : E d 0 ∨ E d 1
  hl : E l k
  hA : E A 1
  hB : V B 1
  ha : V a 0
  hb : V b 0
  hc : V c 0
  hp : V (p-1) 2
  hq : E q 1
  hr : V r 0
  hs : V s 1
  prim : E a 0 ∨ E b 0 ∨ E c 0
  side : Side a b c
  eq0 : d*a^2=(l*B)^2-δ*y^2+2*l*A*y-l^2*p
  eq1 : d*(2*a*b)=2*(l*B)*y-δ*(2*y*z)+2*l*A*z-l^2*q
  eq2 : d*(b^2+2*a*c)=y^2+2*(l*B)*z-δ*z^2-l^2*r
  eq3 : d*(2*b*c)=2*y*z-l^2*s
  eq4 : d*c^2=z^2-l^2*(-7)

lemma tunit : E (-7) 0 := by
  rw [show (-7:ℚ)=1-8 by norm_num]
  exact e1.sub e8.v (by decide)

lemma no_sq {x : ℚ} (hx : E (x^2) 1) : False := by
  have := hx.eq
  rw [padicValRat.pow] at this
  omega

variable (H : Next k δ d l A B y z a b c p q r s)
include H

lemma Next.dint : V d 0 := H.hd.elim E.v (fun h => h.w (by decide))

lemma Next.lo : V y (min 0 k) ∧ V z (min 0 k) := by
  have hz : V z (min 0 k) := by
    have hh : V (z^2) (2*min 0 k) := by
      rw [show z^2=d*c^2+l^2*(-7) by linear_combination -H.eq4]
      exact ((H.dint.mul H.hc.sq).w (by omega)).add ((H.hl.sq.mul tunit).w (by omega))
    exact hh.unsq le_rfl
  have hy : V (y^2) (2*min 0 k) := by
    rw [show y^2=d*(b^2+2*a*c)-2*(l*B)*z+δ*z^2+l^2*r by linear_combination -H.eq2]
    have hw := H.hb.sq.add (((e2.v.mul H.ha).mul H.hc).w (by decide))
    exact ((((H.dint.mul hw).w (by omega)).sub
      (((e2.v.mul (H.hl.v.mul H.hB)).mul hz).w (by omega))).add
      ((H.hδ.v.mul hz.sq).w (by omega))).add ((H.hl.sq.v.mul H.hr).w (by omega))
  exact ⟨hy.unsq le_rfl,hz⟩

lemma Next.positive : 1 ≤ k := by
  by_contra! hk
  obtain ⟨hy,hz⟩ := H.lo
  have hp := unit_of_sub (H.hp.w (by decide))
  have hv : V (d*a^2+l^2*p) (2*k+2) := by
    rw [H.eq0,sub_add_cancel]
    exact ((((H.hl.v.mul H.hB).sq.w (by omega)).sub
      ((H.hδ.v.mul hy.sq).w (by omega))).add
      ((((e2.mul H.hl).mul H.hA).v.mul hy).w (by omega)))
  have he := (H.hl.sq.mul hp).neg.addR hv (by omega)
  rw [add_neg_cancel_right] at he
  have he' := he.bound (H.dint.mul H.ha.sq)
  have ha : E a 0 := by
    rcases H.ha.next with ha|ha
    · exact ha
    have := he.bound (H.dint.mul ha.sq)
    omega
  have hw : V (d*(2*a*b)+l^2*q) (2*k+2) := by
    rw [H.eq1,sub_add_cancel]
    exact (((((e2.v.mul (H.hl.v.mul H.hB)).mul hy).w (by omega)).sub
      ((H.hδ.v.mul ((e2.v.mul hy).mul hz)).w (by omega))).add
      ((((e2.mul H.hl).mul H.hA).v.mul hz).w (by omega)))
  have hs := (H.hl.sq.mul H.hq).neg.addR hw (by omega)
  rw [add_neg_cancel_right] at hs
  rcases H.hb.next with hb|hb
  · have := ha.diff (H.side.1 hb)
    omega
  have := hs.bound (H.dint.mul ((e2.v.mul H.ha).mul hb))
  omega

lemma Next.integral : V y 0 ∧ V z 0 := by
  have hh := H.lo
  rwa [min_eq_left (by have := H.positive; omega : (0:ℤ) ≤ k)] at hh

lemma Next.a2 : V (d*a^2) 2 := by
  have hk := H.positive
  have hy := H.integral.1
  rw [H.eq0]
  exact (((((H.hl.v.mul H.hB).sq.w (by omega)).sub ((H.hδ.v.mul hy.sq).w (by omega))).add
    ((((e2.mul H.hl).mul H.hA).v.mul hy).w (by omega))).sub
    ((H.hl.sq.mul (unit_of_sub (H.hp.w (by decide)))).w (by omega)))

lemma Next.unit : E d 0 := by
  have hk := H.positive
  obtain ⟨_,hz⟩ := H.integral
  rcases H.hd with hd|hd
  · exact hd
  exfalso
  rcases H.prim with ha|hb|hc
  · have := (hd.mul ha.sq).bound H.a2
    omega
  · have hh := hd.mul (hb.sq.add ((e2.v.mul H.ha).mul H.hc) (by decide))
    have hv : V (-(2*(l*B)*z)+δ*z^2+l^2*r) 2 :=
      (((((e2.v.mul (H.hl.v.mul H.hB)).mul hz).neg.w (by omega))).add
        ((H.hδ.v.mul hz.sq).w (by decide))).add ((H.hl.sq.v.mul H.hr).w (by omega))
    have he := hh.add hv (by decide)
    rw [show d*(b^2+2*a*c)+(-(2*(l*B)*z)+δ*z^2+l^2*r)=y^2 by linear_combination H.eq2] at he
    exact no_sq he
  have he := (hd.mul hc.sq).add (H.hl.sq.mul tunit).v (by omega)
  rw [H.eq4,sub_add_cancel] at he
  exact no_sq he

lemma Next.a1 : V a 1 := (H.a2.unmul H.unit).unsq (by decide)

lemma Next.two : 2 ≤ k := by
  have hk := H.positive
  by_contra! hk'
  have hl := H.hl.atEq (by omega : k=1)
  obtain ⟨hy,hz⟩ := H.integral
  have he := hl.sq.mul (unit_of_sub (H.hp.w (by decide)))
  have hv : V (d*a^2+l^2*p) 3 := by
    rw [H.eq0,sub_add_cancel]
    exact ((((hl.v.mul H.hB).sq.w (by decide)).sub (H.hδ.v.mul hy.sq)).add
      (((e2.mul hl).mul H.hA).v.mul hy))
  have he' := he.neg.addR hv (by decide)
  rw [add_neg_cancel_right] at he'
  have hb : E b 0 := by
    rcases H.hb.next with hb|hb
    · exact hb
    have := he'.bound (H.dint.mul (H.side.2 H.a1 hb).1.sq)
    omega
  have ha := H.side.1 hb
  have ht : V (d*b^2-y^2) 2 := by
    rw [show d*b^2-y^2=2*(l*B)*z-δ*z^2-l^2*r-d*(2*a*c) by linear_combination H.eq2]
    exact (((((e2.v.mul (hl.v.mul H.hB)).mul hz).w (by decide)).sub
      ((H.hδ.v.mul hz.sq).w (by decide))).sub (hl.sq.v.mul H.hr)).sub
      (H.dint.mul ((e2.v.mul ha.v).mul H.hc))
  have hy' := same_unit (show E (d*b^2) 0 from H.unit.mul hb.sq) (ht.w (by decide))
  have hy0 : E y 0 := by
    rcases hy.next with hy|hy
    · exact hy
    have := hy'.bound hy.sq
    omega
  have dd : V (d-1) 2 := by
    apply div_unit_sub (y := b^2) _ ((odd_square hb).w (by decide))
    have hu := ht.add ((odd_square hy0).w (by decide : (2:ℤ) ≤ 3))
    rwa [sub_add_sub_cancel] at hu
  apply nonsq (y := l) ha dd
  have hm := raise (H.hδ.mul hy0.sq).neg (((e2.mul hl).mul H.hA).mul hy0)
  rw [show d*a^2+l^2=(l*B)^2+(-(δ*y^2)+2*l*A*y)-l^2*(p-1) by linear_combination H.eq0]
  exact (((hl.v.mul H.hB).sq).add hm).sub (hl.sq.v.mul H.hp)

lemma Next.impossible : False := by
  have hl : V l 2 := H.hl.w H.two
  obtain ⟨hy,hz⟩ := H.integral
  have hh : V (a^2) 3 := by
    have hv : V (d*a^2) 3 := by
      rw [H.eq0]
      exact (((((hl.mul H.hB).sq.w (by decide)).sub (H.hδ.v.mul hy.sq)).add
        ((((e2.v.mul hl).mul H.hA.v).mul hy).w (by decide))).sub
        ((hl.sq.mul (unit_of_sub (H.hp.w (by decide))).v).w (by decide)))
    exact hv.unmul H.unit
  have ha2 : V a 2 := vsq hh
  have hb1 : V b 1 := by
    rcases H.hb.next with hb|hb
    · have := (H.side.1 hb).bound ha2
      omega
    exact hb
  obtain ⟨_,hb,cc⟩ := H.side.2 H.a1 hb1
  have ht : V (z^2-d*c^2) 4 := by
    rw [show z^2-d*c^2=l^2*(-7) by linear_combination -H.eq4]
    exact hl.sq.mul tunit.v
  have zz : E z 0 := by
    rcases hz.next with hz|hz
    · exact hz
    have hu := hz.sq.sub (ht.w (by decide : (2:ℤ) ≤ 4))
    rw [sub_sub_cancel] at hu
    have := (H.unit.mul cc.sq).bound hu
    omega
  have dd : V (d-1) 2 := by
    apply div_unit_sub (y := c^2) _ ((odd_square cc).w (by decide))
    have hu := ((odd_square zz).w (by decide : (2:ℤ) ≤ 3)).sub
      (ht.w (by decide : (2:ℤ) ≤ 4))
    rwa [show z^2-1-(z^2-d*c^2)=d*c^2-1 by ring] at hu
  have hy2 : V y 2 := by
    have hv : V (2*y*z) 3 := by
      rw [show 2*y*z=d*(2*b*c)+l^2*s by linear_combination -H.eq3]
      exact (H.dint.mul ((e2.v.mul hb).mul H.hc)).add ((hl.sq.mul H.hs).w (by decide))
    exact (hv.unmulR zz).unmul e2
  have hv : V (d*(2*a*c)+δ*z^2) 4 := by
    rw [show d*(2*a*c)+δ*z^2=y^2+2*(l*B)*z-l^2*r-d*b^2 by linear_combination H.eq2]
    exact ((hy2.sq.add ((e2.v.mul (hl.mul H.hB)).mul hz)).sub (hl.sq.mul H.hr)).sub
      (H.dint.mul hb.sq)
  have hu := (H.hδ.mul zz.sq).neg.addR hv (by decide)
  rw [add_neg_cancel_right] at hu
  have aa : E a 2 := by
    rcases ha2.next with aa|aa
    · exact aa
    have := hu.bound (H.dint.mul ((e2.v.mul aa).mul H.hc))
    omega
  apply nonsq (y := l) aa dd
  rw [show d*a^2+l^2=(l*B)^2-δ*y^2+2*l*A*y-l^2*(p-1) by linear_combination H.eq0]
  exact ((((hl.mul H.hB).sq.sub ((H.hδ.v.mul hy2.sq).w (by decide))).add
    (((e2.v.mul hl).mul H.hA.v).mul hy2)).sub (hl.sq.mul H.hp))

end Level29

namespace Level29
open Polynomial
open Level23 (V E e1 e2 e4 e8 vn vz Prim linear_part quad_shift recenter line_new)
variable {W L : ℚ[X]} {r δ l A B a b c d x y z p q f s T : ℚ} {h : ℤ}

lemma edge (hr : E r 0) (hδ : V δ 3) (hB : V B 1)
    (ha : A^2+δ*B^2=g0 r+δ*g2 r δ) (hb : 2*A*B=g1 r+δ*g3 r δ) :
    V (r-1) 2 ∧ E A 1 ∧ E δ 3 := by
  obtain ⟨hp,_,hq,_,_,_⟩ := common hr.v (hδ.w (by decide))
  have had : V (A^2-g0 r) 3 := by
    rw [show A^2-g0 r=δ*(g2 r δ-B^2) by linear_combination ha]
    exact hδ.mul (hp.sub (hB.sq.w (by decide)))
  have hA : V A 1 := by
    have ht := (had.w (by decide : (2:ℤ) ≤ 3)).add
      (odd_f hr (odd_sub hr) (by decide) (by decide))
    rw [show A^2-g0 r+(g0 r+4)=A^2+4 by ring] at ht
    have hx := ht.sub e4.v
    rw [add_sub_cancel_right] at hx
    exact hx.unsq (by decide)
  have hx : V (g1 r) 3 := by
    rw [show g1 r=2*A*B-δ*g3 r δ by linear_combination -hb]
    exact ((e2.v.mul hA).mul hB).sub ((hδ.mul hq).w (by decide))
  have h1 : V (r-1) 2 := by
    have he := (odd_g1 hr).sub hx
    rw [show g1 r-2*(1-r)-g1 r=2*(r-1) by ring] at he
    exact he.unmul e2
  have hf := odd_f hr h1 (by decide) (by decide)
  have eA : E A 1 := by
    rcases hA.next with eA|eA
    · exact eA
    have he := (had.add (hf.w (by decide : (3:ℤ) ≤ 4))).sub
      (eA.sq.w (by decide : (3:ℤ) ≤ 2*(1+1)))
    rw [show A^2-g0 r+(g0 r+4)-A^2=4 by ring] at he
    have := e4.bound he
    omega
  refine ⟨h1,eA,?_⟩
  rcases hδ.next with he|he
  · exact he
  have hv := ((sq_two eA).w (by decide : (4:ℤ) ≤ 5)).sub hf
  have ht := hv.sub (he.mul (hp.sub (hB.sq.w (by decide))))
  rw [show A^2-4-(g0 r+4)-δ*(g2 r δ-B^2)= -8 by linear_combination ha] at ht
  have := e8.neg.bound ht
  omega

lemma exception (hr : E r 0) (hδ : V δ 3) (hB : V B 1)
    (hd : E d 0 ∨ E d 1) (hl : l ≠ 0)
    (hw : W.natDegree ≤ 2) (hL : L.natDegree ≤ 3) (hprim : Prim W) (hf : Filters W)
    (he : L^2-C d*U r δ*W^2 = C (l^2)*F) (hu : U r δ ∣ L-C l*R r A B) : False := by
  let a := W.coeff 0+W.coeff 1*r+W.coeff 2*r^2
  let b := W.coeff 1+2*r*W.coeff 2
  let c := W.coeff 2
  obtain ⟨ha,hb,hc,hp⟩ := shift0 hr.v hprim
  obtain ⟨y,z,hL'⟩ := linear_part (r := r) (δ := δ) (l := l) (A := A) (B := B) hL hu
  have hw' : W=C a+C b*(X-C r)+C c*(X-C r)^2 := quad_shift hw r
  obtain ⟨h0,h1,e0,e1',e2',e3,e4'⟩ :=
    local_coeff (A := A) (B := B) (y := y) (z := z) hl he hL' hw'
  obtain ⟨hr',hA,hδ'⟩ := edge hr hδ hB h0 h1
  obtain ⟨_,hf3,_,hf4,hf5,_⟩ := common hr.v (hδ.w (by decide))
  have h3 := e2.addR hf3 (by decide)
  rw [sub_add_cancel] at h3
  have hn : Next (padicValRat 2 l) δ d l A B y z a b c (g2 r δ) (g3 r δ) (g4 r δ) (g5 r) :=
    ⟨hδ',hd,⟨hl,rfl⟩,hA,hB,ha,hb,hc,odd_g2 hr (hδ.w (by decide)),h3,hf4,hf5,hp,
      side hr hr' hprim hf,e0,e1',e2',e3,e4'⟩
  exact hn.impossible

lemma shifted_slope (hh : 2 ≤ h) (hc : E c 0) (hδ : E δ (2*h)) (hl : E l h)
    (hz : V z 0) (hx' : V (x-T*a) (2*h-1)) (hy' : V (y-T*b) (2*h-1))
    (hz' : V (z-T*c) (2*h-1)) :
    let v := -b/(2*c)
    let D := v^2-a/c
    E v 0 → V D 3 → V ((x-δ*z+2*v*y+(3*v^2+D)*z)/l) 1 := by
  intro v D hv hD
  have hb : 2*v*c= -b := by have := hc.ne; unfold v; field_simp
  have ha : c*(v^2-D)=a := by have := hc.ne; unfold D; field_simp; ring
  have ht := ((show V 3 0 from vn 3).mul hv.v.sq).add (hD.w (by decide))
  have hu := ((hx'.add (((e2.mul hv).v.mul hy').w (by omega))).add
    ((ht.mul hz').w (by omega))).sub ((hδ.v.mul hz).w (by omega))
  rw [show x-δ*z+2*v*y+(3*v^2+D)*z=(x-T*a)+2*v*(y-T*b)+(3*v^2+D)*(z-T*c)-δ*z by
    linear_combination 2*T*v*hb-T*ha]
  exact (hu.div hl).w (by omega)

def Exit (h : ℤ) (r δ B : ℚ) : Prop :=
  (V r 1 ∧ E δ (2*(h-1)) ∧ E B (-(h-1))) ∨ (E r 0 ∧ V δ 3 ∧ V B 1)

set_option maxHeartbeats 1000000 in
lemma local_step (hr : V r 1) (hδ : E δ (2*h)) (hh : 1 ≤ h)
    (hB : E B (-h)) (hd : E d 0 ∨ E d 1) (hl : l ≠ 0)
    (hw : W.natDegree ≤ 2) (hL : L.natDegree ≤ 3) (hprim : Prim W) (hf : Filters W)
    (he : L^2-C d*U r δ*W^2 = C (l^2)*F) (hu : U r δ ∣ L-C l*R r A B) :
    2 ≤ h ∧ ∃ r' δ' A' B' : ℚ, Exit h r' δ' B' ∧
      W=C (W.coeff 2)*U r' δ' ∧ W ∣ L-C l*R r' A' B' := by
  let a := W.coeff 0+W.coeff 1*r+W.coeff 2*r^2
  let b := W.coeff 1+2*r*W.coeff 2
  let c := W.coeff 2
  obtain ⟨ha,hb,hc,hp⟩ := shift0 (hr.w (by decide)) hprim
  obtain ⟨y,z,hL'⟩ := linear_part (r := r) (δ := δ) (l := l) (A := A) (B := B) hL hu
  have hw' : W=C a+C b*(X-C r)+C c*(X-C r)^2 := quad_shift hw r
  obtain ⟨_,hj,e0,e1',e2',e3,e4'⟩ :=
    local_coeff (A := A) (B := B) (y := y) (z := z) hl he hL' hw'
  obtain ⟨hf1,hf2,hf4⟩ := even_vals hr (hδ.w (by omega : 2 ≤ 2*h))
  obtain ⟨_,_,hf3,_,hf5,hf6⟩ := common (hr.w (by decide)) (hδ.w (by omega : 2 ≤ 2*h))
  have hA : V A (h+1) := by
    have ht : V (2*A*B) 2 := by rw [hj]; exact hf1.add ((hδ.v.mul hf3).w (by omega))
    exact ((ht.unmulR hB).unmul e2).w (by omega)
  let i := padicValRat 2 l-h
  have hl' : E l (i+h) := ⟨hl,by unfold i; omega⟩
  have hf' := shifted_other hr hprim hf
  have hloc : Local h i δ d l A (l*B) y z a b c (g2 r δ) (g3 r δ) (g4 r δ) (g5 r) (-7) :=
    ⟨hh,hδ,hd,hl',hA,(hl'.mul hB).atEq (by omega),ha,hb,hc,hf2,hf3,hf4,hf5,hf6,
      hp,fun aa cc => (hf' aa cc).1.v,e0,e1',e2',e3,e4'⟩
  by_cases aa : E a 0
  · obtain ⟨T,ht,hk,hx',hy',hz'⟩ := hloc.scale
    obtain ⟨hh',hi,ec⟩ := hloc.other aa ht hk hx' hy' hz'
    obtain ⟨_,ev,hv,hD⟩ := hf' aa ec
    have hBn := shifted_slope hh' ec hδ (hl'.atEq (by omega : i+h=h))
      hloc.nonneg.2.2 hx' hy' hz' ev hD
    have hw2 := recenter ec.ne hw'
    obtain ⟨A',hdiv⟩ := line_new ec.ne hl hL' hw2
    exact ⟨hh',_,_,A',_,.inr ⟨hv,hD,hBn⟩,hw2,hdiv⟩
  obtain ⟨hh',ec,hv,hD,hB'⟩ := hloc.step aa
  have hw2 := recenter ec.ne hw'
  obtain ⟨A',hdiv⟩ := line_new ec.ne hl hL' hw2
  exact ⟨hh',_,_,A',_,.inl ⟨hr.add hv,hD,hB'⟩,hw2,hdiv⟩

end Level29

namespace Level29
open Polynomial
open Level23 (V E e1 e2 e4 e8 vn vz Prim init_data ysign)
variable {x y z r δ A B d : ℚ} {S W : ℚ[X]}

lemma yunit (hx : V x 1) (hy : y^2=F.eval x) : E y 0 := by
  have hu := hx.w (by decide : (0:ℤ) ≤ 1)
  have h5 := (show V 8 0 from vn 8).sub ((show V 7 0 from vn 7).mul hu)
  have h4 := (show V 8 0 from vn 8).add (hu.mul h5)
  have h3 := (show V 2 0 from vn 2).add (hu.mul h4)
  have h2 := (show V 12 0 from vn 12).neg.add (hu.mul h3)
  have h1 := (show V 4 0 from vn 4).neg.add (hu.mul h2)
  have he : E (y^2) 0 := by
    rw [hy]
    simp only [F,eval_add,eval_sub,eval_one,eval_pow,eval_mul,eval_X,eval_ofNat]
    convert e1.add (hx.mul h1) (by decide) using 1
    ring
  have hh := he.eq
  rw [padicValRat.pow] at hh
  exact ⟨by intro h; exact he.ne (by rw [h]; norm_num),by omega⟩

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
    (hf : Filters (X*(X-C x))) :
    ∃ (h : ℤ) (r δ A B : ℚ), 1 ≤ h ∧ V r 1 ∧ E δ (2*h) ∧ E B (-h) ∧
      U r δ=X*(X-C x) ∧ U r δ ∣ (R r A B)^2-F := by
  obtain ⟨hw,hp,h0,h1⟩ := init_data x hv
  have h2 := hf.2.2 (by rw [h0]; exact vz _) (by rw [h1]; exact hv.neg)
    (by rw [show X*(X-C x)=X^2-C x*X by ring]; simpa [coeff_X_pow] using e1)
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

end Level29

namespace Level29
open Polynomial
open Level23 (V E e1 e2 e4 e8 vn vz Prim init_data ysign)

variable {W L : ℚ[X]} {r δ d t : ℚ}

lemma usext : (U r δ).natDegree = 2 := by
  unfold U
  rw [natDegree_sub_C,natDegree_pow,natDegree_X_sub_C,mul_one]

lemma lead6 : F.coeff 6 = -7 := by
  have he : F = C 1-C 4*X-C 12*X^2+C 2*X^3+C 8*X^4+C 8*X^5-C 7*X^6 := by
    unfold F
    simp only [map_one,map_ofNat]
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

lemma other_ne {A B : ℚ} (hr : E r 0) (hδ : V δ 3) (hB : V B 1)
    (hu : U r δ ∣ (R r A B)^2-F) : δ ≠ 0 := by
  rintro rfl
  obtain ⟨T,hT⟩ := hu
  have hh := congrArg (Polynomial.eval r) hT
  have hd := congrArg (Polynomial.eval r) (congrArg Polynomial.derivative hT)
  simp [R,U,F] at hh
  simp [R,U,F,derivative_pow] at hd
  have ha : A^2+0*B^2=g0 r+0*g2 r 0 := by
    unfold g0
    linear_combination hh
  have hb : 2*A*B=g1 r+0*g3 r 0 := by
    unfold g1
    linear_combination hd
  exact (edge hr hδ hB ha hb).2.2.ne rfl

theorem no_point (x y : ℚ) (hx : x ≠ 0) (hv : V x 1) (hy : y^2=F.eval x)
    (hglobal : ∀ W V : ℚ[X], W.natDegree = 2 → W ∣ F-V^2 →
      ∃ (d : ℚ) (s : ℚ[X]), (E d 0 ∨ E d 1) ∧ F ∣ s^2-C d*W)
    (hfilters : ∀ W V : ℚ[X], W.natDegree = 2 → Prim W → W ∣ F-V^2 → Filters W)
    (hhalf : ∀ (r δ A B d : ℚ) (s : ℚ[X]), δ ≠ 0 → (E d 0 ∨ E d 1) → F ∣ s^2-C d*U r δ →
      U r δ ∣ (R r A B)^2-F → ∃ d' : ℚ, (E d' 0 ∨ E d' 1) ∧
      ∃ (l w : ℚ[X]) (t : ℚ), l.natDegree ≤ 3 ∧
        w.natDegree ≤ 2 ∧ Prim w ∧ t ≠ 0 ∧ l^2-C d'*U r δ*w^2 = C (t^2)*F ∧
        U r δ ∣ l-C t*R r A B) : False := by
  classical
  let P (n : ℕ) := ∃ (h : ℤ) (r δ A B : ℚ), h.toNat=n ∧ 1 ≤ h ∧
    V r 1 ∧ E δ (2*h) ∧ E B (-h) ∧ U r δ ∣ (R r A B)^2-F
  have flip {W P : ℚ[X]} (h : W ∣ P^2-F) : W ∣ F-P^2 := by
    rw [← neg_sub]
    exact dvd_neg.mpr h
  have half (r δ A B : ℚ) (hδ : δ ≠ 0) (hU : U r δ ∣ (R r A B)^2-F) :
      ∃ (d : ℚ) (l w : ℚ[X]) (t : ℚ), (E d 0 ∨ E d 1) ∧ l.natDegree ≤ 3 ∧
        w.natDegree ≤ 2 ∧ Prim w ∧ t ≠ 0 ∧ l^2-C d*U r δ*w^2 = C (t^2)*F ∧
        U r δ ∣ l-C t*R r A B ∧ Filters w := by
    obtain ⟨d,s,hd,hs⟩ := hglobal _ _ usext (flip hU)
    obtain ⟨d',hd',l,w,t,hl,hw,hp,ht,he,hu⟩ := hhalf r δ A B d s hδ hd hs hU
    exact ⟨d',l,w,t,hd',hl,hw,hp,ht,he,hu,hfilters _ _ (exact_two hl hw ht he) hp (mod_half ht he)⟩
  have hex : ∃ n : ℕ, P n := by
    obtain ⟨z,hz,_⟩ := ysign (yunit hv hy)
    have hh := init_div (r := 0) hx (hz.trans hy) (div_mul_cancel₀ (z-1) hx)
    have hdeg : (X*(X-C x)).natDegree=2 := by
      rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero _),natDegree_X,natDegree_X_sub_C]
    have hf := hfilters _ _ hdeg (init_data x hv).2.1 (flip hh)
    obtain ⟨h,r,δ,A,B,hh,hr,hδ,hB,_,hU⟩ := initial_step hx hv hy hf
    exact ⟨_,h,r,δ,A,B,rfl,hh,hr,hδ,hB,hU⟩
  obtain ⟨h,r,δ,A,B,hn,hh,hr,hδ,hB,hU⟩ := Nat.find_spec hex
  obtain ⟨d,l,w,t,hd,hl,hw,hp,ht,he,hu,hf⟩ := half r δ A B hδ.ne hU
  obtain ⟨hh',r',δ',A',B',hexit,hw',hu'⟩ :=
    local_step hr hδ hh hB hd ht hw hl hp hf he hu
  have hdvd : U r' δ' ∣ w := by rw [hw']; exact dvd_mul_left _ _
  have hn' := hdvd.trans (mod_next ht (mod_half ht he) hu')
  rcases hexit with ⟨hr',hδ',hB'⟩|⟨hr',hδ',hB'⟩
  · have hm := Nat.find_min' hex (m := (h-1).toNat)
      ⟨h-1,r',δ',A',B',rfl,by omega,hr',hδ',hB',hn'⟩
    omega
  obtain ⟨d',l',w',t',hd',hl',hw',hp',ht',he',hu',hf'⟩ :=
    half r' δ' A' B' (other_ne hr' hδ' hB' hn') hn'
  exact exception hr' hδ' hB' hd' ht' hw' hl' hp' hf' he' hu'

end Level29

import Conjectures.Oeis.A256544Problem.Walk

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Grid
variable {p g t i j r u d : ℕ} {h k : Trio} {Z W : Tile}

theorem trio_ext (h₀ : h.a=k.a) (h₁ : h.b=k.b) (h₂ : h.c=k.c) : h=k := by
  cases h;cases k;congr

theorem Vec.ext {v w : Vec} (ha : v.a=w.a) (hb : v.b=w.b) (hc : v.c=w.c)
    (hx : v.x=w.x) (hy : v.y=w.y) (hz : v.z=w.z) : v=w := by
  cases v;cases w;congr

theorem Trio.flip_twice (x : Trio) (hg : g<4) (ht : t<4) :
    (x.flip g).flip t=x.flip (Nat.xor g t) := by
  interval_cases g <;> interval_cases t <;> simp [flip]

theorem Trio.perm_flip (x : Trio) (hp : p<6) (ht : t<4) :
    (x.flip t).perm p=(x.perm p).flip (permAxis p t) := by
  interval_cases p <;> interval_cases t <;> rfl

theorem orient_lt (hp : p<6) (hg : g<4) (ht : t<4) : orient p g t<4 := by
  have h : ∀ x : Fin 6, ∀ y z : Fin 4, orient x.val y.val z.val<4 := by decide +kernel
  exact h ⟨_,hp⟩ ⟨_,hg⟩ ⟨_,ht⟩

theorem Trio.stage_flip (x : Trio) (hp : p<6) (hg : g<4) (ht : t<4) :
    (x.stage p g).flip (orient p g t)=(x.flip t).perm p := by
  rw [stage,flip_twice _ hg (orient_lt hp hg ht),perm_flip _ hp ht]
  have h : ∀ x : Fin 6, ∀ y z : Fin 4,
      Nat.xor y.val (orient x.val y.val z.val)=permAxis x.val z.val := by decide +kernel
  rw [h ⟨_,hp⟩ ⟨_,hg⟩ ⟨_,ht⟩]

theorem leg_perm (a b h : Trio) (s : ℤ) (hp : p<6) :
    factors s (Vec.two (a.perm p) (b.perm p)) (h.perm p)=
    (factors s (Vec.two a b) h).perm p := by interval_cases p <;> rfl

theorem Trio.prod_perm (x : Trio) (hp : p<6) : (x.perm p).prod=x.prod := by
  interval_cases p <;> simp only [prod,perm] <;> ring

theorem stage_key3 (x : Trio) (e : Arrow) (hp : p<6) (hg : g<4) (ht : e.t<4) :
    key3 (x.stage p g) (e.stage p g)=key3 x e := by
  change (factors e.s (Vec.two (e.D.diag.perm p)
    ((e.D.off.stage p g).flip (orient p g e.t)))
    ((x.stage p g).flip (orient p g e.t))).prod=_
  rw [Trio.stage_flip _ hp hg ht,Trio.stage_flip _ hp hg ht,leg_perm _ _ _ _ hp,
    Trio.prod_perm _ hp]
  rfl

def Trio.md (x : Trio) : Trio := ⟨x.a % 3,x.b % 3,x.c % 3⟩
theorem Trio.flip_md (x : Trio) (ht : t<4) : ((x.md).flip t).md=(x.flip t).md := by
  interval_cases t <;> simp only [md,flip,Trio.mk.injEq] <;> omega

theorem Trio.md_flip_eq (e : h.md=k.md) (ht : t<4) :
    (h.flip t).md=(k.flip t).md := by
  rw [←flip_md _ ht,e,flip_md _ ht]

theorem factors_md (v : Vec) (s : ℤ) (x : Trio) :
    factors s v x.md=factors s v x := by simp only [factors,Trio.md,leg3,Int.emod_emod]

theorem Arrow.triple_eq (a : Arrow) (e : h.md=k.md) (ht : a.t<4) :
    a.triple h=a.triple k := by
  unfold triple
  rw [←factors_md _ _ (h.flip _),Trio.md_flip_eq e ht,factors_md]

theorem Arrow.back_eq (a : Arrow) (e : h.md=k.md) (ht : a.t<4) :
    a.backTriple h=a.backTriple k := by
  have hm (s d u v : ℤ) (he : u % 3=v % 3) :
      s*(u-d) % 3=s*(v-d) % 3 := by
    rw [Int.mul_emod,Int.mul_emod s (v-d),show (u-d) % 3=(v-d) % 3 by omega]
  have h' := Trio.md_flip_eq e ht
  simp only [Trio.md,Trio.mk.injEq] at h'
  simp only [backTriple,backMod,hm _ _ _ _ h'.1,hm _ _ _ _ h'.2.1,hm _ _ _ _ h'.2.2]

def Distinct (Z : Tile) := Z.u.t≠Z.v.t

theorem transport_inv (i : ℕ) : transport (transport i)=i := by
  by_cases h : i<4
  · interval_cases i <;> rfl
  have h' : i=i-4+4 := by omega
  rw [h'];rfl

theorem Distinct.order_swap (h : Distinct Z) :
    Z.swap.order true=Z.order true := by
  have hh : transport Z.u.t≠transport Z.v.t := by
    intro e
    have := congrArg transport e
    rw [transport_inv,transport_inv] at this
    exact h this
  simp only [Tile.order,Tile.swap,preAxis,ite_true,Nat.ble_eq]
  split_ifs <;> first | rfl | omega

theorem stage_awarded (hz : Z.u.t<4) (hw : Z.v.t<4)
    (he : h.md=k.md) (ha : awarded h Z=true) : awarded k Z=true := by
  simp only [awarded,score,rival,Z.u.triple_eq he hz,Z.v.triple_eq he hw,
    Z.u.back_eq he hz,Z.v.back_eq he hw] at ha
  exact ha

theorem swap_awarded (ha : awarded h Z=true) : awarded h Z.swap=true := by
  simp only [awarded,decide_eq_true_eq] at ha ⊢
  simp only [Tile.swap]
  obtain ⟨hw,he,hu,hv⟩ := ha
  rw [←he]
  exact ⟨hw,rfl,hv,hu⟩

end Triad.Grid

namespace Triad.Grid

def census (d : ℕ → ℤ) := d 0+d 1+d 2

structure Complete (d : ℕ → ℤ) : Prop where
  total : ∀ i<6, d (i/2)+d (i+3)+d (i+9)=census d

def shifts (d : ℕ → ℤ) : Trio :=
  ⟨d 3-d 4,d 5-d 6,d 7-d 8⟩

def matrix (d : ℕ → ℤ) : Vec :=
  let h := shifts d
  ⟨12*d 0,12*d 1,12*d 2,25*h.a,25*h.b,25*h.c⟩

def offsets (d : ℕ → ℤ) : Trio :=
  ⟨18*d 1+32*d 2-25*(d 3+d 4),
   18*d 2+32*d 0-25*(d 5+d 6),
   18*d 0+32*d 1-25*(d 7+d 8)⟩

def pieces (M : ℤ) (X : Vec) (i : ℕ) := obs X i/M

def remainder (M : ℤ) (X : Vec) (d : ℕ → ℤ) :=
  (X.sc 300).sub ((matrix d).sc M)

def band (M : ℤ) (X : Vec) (d : ℕ → ℤ) :=
  300*(25*(X.a+X.b+X.c)-M*census d)

structure Inside (M : ℤ) (X : Vec) : Prop extends Complete (pieces M X) where
  bottom : 114*M ≤ band M X (pieces M X)
  top : band M X (pieces M X) ≤ 186*M

variable {X E : Vec} {M : ℤ} {c : Trio} {d : ℕ → ℤ} {i a : ℕ}

theorem obs_sum (v : Vec) (hi : i<6) :
    obs v (i/2)+obs v (i+3)+obs v (i+9)=obs v 15 := by
  interval_cases i <;> norm_num [obs,coeff,Vec.dot] <;> ring

theorem obs_sum_diag (v : Vec) : obs v 0+obs v 1+obs v 2=obs v 15 := by
  norm_num [obs,coeff,Vec.dot]

theorem obs_tr (v : Vec) : obs v 15=25*(v.a+v.b+v.c) := by
  norm_num [obs,coeff,Vec.dot];ring

theorem obs_sc (v : Vec) (k : ℤ) (i : ℕ) : obs (v.sc k) i=k*obs v i := by
  unfold obs Vec.sc Vec.dot;ring

theorem obs_sub (v w : Vec) (i : ℕ) : obs (v.sub w) i=obs v i-obs w i := by
  unfold obs Vec.sub Vec.dot;ring

theorem trace_matrix (d : ℕ → ℤ) : obs (matrix d) 15=300*census d := by
  rw [obs_tr];simp only [matrix,census];ring

theorem trace_remainder (M : ℤ) (X : Vec) (d : ℕ → ℤ) :
    obs (remainder M X d) 15=band M X d := by
  rw [remainder,obs_sub,obs_sc,obs_sc,trace_matrix,obs_tr,band];ring

theorem Complete.marked (h : Complete d) (hi : i<15) :
    obs (matrix d) i=300*d i+payCost (offsets d) i := by
  by_cases ha : i<9
  · interval_cases i <;> norm_num [obs,coeff,matrix,Vec.dot,shifts,payCost,Trio.nth,offsets] <;> ring
  have hu := h.total (i-9) (by omega)
  rw [show i-9+9=i by omega] at hu
  interval_cases i <;>
    norm_num [obs,coeff,matrix,Vec.dot,shifts,payCost,Trio.nth,offsets,census] at hu ⊢ <;> linarith

theorem Inside.room (h : Inside M X) (hm : 0<M) :
    Room M (remainder M X (pieces M X)) (offsets (pieces M X)) := by
  intro i hi
  by_cases hu : i<15
  · rw [remainder,obs_sub,obs_sc,obs_sc,h.marked hu]
    have ha : 0 ≤ obs X i-M*pieces M X i := by
      rw [pieces,←Int.emod_def];exact Int.emod_nonneg _ hm.ne'
    linarith
  rcases (show i=15 ∨ i=16 by omega) with rfl|rfl
  · rw [trace_remainder];norm_num [payCost];linarith [h.bottom]
  have ho (v : Vec) : obs v 16= -obs v 15 := by norm_num [obs,coeff,Vec.dot];ring
  rw [ho,trace_remainder];norm_num [payCost];linarith [h.top]

theorem Room.inCell (h : Room M E (rootTrio a)) : InCell a E M := by
  intro i hi
  have he : payCost (rootTrio a) i=rootCost a i := by
    interval_cases i <;> rfl
  rw [←he];exact h i hi

theorem shift_parity (d : ℕ → ℤ) :
    (shifts d).a % 2=(offsets d).a % 2 ∧ (shifts d).b % 2=(offsets d).b % 2 ∧
    (shifts d).c % 2=(offsets d).c % 2 := by simp only [shifts,offsets];omega

theorem offsets_sum (d : ℕ → ℤ) :
    ((offsets d).a+(offsets d).b+(offsets d).c) % 25=0 := by simp only [offsets];omega

theorem Room.box (h : Room M E c) (hm : 0<M) :
    0≤E.a ∧ 0≤E.b ∧ 0≤E.c ∧ 25*(E.a+E.b+E.c)≤186*M ∧
      -16*M≤E.x ∧ E.x≤16*M ∧ -16*M≤E.y ∧ E.y≤16*M ∧ -16*M≤E.z ∧ E.z≤16*M ∧
      -19*M-M<c.a*M ∧ c.a*M<19*M+M ∧ -19*M-M<c.b*M ∧ c.b*M<19*M+M ∧
      -19*M-M<c.c*M ∧ c.c*M<19*M+M := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  have h11 := h 11 (by decide)
  have h12 := h 12 (by decide)
  have h13 := h 13 (by decide)
  have h14 := h 14 (by decide)
  have h16 := h 16 (by decide)
  norm_num [obs,coeff,Vec.dot,payCost,Trio.nth,mul_assoc] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h16
  omega

theorem Room.small (h : Room M E c) (hm : 0<M) :
    |c.a|≤19 ∧ |c.b|≤19 ∧ |c.c|≤19 := by
  have ⟨_,_,_,_,_,_,_,_,_,_,ha,hb,hc,hd,he,hf⟩ := h.box hm
  have cut (x : ℤ) (h : -19*M-M<x*M) (h' : x*M<19*M+M) : |x|≤19 := by
    have := lt_of_mul_lt_mul_right (show -20*M<x*M by linarith) hm.le
    have := lt_of_mul_lt_mul_right (show x*M<20*M by linarith) hm.le
    rw [abs_le];omega
  exact ⟨cut _ ha hb,cut _ hc hd,cut _ he hf⟩

end Triad.Grid

namespace Triad.Grid

def Trio.dot (u v : Trio) := u.a*v.a+u.b*v.b+u.c*v.c

def delta : ℕ → Trio
  | 3 | 4 => ⟨6,0,0⟩
  | 5 | 6 => ⟨0,6,0⟩
  | 7 | 8 => ⟨0,0,6⟩
  | 9 | 10 => ⟨-6,0,0⟩
  | 11 | 12 => ⟨0,-6,0⟩
  | 13 | 14 => ⟨0,0,-6⟩
  | _ => ⟨0,0,0⟩

variable {p g j i t : ℕ} {M : ℤ} {X Y : Vec} {c : Trio} {u : ℕ → ℤ}

theorem Trio.dot_perm (x y : Trio) (hp : p<6) :
    (x.perm p).dot (y.perm p)=x.dot y := by
  interval_cases p <;> simp only [perm,dot] <;> ring

theorem Trio.dot_flip (x y : Trio) (hg : g<4) :
    (x.flip g).dot (y.flip g)=x.dot y := by
  interval_cases g <;> simp [flip,dot]

theorem Trio.dot_turn (x y : Trio) (hp : p<6) :
    (x.turn p).dot (y.turn p)=x.dot y := by
  rw [←dot_perm x y hp]
  unfold turn
  split
  · rfl
  simp [dot]

theorem Vec.dot_parts (x y : Vec) :
    x.dot y=x.diag.dot y.diag+x.off.dot y.off := by
  simp only [Vec.dot,diag,off,Trio.dot];ring

theorem Vec.dot_stage (x y : Vec) (hp : p<6) (hg : g<4) :
    (x.stage p g).dot (y.stage p g)=x.dot y := by
  rw [dot_parts,dot_parts x y]
  change (x.diag.perm p).dot (y.diag.perm p)+
    ((x.off.perm p).flip g).dot ((y.off.perm p).flip g)=_
  rw [Trio.dot_flip _ _ hg,Trio.dot_perm _ _ hp,Trio.dot_perm _ _ hp]

theorem pay_dot (x : Trio) (hi : i<15) : payCost x i=(delta i).dot x := by
  interval_cases i <;> norm_num [payCost,delta,Trio.dot,Trio.nth]

set_option maxHeartbeats 1800000 in
private theorem move_rule : ∀ r : Fin 6, ∀ s : Fin 4, ∀ l : Fin 15, ∃ m : Fin 15,
    (coeff m.val).stage r.val s.val=coeff l.val ∧
    (delta m.val).turn r.val=delta l.val := by decide +kernel

theorem move_form (hp : p<6) (hg : g<4) (hi : i<15) :
    ∃ j<15, (∀ v : Vec, obs (v.stage p g) i=obs v j) ∧
      (∀ a : Trio, payCost (a.turn p) i=payCost a j) := by
  obtain ⟨m,hm,hd⟩ := move_rule ⟨_,hp⟩ ⟨_,hg⟩ ⟨_,hi⟩
  refine ⟨m.val,m.isLt,?_,?_⟩
  · intro v
    change (coeff m.val).stage p g=coeff i at hm
    rw [obs,←hm,Vec.dot_stage _ _ hp hg,obs]
  intro a
  change (delta m.val).turn p=delta i at hd
  rw [pay_dot _ hi,←hd,Trio.dot_turn _ _ hp,pay_dot _ m.isLt]

theorem identify (h : ∀ i<15, obs Y i=300*u i+payCost c i) :
    Y=matrix u ∧ c=offsets u := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  norm_num [obs,coeff,Vec.dot,payCost,Trio.nth] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨Vec.ext (by simp only [matrix];omega) (by simp only [matrix];omega)
    (by simp only [matrix];omega) (by simp only [matrix,shifts];omega)
    (by simp only [matrix,shifts];omega) (by simp only [matrix,shifts];omega),
    trio_ext (by simp only [offsets];omega) (by simp only [offsets];omega)
      (by simp only [offsets];omega)⟩

theorem Complete.move (h : Complete (pieces M X)) (hp : p<6) (hg : g<4) :
    matrix (pieces M (X.stage p g))=(matrix (pieces M X)).stage p g ∧
    offsets (pieces M (X.stage p g))=(offsets (pieces M X)).turn p := by
  simp only [eq_comm (a:=matrix (pieces M _)),eq_comm (a:=offsets (pieces M _))]
  apply identify
  intro i hi
  obtain ⟨j,hj,ho,hd⟩ := move_form hp hg hi
  rw [ho,h.marked hj,hd]
  simp only [pieces,ho]

def Trio.scale (x : Trio) (a : ℤ) : Trio := ⟨a*x.a,a*x.b,a*x.c⟩

theorem Trio.scale_stage (x : Trio) (a : ℤ) (hp : p<6) (hg : g<4) :
    (x.scale a).stage p g=(x.stage p g).scale a := by
  have perm_sc : (x.scale a).perm p=(x.perm p).scale a := by interval_cases p <;> rfl
  rw [stage,stage,perm_sc]
  interval_cases g <;> simp [scale,flip]

theorem Complete.move_shifts (h : Complete (pieces M X)) (hp : p<6) (hg : g<4) :
    shifts (pieces M (X.stage p g))=(shifts (pieces M X)).stage p g := by
  have he := congrArg Vec.off (h.move hp hg).1
  change (shifts _).scale 25=((shifts (pieces M X)).scale 25).stage p g at he
  rw [Trio.scale_stage _ _ hp hg] at he
  simp only [Trio.scale,Trio.mk.injEq] at he
  apply trio_ext <;> omega

theorem stage_zero (x : Vec) : x.stage 0 0=x := by rfl

theorem mirror_stage (x : Vec) (ht : t<4) : x.mirror t=x.stage 0 t := by
  interval_cases t <;> norm_num [Vec.mirror,Vec.stage,Vec.diag,Vec.off,Trio.stage,Trio.perm,Trio.flip,Vec.two]

end Triad.Grid

end A256544ProblemProof

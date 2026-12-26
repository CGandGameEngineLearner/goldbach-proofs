import Conjectures.Oeis.A256544Problem.Trip
import Conjectures.Oeis.A256544Problem.Forbid

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Grid

variable {M n L : ℤ} {v w z v' w' z' : V} {i p t u g : ℕ} {d f : ℕ → ℤ}
variable {X Y : Tile} {K : Vec} {c c' : Trio} {a a' : Arrow}

structure Together (K : Vec) (c c' : Trio) (a a' : Arrow) : Prop where
  t : transport a'.t=a.t
  s : a.s=a'.s
  u : (uv false c.a a a.t).1-(uv true c'.a a' a.t).1=3*K.y
  v : (uv false c.a a a.t).2-(uv true c'.a a' a.t).2=3*K.z
  d : diff25 a.t a.dst=diff25 a.t a'.dst

structure Coupled (K : Vec) (X Y : Tile) : Prop where
  base : Calibrated K X.c Y.c
  fst : Together K X.c Y.c X.u Y.u
  snd : Together K X.c Y.c X.v Y.v

theorem Coupled.swap (h : Coupled K X Y) : Coupled K X.swap Y.swap :=
  ⟨h.base,h.snd,h.fst⟩

theorem Coupled.order (h : Coupled K X Y) : Coupled K (X.order false) (Y.order true) := by
  simp only [Tile.order,preAxis,ite_true,Bool.false_eq_true,ite_false,h.fst.t,h.snd.t]
  split
  · exact h
  exact h.swap

theorem Coupled.key (h : Coupled K X Y) : X.key false=Y.key true := by
  have hu := h.fst.u
  have hv := h.fst.v
  have hu' := h.snd.u
  have hv' := h.snd.v
  have hy := h.base.y
  have hz := h.base.z
  have h₁ : (uv false X.c.a X.u X.u.t).1 % 375=(uv true Y.c.a Y.u X.u.t).1 % 375 := by omega
  have h₂ : (uv false X.c.a X.u X.u.t).2 % 375=(uv true Y.c.a Y.u X.u.t).2 % 375 := by omega
  have h₃ : (uv false X.c.a X.v X.v.t).1-(uv false X.c.a X.u X.u.t).1=
      (uv true Y.c.a Y.v X.v.t).1-(uv true Y.c.a Y.u X.u.t).1 := by omega
  have h₄ : (uv false X.c.a X.v X.v.t).2-(uv false X.c.a X.u X.u.t).2=
      (uv true Y.c.a Y.v X.v.t).2-(uv true Y.c.a Y.u X.u.t).2 := by omega
  simp only [Tile.key,force_eq,preAxis,ite_true,Bool.false_eq_true,ite_false,h.fst.t,h.snd.t,
    h₁,h₂,h₃,h₄,h.fst.d,h.snd.d,h.fst.s,h.snd.s]

theorem Coupled.joint (h : Coupled K X Y) : joint X Y=K.sc 3 := by
  apply Vec.ext <;> simp only [Grid.joint,Vec.sc,h.fst.t,h.fst.u,h.fst.v,
    h.base.a,h.base.b,h.base.c₀,h.base.x] <;> ring

theorem House.together (H : House M n L) (hv : v.mass=L) (h : Jump v v')
    (hd : Next v t w) (he : Next v' (transport t) w') (hr : Route t w w') :
    Together (change5 (lattice M n v) (lattice M n v')) (gaps M n v) (gaps M n v')
      (ray M n v t w) (ray M n v' (transport t) w') := by
  have hw := hd.mass.trans hv
  have hw' := he.mass.trans (h.mass.trans hv)
  have es : factor M n v w=factor M n v' w' := by
    rw [factor,factor,H.jump_side hv h,H.route_side hw hd.1 hr]
  have hu := uv_match hd.1 (factor_sign M n v w) (H.calibrated hv h)
    (H.road hw hw' hd.1 hr) (gaps M n w')
  simp only [ray,←es]
  exact ⟨transport_inv _,rfl,hu.1,hu.2,H.diff25_road hw hw' hd.1 hr⟩

theorem House.two (H : House M n L) (hv : v.mass=L) (h : Jump v v')
    (hd : Next v t w) (he : Next v u z) (ha : t≠u) :
    ∃ y Y, Present M n L y Y ∧ Flight M ((chart M n v t w u z).order false) Y := by
  obtain ⟨w',hd',h₁⟩ := cross h hd
  obtain ⟨z',he',h₂⟩ := cross h he
  have hv' := h.mass.trans hv
  have hh : Coupled (change5 (lattice M n v) (lattice M n v')) (chart M n v t w u z)
      (chart M n v' (transport t) w' (transport u) z') :=
    ⟨H.calibrated hv h,H.together hv h hd hd' h₁,H.together hv h he he' h₂⟩
  refine ⟨_,_,present_chart M n hv' hd' he' (transport_ne ha),hh.order.key,
    _,_,(H.permitted hv hd he).order false,(H.permitted hv' hd' he').order true,?_⟩
  rw [Lay,hh.order.joint]
  exact H.lay hv h

theorem House.flight (H : House M n L) (x : Trio) (T : Tile) (h : Present M n L x T)
    (a : ℕ) : ∃ i<6, i≠a ∧ ∃ y Y, Present M n L y Y ∧ Flight M (towards T i) Y := by
  obtain ⟨v,w,z,t,u,hv,hd,he,ht,_,rfl⟩ := h
  obtain ⟨i,hi,ha,v',h'⟩ := H.jump hv a
  have ⟨hp,hg⟩ := first_lt hi
  refine ⟨i,hi,ha,?_⟩
  rw [towards,←H.chart_stage hv hd he hp hg]
  exact H.two ((face_mass v hi).trans hv) h' (hd.stage hp hg) (he.stage hp hg)
    (orient_ne hp hg hd.1 he.1 ht)

theorem House.network {db : ℕ} (H : House M n L) (C : Catalogue db) :
    Network M (Present M n L) :=
  ⟨H.pos,fun _ _ h => h.bounds,H.present C,H.back,H.flight⟩

end Triad.Grid

namespace Triad.Grid

variable {M n L : ℤ} {v w z : V} {i t u db : ℕ} {x y : Pay} {d : ℕ → ℤ}

def Value (M n : ℤ) (v : V) (t : ℕ) (w : V) := score (tips M n v) (ray M n v t w)

def Chosen (M n L : ℤ) (F : V → Pay) :=
  ∀ v, v.mass=L → ∀ t w, Next v t w → F v=Value M n v t w

def Limited (Q : Vec) :=
  |Q.a|≤512 ∧ |Q.b|≤512 ∧ |Q.c|≤512 ∧ |Q.x|≤512 ∧ |Q.y|≤512 ∧ |Q.z|≤512

theorem rating_lim (r : ℕ) (ht : t<4) : Limited (rating r t).q := by
  have lim (i : ℕ) : (block 10 (Nat.shiftRight r 5) i : ℤ) ≤ 1023 := by
    have hb : block 10 (Nat.shiftRight r 5) i ≤ 1023 := Nat.and_le_left
    omega
  have h0 := lim 0
  have h1 := lim 1
  have h2 := lim 2
  have h3 := lim 3
  have h4 := lim 4
  interval_cases t <;>
    simp only [Limited,rating,Vec.stage,Vec.two,Vec.off,Vec.diag,Trio.stage,Trio.flip,
      Trio.perm,abs_le] <;> omega

theorem Next.unique (h : Next v t w) (k : Next v t z) : w=z := by
  have he := h.2.symm.trans k.2
  cases w;cases z
  simp only [sc,V.mk.injEq] at he ⊢
  omega

theorem House.choose (h : House M n L) (C : Catalogue db) : ∃ F, Chosen M n L F := by
  have hh : ∀ v, ∃ x : Pay, v.mass=L → ∀ t w, Next v t w → x=Value M n v t w := by
    intro v
    by_cases hv : v.mass=L
    · obtain ⟨t,w,hd,_⟩ := other_three v (h.three_mass hv) 4
      refine ⟨Value M n v t w,fun _ u z he => ?_⟩
      by_cases e : t=u
      · subst u
        rw [hd.unique he]
      exact ((h.network C).award (present_chart M n hv hd he e)).2.1
    exact ⟨⟨0,Vec.nn⟩,fun e => (hv e).elim⟩
  exact Classical.axiomOfChoice hh

variable {F : V → Pay}

theorem Chosen.properties (hf : Chosen M n L F) (h : House M n L) (C : Catalogue db)
    (hv : v.mass=L) : valid (F v) (gaps M n v) ∧ Limited (F v).q := by
  obtain ⟨t,w,hd,_⟩ := other_three v (h.three_mass hv) 4
  obtain ⟨u,z,he,ht⟩ := other_three v (h.three_mass hv) t
  rw [hf v hv _ _ hd]
  exact ⟨((h.network C).award (present_chart M n hv hd he ht.symm)).1,
    rating_lim _ hd.1⟩

theorem Chosen.follow (hf : Chosen M n L F) (h : House M n L) (C : Catalogue db)
    (hv : v.mass=L) (hd : Next v t w) : follows (F v) (F w) (ray M n v t w) := by
  obtain ⟨u,z,he,ht⟩ := other_three v (h.three_mass hv) t
  rw [hf v hv _ _ hd,hf w (hd.mass.trans hv) _ _ hd.back,Value,Value,←h.return_score hv hd]
  exact ((h.network C).award (present_chart M n hv hd he ht.symm)).2.2.1

def combined (x : Pay) (X : Vec) := (X.sc x.A).add x.q

def unwrap (X : Vec) : H := ⟨X.a,X.b,X.c,X.x/4,X.y/4,X.z/4⟩
def record (P : H) : Vec := ⟨P.a,P.b,P.c,4*P.x,4*P.y,4*P.z⟩

theorem pay_four {a b c q : ℤ} (ha : a % 2=0) (he : b % 2=c % 2) (hq : (a*c+q) % 4=0) :
    (a*(25*b)+q) % 4=0 := by
  have h : a*(25*b-c) % 4=0 := by
    obtain ⟨r,hr⟩ := (show (2:ℤ)∣a by omega)
    obtain ⟨s,hs⟩ := (show (2:ℤ)∣25*b-c by omega)
    rw [hr,hs,show 2*r*(2*s)=4*(r*s) by ring];omega
  rw [show a*(25*b)+q=a*(25*b-c)+(a*c+q) by ring];omega

theorem combined_four (hv : valid x (offsets d)) :
    record (unwrap (combined x (matrix d)))=combined x (matrix d) := by
  obtain ⟨_,_,ha,_,_,hu,hv',hw⟩ := hv
  obtain ⟨hx,hy,hz⟩ := shift_parity d
  have h₁ := pay_four ha hx hu
  have h₂ := pay_four ha hy hv'
  have h₃ := pay_four ha hz hw
  apply Vec.ext <;> simp only [record,unwrap,combined,matrix,Vec.sc,Vec.add] <;> omega

end Triad.Grid

namespace Triad.Grid

variable {M n L s r : ℤ} {v w : V} {t u db : ℕ} {x y : Pay} {X Y : Vec} {P Q : H}

def Agree (X Y : Vec) :=
  let W := X.sub Y
  W.a=W.c ∧ W.b=W.c ∧ W.x=0 ∧ W.y=0 ∧ W.z=0

theorem Agree.iff (P Q : H) : Agree (record P) (record Q) ↔ P.ctr=Q.ctr := by
  simp only [Agree,record,Vec.sub,H.ctr,H.scl,H.unit,H.tr,H.sub,H.mk.injEq];omega

theorem Vec.rotate_add (X Y : Vec) (t : ℕ) : (X.add Y).rotate t=(X.rotate t).add (Y.rotate t) := by
  have hm (U W : Vec) : (U.add W).mirror t=(U.mirror t).add (W.mirror t) := by
    apply Vec.ext <;> simp only [mirror,add] <;> ring
  rw [rotate,hm,act_add,hm,rotate,rotate]

theorem follows.agree (h : follows x y (arc t s X Y ⟨0,0,0⟩)) :
    Agree ((combined x X).rotate t) ((combined y Y).sc (9*s)) := by
  have he : ((combined x X).rotate t).sub ((combined y Y).sc (9*s))=
      ((x.q.rotate t).add ((diff s X Y t).sc x.A)).sub (y.q.sc (9*s)) := by
    rw [combined,combined,Vec.rotate_add,Vec.rotate_sc]
    apply Vec.ext <;> simp only [diff,Vec.sc,Vec.sub,Vec.add,h.1] <;> ring
  simp only [Agree,he]
  exact h.2

theorem record_scl (P : H) (s : ℤ) : record (P.scl s)=(record P).sc s := by
  apply Vec.ext <;> simp only [record,H.scl,Vec.sc] <;> ring
theorem record_rot (P : H) (ht : t<4) :
    record (P.rot (epsilon t).c (epsilon t).b)=(record P).rotate t := by
  interval_cases t <;> apply Vec.ext <;> norm_num [record,H.rot,H.bend,H.flip,Vec.rotate,
    Vec.mirror,Vec.act,epsilon,Trio.flip] <;> ring

def corrected (M n : ℤ) (F : V → Pay) (v : V) :=
  unwrap (combined (F v) (lattice M n v))

def fieldAt (M n : ℤ) (F : V → Pay) (v : V) :=
  ((corrected M n F v).ctr).scl (side M n v)

variable {F : V → Pay}

theorem Chosen.correct (hf : Chosen M n L F) (h : House M n L) (C : Catalogue db)
    (hv : v.mass=L) :
    record (corrected M n F v)=combined (F v) (lattice M n v) :=
  combined_four (hf.properties h C hv).1

theorem Chosen.link (hf : Chosen M n L F) (h : House M n L) (C : Catalogue db)
    (hv : v.mass=L) (hd : Next v t w) :
    (fieldAt M n F v).rot (epsilon t).c (epsilon t).b=(fieldAt M n F w).scl 9 := by
  have hf' : follows (F v) (F w) (arc t (factor M n v w) (lattice M n v)
      (lattice M n w) ⟨0,0,0⟩) := hf.follow h C hv hd
  have he : ((corrected M n F v).rot (epsilon t).c (epsilon t).b).ctr=
      ((corrected M n F w).scl (9*factor M n v w)).ctr := by
    rw [←Agree.iff,record_rot _ hd.1,record_scl,hf.correct h C hv,
      hf.correct h C (hd.mass.trans hv)]
    exact hf'.agree
  rw [fieldAt,fieldAt,H.rot_scl,H.rot_ctr,he,←H.scl_ctr,H.scl_scl,H.scl_scl]
  have eq : side M n v*(9*factor M n v w)=9*side M n w := by
    rw [factor]
    linear_combination 9*side M n w*(side_sign M n v).sq
  rw [eq]

theorem Chosen.stable (hf : Chosen M n L F) (h : House M n L) (C : Catalogue db) :
    Stable L (fieldAt M n F) := by
  intro v hv s r hs hr w e
  have hx : ∃ t<4, (epsilon t).c=s ∧ (epsilon t).b=r := by
    rcases hs with rfl|rfl <;> rcases hr with rfl|rfl
    · exact ⟨0,by decide,by decide⟩
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
    exact ⟨3,by decide,by decide⟩
  obtain ⟨t,ht,rfl,rfl⟩ := hx
  exact hf.link h C hv.mass (show Next v t w from ⟨ht,e⟩)

theorem Chosen.scalar (hf : Chosen M n L F) (h : House M n L) (C : Catalogue db)
    (hv : Sphere L v) :
    ∃ k : ℤ, Agree (combined (F v) (lattice M n v)) ((sym v).sc (k*side M n v)) := by
  have ht (v : V) (_ : Sphere L v) : (fieldAt M n F v).tr=0 := by
    rw [fieldAt,H.tr_scl,H.tr_ctr,mul_zero]
  obtain ⟨k,hk⟩ := (hf.stable h C).scalar ht hv
  refine ⟨k,?_⟩
  have e := congrArg (H.scl (side M n v)) hk
  change (((corrected M n F v).ctr.scl (side M n v)).scl (side M n v))= _ at e
  rw [H.scl_scl,←sq,(side_sign M n v).sq,H.scl_scl,mul_comm _ k] at e
  have hi (P : H) : P.scl 1=P := by simp [H.scl]
  rw [hi, H.scl_ctr] at e
  rw [←hf.correct h C hv.mass,show sym v=record (H.frame v) from rfl,←record_scl,Agree.iff]
  exact e

end Triad.Grid

namespace Triad.Grid

variable {M A J q s r k L n : ℤ} {v : V} {d : ℕ → ℤ}
variable {x : Pay} {X : Vec} {c : Trio} {db : ℕ}

theorem displacement (hm : 7500≤M) (ha : 0≤A) (hb : A≤22) (he : A≠0 ∨ k≠0) :
    300≤|300*A-k*M| := by
  rcases lt_trichotomy k 0 with h|h|h
  · have hh := mul_le_mul_of_nonneg_right (show k≤ -1 by omega) (show 0≤M by omega)
    apply le_trans _ (le_abs_self _);omega
  · rw [h,zero_mul];apply le_trans _ (le_abs_self _);omega
  have hh := mul_le_mul_of_nonneg_right (show 1≤k by omega) (show 0≤M by omega)
  apply le_trans _ (neg_le_abs _);omega

theorem missing (hm : 7500≤M) (ha : 0≤A) (hb : A≤22) (hk : A≠0 ∨ k≠0)
    (hs : Sign s) (hq : |q|≤1024) (hv : |300*(s*r)-M*J|≤16*M)
    (he : A*J+q=k*(s*r)) : |r|≤5*M := by
  have h₁ : |A*(300*(s*r)-M*J)|≤22*(16*M) := by
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul hb hv (abs_nonneg _) (by decide)
  have h₂ : |M*q|≤M*1024 := by
    rw [abs_mul,abs_of_nonneg (by omega : 0≤M)]
    exact mul_le_mul_of_nonneg_left hq (by omega)
  have h₃ : (300*A-k*M)*(s*r)=A*(300*(s*r)-M*J)-M*q := by
    linear_combination M*he
  have h₄ : |(300*A-k*M)*(s*r)|≤1500*M := by
    rw [h₃];rw [abs_le] at h₁ h₂ ⊢;omega
  have hs' : |s|=1 := by rcases hs with rfl|rfl <;> decide
  rw [abs_mul,abs_mul s,hs',one_mul] at h₄
  have := mul_le_mul_of_nonneg_right (displacement hm ha hb hk) (abs_nonneg r)
  omega

theorem not_null (he : Agree (combined x X) ((sym v).sc (k*s))) (hv : valid x c) :
    x.A≠0 ∨ k≠0 := by
  obtain ⟨_,_,_,hh,hc,_⟩ := hv
  by_contra! h
  apply hh.resolve_left (not_not.mpr h.1)
  simp only [Agree,combined,Vec.sub,Vec.add,Vec.sc,h.1,h.2,zero_mul,zero_add,sub_zero] at he
  apply Vec.ext <;> simp only [Vec.nn] <;> omega

theorem min_square (a b : ℤ) : a^2≤|a*b| ∨ b^2≤|a*b| := by
  rw [abs_mul,←sq_abs a,←sq_abs b,sq,sq]
  rcases le_total |a| |b| with h|h
  · exact Or.inl (mul_le_mul_of_nonneg_left h (abs_nonneg _))
  exact Or.inr (mul_le_mul_of_nonneg_right h (abs_nonneg _))

theorem small_mass (hm : 7500≤M) (hs : Sign s) (hv : valid x c) (hq : Limited x.q)
    (hr : Room M (((sym v).sc s |>.sc 300).sub (X.sc M)) c)
    (he : Agree (combined x X) ((sym v).sc (k*s))) : v.mass<100*M := by
  have hk := not_null he hv
  obtain ⟨ha,hb,_⟩ := hv
  obtain ⟨ha',hb',hc',_,_,hz'⟩ := hq
  rw [abs_le] at ha' hb' hc'
  obtain ⟨h₁,h₂,h₃,h₄,_,_,_,_,h₅,h₆,_⟩ := hr.box (by omega)
  simp only [Vec.sub,Vec.sc,sym] at h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Agree,combined,Vec.sub,Vec.add,Vec.sc,sym] at he
  have ex : |v.x^2-v.z^2|≤5*M := by
    apply missing hm ha hb hk hs (J:=X.a-X.c) (q:=x.q.a-x.q.c) (by rw [abs_le];omega)
    · rw [abs_le,mul_sub s,mul_sub 300,mul_sub M];omega
    linear_combination he.1
  have ey : |v.y^2-v.z^2|≤5*M := by
    apply missing hm ha hb hk hs (J:=X.b-X.c) (q:=x.q.b-x.q.c) (by rw [abs_le];omega)
    · rw [abs_le,mul_sub s,mul_sub 300,mul_sub M];omega
    linear_combination he.2.1
  have ez : |4*(v.x*v.y)|≤5*M := by
    apply missing hm ha hb hk hs (J:=X.z) (q:=x.q.z) (by omega)
    · rw [abs_le];omega
    linear_combination he.2.2.2.2
  have := min_square v.x v.y
  rw [abs_le] at ex ey
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<4)] at ez
  unfold V.mass;omega

theorem House.false_of_far (h : House M n L) (C : Catalogue db) (hm : 7500≤M)
    (hl : 100*M≤L) : False := by
  obtain ⟨v,hv⟩ := seed (by omega) h.three
  obtain ⟨F,hf⟩ := h.choose C
  obtain ⟨k,hk⟩ := hf.scalar h C hv
  have ⟨ha,hq⟩ := hf.properties h C hv.mass
  have := small_mass hm (side_sign M n v) ha hq (h.cell hv.mass) hk
  have := hv.mass
  omega

theorem far {m n : ℕ} (C : Catalogue db) (hm : 938 ≤ m) (hn : 38*m ≤ n) : Rep m n := by
  have hp : 7500≤(8:ℤ)*m := by omega
  obtain ⟨L,h⟩ := findL hp n
  have hl : 100*(8*(m:ℤ))≤L := by
    have hb : (100:ℤ)*1250≤50*n+69 := by omega
    linarith only [h.lo,mul_le_mul_of_nonneg_right hb (by omega : (0:ℤ)≤8*m)]
  by_contra hh
  refine House.false_of_far (n:=n) ?_ C hp hl
  refine ⟨h,by omega,dvd_mul_right _ _,?_⟩
  intro w hw he
  have := h.three
  exact hh (hit_rep (by omega) he)

end Triad.Grid

end A256544ProblemProof

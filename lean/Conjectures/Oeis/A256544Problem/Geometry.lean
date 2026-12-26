import Conjectures.Oeis.A256544Problem.Align
import Conjectures.Oeis.A256544Problem.Floor

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Grid
variable {p q g t i j a b : ℕ} {M n L s r : ℤ} {v w : V} {Z : Vec}

def values (v : V) : Trio := ⟨v.x,v.y,v.z⟩
def Trio.toV (u : Trio) : V := ⟨u.a,u.b,u.c⟩
def place (v : V) (p g : ℕ) : V := ((values v).stage p g).toV

def sym (v : V) : Vec :=
  ⟨v.x^2,v.y^2,v.z^2,4*(v.y*v.z),4*(v.x*v.z),4*(v.x*v.y)⟩

def Trio.sub (x y : Trio) : Trio := ⟨x.a-y.a,x.b-y.b,x.c-y.c⟩

theorem Trio.sub_stage (x y : Trio) (hp : p<6) (hg : g<4) :
    (x.sub y).stage p g=(x.stage p g).sub (y.stage p g) := by
  have h : (x.sub y).perm p=(x.perm p).sub (y.perm p) := by interval_cases p <;> rfl
  rw [stage,h,stage,stage]
  interval_cases g <;> simp [flip,sub] <;> omega

theorem Trio.dot_stage (x y : Trio) (hp : p<6) (hg : g<4) :
    (x.stage p g).dot (y.stage p g)=x.dot y := by
  rw [stage,stage,dot_flip _ _ hg,dot_perm _ _ hp]

theorem Trio.mass (x : Trio) : x.toV.mass=x.dot x := by simp [toV,V.mass,dot,sq]

theorem place_mass (v : V) (hp : p<6) (hg : g<4) : (place v p g).mass=v.mass := by
  rw [place,Trio.mass,Trio.dot_stage _ _ hp hg,←Trio.mass];rfl

theorem place_sc (v : V) (s : ℤ) (hp : p<6) (hg : g<4) :
    place (sc s v) p g=sc s (place v p g) := by
  change ((values v).scale s |>.stage p g).toV=_
  rw [Trio.scale_stage _ _ hp hg];rfl

theorem place_zero (v : V) : place v 0 0=v := rfl

theorem sym_perm (v : V) (hp : p<6) :
    sym (place v p 0)=(sym v).stage p 0 := by
  interval_cases p <;> apply Vec.ext <;> simp only [sym,place,values,Trio.toV,Trio.stage,Trio.flip,Trio.perm,
    Vec.stage,Vec.two,Vec.diag,Vec.off] <;> ring

theorem sym_flip (v : V) (hg : g<4) :
    sym (place v 0 g)=(sym v).stage 0 g := by
  interval_cases g <;> simp [sym,place,values,Trio.toV,Trio.stage,Trio.flip,Trio.perm,
    Vec.stage,Vec.two,Vec.diag,Vec.off]

theorem sym_stage (v : V) (hp : p<6) (hg : g<4) :
    sym (place v p g)=(sym v).stage p g := by
  change sym (place (place v p 0) 0 g)=_
  rw [sym_flip _ hg,sym_perm v hp];rfl

theorem Vec.stage_sc (x : Vec) (a : ℤ) (hp : p<6) (hg : g<4) :
    (x.sc a).stage p g=(x.stage p g).sc a := by
  change Vec.two ((x.diag.scale a).perm p) ((x.off.scale a).stage p g)=_
  rw [Trio.scale_stage _ _ hp hg]
  interval_cases p <;> rfl

theorem Vec.stage_sub (x y : Vec) (hp : p<6) (hg : g<4) :
    (x.sub y).stage p g=(x.stage p g).sub (y.stage p g) := by
  change Vec.two ((x.diag.sub y.diag).perm p) ((x.off.sub y.off).stage p g)=_
  rw [Trio.sub_stage _ _ hp hg]
  interval_cases p <;> rfl

theorem eps_stage (hp : p<6) (hg : g<4) (ht : t<4) :
    epsilon (orient p g t)=(epsilon t).stage p g := by
  have hh : ∀ x : Fin 6, ∀ y z : Fin 4, epsilon (orient x.val y.val z.val)=
      (epsilon z.val).stage x.val y.val := by decide +kernel
  exact hh ⟨_,hp⟩ ⟨_,hg⟩ ⟨_,ht⟩

def pivot (v : V) (t : ℕ) : V := swing (epsilon t).c (epsilon t).b v

theorem pivot_formula (v : V) (ht : t<4) :
    pivot v t=((values v).scale 3 |>.sub ((epsilon t).scale (2*(epsilon t).dot (values v)))).toV := by
  interval_cases t <;> simp only [pivot,epsilon,Trio.flip,Trio.toV,Trio.scale,Trio.sub,
    V.bend,V.flip,swing,values,Trio.dot] <;> congr 1 <;> ring

theorem pivot_stage (v : V) (hp : p<6) (hg : g<4) (ht : t<4) :
    pivot (place v p g) (orient p g t)=place (pivot v t) p g := by
  rw [pivot_formula _ (orient_lt hp hg ht),pivot_formula v ht,eps_stage hp hg ht]
  change (((values v).stage p g).scale 3 |>.sub (((epsilon t).stage p g).scale
    (2*((epsilon t).stage p g).dot ((values v).stage p g)))).toV =
    ((((values v).scale 3).sub ((epsilon t).scale (2*(epsilon t).dot (values v)))).stage p g).toV
  rw [Trio.dot_stage _ _ hp hg,Trio.sub_stage _ _ hp hg,
    Trio.scale_stage _ _ hp hg,Trio.scale_stage _ _ hp hg]

theorem eps_c (ht : t<4) : Sign (epsilon t).c := by interval_cases t <;> simp [Sign,epsilon,Trio.flip]
theorem eps_b (ht : t<4) : Sign (epsilon t).b := by interval_cases t <;> simp [Sign,epsilon,Trio.flip]

theorem sym_pivot (v : V) (ht : t<4) :
    sym (pivot v t)=(sym v).rotate t := by
  interval_cases t <;> norm_num [pivot,swing,V.flip,V.bend,epsilon,Trio.flip,
    sym,Vec.rotate,Vec.mirror,Vec.act,Vec.mk.injEq] <;>
    refine ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem sym_sc (v : V) (s : ℤ) : sym (sc s v)=(sym v).sc (s^2) := by
  apply Vec.ext <;> simp only [sym,sc,Vec.sc] <;> ring

def Next (v : V) (t : ℕ) (w : V) := t<4 ∧ pivot v t=sc 3 w

theorem Next.mass (h : Next v t w) : w.mass=v.mass :=
  next_mass (eps_c h.1) (eps_b h.1) h.2
theorem Next.stage (h : Next v t w) (hp : p<6) (hg : g<4) :
    Next (place v p g) (orient p g t) (place w p g) := by
  exact ⟨orient_lt hp hg h.1, by rw [pivot_stage v hp hg h.1,h.2,place_sc _ _ hp hg]⟩

theorem Next.sym (h : Next v t w) : (sym v).rotate t=(sym w).sc 9 := by
  rw [←sym_pivot v h.1,h.2,sym_sc];norm_num

theorem Next.back (h : Next v t w) : Next w t v := by
  have hu : pivot (pivot v t) t=sc 9 v := self_swing (eps_c h.1) (eps_b h.1) v
  have he : pivot (sc 3 w) t=sc 3 (pivot w t) := swing_sc _ _ _ _
  rw [h.2,he] at hu
  refine ⟨h.1,?_⟩
  have hv : ∀ a b : V, sc 3 a=sc 9 b → a=sc 3 b := by
    rintro ⟨x,y,z⟩ ⟨a,b,c⟩ ha
    simp only [sc,V.mk.injEq] at *
    omega
  exact hv _ _ hu

end Triad.Grid

namespace Triad.Grid

structure House (M n L : ℤ) : Prop extends Choose M n L where
  pos : 0<M
  eight : (8:ℤ) ∣ M
  miss : ∀ w : V, w.mass=25*L → hit M w≠n

variable {M n L s : ℤ} {v w : V} {i j p g : ℕ}

def turn5 (v : V) : ℕ → V
  | 0 => ⟨5*v.x,3*v.y+4*v.z,4*v.y-3*v.z⟩
  | 1 => ⟨5*v.x,3*v.y-4*v.z,-4*v.y-3*v.z⟩
  | 2 => ⟨4*v.z-3*v.x,5*v.y,3*v.z+4*v.x⟩
  | 3 => ⟨-4*v.z-3*v.x,5*v.y,3*v.z-4*v.x⟩
  | 4 => ⟨3*v.x+4*v.y,4*v.x-3*v.y,5*v.z⟩
  | _ => ⟨3*v.x-4*v.y,-4*v.x-3*v.y,5*v.z⟩

def side (M n : ℤ) (v : V) : ℤ := if hit M (sc 5 v)=n+1 then 1 else -1
def signed (M n : ℤ) (v : V) := (sym v).sc (side M n v)
def charge (n s : ℤ) := if s=1 then n+1 else -n-2

def floors (M n : ℤ) (v : V) := pieces M (signed M n v)
def lattice (M n : ℤ) (v : V) := matrix (floors M n v)
def gaps (M n : ℤ) (v : V) := offsets (floors M n v)
def tips (M n : ℤ) (v : V) := shifts (floors M n v)
def errorVec (M n : ℤ) (v : V) := remainder M (signed M n v) (floors M n v)

theorem turn5_mass (v : V) (hi : i<6) : (turn5 v i).mass=25*v.mass := by
  interval_cases i <;> simp only [turn5,V.mass] <;> ring

theorem scale5_mass (h : v.mass=L) : (sc 5 v).mass=25*L := by rw [mass_sc,h];rfl

theorem side_sign (M n : ℤ) (v : V) : Sign (side M n v) := by
  simp only [side,Sign];split <;> simp

theorem House.fork (H : House M n L) (h : v.mass=25*L) :
    hit M v=n+1 ∨ hit M v=n-1 :=
  (h.symm ▸ H.toChoose.window H.pos).miss H.pos (H.miss _ h)

theorem House.shared (H : House M n L) (hv : v.mass=25*L) (hw : w.mass=25*L)
    (he : v.x=w.x ∨ v.y=w.y ∨ v.z=w.z) : hit M v=hit M w := by
  have hd : M*(hit M v-hit M w) < 2*M ∧ -2*M<M*(hit M v-hit M w) := by
    have b (x : ℤ) := And.intro (Int.emod_nonneg (x^2) H.pos.ne') (Int.emod_lt_of_pos (x^2) H.pos)
    have h := total M v
    have e := total M w
    rw [hv] at h
    rw [hw] at e
    have hx := b v.x
    have hy := b v.y
    have hz := b v.z
    have ix := b w.x
    have iy := b w.y
    have iz := b w.z
    rw [mul_sub]
    rcases he with h'|h'|h' <;> rw [h'] at h <;> omega
  have hl := lt_of_mul_lt_mul_left (show M*(-2)<M*(hit M v-hit M w) by linarith) H.pos.le
  have hu := lt_of_mul_lt_mul_left (show M*(hit M v-hit M w)<M*2 by linarith) H.pos.le
  have := H.fork hv
  have := H.fork hw
  omega

theorem House.same (H : House M n L) (h : v.mass=L) (hi : i<6) :
    hit M (turn5 v i)=hit M (sc 5 v) := by
  apply H.shared ((turn5_mass _ hi).trans (by rw [h])) (scale5_mass h)
  interval_cases i <;> simp [turn5,sc]

theorem House.neg (H : House M n L) (x : ℤ) (h : x % 2=1) :
    (-x^2)/M=-(x^2/M)-1 := by
  have hq : ¬M∣x^2 := by
    intro hd
    have he := H.eight.trans hd
    have hx := Triad.eight x
    have ht : x^2 % 2=1 := by rw [sq,Int.mul_emod,h];decide
    omega
  rw [Int.neg_ediv,ite_eq_right hq,Int.sign_eq_one_of_pos H.pos]

def signedCount (M s : ℤ) (w : V) := s*w.x^2/M+s*w.y^2/M+s*w.z^2/M

theorem House.count (H : House M n L) (hv : v.mass=L) (hw : w.mass=25*L)
    (he : hit M w=hit M (sc 5 v)) :
    signedCount M (side M n v) w=charge n (side M n v) := by
  have hh := H.three
  obtain ⟨hx,hy,hz⟩ := odd_coordinates (show w.mass % 8=3 by omega)
  have hf := H.fork (scale5_mass hv)
  by_cases h : hit M (sc 5 v)=n+1
  · simp only [side,ite_eq_left h,signedCount,one_mul,charge,ite_true]
    exact he.trans h
  have ht : hit M w=n-1 := by omega
  simp only [side,ite_eq_right h,signedCount,neg_one_mul,charge,H.neg _ hx,H.neg _ hy,H.neg _ hz]
  unfold hit at ht
  split <;> omega

theorem count_main (M n : ℤ) (v : V) :
    census (floors M n v)=signedCount M (side M n v) (sc 5 v) := by
  simp only [floors,census,pieces,signed,obs,coeff,Vec.dot,sym,Vec.sc,signedCount,sc]
  congr 3 <;> ring_nf

theorem count_side (M n : ℤ) (v : V) (hi : i<6) :
    floors M n v (i/2)+floors M n v (i+3)+floors M n v (i+9)=
      signedCount M (side M n v) (turn5 v i) := by
  interval_cases i <;> norm_num [floors,pieces,signed,obs,coeff,Vec.dot,sym,Vec.sc,signedCount,turn5]
  all_goals ring_nf

theorem House.census (H : House M n L) (h : v.mass=L) :
    census (floors M n v)=charge n (side M n v) := by
  rw [count_main]
  exact H.count h (scale5_mass h) rfl

theorem House.inside (H : House M n L) (h : v.mass=L) : Inside M (signed M n v) := by
  have hc := H.census h
  have hh : Complete (floors M n v) := by
    constructor
    intro i hi
    rw [count_side M n v hi,hc]
    exact H.count h ((turn5_mass _ hi).trans (by rw [h])) (H.same h hi)
  have he : band M (signed M n v) (floors M n v)=
      300*(25*(side M n v*L)-M*charge n (side M n v)) := by
    rw [band,hc,←h,signed,Vec.sc,sym,V.mass];ring
  constructor
  · exact hh
  · change 114*M≤band M _ (floors M n v)
    rw [he]
    rcases side_sign M n v with ht|ht <;> rw [ht] <;> norm_num [charge] <;> linarith [H.lo,H.hi]
  change band M _ (floors M n v)≤186*M
  rw [he]
  rcases side_sign M n v with ht|ht <;> rw [ht] <;> norm_num [charge] <;> linarith [H.lo,H.hi]

end Triad.Grid

end A256544ProblemProof

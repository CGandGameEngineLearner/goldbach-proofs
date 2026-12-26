import Conjectures.Oeis.A256544Problem.Orientation

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

/-! Integral symmetric matrices with the action H ↦ A H A.
The three last entries are the yz, xz and xy entries. -/
namespace Triad
structure H where
  a : ℤ
  b : ℤ
  c : ℤ
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

theorem H.ext {P Q : H} (ha : P.a=Q.a) (hb : P.b=Q.b) (hc : P.c=Q.c)
    (hx : P.x=Q.x) (hy : P.y=Q.y) (hz : P.z=Q.z) : P=Q := by
  cases P;cases Q;congr

namespace H
def sub (P Q : H) : H :=
  ⟨P.a-Q.a,P.b-Q.b,P.c-Q.c,P.x-Q.x,P.y-Q.y,P.z-Q.z⟩
def scl (r : ℤ) (P : H) : H :=
  ⟨r*P.a,r*P.b,r*P.c,r*P.x,r*P.y,r*P.z⟩
def unit (r : ℤ) : H := ⟨r,r,r,0,0,0⟩
def tr (P : H) := P.a+P.b+P.c
def ctr (P : H) := (P.scl 3).sub (unit P.tr)
def dot (P Q : H) :=
  P.a*Q.a+P.b*Q.b+P.c*Q.c+2*(P.x*Q.x+P.y*Q.y+P.z*Q.z)
def wt (P : H) := P.dot P
def val (P : H) (v : V) :=
  P.a*v.x^2+P.b*v.y^2+P.c*v.z^2+2*(P.x*v.y*v.z+P.y*v.x*v.z+P.z*v.x*v.y)
def frame (v : V) : H :=
  ⟨v.x^2,v.y^2,v.z^2,v.y*v.z,v.x*v.z,v.x*v.y⟩
def flip (s t : ℤ) (P : H) : H :=
  ⟨P.a,P.b,P.c,s*t*P.x,t*P.y,s*P.z⟩
def bend (P : H) : H :=
  ⟨P.a+4*P.b+4*P.c+8*P.x-4*P.y-4*P.z,
   P.b+4*P.a+4*P.c+8*P.y-4*P.x-4*P.z,
   P.c+4*P.a+4*P.b+8*P.z-4*P.y-4*P.x,
   4*P.a-2*P.b-2*P.c+5*P.x+2*P.y+2*P.z,
   4*P.b-2*P.a-2*P.c+5*P.y+2*P.x+2*P.z,
   4*P.c-2*P.a-2*P.b+5*P.z+2*P.x+2*P.y⟩
def rot (s t : ℤ) (P : H) : H := ((P.flip s t).bend).flip s t

variable {s t : ℤ} (P Q : H) (r : ℤ)
theorem tr_sub : (P.sub Q).tr=P.tr-Q.tr := by simp [sub,tr];ring
theorem tr_scl : (P.scl r).tr=r*P.tr := by simp [scl,tr];ring
theorem tr_unit : (unit r).tr=3*r := by simp [unit,tr];ring
theorem tr_ctr : P.ctr.tr=0 := by rw [ctr,tr_sub,tr_scl,tr_unit,sub_self]
theorem tr_frame (v : V) : (frame v).tr=v.mass := rfl
theorem tr_rot (s t : ℤ) : (P.rot s t).tr=9*P.tr := by
  simp [rot,flip,bend,tr];ring
theorem scl_scl (u : ℤ) : (P.scl r).scl u=P.scl (u*r) := by apply H.ext <;> simp [scl,mul_assoc]
theorem scl_sub : (P.sub Q).scl r=(P.scl r).sub (Q.scl r) := by apply H.ext <;> simp [scl,sub,mul_sub]
theorem scl_ctr : P.ctr.scl r=(P.scl r).ctr := by apply H.ext <;> simp [scl,ctr,sub,tr,unit] <;> ring
theorem scl_inj (h : r≠0) (he : P.scl r=Q.scl r) : P=Q := by
  simp only [scl,H.mk.injEq,mul_right_inj' h] at he
  exact H.ext he.1 he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2.1 he.2.2.2.2.2
theorem val_sub (v : V) : (P.sub Q).val v=P.val v-Q.val v := by simp [sub,val];ring
theorem val_scl (v : V) : (P.scl r).val v=r*P.val v := by simp [scl,val];ring
theorem val_ctr_frame (v : V) : (frame v).ctr.val v=2*v.mass^2 := by
  simp [frame,val,ctr,sub,scl,tr,unit,V.mass];ring
theorem wt_scl : (P.scl r).wt=r^2*P.wt := by simp [wt,dot,scl];ring
theorem wt_sub : (P.sub Q).wt=P.wt+Q.wt-2*P.dot Q := by simp [wt,dot,sub];ring
theorem wt_ctr : P.ctr.wt=9*P.wt-3*P.tr^2 := by simp [wt,dot,ctr,sub,scl,tr,unit];ring
theorem wt_ctr_frame (v : V) : (frame v).ctr.wt=6*v.mass^2 := by
  rw [wt_ctr];simp [frame,wt,dot,tr,V.mass];ring
theorem wt_lower : 0≤P.wt := by
  unfold wt dot
  nlinarith only [sq_nonneg P.a,sq_nonneg P.b,sq_nonneg P.c,sq_nonneg P.x,sq_nonneg P.y,sq_nonneg P.z]
theorem wt_zero (e : P.wt=0) : P=unit 0 := by
  simp only [wt,dot] at e
  apply H.ext <;> simp only [unit] <;>
    nlinarith only [e,sq_nonneg P.a,sq_nonneg P.b,sq_nonneg P.c,sq_nonneg P.x,sq_nonneg P.y,sq_nonneg P.z]

end H
end Triad

namespace Triad.H
variable {s t : ℤ} (P Q : H) (r : ℤ)

theorem self_flip (hs : Sign s) (ht : Sign t) : (P.flip s t).flip s t=P := by
  apply H.ext <;> simp only [flip,←mul_assoc,←sq,mul_pow,hs.sq,ht.sq,one_pow,one_mul]
theorem self_bend : P.bend.bend=P.scl 81 := by apply H.ext <;> simp only [bend,scl] <;> ring
theorem flip_scl (s t : ℤ) : (P.scl r).flip s t=(P.flip s t).scl r := by
  apply H.ext <;> simp only [flip,scl] <;> ring
theorem self_rot (hs : Sign s) (ht : Sign t) : (P.rot s t).rot s t=P.scl 81 := by
  rw [rot,rot,self_flip _ hs ht,self_bend,flip_scl,self_flip _ hs ht]
theorem rot_scl (s t : ℤ) : (P.scl r).rot s t=(P.rot s t).scl r := by
  apply H.ext <;> simp only [rot,flip,scl,bend] <;> ring
theorem rot_sub (s t : ℤ) : (P.sub Q).rot s t=(P.rot s t).sub (Q.rot s t) := by
  apply H.ext <;> simp only [rot,flip,sub,bend] <;> ring
theorem rot_unit (s t : ℤ) : (unit r).rot s t=unit (9*r) := by
  apply H.ext <;> simp only [rot,flip,bend,unit] <;> ring
theorem rot_ctr (s t : ℤ) : P.ctr.rot s t=(P.rot s t).ctr := by
  rw [ctr,rot_sub,rot_scl,rot_unit,ctr,tr_rot]
theorem ctr_sub : (P.sub Q).ctr=P.ctr.sub Q.ctr := by
  apply H.ext <;> simp only [ctr,tr,unit,scl,sub] <;> ring
theorem dot_flip (s t : ℤ) : (P.flip s t).dot Q=P.dot (Q.flip s t) := by
  simp only [dot,flip];ring
theorem dot_bend : P.bend.dot Q=P.dot Q.bend := by simp only [dot,bend];ring
theorem dot_rot (s t : ℤ) : (P.rot s t).dot Q=P.dot (Q.rot s t) := by
  simp only [rot,dot_flip,dot_bend]
theorem dot_scl : P.dot (Q.scl r)=r*P.dot Q := by simp only [dot,scl];ring
theorem dot_rot_rot (hs : Sign s) (ht : Sign t) :
    (P.rot s t).dot (Q.rot s t)=81*P.dot Q := by
  rw [dot_rot,self_rot _ hs ht,dot_scl]
theorem wt_rot (hs : Sign s) (ht : Sign t) :
    (P.rot s t).wt=81*P.wt := P.dot_rot_rot P hs ht

theorem frame_sc (v : V) : frame (sc r v)=(frame v).scl (r^2) := by
  apply H.ext <;> simp only [frame,sc,scl] <;> ring
theorem frame_flip (hs : Sign s) (ht : Sign t) (v : V) :
    frame (v.flip s t)=(frame v).flip s t := by
  apply H.ext <;> simp only [frame,V.flip,flip,mul_pow,hs.sq,ht.sq] <;> ring
theorem frame_bend (v : V) : frame v.bend=(frame v).bend := by
  apply H.ext <;> simp only [frame,bend,V.bend] <;> ring
theorem frame_swing (hs : Sign s) (ht : Sign t) (v : V) :
    frame (swing s t v)=(frame v).rot s t := by
  simp only [rot,swing,frame_flip hs ht,frame_bend]
theorem next_frame (hs : Sign s) (ht : Sign t) {v w : V} (e : swing s t v=sc 3 w) :
    (frame v).rot s t=(frame w).scl 9 := by
  rw [←frame_swing hs ht,e,frame_sc];norm_num
theorem val_eq (v : V) : P.val v=P.dot (frame v) := by simp only [val,dot,frame];ring
theorem next_val (hs : Sign s) (ht : Sign t) {v w : V} (e : swing s t v=sc 3 w)
    (he : P.rot s t=Q.scl 9) : P.val v=Q.val w := by
  have hi := P.dot_rot_rot (frame v) hs ht
  rw [he,next_frame hs ht e,dot_scl,←val_eq,←val_eq,val_scl] at hi
  linarith

end Triad.H

end A256544ProblemProof

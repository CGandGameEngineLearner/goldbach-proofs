import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayInterHeckeT3
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckePoints
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelJacobi

-- SPDX-License-Identifier: Apache-2.0

universe u v

namespace BdmtvSplitCartan13
namespace Stage4
open scoped Polynomial Classical
open Stage2
private instance fact13_pic (F:Type*) [Field F] [CharZero F]:Fact ((13:F)≠0) :=
  ⟨by norm_num⟩
def t3MCol {R:Type*} [CommRing R] (a b c x y z:R):Matrix (Fin 4) (Fin 4) R :=
  let d:=t3Den x y z;let e1:=t3E1z x y z;let e2:=t3E2z x y z;let e3:=t3E3z x y z;let e4:=t3E4z x y z;let a0:=t3A0 x y z;let a1:=t3A1 x y z;let a2:=t3A2 x y z;let a3:=t3A3 x y z;let a4:=t3A4 x y z;let q0:=a*a3-(a+b)*a0;let q1:=a*a4+(a+c)*a3-(a+b)*a1;let q2:=(a+c)*a4-(a+b)*a2
  !![q0,0, -q2*e4,           -d*q1*e4-q2*e1*e4;
     q1,q0, q2*e3,            d*q1*e3+q2*(e1*e3-d*e4);
     q2,q1, d*q0-q2*e2,  -d*q1*e2+q2*(d*e3-e1*e2);
     0, q2, d*q1+q2*e1,   d^2*q0+d*q1*e1+q2*(e1^2-d*e2)]
def q3Det4_zero30 {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S)
    (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m31 m32 m33:Q3 S):Q3 S :=
  Q3.qAdd ops
    (Q3.qSub ops
      (Q3.qMul ops ctx m00 (q3Det3 ops ctx m11 m12 m13 m21 m22 m23 m31 m32 m33))
      (Q3.qMul ops ctx m10 (q3Det3 ops ctx m01 m02 m03 m21 m22 m23 m31 m32 m33)))
    (Q3.qMul ops ctx m20 (q3Det3 ops ctx m01 m02 m03 m11 m12 m13 m31 m32 m33))
private lemma map_q3Det4_zero30 {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S)
    (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m31 m32 m33:Q3 S) :
    Q3.map φ (q3Det4_zero30 ops₁ ctx m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m31 m32 m33) =
      q3Det4_zero30 ops₂ (Q3.mapCtx φ ctx)
        (Q3.map φ m00) (Q3.map φ m01) (Q3.map φ m02) (Q3.map φ m03)
        (Q3.map φ m10) (Q3.map φ m11) (Q3.map φ m12) (Q3.map φ m13)
        (Q3.map φ m20) (Q3.map φ m21) (Q3.map φ m22) (Q3.map φ m23)
        (Q3.map φ m31) (Q3.map φ m32) (Q3.map φ m33):=by
  have hdet3:∀ a00 a01 a02 a10 a11 a12 a20 a21 a22:Q3 S,Q3.map φ (q3Det3 ops₁ ctx a00 a01 a02 a10 a11 a12 a20 a21 a22) =
      q3Det3 ops₂ (Q3.mapCtx φ ctx) (Q3.map φ a00) (Q3.map φ a01) (Q3.map φ a02)
        (Q3.map φ a10) (Q3.map φ a11) (Q3.map φ a12) (Q3.map φ a20) (Q3.map φ a21) (Q3.map φ a22):=fun _ _ _ _ _ _ _ _ _=>by
    simp only[q3Det3,Q3.map_qAdd hφ,Q3.map_qSub hφ,Q3.map_qMul hφ]
  simp only[q3Det4_zero30,Q3.map_qAdd hφ,Q3.map_qSub hφ,Q3.map_qMul hφ,hdet3]
private lemma hasPow10_q3Det4_zero30 {e0 e1 e2 e3:ℕ}
    {m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m31 m32 m33:Q3 (Polynomial ℤ)}
    (h00:Q3.HasPow10 e0 m00) (h01:Q3.HasPow10 e1 m01) (h02:Q3.HasPow10 e2 m02) (h03:Q3.HasPow10 e3 m03)
    (h10:Q3.HasPow10 e0 m10) (h11:Q3.HasPow10 e1 m11) (h12:Q3.HasPow10 e2 m12) (h13:Q3.HasPow10 e3 m13)
    (h20:Q3.HasPow10 e0 m20) (h21:Q3.HasPow10 e1 m21) (h22:Q3.HasPow10 e2 m22) (h23:Q3.HasPow10 e3 m23)
    (h31:Q3.HasPow10 e1 m31) (h32:Q3.HasPow10 e2 m32) (h33:Q3.HasPow10 e3 m33) :
    Q3.HasPow10 (e0+e1+e2+e3+12)
      (q3Det4_zero30 pOps pCtx m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m31 m32 m33):=by
  have hd0:=hasPow10_q3Det3 h11 h21 h31 h12 h22 h32 h13 h23 h33;have hd1:=hasPow10_q3Det3 h01 h21 h31 h02 h22 h32 h03 h23 h33;have hd2:=hasPow10_q3Det3 h01 h11 h31 h02 h12 h32 h03 h13 h33;exact (((h00.qMul hd0).qSub (h10.qMul hd1)).qAdd (h20.qMul hd2)).mono (by omega)
private lemma eval_q3Det4_zero30_aux {R:Type*} [CommRing R]
    (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m31 m32 m33:R) :
    (!![m00,m01,m02,m03;m10,m11,m12,m13;m20,m21,m22,m23;0,m31,m32,m33]:Matrix (Fin 4) (Fin 4) R).det =
      m00*(m11*(m22*m33-m23*m32)-m12*(m21*m33-m23*m31)+m13*(m21*m32-m22*m31))-m10*(m01*(m22*m33-m23*m32)-m02*(m21*m33-m23*m31)+m03*(m21*m32-m22*m31))+m20*(m01*(m12*m33-m13*m32)-m02*(m11*m33-m13*m31)+m03*(m11*m32-m12*m31)):=by
  let M:Matrix (Fin 4) (Fin 4) R:=!![m00,m01,m02,m03;m10,m11,m12,m13;m20,m21,m22,m23;0,m31,m32,m33];change M.det=_;rw[Matrix.det_succ_column_zero];simp only[Fin.sum_univ_four,Matrix.submatrix_apply,Matrix.det_fin_three,Fin.val_zero,Fin.val_one,Fin.val_two]
  have hM:M 0 0=m00/\M 0 1=m01/\M 0 2=m02/\M 0 3=m03/\M 1 0=m10/\M 1 1=m11/\M 1 2=m12/\M 1 3=m13/\M 2 0=m20/\M 2 1=m21/\M 2 2=m22/\M 2 3=m23/\M 3 0=0/\M 3 1=m31/\M 3 2=m32/\M 3 3=m33 :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have h00:Fin.succAbove (0:Fin 4) 0=1:=rfl;have h01:Fin.succAbove (0:Fin 4) 1=2:=rfl;have h02:Fin.succAbove (0:Fin 4) 2=3:=rfl;have h10:Fin.succAbove (1:Fin 4) 0=0:=rfl;have h11:Fin.succAbove (1:Fin 4) 1=2:=rfl;have h12:Fin.succAbove (1:Fin 4) 2=3:=rfl;have h20:Fin.succAbove (2:Fin 4) 0=0:=rfl;have h21:Fin.succAbove (2:Fin 4) 1=1:=rfl;have h22:Fin.succAbove (2:Fin 4) 2=3:=rfl
  have hs0:(Fin.succ 0:Fin 4)=1:=rfl;have hs1:(Fin.succ 1:Fin 4)=2:=rfl;have hs2:(Fin.succ 2:Fin 4)=3:=rfl
  rw[h00,h01,h02,h10,h11,h12,h20,h21,h22,hs0,hs1,hs2,hM.1,hM.2.1,hM.2.2.1,hM.2.2.2.1,hM.2.2.2.2.1,hM.2.2.2.2.2.1,hM.2.2.2.2.2.2.1,hM.2.2.2.2.2.2.2.1,hM.2.2.2.2.2.2.2.2.1,hM.2.2.2.2.2.2.2.2.2.1,hM.2.2.2.2.2.2.2.2.2.2.1,hM.2.2.2.2.2.2.2.2.2.2.2.1,hM.2.2.2.2.2.2.2.2.2.2.2.2.1,hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2];ring
private def t3MColDetQ {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S) (a b c:ℤ):Q3 S :=
  Q3.bindQ3 ops (t3DenQ ops ctx) fun d=>Q3.bindQ3 ops (t3E1zQ ops ctx) fun e1 =>
  Q3.bindQ3 ops (t3E2zQ ops ctx) fun e2=>Q3.bindQ3 ops (t3E3zQ ops ctx) fun e3 =>
  Q3.bindQ3 ops (t3E4zQ ops ctx) fun e4 =>
  Q3.bindQ3 ops (t3A0Q ops ctx) fun a0=>Q3.bindQ3 ops (t3A1Q ops ctx) fun a1 =>
  Q3.bindQ3 ops (t3A2Q ops ctx) fun a2=>Q3.bindQ3 ops (t3A3Q ops ctx) fun a3 =>
  Q3.bindQ3 ops (t3A4Q ops ctx) fun a4 =>
  Q3.bindQ3 ops (Q3.qSub ops (Q3.qScale ops a a3) (Q3.qScale ops (a+b) a0)) fun q0 =>
  Q3.bindQ3 ops (Q3.qSub ops (Q3.qAdd ops (Q3.qScale ops a a4) (Q3.qScale ops (a+c) a3)) (Q3.qScale ops (a+b) a1)) fun q1 =>
  Q3.bindQ3 ops (Q3.qSub ops (Q3.qScale ops (a+c) a4) (Q3.qScale ops (a+b) a2)) fun q2 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx d q0) fun dq0=>Q3.bindQ3 ops (Q3.qMul ops ctx d q1) fun dq1 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx d dq0) fun d2q0 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx dq1 e1) fun dq1e1=>Q3.bindQ3 ops (Q3.qMul ops ctx dq1 e2) fun dq1e2 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx dq1 e3) fun dq1e3=>Q3.bindQ3 ops (Q3.qMul ops ctx dq1 e4) fun dq1e4 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx e1 e1) fun e1sq=>Q3.bindQ3 ops (Q3.qMul ops ctx e1 e2) fun e1e2 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx e1 e3) fun e1e3=>Q3.bindQ3 ops (Q3.qMul ops ctx e1 e4) fun e1e4 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx d e2) fun de2=>Q3.bindQ3 ops (Q3.qMul ops ctx d e3) fun de3 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx d e4) fun de4 =>
  q3Det4_zero30 ops ctx q0 (Q3.zero ops)
    (Q3.qNeg ops (Q3.qMul ops ctx q2 e4)) (Q3.qSub ops (Q3.qNeg ops dq1e4) (Q3.qMul ops ctx q2 e1e4))
    q1 q0 (Q3.qMul ops ctx q2 e3) (Q3.qAdd ops dq1e3 (Q3.qMul ops ctx q2 (Q3.qSub ops e1e3 de4)))
    q2 q1 (Q3.qSub ops dq0 (Q3.qMul ops ctx q2 e2)) (Q3.qAdd ops (Q3.qNeg ops dq1e2) (Q3.qMul ops ctx q2 (Q3.qSub ops de3 e1e2)))
    q2 (Q3.qAdd ops dq1 (Q3.qMul ops ctx q2 e1)) (Q3.qAdd ops (Q3.qAdd ops d2q0 dq1e1) (Q3.qMul ops ctx q2 (Q3.qSub ops e1sq de2)))
private def t3ChowWQ {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S) (a b c:ℤ):Q3 S :=
  let c0:=mkQ3Deg5 ops ctx (t3CwVec 0);let c1:=mkQ3Deg5 ops ctx (t3CwVec 1);let c2:=mkQ3Deg5 ops ctx (t3CwVec 2);let c3:=mkQ3Deg5 ops ctx (t3CwVec 3);let c4:=mkQ3Deg5 ops ctx (t3CwVec 4);let c5:=mkQ3Deg5 ops ctx (t3CwVec 5);let c6:=mkQ3Deg5 ops ctx (t3CwVec 6);let c7:=mkQ3Deg5 ops ctx (t3CwVec 7);let c8:=mkQ3Deg5 ops ctx (t3CwVec 8);let c9:=mkQ3Deg5 ops ctx (t3CwVec 9);let c10:=mkQ3Deg5 ops ctx (t3CwVec 10);let c11:=mkQ3Deg5 ops ctx (t3CwVec 11)
  let c12:=mkQ3Deg5 ops ctx (t3CwVec 12);let c13:=mkQ3Deg5 ops ctx (t3CwVec 13);let c14:=mkQ3Deg5 ops ctx (t3CwVec 14)
  let s0:=Q3.qAdd ops (Q3.qAdd ops (Q3.qAdd ops (Q3.qScale ops (a^4) c0) (Q3.qScale ops (a^3*c) c1))
    (Q3.qScale ops (a^2*c^2) c2)) (Q3.qAdd ops (Q3.qScale ops (a*c^3) c3) (Q3.qScale ops (c^4) c4))
  let s1:=Q3.qAdd ops (Q3.qAdd ops (Q3.qScale ops (a^3*b) c5) (Q3.qScale ops (a^2*b*c) c6))
    (Q3.qAdd ops (Q3.qScale ops (a*b*c^2) c7) (Q3.qScale ops (b*c^3) c8))
  let s2:=Q3.qAdd ops (Q3.qAdd ops (Q3.qScale ops (a^2*b^2) c9) (Q3.qScale ops (a*b^2*c) c10))
    (Q3.qAdd ops (Q3.qScale ops (b^2*c^2) c11)
      (Q3.qAdd ops (Q3.qAdd ops (Q3.qScale ops (a*b^3) c12) (Q3.qScale ops (b^3*c) c13))
        (Q3.qScale ops (b^4) c14)))
  Q3.qAdd ops (Q3.qAdd ops s0 s1) s2
private def t3ChowDiffQ {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S) (a b c:ℤ):Q3 S :=
  Q3.qSub ops (Q3.qMul ops ctx (t3MColDetQ ops ctx a b c) (mkQ3Deg5 ops ctx (t3CwVec 0)))
    (Q3.qMul ops ctx (t3MColDetQ ops ctx 1 0 0) (t3ChowWQ ops ctx a b c))
private lemma map_t3ChowDiffQ {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S) (a b c:ℤ) :
    Q3.map φ (t3ChowDiffQ ops₁ ctx a b c)=t3ChowDiffQ ops₂ (Q3.mapCtx φ ctx) a b c:=by
  have hdet:∀ u v w:ℤ,Q3.map φ (t3MColDetQ ops₁ ctx u v w)=t3MColDetQ ops₂ (Q3.mapCtx φ ctx) u v w:=fun u v w=>by
    dsimp only[t3MColDetQ];simp only[Q3.bindQ3_eq ops₁ hφ.bind_eq₁,Q3.bindQ3_eq ops₂ hφ.bind_eq₂,map_q3Det4_zero30 hφ,Q3.map_zero hφ,Q3.map_qAdd hφ,Q3.map_qSub hφ,Q3.map_qNeg hφ,Q3.map_qMul hφ,Q3.map_qScale hφ,t3DenQ,t3E1zQ,t3E2zQ,t3E3zQ,t3E4zQ,t3A0Q,t3A1Q,t3A2Q,t3A3Q,t3A4Q,map_mkQ3Deg4 hφ]
  have hcw:Q3.map φ (t3ChowWQ ops₁ ctx a b c)=t3ChowWQ ops₂ (Q3.mapCtx φ ctx) a b c:=by
    simp only[t3ChowWQ,Q3.map_qAdd hφ,Q3.map_qScale hφ,map_mkQ3Deg5 hφ]
  simp only[t3ChowDiffQ,Q3.map_qSub hφ,Q3.map_qMul hφ,hdet,hcw,map_mkQ3Deg5 hφ]
private lemma eval_t3ChowDiffQ {R:Type u} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) (a b c:ℤ) :
    Q3.eval (t3ChowDiffQ (ringOps R) (Q3.mkCtx (ringOps R) y) a b c) x =
      (t3MCol (a:R) (b:R) (c:R) x y 1).det*t3DenW x y 1-(t3MCol (1:R) 0 0 x y 1).det*t3ChowW (a:R) (b:R) (c:R) x y 1:=by
  have hev_det:∀ u v w:ℤ,Q3.eval (t3MColDetQ (ringOps R) (Q3.mkCtx (ringOps R) y) u v w) x =
      (t3MCol (u:R) (v:R) (w:R) x y 1).det:=fun u v w=>by
    have hbind:∀ (t:Q3 R) {α:Type u} (f:Q3 R->α),Q3.bindQ3 (ringOps R) t f=f t :=
      fun t _ f=>Q3.bindQ3_eq (ringOps R) (fun _ _=>rfl) t f
    dsimp only[t3MColDetQ,q3Det4_zero30,q3Det3,t3MCol];rw[eval_q3Det4_zero30_aux];simp only[hbind,Q3.eval_zero,Q3.eval_qAdd,Q3.eval_qSub,Q3.eval_qNeg,Q3.eval_qMul hQ,Q3.eval_qScale,eval_t3DenQ hQ,eval_t3E1zQ hQ,eval_t3E2zQ hQ,eval_t3E3zQ hQ,eval_t3E4zQ hQ,eval_t3A0Q hQ,eval_t3A1Q hQ,eval_t3A2Q hQ,eval_t3A3Q hQ,eval_t3A4Q hQ,Int.cast_add];ring
  have hev_cw:Q3.eval (t3ChowWQ (ringOps R) (Q3.mkCtx (ringOps R) y) a b c) x =
      t3ChowW (a:R) (b:R) (c:R) x y 1:=by
    simp only[t3ChowWQ,Q3.eval_qAdd,Q3.eval_qScale,eval_mkQ3Deg5 hQ,t3ChowW,Int.cast_mul,Int.cast_pow];ring
  simp only[t3ChowDiffQ,Q3.eval_qSub,Q3.eval_qMul hQ,hev_det,hev_cw,eval_mkQ3Deg5 hQ,t3DenW,Int.cast_one,Int.cast_zero]
private lemma hasPow10_t3MColDetQ (a b c:ℤ)
    (ha:a.natAbs<= 10^1) (hab:(a+b).natAbs<= 10^1) (hac:(a+c).natAbs<= 10^1) :
    Q3.HasPow10 66 (t3MColDetQ pOps pCtx a b c):=by
  have hbind:∀ (t:Q3 (Polynomial ℤ)) {α:Type} (f:Q3 (Polynomial ℤ)->α),Q3.bindQ3 pOps t f=f t:=fun t _ f=>Q3.bindQ3_eq pOps (fun _ _=>rfl) t f
  dsimp only[t3MColDetQ];simp only[hbind];have hd:=hasPow10_t3DenQ;have he1:=hasPow10_t3E1zQ;have he2:=hasPow10_t3E2zQ;have he3:=hasPow10_t3E3zQ;have he4:=hasPow10_t3E4zQ;have ha0:=hasPow10_t3A0Q;have ha1:=hasPow10_t3A1Q;have ha2:=hasPow10_t3A2Q;have ha3:=hasPow10_t3A3Q;have ha4:=hasPow10_t3A4Q;have hq0:Q3.HasPow10 7 _:=((ha3.qScale a ha).qSub (ha0.qScale (a+b) hab)).mono (by decide)
  have hq1:Q3.HasPow10 7 _:=(((ha4.qScale a ha).qAdd (ha3.qScale (a+c) hac)).qSub (ha1.qScale (a+b) hab)).mono (by decide)
  have hq2:Q3.HasPow10 7 _:=((ha4.qScale (a+c) hac).qSub (ha2.qScale (a+b) hab)).mono (by decide)
  have hdq0:Q3.HasPow10 14 _:=(hd.qMul hq0).mono (by decide)
  have hdq1:Q3.HasPow10 14 _:=(hd.qMul hq1).mono (by decide)
  have hd2q0:Q3.HasPow10 21 _:=(hd.qMul hdq0).mono (by decide)
  have hdq1e1:Q3.HasPow10 21 _:=(hdq1.qMul he1).mono (by decide)
  have hdq1e2:Q3.HasPow10 21 _:=(hdq1.qMul he2).mono (by decide)
  have hdq1e3:Q3.HasPow10 21 _:=(hdq1.qMul he3).mono (by decide)
  have hdq1e4:Q3.HasPow10 21 _:=(hdq1.qMul he4).mono (by decide)
  have he1sq:Q3.HasPow10 12 _:=(he1.qMul he1).mono (by decide)
  have he1e2:Q3.HasPow10 12 _:=(he1.qMul he2).mono (by decide)
  have he1e3:Q3.HasPow10 12 _:=(he1.qMul he3).mono (by decide)
  have he1e4:Q3.HasPow10 12 _:=(he1.qMul he4).mono (by decide)
  have hde2:Q3.HasPow10 12 _:=(hd.qMul he2).mono (by decide)
  have hde3:Q3.HasPow10 12 _:=(hd.qMul he3).mono (by decide)
  have hde4:Q3.HasPow10 12 _:=(hd.qMul he4).mono (by decide)
  have hm02:Q3.HasPow10 15 _:=(hq2.qMul he4).qNeg.mono (by decide)
  have hm12:Q3.HasPow10 15 _:=(hq2.qMul he3).mono (by decide)
  have hm22:Q3.HasPow10 15 _:=(hdq0.qSub (hq2.qMul he2)).mono (by decide)
  have hm32:Q3.HasPow10 15 _:=(hdq1.qAdd (hq2.qMul he1)).mono (by decide)
  have hm03:Q3.HasPow10 25 _:=(hdq1e4.qNeg.qSub (hq2.qMul he1e4)).mono (by decide)
  have hm13:Q3.HasPow10 25 _:=(hdq1e3.qAdd (hq2.qMul (he1e3.qSub hde4))).mono (by decide)
  have hm23:Q3.HasPow10 25 _:=(hdq1e2.qNeg.qAdd (hq2.qMul (hde3.qSub he1e2))).mono (by decide)
  have hm33:Q3.HasPow10 25 _:=((hd2q0.qAdd hdq1e1).qAdd (hq2.qMul (he1sq.qSub hde2))).mono (by decide)
  exact (hasPow10_q3Det4_zero30 hq0 (Q3.HasPow10.zero.mono (by decide)) hm02 hm03
    hq1 hq0 hm12 hm13 hq2 hq1 hm22 hm23 hq2 hm32 hm33).mono (by decide)
private lemma hasPow10_t3ChowDiffQ (a b c:ℤ)
    (ha:a.natAbs<= 2) (hb:b.natAbs<= 2) (hc:c.natAbs<= 2) :
    Q3.HasPow10 86 (t3ChowDiffQ pOps pCtx a b c):=by
  have hdet1:=hasPow10_t3MColDetQ a b c (by omega) (by omega) (by omega)
  have hdet0:=hasPow10_t3MColDetQ 1 0 0 (by decide) (by decide) (by decide)
  have hcw5:∀ i:Fin 15,Q3.HasPow10 9 (mkQ3Deg5 pOps pCtx (t3CwVec i)):=fun i =>
    hasPow10_mkQ3Deg5 (t3CwVec i) 6 (by fin_cases i <;> decide)
  have hs:∀ (i:Fin 15) (k:ℤ),k.natAbs<= 10^2->Q3.HasPow10 11 (Q3.qScale pOps k (mkQ3Deg5 pOps pCtx (t3CwVec i))):=fun i k hk=>(hcw5 i).qScale k hk
  have hp:∀ u v:ℤ,u.natAbs<= 2->v.natAbs<= 2->(u*v).natAbs<= 4:=fun u v hu hv=>by
    rw[Int.natAbs_mul];exact Nat.mul_le_mul hu hv
  have ha2:(a^2).natAbs<= 4:=by rw[sq];exact hp a a ha ha
  have hb2:(b^2).natAbs<= 4:=by rw[sq];exact hp b b hb hb
  have hc2:(c^2).natAbs<= 4:=by rw[sq];exact hp c c hc hc
  have hq:∀ {x y:ℤ},x.natAbs<= 4->y.natAbs<= 4->(x*y).natAbs<= 10^2:=fun hx hy=>by
    rw[Int.natAbs_mul];exact (Nat.mul_le_mul hx hy).trans (by decide)
  have h3:∀ {x y:ℤ},x.natAbs<= 2->y.natAbs<= 2->(x^3*y).natAbs<= 10^2:=fun {x y} hx hy=>by
    rw[show x^3*y=(x*x)*(x*y) by ring];exact hq (hp x x hx hx) (hp x y hx hy)
  have h4:∀ {x:ℤ},x.natAbs<= 2->(x^4).natAbs<= 10^2:=fun {x} hx=>by
    rw[show x^4=(x*x)*(x*x) by ring];exact hq (hp x x hx hx) (hp x x hx hx)
  have h211:∀ {x y z:ℤ},x.natAbs<= 2->y.natAbs<= 2->z.natAbs<= 2->(x^2*y*z).natAbs<= 10^2:=fun {x y z} hx hy hz=>by
    rw[show x^2*y*z=(x*x)*(y*z) by ring];exact hq (hp x x hx hx) (hp y z hy hz)
  have hcw:Q3.HasPow10 17 (t3ChowWQ pOps pCtx a b c):=by
    dsimp only[t3ChowWQ]
    have hs0:Q3.HasPow10 14 _:=((((hs 0 (a^4) (h4 ha)).qAdd (hs 1 (a^3*c) (h3 ha hc))).qAdd (hs 2 (a^2*c^2) (hq ha2 hc2))).qAdd
      ((hs 3 (a*c^3) (by rw[mul_comm];exact h3 hc ha)).qAdd (hs 4 (c^4) (h4 hc)))).mono (by decide)
    have hs1:Q3.HasPow10 14 _:=(((hs 5 (a^3*b) (h3 ha hb)).qAdd (hs 6 (a^2*b*c) (h211 ha hb hc))).qAdd
      ((hs 7 (a*b*c^2) (by rw[show a*b*c^2=c^2*a*b by ring];exact h211 hc ha hb)).qAdd
       (hs 8 (b*c^3) (by rw[mul_comm];exact h3 hc hb)))).mono (by decide)
    have hs2:Q3.HasPow10 15 _:=(((hs 9 (a^2*b^2) (hq ha2 hb2)).qAdd
      (hs 10 (a*b^2*c) (by rw[show a*b^2*c=b^2*a*c by ring];exact h211 hb ha hc))).qAdd
      ((hs 11 (b^2*c^2) (hq hb2 hc2)).qAdd (((hs 12 (a*b^3) (by rw[mul_comm];exact h3 hb ha)).qAdd
        (hs 13 (b^3*c) (h3 hb hc))).qAdd (hs 14 (b^4) (h4 hb))))).mono (by decide)
    exact ((hs0.qAdd hs1).qAdd hs2).mono (by decide)
  exact ((hdet1.qMul (hcw5 0)).qSub (hdet0.qMul hcw)).mono (by decide)
private def checkT3ChowW14:Bool :=
  let pts:List (ℤ × ℤ × ℤ) :=
    [(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1),(2,1,0),(2,0,1),(0,2,1),(1,1,1),(1,1,-1),(1,-1,1)]
  let ctx:=Q3.mkCtx zOps (Int.ofNat (Nat.pow 10 86))
  pts.all fun p=>t3ChowDiffQ zOps ctx p.1 p.2.1 p.2.2 == Q3.zero zOps
private lemma checkT3ChowW14_true:checkT3ChowW14=true:=by decide
def IsQuartic3 {F:Type*} [CommRing F] (f:F->F->F->F):Prop :=
  ∃ c400 c301 c202 c103 c004 c310 c211 c112 c013 c220 c121 c022 c130 c031 c040:F,∀ a b c:F,f a b c =
      c400*a^4+c301*a^3*c+c202*a^2*c^2+c103*a*c^3+c004*c^4+c310*a^3*b+c211*a^2*b*c+c112*a*b*c^2+c013*b*c^3+c220*a^2*b^2+c121*a*b^2*c+c022*b^2*c^2+c130*a*b^3+c031*b^3*c+c040*b^4
private lemma isQuartic3_eq_zero_of_15 {F:Type*} [Field F] [CharZero F] {f:F->F->F->F}
    (hf:IsQuartic3 f)
    (h100:f 1 0 0=0) (h010:f 0 1 0=0) (h001:f 0 0 1=0)
    (h110:f 1 1 0=0) (h1m10:f 1 (-1) 0=0)
    (h101:f 1 0 1=0) (h10m1:f 1 0 (-1)=0)
    (h011:f 0 1 1=0) (h01m1:f 0 1 (-1)=0)
    (h210:f 2 1 0=0) (h201:f 2 0 1=0) (h021:f 0 2 1=0)
    (h111:f 1 1 1=0) (h11m1:f 1 1 (-1)=0) (h1m11:f 1 (-1) 1=0) :
    ∀ a b c:F,f a b c=0:=by
  rcases hf with ⟨c400,c301,c202,c103,c004,c310,c211,c112,c013,c220,c121,c022,c130,c031,c040,h⟩
  simp only[h] at h100 h010 h001 h110 h1m10 h101 h10m1 h011 h01m1 h210 h201 h021 h111 h11m1 h1m11;have h6:(6:F)≠0:=by norm_num
  have hc400:c400=0:=by linear_combination h100
  have hc004:c004=0:=by linear_combination h001
  have hc040:c040=0:=by linear_combination h010
  have hc301:c301=0:=mul_left_cancel₀ h6 (by linear_combination -12*h100+3*h001-3*h101-h10m1+h201)
  have hc202:c202=0:=mul_left_cancel₀ h6 (by linear_combination -6*h100-6*h001+3*h101+3*h10m1)
  have hc103:c103=0:=mul_left_cancel₀ h6 (by linear_combination 12*h100-3*h001+6*h101-2*h10m1-h201)
  have hc310:c310=0:=mul_left_cancel₀ h6 (by linear_combination -12*h100+3*h010-3*h110-h1m10+h210)
  have hc220:c220=0:=mul_left_cancel₀ h6 (by linear_combination -6*h100-6*h010+3*h110+3*h1m10)
  have hc130:c130=0:=mul_left_cancel₀ h6 (by linear_combination 12*h100-3*h010+6*h110-2*h1m10-h210)
  have hc013:c013=0:=mul_left_cancel₀ h6 (by linear_combination 12*h010-3*h001+6*h011-2*h01m1-h021)
  have hc022:c022=0:=mul_left_cancel₀ h6 (by linear_combination -6*h010-6*h001+3*h011+3*h01m1)
  have hc031:c031=0:=mul_left_cancel₀ h6 (by linear_combination -12*h010+3*h001-3*h011-h01m1+h021)
  have hc211:c211=0:=mul_left_cancel₀ h6 (by
    linear_combination -6*h100-6*h010-6*h001+3*h110+3*h1m10+3*h101+3*h10m1+6*h01m1-3*h11m1-3*h1m11)
  have hc112:c112=0:=mul_left_cancel₀ h6 (by
    linear_combination 6*h100+6*h010+6*h001-6*h110-3*h101-3*h10m1-3*h011-3*h01m1+3*h111+3*h11m1)
  have hc121:c121=0:=mul_left_cancel₀ h6 (by
    linear_combination 6*h100+6*h010+6*h001-3*h110-3*h1m10-6*h101-3*h011-3*h01m1+3*h111+3*h1m11)
  intro a b c;rw[h,hc400,hc301,hc202,hc103,hc004,hc310,hc211,hc112,hc013,hc220,hc121,hc022,hc130,hc031,hc040];ring
private lemma isQuartic3_mul4 {F:Type*} [CommRing F] {f1 f2 f3 f4:F->F->F->F}
    (h1:IsLin3 f1) (h2:IsLin3 f2) (h3:IsLin3 f3) (h4:IsLin3 f4) :
    IsQuartic3 (fun a b c=>f1 a b c*f2 a b c*f3 a b c*f4 a b c):=by
  have hmul:∀ {f g:F->F->F->F},IsLin3 f->IsLin3 g->∃ c200 c110 c101 c020 c011 c002:F,∀ a b c:F,f a b c*g a b c =
        c200*a^2+c110*a*b+c101*a*c+c020*b^2+c011*b*c+c002*c^2:=by
    intro f g ⟨u1,u2,u3,hu⟩ ⟨v1,v2,v3,hv⟩;exact ⟨u1*v1,u1*v2+u2*v1,u1*v3+u3*v1,u2*v2,u2*v3+u3*v2,u3*v3,fun a b c=>by rw[hu,hv];ring⟩
  obtain ⟨p200,p110,p101,p020,p011,p002,hp⟩:=hmul h1 h2;obtain ⟨q200,q110,q101,q020,q011,q002,hq⟩:=hmul h3 h4
  refine ⟨p200*q200,p200*q101+p101*q200,p200*q002+p101*q101+p002*q200,p101*q002+p002*q101,p002*q002,p200*q110+p110*q200,p200*q011+p110*q101+p101*q110+p011*q200,p110*q002+p101*q011+p011*q101+p002*q110,p011*q002+p002*q011,p200*q020+p110*q110+p020*q200,p110*q011+p101*q020+p020*q101+p011*q110,p020*q002+p011*q011+p002*q020,p110*q020+p020*q110,
    p020*q011+p011*q020,p020*q020,fun a b c=>?_⟩
  dsimp only;rw[mul_assoc,hp,hq];ring
private lemma isQuartic3_add {F:Type*} [CommRing F] {f g:F->F->F->F}
    (hf:IsQuartic3 f) (hg:IsQuartic3 g):IsQuartic3 (fun a b c=>f a b c+g a b c):=by
  rcases hf with ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12,u13,u14,hu⟩
  rcases hg with ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,hv⟩
  exact ⟨u0+v0,u1+v1,u2+v2,u3+v3,u4+v4,u5+v5,u6+v6,u7+v7,u8+v8,u9+v9,u10+v10,u11+v11,u12+v12,u13+v13,u14+v14,fun a b c=>by dsimp only;rw[hu,hv];ring⟩
private lemma isQuartic3_sub {F:Type*} [CommRing F] {f g:F->F->F->F}
    (hf:IsQuartic3 f) (hg:IsQuartic3 g):IsQuartic3 (fun a b c=>f a b c-g a b c):=by
  rcases hf with ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12,u13,u14,hu⟩
  rcases hg with ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,hv⟩
  exact ⟨u0-v0,u1-v1,u2-v2,u3-v3,u4-v4,u5-v5,u6-v6,u7-v7,u8-v8,u9-v9,u10-v10,u11-v11,u12-v12,u13-v13,u14-v14,fun a b c=>by dsimp only;rw[hu,hv];ring⟩
private lemma isQuartic3_scale {F:Type*} [CommRing F] (k:F) {f:F->F->F->F}
    (hf:IsQuartic3 f):IsQuartic3 (fun a b c=>f a b c*k):=by
  rcases hf with ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12,u13,u14,hu⟩
  exact ⟨u0*k,u1*k,u2*k,u3*k,u4*k,u5*k,u6*k,u7*k,u8*k,u9*k,u10*k,u11*k,u12*k,u13*k,u14*k,fun a b c=>by dsimp only;rw[hu];ring⟩
private lemma isLin3_add {F:Type*} [CommRing F] {f g:F->F->F->F} (hf:IsLin3 f) (hg:IsLin3 g) :
    IsLin3 (fun u v w=>f u v w+g u v w) :=
  let ⟨a1,b1,c1,h1⟩:=hf;let ⟨a2,b2,c2,h2⟩:=hg;⟨a1+a2,b1+b2,c1+c2,fun u v w=>by dsimp;rw[h1,h2];ring⟩
private lemma isLin3_sub {F:Type*} [CommRing F] {f g:F->F->F->F} (hf:IsLin3 f) (hg:IsLin3 g) :
    IsLin3 (fun u v w=>f u v w-g u v w) :=
  let ⟨a1,b1,c1,h1⟩:=hf;let ⟨a2,b2,c2,h2⟩:=hg;⟨a1-a2,b1-b2,c1-c2,fun u v w=>by dsimp;rw[h1,h2];ring⟩
private lemma isLin3_scaleL {F:Type*} [CommRing F] (k:F) {f:F->F->F->F} (hf:IsLin3 f) :
    IsLin3 (fun u v w=>k*f u v w) :=
  let ⟨a,b,c,h⟩:=hf;⟨k*a,k*b,k*c,fun u v w=>by dsimp;rw[h];ring⟩
private lemma isLin3_scaleR {F:Type*} [CommRing F] {f:F->F->F->F} (hf:IsLin3 f) (k:F) :
    IsLin3 (fun u v w=>f u v w*k) :=
  let ⟨a,b,c,h⟩:=hf;⟨a*k,b*k,c*k,fun u v w=>by dsimp;rw[h];ring⟩
private lemma isLin3_neg {F:Type*} [CommRing F] {f:F->F->F->F} (hf:IsLin3 f) :
    IsLin3 (fun u v w=>-f u v w) :=
  let ⟨a,b,c,h⟩:=hf;⟨-a,-b,-c,fun u v w=>by dsimp;rw[h];ring⟩
theorem t3_chowW_det_eq_aff {F:Type*} [Field F] [CharZero F] {x y:F} (hQ:qfPoly x y 1=0)
    (a b c:F) :
    (t3MCol a b c x y 1).det*t3DenW x y 1 =
      (t3MCol 1 0 0 x y 1).det*t3ChowW a b c x y 1:=by
  have hpt:∀ u v w:ℤ,u.natAbs<= 2->v.natAbs<= 2->w.natAbs<= 2->(t3ChowDiffQ zOps (Q3.mkCtx zOps (Int.ofNat (Nat.pow 10 86))) u v w == Q3.zero zOps)=true->(t3MCol (u:F) (v:F) (w:F) x y 1).det*t3DenW x y 1-(t3MCol (1:F) 0 0 x y 1).det*t3ChowW (u:F) (v:F) (w:F) x y 1=0:=fun u v w hu hv hw hck=>by
    have hpoly0:t3ChowDiffQ pOps pCtx u v w=Q3.zero pOps :=
      Q3.poly_eq_zero_of_kronecker (t3ChowDiffQ pOps pCtx u v w)
        (fun k=>t3ChowDiffQ zOps (Q3.mkCtx zOps k) u v w)
        (fun k=>by
          rw[map_t3ChowDiffQ (ringOpsHom_evalZ k) pCtx];simpa using congrArg (fun ctx=>t3ChowDiffQ zOps ctx u v w) (Q3.mapCtx_mkCtx (ringOpsHom_evalZ k) Polynomial.X))
        86 (hasPow10_t3ChowDiffQ u v w hu hv hw) hck
    let φ:=Polynomial.eval₂RingHom (Int.castRingHom F) y;have hm:=congrArg (Q3.map φ) hpoly0;rw[map_t3ChowDiffQ (ringOpsHom_of_ringHom φ) pCtx,Q3.map_zero (ringOpsHom_of_ringHom φ),show Q3.mapCtx φ pCtx=Q3.mkCtx (ringOps F) y by simpa[φ] using Q3.mapCtx_mkCtx (ringOpsHom_of_ringHom φ) Polynomial.X] at hm
    have hev:=congrArg (fun q=>Q3.eval q x) hm
    rw[eval_t3ChowDiffQ hQ,Q3.eval_zero] at hev;exact hev
  have h14:=checkT3ChowW14_true;simp only[checkT3ChowW14,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at h14;rcases h14 with ⟨h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14'⟩
  have hdet_q:IsQuartic3 (fun u v w:F=>(t3MCol u v w x y 1).det):=by
    let d:=t3Den x y 1;let e1:=t3E1z x y 1;let e2:=t3E2z x y 1;let e3:=t3E3z x y 1;let e4:=t3E4z x y 1;let a0:=t3A0 x y 1;let a1:=t3A1 x y 1;let a2:=t3A2 x y 1;let a3:=t3A3 x y 1;let a4:=t3A4 x y 1;have hl0:IsLin3 (fun u v _w:F=>u*a3-(u+v)*a0):=⟨a3-a0,-a0,0,fun _ _ _=>by ring⟩
    have hl1:IsLin3 (fun u v w:F=>u*a4+(u+w)*a3-(u+v)*a1):=⟨a4+a3-a1,-a1,a3,fun _ _ _=>by ring⟩
    have hl2:IsLin3 (fun u v w:F=>(u+w)*a4-(u+v)*a2):=⟨a4-a2,-a2,a4,fun _ _ _=>by ring⟩
    have hz0:IsLin3 (fun _ _ _:F=>(0:F)):=⟨0,0,0,fun _ _ _=>by ring⟩
    have hm02:=isLin3_scaleR (isLin3_neg hl2) e4;have hm12:=isLin3_scaleR hl2 e3;have hm22:=isLin3_sub (isLin3_scaleL d hl0) (isLin3_scaleR hl2 e2);have hm32:=isLin3_add (isLin3_scaleL d hl1) (isLin3_scaleR hl2 e1);have hm03:=isLin3_sub (isLin3_scaleR (isLin3_scaleL (-d) hl1) e4) (isLin3_scaleR (isLin3_scaleR hl2 e1) e4);have hm13:=isLin3_add (isLin3_scaleR (isLin3_scaleL d hl1) e3) (isLin3_scaleR hl2 (e1*e3-d*e4))
    have hm23:=isLin3_add (isLin3_scaleR (isLin3_scaleL (-d) hl1) e2) (isLin3_scaleR hl2 (d*e3-e1*e2));have hm33:=isLin3_add (isLin3_add (isLin3_scaleL (d^2) hl0) (isLin3_scaleR (isLin3_scaleL d hl1) e1)) (isLin3_scaleR hl2 (e1^2-d*e2))
    have hq3:∀ {r0 s0 s1 s2 t0 t1 t2 u0 u1 u2:F->F->F->F},IsLin3 r0->IsLin3 s0->IsLin3 s1->IsLin3 s2->IsLin3 t0->IsLin3 t1->IsLin3 t2->IsLin3 u0->IsLin3 u1->IsLin3 u2->IsQuartic3 (fun u v w=>r0 u v w*(s0 u v w*(t1 u v w*u2 u v w-t2 u v w*u1 u v w)-s1 u v w*(t0 u v w*u2 u v w-t2 u v w*u0 u v w)+s2 u v w*(t0 u v w*u1 u v w-t1 u v w*u0 u v w))) :=
      fun hr0 hs0 hs1 hs2 ht0 ht1 ht2 hu0 hu1 hu2=>by
        rcases isQuartic3_add (isQuartic3_sub
          (isQuartic3_sub (isQuartic3_mul4 hr0 hs0 ht1 hu2) (isQuartic3_mul4 hr0 hs0 ht2 hu1))
          (isQuartic3_sub (isQuartic3_mul4 hr0 hs1 ht0 hu2) (isQuartic3_mul4 hr0 hs1 ht2 hu0)))
          (isQuartic3_sub (isQuartic3_mul4 hr0 hs2 ht0 hu1) (isQuartic3_mul4 hr0 hs2 ht1 hu0)) with
          ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,hc⟩
        exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,fun u v w=>by dsimp only;rw[←hc];ring⟩
    rcases isQuartic3_add (isQuartic3_sub
      (hq3 hl0 hl0 hm12 hm13 hl1 hm22 hm23 hl2 hm32 hm33)
      (hq3 hl1 hz0 hm02 hm03 hl1 hm22 hm23 hl2 hm32 hm33))
      (hq3 hl2 hz0 hm02 hm03 hl0 hm12 hm13 hl2 hm32 hm33) with
      ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,hsum⟩
    refine ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,fun u v w=>?_⟩
    dsimp only[t3MCol];rw[eval_q3Det4_zero30_aux];convert hsum u v w using 1
  have hcw_q:IsQuartic3 (fun u v w:F=>(t3MCol 1 0 0 x y 1).det*t3ChowW u v w x y 1):=by
    let k:=(t3MCol 1 0 0 x y 1).det
    exact ⟨k*evalDeg5 (t3CwVec 0) x y 1,k*evalDeg5 (t3CwVec 1) x y 1,k*evalDeg5 (t3CwVec 2) x y 1,k*evalDeg5 (t3CwVec 3) x y 1,k*evalDeg5 (t3CwVec 4) x y 1,k*evalDeg5 (t3CwVec 5) x y 1,k*evalDeg5 (t3CwVec 6) x y 1,k*evalDeg5 (t3CwVec 7) x y 1,k*evalDeg5 (t3CwVec 8) x y 1,k*evalDeg5 (t3CwVec 9) x y 1,k*evalDeg5 (t3CwVec 10) x y 1,k*evalDeg5 (t3CwVec 11) x y 1,k*evalDeg5 (t3CwVec 12) x y 1,k*evalDeg5 (t3CwVec 13) x y 1,k*evalDeg5 (t3CwVec 14) x y 1,
      fun u v w=>by dsimp only[k,t3ChowW];ring⟩
  have hdiff_q:=isQuartic3_sub (isQuartic3_scale (t3DenW x y 1) hdet_q) hcw_q;have h100:(t3MCol (1:F) 0 0 x y 1).det*t3DenW x y 1-(t3MCol (1:F) 0 0 x y 1).det*t3ChowW 1 0 0 x y 1=0:=by simp only[t3ChowW,t3DenW];ring
  exact sub_eq_zero.mp (isQuartic3_eq_zero_of_15 hdiff_q h100
    (by simpa using hpt 0 1 0 (by decide) (by decide) (by decide) h01)
    (by simpa using hpt 0 0 1 (by decide) (by decide) (by decide) h02)
    (by simpa using hpt 1 1 0 (by decide) (by decide) (by decide) h03)
    (by simpa using hpt 1 (-1) 0 (by decide) (by decide) (by decide) h04)
    (by simpa using hpt 1 0 1 (by decide) (by decide) (by decide) h05)
    (by simpa using hpt 1 0 (-1) (by decide) (by decide) (by decide) h06)
    (by simpa using hpt 0 1 1 (by decide) (by decide) (by decide) h07)
    (by simpa using hpt 0 1 (-1) (by decide) (by decide) (by decide) h08)
    (by simpa using hpt 2 1 0 (by decide) (by decide) (by decide) h09)
    (by simpa using hpt 2 0 1 (by decide) (by decide) (by decide) h10)
    (by simpa using hpt 0 2 1 (by decide) (by decide) (by decide) h11)
    (by simpa using hpt 1 1 1 (by decide) (by decide) (by decide) h12)
    (by simpa using hpt 1 1 (-1) (by decide) (by decide) (by decide) h13)
    (by simpa using hpt 1 (-1) 1 (by decide) (by decide) (by decide) h14') a b c)
noncomputable def evAffPtAlg {F L:Type*} [Field F] [Field L] [Algebra F L]
    (a b:L) (hQ:qfPoly a b 1=0):QfAffRing F →ₐ[F] L where
  toRingHom:=(evAffPt a b hQ).toRingHom.comp (mapAff (algebraMap F L))
  commutes' c:=by
    change evAffPt a b hQ (mapAff (algebraMap F L) (algebraMap F (QfAffRing F) c))=algebraMap F L c;rw[mapAff_algebraMap,AlgHom.commutes];rfl
lemma evAffPtAlg_affX {F L:Type*} [Field F] [Field L] [Algebra F L]
    (a b:L) (hQ:qfPoly a b 1=0):evAffPtAlg (F:=F) a b hQ (affX F)=a:=by
  change evAffPt a b hQ (mapAff (algebraMap F L) (affX F))=a;rw[mapAff_affX,evAffPt_affX]
lemma evAffPtAlg_affY {F L:Type*} [Field F] [Field L] [Algebra F L]
    (a b:L) (hQ:qfPoly a b 1=0):evAffPtAlg (F:=F) a b hQ (affY F)=b:=by
  change evAffPt a b hQ (mapAff (algebraMap F L) (affY F))=b;rw[mapAff_affY,evAffPt_affY]
lemma evAffPtAlg_toAffFunc {F L:Type*} [Field F] [Field L] [Algebra F L]
    (a b:L) (hQ:qfPoly a b 1=0) (d:ℕ) (f:V d F) :
    evAffPtAlg (F:=F) a b hQ (toAffFunc d f)=evalV d (mapV d (algebraMap F L) f) a b 1:=by
  rw[toAffFunc_apply,map_sum,evalV];refine Finset.sum_congr rfl fun m _=>?_
  simp only[map_mul,map_pow,evAffPtAlg_affX,evAffPtAlg_affY,Algebra.smul_def,AlgHom.commutes,mapV,one_pow,mul_one,mul_assoc]
noncomputable def mkFinPlaceOfSurjAlgHom {F L:Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (φ:QfAffRing F →ₐ[F] L) (hsurj:Function.Surjective φ):Place F :=
  let I:Ideal (QfAffRing F):=RingHom.ker φ.toRingHom
  have hmax:I.IsMaximal:=by
    have heq:=(Ideal.quotientKerAlgEquivOfSurjective hsurj).toRingEquiv;exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mpr (heq.toMulEquiv.isField (Field.toIsField L))
  have hne:I≠⊥:=fun hbot=>by
    have hinj:Function.Injective φ:=(RingHom.injective_iff_ker_eq_bot (f:=φ.toRingHom)).mpr hbot
    have hfin_aff:FiniteDimensional F (QfAffRing F) :=
      Module.Finite.of_injective φ.toLinearMap hinj
    have hne_q:qfPolyY F≠0:=fun h0=>by
      have hm:=qfPolyY_monic F;rw[h0] at hm;simp at hm
    have hof_inj:Function.Injective (AdjoinRoot.of (qfPolyY F)) :=
      AdjoinRoot.of.injective_of_degree_ne_zero (by rw[Polynomial.degree_eq_natDegree hne_q,qfPolyY_natDegree];decide)
    have hfin_poly:FiniteDimensional F (Polynomial F) :=
      Module.Finite.of_injective (IsScalarTower.toAlgHom F (Polynomial F) (QfAffRing F)).toLinearMap hof_inj
    have:Finite ℕ:=Module.Finite.finite_basis (Polynomial.basisMonomials F);exact not_finite ℕ
  Place.fin ⟨I,hmax.isPrime,hne⟩
lemma placeDeg_mkFinPlaceOfSurjAlgHom {F L:Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (φ:QfAffRing F →ₐ[F] L) (hsurj:Function.Surjective φ) :
    placeDeg (mkFinPlaceOfSurjAlgHom φ hsurj)=Module.finrank F L:=by
  change Module.finrank F (QfAffRing F ⧸ RingHom.ker φ.toRingHom)=Module.finrank F L;exact LinearEquiv.finrank_eq (Ideal.quotientKerAlgEquivOfSurjective hsurj).toLinearEquiv
lemma mem_support_divHom_mkFinPlace {F L:Type*} [Field F] [Field L] [Algebra F L]
    [Fact ((13:F)≠0)] [FiniteDimensional F L] {a b:L} (hQ:qfPoly a b 1=0)
    (hsurj:Function.Surjective (evAffPtAlg (F:=F) a b hQ))
    {d:ℕ} {f:V d F} (hf:f≠0) (hev:evalV d (mapV d (algebraMap F L) f) a b 1=0) :
    mkFinPlaceOfSurjAlgHom (evAffPtAlg (F:=F) a b hQ) hsurj∈(divHom d f hf).support:=by
  set φ:=evAffPtAlg (F:=F) a b hQ
  set w:IsDedekindDomain.HeightOneSpectrum (QfAffRing F) :=
    ⟨RingHom.ker φ.toRingHom,_,_⟩
  have hmem:toAffFunc d f∈w.asIdeal:=by
    change φ (toAffFunc d f)=0;rw[evAffPtAlg_toAffFunc];exact hev
  have hne_aff:toAffFunc d f≠0:=fun h0=>hf (toFuncField_injective d (by
    rw[map_zero];change algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d f)=0;rw[h0,map_zero]))
  have hord:ordAt (Place.fin w) (toFuncFieldUnit d f hf) =
      (multiplicity w.asIdeal (Ideal.span ({toAffFunc d f}:Set (QfAffRing F))):ℤ):=by
    have hu:toFuncFieldUnit d f hf=Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d f))
        (by intro h0;exact hne_aff (affToFuncField_injective F (by rwa[map_zero]))):=Units.ext rfl
    rw[hu];exact ordAt_fin_algebraMap w hne_aff
  have hdvd:w.asIdeal ∣ Ideal.span ({toAffFunc d f}:Set (QfAffRing F)) :=
    Ideal.dvd_iff_le.mpr (w.asIdeal.span_singleton_le_iff_mem.mpr hmem)
  have hfin:FiniteMultiplicity w.asIdeal (Ideal.span ({toAffFunc d f}:Set (QfAffRing F))) :=
    FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hne_aff)
  have hpos:1<= multiplicity w.asIdeal (Ideal.span ({toAffFunc d f}:Set (QfAffRing F))) :=
    hfin.le_multiplicity_of_pow_dvd (by simpa using hdvd)
  change Place.fin w∈(divHom d f hf).support;rw[Finsupp.mem_support_iff];simp only[divHom,Finsupp.add_apply,divFuncRaw_apply,Finsupp.smul_apply,H_Z_apply_fin,smul_zero,add_zero];rw[hord];omega
noncomputable def resAtPt (P:QfPoint ℚ):placeValRing (ptPlace P) →ₐ[ℚ] ℚ :=
  Classical.choose (exists_res_algHom (IsLocalRing.maximalIdeal (placeValRing (ptPlace P))) inferInstance
    (by rw[finrank_placeValRing_quot,placeDeg_ptPlace]))
lemma resAtPt_ker (P:QfPoint ℚ) :
    RingHom.ker (resAtPt P).toRingHom=IsLocalRing.maximalIdeal (placeValRing (ptPlace P)) :=
  Classical.choose_spec (exists_res_algHom (IsLocalRing.maximalIdeal (placeValRing (ptPlace P))) inferInstance
    (by rw[finrank_placeValRing_quot,placeDeg_ptPlace]))
lemma resAtPt_surj (P:QfPoint ℚ):Function.Surjective (resAtPt P).toRingHom:=fun q =>
  ⟨algebraMap ℚ (placeValRing (ptPlace P)) q,(resAtPt P).commutes q⟩
private lemma toFuncField_linFormV1 (u w t:ℚ) :
    toFuncField 1 (linFormV1 u w t) =
      algebraMap ℚ (QfFuncField ℚ) u*affXK ℚ+algebraMap ℚ (QfFuncField ℚ) w*affYK ℚ+algebraMap ℚ (QfFuncField ℚ) t:=by
  rw[toFuncField_eq_evalV]
  have hmap:∀ (g:ℚ →+* QfFuncField ℚ),mapV 1 g (linFormV1 u w t)=linFormV1 (g u) (g w) (g t):=fun g=>by
    ext m;simp[mapV,linFormV1,monToV]
  rw[hmap,evalV_linFormV1 _ _ _ _ _ _ (qfPoly_affXK_affYK ℚ),mul_one];congr 1
  · congr 1 <;> [congr 1;congr 1] <;> exact RingHom.congr_fun (Subsingleton.elim _ _) _
  · exact RingHom.congr_fun (Subsingleton.elim _ _) _
lemma resAtPt_aff {a b:ℚ} (hQ:qfPoly a b 1=0) :
    let P:=mkAffPt a b hQ
    ∃ (hx:affXK ℚ∈placeValRing (ptPlace P)) (hy:affYK ℚ∈placeValRing (ptPlace P)),resAtPt P ⟨affXK ℚ,hx⟩=a/\resAtPt P ⟨affYK ℚ,hy⟩=b:=by
  intro P;set v:=ptPlace P
  have hZ_ne:linFormV1 (0:ℚ) 0 1≠0:=fun h0=>by
    have:=congrFun h0 ⟨(0,0,1),by decide⟩;simp[linFormV1,monToV,redMonCoeff] at this
  have hY_ne:linFormV1 (0:ℚ) 1 0≠0:=fun h0=>by
    have:=congrFun h0 ⟨(0,1,0),by decide⟩;simp[linFormV1,monToV,redMonCoeff] at this
  have hZ0:divHom 1 (linFormV1 (0:ℚ) 0 1) hZ_ne v=0 :=
    le_antisymm (not_lt.mp fun hp=>one_ne_zero (α:=ℚ) (by
      have:=(divHom_ptPlace_pos_iff 1 _ hZ_ne a b (1:ℚ) (Or.inr (Or.inr one_ne_zero)) hQ).mp hp;rw[evalV_linFormV1 (0:ℚ) 0 1 a b 1 hQ] at this;simp at this)) (divHom_nonneg 1 _ hZ_ne _)
  have hmem_of:∀ (u w t:ℚ) (hL:linFormV1 u w t≠0),algebraMap ℚ (QfFuncField ℚ) u*affXK ℚ+algebraMap ℚ (QfFuncField ℚ) w*affYK ℚ+algebraMap ℚ (QfFuncField ℚ) t∈placeValRing v:=fun u w t hL=>mem_valRing_of_HasOrdGe fun hne=>by
    have hu:Units.mk0 _ hne=toFuncFieldUnit 1 (linFormV1 u w t) hL/toFuncFieldUnit 1 _ hZ_ne :=
      Units.ext (by change _=toFuncField 1 _/toFuncField 1 _;rw[toFuncField_linFormV1,toFuncField_linFormV1];simp)
    rw[hu,ordAt_div];have h2:=divHom_nonneg 1 (linFormV1 u w t) hL v;simp only[divHom,Finsupp.add_apply,divFuncRaw_apply,Finsupp.zero_apply] at hZ0 h2;omega
  have hx:affXK ℚ∈placeValRing v:=by simpa using hmem_of 1 0 0 linFormV1_100_ne_zero
  have hy:affYK ℚ∈placeValRing v:=by simpa using hmem_of 0 1 0 hY_ne
  have hcoord:∀ (u w t:ℚ) (hL:linFormV1 u w t≠0) (f:QfFuncField ℚ) (hf:f∈placeValRing v) (c:ℚ),f-algebraMap ℚ (QfFuncField ℚ) c=algebraMap ℚ (QfFuncField ℚ) u*affXK ℚ+algebraMap ℚ (QfFuncField ℚ) w*affYK ℚ+algebraMap ℚ (QfFuncField ℚ) t->u*a+w*b+t=0->resAtPt P ⟨f,hf⟩=c:=fun u w t hL f hf c hfeq h0=>by
    have hord1:HasOrdGe v (f-algebraMap ℚ (QfFuncField ℚ) c) 1:=fun hne=>by
      have hu:Units.mk0 (f-algebraMap ℚ (QfFuncField ℚ) c) hne =
          toFuncFieldUnit 1 (linFormV1 u w t) hL/toFuncFieldUnit 1 _ hZ_ne:=by
        apply Units.ext;change f-algebraMap ℚ (QfFuncField ℚ) c=toFuncField 1 _/toFuncField 1 _;rw[hfeq,toFuncField_linFormV1,toFuncField_linFormV1];simp
      rw[hu,ordAt_div]
      have hpos1:0< divHom 1 (linFormV1 u w t) hL v :=
        (divHom_ptPlace_pos_iff 1 _ hL a b (1:ℚ) (Or.inr (Or.inr one_ne_zero)) hQ).mpr
          (by rw[evalV_linFormV1 _ _ _ _ _ _ hQ,mul_one];exact h0)
      simp only[divHom,Finsupp.add_apply,divFuncRaw_apply] at hZ0 hpos1;omega
    have hval_sub:((⟨f,hf⟩:placeValRing v)-algebraMap ℚ (placeValRing v) c).val =
        f-algebraMap ℚ (QfFuncField ℚ) c:=by
      change f-((placeValRing v).subtype.comp (algebraMap ℚ (placeValRing v))) c=_;congr 1;exact RingHom.congr_fun (Subsingleton.elim _ _) c
    have hord_val:HasOrdGe v ((⟨f,hf⟩:placeValRing v)-algebraMap ℚ (placeValRing v) c).val 1 :=
      hval_sub.symm▸hord1
    have hm:(⟨f,hf⟩:placeValRing v)-algebraMap ℚ (placeValRing v) c∈IsLocalRing.maximalIdeal (placeValRing v):=by
      by_cases hsub0:f-algebraMap ℚ (QfFuncField ℚ) c=0
      · rw[show (⟨f,hf⟩:placeValRing v)-algebraMap ℚ (placeValRing v) c=0 from Subtype.ext (hval_sub.trans hsub0)]
        exact Ideal.zero_mem _
      · exact (mem_maximalIdeal_placeValRing_iff v _).mpr (Or.inr ⟨hval_sub.symm▸hsub0,hord_val _⟩)
    have hker0:resAtPt P (⟨f,hf⟩-algebraMap ℚ (placeValRing v) c)=0 :=
      (RingHom.mem_ker (f:=(resAtPt P).toRingHom)).mp (by rw[resAtPt_ker];exact hm)
    rw[map_sub,AlgHom.commutes] at hker0;exact sub_eq_zero.mp hker0
  refine ⟨hx,hy,hcoord 1 0 (-a) (fun h0=>by have:=congrFun h0 ⟨(1,0,0),by decide⟩;simp[linFormV1,monToV,redMonCoeff] at this) _ hx a (by simp[sub_eq_add_neg]) (by ring),hcoord 0 1 (-b) (fun h0=>by have:=congrFun h0 ⟨(0,1,0),by decide⟩;simp[linFormV1,monToV,redMonCoeff] at this) _ hy b (by simp[sub_eq_add_neg]) (by ring)⟩
noncomputable def q4K:Polynomial (QfFuncField ℚ) :=
  Polynomial.C (t3Den (affXK ℚ) (affYK ℚ) 1)*Polynomial.X^4-Polynomial.C (t3E1z (affXK ℚ) (affYK ℚ) 1)*Polynomial.X^3+Polynomial.C (t3E2z (affXK ℚ) (affYK ℚ) 1)*Polynomial.X^2-Polynomial.C (t3E3z (affXK ℚ) (affYK ℚ) 1)*Polynomial.X+Polynomial.C (t3E4z (affXK ℚ) (affYK ℚ) 1)
private lemma map_t3_polys_P4 {A B:Type*} [CommRing A] [CommRing B] (f:A →+* B) (x y:A) :
    f (t3Den x y 1)=t3Den (f x) (f y) 1/\f (t3E1z x y 1)=t3E1z (f x) (f y) 1/\f (t3E2z x y 1)=t3E2z (f x) (f y) 1/\f (t3E3z x y 1)=t3E3z (f x) (f y) 1/\f (t3E4z x y 1)=t3E4z (f x) (f y) 1/\f (t3A0 x y 1)=t3A0 (f x) (f y) 1/\f (t3A1 x y 1)=t3A1 (f x) (f y) 1/\f (t3A2 x y 1)=t3A2 (f x) (f y) 1/\f (t3A3 x y 1)=t3A3 (f x) (f y) 1/\f (t3A4 x y 1)=t3A4 (f x) (f y) 1:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[t3Den,t3E1z,t3E2z,t3E3z,t3E4z,t3A0,t3A1,t3A2,t3A3,t3A4,map_add,map_sub,map_neg,map_mul,map_pow,map_one,map_ofNat]
private lemma t3_at_P4 :
    t3Den (1:ℚ) 1 1=1210/\t3E1z (1:ℚ) 1 1=2860/\t3E2z (1:ℚ) 1 1=1980/\t3E3z (1:ℚ) 1 1=550/\t3E4z (1:ℚ) 1 1=55/\t3A3 (1:ℚ) 1 1=-21/\t3A4 (1:ℚ) 1 1=42/\(t3MCol (1:ℚ) 0 0 1 1 1).det=-454871562279750:=by
  refine ⟨by norm_num [t3Den],by norm_num [t3E1z],by norm_num [t3E2z],by norm_num [t3E3z],by norm_num [t3E4z],by norm_num [t3A3],by norm_num [t3A4],?_⟩
  simp only[t3MCol];rw[eval_q3Det4_zero30_aux];norm_num [t3Den,t3E1z,t3E2z,t3E3z,t3E4z,t3A0,t3A1,t3A2,t3A3,t3A4]
private lemma map_t3MCol100_det {A B:Type*} [CommRing A] [CommRing B] (f:A →+* B) (u v:A) :
    f (t3MCol 1 0 0 u v 1).det=(t3MCol 1 0 0 (f u) (f v) 1).det:=by
  have hm:=map_t3_polys_P4 f u v;simp only[t3MCol];rw[eval_q3Det4_zero30_aux,eval_q3Det4_zero30_aux];simp only[map_add,map_sub,map_neg,map_mul,map_pow,map_zero,map_one,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2.1,hm.2.2.2.2.2.1,hm.2.2.2.2.2.2.1,hm.2.2.2.2.2.2.2.1,hm.2.2.2.2.2.2.2.2.1,hm.2.2.2.2.2.2.2.2.2]
private lemma q4_P4_irred :
    Irreducible (Polynomial.C (1210:ℚ)*Polynomial.X^4-Polynomial.C 2860*Polynomial.X^3+Polynomial.C 1980*Polynomial.X^2-Polynomial.C 550*Polynomial.X+Polynomial.C 55):=by
  let PZ:Polynomial ℤ:=Polynomial.C 22*Polynomial.X^4-Polynomial.C 52*Polynomial.X^3+Polynomial.C 36*Polynomial.X^2-Polynomial.C 10*Polynomial.X+Polynomial.C 1
  have hprim:PZ.IsPrimitive:=fun r ⟨q,hq⟩=>by
    have h0:=congrArg (fun p=>p.coeff 0) hq;rw[Polynomial.coeff_C_mul] at h0
    have hp0:PZ.coeff 0=1:=by simp[PZ]
    exact isUnit_of_dvd_one ⟨q.coeff 0,by rw[←h0,hp0]⟩
  have hdegZ:PZ.natDegree=4:=by
    have hle:PZ.natDegree<= 4:=by
      dsimp only[PZ]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))) (by simp))
    have h4:PZ.coeff 4=22:=by
      simp only[PZ,Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C];decide
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw[h4];decide))
  have hlc:(PZ.leadingCoeff:ZMod 17)≠0:=by
    have h4:PZ.coeff 4=22:=by
      simp only[PZ,Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C];decide
    rw[Polynomial.leadingCoeff,hdegZ,h4];decide
  have hmap17:PZ.map (Int.castRingHom (ZMod 17))=Polynomial.C (5:ZMod 17)*listToPolyZ q4_17L:=by
    have hL:Polynomial.C (5:ZMod 17)*listToPolyZ q4_17L =
        Polynomial.C ((5:ZMod 17)*1)*Polynomial.X^4+Polynomial.C ((5:ZMod 17)*10)*Polynomial.X^3+Polynomial.C ((5:ZMod 17)*14)*Polynomial.X^2+Polynomial.C ((5:ZMod 17)*15)*Polynomial.X+Polynomial.C ((5:ZMod 17)*7):=by
      simp only[q4_17L,listToPolyZ,map_mul,map_one];ring
    rw[hL,show (5:ZMod 17)*1=22 by decide,show (5:ZMod 17)*10=-52 by decide,show (5:ZMod 17)*14=36 by decide,show (5:ZMod 17)*15=-10 by decide,show (5:ZMod 17)*7=1 by decide]
    simp only[PZ,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Int.coe_castRingHom,Int.cast_ofNat,Int.cast_one,map_neg];ring
  have hirr17:Irreducible (PZ.map (Int.castRingHom (ZMod 17))):=by
    rw[hmap17]
    exact (associated_unit_mul_left (listToPolyZ q4_17L) (Polynomial.C (5:ZMod 17))
      ((isUnit_iff_ne_zero.mpr (by decide:(5:ZMod 17)≠0)).map Polynomial.C)).irreducible_iff.mpr q4_17_irred
  have hirrQ:=rat_irreducible_of_mod_p PZ hprim hlc hirr17
  have h55:Polynomial.C (1210:ℚ)*Polynomial.X^4-Polynomial.C 2860*Polynomial.X^3+Polynomial.C 1980*Polynomial.X^2-Polynomial.C 550*Polynomial.X+Polynomial.C 55 =
      Polynomial.C (55:ℚ)*PZ.map (Int.castRingHom ℚ):=by
    simp only[PZ,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Int.coe_castRingHom,Int.cast_ofNat,Int.cast_one];simp only[mul_add,mul_sub,←mul_assoc,←Polynomial.C_mul];norm_num
  rw[h55]
  exact (associated_unit_mul_left (PZ.map (Int.castRingHom ℚ)) (Polynomial.C (55:ℚ))
    ((isUnit_iff_ne_zero.mpr (by norm_num:(55:ℚ)≠0)).map Polynomial.C)).irreducible_iff.mpr hirrQ
lemma q4K_irred_and_aux :
    Irreducible q4K/\q4K.natDegree=4/\t3Den (affXK ℚ) (affYK ℚ) 1≠0/\t3E4z (affXK ℚ) (affYK ℚ) 1≠0/\(t3MCol (1:QfFuncField ℚ) 0 0 (affXK ℚ) (affYK ℚ) 1).det≠0/\(t3A3 (affXK ℚ) (affYK ℚ) 1≠0\/t3A4 (affXK ℚ) (affYK ℚ) 1≠0):=by
  have hQ4:qfPoly (1:ℚ) 1 1=0:=by norm_num [qfPoly]
  have hP4:P4_pt ℚ=mkAffPt (1:ℚ) 1 hQ4:=rfl;obtain ⟨hx4,hy4,hψx,hψy⟩:=resAtPt_aff hQ4;set P4:=mkAffPt (1:ℚ) 1 hQ4;let R4:=placeValRing (ptPlace P4);let xR:R4:=⟨affXK ℚ,hx4⟩;let yR:R4:=⟨affYK ℚ,hy4⟩;let φ:R4 →+* ℚ:=(resAtPt P4).toRingHom;let ι:R4 →+* QfFuncField ℚ:=R4.subtype;have hφx:φ xR=1:=hψx;have hφy:φ yR=1:=hψy;have hιx:ι xR=affXK ℚ:=rfl;have hιy:ι yR=affYK ℚ:=rfl
  have hmφ:=map_t3_polys_P4 φ xR yR;have hmι:=map_t3_polys_P4 ι xR yR;rw[hφx,hφy] at hmφ;rw[hιx,hιy] at hmι;have hp4:=t3_at_P4
  have hne_of_φ:∀ r:R4,φ r≠0->ι r≠0:=fun r hr h0 =>
    hr (by rw[show r=0 from Subtype.ext h0,map_zero])
  have hden_ne:t3Den (affXK ℚ) (affYK ℚ) 1≠0 :=
    hmι.1▸hne_of_φ _ (by rw[hmφ.1,hp4.1];norm_num)
  have he4_ne:t3E4z (affXK ℚ) (affYK ℚ) 1≠0 :=
    hmι.2.2.2.2.1▸hne_of_φ _ (by rw[hmφ.2.2.2.2.1,hp4.2.2.2.2.1];norm_num)
  have ha3_ne:t3A3 (affXK ℚ) (affYK ℚ) 1≠0 :=
    hmι.2.2.2.2.2.2.2.2.1▸hne_of_φ _ (by rw[hmφ.2.2.2.2.2.2.2.2.1,hp4.2.2.2.2.2.1];norm_num)
  have hdet_ne:(t3MCol (1:QfFuncField ℚ) 0 0 (affXK ℚ) (affYK ℚ) 1).det≠0:=by
    let dR:R4:=(t3MCol 1 0 0 xR yR 1).det;have hιd:ι dR=(t3MCol (1:QfFuncField ℚ) 0 0 (affXK ℚ) (affYK ℚ) 1).det:=map_t3MCol100_det ι xR yR;have hφd:φ dR=(t3MCol (1:ℚ) 0 0 1 1 1).det:=by rw[map_t3MCol100_det φ xR yR,hφx,hφy]
    rw[←hιd];exact hne_of_φ dR (by rw[hφd,hp4.2.2.2.2.2.2.2];norm_num)
  let q4R:Polynomial R4 :=
    Polynomial.C (t3Den xR yR 1)*Polynomial.X^4-Polynomial.C (t3E1z xR yR 1)*Polynomial.X^3+Polynomial.C (t3E2z xR yR 1)*Polynomial.X^2-Polynomial.C (t3E3z xR yR 1)*Polynomial.X+Polynomial.C (t3E4z xR yR 1)
  have hmap_ι:q4R.map ι=q4K:=by
    simp only[q4R,q4K,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,hmι.1,hmι.2.1,hmι.2.2.1,hmι.2.2.2.1,hmι.2.2.2.2.1]
  have hmap_φ:q4R.map φ=Polynomial.C (1210:ℚ)*Polynomial.X^4-Polynomial.C 2860*Polynomial.X^3+Polynomial.C 1980*Polynomial.X^2-Polynomial.C 550*Polynomial.X+Polynomial.C 55:=by
    simp only[q4R,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,hmφ.1,hmφ.2.1,hmφ.2.2.1,hmφ.2.2.2.1,hmφ.2.2.2.2.1,hp4.1,hp4.2.1,hp4.2.2.1,hp4.2.2.2.1,hp4.2.2.2.2.1]
  have hdegR:q4R.natDegree=4:=by
    have h4:q4R.coeff 4=t3Den xR yR 1:=by simp[q4R]
    have hle:q4R.natDegree<= 4:=by
      dsimp only[q4R]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_sub_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le
            ((Polynomial.natDegree_sub_le _ _).trans (max_le
              ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
              ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
            ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
        (by simp))
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw[h4];exact fun h0=>hden_ne (by rw[←hmι.1,h0,map_zero])))
  have hlc_unit:IsUnit q4R.leadingCoeff:=by
    rw[Polynomial.leadingCoeff,hdegR,show q4R.coeff 4=t3Den xR yR 1 by simp[q4R]]
    by_contra hnu
    have h0:φ (t3Den xR yR 1)=0 :=
      (RingHom.mem_ker (f:=φ)).mp (by rw[resAtPt_ker];exact (IsLocalRing.mem_maximalIdeal _).mpr hnu)
    rw[hmφ.1,hp4.1] at h0;norm_num at h0
  have hprimR:q4R.IsPrimitive:=fun r ⟨q,hq⟩=>by
    have hd:=congrArg (fun p=>p.coeff q4R.natDegree) hq;rw[Polynomial.coeff_C_mul] at hd
    exact isUnit_of_dvd_unit ⟨q.coeff q4R.natDegree,by rw[Polynomial.leadingCoeff,hd]⟩ hlc_unit
  have hirrR:Irreducible q4R:=by
    have hirrφ:Irreducible (q4R.map φ):=hmap_φ▸q4_P4_irred
    have hlcφ:φ q4R.leadingCoeff≠0:=by
      rw[Polynomial.leadingCoeff,hdegR,show q4R.coeff 4=t3Den xR yR 1 by simp[q4R],hmφ.1,hp4.1];norm_num
    have hdeg_map:∀ g:Polynomial R4,φ g.leadingCoeff≠0->(g.map φ).natDegree=g.natDegree:=fun g hg =>
      le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero (by rw[Polynomial.coeff_map];exact hg))
    have hunit:∀ {a b:Polynomial R4},q4R=a*b->IsUnit (a.map φ)->IsUnit a:=fun {a b} hab hua=>by
      have hm_lc:φ a.leadingCoeff*φ b.leadingCoeff≠0:=by
        rw[←map_mul,←Polynomial.leadingCoeff_mul,←hab];exact hlcφ
      have ha_d0:a.natDegree=0:=by rw[←hdeg_map a (left_ne_zero_of_mul hm_lc)];exact Polynomial.natDegree_eq_zero_of_isUnit hua
      rw[Polynomial.eq_C_of_natDegree_eq_zero ha_d0]
      have ha_u:IsUnit (a.coeff 0):=by
        by_contra hnu
        have h0:φ (a.coeff 0)=0:=(RingHom.mem_ker (f:=φ)).mp (by rw[resAtPt_ker];exact (IsLocalRing.mem_maximalIdeal _).mpr hnu)
        exact left_ne_zero_of_mul hm_lc (by rw[Polynomial.leadingCoeff,ha_d0];exact h0)
      exact ha_u.map Polynomial.C
    rw[irreducible_iff];refine ⟨fun hu=>by have:=Polynomial.natDegree_eq_zero_of_isUnit hu;omega,fun a b hab=>?_⟩
    rcases hirrφ.isUnit_or_isUnit (by rw[hab,Polynomial.map_mul]) with hua | hub
    · exact Or.inl (hunit hab hua)
    · exact Or.inr (hunit (hab.trans (mul_comm a b)) hub)
  have hirrK:Irreducible q4K:=by
    rw[←hmap_ι];exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K:=QfFuncField ℚ) hprimR).mp hirrR
  have hdegK:q4K.natDegree=4:=by
    rw[←hmap_ι];change (q4R.map (algebraMap R4 (QfFuncField ℚ))).natDegree=4;rw[Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R4 (QfFuncField ℚ)),hdegR]
  exact ⟨hirrK,hdegK,hden_ne,he4_ne,hdet_ne,Or.inl ha3_ne⟩
private instance q4K_irred_fact:Fact (Irreducible q4K):=⟨q4K_irred_and_aux.1⟩
abbrev L4_T3:Type:=AdjoinRoot q4K
private instance:FiniteDimensional (QfFuncField ℚ) L4_T3 :=
  PowerBasis.finite (AdjoinRoot.powerBasis q4K_irred_and_aux.1.ne_zero)
private lemma L4_T3_coords :
    let K:=QfFuncField ℚ;let z0:L4_T3:=AdjoinRoot.root q4K
    z0≠0/\algebraMap K L4_T3 (t3A3 (affXK ℚ) (affYK ℚ) 1)+algebraMap K L4_T3 (t3A4 (affXK ℚ) (affYK ℚ) 1)*z0≠0/\t3QuarticHom (algebraMap K L4_T3 (affXK ℚ)) (algebraMap K L4_T3 (affYK ℚ)) 1 1 z0=0:=by
  set K:=QfFuncField ℚ;set z0:L4_T3:=AdjoinRoot.root q4K;have hrt:Polynomial.aeval z0 q4K=0:=by dsimp only[z0];rw[AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  have hC:t3QuarticHom (algebraMap K L4_T3 (affXK ℚ)) (algebraMap K L4_T3 (affYK ℚ)) 1 1 z0=0:=by
    have hm:=map_t3_polys_P4 (algebraMap K L4_T3) (affXK ℚ) (affYK ℚ);simp only[q4K,map_add,map_sub,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X] at hrt;unfold t3QuarticHom;rw[←hm.1,←hm.2.1,←hm.2.2.1,←hm.2.2.2.1,←hm.2.2.2.2.1];linear_combination hrt
  have hne0:z0≠0:=fun h0=>by
    rw[h0] at hC;have hm:=map_t3_polys_P4 (algebraMap K L4_T3) (affXK ℚ) (affYK ℚ)
    have h1:algebraMap K L4_T3 (t3E4z (affXK ℚ) (affYK ℚ) 1)=0:=by
      rw[hm.2.2.2.2.1];simp only[t3QuarticHom] at hC;linear_combination hC
    exact q4K_irred_and_aux.2.2.2.1 ((algebraMap K L4_T3).injective (h1.trans (map_zero _).symm))
  have hden_y:algebraMap K L4_T3 (t3A3 (affXK ℚ) (affYK ℚ) 1)+algebraMap K L4_T3 (t3A4 (affXK ℚ) (affYK ℚ) 1)*z0≠0:=fun h0=>by
    let P1:Polynomial K:=Polynomial.C (t3A3 (affXK ℚ) (affYK ℚ) 1)+Polynomial.C (t3A4 (affXK ℚ) (affYK ℚ) 1)*Polynomial.X
    have hP1_ne:P1≠0:=fun hp0=>by
      have hc0:t3A3 (affXK ℚ) (affYK ℚ) 1=0:=by simpa[P1] using congrArg (fun p=>p.coeff 0) hp0
      have hc1:t3A4 (affXK ℚ) (affYK ℚ) 1=0:=by simpa[P1] using congrArg (fun p=>p.coeff 1) hp0
      rcases q4K_irred_and_aux.2.2.2.2.2 with h | h <;> [exact h hc0;exact h hc1]
    have hP1_deg:P1.natDegree<= 1:=(Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    have hP1_ev:Polynomial.aeval z0 P1=0:=by simpa[P1] using h0
    have hdvd:q4K ∣ P1:=AdjoinRoot.mk_eq_zero.mp (by rw[←AdjoinRoot.aeval_eq];exact hP1_ev)
    have hle:=Polynomial.natDegree_le_of_dvd hdvd hP1_ne;have hdeg4:=q4K_irred_and_aux.2.1;omega
  exact ⟨hne0,hden_y,hC⟩
private lemma L4_T3_on_Qf :
    let K:=QfFuncField ℚ;let z0:L4_T3:=AdjoinRoot.root q4K
    let y0:L4_T3:=-(algebraMap K L4_T3 (t3A0 (affXK ℚ) (affYK ℚ) 1)+algebraMap K L4_T3 (t3A1 (affXK ℚ) (affYK ℚ) 1)*z0+algebraMap K L4_T3 (t3A2 (affXK ℚ) (affYK ℚ) 1)*z0^2) /
      (algebraMap K L4_T3 (t3A3 (affXK ℚ) (affYK ℚ) 1)+algebraMap K L4_T3 (t3A4 (affXK ℚ) (affYK ℚ) 1)*z0)
    qfPoly z0⁻¹ (y0*z0⁻¹) 1=0:=by
  set K:=QfFuncField ℚ;set z0:L4_T3:=AdjoinRoot.root q4K;obtain ⟨hz0,hdy,hC⟩:=L4_T3_coords;have hm:=map_t3_polys_P4 (algebraMap K L4_T3) (affXK ℚ) (affYK ℚ)
  set y0:L4_T3:=-(algebraMap K L4_T3 (t3A0 (affXK ℚ) (affYK ℚ) 1)+algebraMap K L4_T3 (t3A1 (affXK ℚ) (affYK ℚ) 1)*z0+algebraMap K L4_T3 (t3A2 (affXK ℚ) (affYK ℚ) 1)*z0^2) /
    (algebraMap K L4_T3 (t3A3 (affXK ℚ) (affYK ℚ) 1)+algebraMap K L4_T3 (t3A4 (affXK ℚ) (affYK ℚ) 1)*z0)
  have hQ_K:qfPoly (algebraMap K L4_T3 (affXK ℚ)) (algebraMap K L4_T3 (affYK ℚ)) 1=0:=by
    simpa[map_qfPoly] using congrArg (algebraMap K L4_T3) (qfPoly_affXK_affYK ℚ)
  have hY:t3YRelHom (algebraMap K L4_T3 (affXK ℚ)) (algebraMap K L4_T3 (affYK ℚ)) 1 1 y0 z0=0:=by
    have hmul:(algebraMap K L4_T3 (t3A3 (affXK ℚ) (affYK ℚ) 1)+algebraMap K L4_T3 (t3A4 (affXK ℚ) (affYK ℚ) 1)*z0)*y0 =
        -(algebraMap K L4_T3 (t3A0 (affXK ℚ) (affYK ℚ) 1)+algebraMap K L4_T3 (t3A1 (affXK ℚ) (affYK ℚ) 1)*z0+algebraMap K L4_T3 (t3A2 (affXK ℚ) (affYK ℚ) 1)*z0^2):=mul_div_cancel₀ _ hdy
    simp only[t3YRelHom,←hm.2.2.2.2.2.1,←hm.2.2.2.2.2.2.1,←hm.2.2.2.2.2.2.2.1,←hm.2.2.2.2.2.2.2.2.1,←hm.2.2.2.2.2.2.2.2.2];linear_combination hmul
  have hinc:=t3_incidence hQ_K hC hY
  have hden_L4:t3Den (algebraMap K L4_T3 (affXK ℚ)) (algebraMap K L4_T3 (affYK ℚ)) 1≠0:=by
    rw[←hm.1];exact fun h0=>q4K_irred_and_aux.2.2.1 ((algebraMap K L4_T3).injective (h0.trans (map_zero _).symm))
  have hdy':t3A3 (algebraMap K L4_T3 (affXK ℚ)) (algebraMap K L4_T3 (affYK ℚ)) 1+t3A4 (algebraMap K L4_T3 (affXK ℚ)) (algebraMap K L4_T3 (affYK ℚ)) 1*z0≠0:=by
    rw[←hm.2.2.2.2.2.2.2.2.1,←hm.2.2.2.2.2.2.2.2.2];exact hdy
  have hQ1:qfPoly 1 y0 z0=0 :=
    (mul_eq_zero.mp hinc).resolve_left (mul_ne_zero (pow_ne_zero 4 hden_L4) (pow_ne_zero 3 hdy'))
  have hhom:=qfPoly_homog z0⁻¹ (1:L4_T3) y0 z0;rw[mul_one,mul_comm z0⁻¹ y0,inv_mul_cancel₀ hz0,hQ1,mul_zero] at hhom;exact hhom
private noncomputable def evV4Alg:QfAffRing (QfFuncField ℚ) →ₐ[QfFuncField ℚ] L4_T3 :=
  evAffPtAlg _ _ L4_T3_on_Qf
private lemma evV4Alg_surj:Function.Surjective evV4Alg:=by
  set K:=QfFuncField ℚ;set z0:L4_T3:=AdjoinRoot.root q4K
  have hz0_mem:z0∈evV4Alg.range:=by
    have hinv_mem:z0⁻¹∈evV4Alg.range:=⟨affX K,evAffPtAlg_affX _ _ L4_T3_on_Qf⟩;have:FiniteDimensional K evV4Alg.range:=Submodule.finiteDimensional_of_le (le_top:evV4Alg.range.toSubmodule<= ⊤)
    have hfld:IsField evV4Alg.range :=
      (Algebra.IsIntegral.isField_iff_isField (R:=K) (S:=evV4Alg.range)
        (FaithfulSMul.algebraMap_injective K evV4Alg.range)).mp (Field.toIsField K)
    rcases (IsField.mul_inv_cancel hfld
      (show (⟨z0⁻¹,hinv_mem⟩:evV4Alg.range)≠0 from fun h0=>inv_ne_zero L4_T3_coords.1 (congrArg Subtype.val h0))) with ⟨u,hu⟩
    have huz:u.val=z0:=by
      have h1:z0⁻¹*u.val=1:=congrArg Subtype.val hu;have:=congrArg (z0*·) h1;rw[←mul_assoc,mul_inv_cancel₀ L4_T3_coords.1,one_mul,mul_one] at this;exact this
    exact huz▸u.2
  intro w;obtain ⟨p,rfl⟩:=AdjoinRoot.mk_surjective w
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw[map_add];rcases ihp with ⟨a,ha⟩;rcases ihq with ⟨b,hb⟩;exact ⟨a+b,by rw[map_add,ha,hb]⟩
  | monomial n c =>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X];rcases hz0_mem with ⟨x,hx⟩
    change evV4Alg x=z0 at hx;exact ⟨algebraMap K (QfAffRing K) c*x^n,by rw[map_mul,map_pow,AlgHom.commutes,hx];rfl⟩
noncomputable def V4_T3:Place (QfFuncField ℚ):=mkFinPlaceOfSurjAlgHom evV4Alg evV4Alg_surj
lemma placeDeg_V4_T3:placeDeg V4_T3=4:=by
  rw[V4_T3,placeDeg_mkFinPlaceOfSurjAlgHom];change Module.finrank (QfFuncField ℚ) (AdjoinRoot q4K)=4;let hpb:=AdjoinRoot.powerBasis q4K_irred_and_aux.1.ne_zero;rw[hpb.finrank,AdjoinRoot.powerBasis_dim,q4K_irred_and_aux.2.1]
noncomputable def E3_K:Stage2.Div (QfFuncField ℚ):=Finsupp.single V4_T3 1
noncomputable def T3DivPt (P:QfPoint ℚ):Stage2.Div ℚ :=
  specDiv (placeValRing (ptPlace P)) (resAtPt P).toRingHom E3_K
theorem T3DivPt_nonneg (P:QfPoint ℚ):0<= T3DivPt P:=by
  unfold T3DivPt E3_K
  rw[specDiv_of_nonneg (R:=placeValRing (ptPlace P)) (resAtPt P).toRingHom
    (Finsupp.single_nonneg.mpr (by norm_num))]
  exact specEff_nonneg _ _
theorem degDiv_T3DivPt (P:QfPoint ℚ):degDiv (T3DivPt P)=4:=by
  rw[T3DivPt,degDiv_specDiv (R:=placeValRing (ptPlace P)),E3_K,degDiv_single,placeDeg_V4_T3];ring
lemma mapDiv_E3_K_splits :
    let K:=QfFuncField ℚ;let L:=AlgebraicClosure K;let ι:=algebraMap K L
    ∃ (zk yk:Fin 4->L) (hQ:∀ k:Fin 4,qfPoly 1 (yk k) (zk k)=0),Function.Injective zk/\(∀ k:Fin 4,zk k≠0)/\(∀ k:Fin 4,t3QuarticHom (ι (affXK ℚ)) (ι (affYK ℚ)) 1 1 (zk k)=0)/\(∀ k:Fin 4,t3YRelHom (ι (affXK ℚ)) (ι (affYK ℚ)) 1 1 (yk k) (zk k)=0)/\(∀ k:Fin 4,t3A3 (ι (affXK ℚ)) (ι (affYK ℚ)) 1+t3A4 (ι (affXK ℚ)) (ι (affYK ℚ)) 1*zk k≠0)/\mapDiv ι E3_K=∑ k:Fin 4,Finsupp.single (ptPlace (mkPt 1 (yk k) (zk k) (Or.inl one_ne_zero) (hQ k))) 1:=by
  set K:=QfFuncField ℚ;set L:=AlgebraicClosure K;set ι:=algebraMap K L;have hsep:(q4K.map ι).Separable:=(q4K_irred_and_aux.1.separable).map;have hspl:(q4K.map ι).Splits:=IsAlgClosed.splits (q4K.map ι)
  have hcard:(q4K.map ι).roots.card=4:=by
    rw[hspl.natDegree_eq_card_roots.symm,Polynomial.natDegree_map_eq_of_injective ι.injective,q4K_irred_and_aux.2.1]
  have hnd:(q4K.map ι).roots.Nodup:=Polynomial.nodup_roots hsep;let rootsFin:=(q4K.map ι).roots.toFinset;have hcardF:rootsFin.card=4:=by rw[Multiset.toFinset_card_of_nodup hnd,hcard]
  let rootsList:=rootsFin.toList;have hlen:rootsList.length=4:=by rw[Finset.length_toList,hcardF]
  let zk:Fin 4->L:=fun k=>rootsList.get (k.cast hlen.symm)
  have hzk_inj:Function.Injective zk:=fun i j hij=>by
    have:=(List.nodup_iff_injective_get.mp (Finset.nodup_toList rootsFin)) hij;exact Fin.ext (by simpa using congrArg Fin.val this)
  have hzk_root:∀ k:Fin 4,Polynomial.aeval (zk k) q4K=0:=fun k=>by
    have hmem:zk k∈(q4K.map ι).roots:=Multiset.mem_toFinset.mp (Finset.mem_toList.mp (List.get_mem _ _));have hev:=(Polynomial.mem_roots (Polynomial.map_ne_zero q4K_irred_and_aux.1.ne_zero)).mp hmem;rwa[Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map]
  have hm:=map_t3_polys_P4 ι (affXK ℚ) (affYK ℚ)
  have hQ_L:qfPoly (ι (affXK ℚ)) (ι (affYK ℚ)) 1=0:=by
    simpa[map_qfPoly] using congrArg ι (qfPoly_affXK_affYK ℚ)
  have hC:∀ k:Fin 4,t3QuarticHom (ι (affXK ℚ)) (ι (affYK ℚ)) 1 1 (zk k)=0:=fun k=>by
    have hrt:=hzk_root k;simp only[q4K,map_add,map_sub,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X] at hrt;unfold t3QuarticHom;rw[←hm.1,←hm.2.1,←hm.2.2.1,←hm.2.2.2.1,←hm.2.2.2.2.1];linear_combination hrt
  have hzk_ne:∀ k:Fin 4,zk k≠0:=fun k h0=>by
    have hc:=hC k;rw[h0] at hc
    have h1:ι (t3E4z (affXK ℚ) (affYK ℚ) 1)=0:=by
      rw[hm.2.2.2.2.1];simp only[t3QuarticHom] at hc;linear_combination hc
    exact q4K_irred_and_aux.2.2.2.1 (ι.injective (h1.trans (map_zero _).symm))
  let liftK:∀ k:Fin 4,L4_T3 →ₐ[K] L:=fun k =>
    { toRingHom:=AdjoinRoot.lift ι (zk k) (by simpa[Polynomial.aeval_def] using hzk_root k),commutes':=fun c=>AdjoinRoot.lift_of (by simpa[Polynomial.aeval_def] using hzk_root k) }
  have hdy:∀ k:Fin 4,t3A3 (ι (affXK ℚ)) (ι (affYK ℚ)) 1+t3A4 (ι (affXK ℚ)) (ι (affYK ℚ)) 1*zk k≠0:=fun k h0=>by
    let σ:=liftK k
    have h1:σ (algebraMap K L4_T3 (t3A3 (affXK ℚ) (affYK ℚ) 1)+algebraMap K L4_T3 (t3A4 (affXK ℚ) (affYK ℚ) 1)*AdjoinRoot.root q4K)=0:=by
      simp only[map_add,map_mul,AlgHom.commutes];have hsr:σ (AdjoinRoot.root q4K)=zk k:=AdjoinRoot.lift_root (by simpa[Polynomial.aeval_def] using hzk_root k)
      rw[hsr,show algebraMap K L (t3A3 (affXK ℚ) (affYK ℚ) 1)=t3A3 (ι (affXK ℚ)) (ι (affYK ℚ)) 1 from hm.2.2.2.2.2.2.2.2.1,show algebraMap K L (t3A4 (affXK ℚ) (affYK ℚ) 1)=t3A4 (ι (affXK ℚ)) (ι (affYK ℚ)) 1 from hm.2.2.2.2.2.2.2.2.2];exact h0
    exact L4_T3_coords.2.1 (σ.injective (h1.trans (map_zero _).symm))
  let yk:Fin 4->L:=fun k =>
    -(t3A0 (ι (affXK ℚ)) (ι (affYK ℚ)) 1+t3A1 (ι (affXK ℚ)) (ι (affYK ℚ)) 1*zk k+t3A2 (ι (affXK ℚ)) (ι (affYK ℚ)) 1*zk k^2) /
    (t3A3 (ι (affXK ℚ)) (ι (affYK ℚ)) 1+t3A4 (ι (affXK ℚ)) (ι (affYK ℚ)) 1*zk k)
  have hY:∀ k:Fin 4,t3YRelHom (ι (affXK ℚ)) (ι (affYK ℚ)) 1 1 (yk k) (zk k)=0:=fun k=>by
    have hmul:=mul_div_cancel₀
      (-(t3A0 (ι (affXK ℚ)) (ι (affYK ℚ)) 1+t3A1 (ι (affXK ℚ)) (ι (affYK ℚ)) 1*zk k+t3A2 (ι (affXK ℚ)) (ι (affYK ℚ)) 1*zk k^2)) (hdy k)
    change (t3A3 (ι (affXK ℚ)) (ι (affYK ℚ)) 1+t3A4 (ι (affXK ℚ)) (ι (affYK ℚ)) 1*zk k)*yk k=_ at hmul;simp only[t3YRelHom];linear_combination hmul
  have hQ:∀ k:Fin 4,qfPoly 1 (yk k) (zk k)=0:=fun k=>by
    have hinc:=t3_incidence hQ_L (hC k) (hY k)
    have hden_L:t3Den (ι (affXK ℚ)) (ι (affYK ℚ)) 1≠0:=by
      rw[←hm.1];exact fun h0=>q4K_irred_and_aux.2.2.1 (ι.injective (h0.trans (map_zero _).symm))
    exact (mul_eq_zero.mp hinc).resolve_left (mul_ne_zero (pow_ne_zero 4 hden_L) (pow_ne_zero 3 (hdy k)))
  let Qk:Fin 4->QfPoint L:=fun k=>mkPt 1 (yk k) (zk k) (Or.inl one_ne_zero) (hQ k)
  have hQk_inj:Function.Injective Qk:=fun i j hij=>by
    rcases mkPt_eq_iff.mp hij with ⟨t,_,h1,_,hz⟩
    have ht1:t=1:=by linear_combination -h1
    rw[ht1,one_mul] at hz;exact hzk_inj hz
  have hmem_k:∀ k:Fin 4,ptPlace (Qk k)∈(mapDiv ι E3_K).support:=fun k=>by
    let σ:=liftK k
    have hQk_aff_Q:qfPoly (zk k)⁻¹ (yk k*(zk k)⁻¹) 1=0:=by
      have hh:=qfPoly_homog (zk k)⁻¹ (1:L) (yk k) (zk k);rw[mul_one,mul_comm (zk k)⁻¹ (yk k),inv_mul_cancel₀ (hzk_ne k),hQ k,mul_zero] at hh;exact hh
    have hQk_aff:Qk k=mkAffPt (zk k)⁻¹ (yk k*(zk k)⁻¹) hQk_aff_Q :=
      mkPt_eq_iff.mpr ⟨zk k,hzk_ne k,(mul_inv_cancel₀ (hzk_ne k)).symm,by field_simp[hzk_ne k],by ring⟩
    rw[hQk_aff,ptPlace_mkAffPt,E3_K,Finsupp.mem_support_iff];set wk:=affPtSpectrum (zk k)⁻¹ (yk k*(zk k)⁻¹) hQk_aff_Q;have hsr:σ (AdjoinRoot.root q4K)=zk k:=AdjoinRoot.lift_root (by simpa[Polynomial.aeval_def] using hzk_root k)
    have hsc:∀ c:QfFuncField ℚ,σ (algebraMap (QfFuncField ℚ) L4_T3 c)=ι c:=fun c=>σ.commutes c
    have hcom:(evAffPt (zk k)⁻¹ (yk k*(zk k)⁻¹) hQk_aff_Q).toRingHom.comp (mapAff ι) =
        σ.toRingHom.comp evV4Alg.toRingHom:=by
      apply AdjoinRoot.ringHom_ext
      · apply Polynomial.ringHom_ext
        · intro c;simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
          change evAffPt _ _ _ (mapAff ι (algebraMap K (QfAffRing K) c))=σ (evV4Alg (algebraMap K (QfAffRing K) c));rw[mapAff_algebraMap,AlgHom.commutes,AlgHom.commutes,AlgHom.commutes];rfl
        · simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
          change evAffPt _ _ _ (mapAff ι (affY K))=σ (evV4Alg (affY K));rw[mapAff_affY,evAffPt_affY,evV4Alg,evAffPtAlg_affY];simp only[map_mul,map_inv₀,map_div₀,map_neg,map_add,hsc,hsr,map_pow,hm.2.2.2.2.2.1,hm.2.2.2.2.2.2.1,hm.2.2.2.2.2.2.2.1,hm.2.2.2.2.2.2.2.2.1,hm.2.2.2.2.2.2.2.2.2];rfl
      · simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
        change evAffPt _ _ _ (mapAff ι (affX K))=σ (evV4Alg (affX K));rw[mapAff_affX,evAffPt_affX,evV4Alg,evAffPtAlg_affX,map_inv₀,hsr]
    have hsub_ideal:(RingHom.ker evV4Alg.toRingHom).map (mapAff ι)<= wk.asIdeal:=by
      rw[Ideal.map_le_iff_le_comap];intro a ha;change (evAffPt (zk k)⁻¹ (yk k*(zk k)⁻¹) hQk_aff_Q).toRingHom (mapAff ι a)=0;have h1:=RingHom.congr_fun hcom a;dsimp only[RingHom.comp_apply] at h1;rw[h1,(RingHom.mem_ker (f:=evV4Alg.toRingHom)).mp ha,map_zero]
    have hpos:0< mapDiv ι (Finsupp.single V4_T3 1) (Place.fin wk):=by
      have hle_hom:∀ d:ℕ,4+3<= d->homSpace d (mapDiv ι (Finsupp.single V4_T3 1))<= homSpace d (Finsupp.single (Place.fin wk) 1):=by
        intro d hd f hf hf0
        have hsp:=specSubspace_homSpace_eq (R:=K) (K:=K) (d:=d) ι
          (Finsupp.single_nonneg.mpr (by norm_num):0<= Finsupp.single V4_T3 (1:ℤ))
          (by rw[degDiv_single,placeDeg_V4_T3];omega)
        have hsf:specEff K ι (Finsupp.single V4_T3 1) (Finsupp.single_nonneg.mpr (by norm_num))=mapDiv ι (Finsupp.single V4_T3 1) :=
          (specDiv_of_nonneg (R:=K) ι (Finsupp.single_nonneg.mpr (by norm_num))).symm
        rw[←hsf,←hsp] at hf
        have hmem_wk:toAffFunc d f∈wk.asIdeal:=by
          refine Submodule.span_induction (p:=fun u _=>toAffFunc d u∈wk.asIdeal) ?_ ?_ ?_ ?_ hf
          · rintro _ ⟨g,hg,rfl⟩
            have hg_ker:toAffFunc d g∈RingHom.ker evV4Alg.toRingHom:=by
              by_cases hg0:g=0
              · rw[hg0,map_zero];exact Ideal.zero_mem _
              · obtain ⟨w0,hw0,hw0_id⟩:∃ w0:IsDedekindDomain.HeightOneSpectrum (QfAffRing K),V4_T3=Place.fin w0/\w0.asIdeal=RingHom.ker evV4Alg.toRingHom:=⟨_,rfl,rfl⟩
                have hord:=(mem_homSpace_iff.mp hg) hg0 V4_T3;rw[hw0] at hord;simp only[divHom,Finsupp.add_apply,divFuncRaw_apply,Finsupp.smul_apply,H_Z_apply_fin,smul_zero,add_zero,Finsupp.single_eq_same] at hord
                by_contra hnot
                have hne_g:toAffFunc d g≠0:=fun h0=>hnot (h0▸Ideal.zero_mem _)
                have hu:toFuncFieldUnit d g hg0=Units.mk0 (algebraMap (QfAffRing K) (QfFuncField K) (toAffFunc d g))
                    (by intro h0;exact hne_g (affToFuncField_injective K (by rwa[map_zero]))):=Units.ext rfl
                rw[hu,ordAt_fin_algebraMap] at hord
                have hnd:¬ w0.asIdeal ∣ Ideal.span ({toAffFunc d g}:Set (QfAffRing K)):=by
                  rw[Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,hw0_id];exact hnot
                rw[multiplicity_eq_zero_of_not_dvd hnd] at hord;omega
            have hmap_aff:toAffFunc d (mapV d ι g)=mapAff ι (toAffFunc d g):=by
              rw[toAffFunc_apply,toAffFunc_apply,map_sum]
              refine Finset.sum_congr rfl fun m _=>by
                simp only[Algebra.smul_def,map_mul,map_pow,mapAff_algebraMap,mapAff_affX,mapAff_affY,mapV]
            rw[hmap_aff];exact hsub_ideal (Ideal.mem_map_of_mem _ hg_ker)
          · rw[map_zero];exact Ideal.zero_mem _
          · intro _ _ _ _ ha hb;rw[map_add];exact wk.asIdeal.add_mem ha hb
          · intro c _ _ ha;rw[LinearMap.map_smul,Algebra.smul_def];exact wk.asIdeal.mul_mem_left _ ha
        intro u;by_cases hu:u=Place.fin wk
        · subst hu;simp only[Finsupp.single_eq_same]
          have hne_f:toAffFunc d f≠0:=fun h0=>hf0 (toFuncField_injective d (by
            rw[map_zero];change algebraMap (QfAffRing L) (QfFuncField L) (toAffFunc d f)=0;rw[h0,map_zero]))
          have hunit:toFuncFieldUnit d f hf0=Units.mk0 (algebraMap (QfAffRing L) (QfFuncField L) (toAffFunc d f))
              (by intro h0;exact hne_f (affToFuncField_injective L (by rwa[map_zero]))):=Units.ext rfl
          simp only[divHom,Finsupp.add_apply,divFuncRaw_apply,Finsupp.smul_apply,H_Z_apply_fin,smul_zero,add_zero];rw[hunit,ordAt_fin_algebraMap];have hdvd:=Ideal.dvd_iff_le.mpr (wk.asIdeal.span_singleton_le_iff_mem.mpr hmem_wk);have hfin:=FiniteMultiplicity.of_prime_left wk.prime (mt Ideal.span_singleton_eq_bot.mp hne_f)
          exact_mod_cast hfin.le_multiplicity_of_pow_dvd (by simpa using hdvd)
        · simp only[Finsupp.single_eq_of_ne hu];exact divHom_nonneg d f hf0 u
      have hle_div:Finsupp.single (Place.fin wk) 1<= mapDiv ι (Finsupp.single V4_T3 1) :=
        le_of_homSpace_le (mapDiv_nonneg ι (Finsupp.single_nonneg.mpr (by norm_num)))
          (Finsupp.single_nonneg.mpr (by norm_num))
          (by rw[degDiv_mapDiv,degDiv_single,placeDeg_V4_T3,show Place.fin wk=ptPlace (mkAffPt (zk k)⁻¹ (yk k*(zk k)⁻¹) hQk_aff_Q) from (ptPlace_mkAffPt _ _ _).symm,degDiv_single,placeDeg_ptPlace];decide)
          (hle_hom 8 (by decide))
      have h1:=hle_div (Place.fin wk);simp only[Finsupp.single_eq_same] at h1;omega
    omega
  have hE3_nn:(0:Stage2.Div K)<= E3_K:=Finsupp.single_nonneg.mpr (by norm_num)
  have hle_sum:∑ k:Fin 4,Finsupp.single (ptPlace (Qk k)) (1:ℤ)<= mapDiv ι E3_K:=fun u=>by
    rw[finsupp_sum_apply]
    by_cases hex:∃ k:Fin 4,ptPlace (Qk k)=u
    · rcases hex with ⟨k0,rfl⟩
      rw[Finset.sum_eq_single k0]
      · rw[Finsupp.single_eq_same]
        have hnn:=mapDiv_nonneg ι hE3_nn (ptPlace (Qk k0));have hne:=Finsupp.mem_support_iff.mp (hmem_k k0);simp only[Finsupp.zero_apply] at hnn;omega
      · intro k _ hk;rw[Finsupp.single_eq_of_ne (fun h=>hk (hQk_inj (ptPlace_injective L h.symm)))]
      · intro h;exact absurd (Finset.mem_univ _) h
    · push Not at hex
      rw[Finset.sum_eq_zero fun k _=>Finsupp.single_eq_of_ne (Ne.symm (hex k))]
      exact mapDiv_nonneg ι hE3_nn u
  have hdeg_eq:degDiv (∑ k:Fin 4,Finsupp.single (ptPlace (Qk k)) (1:ℤ))=degDiv (mapDiv ι E3_K):=by
    rw[map_sum,degDiv_mapDiv,E3_K,degDiv_single,placeDeg_V4_T3];simp only[degDiv_single,placeDeg_ptPlace,Nat.cast_one,mul_one,Finset.sum_const,Finset.card_fin];rfl
  exact ⟨zk,yk,hQ,hzk_inj,hzk_ne,hC,hY,hdy,(eq_of_le_of_degDiv_eq hle_sum hdeg_eq).symm⟩
private lemma t3MCol_det_eq_prod {L:Type*} [Field L] {x y a b c:L} {zk:Fin 4->L}
    (hinj:Function.Injective zk) (hC:∀ k:Fin 4,t3QuarticHom x y 1 1 (zk k)=0) :
    let a0:=t3A0 x y 1;let a1:=t3A1 x y 1;let a2:=t3A2 x y 1;let a3:=t3A3 x y 1;let a4:=t3A4 x y 1;let q0:=a*a3-(a+b)*a0;let q1:=a*a4+(a+c)*a3-(a+b)*a1;let q2:=(a+c)*a4-(a+b)*a2
    (t3MCol a b c x y 1).det =
      (t3Den x y 1)^3*∏ k:Fin 4,(q0+q1*zk k+q2*zk k^2):=by
  set d:=t3Den x y 1;set e1:=t3E1z x y 1;set e2:=t3E2z x y 1;set e3:=t3E3z x y 1;set e4:=t3E4z x y 1;set a0:=t3A0 x y 1;set a1:=t3A1 x y 1;set a2:=t3A2 x y 1;set a3:=t3A3 x y 1;set a4:=t3A4 x y 1;set q0:=a*a3-(a+b)*a0;set q1:=a*a4+(a+c)*a3-(a+b)*a1;set q2:=(a+c)*a4-(a+b)*a2;let V:Matrix (Fin 4) (Fin 4) L:=Matrix.vandermonde zk;let Dq:Matrix (Fin 4) (Fin 4) L:=Matrix.diagonal fun k=>q0+q1*zk k+q2*zk k^2
  let Dd:Matrix (Fin 4) (Fin 4) L:=Matrix.diagonal ![1,1,d,d^2]
  have hmul:V*t3MCol a b c x y 1=Dq*V*Dd:=by
    rw[show Dq*V*Dd=Matrix.of (fun k j=>(q0+q1*zk k+q2*zk k^2)*zk k^j.val*(![1,1,d,d^2]:Fin 4->L) j) by
      ext k j;simp only[Dq,Dd,Matrix.mul_diagonal,Matrix.diagonal_mul,V,Matrix.vandermonde_apply,Matrix.of_apply]]
    ext k j
    have hCk:d*zk k^4-e1*zk k^3+e2*zk k^2-e3*zk k+e4=0:=by
      simpa[t3QuarticHom,d,e1,e2,e3,e4] using hC k
    simp only[Matrix.mul_apply,Fin.sum_univ_four,V,Matrix.vandermonde_apply,t3MCol,Matrix.of_apply];have hj0123:j=0\/j=1\/j=2\/j=3:=by fin_cases j <;> simp
    rcases hj0123 with rfl | rfl | rfl | rfl
    · simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 4).val=3 from rfl,pow_zero,pow_one];ring
    · simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 4).val=3 from rfl,pow_zero,pow_one];ring
    · simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 4).val=3 from rfl,pow_zero,pow_one]
      linear_combination -q2*hCk
    · simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 4).val=3 from rfl,pow_zero,pow_one]
      linear_combination -(d*q1+q2*e1+d*q2*zk k)*hCk
  have hdet:=congrArg Matrix.det hmul;rw[Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal] at hdet
  have hV_ne:V.det≠0:=by
    rw[Matrix.det_vandermonde];refine Finset.prod_ne_zero_iff.mpr fun i _=>Finset.prod_ne_zero_iff.mpr fun j hj=>?_
    exact sub_ne_zero.mpr fun h=>ne_of_lt (Finset.mem_Ioi.mp hj) (hinj h.symm)
  have hDd:(∏ i:Fin 4,(![1,1,d,d^2]:Fin 4->L) i)=d^3:=by
    simp[Fin.prod_univ_four];ring
  rw[hDd] at hdet;exact mul_left_cancel₀ hV_ne (by linear_combination hdet)
lemma specPt_Pgen_eq (P:QfPoint ℚ) :
    specPt (placeValRing (ptPlace P)) (resAtPt P).toRingHom
      (mkAffPt (affXK ℚ) (affYK ℚ) (qfPoly_affXK_affYK ℚ))=P:=by
  set R:=placeValRing (ptPlace P);set φ:R →+* ℚ:=(resAtPt P).toRingHom
  induction P using Quotient.inductionOn with
  | h t =>
    by_cases hz:t.z=0
    · have hxy:t.x≠0\/t.y≠0:=by rcases t.hne with h | h | h <;> [exact Or.inl h;exact Or.inr h;exact absurd hz h]
      have hord_ratio:∀ (u v w u0 v0 w0:ℚ) (hL:linFormV1 u v w≠0) (hL0:linFormV1 u0 v0 w0≠0)
          (h0:u*t.x+v*t.y+w*t.z=0) (h0_ne:u0*t.x+v0*t.y+w0*t.z≠0),∃ (hm:toFuncField 1 (linFormV1 u v w)/toFuncField 1 (linFormV1 u0 v0 w0)∈R),φ ⟨_,hm⟩=0:=fun u v w u0 v0 w0 hL hL0 h0 h0_ne=>by
        have hpos:0< ordAt (ptPlace ⟦t⟧) (toFuncFieldUnit 1 (linFormV1 u v w) hL/toFuncFieldUnit 1 (linFormV1 u0 v0 w0) hL0):=by
          rw[ordAt_div]
          have h1:0< divHom 1 (linFormV1 u v w) hL (ptPlace ⟦t⟧) :=
            (divHom_ptPlace_pos_iff 1 _ hL t.x t.y t.z t.hne t.hQ).mpr (by rw[evalV_linFormV1 _ _ _ _ _ _ t.hQ];exact h0)
          have h2:divHom 1 (linFormV1 u0 v0 w0) hL0 (ptPlace ⟦t⟧)=0 :=
            le_antisymm (not_lt.mp fun hp=>h0_ne (by
              have:=(divHom_ptPlace_pos_iff 1 _ hL0 t.x t.y t.z t.hne t.hQ).mp hp;rwa[evalV_linFormV1 _ _ _ _ _ _ t.hQ] at this)) (divHom_nonneg 1 _ hL0 _)
          simp only[divHom,Finsupp.add_apply,divFuncRaw_apply] at h1 h2;omega
        have hm:toFuncField 1 (linFormV1 u v w)/toFuncField 1 (linFormV1 u0 v0 w0)∈R :=
          mem_valRing_of_HasOrdGe fun hne=>by
            have hu:Units.mk0 _ hne=toFuncFieldUnit 1 (linFormV1 u v w) hL/toFuncFieldUnit 1 (linFormV1 u0 v0 w0) hL0:=Units.ext rfl;rw[hu];omega
        refine ⟨hm,(RingHom.mem_ker (f:=φ)).mp (by
          rw[resAtPt_ker];exact (mem_maximalIdeal_placeValRing_iff (ptPlace ⟦t⟧) _).mpr (Or.inr ⟨(toFuncFieldUnit 1 _ hL/toFuncFieldUnit 1 _ hL0).ne_zero,hpos⟩))⟩
      have hY_ne:linFormV1 (0:ℚ) 1 0≠0:=fun h0=>by have:=congrFun h0 ⟨(0,1,0),by decide⟩;simp[linFormV1,monToV,redMonCoeff] at this
      have hZ_ne:linFormV1 (0:ℚ) 0 1≠0:=fun h0=>by have:=congrFun h0 ⟨(0,0,1),by decide⟩;simp[linFormV1,monToV,redMonCoeff] at this
      have hXY_ne:linFormV1 (1:ℚ) (-1) 0≠0:=fun h0=>by have:=congrFun h0 ⟨(1,0,0),by decide⟩;simp[linFormV1,monToV,redMonCoeff] at this
      have hfinish:∀ (xR yR zR:R) (s:QfFuncField ℚ),s≠0->affXK ℚ=s*xR.val->affYK ℚ=s*yR.val->(1:QfFuncField ℚ)=s*zR.val->(φ xR≠0\/φ yR≠0\/φ zR≠0)->(∃ c:ℚ,c≠0/\φ xR=c*t.x/\φ yR=c*t.y/\φ zR=c*t.z)->specPt R φ (mkAffPt (affXK ℚ) (affYK ℚ) (qfPoly_affXK_affYK ℚ))=⟦t⟧:=fun xR yR zR s hs hx hy hz' hprim hq=>by
        have hQR:qfPoly xR yR zR=0:=Subtype.ext (by
          change qfPoly xR.val yR.val zR.val=0;have hh:=qfPoly_homog s xR.val yR.val zR.val;rw[←hx,←hy,←hz',qfPoly_affXK_affYK] at hh;exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero 4 hs))
        have hmk:mkAffPt (affXK ℚ) (affYK ℚ) (qfPoly_affXK_affYK ℚ) =
            mkPt (algebraMap R (QfFuncField ℚ) xR) (algebraMap R (QfFuncField ℚ) yR) (algebraMap R (QfFuncField ℚ) zR)
              (by rcases hprim with h | h | h
                  · exact Or.inl fun h0=>h (by rw[show xR=0 from Subtype.ext h0,map_zero])
                  · exact Or.inr (Or.inl fun h0=>h (by rw[show yR=0 from Subtype.ext h0,map_zero]))
                  · exact Or.inr (Or.inr fun h0=>h (by rw[show zR=0 from Subtype.ext h0,map_zero])))
              (by simpa[map_qfPoly] using congrArg (algebraMap R (QfFuncField ℚ)) hQR) :=
          mkPt_eq_iff.mpr ⟨s,hs,hx,hy,hz'⟩
        rw[hmk,specPt_mkPt_primitive (R:=R) φ hQR hprim];exact Quotient.sound hq
      rcases (qfPoly_z_eq_zero_iff hxy).mp (hz▸t.hQ) with ⟨c,hc,htx,hty,_⟩ | ⟨c,hc,htx,hty,_⟩ | ⟨c,hc,htx,hty,_⟩
      · obtain ⟨hy,hφy⟩:=hord_ratio 0 1 0 1 0 0 hY_ne linFormV1_100_ne_zero (by simp[hty]) (by simp[htx,hc])
        obtain ⟨hz',hφz⟩:=hord_ratio 0 0 1 1 0 0 hZ_ne linFormV1_100_ne_zero (by simp[hz]) (by simp[htx,hc])
        exact hfinish 1 ⟨_,hy⟩ ⟨_,hz'⟩ (affXK ℚ) (affXK_ne_zero ℚ) (by simp)
          (by change _=affXK ℚ*(toFuncField 1 _/toFuncField 1 _)
              simp only[toFuncField_linFormV1,map_one,map_zero,one_mul,zero_mul,add_zero,zero_add];field_simp[affXK_ne_zero ℚ])
          (by change _=affXK ℚ*(toFuncField 1 _/toFuncField 1 _)
              simp only[toFuncField_linFormV1,map_one,map_zero,one_mul,zero_mul,add_zero,zero_add];field_simp[affXK_ne_zero ℚ])
          (Or.inl (by simp)) ⟨c⁻¹,inv_ne_zero hc,by simp[htx,inv_mul_cancel₀ hc],by rw[hφy,hty];ring,by rw[hφz,hz];ring⟩
      · obtain ⟨hx,hφx⟩:=hord_ratio 1 0 0 0 1 0 linFormV1_100_ne_zero hY_ne (by simp[htx]) (by simp[hty,hc])
        obtain ⟨hz',hφz⟩:=hord_ratio 0 0 1 0 1 0 hZ_ne hY_ne (by simp[hz]) (by simp[hty,hc])
        exact hfinish ⟨_,hx⟩ 1 ⟨_,hz'⟩ (affYK ℚ) (affYK_ne_zero ℚ)
          (by change _=affYK ℚ*(toFuncField 1 _/toFuncField 1 _)
              simp only[toFuncField_linFormV1,map_one,map_zero,one_mul,zero_mul,add_zero,zero_add];field_simp[affYK_ne_zero ℚ])
          (by simp)
          (by change _=affYK ℚ*(toFuncField 1 _/toFuncField 1 _)
              simp only[toFuncField_linFormV1,map_one,map_zero,one_mul,zero_mul,add_zero,zero_add];field_simp[affYK_ne_zero ℚ])
          (Or.inr (Or.inl (by simp))) ⟨c⁻¹,inv_ne_zero hc,by rw[hφx,htx];ring,by simp[hty,inv_mul_cancel₀ hc],by rw[hφz,hz];ring⟩
      · obtain ⟨hxy',hφxy⟩:=hord_ratio 1 (-1) 0 0 1 0 hXY_ne hY_ne (by linarith) (by simp[hty,hc])
        obtain ⟨hz',hφz⟩:=hord_ratio 0 0 1 0 1 0 hZ_ne hY_ne (by simp[hz]) (by simp[hty,hc])
        exact hfinish (⟨_,hxy'⟩+1) 1 ⟨_,hz'⟩ (affYK ℚ) (affYK_ne_zero ℚ)
          (by change _=affYK ℚ*((toFuncField 1 _/toFuncField 1 _)+1)
              simp only[toFuncField_linFormV1,map_one,map_neg,map_zero,one_mul,neg_mul,zero_mul,add_zero,zero_add];field_simp[affYK_ne_zero ℚ];ring)
          (by simp)
          (by change _=affYK ℚ*(toFuncField 1 _/toFuncField 1 _)
              simp only[toFuncField_linFormV1,map_one,map_zero,one_mul,zero_mul,add_zero,zero_add];field_simp[affYK_ne_zero ℚ])
          (Or.inr (Or.inl (by simp))) ⟨c⁻¹,inv_ne_zero hc,by simp[hφxy,htx,inv_mul_cancel₀ hc],by simp[hty,inv_mul_cancel₀ hc],by rw[hφz,hz];ring⟩
    · have hQa:qfPoly (t.x/t.z) (t.y/t.z) 1=0:=by
        have hh:=qfPoly_homog t.z⁻¹ t.x t.y t.z;rw[inv_mul_cancel₀ hz,t.hQ,mul_zero] at hh;simpa[div_eq_inv_mul] using hh
      have hPt:(⟦t⟧:QfPoint ℚ)=mkAffPt (t.x/t.z) (t.y/t.z) hQa :=
        Quotient.sound ⟨t.z,hz,(mul_div_cancel₀ _ hz).symm,(mul_div_cancel₀ _ hz).symm,by ring⟩
      have hR':∃ (hx:affXK ℚ∈R) (hy:affYK ℚ∈R),φ ⟨affXK ℚ,hx⟩=t.x/t.z/\φ ⟨affYK ℚ,hy⟩=t.y/t.z:=by
        have h:=resAtPt_aff hQa;rwa[←hPt] at h
      obtain ⟨hx,hy,hφx,hφy⟩:=hR';let xR:R:=⟨affXK ℚ,hx⟩;let yR:R:=⟨affYK ℚ,hy⟩;have hQR:qfPoly xR yR 1=0:=Subtype.ext (qfPoly_affXK_affYK ℚ)
      have hmk:mkAffPt (affXK ℚ) (affYK ℚ) (qfPoly_affXK_affYK ℚ) =
          mkPt (algebraMap R (QfFuncField ℚ) xR) (algebraMap R (QfFuncField ℚ) yR) (algebraMap R (QfFuncField ℚ) 1)
            (Or.inr (Or.inr one_ne_zero)) (by simpa[map_qfPoly] using congrArg (algebraMap R (QfFuncField ℚ)) hQR):=rfl
      rw[hmk,specPt_mkPt_primitive (R:=R) φ hQR (Or.inr (Or.inr (by simp))),hPt]
      exact mkPt_eq_iff.mpr ⟨1,one_ne_zero,by change φ xR=1*(t.x/t.z);rw[hφx,one_mul],by change φ yR=1*(t.y/t.z);rw[hφy,one_mul],by simp⟩
private noncomputable def t3ChowWMv {S:Type*} [CommRing S] (xS yS zS:S):MvPolynomial (Fin 3) S :=
  t3ChowW (MvPolynomial.X 0) (MvPolynomial.X 1-MvPolynomial.X 0) (MvPolynomial.X 2-MvPolynomial.X 0)
    (MvPolynomial.C xS) (MvPolynomial.C yS) (MvPolynomial.C zS)
private lemma eval₂_t3ChowWMv {S A:Type*} [CommRing S] [CommRing A] (f:S →+* A) (xS yS zS:S) (a b c:A) :
    MvPolynomial.eval₂ f ![a,b,c] (t3ChowWMv xS yS zS)=t3ChowW a (b-a) (c-a) (f xS) (f yS) (f zS):=by
  rw[←MvPolynomial.coe_eval₂Hom];dsimp only[t3ChowWMv];simp only[t3ChowW,map_add,map_sub,map_mul,map_pow,map_evalDeg5,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
theorem evalDiv_T3DivPt_chowW {x y z:ℚ} (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0) :
    let P:=mkPt x y z hne hQ;let L:=AlgebraicClosure ℚ;let ιL:ℚ →+* L:=Rat.castHom L
    Disjoint (divHom 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero).support (mapDiv ιL (T3DivPt P)).support/\∀ (a b c:L) (hL:linFormV1 a b c≠0),Disjoint (divHom 1 (linFormV1 a b c) hL).support (mapDiv ιL (T3DivPt P)).support->evalDiv (toFuncFieldUnit 1 (linFormV1 a b c) hL /
          toFuncFieldUnit 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero) (mapDiv ιL (T3DivPt P)) =
        t3ChowW a (b-a) (c-a) (ιL x) (ιL y) (ιL z)/t3DenW (ιL x) (ιL y) (ιL z):=by
  intro P L ιL;set K:=QfFuncField ℚ;set R:=placeValRing (ptPlace P);set φ:R →+* ℚ:=(resAtPt P).toRingHom;set Pgen:QfPoint K:=mkAffPt (affXK ℚ) (affYK ℚ) (qfPoly_affXK_affYK ℚ);obtain ⟨xR,yR,zR,hQR,hprimR,hPgen_mk⟩:=Stage2.exists_primitive_pt (R:=R) φ Pgen;have hP_eq:specPt R φ Pgen=P:=specPt_Pgen_eq P
  obtain ⟨M,hMF,hMC,ιK,S,hSR,hSD,hSDVR,hAlgS,hSFrac,ιRS,kS,hkSF,hkSC,ψ,ιk,hψ_surj,hψ_ker,hcommK,hcommk,hsplit⟩ :=
    exists_splitting_dvr_over φ (resAtPt_surj P) (resAtPt_ker P) E3_K (Finsupp.single_nonneg.mpr (by norm_num))
  let LM:=AlgebraicClosure M;let Lk:=AlgebraicClosure kS;let ιLM:M →+* LM:=algebraMap M LM;let ιLk:kS →+* Lk:=algebraMap kS Lk;have hE3_nn:(0:Stage2.Div K)<= E3_K:=Finsupp.single_nonneg.mpr (by norm_num)
  obtain ⟨Qs,hQs⟩:=effDiv_eq_sum_fin_of_split (mapDiv_nonneg ιK hE3_nn) hsplit;have hdeg4:(degDiv (mapDiv ιK E3_K)).toNat=4:=by rw[degDiv_mapDiv,E3_K,degDiv_single,placeDeg_V4_T3];rfl
  let Qs4:Fin 4->QfPoint M:=fun i=>Qs (i.cast hdeg4.symm)
  have hQs4:mapDiv ιK E3_K=∑ i:Fin 4,Finsupp.single (ptPlace (Qs4 i)) (1:ℤ):=by
    rw[hQs];exact (Fintype.sum_equiv (finCongr hdeg4.symm) _ _ (fun _=>rfl)).symm
  have hT3_LM:∑ i:Fin 4,Finsupp.single (ptPlace (mapPt ιLM (Qs4 i))) (1:ℤ)=mapDiv (ιLM.comp ιK) E3_K:=by
    have h1:=congrArg (mapDiv ιLM) hQs4;rw[map_sum] at h1;simp only[mapDiv_ptPlace] at h1;rw[←h1,←mapDiv_comp]
  let:Algebra K LM:=(ιLM.comp ιK).toAlgebra;let eK:AlgebraicClosure K →ₐ[K] LM:=IsAlgClosed.lift;obtain ⟨zk0,yk0,hQk0,hzk0_inj,_,hCk0,hYk0,hdy0,hsplit0⟩:=mapDiv_E3_K_splits;let zk:Fin 4->LM:=fun k=>eK (zk0 k);let yk:Fin 4->LM:=fun k=>eK (yk0 k)
  set xL:LM:=(ιLM.comp ιK) (affXK ℚ);set yL:LM:=(ιLM.comp ιK) (affYK ℚ)
  have hcomp_eK:eK.toRingHom.comp (algebraMap K (AlgebraicClosure K))=ιLM.comp ιK :=
    RingHom.ext fun a=>eK.commutes a
  have hQk:∀ k:Fin 4,qfPoly (1:LM) (yk k) (zk k)=0:=fun k=>by
    have h1:=congrArg eK.toRingHom (hQk0 k);rw[map_qfPoly,map_one,map_zero] at h1;exact h1
  have hsplit_LM:∑ i:Fin 4,Finsupp.single (ptPlace (mapPt ιLM (Qs4 i))) (1:ℤ) =
      ∑ k:Fin 4,Finsupp.single (ptPlace (mkPt (1:LM) (yk k) (zk k) (Or.inl one_ne_zero) (hQk k))) 1:=by
    rw[hT3_LM,←hcomp_eK,mapDiv_comp,hsplit0,map_sum];refine Finset.sum_congr rfl fun k _=>?_
    rw[mapDiv_ptPlace];congr 2;exact mkPt_eq_iff.mpr ⟨(1:LM),one_ne_zero,by simp,by simp;rfl,by simp;rfl⟩
  have hzk_inj:Function.Injective zk:=eK.injective.comp hzk0_inj;have hm_eK:=map_t3_polys_P4 eK.toRingHom (algebraMap K (AlgebraicClosure K) (affXK ℚ)) (algebraMap K (AlgebraicClosure K) (affYK ℚ));have hx':eK.toRingHom (algebraMap K (AlgebraicClosure K) (affXK ℚ))=xL:=eK.commutes _;have hy':eK.toRingHom (algebraMap K (AlgebraicClosure K) (affYK ℚ))=yL:=eK.commutes _;rw[hx',hy'] at hm_eK
  have hCk:∀ k:Fin 4,t3QuarticHom xL yL 1 1 (zk k)=0:=fun k=>by
    have h1:=congrArg eK.toRingHom (hCk0 k);unfold t3QuarticHom at h1 ⊢;simp only[map_add,map_sub,map_mul,map_pow,map_zero,map_one] at h1;rw[hm_eK.1,hm_eK.2.1,hm_eK.2.2.1,hm_eK.2.2.2.1,hm_eK.2.2.2.2.1] at h1;exact h1
  have hYk:∀ k:Fin 4,t3YRelHom xL yL 1 1 (yk k) (zk k)=0:=fun k=>by
    have h1:=congrArg eK.toRingHom (hYk0 k);unfold t3YRelHom at h1 ⊢;simp only[map_add,map_mul,map_pow,map_zero,map_one] at h1;rw[hm_eK.2.2.2.2.2.1,hm_eK.2.2.2.2.2.2.1,hm_eK.2.2.2.2.2.2.2.1,hm_eK.2.2.2.2.2.2.2.2.1,hm_eK.2.2.2.2.2.2.2.2.2] at h1;exact h1
  have hdy:∀ k:Fin 4,t3A3 xL yL 1+t3A4 xL yL 1*zk k≠0:=fun k h0=>hdy0 k (eK.injective (by
    change eK.toRingHom _=eK.toRingHom 0;rw[map_zero,map_add,map_mul,hm_eK.2.2.2.2.2.2.2.2.1,hm_eK.2.2.2.2.2.2.2.2.2];exact h0))
  have hQ_LM:qfPoly xL yL 1=0:=by simpa[xL,yL,map_qfPoly] using congrArg (ιLM.comp ιK) (qfPoly_affXK_affYK ℚ)
  have hden_LM:t3Den xL yL 1≠0:=by
    rw[show t3Den xL yL 1=(ιLM.comp ιK) (t3Den (affXK ℚ) (affYK ℚ) 1) from (map_t3_polys_P4 (ιLM.comp ιK) (affXK ℚ) (affYK ℚ)).1.symm];exact fun h0=>q4K_irred_and_aux.2.2.1 ((ιLM.comp ιK).injective (h0.trans (map_zero _).symm))
  have hdet1_LM:(t3MCol (1:LM) 0 0 xL yL 1).det≠0:=by
    rw[show (t3MCol (1:LM) 0 0 xL yL 1).det=(ιLM.comp ιK) (t3MCol 1 0 0 (affXK ℚ) (affYK ℚ) 1).det from (map_t3MCol100_det (ιLM.comp ιK) (affXK ℚ) (affYK ℚ)).symm];exact fun h0=>q4K_irred_and_aux.2.2.2.2.1 ((ιLM.comp ιK).injective (h0.trans (map_zero _).symm))
  have hlin_val:∀ (a b c:LM) (k:Fin 4),(t3A3 xL yL 1+t3A4 xL yL 1*zk k)*(a+b*yk k+c*zk k) =
      (a*t3A3 xL yL 1-b*t3A0 xL yL 1)+(a*t3A4 xL yL 1+c*t3A3 xL yL 1-b*t3A1 xL yL 1)*zk k+(c*t3A4 xL yL 1-b*t3A2 xL yL 1)*zk k^2:=fun a b c k=>by
    have hYk':t3A0 xL yL 1+t3A1 xL yL 1*zk k+t3A2 xL yL 1*zk k^2+t3A3 xL yL 1*yk k+t3A4 xL yL 1*yk k*zk k=0:=by simpa[t3YRelHom] using hYk k
    linear_combination b*hYk'
  have h111_ne:∀ k:Fin 4,1+yk k+zk k≠0:=fun k h0=>by
    have hdet:=t3MCol_det_eq_prod (a:=1) (b:=0) (c:=0) hzk_inj hCk
    have hp0:∏ j:Fin 4,((1*t3A3 xL yL 1-(1+0)*t3A0 xL yL 1)+(1*t3A4 xL yL 1+(1+0)*t3A3 xL yL 1-(1+0)*t3A1 xL yL 1)*zk j+((1+0)*t3A4 xL yL 1-(1+0)*t3A2 xL yL 1)*zk j^2)=0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by
        have hl:=hlin_val 1 1 1 k;rw[show (1:LM)+1*yk k+1*zk k=1+yk k+zk k by ring,h0,mul_zero] at hl
        linear_combination -hl)
    dsimp only at hdet;rw[hp0,mul_zero] at hdet;exact hdet1_LM hdet
  set xS:S:=ιRS xR;set yS:S:=ιRS yR;set zS:S:=ιRS zR;set xM:LM:=ιLM (algebraMap S M xS);set yM:LM:=ιLM (algebraMap S M yS);set zM:LM:=ιLM (algebraMap S M zS)
  have hψ_xyz:ψ xS=ιk (φ xR)/\ψ yS=ιk (φ yR)/\ψ zS=ιk (φ zR) :=
    ⟨congrArg (fun f:R →+* kS=>f xR) hcommk,congrArg (fun f:R →+* kS=>f yR) hcommk,congrArg (fun f:R →+* kS=>f zR) hcommk⟩
  have hM_xyz:algebraMap S M xS=ιK (algebraMap R K xR)/\algebraMap S M yS=ιK (algebraMap R K yR)/\algebraMap S M zS=ιK (algebraMap R K zR) :=
    ⟨congrArg (fun f:R →+* M=>f xR) hcommK,congrArg (fun f:R →+* M=>f yR) hcommK,congrArg (fun f:R →+* M=>f zR) hcommK⟩
  have hD0:ψ (t3DenW xS yS zS)≠0:=by
    rw[t3DenW,map_evalDeg5,hψ_xyz.1,hψ_xyz.2.1,hψ_xyz.2.2,←map_evalDeg5];exact fun h0=>t3DenW_ne_zero_of_rat _ _ _ hprimR (by simpa[map_qfPoly] using congrArg φ hQR) (ιk.injective (h0.trans (map_zero _).symm))
  set L1M:=linFormV1 ((1:ℤ):LM) ((1:ℤ):LM) ((1:ℤ):LM);set L1k:=linFormV1 ((1:ℤ):Lk) ((1:ℤ):Lk) ((1:ℤ):Lk);have hL1_LM:L1M≠0:=by simpa[L1M] using linFormV1_111_ne_zero (F:=LM)
  have hL1_Lk:L1k≠0:=by simpa[L1k] using linFormV1_111_ne_zero (F:=Lk)
  let QLM:Fin 4->QfPoint LM:=fun k=>mkPt (1:LM) (yk k) (zk k) (Or.inl one_ne_zero) (hQk k)
  have hdisj_LM:Disjoint (divHom 1 L1M hL1_LM).support
      (∑ i:Fin 4,Finsupp.single (ptPlace (mapPt ιLM (Qs4 i))) (1:ℤ)).support:=by
    rw[hsplit_LM,Finset.disjoint_right];intro v hv hmem;rcases Finset.mem_biUnion.mp (finsupp_support_sum_sub _ _ hv) with ⟨k,_,hvk⟩
    rw[Finset.mem_singleton.mp (Finsupp.support_single_subset hvk)] at hmem
    have hpos:0< divHom 1 L1M hL1_LM (ptPlace (QLM k)) :=
      lt_of_le_of_ne (divHom_nonneg 1 _ hL1_LM _) (Ne.symm (Finsupp.mem_support_iff.mp hmem))
    rw[divHom_ptPlace_pos_iff,evalV_linFormV1 _ _ _ _ _ _ (hQk k)] at hpos;exact h111_ne k (by simpa using hpos)
  obtain ⟨c_hom,hc_hom,hx_hom,hy_hom,hz_hom⟩:=mkPt_eq_iff.mp hPgen_mk;have hcM:ιLM (ιK c_hom)≠0:=fun h0=>hc_hom ((ιLM.comp ιK).injective (h0.trans (map_zero _).symm))
  have hxyz_hom:xL=ιLM (ιK c_hom)*xM/\yL=ιLM (ιK c_hom)*yM/\(1:LM)=ιLM (ιK c_hom)*zM :=
    ⟨by dsimp only[xL,xM];rw[hM_xyz.1,←map_mul,←map_mul];exact congrArg (ιLM.comp ιK) hx_hom,by dsimp only[yL,yM];rw[hM_xyz.2.1,←map_mul,←map_mul];exact congrArg (ιLM.comp ιK) hy_hom,by dsimp only[zM];rw[hM_xyz.2.2,←map_mul,←map_mul];simpa using congrArg (ιLM.comp ιK) hz_hom⟩
  have hspec:=specDiv_sum_chow_spec ψ ιLM ιLk (by omega:0< 4) Qs4 1 1 1 hL1_LM hL1_Lk
    (t3DenW xS yS zS) hD0 (t3ChowWMv xS yS zS) hdisj_LM (fun a b c hLc hdisj=>by
      rw[hsplit_LM] at hdisj ⊢
      have hne_all:∀ k:Fin 4,a+b*yk k+c*zk k≠0:=fun k h0=>by
        have hpos:0< divHom 1 (linFormV1 a b c) hLc (ptPlace (QLM k)) :=
          (divHom_ptPlace_pos_iff 1 _ hLc (1:LM) (yk k) (zk k) (Or.inl one_ne_zero) (hQk k)).mpr (by rw[evalV_linFormV1 _ _ _ _ _ _ (hQk k)];simpa using h0)
        refine Finset.disjoint_left.mp hdisj (Finsupp.mem_support_iff.mpr (ne_of_gt hpos)) ?_;rw[Finsupp.mem_support_iff,finsupp_sum_apply,Finset.sum_eq_single k]
        · rw[Finsupp.single_eq_same];decide
        · intro j _ hj;rw[Finsupp.single_eq_of_ne (fun h=>hj (hzk_inj (by
            rcases mkPt_eq_iff.mp (ptPlace_injective LM h.symm) with ⟨t,_,h1,_,hz⟩
            have ht1:t=1:=by linear_combination -h1
            rw[ht1,one_mul] at hz;exact hz)))]
        · intro h;exact absurd (Finset.mem_univ _) h
      have hev_prod:evalDiv (toFuncFieldUnit 1 (linFormV1 a b c) hLc/toFuncFieldUnit 1 L1M hL1_LM)
            (∑ k:Fin 4,Finsupp.single (ptPlace (QLM k)) 1) =
          ∏ k:Fin 4,((a+b*yk k+c*zk k)/(1+yk k+zk k)):=by
        rw[evalDiv_sum_ptPlace]
        · refine Finset.prod_congr rfl fun k _=>by rw[evalV_linFormV1 _ _ _ _ _ _ (hQk k),evalV_linFormV1 _ _ _ _ _ _ (hQk k)];simp
        · intro k;rw[evalV_linFormV1 _ _ _ _ _ _ (hQk k)];simpa using hne_all k
        · intro k;rw[evalV_linFormV1 _ _ _ _ _ _ (hQk k)];simpa using h111_ne k
      rw[hev_prod,eval₂_t3ChowWMv (ιLM.comp (algebraMap S M)) xS yS zS a b c]
      have hprod_rat:(∏ k:Fin 4,((a+b*yk k+c*zk k)/(1+yk k+zk k))) =
          (t3MCol a (b-a) (c-a) xL yL 1).det/(t3MCol 1 0 0 xL yL 1).det:=by
        rw[t3MCol_det_eq_prod (a:=a) (b:=b-a) (c:=c-a) hzk_inj hCk,t3MCol_det_eq_prod (a:=1) (b:=0) (c:=0) hzk_inj hCk,mul_div_mul_left _ _ (pow_ne_zero 3 hden_LM),←Finset.prod_div_distrib];refine Finset.prod_congr rfl fun k _=>?_
        have h1':=(hlin_val a b c k).symm;have h2':=(hlin_val 1 1 1 k).symm
        rw[show a*t3A3 xL yL 1-(a+(b-a))*t3A0 xL yL 1+(a*t3A4 xL yL 1+(a+(c-a))*t3A3 xL yL 1-(a+(b-a))*t3A1 xL yL 1)*zk k+((a+(c-a))*t3A4 xL yL 1-(a+(b-a))*t3A2 xL yL 1)*zk k^2 =
            (t3A3 xL yL 1+t3A4 xL yL 1*zk k)*(a+b*yk k+c*zk k) by
            rw[show a+(b-a)=b by ring,show a+(c-a)=c by ring];exact h1',show 1*t3A3 xL yL 1-(1+0)*t3A0 xL yL 1+(1*t3A4 xL yL 1+(1+0)*t3A3 xL yL 1-(1+0)*t3A1 xL yL 1)*zk k+((1+0)*t3A4 xL yL 1-(1+0)*t3A2 xL yL 1)*zk k^2 =
            (t3A3 xL yL 1+t3A4 xL yL 1*zk k)*(1+yk k+zk k) by simpa[add_zero,one_mul] using h2',mul_div_mul_left _ _ (hdy k)]
      have hdm:ιLM (algebraMap S M (t3DenW xS yS zS))=t3DenW xM yM zM :=
        map_evalDeg5 (ιLM.comp (algebraMap S M)) (t3CwVec 0) xS yS zS
      have hdenW_S_ne:t3DenW xM yM zM≠0:=fun h0 =>
        hD0 (by
          have h0':ιLM (algebraMap S M (t3DenW xS yS zS))=ιLM (algebraMap S M 0):=by rw[map_zero,map_zero];exact hdm.trans h0
          rw[IsFractionRing.injective S M (ιLM.injective h0'),map_zero])
      have hdenW_aff_ne:t3DenW xL yL 1≠0:=by
        rw[show t3DenW xL yL 1=t3DenW (ιLM (ιK c_hom)*xM) (ιLM (ιK c_hom)*yM) (ιLM (ιK c_hom)*zM) by
          rw[←hxyz_hom.1,←hxyz_hom.2.1,←hxyz_hom.2.2],t3DenW_homog]
        exact mul_ne_zero (pow_ne_zero 5 hcM) hdenW_S_ne
      change (∏ k:Fin 4,((a+b*yk k+c*zk k)/(1+yk k+zk k))) =
        t3ChowW a (b-a) (c-a) xM yM zM / ιLM (algebraMap S M (t3DenW xS yS zS))
      rw[hprod_rat,hdm,show t3ChowW a (b-a) (c-a) xM yM zM/t3DenW xM yM zM =
          t3ChowW a (b-a) (c-a) xL yL 1/t3DenW xL yL 1 by
        rw[show t3ChowW a (b-a) (c-a) xL yL 1=t3ChowW a (b-a) (c-a) (ιLM (ιK c_hom)*xM) (ιLM (ιK c_hom)*yM) (ιLM (ιK c_hom)*zM) by
            rw[←hxyz_hom.1,←hxyz_hom.2.1,←hxyz_hom.2.2],show t3DenW xL yL 1=t3DenW (ιLM (ιK c_hom)*xM) (ιLM (ιK c_hom)*yM) (ιLM (ιK c_hom)*zM) by
            rw[←hxyz_hom.1,←hxyz_hom.2.1,←hxyz_hom.2.2],t3ChowW_homog,t3DenW_homog,mul_div_mul_left _ _ (pow_ne_zero 5 hcM)],div_eq_div_iff hdet1_LM hdenW_aff_ne,mul_comm (t3ChowW _ _ _ _ _ _)]
      exact t3_chowW_det_eq_aff hQ_LM a (b-a) (c-a))
  have hdiv_Lk:∑ i:Fin 4,Finsupp.single (ptPlace (mapPt ιLk (specPt S ψ (Qs4 i)))) (1:ℤ) =
      mapDiv (ιLk.comp ιk) (T3DivPt P):=by
    rw[T3DivPt,mapDiv_comp,←specDiv_mapDiv_comm ιRS ιK φ ψ ιk (resAtPt_surj P) hcommK hcommk,hQs4,map_sum,map_sum];refine Finset.sum_congr rfl fun i _=>by rw[specDiv_ptPlace (R:=S) ψ,mapDiv_ptPlace]
  let:Algebra ℚ Lk:=(ιLk.comp ιk).toAlgebra;let eL:L →ₐ[ℚ] Lk:=IsAlgClosed.lift;have heL_comp:eL.toRingHom.comp ιL=ιLk.comp ιk:=by ext q;exact eL.commutes q
  obtain ⟨cP,hcP,hxP,hyP,hzP⟩:=mkPt_eq_iff.mp (hP_eq.symm.trans (by rw[hPgen_mk];exact specPt_mkPt_primitive (R:=R) φ hQR hprimR))
  have hdisj_L:Disjoint (divHom 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero).support (mapDiv ιL (T3DivPt P)).support:=by
    have h1:=hspec.1;rw[hdiv_Lk,←heL_comp,mapDiv_comp] at h1
    have hmap_L1:mapV 1 eL.toRingHom (linFormV1 (1:L) 1 1)=linFormV1 ((1:ℤ):Lk) ((1:ℤ):Lk) ((1:ℤ):Lk):=by
      ext m;simp[mapV,linFormV1,monToV]
    have hdm:Disjoint (mapDiv eL.toRingHom (divHom 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero)).support
        (mapDiv eL.toRingHom (mapDiv ιL (T3DivPt P))).support:=by
      have hdiv_eq:mapDiv eL.toRingHom (divHom 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero) =
          divHom 1 (linFormV1 ((1:ℤ):Lk) ((1:ℤ):Lk) ((1:ℤ):Lk)) hL1_Lk:=by
        rw[mapDiv_divHom eL.toRingHom];congr 1
      rwa[hdiv_eq]
    rw[Finset.disjoint_left];intro v hv1 hv2
    have hinf:=mapDiv_inf eL.toRingHom (divHom_nonneg 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero)
      (mapDiv_nonneg ιL (T3DivPt_nonneg P))
    have hinf0:mapDiv eL.toRingHom (divHom 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero ⊓ mapDiv ιL (T3DivPt P))=0:=by
      rw[hinf];ext u;have ha:=mapDiv_nonneg eL.toRingHom (divHom_nonneg 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero) u;have hb:=mapDiv_nonneg eL.toRingHom (mapDiv_nonneg ιL (T3DivPt_nonneg P)) u
      by_cases hu:u∈(mapDiv eL.toRingHom (divHom 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero)).support
      · have h0:=Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdm hu);simp only[Finsupp.inf_apply,Finsupp.zero_apply] at *;omega
      · have h0:=Finsupp.notMem_support_iff.mp hu;simp only[Finsupp.inf_apply,Finsupp.zero_apply] at *;omega
    have hv_pos:0< (divHom 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero ⊓ mapDiv ιL (T3DivPt P)) v:=by
      have ha:=divHom_nonneg 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero v;have hb:=mapDiv_nonneg ιL (T3DivPt_nonneg P) v;have h1':=Finsupp.mem_support_iff.mp hv1;have h2':=Finsupp.mem_support_iff.mp hv2;simp only[Finsupp.inf_apply,Finsupp.zero_apply] at *;omega
    have h0':=mapDiv_injective eL.toRingHom (hinf0.trans (map_zero _).symm);rw[h0'] at hv_pos;exact lt_irrefl 0 hv_pos
  refine ⟨hdisj_L,fun a b c hL hdisj=>eL.injective ?_⟩
  have hL_Lk:linFormV1 (eL a) (eL b) (eL c)≠0:=fun h0=>hL (by
    have hm:mapV 1 eL.toRingHom (linFormV1 a b c)=linFormV1 (eL a) (eL b) (eL c):=by ext m;simp[mapV,linFormV1,monToV]
    ext m;exact eL.injective ((congrFun (hm.trans h0) m).trans (map_zero _).symm))
  have hdisj_u:Disjoint (divFuncRaw (toFuncFieldUnit 1 (linFormV1 a b c) hL /
      toFuncFieldUnit 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero)).support (mapDiv ιL (T3DivPt P)).support:=by
    rw[Finset.disjoint_right];intro v hv;have h1:=Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hv);have h2:=Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj_L hv);rw[Finsupp.notMem_support_iff,divFuncRaw_apply,ordAt_div];simp only[divHom,Finsupp.add_apply,divFuncRaw_apply] at h1 h2;omega
  rw[←evalDiv_mapDiv eL.toRingHom _ hdisj_u]
  have hu_map:mapFuncFieldUnit eL.toRingHom (toFuncFieldUnit 1 (linFormV1 a b c) hL /
      toFuncFieldUnit 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero) =
      toFuncFieldUnit 1 (linFormV1 (eL a) (eL b) (eL c)) hL_Lk /
        toFuncFieldUnit 1 (linFormV1 ((1:ℤ):Lk) ((1:ℤ):Lk) ((1:ℤ):Lk)) hL1_Lk:=by
    rw[map_div];congr 1 <;> apply Units.ext <;>
      [change mapFuncField eL.toRingHom (toFuncField 1 _)=toFuncField 1 _;
       change mapFuncField eL.toRingHom (toFuncField 1 _)=toFuncField 1 _] <;>
      rw[mapFuncField_toFuncField] <;> congr 1 <;> ext m <;> simp[mapV,linFormV1,monToV]
  have hdisj_Lk:Disjoint (divHom 1 (linFormV1 (eL a) (eL b) (eL c)) hL_Lk).support
      (∑ i:Fin 4,Finsupp.single (ptPlace (mapPt ιLk (specPt S ψ (Qs4 i)))) (1:ℤ)).support:=by
    have hdiv_eq:divHom 1 (linFormV1 (eL a) (eL b) (eL c)) hL_Lk =
        mapDiv eL.toRingHom (divHom 1 (linFormV1 a b c) hL):=by
      rw[mapDiv_divHom eL.toRingHom];congr 1;ext m;simp[mapV,linFormV1,monToV]
    rw[hdiv_Lk,←heL_comp,mapDiv_comp,hdiv_eq];exact disjoint_mapDiv_eff eL.toRingHom (divHom_nonneg 1 _ hL) (mapDiv_nonneg ιL (T3DivPt_nonneg P)) hdisj
  rw[hu_map,←mapDiv_comp,heL_comp,←hdiv_Lk,hspec.2 (eL a) (eL b) (eL c) hL_Lk hdisj_Lk,eval₂_t3ChowWMv (ιLk.comp ψ)]
  have hxyz_e:eL (ιL x)=ιLk (ιk x)/\eL (ιL y)=ιLk (ιk y)/\eL (ιL z)=ιLk (ιk z) :=
    ⟨RingHom.congr_fun heL_comp x,RingHom.congr_fun heL_comp y,RingHom.congr_fun heL_comp z⟩
  change t3ChowW (eL a) (eL b-eL a) (eL c-eL a) (ιLk (ψ xS)) (ιLk (ψ yS)) (ιLk (ψ zS)) /
      ιLk (ψ (t3DenW xS yS zS)) =
    eL (t3ChowW a (b-a) (c-a) (ιL x) (ιL y) (ιL z)/t3DenW (ιL x) (ιL y) (ιL z))
  rw[show eL (t3ChowW a (b-a) (c-a) (ιL x) (ιL y) (ιL z)/t3DenW (ιL x) (ιL y) (ιL z)) =
      t3ChowW (eL a) (eL b-eL a) (eL c-eL a) (ιLk (ιk x)) (ιLk (ιk y)) (ιLk (ιk z)) /
      t3DenW (ιLk (ιk x)) (ιLk (ιk y)) (ιLk (ιk z)) by
    change eL.toRingHom _=_;simp only[map_div₀,t3ChowW,t3DenW,map_add,map_sub,map_mul,map_pow,map_evalDeg5 eL.toRingHom]
    simp only[AlgHom.toRingHom_eq_coe,RingHom.coe_coe,hxyz_e.1,hxyz_e.2.1,hxyz_e.2.2],show ιLk (ψ (t3DenW xS yS zS))=t3DenW (ιLk (ιk (φ xR))) (ιLk (ιk (φ yR))) (ιLk (ιk (φ zR))) by
      rw[t3DenW,map_evalDeg5,map_evalDeg5,hψ_xyz.1,hψ_xyz.2.1,hψ_xyz.2.2];rfl,hψ_xyz.1,hψ_xyz.2.1,hψ_xyz.2.2]
  have hcLk:ιLk (ιk cP)≠0:=fun h0=>hcP ((ιLk.comp ιk).injective (h0.trans (map_zero _).symm))
  rw[show ιLk (ιk x)=ιLk (ιk cP)*ιLk (ιk (φ xR)) by rw[←map_mul,←map_mul];exact congrArg (ιLk.comp ιk) hxP,show ιLk (ιk y)=ιLk (ιk cP)*ιLk (ιk (φ yR)) by rw[←map_mul,←map_mul];exact congrArg (ιLk.comp ιk) hyP,show ιLk (ιk z)=ιLk (ιk cP)*ιLk (ιk (φ zR)) by rw[←map_mul,←map_mul];exact congrArg (ιLk.comp ιk) hzP,t3ChowW_homog,t3DenW_homog,mul_div_mul_left _ _ (pow_ne_zero 5 hcLk)]
section DVRGauss
variable (R : Type*) {K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable def minValPoly {σ:Type*} (F:MvPolynomial σ K):ℤ :=
  if h:F.support.Nonempty then (F.support.image fun m=>valK R (F.coeff m)).min' (h.image _) else 0
lemma minValPoly_le_coeff {σ:Type*} {F:MvPolynomial σ K} {m:σ →₀ ℕ} (hm:F.coeff m≠0) :
    minValPoly R F<= valK R (F.coeff m):=by
  have hmem:m∈F.support:=MvPolynomial.mem_support_iff.mpr hm;simp only[minValPoly,show F.support.Nonempty from ⟨m,hmem⟩,↓reduceDIte];exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
lemma exists_coeff_eq_minValPoly {σ:Type*} {F:MvPolynomial σ K} (hF:F≠0) :
    ∃ m:σ →₀ ℕ,F.coeff m≠0/\valK R (F.coeff m)=minValPoly R F:=by
  have hne:F.support.Nonempty:=MvPolynomial.support_nonempty.mpr hF;have hmem:=Finset.min'_mem (F.support.image fun m=>valK R (F.coeff m)) (hne.image _)
  rcases Finset.mem_image.mp hmem with ⟨m,hm,heq⟩
  exact ⟨m,MvPolynomial.mem_support_iff.mp hm,by simp only[minValPoly,hne,↓reduceDIte];exact heq⟩
lemma minValPoly_C_mul {σ:Type*} {c:K} (hc:c≠0) {F:MvPolynomial σ K} (hF:F≠0) :
    minValPoly R (MvPolynomial.C c*F)=valK R c+minValPoly R F:=by
  have hCF:MvPolynomial.C c*F≠0:=mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc) hF;obtain ⟨m1,hm1,he1⟩:=exists_coeff_eq_minValPoly R hF;obtain ⟨m2,hm2,he2⟩:=exists_coeff_eq_minValPoly R hCF;refine le_antisymm ?_ ?_
  · have h1:(MvPolynomial.C c*F).coeff m1≠0:=by rw[MvPolynomial.coeff_C_mul];exact mul_ne_zero hc hm1
    have:=minValPoly_le_coeff R h1;rw[MvPolynomial.coeff_C_mul,valK_mul R hc hm1,he1] at this;exact this
  · rw[MvPolynomial.coeff_C_mul] at hm2 he2
    have hF2:F.coeff m2≠0:=right_ne_zero_of_mul hm2;rw[←he2,valK_mul R hc hF2];linarith [minValPoly_le_coeff R hF2]
lemma minValPoly_map_eq_zero {σ:Type*} (F0:MvPolynomial σ R)
    (hred:MvPolynomial.map (IsLocalRing.residue R) F0≠0) :
    minValPoly R (MvPolynomial.map (algebraMap R K) F0)=0:=by
  have hFK:MvPolynomial.map (algebraMap R K) F0≠0:=fun h0=>hred (by
    ext m;rw[MvPolynomial.coeff_map];have hK:=congrArg (fun p=>p.coeff m) h0
    rw[MvPolynomial.coeff_map] at hK;have h0m:(0:MvPolynomial σ K).coeff m=0:=rfl;rw[h0m] at hK;rw[IsFractionRing.injective R K (hK.trans (map_zero _).symm),map_zero];rfl)
  obtain ⟨m,hm⟩:∃ m,(MvPolynomial.map (IsLocalRing.residue R) F0).coeff m≠0:=by
    by_contra h;push Not at h;exact hred (MvPolynomial.ext _ _ fun m=>h m)
  rw[MvPolynomial.coeff_map] at hm
  have hmu:IsUnit (F0.coeff m):=by
    by_contra hnu;exact hm (Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
  refine le_antisymm ?_ ?_
  · have hcm:(MvPolynomial.map (algebraMap R K) F0).coeff m≠0:=by
      rw[MvPolynomial.coeff_map];exact fun h0=>hmu.ne_zero (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
    have:=minValPoly_le_coeff R hcm;rwa[MvPolynomial.coeff_map,(valK_algebraMap_eq_zero_iff_isUnit R hmu.ne_zero).mpr hmu] at this
  · obtain ⟨m0,_,he0⟩:=exists_coeff_eq_minValPoly R hFK
    rw[←he0,MvPolynomial.coeff_map];exact valK_algebraMap_nonneg R _
lemma minValPoly_mul {σ:Type*} {F G:MvPolynomial σ K} (hF:F≠0) (hG:G≠0) :
    minValPoly R (F*G)=minValPoly R F+minValPoly R G:=by
  obtain ⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible R;have hϖ0:ϖ≠0:=hϖ.ne_zero;have hϖK:algebraMap R K ϖ≠0:=fun h0=>hϖ0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  have hvϖ:valK R (algebraMap R K ϖ)=1:=by rw[valK_algebraMap R hϖ0,valR_uniformizer R hϖ];rfl
  have hscale:∀ {P:MvPolynomial σ K},P≠0->∃ P0:MvPolynomial σ R,MvPolynomial.map (IsLocalRing.residue R) P0≠0/\P=MvPolynomial.C ((algebraMap R K ϖ)^minValPoly R P)*MvPolynomial.map (algebraMap R K) P0:=fun {P} hP=>by
    let n:=minValPoly R P;let c:K:=(algebraMap R K ϖ)^(-n);have hc:c≠0:=zpow_ne_zero _ hϖK
    have hmem:∀ m,∃ a:R,algebraMap R K a=c*P.coeff m:=fun m=>by
      by_cases hm:P.coeff m=0
      · exact ⟨0,by simp[hm]⟩
      · refine exists_mem_R_of_valK_nonneg R (mul_ne_zero hc hm) ?_
        rw[valK_mul R hc hm,valK_zpow R hϖK,hvϖ];have:=minValPoly_le_coeff R hm;omega
    choose a ha using hmem
    let P0:MvPolynomial σ R:=∑ m∈P.support,MvPolynomial.monomial m (a m)
    have hP0_c:∀ m,P0.coeff m=a m:=fun m=>by
      rw[MvPolynomial.coeff_sum];simp only[MvPolynomial.coeff_monomial]
      by_cases hm:m∈P.support
      · rw[Finset.sum_eq_single m (fun b _ hbm=>by simp[hbm]) (fun h=>absurd hm h)];simp
      · rw[Finset.sum_eq_zero fun b hb=>by simp[show b≠m from fun h=>hm (h▸hb)]]
        exact (IsFractionRing.injective R K (by rw[ha m,MvPolynomial.notMem_support_iff.mp hm,mul_zero,map_zero])).symm
    have hP0_red:MvPolynomial.map (IsLocalRing.residue R) P0≠0:=by
      obtain ⟨m0,hm0,he0⟩:=exists_coeff_eq_minValPoly R hP;intro h0;have hc0:=congrArg (fun q=>q.coeff m0) h0
      rw[MvPolynomial.coeff_map,hP0_c] at hc0;have hc0':IsLocalRing.residue R (a m0)=0:=hc0;have ha0_ne:a m0≠0:=fun hz=>mul_ne_zero hc hm0 (by rw[←ha m0,hz,map_zero])
      have hv0:valK R (algebraMap R K (a m0))=0:=by
        rw[ha m0,valK_mul R hc hm0,valK_zpow R hϖK,hvϖ,he0];dsimp only[n];ring
      exact (IsLocalRing.mem_maximalIdeal (a m0)).mp (Ideal.Quotient.eq_zero_iff_mem.mp hc0')
        ((valK_algebraMap_eq_zero_iff_isUnit R ha0_ne).mp hv0)
    refine ⟨P0,hP0_red,MvPolynomial.ext _ _ fun m=>?_⟩
    rw[MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map,hP0_c,ha m,←mul_assoc,←zpow_add₀ hϖK,add_neg_cancel,zpow_zero,one_mul]
  obtain ⟨F0,hF0,hFeq⟩:=hscale hF;obtain ⟨G0,hG0,hGeq⟩:=hscale hG;have hFG0:MvPolynomial.map (IsLocalRing.residue R) (F0*G0)≠0:=by rw[map_mul];exact mul_ne_zero hF0 hG0
  have hFG_eq:F*G=MvPolynomial.C ((algebraMap R K ϖ)^(minValPoly R F+minValPoly R G))*MvPolynomial.map (algebraMap R K) (F0*G0):=by
    conv_lhs=>rw[hFeq,hGeq]
    rw[map_mul,zpow_add₀ hϖK,map_mul];ring
  have hmap_ne:MvPolynomial.map (algebraMap R K) (F0*G0)≠0:=fun h0=>hFG0 (by
    ext m;rw[MvPolynomial.coeff_map];have hK:=congrArg (fun p=>p.coeff m) h0;rw[MvPolynomial.coeff_map] at hK
    have h0m:(0:MvPolynomial σ K).coeff m=0:=rfl;rw[h0m] at hK;rw[IsFractionRing.injective R K (hK.trans (map_zero _).symm),map_zero];rfl)
  rw[hFG_eq,minValPoly_C_mul R (zpow_ne_zero _ hϖK) hmap_ne,minValPoly_map_eq_zero R (F0*G0) hFG0,valK_zpow R hϖK,hvϖ,mul_one,add_zero]
lemma minValPoly_prod {σ ι:Type*} (s:Finset ι) (f:ι->MvPolynomial σ K) (hf:∀ i∈s,f i≠0) :
    minValPoly R (∏ i∈s,f i)=∑ i∈s,minValPoly R (f i):=by
  induction s using Finset.induction_on with
  | empty =>
    simp only[Finset.prod_empty,Finset.sum_empty];have h1:(1:MvPolynomial σ K)=MvPolynomial.map (algebraMap R K) 1:=by simp
    rw[h1];exact minValPoly_map_eq_zero R 1 (by simp)
  | insert a s ha ih =>
    rw[Finset.prod_insert ha,Finset.sum_insert ha,minValPoly_mul R (hf a (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr fun i hi=>hf i (Finset.mem_insert_of_mem hi)),ih fun i hi=>hf i (Finset.mem_insert_of_mem hi)]
private lemma minValPoly_lin_aux {σ:Type*} [DecidableEq σ] {n:ℕ} (s:Fin n->σ) (hs:Function.Injective s)
    (v:Fin n->R) (hne:∃ i,v i≠0) :
    let F:MvPolynomial σ K:=∑ i:Fin n,MvPolynomial.C (algebraMap R K (v i))*MvPolynomial.X (s i)
    (∀ i,v i≠0->minValPoly R F<= (valR R (v i):ℤ))/\(∃ i,v i≠0/\minValPoly R F=(valR R (v i):ℤ)):=by
  intro F
  have hc:∀ i,F.coeff (Finsupp.single (s i) 1)=algebraMap R K (v i):=fun i=>by
    rw[MvPolynomial.coeff_sum,Finset.sum_eq_single i]
    · simp[MvPolynomial.coeff_X]
    · intro j _ hji;simp[MvPolynomial.coeff_X,Finsupp.single_eq_single_iff,hs.ne hji]
    · intro h;exact absurd (Finset.mem_univ i) h
  have hinj:∀ {a:R},a≠0->algebraMap R K a≠0:=fun ha h0=>ha (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  have hFne:F≠0:=by
    rcases hne with ⟨i,hi⟩;exact fun h0=>hinj hi (by rw[←hc i,h0];rfl)
  refine ⟨fun i hi=>by have:=minValPoly_le_coeff R (F:=F) (m:=Finsupp.single (s i) 1) (by rw[hc i];exact hinj hi);rwa[hc i,valK_algebraMap R hi] at this,?_⟩
  obtain ⟨m,hm,he⟩:=exists_coeff_eq_minValPoly R hFne
  have hex:∃ i,Finsupp.single (s i) 1=m:=by
    by_contra hnot;push Not at hnot;apply hm
    rw[MvPolynomial.coeff_sum];exact Finset.sum_eq_zero fun j _=>by simp[MvPolynomial.coeff_X,hnot j]
  rcases hex with ⟨i,rfl⟩;rw[hc i] at hm he
  have hi:v i≠0:=fun h0=>hm (by rw[h0,map_zero])
  exact ⟨i,hi,by rw[←he,valK_algebraMap R hi]⟩
lemma minValPoly_lin2 {a b:R} (hab:a≠0\/b≠0) :
    minValPoly R (MvPolynomial.C (algebraMap R K a)*MvPolynomial.X (0:Fin 2)+MvPolynomial.C (algebraMap R K b)*MvPolynomial.X (1:Fin 2))=minVal3 R 0 a b:=by
  have haux:=minValPoly_lin_aux R (K:=K) (s:=id) Function.injective_id ![a,b] (by rcases hab with h | h;exact ⟨0,h⟩;exact ⟨1,h⟩)
  simp only[Fin.sum_univ_two,id_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] at haux;refine le_antisymm (minVal3_ge R (Or.inr hab) (fun h=>absurd rfl h) (haux.1 0) (haux.1 1)) ?_
  rcases haux.2 with ⟨i,hi,heq⟩;rw[heq];fin_cases i
  · exact (minVal3_le R).2.1 hi
  · exact (minVal3_le R).2.2 hi
lemma minValPoly_lin3 {a b c:R} (habc:a≠0\/b≠0\/c≠0) :
    minValPoly R (MvPolynomial.C (algebraMap R K a)*MvPolynomial.X (0:Fin 3)+MvPolynomial.C (algebraMap R K b)*MvPolynomial.X (1:Fin 3)+MvPolynomial.C (algebraMap R K c)*MvPolynomial.X (2:Fin 3))=minVal3 R a b c:=by
  have haux:=minValPoly_lin_aux R (K:=K) (s:=id) Function.injective_id ![a,b,c]
    (by rcases habc with h | h | h;exact ⟨0,h⟩;exact ⟨1,h⟩;exact ⟨2,h⟩)
  simp only[Fin.sum_univ_three,id_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] at haux;refine le_antisymm (minVal3_ge R habc (haux.1 0) (haux.1 1) (haux.1 2)) ?_;rcases haux.2 with ⟨i,hi,heq⟩;rw[heq];fin_cases i
  · exact (minVal3_le R).1 hi
  · exact (minVal3_le R).2.1 hi
  · exact (minVal3_le R).2.2 hi
lemma minValPoly_sum_monomial_bounds {σ ι:Type*} [Fintype ι] [DecidableEq ι]
    (e:ι->(σ →₀ ℕ)) (he:Function.Injective e) (c:ι->K) :
    let F:MvPolynomial σ K:=∑ i:ι,MvPolynomial.monomial (e i) (c i)
    (∀ j,c j≠0->minValPoly R F<= valK R (c j))/\(∀ n:ℤ,(∃ j,c j≠0)->(∀ j,c j≠0->n<= valK R (c j))->n<= minValPoly R F):=by
  intro F
  have hcoeff:∀ j,F.coeff (e j)=c j:=fun j=>by
    rw[MvPolynomial.coeff_sum,Finset.sum_eq_single j]
    · simp[MvPolynomial.coeff_monomial]
    · intro i _ hij;simp[MvPolynomial.coeff_monomial,he.ne hij]
    · intro h;exact absurd (Finset.mem_univ _) h
  refine ⟨fun j hj=>by simpa[hcoeff j] using minValPoly_le_coeff R (F:=F) (m:=e j) (by rwa[hcoeff j]),fun n ⟨j0,hj0⟩ hle=>?_⟩
  have hFne:F≠0:=fun h0=>hj0 (by rw[←hcoeff j0,h0];rfl)
  obtain ⟨m,hm,heq⟩:=exists_coeff_eq_minValPoly R hFne;rw[←heq]
  have hmem:∃ j,e j=m:=by
    by_contra hnot;push Not at hnot;apply hm
    rw[MvPolynomial.coeff_sum];exact Finset.sum_eq_zero fun j _=>by simp[MvPolynomial.coeff_monomial,hnot j]
  rcases hmem with ⟨j,rfl⟩;rw[hcoeff j] at hm ⊢;exact hle j hm
end DVRGauss
def F4_prim {R:Type*} [CommRing R] (x y z:R):R :=
  x^4-4*x^3*y+2*x^2*y^2+4*x^2*y*z-x^2*z^2+x*y^3-x*y^2*z+3*x*y*z^2-6*x*z^3+y^2*z^2-4*y*z^3+4*z^4
def G5_prim {R:Type*} [CommRing R] (x y z:R):R :=
  -x^4*y+4*x^3*y^2-2*x^2*y^3-3*x^2*y^2*z+6*x^2*y*z^2-4*x^2*z^3-x*y^4-9*x*y^2*z^2+3*x*z^4-y^3*z^2+3*y^2*z^3-5*y*z^4+4*z^5
def Hess_prim {R:Type*} [CommRing R] (x y z:R):R :=
  x^6-3*x^5*y-4*x^5*z+4*x^4*y^2+7*x^4*y*z+9*x^4*z^2-7*x^3*y^3-7*x^3*y^2*z+x^3*y*z^2-11*x^3*z^3+5*x^2*y^4+24*x^2*y^3*z-15*x^2*y^2*z^2-29*x^2*y*z^3+14*x^2*z^4-x*y^5-15*x*y^4*z-18*x*y^3*z^2+44*x*y^2*z^3+18*x*y*z^4-14*x*z^5-y^6+9*y^5*z -
  y^4*z^2+y^3*z^3-6*y^2*z^4-15*y*z^5+9*z^6
def qfDxxHalf {R:Type*} [CommRing R] (x y z:R):R:=3*x*z-y^2-3*z^2
def qfDyyHalf {R:Type*} [CommRing R] (x y z:R):R:=-x^2+3*x*y+z^2
def qfDzzHalf {R:Type*} [CommRing R] (x y z:R):R :=
  -3*x^2+2*x*y+3*x*z+y^2-9*y*z+6*z^2
theorem two_mul_qfDxxHalf {R:Type*} [CommRing R] (x y z:R):2*qfDxxHalf x y z=qfDxx x y z:=by
  simp only[qfDxxHalf,qfDxx];ring
theorem two_mul_qfDyyHalf {R:Type*} [CommRing R] (x y z:R):2*qfDyyHalf x y z=qfDyy x y z:=by
  simp only[qfDyyHalf,qfDyy];ring
theorem two_mul_qfDzzHalf {R:Type*} [CommRing R] (x y z:R):2*qfDzzHalf x y z=qfDzz x y z:=by
  simp only[qfDzzHalf,qfDzz];ring
theorem nine_mul_F4_prim {R:Type*} [CommRing R] (x y z:R) :
    9*F4_prim x y z=F4 x y z+10*qfPoly x y z:=by
  simp only[F4_prim,F4,qfPoly];ring
theorem four_mul_G5_prim {R:Type*} [CommRing R] (x y z:R) :
    4*G5_prim x y z=G5 x y z-(17*y-16*z)*qfPoly x y z:=by
  simp only[G5_prim,G5,qfPoly];ring
theorem eighteen_mul_Hess_prim {R:Type*} [CommRing R] (x y z:R) :
    18*Hess_prim x y z=hessQf x y z+(6*x*y-6*y^2-6*z^2)*qfPoly x y z:=by
  simp only[Hess_prim,hessQf_eq,qfPoly];ring
theorem F4_prim_100 {R:Type*} [CommRing R]:F4_prim (1:R) 0 0=1:=by simp[F4_prim]
theorem Hess_prim_100 {R:Type*} [CommRing R]:Hess_prim (1:R) 0 0=1:=by simp[Hess_prim]
theorem G5_prim_P0_lead {R:Type*} [CommRing R] (t:R) :
    G5_prim 1 t (t^2)=-t+t^2*(4-2*t-4*t^2+6*t^3-13*t^4-t^5+6*t^6-5*t^7+4*t^8):=by
  simp only[G5_prim];ring
theorem F4_prim_homog {R:Type*} [CommRing R] (t x y z:R) :
    F4_prim (t*x) (t*y) (t*z)=t^4*F4_prim x y z:=by simp only[F4_prim];ring
theorem G5_prim_homog {R:Type*} [CommRing R] (t x y z:R) :
    G5_prim (t*x) (t*y) (t*z)=t^5*G5_prim x y z:=by simp only[G5_prim];ring
theorem Hess_prim_homog {R:Type*} [CommRing R] (t x y z:R) :
    Hess_prim (t*x) (t*y) (t*z)=t^6*Hess_prim x y z:=by simp only[Hess_prim];ring
theorem curvX_half_eq {R:Type*} [CommRing R] (x y z:R) :
    qfDyyHalf x y z*(qfDz x y z)^2-qfDyz x y z*qfDy x y z*qfDz x y z+qfDzzHalf x y z*(qfDy x y z)^2 =
    -(x^2*Hess_prim x y z)+(8*x^4-29*x^3*y-8*x^3*z+13*x^2*y^2+48*x^2*y*z-35*x^2*z^2+8*x*y^3-72*x*y^2*z+32*x*y*z^2+56*x*z^3-8*y^2*z^2+24*y*z^3-38*z^4)*qfPoly x y z:=by
  simp only[qfDyyHalf,qfDyz,qfDzzHalf,qfDy,qfDz,Hess_prim,qfPoly];ring
theorem curvY_half_eq {R:Type*} [CommRing R] (x y z:R) :
    qfDxxHalf x y z*(qfDz x y z)^2-qfDxz x y z*qfDx x y z*qfDz x y z+qfDzzHalf x y z*(qfDx x y z)^2 =
    -(y^2*Hess_prim x y z)+(-6*x^4+24*x^3*z+8*x^2*y^2-60*x^2*z^2-5*x*y^3-24*x*y*z^2+72*x*z^3-3*y^4+24*y^3*z-35*y^2*z^2+56*y*z^3-54*z^4)*qfPoly x y z:=by
  simp only[qfDxxHalf,qfDxz,qfDzzHalf,qfDx,qfDz,Hess_prim,qfPoly];ring
theorem curvZ_half_eq {R:Type*} [CommRing R] (x y z:R) :
    qfDxxHalf x y z*(qfDy x y z)^2-qfDxy x y z*qfDx x y z*qfDy x y z+qfDyyHalf x y z*(qfDx x y z)^2 =
    -(z^2*Hess_prim x y z)+(-8*x^3*z-8*x^2*y^2+24*x^2*y*z+8*x^2*z^2+8*x*y^3-13*x*y*z^2+8*x*z^3-6*y^4-11*y^2*z^2-11*z^4)*qfPoly x y z:=by
  simp only[qfDxxHalf,qfDxy,qfDyyHalf,qfDx,qfDy,Hess_prim,qfPoly];ring
theorem nine_mul_curvX_hessQf {R:Type*} [CommRing R] (x y z:R) :
    9*(qfDyy x y z*(qfDz x y z)^2-2*qfDyz x y z*qfDy x y z*qfDz x y z+qfDzz x y z*(qfDy x y z)^2)+x^2*hessQf x y z =
    (18*(8*x^4-29*x^3*y-8*x^3*z+13*x^2*y^2+48*x^2*y*z-35*x^2*z^2+8*x*y^3-72*x*y^2*z+32*x*y*z^2+56*x*z^3-8*y^2*z^2+24*y*z^3-38*z^4)-x^2*(6*x*y-6*y^2-6*z^2))*qfPoly x y z:=by
  have h1:=curvX_half_eq x y z;have h2:=eighteen_mul_Hess_prim x y z;have hd1:=two_mul_qfDyyHalf x y z;have hd2:=two_mul_qfDzzHalf x y z;linear_combination 18*h1-x^2*h2+9*(qfDz x y z)^2*(-hd1)+9*(qfDy x y z)^2*(-hd2)
def psi1PrimNum {R:Type*} [CommRing R] (x y z:R):R :=
  (F4_prim x y z)^3*qfDx x y z*(lineL0 x y z)^13
def psi1PrimDen {R:Type*} [CommRing R] (x y z:R):R :=
  z^9*Hess_prim x y z*(lineL1 x y z)^13
def psi2PrimNum {R:Type*} [CommRing R] (x y z:R):R :=
  -(G5_prim x y z*(x-y - z))
def psi2PrimDen {R:Type*} [CommRing R] (x y z:R):R :=
  F4_prim x y z*(x-z)*z
theorem psi1PrimNum_homog {R:Type*} [CommRing R] (t x y z:R) :
    psi1PrimNum (t*x) (t*y) (t*z)=t^28*psi1PrimNum x y z:=by
  simp only[psi1PrimNum,F4_prim_homog,qfDx,lineL0];ring
theorem psi1PrimDen_homog {R:Type*} [CommRing R] (t x y z:R) :
    psi1PrimDen (t*x) (t*y) (t*z)=t^28*psi1PrimDen x y z:=by
  simp only[psi1PrimDen,Hess_prim_homog,lineL1];ring
theorem psi2PrimNum_homog {R:Type*} [CommRing R] (t x y z:R) :
    psi2PrimNum (t*x) (t*y) (t*z)=t^6*psi2PrimNum x y z:=by
  simp only[psi2PrimNum,G5_prim_homog];ring
theorem psi2PrimDen_homog {R:Type*} [CommRing R] (t x y z:R) :
    psi2PrimDen (t*x) (t*y) (t*z)=t^6*psi2PrimDen x y z:=by
  simp only[psi2PrimDen,F4_prim_homog];ring
def psi1PrimVal (P:QfPoint ℚ):ℚ :=
  Quotient.lift (fun t:QfTriple ℚ=>psi1PrimNum t.x t.y t.z/psi1PrimDen t.x t.y t.z)
    (fun a b h=>by
      rcases h with ⟨c,hc,hx,hy,hz⟩
      rw[hx,hy,hz,psi1PrimNum_homog,psi1PrimDen_homog];exact mul_div_mul_left _ _ (pow_ne_zero 28 hc)) P
def psi2PrimVal (P:QfPoint ℚ):ℚ :=
  Quotient.lift (fun t:QfTriple ℚ=>psi2PrimNum t.x t.y t.z/psi2PrimDen t.x t.y t.z)
    (fun a b h=>by
      rcases h with ⟨c,hc,hx,hy,hz⟩
      rw[hx,hy,hz,psi2PrimNum_homog,psi2PrimDen_homog];exact mul_div_mul_left _ _ (pow_ne_zero 6 hc)) P
theorem psi1PrimVal_mkPt {x y z:ℚ} (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0) :
    psi1PrimVal (mkPt x y z hne hQ)=psi1PrimNum x y z/psi1PrimDen x y z:=rfl
theorem psi2PrimVal_mkPt {x y z:ℚ} (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0) :
    psi2PrimVal (mkPt x y z hne hQ)=psi2PrimNum x y z/psi2PrimDen x y z:=rfl
theorem psi1PrimVal_eq_scale {x y z:ℚ} (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0) :
    psi1PrimVal (mkPt x y z hne hQ)=(2/81:ℚ)*(psi1Num x y z/psi1Den x y z):=by
  rw[psi1PrimVal_mkPt]
  have hF:F4_prim x y z=F4 x y z/9:=by
    have h:=nine_mul_F4_prim x y z;rw[hQ,mul_zero,add_zero] at h;linear_combination h/9
  have hH:Hess_prim x y z=hessQf x y z/18:=by
    have h:=eighteen_mul_Hess_prim x y z;rw[hQ,mul_zero,add_zero] at h;linear_combination h/18
  simp only[psi1PrimNum,psi1PrimDen,psi1Num,psi1Den,hF,hH];ring
theorem psi2PrimVal_eq_scale {x y z:ℚ} (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0) :
    psi2PrimVal (mkPt x y z hne hQ)=(-9/4:ℚ)*(psi2Num x y z/psi2Den x y z):=by
  rw[psi2PrimVal_mkPt]
  have hF:F4_prim x y z=F4 x y z/9:=by
    have h:=nine_mul_F4_prim x y z;rw[hQ,mul_zero,add_zero] at h;linear_combination h/9
  have hG:G5_prim x y z=G5 x y z/4:=by
    have h:=four_mul_G5_prim x y z;rw[hQ,mul_zero,sub_zero] at h;linear_combination h/4
  have hn:psi2PrimNum x y z=-(psi2Num x y z)/4:=by simp only[psi2PrimNum,psi2Num,hG];ring
  have hd:psi2PrimDen x y z=psi2Den x y z/9:=by simp only[psi2PrimDen,psi2Den,hF];ring
  rw[hn,hd];ring
def NotKnownRatPt (P:QfPoint ℚ):Prop :=
  P≠P0_pt ℚ/\P≠P1_pt ℚ/\P≠P2_pt ℚ/\P≠P3_pt ℚ/\P≠P4_pt ℚ/\P≠P5_pt ℚ/\P≠P6_pt ℚ
def R_qx {R:Type*} [CommRing R] (y:R):R :=
  -y^10+4*y^9-14*y^8+52*y^7-119*y^6+248*y^5-382*y^4+308*y^3-165*y^2+96*y-32
lemma qfDx_elim {R:Type*} [CommRing R] (x y:R) :
    (6*x*y^4-18*x*y^3+36*x*y^2-36*x*y+36*x-4*y^6+15*y^5-36*y^4+75*y^3-66*y^2+9*y-36)*qfPoly x y 1+(-2*x^2*y^4+6*x^2*y^3-12*x^2*y^2+12*x^2*y-12*x^2+2*x*y^6-7*x*y^5+18*x*y^4-35*x*y^3+38*x*y^2-15*x*y+24*x-y^7+4*y^6-8*y^5+18*y^4-22*y^3+22*y^2-29*y+4)*qfDx x y 1=R_qx y:=by
  simp only[qfPoly,qfDx,R_qx];ring
lemma rat_root_mod_p {d:ℕ} (p:ℕ) [Fact p.Prime] (c:Fin (d+1)->ℤ)
    (hno:∀ a b:ZMod p,(a≠0\/b≠0)->∑ i:Fin (d+1),(c i:ZMod p)*a^i.val*b^(d-i.val)≠0)
    (r:ℚ) (hr:∑ i:Fin (d+1),(c i:ℚ)*r^i.val=0):False:=by
  have hb0:(r.den:ℚ)≠0:=Nat.cast_ne_zero.mpr r.den_ne_zero;have hr_eq:r=(r.num:ℚ)/(r.den:ℚ):=(Rat.num_div_den r).symm
  have hZ_Q:((∑ i:Fin (d+1),c i*r.num^i.val*(r.den:ℤ)^(d-i.val):ℤ):ℚ)=0:=by
    have hmul:(r.den:ℚ)^d*(∑ i:Fin (d+1),(c i:ℚ)*r^i.val)=0:=by rw[hr,mul_zero]
    rw[Finset.mul_sum] at hmul
    push_cast;rw[←hmul]
    refine Finset.sum_congr rfl fun i _=>?_
    have hri:r^i.val=(r.num:ℚ)^i.val/(r.den:ℚ)^i.val:=by
      conv_lhs=>rw[hr_eq,div_pow]
    rw[hri];have hi:i.val<= d:=Nat.le_of_lt_succ i.isLt
    have hpow:(r.den:ℚ)^d=(r.den:ℚ)^i.val*(r.den:ℚ)^(d-i.val):=by
      rw[←pow_add,Nat.add_sub_of_le hi]
    rw[hpow];field_simp[hb0]
  have hZ:∑ i:Fin (d+1),c i*r.num^i.val*(r.den:ℤ)^(d-i.val)=0 :=
    Int.cast_eq_zero.mp hZ_Q
  have hmod:∑ i:Fin (d+1),(c i:ZMod p)*(r.num:ZMod p)^i.val*((r.den:ℤ):ZMod p)^(d-i.val)=0:=by
    have:=congrArg (Int.castRingHom (ZMod p)) hZ;simpa only[map_sum,map_mul,map_pow,map_zero,Int.coe_castRingHom] using this
  have hne:(r.num:ZMod p)≠0\/((r.den:ℤ):ZMod p)≠0:=by
    by_contra hboth;push Not at hboth
    have hd1:(p:ℤ) ∣ r.num:=(ZMod.intCast_zmod_eq_zero_iff_dvd r.num p).mp hboth.1;have hd2:(p:ℤ) ∣ (r.den:ℤ):=(ZMod.intCast_zmod_eq_zero_iff_dvd (r.den:ℤ) p).mp hboth.2;have hpn:p ∣ r.num.natAbs:=Int.natCast_dvd.mp hd1;have hpd:p ∣ r.den:=Int.natCast_dvd_natCast.mp hd2;have h1:p ∣ Nat.gcd r.num.natAbs r.den:=Nat.dvd_gcd hpn hpd;rw[r.reduced] at h1;exact (Fact.out:p.Prime).not_dvd_one h1
  exact hno (r.num:ZMod p) ((r.den:ℤ):ZMod p) hne hmod
lemma exists_prim_Z_rep (P:QfPoint ℚ) :
    ∃ x y z:ℤ,(∀ p:ℕ,p.Prime->(x:ZMod p)≠0\/(y:ZMod p)≠0\/(z:ZMod p)≠0)/\qfPoly x y z=0/\∃ hne:(x:ℚ)≠0\/(y:ℚ)≠0\/(z:ℚ)≠0,∃ hQ:qfPoly (x:ℚ) (y:ℚ) (z:ℚ)=0,P=mkPt (x:ℚ) (y:ℚ) (z:ℚ) hne hQ:=by
  induction P using Quotient.inductionOn with
  | h t =>
    let d:ℤ:=(t.x.den*t.y.den*t.z.den:ℕ);have hd0:(d:ℚ)≠0:=by dsimp[d];positivity
    let x0:ℤ:=t.x.num*(t.y.den*t.z.den:ℕ);let y0:ℤ:=t.y.num*(t.x.den*t.z.den:ℕ);let z0:ℤ:=t.z.num*(t.x.den*t.y.den:ℕ);have hm:∀ q:ℚ,(q.den:ℚ)*q=q.num:=fun q=>by rw[mul_comm,Rat.mul_den_eq_num]
    have hx0:(x0:ℚ)=d*t.x:=by dsimp[x0,d];push_cast;linear_combination -(t.y.den*t.z.den:ℚ)*hm t.x
    have hy0:(y0:ℚ)=d*t.y:=by dsimp[y0,d];push_cast;linear_combination -(t.x.den*t.z.den:ℚ)*hm t.y
    have hz0:(z0:ℚ)=d*t.z:=by dsimp[z0,d];push_cast;linear_combination -(t.x.den*t.y.den:ℚ)*hm t.z
    let g:ℕ:=Nat.gcd x0.natAbs (Nat.gcd y0.natAbs z0.natAbs)
    have hg0:g≠0:=fun h0=>by
      have h1:=Nat.eq_zero_of_gcd_eq_zero_left h0;have h23:=Nat.eq_zero_of_gcd_eq_zero_right h0;have h2:=Nat.eq_zero_of_gcd_eq_zero_left h23;have h3:=Nat.eq_zero_of_gcd_eq_zero_right h23;rcases t.hne with h | h | h
      · exact mul_ne_zero hd0 h (by rw[←hx0,Int.natAbs_eq_zero.mp h1,Int.cast_zero])
      · exact mul_ne_zero hd0 h (by rw[←hy0,Int.natAbs_eq_zero.mp h2,Int.cast_zero])
      · exact mul_ne_zero hd0 h (by rw[←hz0,Int.natAbs_eq_zero.mp h3,Int.cast_zero])
    rcases Int.natCast_dvd.mpr (Nat.gcd_dvd_left x0.natAbs (Nat.gcd y0.natAbs z0.natAbs)) with ⟨x,hxeq⟩
    rcases Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left y0.natAbs z0.natAbs)) with ⟨y,hyeq⟩
    rcases Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right y0.natAbs z0.natAbs)) with ⟨z,hzeq⟩
    have hprim:∀ p:ℕ,p.Prime->(x:ZMod p)≠0\/(y:ZMod p)≠0\/(z:ZMod p)≠0:=fun p hp=>by
      by_contra hall;push Not at hall
      have hdvd:∀ a:ℤ,(a:ZMod p)=0->p ∣ a.natAbs:=fun a ha=>Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha)
      have hpg:g*p ∣ g:=Nat.dvd_gcd (by rw[hxeq,Int.natAbs_mul,Int.natAbs_natCast];exact Nat.mul_dvd_mul_left g (hdvd x hall.1))
        (Nat.dvd_gcd (by rw[hyeq,Int.natAbs_mul,Int.natAbs_natCast];exact Nat.mul_dvd_mul_left g (hdvd y hall.2.1))
          (by rw[hzeq,Int.natAbs_mul,Int.natAbs_natCast];exact Nat.mul_dvd_mul_left g (hdvd z hall.2.2)))
      rcases hpg with ⟨k,hk⟩
      exact hp.ne_one (Nat.eq_one_of_mul_eq_one_right (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0) (by linarith)))
    have hneQ:(x:ℚ)≠0\/(y:ℚ)≠0\/(z:ℚ)≠0:=by
      have hz0':∀ a:ℤ,(a:ZMod 2)≠0->(a:ℚ)≠0:=fun a ha h0=>ha (by rw[Int.cast_eq_zero.mp h0,Int.cast_zero])
      rcases hprim 2 Nat.prime_two with h | h | h
      · exact Or.inl (hz0' x h)
      · exact Or.inr (Or.inl (hz0' y h))
      · exact Or.inr (Or.inr (hz0' z h))
    have hgQ:(g:ℚ)≠0:=Nat.cast_ne_zero.mpr hg0
    have hQQ:qfPoly (x:ℚ) (y:ℚ) (z:ℚ)=0:=by
      have h2:qfPoly ((g:ℚ)*x) ((g:ℚ)*y) ((g:ℚ)*z)=0:=by
        have hx':(g:ℚ)*x=d*t.x:=by rw[←hx0,hxeq];push_cast;ring
        have hy':(g:ℚ)*y=d*t.y:=by rw[←hy0,hyeq];push_cast;ring
        have hz':(g:ℚ)*z=d*t.z:=by rw[←hz0,hzeq];push_cast;ring
        rw[hx',hy',hz',qfPoly_homog,t.hQ,mul_zero]
      rw[qfPoly_homog] at h2;exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 4 hgQ)
    have hQZ:qfPoly x y z=0:=Int.cast_eq_zero.mp (by
      rw[←hQQ];simp only[qfPoly,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat])
    refine ⟨x,y,z,hprim,hQZ,hneQ,hQQ,Quotient.sound ⟨(g:ℚ)/d,div_ne_zero hgQ hd0,?_,?_,?_⟩⟩
    · change t.x=(g/d:ℚ)*x;field_simp[hd0];have:(g:ℚ)*x=d*t.x:=by rw[←hx0,hxeq];push_cast;ring
      linear_combination -this
    · change t.y=(g/d:ℚ)*y;field_simp[hd0];have:(g:ℚ)*y=d*t.y:=by rw[←hy0,hyeq];push_cast;ring
      linear_combination -this
    · change t.z=(g/d:ℚ)*z;field_simp[hd0];have:(g:ℚ)*z=d*t.z:=by rw[←hz0,hzeq];push_cast;ring
      linear_combination -this
end Stage4
end BdmtvSplitCartan13

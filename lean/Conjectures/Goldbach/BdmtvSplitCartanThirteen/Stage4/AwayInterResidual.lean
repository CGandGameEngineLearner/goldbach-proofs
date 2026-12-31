import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayInterHeckeT3Pic
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayLocalGood

-- SPDX-License-Identifier: Apache-2.0

namespace BdmtvSplitCartan13
namespace Stage4
open scoped Polynomial Classical
open Stage2
private noncomputable abbrev pInf (F:Type*) [Field F] (i:InfPlace):Stage2.Div F:=Finsupp.single (Place.inf i) 1
private noncomputable abbrev pPt {F:Type*} [Field F] (P:QfPoint F):Stage2.Div F:=Finsupp.single (ptPlace P) 1
private abbrev mV {d:ℕ} (R:Type*) [CommRing R] (f:V d ℤ):V d R:=mapV d (Int.castRingHom R) f
private abbrev mVQ {d:ℕ} (f:V d ℤ):V d ℚ:=mapV d (algebraMap ℤ ℚ) f
private noncomputable abbrev mKF (F:Type*) [Field F] {d:ℕ} (f:V d ℤ):V d (QfFuncField F):=mV (QfFuncField F) f
private noncomputable abbrev tP0 (F:Type*) [Field F]:QfFuncField F:=affYK F/affXK F
private noncomputable abbrev zP0 (F:Type*) [Field F]:QfFuncField F:=1/affXK F
private abbrev ipEq0 (a b:List ℤ):Prop:=ipTrimR (ipSubR a b)=[]
private abbrev sNe:=@Finsupp.single_eq_of_ne
private abbrev mSup:=@Finsupp.mem_support_iff
private abbrev QFF:=QfFuncField
private abbrev DivQ:=Stage2.Div ℚ
private abbrev HOrd {F:Type*} [Field F] [Fact ((13:F)≠0)] (v:Place F) (x:QFF F) (n:ℤ):=HasOrdGe v x n
private noncomputable abbrev sg1 {F:Type*} [Field F] (v:Place F):Stage2.Div F:=Finsupp.single v 1
private lemma mV_add {d:ℕ} (R:Type*) [CommRing R] (a b:V d ℤ):mV R (a+b)=mV R a+mV R b:=mapV_add _ _ a b
private lemma mV_mulV {d1 d2:ℕ} (R:Type*) [CommRing R] (a:V d1 ℤ) (b:V d2 ℤ) :
    mV R (mulV d1 d2 a b)=mulV d1 d2 (mV R a) (mV R b):=mapV_mulV _ _ _ a b
private lemma mV_linFormV1 (R:Type*) [CommRing R] (a b c:ℤ) :
    mV R (linFormV1 a b c)=linFormV1 (a:R) (b:R) (c:R):=mapV_linFormV1 _ a b c
private lemma mV_mkV5 (R:Type*) [CommRing R] (cs:Fin 18->ℤ) :
    mV R (mkV5 cs)=mkV5 (fun i=>(cs i:R)):=mapV_mkV5 _ cs
def mkV4R {R:Type*} [CommRing R] (cs:Fin 14->R):V 4 R :=
  fun m=>match m.1 with
    | (4,0,0)=>cs 0 | (3,1,0)=>cs 1 | (2,2,0)=>cs 2 | (2,1,1)=>cs 3 | (2,0,2)=>cs 4
    | (1,3,0)=>cs 5 | (1,2,1)=>cs 6 | (1,1,2)=>cs 7 | (1,0,3)=>cs 8
    | (0,4,0)=>cs 9 | (0,3,1)=>cs 10 | (0,2,2)=>cs 11 | (0,1,3)=>cs 12 | (0,0,4)=>cs 13 | _=>0
lemma mapV_mkV4R {R S:Type*} [CommRing R] [CommRing S] (φ:R →+* S) (cs:Fin 14->R) :
    mapV 4 φ (mkV4R cs)=mkV4R (fun i=>φ (cs i)):=by
  ext m;rcases m with ⟨⟨i,j,k⟩,_,_⟩;simp only[mapV,mkV4R];split <;> simp
private lemma mV_mkV4R (R:Type*) [CommRing R] (cs:Fin 14->ℤ) :
    mV R (mkV4R cs)=mkV4R (fun i=>(cs i:R)):=mapV_mkV4R _ cs
lemma evalV_mkV4R {R:Type*} [CommRing R] (cs:Fin 14->R) (u v w:R) :
    evalV 4 (mkV4R cs) u v w =
    cs 0*u^4+cs 1*u^3*v+cs 2*u^2*v^2+cs 3*u^2*v*w+cs 4*u^2*w^2+cs 5*u*v^3+cs 6*u*v^2*w+cs 7*u*v*w^2+cs 8*u*w^3+cs 9*v^4+cs 10*v^3*w+cs 11*v^2*w^2+cs 12*v*w^3+cs 13*w^4:=by
  simp only[evalV,mkV4R]
  rw[show (Finset.univ:Finset (ReducedMon 4)) =
      {⟨(4,0,0),by decide⟩,⟨(3,1,0),by decide⟩,⟨(2,2,0),by decide⟩,⟨(2,1,1),by decide⟩,⟨(2,0,2),by decide⟩,⟨(1,3,0),by decide⟩,⟨(1,2,1),by decide⟩,⟨(1,1,2),by decide⟩,⟨(1,0,3),by decide⟩,⟨(0,4,0),by decide⟩,⟨(0,3,1),by decide⟩,⟨(0,2,2),by decide⟩,⟨(0,1,3),by decide⟩,⟨(0,0,4),by decide⟩} by decide]
  simp[Finset.sum_insert,Finset.sum_singleton];ring
private def mon4Triples:List (Fin 14 × ℕ × ℕ × ℕ) :=
  [(0,4,0,0),(1,3,1,0),(2,2,2,0),(3,2,1,1),(4,2,0,2),(5,1,3,0),(6,1,2,1),(7,1,1,2),(8,1,0,3),(9,0,4,0),(10,0,3,1),(11,0,2,2),(12,0,1,3),(13,0,0,4)]
private def mon5Triples:List (Fin 18 × ℕ × ℕ × ℕ) :=
  [(0,5,0,0),(1,4,1,0),(2,3,2,0),(3,2,3,0),(4,2,2,1),(5,2,1,2),(6,2,0,3),(7,1,4,0),(8,1,3,1),(9,1,2,2),(10,1,1,3),(11,1,0,4),(12,0,5,0),(13,0,4,1),(14,0,3,2),(15,0,2,3),(16,0,1,4),(17,0,0,5)]
private def evalListIp {ι:Type*} (n:ℕ) (cs:ι->ℤ) (xL yL zL:List ℤ):List (ι × ℕ × ℕ × ℕ)->List ℤ
  | []=>[]
  | (i,a,b,d) :: rest=>ipAddTrunc n (ipTermTrunc n (cs i) xL yL zL a b d) (evalListIp n cs xL yL zL rest)
def evalV1Ip (n:ℕ) (a b c:ℤ) (xL yL zL:List ℤ):List ℤ :=
  ipAddTrunc n (ipAddTrunc n (ipTermTrunc n a xL yL zL 1 0 0) (ipTermTrunc n b xL yL zL 0 1 0)) (ipTermTrunc n c xL yL zL 0 0 1)
def evalV4Ip (n:ℕ) (cs:Fin 14->ℤ) (xL yL zL:List ℤ):List ℤ:=evalListIp n cs xL yL zL mon4Triples
def evalV5Ip (n:ℕ) (cs:Fin 18->ℤ) (xL yL zL:List ℤ):List ℤ:=evalListIp n cs xL yL zL mon5Triples
section EvalIpApprox
variable {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
private lemma hasOrdGe_evalListIp {ι:Type*} {v:Place F} {t:QFF F} (ht:HOrd v t 1)
    {n:ℕ} (cs:ι->ℤ) {X Y Z:QFF F} {xL yL zL:List ℤ}
    (hX0:HOrd v X 0) (hY0:HOrd v Y 0) (hZ0:HOrd v Z 0)
    (hX:HOrd v (X-ipEval xL t) n) (hY:HOrd v (Y-ipEval yL t) n) (hZ:HOrd v (Z-ipEval zL t) n)
    (ms:List (ι × ℕ × ℕ × ℕ)) :
    HOrd v ((ms.map fun p=>(cs p.1:QFF F)*X^p.2.1*Y^p.2.2.1*Z^p.2.2.2).sum-ipEval (evalListIp n cs xL yL zL ms) t) n:=by
  induction ms with
  | nil=>simp[evalListIp,ipEval];exact HasOrdGe.zero v n
  | cons p rest ih =>
    rcases p with ⟨i,a,b,d⟩;simp only[List.map_cons,List.sum_cons,evalListIp]
    exact hasOrdGe_addTrunc ht (hasOrdGe_termTrunc ht (cs i) hX0 hY0 hZ0 hX hY hZ a b d) ih
lemma evalV1Ip_approx {v:Place F} {t:QFF F} (ht:HOrd v t 1) {n:ℕ} (a b c:ℤ)
    {X Y Z:QFF F} {xL yL zL:List ℤ} (hQ:qfPoly X Y Z=0)
    (hX0:HOrd v X 0) (hY0:HOrd v Y 0) (hZ0:HOrd v Z 0)
    (hX:HOrd v (X-ipEval xL t) n) (hY:HOrd v (Y-ipEval yL t) n) (hZ:HOrd v (Z-ipEval zL t) n) :
    HOrd v (evalV 1 (mV (QFF F) (linFormV1 a b c)) X Y Z-ipEval (evalV1Ip n a b c xL yL zL) t) n:=by
  rw[mV_linFormV1,evalV_linFormV1 _ _ _ _ _ _ hQ]
  simpa only[evalV1Ip,pow_one,pow_zero,mul_one] using
    hasOrdGe_addTrunc ht (hasOrdGe_addTrunc ht (hasOrdGe_termTrunc ht a hX0 hY0 hZ0 hX hY hZ 1 0 0)
      (hasOrdGe_termTrunc ht b hX0 hY0 hZ0 hX hY hZ 0 1 0)) (hasOrdGe_termTrunc ht c hX0 hY0 hZ0 hX hY hZ 0 0 1)
lemma evalV4Ip_approx {v:Place F} {t:QFF F} (ht:HOrd v t 1) {n:ℕ} (cs:Fin 14->ℤ)
    {X Y Z:QFF F} {xL yL zL:List ℤ}
    (hX0:HOrd v X 0) (hY0:HOrd v Y 0) (hZ0:HOrd v Z 0)
    (hX:HOrd v (X-ipEval xL t) n) (hY:HOrd v (Y-ipEval yL t) n) (hZ:HOrd v (Z-ipEval zL t) n) :
    HOrd v (evalV 4 (mV (QFF F) (mkV4R cs)) X Y Z-ipEval (evalV4Ip n cs xL yL zL) t) n:=by
  have h:=hasOrdGe_evalListIp ht cs hX0 hY0 hZ0 hX hY hZ mon4Triples
  have heq:evalV 4 (mV (QFF F) (mkV4R cs)) X Y Z =
      (mon4Triples.map fun p=>(cs p.1:QFF F)*X^p.2.1*Y^p.2.2.1*Z^p.2.2.2).sum:=by
    rw[mV_mkV4R,evalV_mkV4R];simp only[mon4Triples,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pow_zero,pow_one,mul_one,add_zero];ring
  rw[heq];exact h
lemma evalV5Ip_approx {v:Place F} {t:QFF F} (ht:HOrd v t 1) {n:ℕ} (cs:Fin 18->ℤ)
    {X Y Z:QFF F} {xL yL zL:List ℤ}
    (hX0:HOrd v X 0) (hY0:HOrd v Y 0) (hZ0:HOrd v Z 0)
    (hX:HOrd v (X-ipEval xL t) n) (hY:HOrd v (Y-ipEval yL t) n) (hZ:HOrd v (Z-ipEval zL t) n) :
    HOrd v (evalV 5 (mV (QFF F) (mkV5 cs)) X Y Z-ipEval (evalV5Ip n cs xL yL zL) t) n:=by
  have h:=hasOrdGe_evalListIp ht cs hX0 hY0 hZ0 hX hY hZ mon5Triples
  have heq:evalV 5 (mV (QFF F) (mkV5 cs)) X Y Z =
      (mon5Triples.map fun p=>(cs p.1:QFF F)*X^p.2.1*Y^p.2.2.1*Z^p.2.2.2).sum:=by
    rw[mV_mkV5,evalV_mkV5];simp only[mon5Triples,mon5Val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue,Fin.reduceSucc,Matrix.cons_val_zero,Matrix.cons_val_succ,pow_zero,pow_one,mul_one,add_zero];ring
  rw[heq];exact h
lemma p0_v4_approx (F:Type*) [Field F] [Fact ((13:F)≠0)] (cs:Fin 14->ℤ) :
    HOrd (Place.inf .P0) (evalV 4 (mV (QFF F) (mkV4R cs)) 1 (affYK F/affXK F) (1/affXK F)-ipEval (evalV4Ip 7 cs [1] [0,1] p0Z7L) (affYK F/affXK F)) 7:=by
  obtain ⟨ht1,hz0,hzd⟩:=p0_z_approx F
  exact evalV4Ip_approx ht1 cs (HasOrdGe.one _) (ht1.mono (by omega)) hz0
    (by simp[ipEval];exact HasOrdGe.zero _ 7) (by simp[ipEval];exact HasOrdGe.zero _ 7) hzd
lemma p0_v5_approx (F:Type*) [Field F] [Fact ((13:F)≠0)] (cs:Fin 18->ℤ) :
    HOrd (Place.inf .P0) (evalV 5 (mV (QFF F) (mkV5 cs)) 1 (affYK F/affXK F) (1/affXK F)-ipEval (evalV5Ip 7 cs [1] [0,1] p0Z7L) (affYK F/affXK F)) 7:=by
  obtain ⟨ht1,hz0,hzd⟩:=p0_z_approx F
  exact evalV5Ip_approx ht1 cs (HasOrdGe.one _) (ht1.mono (by omega)) hz0
    (by simp[ipEval];exact HasOrdGe.zero _ 7) (by simp[ipEval];exact HasOrdGe.zero _ 7) hzd
end EvalIpApprox
def v4ToQ3 (cs:Fin 14->ℤ):Q3L :=
  let base:Q3L:=(ipTrimR [cs 13,cs 12,cs 11,cs 10,cs 9],ipTrimR [cs 8,cs 7,cs 6,cs 5],ipTrimR [cs 4,cs 3,cs 2]);let x3:=q3LMulX ([],[],[1]);let x4:=q3LMulX x3
  q3LAdd (q3LAdd base (q3LScale (cs 1) (q3LMulY x3))) (q3LScale (cs 0) x4)
def v5ToQ3 (cs:Fin 18->ℤ):Q3L :=
  let base:Q3L:=(ipTrimR [cs 17,cs 16,cs 15,cs 14,cs 13,cs 12],ipTrimR [cs 11,cs 10,cs 9,cs 8,cs 7],ipTrimR [cs 6,cs 5,cs 4,cs 3]);let x3:=q3LMulX ([],[],[1]);let x4:=q3LMulX x3;let x5:=q3LMulX x4
  q3LAdd (q3LAdd (q3LAdd base (q3LScale (cs 2) (q3LMulY (q3LMulY x3)))) (q3LScale (cs 1) (q3LMulY x4))) (q3LScale (cs 0) x5)
lemma toAffFunc_mkV4R (F:Type*) [Field F] (cs:Fin 14->ℤ) :
    toAffFunc 4 (mV F (mkV4R cs))=q3LToAff F (v4ToQ3 cs):=by
  have hY:algebraMap (Polynomial F) (QfAffRing F) Polynomial.X=affY F:=rfl;rw[toAffFunc_eq_evalV,mV_mkV4R,mapV_mkV4R,evalV_mkV4R];simp only[v4ToQ3,q3LToAff_add,q3LToAff_scale,q3LToAff_mulY,q3LToAff_mulX];simp only[q3LToAff,ipToPoly_trimR,ipToPoly,map_add,map_mul,map_zero,hY,map_intCast];ring
lemma toAffFunc_mkV5 (F:Type*) [Field F] (cs:Fin 18->ℤ) :
    toAffFunc 5 (mV F (mkV5 cs))=q3LToAff F (v5ToQ3 cs):=by
  have hY:algebraMap (Polynomial F) (QfAffRing F) Polynomial.X=affY F:=rfl;rw[toAffFunc_eq_evalV,mV_mkV5,mapV_mkV5,evalV_mkV5];simp only[v5ToQ3,q3LToAff_add,q3LToAff_scale,q3LToAff_mulY,q3LToAff_mulX];simp only[q3LToAff,ipToPoly_trimR,ipToPoly,map_add,map_mul,map_zero,hY,mon5Val,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue,Fin.reduceSucc,Matrix.cons_val_zero,Matrix.cons_val_succ,map_intCast,add_zero];ring
def f4PrimVec:Fin 14->ℤ:=![1,-4,2,4,-1,1,-1,3,-6,0,0,1,-4,4]
def F4_V4_prim:V 4 ℤ:=mkV4R f4PrimVec
lemma evalV_F4_V4_prim {R:Type*} [CommRing R] (x y z:R) :
    evalV 4 (mV R F4_V4_prim) x y z =
    x^4-4*x^3*y+2*x^2*y^2+4*x^2*y*z-x^2*z^2+x*y^3-x*y^2*z+3*x*y*z^2-6*x*z^3+y^2*z^2-4*y*z^3+4*z^4:=by
  rw[F4_V4_prim,mV_mkV4R,evalV_mkV4R];simp[f4PrimVec];ring
lemma mapV_F4_V4_prim_ne_zero (R:Type*) [CommRing R] [Nontrivial R]:mV R F4_V4_prim≠0:=fun h0=>by
  have:=congrFun h0 ⟨(4,0,0),by decide⟩;simp[mapV,F4_V4_prim,mkV4R,f4PrimVec] at this
lemma add_single_le {F:Type*} [Field F] {D A:Stage2.Div F} {v:Place F} {k:ℤ}
    (hA:A<= D) (h0:A v=0) (hk:k<= D v):A+k•Finsupp.single v 1<= D:=fun u=>by
  by_cases hu:u=v
  · subst hu;rw[Finsupp.add_apply,Finsupp.smul_apply,Finsupp.single_eq_same,h0,zero_add,smul_eq_mul,mul_one];exact hk
  · rw[Finsupp.add_apply,Finsupp.smul_apply,sNe hu,smul_zero,add_zero];exact hA u
lemma single_le_of_val {F:Type*} [Field F] {D:Stage2.Div F} (hD:0<= D) {v:Place F} {k:ℤ} (hk:k<= D v) :
    k•Finsupp.single v 1<= D:=by simpa using add_single_le hD (by simp) hk
lemma val_ge_one_of_evalV_zero {d:ℕ} {f:V d ℚ} (hf:f≠0)
    {x y z:ℚ} (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0) (h0:evalV d f x y z=0) :
    (1:ℤ)<= divHom d f hf (ptPlace (mkPt x y z hne hQ)):=by
  have:=(divHom_ptPlace_pos_iff d f hf x y z hne hQ).mpr h0;omega
lemma place_ne_of_deg_ne {v1 v2:Place ℚ} (h:placeDeg v1≠placeDeg v2):v1≠v2:=fun h0=>h (congrArg placeDeg h0)
lemma mkPt_ne_inf {F:Type*} [Field F] {x y z:F} (hne:x≠0\/y≠0\/z≠0)
    (hQ:qfPoly x y z=0) (hz:z≠0) (i:InfPlace):ptPlace (mkPt x y z hne hQ)≠Place.inf i:=fun h=>by
  cases i
  · obtain ⟨t,_,_,_,h0⟩:=mkPt_eq_iff.mp (ptPlace_injective F (h.trans (ptPlace_P0 F).symm));simp[hz] at h0
  · obtain ⟨t,_,_,_,h0⟩:=mkPt_eq_iff.mp (ptPlace_injective F (h.trans (ptPlace_P1 F).symm));simp[hz] at h0
  · obtain ⟨t,_,_,_,h0⟩:=mkPt_eq_iff.mp (ptPlace_injective F (h.trans (ptPlace_P2 F).symm));simp[hz] at h0
lemma placeDeg_inf (i:InfPlace):placeDeg (Place.inf i:Place ℚ)=1:=by
  cases i
  · rw[←ptPlace_P0 ℚ,placeDeg_ptPlace]
  · rw[←ptPlace_P1 ℚ,placeDeg_ptPlace]
  · rw[←ptPlace_P2 ℚ,placeDeg_ptPlace]
lemma le_of_single_mem {D:DivQ} {v:Place ℚ} (h:Finsupp.single v (1:ℤ)<= D):(1:ℤ)<= D v:=by
  simpa using h v
lemma p0_mkV4R_ge {cs:Fin 14->ℤ} (hf:mVQ (mkV4R cs)≠0) {k:ℕ} (hk:k<= 6)
    (htake:(evalV4Ip 7 cs [1] [0,1] p0Z7L).take k=List.replicate k 0) :
    (k:ℤ)<= divHom 4 (mVQ (mkV4R cs)) hf (Place.inf .P0) :=
  (divHom_P0_of_approx hf (p0_v4_approx ℚ cs) hk fun j hj=>by rw[list_getD_eq_zero_of_take_replicate htake hj,Int.cast_zero]).1
lemma p0_mkV5_ge {cs:Fin 18->ℤ} (hf:mVQ (mkV5 cs)≠0) {k:ℕ} (hk:k<= 6)
    (htake:(evalV5Ip 7 cs [1] [0,1] p0Z7L).take k=List.replicate k 0) :
    (k:ℤ)<= divHom 5 (mVQ (mkV5 cs)) hf (Place.inf .P0) :=
  (divHom_P0_of_approx hf (p0_v5_approx ℚ cs) hk fun j hj=>by rw[list_getD_eq_zero_of_take_replicate htake hj,Int.cast_zero]).1
private lemma deg_ne1 {v1 v2:Place ℚ} (h1:placeDeg v1≠1) (h2:placeDeg v2=1):v1≠v2 :=
  place_ne_of_deg_ne (by omega)
def t2CwVec:Fin 10->Fin 14->ℤ
  | 0=>![97,274,635,-6539,4510,5393,-16161,27004,-16912,1921,-7613,18380,-23348,11863]
  | 1=>![0,-194,1101,-2162,2808,2834,-10531,11524,-8440,1955,-3653,7048,-6814,4540]
  | 2=>![0,194,548,-5690,5033,4438,-13944,24072,-16383,2244,-8770,18505,-22239,11272]
  | 3=>![0,-97,211,-54,566,207,-1652,959,-1420,799,410,-1095,1304,230]
  | 4=>![0,0,97,-1279,1397,1165,-3793,6670,-4824,850,-3187,6211,-7052,3505]
  | 5=>![0,0,194,-1512,1828,1672,-5210,6780,-5256,1462,-3290,4864,-4844,2960]
  | 6=>![0,0,0,-26,52,-71,14,-8,-104,119,260,-482,410,-52]
  | 7=>![0,0,0,-48,188,48,-314,117,-410,272,-42,-319,426,66]
  | 8=>![0,0,0,-208,264,208,-647,1062,-822,272,-671,922,-940,480]
  | 9=>![0,0,0,-90,116,90,-308,554,-431,102,-360,668,-711,354]
def t2VecZ (i:Fin 10):V 4 ℤ:=mkV4R (t2CwVec i)
def t3VecZ (i:Fin 15):V 5 ℤ:=mkV5 (t3CwVec i)
private lemma t2VecZ_vanishes_BW2 (i:Fin 10) (hF:mVQ (t2VecZ i)≠0) :
    sg1 V_BW2<= divHom 4 (mVQ (t2VecZ i)) hF:=by
  refine bw2Data.mem_divHom_of_q3 _ hF (v4ToQ3 (t2CwVec i)) (toAffFunc_mkV4R ℚ (t2CwVec i)) ?_;clear hF;revert i;decide +kernel
private lemma t3VecZ_vanishes_BW3 (i:Fin 15) (hF:mVQ (t3VecZ i)≠0) :
    sg1 V_BW3<= divHom 5 (mVQ (t3VecZ i)) hF:=by
  refine bw3Data.mem_divHom_of_q3 _ hF (v5ToQ3 (t3CwVec i)) (toAffFunc_mkV5 ℚ (t3CwVec i)) ?_;clear hF;revert i;decide +kernel
private lemma P0_le_redDiv_of_rank_mat {d q n:ℕ} [Fact q.Prime] [Fact ((13:ZMod q)≠0)]
    (vP:Place ℚ) (hVdeg:placeDeg vP=4) (hd:10<= 4*d) (hn:n=4*d-6)
    (vZ:Fin n->V d ℤ) (cols:Fin n->ReducedMon d) (invM:Matrix (Fin n) (Fin n) (ZMod q))
    (hvan:∀ i hQ,Finsupp.single vP 1<= divHom d (mVQ (vZ i)) hQ)
    (hprod:∀ i j:Fin n,∑ k:Fin n,mV (ZMod q) (vZ i) (cols k)*invM k j=if i=j then 1 else 0)
    (hcol0:∀ i:Fin n,mV (ZMod q) (vZ i) ⟨(d,0,0),⟨by simp,by simp⟩⟩=0) :
    pInf (ZMod q) .P0<= redDiv_ZMod q (Finsupp.single vP 1):=by
  set D:Stage2.Div (ZMod q):=redDiv_ZMod q (Finsupp.single vP 1);have hD_nn:0<= D:=redDiv_ZMod_nonneg q (Finsupp.single_nonneg.mpr (by norm_num))
  have hD_deg:degDiv D=4:=by
    change degDiv (specDiv ℤ (Int.castRingHom (ZMod q)) (Finsupp.single vP 1))=4;rw[degDiv_specDiv (R:=ℤ),degDiv_single,hVdeg];simp
  let vs:Fin n->V d (ZMod q):=fun i=>mV (ZMod q) (vZ i)
  have hlin:LinearIndependent (ZMod q) vs:=by
    rw[Fintype.linearIndependent_iff];intro c hc j;have h1:∑ k:Fin n,(∑ i:Fin n,c i•vs i) (cols k)*invM k j=0:=by rw[hc];simp
    simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul] at h1;rw[Finset.sum_comm] at h1;have h2:∑ i:Fin n,c i*(∑ k:Fin n,vs i (cols k)*invM k j)=0:=by simpa[Finset.mul_sum,mul_assoc] using h1
    simpa only[vs,hprod,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] using h2
  have hvs_mem:∀ i:Fin n,vs i∈homSpace d D:=fun i _ =>
    (redDiv_ZMod_mono q (hvan i (mapV_rat_ne_zero_of_zmod q (hlin.ne_zero i)))).trans
      (le_of_eq (specDiv_divHom_primitive (R:=ℤ) (K:=ℚ) (Int.castRingHom (ZMod q)) (vZ i) (hlin.ne_zero i)))
  have hfin_D:Module.finrank (ZMod q) (homSpace d D)=n:=by
    rw[finrank_homSpace_eq d hD_nn (by rw[hD_deg];omega),hD_deg];omega
  have hspan_eq:Submodule.span (ZMod q) (Set.range vs)=homSpace d D :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hvs_mem i))
      (by rw[finrank_span_eq_card hlin,Fintype.card_fin,hfin_D])
  have hall0:∀ w∈homSpace d D,evalV d w 1 0 0=0:=fun w hw=>by
    rw[←hspan_eq,Finsupp.mem_span_range_iff_exists_finsupp] at hw;rcases hw with ⟨c,rfl⟩
    let hm0:ReducedMon d:=⟨(d,0,0),⟨by simp,by simp⟩⟩
    have hc0:(c.sum fun i a=>a•vs i) hm0=0:=by
      show (∑ i∈c.support,c i•vs i) hm0=0
      rw[Finset.sum_apply];exact Finset.sum_eq_zero fun i _=>by simp[vs,hm0,hcol0 i]
    have hev:∀ u:V d (ZMod q),evalV d u 1 0 0=u hm0:=fun u=>by
      rw[evalV,Finset.sum_eq_single hm0]
      · simp[hm0]
      · intro m _ hne;rcases m with ⟨⟨a,b,c⟩,hm1,hm2⟩
        have hbc:b≠0\/c≠0:=by by_contra h;push Not at h;apply hne;apply Subtype.ext;dsimp[hm0] at hm1 ⊢;exact Prod.ext (by omega) (Prod.ext h.1 h.2)
        rcases hbc with hb | hc
        · simp[zero_pow hb]
        · simp[zero_pow hc]
      · intro hn;exact absurd (Finset.mem_univ _) hn
    rw[hev,hc0]
  by_contra hnot
  have hD0:D (Place.inf .P0)=0:=by
    by_contra hne;apply hnot
    simpa[pInf] using single_le_of_val hD_nn (v:=Place.inf .P0) (k:=1) (by have:=hD_nn (Place.inf .P0);simp at this;omega)
  have hle_sub:homSpace d D<= homSpace d (D+pInf (ZMod q) .P0):=fun w hw hw_ne=>by
    have hpos:0< divHom d w hw_ne (Place.inf .P0):=by
      rw[←ptPlace_P0 (ZMod q)];exact (divHom_ptPlace_pos_iff d w hw_ne 1 0 0 (Or.inl one_ne_zero) (by unfold qfPoly;norm_num)).mpr (hall0 w hw)
    simpa[one_smul] using add_single_le (hw hw_ne) hD0 (by omega:(1:ℤ)<= _)
  have hfin_le:=Submodule.finrank_mono hle_sub
  have hfin_add:Module.finrank (ZMod q) (homSpace d (D+pInf (ZMod q) .P0))=n-1:=by
    have hnn':0<= D+pInf (ZMod q) .P0:=add_nonneg hD_nn (Finsupp.single_nonneg.mpr (by norm_num))
    have hdeg':degDiv (D+pInf (ZMod q) .P0)=5:=by
      rw[map_add,hD_deg,degDiv_single,←ptPlace_P0 (ZMod q),placeDeg_ptPlace];norm_num
    rw[finrank_homSpace_eq d hnn' (by rw[hdeg'];omega),hdeg'];omega
  omega
private def inv97Mat:Matrix (Fin 10) (Fin 10) (ZMod 97):=![![57,48,21,65,5,22,37,11,80,30],![0,24,30,52,5,89,65,25,70,11],![0,43,51,16,54,81,17,7,55,77],![0,84,15,56,0,19,87,12,43,27],![0,64,65,2,79,22,4,43,57,92],![0,77,5,50,4,43,79,52,41,72],![0,81,24,80,71,46,40,40,93,54],![0,74,54,57,55,74,31,30,36,66],![0,40,32,81,17,31,29,79,89,67],![0,37,56,38,26,14,30,94,42,34]]
private def v4Cols97:Fin 10->ReducedMon 4
  | 0=>⟨(3,1,0),by decide⟩ | 1=>⟨(2,2,0),by decide⟩ | 2=>⟨(2,1,1),by decide⟩ | 3=>⟨(2,0,2),by decide⟩ | 4=>⟨(1,3,0),by decide⟩
  | 5=>⟨(1,2,1),by decide⟩ | 6=>⟨(1,1,2),by decide⟩ | 7=>⟨(1,0,3),by decide⟩ | 8=>⟨(0,4,0),by decide⟩ | 9=>⟨(0,3,1),by decide⟩
private instance fact13_97:Fact ((13:ZMod 97)≠0):=⟨by decide⟩
private instance fact13_83:Fact ((13:ZMod 83)≠0):=⟨by decide⟩
private lemma P0_le_redDiv_97_V_BW2:pInf (ZMod 97) .P0<= redDiv_ZMod 97 (sg1 V_BW2) :=
  P0_le_redDiv_of_rank_mat V_BW2 placeDeg_V_BW2 (by decide) (by decide) t2VecZ v4Cols97 inv97Mat
    t2VecZ_vanishes_BW2 (by decide +kernel) (by decide)
private def inv83Mat:Matrix (Fin 14) (Fin 14) (ZMod 83):=![![33,49,32,51,4,64,37,52,60,49,1,61,39,26],![0,37,29,32,29,0,65,33,72,56,15,74,41,8],![0,43,14,81,77,45,15,48,34,57,11,80,58,57],![0,37,77,58,73,37,55,66,45,50,56,82,78,27],![0,79,2,3,23,66,11,48,45,14,72,35,10,12],![0,81,18,15,52,34,45,42,26,29,37,4,37,24],![0,82,62,54,21,37,21,7,39,81,18,37,45,19],![0,3,7,46,74,16,54,73,72,69,44,27,79,1],![0,47,73,61,22,56,33,61,64,4,73,25,46,19],![0,17,32,18,77,67,66,76,24,79,68,10,13,49],![0,15,41,27,53,19,4,20,52,46,71,53,68,9],![0,52,78,38,62,18,81,13,67,31,64,59,53,6],![0,15,52,71,78,65,18,52,70,53,47,38,74,63],![0,57,58,57,29,4,8,69,66,20,32,71,19,79]]
private def rows83Idx:Fin 14->Fin 15
  | ⟨0,_⟩=>0 | ⟨k+1,hk⟩=>⟨k+2,by omega⟩
private def v5Cols83:Fin 14->ReducedMon 5
  | 0=>⟨(4,1,0),by decide⟩ | 1=>⟨(3,2,0),by decide⟩ | 2=>⟨(2,3,0),by decide⟩ | 3=>⟨(2,2,1),by decide⟩
  | 4=>⟨(2,1,2),by decide⟩ | 5=>⟨(2,0,3),by decide⟩ | 6=>⟨(1,4,0),by decide⟩ | 7=>⟨(1,3,1),by decide⟩
  | 8=>⟨(1,2,2),by decide⟩ | 9=>⟨(1,1,3),by decide⟩ | 10=>⟨(1,0,4),by decide⟩ | 11=>⟨(0,5,0),by decide⟩
  | 12=>⟨(0,4,1),by decide⟩ | 13=>⟨(0,3,2),by decide⟩
private lemma P0_le_redDiv_83_V_BW3:pInf (ZMod 83) .P0<= redDiv_ZMod 83 (sg1 V_BW3) :=
  P0_le_redDiv_of_rank_mat V_BW3 placeDeg_V_BW3 (by decide) (by decide) (fun i=>t3VecZ (rows83Idx i))
    v5Cols83 inv83Mat (fun i hQ=>t3VecZ_vanishes_BW3 (rows83Idx i) hQ) (by decide +kernel) (by decide)
def mul1to2 {A B C:Type*} (a:C->C->C) (m:A->B->C) (h:Fin 3->A) (l:Fin 3->B):Fin 6->C
  | 0=>m (h 0) (l 0) | 1=>a (m (h 0) (l 1)) (m (h 1) (l 0)) | 2=>a (m (h 0) (l 2)) (m (h 2) (l 0))
  | 3=>m (h 1) (l 1) | 4=>a (m (h 1) (l 2)) (m (h 2) (l 1)) | 5=>m (h 2) (l 2)
def mul2to3 {A B C:Type*} (a:C->C->C) (m:A->B->C) (h:Fin 6->A) (l:Fin 3->B):Fin 10->C
  | 0=>m (h 0) (l 0) | 1=>a (m (h 0) (l 1)) (m (h 1) (l 0)) | 2=>a (m (h 0) (l 2)) (m (h 2) (l 0))
  | 3=>a (m (h 1) (l 1)) (m (h 3) (l 0)) | 4=>a (a (m (h 1) (l 2)) (m (h 2) (l 1))) (m (h 4) (l 0))
  | 5=>a (m (h 2) (l 2)) (m (h 5) (l 0)) | 6=>m (h 3) (l 1) | 7=>a (m (h 3) (l 2)) (m (h 4) (l 1))
  | 8=>a (m (h 4) (l 2)) (m (h 5) (l 1)) | 9=>m (h 5) (l 2)
def mul3to4 {A B C:Type*} (a:C->C->C) (m:A->B->C) (h:Fin 10->A) (l:Fin 3->B):Fin 15->C
  | 0=>m (h 0) (l 0) | 1=>a (m (h 0) (l 1)) (m (h 1) (l 0)) | 2=>a (m (h 0) (l 2)) (m (h 2) (l 0))
  | 3=>a (m (h 1) (l 1)) (m (h 3) (l 0)) | 4=>a (a (m (h 1) (l 2)) (m (h 2) (l 1))) (m (h 4) (l 0))
  | 5=>a (m (h 2) (l 2)) (m (h 5) (l 0)) | 6=>a (m (h 3) (l 1)) (m (h 6) (l 0))
  | 7=>a (a (m (h 3) (l 2)) (m (h 4) (l 1))) (m (h 7) (l 0)) | 8=>a (a (m (h 4) (l 2)) (m (h 5) (l 1))) (m (h 8) (l 0))
  | 9=>a (m (h 5) (l 2)) (m (h 9) (l 0)) | 10=>m (h 6) (l 1) | 11=>a (m (h 6) (l 2)) (m (h 7) (l 1))
  | 12=>a (m (h 7) (l 2)) (m (h 8) (l 1)) | 13=>a (m (h 8) (l 2)) (m (h 9) (l 1)) | 14=>m (h 9) (l 2)
def lA_V1:Fin 3->V 1 ℤ:=![linFormV1 0 0 0,linFormV1 0 0 1,linFormV1 0 (-1) 0]
def lB_V1:Fin 3->V 1 ℤ:=![linFormV1 0 0 (-1),linFormV1 0 0 (-1),linFormV1 1 1 0]
def lC_V1:Fin 3->V 1 ℤ:=![linFormV1 0 1 0,linFormV1 (-1) 0 (-1),linFormV1 0 1 0]
private def lA_Q3:Fin 3->Q3L:=![([],[],[]),([1],[],[]),([0,-1],[],[])]
private def lB_Q3:Fin 3->Q3L:=![([-1],[],[]),([-1],[],[]),([0,1],[1],[])]
private def lC_Q3:Fin 3->Q3L:=![([0,1],[],[]),([-1],[-1],[]),([0,1],[],[])]
private def lA_P0:Fin 3->List ℤ:=![evalV1Ip 7 0 0 0 [1] [0,1] p0Z7L,evalV1Ip 7 0 0 1 [1] [0,1] p0Z7L,evalV1Ip 7 0 (-1) 0 [1] [0,1] p0Z7L]
private def lB_P0:Fin 3->List ℤ:=![evalV1Ip 7 0 0 (-1) [1] [0,1] p0Z7L,evalV1Ip 7 0 0 (-1) [1] [0,1] p0Z7L,evalV1Ip 7 1 1 0 [1] [0,1] p0Z7L]
private def lC_P0:Fin 3->List ℤ:=![evalV1Ip 7 0 1 0 [1] [0,1] p0Z7L,evalV1Ip 7 (-1) 0 (-1) [1] [0,1] p0Z7L,evalV1Ip 7 0 1 0 [1] [0,1] p0Z7L]
def pow3V (f:V 4 ℤ) (l1 l2 l3:Fin 3->V 1 ℤ):Fin 10->V 7 ℤ :=
  mul2to3 (·+·) (fun a b=>mulV 6 1 a b) (mul1to2 (·+·) (fun a b=>mulV 5 1 a b) (fun j=>mulV 4 1 f (l1 j)) l2) l3
private def pow3Q3 (f:Q3L) (l1 l2 l3:Fin 3->Q3L):Fin 10->Q3L :=
  mul2to3 q3LAdd q3LMul (mul1to2 q3LAdd q3LMul (fun j=>q3LMul f (l1 j)) l2) l3
private def pow3Ip (f:List ℤ) (l1 l2 l3:Fin 3->List ℤ):Fin 10->List ℤ :=
  mul2to3 (ipAddTrunc 7) (ipMulTrunc 7) (mul1to2 (ipAddTrunc 7) (ipMulTrunc 7) (fun j=>ipMulTrunc 7 f (l1 j)) l2) l3
def pow3R {R:Type*} [CommRing R] (f:R) (l1 l2 l3:Fin 3->R):Fin 10->R :=
  mul2to3 (·+·) (·*·) (mul1to2 (·+·) (·*·) (fun j=>f*l1 j) l2) l3
def pow4V (f:V 5 ℤ) (l1 l2 l3 l4:Fin 3->V 1 ℤ):Fin 15->V 9 ℤ :=
  mul3to4 (·+·) (fun a b=>mulV 8 1 a b) (mul2to3 (·+·) (fun a b=>mulV 7 1 a b) (mul1to2 (·+·) (fun a b=>mulV 6 1 a b) (fun j=>mulV 5 1 f (l1 j)) l2) l3) l4
private def pow4Q3 (f:Q3L) (l1 l2 l3 l4:Fin 3->Q3L):Fin 15->Q3L :=
  mul3to4 q3LAdd q3LMul (mul2to3 q3LAdd q3LMul (mul1to2 q3LAdd q3LMul (fun j=>q3LMul f (l1 j)) l2) l3) l4
private def pow4Ip (f:List ℤ) (l1 l2 l3 l4:Fin 3->List ℤ):Fin 15->List ℤ :=
  mul3to4 (ipAddTrunc 7) (ipMulTrunc 7) (mul2to3 (ipAddTrunc 7) (ipMulTrunc 7)
    (mul1to2 (ipAddTrunc 7) (ipMulTrunc 7) (fun j=>ipMulTrunc 7 f (l1 j)) l2) l3) l4
def pow4R {R:Type*} [CommRing R] (f:R) (l1 l2 l3 l4:Fin 3->R):Fin 15->R :=
  mul3to4 (·+·) (·*·) (mul2to3 (·+·) (·*·) (mul1to2 (·+·) (·*·) (fun j=>f*l1 j) l2) l3) l4
def combPhi2 {A B C:Type*} (add:C->C->C) (p:A->(Fin 3->B)->(Fin 3->B)->(Fin 3->B)->C)
    (t:Fin 10->A) (lA lB lC:Fin 3->B):C :=
  add (add (add (add (add (add (add (add (add (p (t 0) lA lA lA) (p (t 1) lA lA lB)) (p (t 2) lA lA lC))
    (p (t 3) lA lB lB)) (p (t 4) lA lC lC)) (p (t 5) lA lB lC)) (p (t 6) lB lB lB))
    (p (t 7) lB lB lC)) (p (t 8) lB lC lC)) (p (t 9) lC lC lC)
def combPhi3 {A B C:Type*} (add:C->C->C) (p:A->(Fin 3->B)->(Fin 3->B)->(Fin 3->B)->(Fin 3->B)->C)
    (t:Fin 15->A) (lA lB lC:Fin 3->B):C :=
  add (add (add (add (add (add (add (add (add (add (add (add (add (add (p (t 0) lA lA lA lA) (p (t 1) lA lA lA lC))
    (p (t 2) lA lA lC lC)) (p (t 3) lA lC lC lC)) (p (t 4) lC lC lC lC)) (p (t 5) lA lA lA lB))
    (p (t 6) lA lA lB lC)) (p (t 7) lA lB lC lC)) (p (t 8) lB lC lC lC)) (p (t 9) lA lA lB lB))
    (p (t 10) lA lB lB lC)) (p (t 11) lB lB lC lC)) (p (t 12) lA lB lB lB)) (p (t 13) lB lB lB lC)) (p (t 14) lB lB lB lB)
def Phi2_V (m:Fin 10):V 7 ℤ:=combPhi2 (·+·) (fun f l1 l2 l3=>pow3V f l1 l2 l3 m) t2VecZ lA_V1 lB_V1 lC_V1
def A2_V:Fin 4->V 4 ℤ | 0=>t2VecZ 9 | 1=>t2VecZ 8 | 2=>t2VecZ 7 | 3=>t2VecZ 6
def Phi3_V (m:Fin 15):V 9 ℤ:=combPhi3 (·+·) (fun f l1 l2 l3 l4=>pow4V f l1 l2 l3 l4 m) t3VecZ lA_V1 lB_V1 lC_V1
def B2_V:Fin 5->V 5 ℤ | 0=>t3VecZ 4 | 1=>t3VecZ 8 | 2=>t3VecZ 11 | 3=>t3VecZ 13 | 4=>t3VecZ 14
private def phi2Q3 (m:Fin 10):Q3L:=combPhi2 q3LAdd (fun f l1 l2 l3=>pow3Q3 f l1 l2 l3 m) (fun i=>v4ToQ3 (t2CwVec i)) lA_Q3 lB_Q3 lC_Q3
private def a2Q3:Fin 4->Q3L | 0=>v4ToQ3 (t2CwVec 9) | 1=>v4ToQ3 (t2CwVec 8) | 2=>v4ToQ3 (t2CwVec 7) | 3=>v4ToQ3 (t2CwVec 6)
private def phi3Q3 (m:Fin 15):Q3L:=combPhi3 q3LAdd (fun f l1 l2 l3 l4=>pow4Q3 f l1 l2 l3 l4 m) (fun i=>v5ToQ3 (t3CwVec i)) lA_Q3 lB_Q3 lC_Q3
private def b2Q3:Fin 5->Q3L
  | 0=>v5ToQ3 (t3CwVec 4) | 1=>v5ToQ3 (t3CwVec 8) | 2=>v5ToQ3 (t3CwVec 11) | 3=>v5ToQ3 (t3CwVec 13) | 4=>v5ToQ3 (t3CwVec 14)
private def phi2P0IpGen (t:Fin 10->List ℤ) (m:Fin 10):List ℤ:=combPhi2 (ipAddTrunc 7) (fun f l1 l2 l3=>pow3Ip f l1 l2 l3 m) t lA_P0 lB_P0 lC_P0
private def phi2P0Ip (m:Fin 10):List ℤ:=phi2P0IpGen (fun i=>evalV4Ip 7 (t2CwVec i) [1] [0,1] p0Z7L) m
private def phi3P0IpGen (t:Fin 15->List ℤ) (m:Fin 15):List ℤ:=combPhi3 (ipAddTrunc 7) (fun f l1 l2 l3 l4=>pow4Ip f l1 l2 l3 l4 m) t lA_P0 lB_P0 lC_P0
private def phi3P0Ip (m:Fin 15):List ℤ:=phi3P0IpGen (fun i=>evalV5Ip 7 (t3CwVec i) [1] [0,1] p0Z7L) m
private lemma combPhi2_rel {A1 B1 C1 A2 B2 C2:Type*} (R:C1->C2->Prop)
    (add1:C1->C1->C1) (add2:C2->C2->C2) (hadd:∀ {x1 y1 x2 y2},R x1 x2->R y1 y2->R (add1 x1 y1) (add2 x2 y2))
    (p1:A1->(Fin 3->B1)->(Fin 3->B1)->(Fin 3->B1)->C1) (p2:A2->(Fin 3->B2)->(Fin 3->B2)->(Fin 3->B2)->C2)
    (t1:Fin 10->A1) (t2:Fin 10->A2) (lA1 lB1 lC1:Fin 3->B1) (lA2 lB2 lC2:Fin 3->B2)
    (L:(Fin 3->B1)->(Fin 3->B2)->Prop) (hA:L lA1 lA2) (hB:L lB1 lB2) (hC:L lC1 lC2)
    (hp:∀ i l1 l2 l3 q1 q2 q3,L l1 q1->L l2 q2->L l3 q3->R (p1 (t1 i) l1 l2 l3) (p2 (t2 i) q1 q2 q3)) :
    R (combPhi2 add1 p1 t1 lA1 lB1 lC1) (combPhi2 add2 p2 t2 lA2 lB2 lC2):=by
  unfold combPhi2
  exact hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hp 0 _ _ _ _ _ _ hA hA hA) (hp 1 _ _ _ _ _ _ hA hA hB))
    (hp 2 _ _ _ _ _ _ hA hA hC)) (hp 3 _ _ _ _ _ _ hA hB hB)) (hp 4 _ _ _ _ _ _ hA hC hC)) (hp 5 _ _ _ _ _ _ hA hB hC))
    (hp 6 _ _ _ _ _ _ hB hB hB)) (hp 7 _ _ _ _ _ _ hB hB hC)) (hp 8 _ _ _ _ _ _ hB hC hC)) (hp 9 _ _ _ _ _ _ hC hC hC)
private lemma combPhi3_rel {A1 B1 C1 A2 B2 C2:Type*} (R:C1->C2->Prop)
    (add1:C1->C1->C1) (add2:C2->C2->C2) (hadd:∀ {x1 y1 x2 y2},R x1 x2->R y1 y2->R (add1 x1 y1) (add2 x2 y2))
    (p1:A1->(Fin 3->B1)->(Fin 3->B1)->(Fin 3->B1)->(Fin 3->B1)->C1)
    (p2:A2->(Fin 3->B2)->(Fin 3->B2)->(Fin 3->B2)->(Fin 3->B2)->C2)
    (t1:Fin 15->A1) (t2:Fin 15->A2) (lA1 lB1 lC1:Fin 3->B1) (lA2 lB2 lC2:Fin 3->B2)
    (L:(Fin 3->B1)->(Fin 3->B2)->Prop) (hA:L lA1 lA2) (hB:L lB1 lB2) (hC:L lC1 lC2)
    (hp:∀ i l1 l2 l3 l4 q1 q2 q3 q4,L l1 q1->L l2 q2->L l3 q3->L l4 q4->R (p1 (t1 i) l1 l2 l3 l4) (p2 (t2 i) q1 q2 q3 q4)) :
    R (combPhi3 add1 p1 t1 lA1 lB1 lC1) (combPhi3 add2 p2 t2 lA2 lB2 lC2):=by
  unfold combPhi3
  exact hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd
    (hp 0 _ _ _ _ _ _ _ _ hA hA hA hA) (hp 1 _ _ _ _ _ _ _ _ hA hA hA hC)) (hp 2 _ _ _ _ _ _ _ _ hA hA hC hC))
    (hp 3 _ _ _ _ _ _ _ _ hA hC hC hC)) (hp 4 _ _ _ _ _ _ _ _ hC hC hC hC)) (hp 5 _ _ _ _ _ _ _ _ hA hA hA hB))
    (hp 6 _ _ _ _ _ _ _ _ hA hA hB hC)) (hp 7 _ _ _ _ _ _ _ _ hA hB hC hC)) (hp 8 _ _ _ _ _ _ _ _ hB hC hC hC))
    (hp 9 _ _ _ _ _ _ _ _ hA hA hB hB)) (hp 10 _ _ _ _ _ _ _ _ hA hB hB hC)) (hp 11 _ _ _ _ _ _ _ _ hB hB hC hC))
    (hp 12 _ _ _ _ _ _ _ _ hA hB hB hB)) (hp 13 _ _ _ _ _ _ _ _ hB hB hB hC)) (hp 14 _ _ _ _ _ _ _ _ hB hB hB hB)
private lemma mul1to2_rel {A1 B1 C1 A2 B2 C2:Type*} (R1:A1->A2->Prop) (R2:B1->B2->Prop) (R3:C1->C2->Prop)
    {a1:C1->C1->C1} {a2:C2->C2->C2} {m1:A1->B1->C1} {m2:A2->B2->C2}
    (ha:∀ {x1 y1 x2 y2},R3 x1 x2->R3 y1 y2->R3 (a1 x1 y1) (a2 x2 y2))
    (hm:∀ {x1 y1 x2 y2},R1 x1 x2->R2 y1 y2->R3 (m1 x1 y1) (m2 x2 y2))
    {h1:Fin 3->A1} {h2:Fin 3->A2} {l1:Fin 3->B1} {l2:Fin 3->B2}
    (hh:∀ j,R1 (h1 j) (h2 j)) (hl:∀ j,R2 (l1 j) (l2 j)) (m:Fin 6) :
    R3 (mul1to2 a1 m1 h1 l1 m) (mul1to2 a2 m2 h2 l2 m):=by
  fin_cases m <;> dsimp[mul1to2] <;> repeat (first | apply ha | apply hm | exact hh _ | exact hl _)
private lemma mul2to3_rel {A1 B1 C1 A2 B2 C2:Type*} (R1:A1->A2->Prop) (R2:B1->B2->Prop) (R3:C1->C2->Prop)
    {a1:C1->C1->C1} {a2:C2->C2->C2} {m1:A1->B1->C1} {m2:A2->B2->C2}
    (ha:∀ {x1 y1 x2 y2},R3 x1 x2->R3 y1 y2->R3 (a1 x1 y1) (a2 x2 y2))
    (hm:∀ {x1 y1 x2 y2},R1 x1 x2->R2 y1 y2->R3 (m1 x1 y1) (m2 x2 y2))
    {h1:Fin 6->A1} {h2:Fin 6->A2} {l1:Fin 3->B1} {l2:Fin 3->B2}
    (hh:∀ j,R1 (h1 j) (h2 j)) (hl:∀ j,R2 (l1 j) (l2 j)) (m:Fin 10) :
    R3 (mul2to3 a1 m1 h1 l1 m) (mul2to3 a2 m2 h2 l2 m):=by
  fin_cases m <;> dsimp[mul2to3] <;> repeat (first | apply ha | apply hm | exact hh _ | exact hl _)
private lemma mul3to4_rel {A1 B1 C1 A2 B2 C2:Type*} (R1:A1->A2->Prop) (R2:B1->B2->Prop) (R3:C1->C2->Prop)
    {a1:C1->C1->C1} {a2:C2->C2->C2} {m1:A1->B1->C1} {m2:A2->B2->C2}
    (ha:∀ {x1 y1 x2 y2},R3 x1 x2->R3 y1 y2->R3 (a1 x1 y1) (a2 x2 y2))
    (hm:∀ {x1 y1 x2 y2},R1 x1 x2->R2 y1 y2->R3 (m1 x1 y1) (m2 x2 y2))
    {h1:Fin 10->A1} {h2:Fin 10->A2} {l1:Fin 3->B1} {l2:Fin 3->B2}
    (hh:∀ j,R1 (h1 j) (h2 j)) (hl:∀ j,R2 (l1 j) (l2 j)) (m:Fin 15) :
    R3 (mul3to4 a1 m1 h1 l1 m) (mul3to4 a2 m2 h2 l2 m):=by
  fin_cases m <;> dsimp[mul3to4] <;> repeat (first | apply ha | apply hm | exact hh _ | exact hl _)
private lemma toAffFunc_linFormV1_lABC (F:Type*) [Field F] :
    (∀ j,toAffFunc 1 (mV F (lA_V1 j))=q3LToAff F (lA_Q3 j))/\(∀ j,toAffFunc 1 (mV F (lB_V1 j))=q3LToAff F (lB_Q3 j))/\(∀ j,toAffFunc 1 (mV F (lC_V1 j))=q3LToAff F (lC_Q3 j)):=by
  have hY:AdjoinRoot.of (qfPolyY F) Polynomial.X=affY F:=rfl
  have hlin:∀ a b c:ℤ,toAffFunc 1 (mV F (linFormV1 a b c))=(a:QfAffRing F)*affX F+(b:QfAffRing F)*affY F+(c:QfAffRing F):=fun a b c=>by
    rw[toAffFunc_eq_evalV,mV_linFormV1,mapV_linFormV1,evalV_linFormV1 _ _ _ _ _ _ (qfPoly_affX_affY F)];simp only[map_intCast];ring
  refine ⟨fun j=>?_,fun j=>?_,fun j=>?_⟩ <;> fin_cases j <;>
    simp[lA_V1,lB_V1,lC_V1,lA_Q3,lB_Q3,lC_Q3,hlin,q3LToAff,ipToPoly,hY,add_comm]
private lemma ha_aff (F:Type*) [Field F] (d:ℕ) {a b:V d ℤ} {qa qb:Q3L}
    (h1:toAffFunc d (mV F a)=q3LToAff F qa) (h2:toAffFunc d (mV F b)=q3LToAff F qb) :
    toAffFunc d (mV F (a+b))=q3LToAff F (q3LAdd qa qb):=by rw[mV_add,map_add,h1,h2,q3LToAff_add]
private lemma hm_aff (F:Type*) [Field F] (d:ℕ) {a:V d ℤ} {b:V 1 ℤ} {qa qb:Q3L}
    (h1:toAffFunc d (mV F a)=q3LToAff F qa) (h2:toAffFunc 1 (mV F b)=q3LToAff F qb) :
    toAffFunc (d+1) (mV F (mulV d 1 a b))=q3LToAff F (q3LMul qa qb):=by rw[mV_mulV,toAffFunc_mulV d 1,h1,h2,q3LToAff_mul]
private lemma toAffFunc_pow3 (F:Type*) [Field F] (f:V 4 ℤ) (qf:Q3L) (hf:toAffFunc 4 (mV F f)=q3LToAff F qf)
    (l1 l2 l3:Fin 3->V 1 ℤ) (q1 q2 q3:Fin 3->Q3L)
    (h1:∀ j,toAffFunc 1 (mV F (l1 j))=q3LToAff F (q1 j))
    (h2:∀ j,toAffFunc 1 (mV F (l2 j))=q3LToAff F (q2 j))
    (h3:∀ j,toAffFunc 1 (mV F (l3 j))=q3LToAff F (q3 j)) (m:Fin 10) :
    toAffFunc 7 (mV F (pow3V f l1 l2 l3 m))=q3LToAff F (pow3Q3 qf q1 q2 q3 m):=by
  let rel (d:ℕ) (v:V d ℤ) (q:Q3L):Prop:=toAffFunc d (mV F v)=q3LToAff F q
  exact mul2to3_rel (rel 6) (rel 1) (rel 7) (ha_aff F 7) (hm_aff F 6)
    (mul1to2_rel (rel 5) (rel 1) (rel 6) (ha_aff F 6) (hm_aff F 5) (fun j=>hm_aff F 4 hf (h1 j)) h2) h3 m
private lemma toAffFunc_pow4 (F:Type*) [Field F] (f:V 5 ℤ) (qf:Q3L) (hf:toAffFunc 5 (mV F f)=q3LToAff F qf)
    (l1 l2 l3 l4:Fin 3->V 1 ℤ) (q1 q2 q3 q4:Fin 3->Q3L)
    (h1:∀ j,toAffFunc 1 (mV F (l1 j))=q3LToAff F (q1 j))
    (h2:∀ j,toAffFunc 1 (mV F (l2 j))=q3LToAff F (q2 j))
    (h3:∀ j,toAffFunc 1 (mV F (l3 j))=q3LToAff F (q3 j))
    (h4:∀ j,toAffFunc 1 (mV F (l4 j))=q3LToAff F (q4 j)) (m:Fin 15) :
    toAffFunc 9 (mV F (pow4V f l1 l2 l3 l4 m))=q3LToAff F (pow4Q3 qf q1 q2 q3 q4 m):=by
  let rel (d:ℕ) (v:V d ℤ) (q:Q3L):Prop:=toAffFunc d (mV F v)=q3LToAff F q
  exact mul3to4_rel (rel 8) (rel 1) (rel 9) (ha_aff F 9) (hm_aff F 8)
    (mul2to3_rel (rel 7) (rel 1) (rel 8) (ha_aff F 8) (hm_aff F 7)
      (mul1to2_rel (rel 6) (rel 1) (rel 7) (ha_aff F 7) (hm_aff F 6) (fun j=>hm_aff F 5 hf (h1 j)) h2) h3) h4 m
private lemma toAffFunc_Phi2_V (F:Type*) [Field F] (m:Fin 10):toAffFunc 7 (mV F (Phi2_V m))=q3LToAff F (phi2Q3 m):=by
  obtain ⟨hA,hB,hC⟩:=toAffFunc_linFormV1_lABC F
  exact combPhi2_rel (fun v q=>toAffFunc 7 (mV F v)=q3LToAff F q) (·+·) q3LAdd (ha_aff F 7) _ _ _ _ _ _ _ _ _ _
    (fun l q=>∀ j,toAffFunc 1 (mV F (l j))=q3LToAff F (q j)) hA hB hC
    (fun i _ _ _ _ _ _ h1 h2 h3=>toAffFunc_pow3 F _ _ (toAffFunc_mkV4R F (t2CwVec i)) _ _ _ _ _ _ h1 h2 h3 m)
private lemma toAffFunc_A2_V (F:Type*) [Field F] (k:Fin 4):toAffFunc 4 (mV F (A2_V k))=q3LToAff F (a2Q3 k):=by
  fin_cases k <;> exact toAffFunc_mkV4R F _
private lemma toAffFunc_Phi3_V (F:Type*) [Field F] (m:Fin 15):toAffFunc 9 (mV F (Phi3_V m))=q3LToAff F (phi3Q3 m):=by
  obtain ⟨hA,hB,hC⟩:=toAffFunc_linFormV1_lABC F
  exact combPhi3_rel (fun v q=>toAffFunc 9 (mV F v)=q3LToAff F q) (·+·) q3LAdd (ha_aff F 9) _ _ _ _ _ _ _ _ _ _
    (fun l q=>∀ j,toAffFunc 1 (mV F (l j))=q3LToAff F (q j)) hA hB hC
    (fun i _ _ _ _ _ _ _ _ h1 h2 h3 h4=>toAffFunc_pow4 F _ _ (toAffFunc_mkV5 F (t3CwVec i)) _ _ _ _ _ _ _ _ h1 h2 h3 h4 m)
private lemma toAffFunc_B2_V (F:Type*) [Field F] (k:Fin 5):toAffFunc 5 (mV F (B2_V k))=q3LToAff F (b2Q3 k):=by
  fin_cases k <;> exact toAffFunc_mkV5 F _
section P0Series
variable {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
private lemma ha_ip7 {v:Place F} {t X Y Z:QFF F} (ht:HOrd v t 1) (d:ℕ) {a b:V d ℤ} {p q:List ℤ}
    (hA:HOrd v (evalV d (mV (QFF F) a) X Y Z-ipEval p t) 7)
    (hB:HOrd v (evalV d (mV (QFF F) b) X Y Z-ipEval q t) 7) :
    HOrd v (evalV d (mV (QFF F) (a+b)) X Y Z-ipEval (ipAddTrunc 7 p q) t) 7:=by
  rw[mV_add,evalV_add];exact hasOrdGe_addTrunc ht hA hB
private lemma hm_ip7 {v:Place F} {t X Y Z:QFF F} (ht:HOrd v t 1) (hQ:qfPoly X Y Z=0)
    (d:ℕ) {a:V d ℤ} {b:V 1 ℤ} {p q:List ℤ}
    (hA:HOrd v (evalV d (mV (QFF F) a) X Y Z-ipEval p t) 7)
    (hB:HOrd v (evalV 1 (mV (QFF F) b) X Y Z-ipEval q t) 7) :
    HOrd v (evalV (d+1) (mV (QFF F) (mulV d 1 a b)) X Y Z-ipEval (ipMulTrunc 7 p q) t) 7:=by
  rw[mV_mulV,evalV_mulV d 1 _ _ _ _ _ hQ];exact hasOrdGe_mulTrunc ht (by have:=(hA.mono (by omega:(0:ℤ)<= 7)).add (hasOrdGe_ipEval_zero ht p);rwa[sub_add_cancel] at this) hA hB
private lemma hasOrdGe_pow3Ip {v:Place F} {t X Y Z:QFF F} (ht:HOrd v t 1) (hQ:qfPoly X Y Z=0)
    (f:V 4 ℤ) (fL:List ℤ) (hf:HOrd v (evalV 4 (mV (QFF F) f) X Y Z-ipEval fL t) 7)
    (l1 l2 l3:Fin 3->V 1 ℤ) (q1 q2 q3:Fin 3->List ℤ)
    (h1:∀ j,HOrd v (evalV 1 (mV (QFF F) (l1 j)) X Y Z-ipEval (q1 j) t) 7)
    (h2:∀ j,HOrd v (evalV 1 (mV (QFF F) (l2 j)) X Y Z-ipEval (q2 j) t) 7)
    (h3:∀ j,HOrd v (evalV 1 (mV (QFF F) (l3 j)) X Y Z-ipEval (q3 j) t) 7) (m:Fin 10) :
    HOrd v (evalV 7 (mV (QFF F) (pow3V f l1 l2 l3 m)) X Y Z-ipEval (pow3Ip fL q1 q2 q3 m) t) 7:=by
  let rel (d:ℕ) (u:V d ℤ) (p:List ℤ):Prop:=HOrd v (evalV d (mV (QFF F) u) X Y Z-ipEval p t) 7
  exact mul2to3_rel (rel 6) (rel 1) (rel 7) (ha_ip7 ht 7) (hm_ip7 ht hQ 6)
    (mul1to2_rel (rel 5) (rel 1) (rel 6) (ha_ip7 ht 6) (hm_ip7 ht hQ 5) (fun j=>hm_ip7 ht hQ 4 hf (h1 j)) h2) h3 m
private lemma hasOrdGe_pow4Ip {v:Place F} {t X Y Z:QFF F} (ht:HOrd v t 1) (hQ:qfPoly X Y Z=0)
    (f:V 5 ℤ) (fL:List ℤ) (hf:HOrd v (evalV 5 (mV (QFF F) f) X Y Z-ipEval fL t) 7)
    (l1 l2 l3 l4:Fin 3->V 1 ℤ) (q1 q2 q3 q4:Fin 3->List ℤ)
    (h1:∀ j,HOrd v (evalV 1 (mV (QFF F) (l1 j)) X Y Z-ipEval (q1 j) t) 7)
    (h2:∀ j,HOrd v (evalV 1 (mV (QFF F) (l2 j)) X Y Z-ipEval (q2 j) t) 7)
    (h3:∀ j,HOrd v (evalV 1 (mV (QFF F) (l3 j)) X Y Z-ipEval (q3 j) t) 7)
    (h4:∀ j,HOrd v (evalV 1 (mV (QFF F) (l4 j)) X Y Z-ipEval (q4 j) t) 7) (m:Fin 15) :
    HOrd v (evalV 9 (mV (QFF F) (pow4V f l1 l2 l3 l4 m)) X Y Z-ipEval (pow4Ip fL q1 q2 q3 q4 m) t) 7:=by
  let rel (d:ℕ) (u:V d ℤ) (p:List ℤ):Prop:=HOrd v (evalV d (mV (QFF F) u) X Y Z-ipEval p t) 7
  exact mul3to4_rel (rel 8) (rel 1) (rel 9) (ha_ip7 ht 9) (hm_ip7 ht hQ 8)
    (mul2to3_rel (rel 7) (rel 1) (rel 8) (ha_ip7 ht 8) (hm_ip7 ht hQ 7)
      (mul1to2_rel (rel 6) (rel 1) (rel 7) (ha_ip7 ht 7) (hm_ip7 ht hQ 6) (fun j=>hm_ip7 ht hQ 5 hf (h1 j)) h2) h3) h4 m
private lemma p0_lABC_approx (F:Type*) [Field F] [Fact ((13:F)≠0)] :
    (∀ j,HOrd (Place.inf .P0) (evalV 1 (mKF F (lA_V1 j)) 1 (tP0 F) (zP0 F)-ipEval (lA_P0 j) (tP0 F)) 7)/\(∀ j,HOrd (Place.inf .P0) (evalV 1 (mKF F (lB_V1 j)) 1 (tP0 F) (zP0 F)-ipEval (lB_P0 j) (tP0 F)) 7)/\(∀ j,HOrd (Place.inf .P0) (evalV 1 (mKF F (lC_V1 j)) 1 (tP0 F) (zP0 F)-ipEval (lC_P0 j) (tP0 F)) 7):=by
  obtain ⟨ht1,hz0,hzd⟩:=p0_z_approx F;have hX:HOrd (Place.inf .P0) ((1:QFF F)-ipEval [1] (tP0 F)) 7:=by simp[ipEval];exact HasOrdGe.zero _ 7
  have hY:HOrd (Place.inf .P0) (tP0 F-ipEval [0,1] (tP0 F)) 7:=by simp[ipEval];exact HasOrdGe.zero _ 7
  refine ⟨fun j=>?_,fun j=>?_,fun j=>?_⟩ <;> fin_cases j <;>
    exact evalV1Ip_approx ht1 _ _ _ (qfPoly_chartX F) (HasOrdGe.one _) (ht1.mono (by omega)) hz0 hX hY hzd
private lemma phi2P0IpGen_approx (F:Type*) [Field F] [Fact ((13:F)≠0)] (t:Fin 10->List ℤ)
    (ht:∀ i,HOrd (Place.inf .P0) (evalV 4 (mKF F (t2VecZ i)) 1 (tP0 F) (zP0 F)-ipEval (t i) (tP0 F)) 7) (m:Fin 10) :
    HOrd (Place.inf .P0) (evalV 7 (mKF F (Phi2_V m)) 1 (tP0 F) (zP0 F)-ipEval (phi2P0IpGen t m) (tP0 F)) 7:=by
  have ht1:=(p0_z_approx F).1;obtain ⟨hA,hB,hC⟩:=p0_lABC_approx F
  exact combPhi2_rel (fun v p=>HOrd (Place.inf .P0) (evalV 7 (mKF F v) 1 (tP0 F) (zP0 F)-ipEval p (tP0 F)) 7)
    (·+·) (ipAddTrunc 7) (ha_ip7 ht1 7) _ _ _ _ _ _ _ _ _ _
    (fun l p=>∀ j,HOrd (Place.inf .P0) (evalV 1 (mKF F (l j)) 1 (tP0 F) (zP0 F)-ipEval (p j) (tP0 F)) 7)
    hA hB hC (fun i _ _ _ _ _ _ h1 h2 h3=>hasOrdGe_pow3Ip ht1 (qfPoly_chartX F) _ _ (ht i) _ _ _ _ _ _ h1 h2 h3 m)
private lemma phi2P0Ip_approx (F:Type*) [Field F] [Fact ((13:F)≠0)] (m:Fin 10) :
    HOrd (Place.inf .P0) (evalV 7 (mKF F (Phi2_V m)) 1 (tP0 F) (zP0 F)-ipEval (phi2P0Ip m) (tP0 F)) 7 :=
  phi2P0IpGen_approx F _ (fun i=>p0_v4_approx F (t2CwVec i)) m
private lemma phi3P0IpGen_approx (F:Type*) [Field F] [Fact ((13:F)≠0)] (t:Fin 15->List ℤ)
    (ht:∀ i,HOrd (Place.inf .P0) (evalV 5 (mKF F (t3VecZ i)) 1 (tP0 F) (zP0 F)-ipEval (t i) (tP0 F)) 7) (m:Fin 15) :
    HOrd (Place.inf .P0) (evalV 9 (mKF F (Phi3_V m)) 1 (tP0 F) (zP0 F)-ipEval (phi3P0IpGen t m) (tP0 F)) 7:=by
  have ht1:=(p0_z_approx F).1;obtain ⟨hA,hB,hC⟩:=p0_lABC_approx F
  exact combPhi3_rel (fun v p=>HOrd (Place.inf .P0) (evalV 9 (mKF F v) 1 (tP0 F) (zP0 F)-ipEval p (tP0 F)) 7)
    (·+·) (ipAddTrunc 7) (ha_ip7 ht1 9) _ _ _ _ _ _ _ _ _ _
    (fun l p=>∀ j,HOrd (Place.inf .P0) (evalV 1 (mKF F (l j)) 1 (tP0 F) (zP0 F)-ipEval (p j) (tP0 F)) 7)
    hA hB hC (fun i _ _ _ _ _ _ _ _ h1 h2 h3 h4=>hasOrdGe_pow4Ip ht1 (qfPoly_chartX F) _ _ (ht i) _ _ _ _ _ _ _ _ h1 h2 h3 h4 m)
private lemma phi3P0Ip_approx (F:Type*) [Field F] [Fact ((13:F)≠0)] (m:Fin 15) :
    HOrd (Place.inf .P0) (evalV 9 (mKF F (Phi3_V m)) 1 (tP0 F) (zP0 F)-ipEval (phi3P0Ip m) (tP0 F)) 7 :=
  phi3P0IpGen_approx F _ (fun i=>p0_v5_approx F (t3CwVec i)) m
end P0Series
section EvalSum
variable {R : Type*} [CommRing R]
private lemma ha_ev {x y z:R} (d:ℕ) {a b:V d ℤ} {ra rb:R}
    (h1:evalV d (mV R a) x y z=ra) (h2:evalV d (mV R b) x y z=rb) :
    evalV d (mV R (a+b)) x y z=ra+rb:=by rw[mV_add,evalV_add,h1,h2]
private lemma hm_ev {x y z:R} (hQ:qfPoly x y z=0) (d:ℕ) {a:V d ℤ} {b:V 1 ℤ} {ra rb:R}
    (h1:evalV d (mV R a) x y z=ra) (h2:evalV 1 (mV R b) x y z=rb) :
    evalV (d+1) (mV R (mulV d 1 a b)) x y z=ra*rb:=by rw[mV_mulV,evalV_mulV d 1 _ _ _ _ _ hQ,h1,h2]
lemma evalV_pow3V_eq_pow3R (f:V 4 ℤ) (l1 l2 l3:Fin 3->V 1 ℤ) (x y z:R) (hQ:qfPoly x y z=0) (m:Fin 10) :
    evalV 7 (mV R (pow3V f l1 l2 l3 m)) x y z=pow3R (evalV 4 (mV R f) x y z)
      (fun j=>evalV 1 (mV R (l1 j)) x y z) (fun j=>evalV 1 (mV R (l2 j)) x y z) (fun j=>evalV 1 (mV R (l3 j)) x y z) m:=by
  let rel (d:ℕ) (u:V d ℤ) (r:R):Prop:=evalV d (mV R u) x y z=r
  exact mul2to3_rel (rel 6) (rel 1) (rel 7) (ha_ev 7) (hm_ev hQ 6)
    (mul1to2_rel (rel 5) (rel 1) (rel 6) (ha_ev 6) (hm_ev hQ 5) (fun j=>hm_ev hQ 4 rfl rfl) (fun _=>rfl)) (fun _=>rfl) m
lemma evalV_pow4V_eq_pow4R (f:V 5 ℤ) (l1 l2 l3 l4:Fin 3->V 1 ℤ) (x y z:R) (hQ:qfPoly x y z=0) (m:Fin 15) :
    evalV 9 (mV R (pow4V f l1 l2 l3 l4 m)) x y z=pow4R (evalV 5 (mV R f) x y z)
      (fun j=>evalV 1 (mV R (l1 j)) x y z) (fun j=>evalV 1 (mV R (l2 j)) x y z)
      (fun j=>evalV 1 (mV R (l3 j)) x y z) (fun j=>evalV 1 (mV R (l4 j)) x y z) m:=by
  let rel (d:ℕ) (u:V d ℤ) (r:R):Prop:=evalV d (mV R u) x y z=r
  exact mul3to4_rel (rel 8) (rel 1) (rel 9) (ha_ev 9) (hm_ev hQ 8)
    (mul2to3_rel (rel 7) (rel 1) (rel 8) (ha_ev 8) (hm_ev hQ 7)
      (mul1to2_rel (rel 6) (rel 1) (rel 7) (ha_ev 7) (hm_ev hQ 6) (fun j=>hm_ev hQ 5 rfl rfl) (fun _=>rfl)) (fun _=>rfl)) (fun _=>rfl) m
lemma evalV_lABC_pt (x y z:R) (hQ:qfPoly x y z=0) :
    ((fun j:Fin 3=>evalV 1 (mV R (lA_V1 j)) x y z)=![0,z,-y])/\((fun j:Fin 3=>evalV 1 (mV R (lB_V1 j)) x y z)=![-z,-z,x+y])/\((fun j:Fin 3=>evalV 1 (mV R (lC_V1 j)) x y z)=![y,-x-z,y]):=by
  have hlin:∀ a b c:ℤ,evalV 1 (mV R (linFormV1 a b c)) x y z=(a:R)*x+(b:R)*y+(c:R)*z :=
    fun a b c=>by rw[mV_linFormV1,evalV_linFormV1 _ _ _ _ _ _ hQ]
  refine ⟨funext fun j=>?_,funext fun j=>?_,funext fun j=>?_⟩ <;> fin_cases j <;>
    simp[lA_V1,lB_V1,lC_V1,hlin,sub_eq_add_neg,add_comm]
lemma evalV_t2VecZ (x y z:R) :
    evalV 4 (mV R (t2VecZ 0)) x y z=t2DenW x y z/\evalV 4 (mV R (t2VecZ 1)) x y z=t2E1yw x y z/\evalV 4 (mV R (t2VecZ 2)) x y z=t2E1w x y z/\evalV 4 (mV R (t2VecZ 3)) x y z=t2E2yw x y z/\evalV 4 (mV R (t2VecZ 4)) x y z=t2E2w x y z/\evalV 4 (mV R (t2VecZ 5)) x y z=t2M11w x y z/\evalV 4 (mV R (t2VecZ 6)) x y z=t2E3yw x y z/\evalV 4 (mV R (t2VecZ 7)) x y z=t2M12w x y z/\evalV 4 (mV R (t2VecZ 8)) x y z=t2M21w x y z/\evalV 4 (mV R (t2VecZ 9)) x y z=t2E3w x y z:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    (rw[t2VecZ,mV_mkV4R,evalV_mkV4R];simp[t2CwVec,t2DenW,t2E1yw,t2E1w,t2E2yw,t2E2w,t2M11w,t2E3yw,t2M12w,t2M21w,t2E3w];ring)
def evalPhi2Pt (x y z:R) (m:Fin 10):R :=
  combPhi2 (·+·) (fun f l1 l2 l3=>pow3R f l1 l2 l3 m)
    ![t2DenW x y z,t2E1yw x y z,t2E1w x y z,t2E2yw x y z,t2E2w x y z,t2M11w x y z,t2E3yw x y z,t2M12w x y z,t2M21w x y z,t2E3w x y z]
    ![0,z,-y] ![-z,-z,x+y] ![y,-x-z,y]
def evalPhi3Pt (x y z:R) (m:Fin 15):R :=
  combPhi3 (·+·) (fun f l1 l2 l3 l4=>pow4R f l1 l2 l3 l4 m) (fun i=>evalDeg5 (t3CwVec i) x y z)
    ![0,z,-y] ![-z,-z,x+y] ![y,-x-z,y]
lemma evalV_Phi2_eq_evalPhi2Pt (x y z:R) (hQ:qfPoly x y z=0) (m:Fin 10) :
    evalV 7 (mV R (Phi2_V m)) x y z=evalPhi2Pt x y z m:=by
  obtain ⟨hA,hB,hC⟩:=evalV_lABC_pt x y z hQ;obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩:=evalV_t2VecZ x y z
  have ht:∀ i:Fin 10,evalV 4 (mV R (t2VecZ i)) x y z =
      (![t2DenW x y z,t2E1yw x y z,t2E1w x y z,t2E2yw x y z,t2E2w x y z,t2M11w x y z,t2E3yw x y z,t2M12w x y z,t2M21w x y z,t2E3w x y z]:Fin 10->R) i:=fun i=>by
    fin_cases i <;> assumption
  exact combPhi2_rel (fun v r=>evalV 7 (mV R v) x y z=r) (·+·) (·+·) (fun h1 h2=>by rw[mV_add,evalV_add,h1,h2])
    _ _ _ _ _ _ _ _ _ _ (fun l r=>(fun j=>evalV 1 (mV R (l j)) x y z)=r) hA hB hC
    (fun i _ _ _ _ _ _ h1 h2 h3=>by rw[evalV_pow3V_eq_pow3R _ _ _ _ _ _ _ hQ,ht i,h1,h2,h3])
lemma evalV_Phi3_eq_evalPhi3Pt (x y z:R) (hQ:qfPoly x y z=0) (m:Fin 15) :
    evalV 9 (mV R (Phi3_V m)) x y z=evalPhi3Pt x y z m:=by
  obtain ⟨hA,hB,hC⟩:=evalV_lABC_pt x y z hQ
  have ht3:∀ i:Fin 15,evalV 5 (mV R (t3VecZ i)) x y z=evalDeg5 (t3CwVec i) x y z:=fun i=>by
    rw[t3VecZ,mV_mkV5,evalV_mkV5,evalDeg5]
  exact combPhi3_rel (fun v r=>evalV 9 (mV R v) x y z=r) (·+·) (·+·) (fun h1 h2=>by rw[mV_add,evalV_add,h1,h2])
    _ _ _ _ _ _ _ _ _ _ (fun l r=>(fun j=>evalV 1 (mV R (l j)) x y z)=r) hA hB hC
    (fun i _ _ _ _ _ _ _ _ h1 h2 h3 h4=>by rw[evalV_pow4V_eq_pow4R _ _ _ _ _ _ _ _ hQ,ht3 i,h1,h2,h3,h4])
end EvalSum
noncomputable def fixA1:DivQ:=(2:ℤ)•pInf ℚ .P0+pPt (P5_pt ℚ)+sg1 V_BW2+sg1 V_S7
noncomputable def fixA2:DivQ:=(3:ℤ)•pInf ℚ .P0+sg1 V_BW2
noncomputable def fixB1:DivQ :=
  (2:ℤ)•pInf ℚ .P0+pInf ℚ .P2+pPt (P6_pt ℚ)+sg1 V_BW3+sg1 V_S2+sg1 V_S6
noncomputable def fixB2:DivQ:=(4:ℤ)•pInf ℚ .P0+sg1 V_BW3
private lemma single1_nn (v:Place ℚ):(0:DivQ)<= Finsupp.single v 1:=Finsupp.single_nonneg.mpr (by norm_num)
lemma fixA1_nonneg:0<= fixA1:=add_nonneg (add_nonneg (add_nonneg (smul_nonneg (by norm_num) (single1_nn _)) (single1_nn _)) (single1_nn _)) (single1_nn _)
lemma fixA2_nonneg:0<= fixA2:=add_nonneg (smul_nonneg (by norm_num) (single1_nn _)) (single1_nn _)
lemma fixB1_nonneg:0<= fixB1:=add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (smul_nonneg (by norm_num) (single1_nn _)) (single1_nn _)) (single1_nn _)) (single1_nn _)) (single1_nn _)) (single1_nn _)
lemma fixB2_nonneg:0<= fixB2:=add_nonneg (smul_nonneg (by norm_num) (single1_nn _)) (single1_nn _)
lemma degDiv_fixA1:degDiv fixA1=14:=by simp only[fixA1,map_add,map_zsmul,degDiv_single,placeDeg_inf,placeDeg_ptPlace,placeDeg_V_BW2,placeDeg_V_S7];norm_num
lemma degDiv_fixA2:degDiv fixA2=7:=by simp only[fixA2,map_add,map_zsmul,degDiv_single,placeDeg_inf,placeDeg_V_BW2];norm_num
lemma degDiv_fixB1:degDiv fixB1=16:=by simp only[fixB1,map_add,map_zsmul,degDiv_single,placeDeg_inf,placeDeg_ptPlace,placeDeg_V_BW3,placeDeg_V_S2,placeDeg_V_S6];norm_num
lemma degDiv_fixB2:degDiv fixB2=8:=by simp only[fixB2,map_add,map_zsmul,degDiv_single,placeDeg_inf,placeDeg_V_BW3];norm_num
private lemma affIdealOf_nsmul_inf (n:ℕ) (i:InfPlace):affIdealOf ((n:ℤ)•Finsupp.single (Place.inf i) (1:ℤ))=⊤:=by
  induction n with
  | zero=>simp[affIdealOf]
  | succ n ih =>
    rw[show ((n+1:ℕ):ℤ)•Finsupp.single (Place.inf i) (1:ℤ) =
        (n:ℤ)•Finsupp.single (Place.inf i) 1+Finsupp.single (Place.inf i) 1 by push_cast;module,affIdealOf_add (smul_nonneg (by positivity) (single1_nn _)) (single1_nn _),ih,affIdealOf_single_inf,Ideal.mul_top]
private def fixA1L:List ℤ:=ipMulR (ipMulR d4BW2L [1,1]) s7L
private def fixB1L:List ℤ:=ipMulR (ipMulR (ipMulR d4BW3L [-3,2]) s2L) s6L
private lemma fixA1_relNorm:Ideal.relNorm (Polynomial ℚ) (affIdealOf fixA1)=Ideal.span {ipToPoly ℚ fixA1L}:=by
  have hP5:Ideal.relNorm (Polynomial ℚ) (affIdealOf (pPt (P5_pt ℚ)))=Ideal.span {ipToPoly ℚ [1,1]}:=by
    rw[show P5_pt ℚ=mkAffPt 1 (-1) (by unfold qfPoly;norm_num) from rfl,relNorm_single_affPt];congr 1;simp[ipToPoly];ring
  rw[fixA1,affIdealOf_add (add_nonneg (add_nonneg (smul_nonneg (by norm_num) (single1_nn _)) (single1_nn _)) (single1_nn _)) (single1_nn _),affIdealOf_add (add_nonneg (smul_nonneg (by norm_num) (single1_nn _)) (single1_nn _)) (single1_nn _),affIdealOf_add (smul_nonneg (by norm_num) (single1_nn _)) (single1_nn _),show affIdealOf ((2:ℤ)•pInf ℚ .P0)=⊤ from affIdealOf_nsmul_inf 2 .P0,Ideal.top_mul,map_mul,map_mul,hP5,V_BW2,bw2Data.relNorm_eq,V_S7,s7Data.relNorm_eq,
    Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,fixA1L,ipToPoly_mulR,ipToPoly_mulR]
  exact congrArg (fun p:Polynomial ℚ=>Ideal.span {p}) (by rw[mul_comm (ipToPoly ℚ [1,1]) (ipToPoly ℚ d4BW2L)])
private lemma fixA2_relNorm:Ideal.relNorm (Polynomial ℚ) (affIdealOf fixA2)=Ideal.span {ipToPoly ℚ d4BW2L}:=by
  rw[fixA2,affIdealOf_add (smul_nonneg (by norm_num) (single1_nn _)) (single1_nn _),show affIdealOf ((3:ℤ)•pInf ℚ .P0)=⊤ from affIdealOf_nsmul_inf 3 .P0,Ideal.top_mul,V_BW2,bw2Data.relNorm_eq]
private lemma fixB1_relNorm:Ideal.relNorm (Polynomial ℚ) (affIdealOf fixB1)=Ideal.span {ipToPoly ℚ fixB1L}:=by
  have hP6:Ideal.relNorm (Polynomial ℚ) (affIdealOf (pPt (P6_pt ℚ)))=Ideal.span {ipToPoly ℚ [-3,2]}:=by
    rw[show P6_pt ℚ=mkAffPt (5/2) (3/2) (by unfold qfPoly;ring) from mkPt_eq_iff.mpr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩,relNorm_single_affPt]
    refine Ideal.span_singleton_eq_span_singleton.mpr
      ⟨Units.map Polynomial.C.toMonoidHom (Units.mk0 (2:ℚ) (by norm_num)),?_⟩
    change (Polynomial.X-Polynomial.C (3/2:ℚ))*Polynomial.C (2:ℚ)=ipToPoly ℚ [-3,2];simp only[ipToPoly,Int.cast_neg,Int.cast_ofNat];rw[sub_mul,←Polynomial.C_mul];norm_num;ring
  have hnn:=fun (n:ℤ) (hn:0<= n)=>smul_nonneg hn (single1_nn (Place.inf .P0))
  rw[fixB1,affIdealOf_add (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hnn 2 (by norm_num)) (single1_nn _)) (single1_nn _)) (single1_nn _)) (single1_nn _)) (single1_nn _),affIdealOf_add (add_nonneg (add_nonneg (add_nonneg (hnn 2 (by norm_num)) (single1_nn _)) (single1_nn _)) (single1_nn _)) (single1_nn _),affIdealOf_add (add_nonneg (add_nonneg (hnn 2 (by norm_num)) (single1_nn _)) (single1_nn _)) (single1_nn _),
    affIdealOf_add (add_nonneg (hnn 2 (by norm_num)) (single1_nn _)) (single1_nn _),affIdealOf_add (hnn 2 (by norm_num)) (single1_nn _),show affIdealOf ((2:ℤ)•pInf ℚ .P0)=⊤ from affIdealOf_nsmul_inf 2 .P0,affIdealOf_single_inf,Ideal.mul_top,Ideal.top_mul,map_mul,map_mul,map_mul,hP6,V_BW3,bw3Data.relNorm_eq,V_S2,s2Data.relNorm_eq,V_S6,s6Data.relNorm_eq,Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton,fixB1L,ipToPoly_mulR,ipToPoly_mulR,ipToPoly_mulR]
  exact congrArg (fun p:Polynomial ℚ=>Ideal.span {p}) (by rw[mul_comm (ipToPoly ℚ [-3,2]) (ipToPoly ℚ d4BW3L)])
private lemma fixB2_relNorm:Ideal.relNorm (Polynomial ℚ) (affIdealOf fixB2)=Ideal.span {ipToPoly ℚ d4BW3L}:=by
  rw[fixB2,affIdealOf_add (smul_nonneg (by norm_num) (single1_nn _)) (single1_nn _),show affIdealOf ((4:ℤ)•pInf ℚ .P0)=⊤ from affIdealOf_nsmul_inf 4 .P0,Ideal.top_mul,V_BW3,bw3Data.relNorm_eq]
lemma fixA1_le_Phi2 (m:Fin 10) (hF:mVQ (Phi2_V m)≠0):fixA1<= divHom 7 (mVQ (Phi2_V m)) hF:=by
  have htake:(phi2P0Ip m).take 2=List.replicate 2 0:=by clear hF;revert m;decide +kernel
  have hP0:=(divHom_P0_of_approx hF (phi2P0Ip_approx ℚ m) (k:=2) (by decide) fun j hj=>by rw[list_getD_eq_zero_of_take_replicate htake hj,Int.cast_zero]).1
  have hP5:(1:ℤ)<= divHom 7 (mVQ (Phi2_V m)) hF (ptPlace (P5_pt ℚ)) :=
    val_ge_one_of_evalV_zero hF (x:=1) (y:=-1) (z:=1) (Or.inl one_ne_zero) (by unfold qfPoly;norm_num) (by
      change evalV 7 (mV ℚ (Phi2_V m)) 1 (-1) 1=0;rw[evalV_Phi2_eq_evalPhi2Pt _ _ _ (by unfold qfPoly;norm_num)];clear hF hP0 htake;revert m;decide +kernel)
  have hBW2:(1:ℤ)<= divHom 7 (mVQ (Phi2_V m)) hF V_BW2 :=
    le_of_single_mem (bw2Data.mem_divHom_of_q3 _ hF (phi2Q3 m) (toAffFunc_Phi2_V ℚ m) (by clear hF hP0 hP5 htake;revert m;decide +kernel))
  have hS7:(1:ℤ)<= divHom 7 (mVQ (Phi2_V m)) hF V_S7 :=
    le_of_single_mem (s7Data.mem_divHom_of_q3 _ hF (phi2Q3 m) (toAffFunc_Phi2_V ℚ m) (by clear hF hP0 hP5 hBW2 htake;revert m;decide +kernel))
  have hB2d:placeDeg V_BW2≠1:=by rw[placeDeg_V_BW2];decide
  have hS7d:placeDeg V_S7≠1:=by rw[placeDeg_V_S7];decide
  have hSB:V_S7≠V_BW2:=place_ne_of_deg_ne (by rw[placeDeg_V_S7,placeDeg_V_BW2];decide)
  have h1:=single_le_of_val (divHom_nonneg 7 _ hF) hP0;have h2:=add_single_le h1 (by simp[sNe (mkPt_ne_inf _ _ one_ne_zero .P0),P5_pt]) hP5
  have h3:=add_single_le h2 (by simp[sNe (deg_ne1 hB2d (placeDeg_inf .P0)),sNe (deg_ne1 hB2d (placeDeg_ptPlace _))]) hBW2
  have h4:=add_single_le h3 (by simp[sNe (deg_ne1 hS7d (placeDeg_inf .P0)),sNe (deg_ne1 hS7d (placeDeg_ptPlace _)),sNe hSB]) hS7
  simpa[fixA1,pInf,pPt] using h4
lemma fixA2_le_A2 (k:Fin 4) (hF:mVQ (A2_V k)≠0):fixA2<= divHom 4 (mVQ (A2_V k)) hF:=by
  have hP0:(3:ℤ)<= divHom 4 (mVQ (A2_V k)) hF (Place.inf .P0):=by fin_cases k <;> exact p0_mkV4R_ge hF (k:=3) (by decide) (by decide +kernel)
  have hBW2:(1:ℤ)<= divHom 4 (mVQ (A2_V k)) hF V_BW2 :=
    le_of_single_mem (bw2Data.mem_divHom_of_q3 _ hF (a2Q3 k) (toAffFunc_A2_V ℚ k) (by clear hF hP0;revert k;decide +kernel))
  simpa[fixA2,pInf] using add_single_le (single_le_of_val (divHom_nonneg 4 _ hF) hP0)
    (by simp[sNe (deg_ne1 (by rw[placeDeg_V_BW2];decide:placeDeg V_BW2≠1) (placeDeg_inf .P0))]) hBW2
private lemma phi3_le_q3 (m:Fin 15) (hF:mVQ (Phi3_V m)≠0) :
    (1:ℤ)<= divHom 9 (mVQ (Phi3_V m)) hF V_BW3/\(1:ℤ)<= divHom 9 (mVQ (Phi3_V m)) hF V_S2/\(1:ℤ)<= divHom 9 (mVQ (Phi3_V m)) hF V_S6 :=
  ⟨le_of_single_mem (bw3Data.mem_divHom_of_q3 _ hF (phi3Q3 m) (toAffFunc_Phi3_V ℚ m) (by clear hF;revert m;decide +kernel)),le_of_single_mem (s2Data.mem_divHom_of_q3 _ hF (phi3Q3 m) (toAffFunc_Phi3_V ℚ m) (by clear hF;revert m;decide +kernel)),le_of_single_mem (s6Data.mem_divHom_of_q3 _ hF (phi3Q3 m) (toAffFunc_Phi3_V ℚ m) (by clear hF;revert m;decide +kernel))⟩
lemma fixB1_le_Phi3 (m:Fin 15) (hF:mVQ (Phi3_V m)≠0):fixB1<= divHom 9 (mVQ (Phi3_V m)) hF:=by
  have htake:(phi3P0Ip m).take 2=List.replicate 2 0:=by clear hF;revert m;decide +kernel
  have hP0:=(divHom_P0_of_approx hF (phi3P0Ip_approx ℚ m) (k:=2) (by decide) fun j hj=>by rw[list_getD_eq_zero_of_take_replicate htake hj,Int.cast_zero]).1
  have hP2:(1:ℤ)<= divHom 9 (mVQ (Phi3_V m)) hF (Place.inf .P2):=by
    rw[←ptPlace_P2 ℚ];exact val_ge_one_of_evalV_zero hF (x:=1) (y:=1) (z:=0) (Or.inl one_ne_zero) (by unfold qfPoly;norm_num) (by
      change evalV 9 (mV ℚ (Phi3_V m)) 1 1 0=0;rw[evalV_Phi3_eq_evalPhi3Pt _ _ _ (by unfold qfPoly;norm_num)];clear hF hP0 htake;revert m;decide +kernel)
  have hP6:(1:ℤ)<= divHom 9 (mVQ (Phi3_V m)) hF (ptPlace (P6_pt ℚ)) :=
    val_ge_one_of_evalV_zero hF (x:=5) (y:=3) (z:=2) (Or.inl (by norm_num)) (by unfold qfPoly;norm_num) (by
      change evalV 9 (mV ℚ (Phi3_V m)) 5 3 2=0;rw[evalV_Phi3_eq_evalPhi3Pt _ _ _ (by unfold qfPoly;norm_num)];clear hF hP0 hP2 htake;revert m;decide +kernel)
  obtain ⟨hBW3,hS2,hS6⟩:=phi3_le_q3 m hF;have hB3d:placeDeg V_BW3≠1:=by rw[placeDeg_V_BW3];decide
  have hS2d:placeDeg V_S2≠1:=by rw[placeDeg_V_S2];decide
  have hS6d:placeDeg V_S6≠1:=by rw[placeDeg_V_S6];decide
  have h2B:V_S2≠V_BW3:=place_ne_of_deg_ne (by rw[placeDeg_V_S2,placeDeg_V_BW3];decide)
  have h6B:V_S6≠V_BW3:=place_ne_of_deg_ne (by rw[placeDeg_V_S6,placeDeg_V_BW3];decide)
  have h62:V_S6≠V_S2:=place_ne_of_deg_ne (by rw[placeDeg_V_S6,placeDeg_V_S2];decide)
  have h1:=single_le_of_val (divHom_nonneg 9 _ hF) hP0;have h2:=add_single_le h1 (by simp) hP2
  have h3:=add_single_le h2 (by simp[sNe (mkPt_ne_inf _ _ (by norm_num:(2:ℚ)≠0) .P0),sNe (mkPt_ne_inf _ _ (by norm_num:(2:ℚ)≠0) .P2),P6_pt]) hP6
  have h4:=add_single_le h3 (by simp[sNe (deg_ne1 hB3d (placeDeg_inf .P0)),sNe (deg_ne1 hB3d (placeDeg_inf .P2)),sNe (deg_ne1 hB3d (placeDeg_ptPlace _))]) hBW3
  have h5:=add_single_le h4 (by simp[sNe (deg_ne1 hS2d (placeDeg_inf .P0)),sNe (deg_ne1 hS2d (placeDeg_inf .P2)),sNe (deg_ne1 hS2d (placeDeg_ptPlace _)),sNe h2B]) hS2
  have h6:=add_single_le h5 (by simp[sNe (deg_ne1 hS6d (placeDeg_inf .P0)),sNe (deg_ne1 hS6d (placeDeg_inf .P2)),sNe (deg_ne1 hS6d (placeDeg_ptPlace _)),sNe h6B,sNe h62]) hS6
  simpa[fixB1,pInf,pPt,one_smul] using h6
lemma fixB2_le_B2 (k:Fin 5) (hF:mVQ (B2_V k)≠0):fixB2<= divHom 5 (mVQ (B2_V k)) hF:=by
  have hP0:(4:ℤ)<= divHom 5 (mVQ (B2_V k)) hF (Place.inf .P0):=by fin_cases k <;> exact p0_mkV5_ge hF (k:=4) (by decide) (by decide +kernel)
  have hBW3:(1:ℤ)<= divHom 5 (mVQ (B2_V k)) hF V_BW3 :=
    le_of_single_mem (bw3Data.mem_divHom_of_q3 _ hF (b2Q3 k) (toAffFunc_B2_V ℚ k) (by clear hF hP0;revert k;decide +kernel))
  simpa[fixB2,pInf] using add_single_le (single_le_of_val (divHom_nonneg 5 _ hF) hP0)
    (by simp[sNe (deg_ne1 (by rw[placeDeg_V_BW3];decide:placeDeg V_BW3≠1) (placeDeg_inf .P0))]) hBW3
private lemma fix_le_add2 {d:ℕ} {F1 F2:V d ℤ} {fix:DivQ}
    (h1:∀ h,fix<= divHom d (mVQ F1) h) (h2:∀ h,fix<= divHom d (mVQ F2) h) (h12:mVQ (F1+F2)≠0) :
    fix<= divHom d (mVQ (F1+F2)) h12:=by
  have hm:∀ (F:V d ℤ),(∀ h,fix<= divHom d (mVQ F) h)->mVQ F∈homSpace d fix:=fun F hF=>by
    by_cases h0:mVQ F=0
    · rw[h0];exact Submodule.zero_mem _
    · intro _;exact hF h0
  exact (by dsimp only[mVQ];rw[mapV_add];exact Submodule.add_mem _ (hm F1 h1) (hm F2 h2):mVQ (F1+F2)∈homSpace d fix) h12
private lemma fix_le_add3 {d:ℕ} {F1 F2 F3:V d ℤ} {fix:DivQ}
    (h1:∀ h,fix<= divHom d (mVQ F1) h) (h2:∀ h,fix<= divHom d (mVQ F2) h) (h3:∀ h,fix<= divHom d (mVQ F3) h)
    (h123:mVQ (F1+F2+F3)≠0):fix<= divHom d (mVQ (F1+F2+F3)) h123 :=
  fix_le_add2 (fun h=>fix_le_add2 h1 h2 h) h3 h123
private lemma P0_not_mem_res_of_approx {d:ℕ} (f:V d ℤ) (L:List ℤ) (fix:DivQ) (k:ℕ) (hk:k<= 5)
    (happ:∀ (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)],HOrd (Place.inf .P0) (evalV d (mKF (ZMod q) f) 1 (tP0 (ZMod q)) (zP0 (ZMod q))-ipEval L (tP0 (ZMod q))) 7)
    (hfix_le:∀ hQ:mVQ f≠0,fix<= divHom d (mVQ f) hQ)
    (vBW:Place ℚ) (hBW_fix:(k:ℤ)•pInf ℚ .P0+sg1 vBW<= fix)
    (pBad:ℕ) [Fact pBad.Prime]
    (hpBad_BW:∀ (_:Fact ((13:ZMod pBad)≠0)),pInf (ZMod pBad) .P0<= redDiv_ZMod pBad (sg1 vBW))
    (htake:L.take k=List.replicate k 0) (hck_val:L.getD k 0=(pBad:ℤ)\/L.getD k 0=-(pBad:ℤ))
    (hck1_ne:((L.getD (k+1) 0:ℤ):ZMod pBad)≠0)
    (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)] (hFq:mV (ZMod q) f≠0) :
    let hFQ:=mapV_rat_ne_zero_of_zmod q hFq
    ptPlace (P0_pt (ZMod q))∉(redDiv_ZMod q (divHom d (mVQ f) hFQ-fix)).support:=by
  intro hFQ;rw[ptPlace_P0 (ZMod q)];intro hmem;set R:=divHom d (mVQ f) hFQ-fix;have hR_nn:0<= R:=sub_nonneg.mpr (hfix_le hFQ)
  have hR_pos:0< redDiv_ZMod q R (Place.inf .P0):=by
    have h1:=redDiv_ZMod_nonneg q hR_nn (Place.inf .P0);simp only[Finsupp.zero_apply] at h1;have h2:=mSup.mp hmem;omega
  have hadd:divHom d (mV (ZMod q) f) hFq (Place.inf .P0)=redDiv_ZMod q fix (Place.inf .P0)+redDiv_ZMod q R (Place.inf .P0):=by
    have hsp:redDiv_ZMod q (divHom d (mVQ f) hFQ)=divHom d (mV (ZMod q) f) hFq :=
      specDiv_divHom_primitive (R:=ℤ) (K:=ℚ) (Int.castRingHom (ZMod q)) f hFq
    rw[←hsp,show divHom d (mVQ f) hFQ=fix+R by dsimp only[R];abel,map_add,Finsupp.add_apply]
  have hzero_k:∀ j< k,((L.getD j 0:ℤ):ZMod q)=0:=fun j hj=>by rw[list_getD_eq_zero_of_take_replicate htake hj,Int.cast_zero]
  by_cases hqp:q=pBad
  · subst hqp
    have hzero_k1:∀ j< k+1,((L.getD j 0:ℤ):ZMod q)=0:=fun j hj=>by
      by_cases hjk:j< k
      · exact hzero_k j hjk
      · have:j=k:=by omega
        subst this;rcases hck_val with h | h <;> (rw[h];simp)
    have hord_eq:=(divHom_P0_of_approx (F:=ZMod q) hFq (happ q) (by omega) hzero_k1).2 hck1_ne
    change divHom d (mV (ZMod q) f) hFq (Place.inf .P0)=_ at hord_eq;push_cast at hord_eq
    have h2:=redDiv_ZMod_mono q hBW_fix (Place.inf .P0);rw[map_add,map_zsmul,redDiv_ZMod_single_inf q .P0,Finsupp.add_apply,Finsupp.smul_apply] at h2;simp only[Finsupp.single_eq_same,smul_eq_mul,mul_one] at h2;have h3:(1:ℤ)<= redDiv_ZMod q (sg1 vBW) (Place.inf .P0):=by simpa[pInf] using hpBad_BW ‹_› (Place.inf .P0)
    omega
  · have hck_ne:((L.getD k 0:ℤ):ZMod q)≠0:=by
      rcases hck_val with h | h <;> rw[h]
      · intro h0;exact hqp ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp ((ZMod.natCast_eq_zero_iff pBad q).mp (by simpa using h0)))
      · intro h0;exact hqp ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp ((ZMod.natCast_eq_zero_iff pBad q).mp (by simpa using neg_eq_zero.mp (by simpa using h0))))
    have hord_eq:=(divHom_P0_of_approx (F:=ZMod q) hFq (happ q) (by omega) hzero_k).2 hck_ne
    change divHom d (mV (ZMod q) f) hFq (Place.inf .P0)=_ at hord_eq
    have hP0_fix:(k:ℤ)•pInf ℚ .P0<= fix:=(le_add_of_nonneg_right (single1_nn vBW)).trans hBW_fix
    have hfix_ge:(k:ℤ)<= redDiv_ZMod q fix (Place.inf .P0):=by
      have h1:=redDiv_ZMod_mono q hP0_fix (Place.inf .P0);rw[map_zsmul,redDiv_ZMod_single_inf q .P0,Finsupp.smul_apply,Finsupp.single_eq_same] at h1;simpa using h1
    omega
private def rHv2L:List ℤ:=[49,-210,322,-122,-246,350,-153,-12,28,-6]
private def rHw2L:List ℤ:=[0,0,16,-48,-55,366,-464,92,223,-154,28,0,-11,10,-2]
private def rA1z0L:List ℤ:=[0,0,384,-3360,13759,-35088,60413,-73789,66376,-44708,22577,-8545,2368,-423,35]
private def rA2_0L:List ℤ:=[21,-188,578,-902,792,-372,72]
private def rA2_1L:List ℤ:=[216,864,-3036,-992,9578,-11484,6947,-2578,480]
private def rA2_3L:List ℤ:=[0,0,448,-2208,3824,-2856,400,456,-78,-21]
private def rA2z0L:List ℤ:=[1120,784,-9088,-1453,17142,-1827,-12536,3481,2162,-529]
private def rHu3L:List ℤ:=[-9,72,-228,336,-136,-276,430,-192,-72,120,-56,12,-1]
private def rHv3L:List ℤ:=[8,-109,642,-2344,6311,-13211,21644,-28244,28905,-22221,12320,-4746,1203,-180,12]
private def rHw3L:List ℤ:=[-9,180,-1476,6138,-11662,-3315,60657,-104362,19629,148669,-183927,58124,24770,2936,-33438,22573,-5714,-7,395,-114,12]
private def rB1q2L:List ℤ:=[-4599,65412,-382014,1152477,-1699795,104682,4216005,-7674979,5867007,121408,-4728876,4938365,-2651254,732761,3738,-92234,37585,-5005,-1102,435,-33]
private def rB1q3L:List ℤ:=[-648,6480,-26532,49698,-11389,-138450,294762,-257413,-14030,293795,-312670,109399,37688,-27905,-17258,21867,-8587,1091,376,-178,22]
private def rB2_0L:List ℤ:=[64,-456,924,-894,357,-18,-36,9]
private def rB2_1L:List ℤ:=[540,-3537,-3726,17280,-33795,29835,-8568,-2958,3087,-1334,390,-54]
private def rB2_3L:List ℤ:=[5049,-6003,-84756,197086,-39255,-222531,208788,-59868,-7191,16875,-9396,1620]
private def rB2_4L:List ℤ:=[-2025,8235,-12528,11151,-10386,8451,459,-9252,9042,-4236,1416,-432,64]
private def rB2z0L:List ℤ:=[-36425,67770,7902,-124686,87234,28503,-43005,2436,4653,1552,-387,-633,145]
private def bez_a1_wv:List ℤ × List ℤ × ℤ:=([1255493210678231980042,-3622753418951479107988,3180883571582238671729,1317598688338566490544,-4451021474748239586419,2741832804927320804950,-93780924297245781880,-434744063719501323410,110352356663399374368],[78790825985541264,337674968509462560,-409027556600654465920,657812715725541877888,2330080566315123937494,-6112362590155179133500,3337355776128208257803,2298218407408738706708,-2490111379419523673373,470201621721568283848,-62895345014353339481,-88569263484917814250,157176060869100371622,-36784118887799791456],3860750473291521936)
private def bez_a1_z0v:List ℤ × List ℤ × ℤ:=([1128833355119503836825945804659949734843,-3757280860823179600584059986486304883710,3801195308657382635044127087986286460081,866602982852112902452132085873973407192,-4850991857662981441618184258874120865190,3384833947759007271539813251965533832899,-246865346684741431853434264588066704684,-519441704566951953322095731685042397372,142543058194799948374092250902284303166],[1032063615409139451870688984602185975,4423129780324883365160095648295082750,-8834193379513938586489427158292257850738,68963203633296368525841304254778948689910,-250776822108188893497052969858448498387295,567302936385543693172192998599834900747750,-845614229417893537550302092284601808825049,884694564620072745896369275145656272017979,-675311833609377748608587842256434476479625,377581991043617967537153797043464656885928,-155053990264089257230870190000745727928878,46845807708882175170093181044878415156180,-9199023406293284160124328626656051327243,831501172802999698848871463596658435135],50571117155047833141663760245507112775)
private def bez_a2_03:List ℤ × List ℤ × ℤ:=([3268083262826647765457265,29257126352924275233617420,-716433317259903692322964362,1795867916879986563261518686,-1780651339877428453388345700,458485605878010438979006268,291569340653942957130204948,-66228616448411254494844728,-15347354592701915071553832],[41643944845745399272919704,-210749258055482958016051120,420393087135334863143725696,-440876940099932089094040576,240241744673023806767844960,-52619501460692280245327424],68629748519359603074602565)
private def bez_a2_13:List ℤ × List ℤ × ℤ:=([17032633909404357752052372153122480,-68130535637617431008209488612489920,380415045367396894408993468662756472,-564346171085444603267905947554638720,329070818519021807622335894305289336,78616732377701336322504441864225352,-43227098308958862033840288920482608,-4371249520356912049431832917178044,496855112204767481583483665344479],[63406717724320002977637077649365496,-573048497467307396294125131818398460,-372827136538556817657284716060269116,1696652029031778862651297233328314682,-1459381315677046227871351477192793590,713880252168593386250536127573976261,-203091139752122153938152251496760502,11356688278966113864765340922159520],3679048924431341274443312385074455680)
private def bez_a2_0z0:List ℤ × List ℤ × ℤ:=([-50271307553543617825096422882247871,-165721454948011195963708880779542708,43657479002603816129366759313180758,326941783225684843674534712350765606,-5485849488828201127736143113319668,-229856964342663552058202197199025660,-11556732527440733289037951892697500,24503718545344858636818504933205296,-2458101033386337062837692320526360],[1136817143954273129487766316289960,-6126892774123317115534508747735296,10820761889139768698549675030782208,-9579261956025412539778888235430624,3696329625937852927667069782073568,-334561955394737747683012943436480],217537742604369930699273393717549909)
private def bez_b1_wu:List ℤ × List ℤ × ℤ:=([25113992089861846358953337021473755339,-155908034063099438182282542231305279376,356776726850367789919573131161979110840,-297994001099352849973900359706774440459,-154858623562199246464140125992942724873,492683130799076444634712648064600303379,-316594681485849040104787251449657329347,-31946044112540226081042553072568473158,143695799343168794465630886498015420862,-77218152519493015849304491635307995693,17805987521168607471712880313642113327,-1556098632711532243569348232321786629],[-25113999487138502263599607420487952951,457275879963228347252552423296876762548,-3299203750803030521068628472949071665480,11214647116728262676944467906713855397561,-12439698118090927663446962646202215528957,-31557302125018821074196103258346084515796,112710247166231600287901061476306168264346,-89165341962647830972700947943994022479016,-105132351423501574936206606647725622212146,226434199529825428482950329271234474122006,-107264845781401987774404010056198615941108,-30169548278806287997247193112608090814004,15035555652955738338988098231532189570872,35169098835325281794629880197827941865521,-30257414913156783927070202063505283825042,8735693107428840886075638214834746798670,-279815895110708172172836871059777599426,-521594391113915142256523393497140838713,166988891272677322353474116794051761054,-18673183592538386922832178787861439548],66575489903141816433591127778508)
private def bez_b1_uv:List ℤ × List ℤ × ℤ:=([-11011892069120944,135511602721294948,-711207797039202748,2352899040567347709,-5872423414149610264,11274891739729778134,-16827446237687565688,19873805004240002199,-17798976647388997636,11395658413618083202,-4990662265106724948,1417248905207639385,-234511055405477124,17077234764802596],[-12385231915349812,82808796836904124,-211367402021063425,218301988555036538,39296505576040850,-304219407927486283,248806994898769172,-11781546413896184,-96156677312095915,60543638755400830,-15273279259255778,1423102897066883],25173299290000)
private def bez_b2_01:List ℤ × List ℤ × ℤ:=([1699823488239006478294512879294429981985,598570463704284652106977645407899481402,-5839409562848621207547071977998523200192,13490576444404768122926233254441742734363,-12914762826640413931761649034807012645907,4034134665799668088928543225725365933468,1148235261321828969731511333359963609166,-1312737868817061477826223501612349254811,578018032364192371522241782572636831702,-172622179238348511114021469397078028414,24401185549421944113852393397961215566],[-152759348350154509097147444606559893976,363891084898918958686742207553244740708,-381602082086251428372777181589557726098,159645545198161106760555252487411784013,-10326044737548723808866223228162551390,-15666022818738892976379144741348648228,4066864258236990685642065566326869261],26298655138212979698389204187301176100000)
private def bez_b2_03:List ℤ × List ℤ × ℤ:=([-2096947693749505642942080650616276786044,-5754730765074723789833270382258240882102,18667228322966232275100107764044721864581,-6128284573931699351388173706660037336719,-18834042796904104223090954198219090498790,19061702648036416369737954295839923941017,-5736216869681949418733430097835238248106,-502887978242433529352267893588307013705,1494748465658619811379759524358850295761,-867993613851006295628476765192024876380,152456448969900644574506977200026468700],[32512033906974196254664742991319624656,-77784836569900208064073483866033490032,80682788546449659152274938262092845200,-33450827201985296273350622333751631656,2049975667057565527002448766215815564,3297622253917695196635356701288762404,-846980272055003580969483206666813715],29948606796344355741509125723731070581328)
private def wHom012_V7:V 7 ℤ:=fun m=>match m.1 with
  | (2,4,1)=>-80 | (2,3,2)=>259 | (2,2,3)=>-27 | (2,1,4)=>-161 | (2,0,5)=>-64
  | (1,6,0)=>80 | (1,5,1)=>-339 | (1,4,2)=>548 | (1,3,3)=>-695 | (1,2,4)=>206
  | (1,1,5)=>447 | (1,0,6)=>58 | (0,6,1)=>-102 | (0,5,2)=>236 | (0,4,3)=>-471
  | (0,3,4)=>638 | (0,2,5)=>-90 | (0,1,6)=>-321 | (0,0,7)=>6 | _=>0
private def wHom012Q3:Q3L:=([6,-321,-90,638,-471,236,-102],[58,447,206,-695,548,-339,80],[-64,-161,-27,259,-80])
private lemma evalV_wHom012_V7 {R:Type*} [CommRing R] (x y z:R) :
    evalV 7 (mV R wHom012_V7) x y z =
    -80*x^2*y^4*z+259*x^2*y^3*z^2-27*x^2*y^2*z^3-161*x^2*y*z^4-64*x^2*z^5+80*x*y^6-339*x*y^5*z+548*x*y^4*z^2-695*x*y^3*z^3+206*x*y^2*z^4+447*x*y*z^5+58*x*z^6-102*y^6*z+236*y^5*z^2-471*y^4*z^3+638*y^3*z^4-90*y^2*z^5-321*y*z^6+6*z^7:=by
  let S:Finset (ReducedMon 7) :=
    {⟨(2,4,1),by decide⟩,⟨(2,3,2),by decide⟩,⟨(2,2,3),by decide⟩,⟨(2,1,4),by decide⟩,⟨(2,0,5),by decide⟩,⟨(1,6,0),by decide⟩,⟨(1,5,1),by decide⟩,⟨(1,4,2),by decide⟩,⟨(1,3,3),by decide⟩,⟨(1,2,4),by decide⟩,⟨(1,1,5),by decide⟩,⟨(1,0,6),by decide⟩,⟨(0,6,1),by decide⟩,⟨(0,5,2),by decide⟩,⟨(0,4,3),by decide⟩,⟨(0,3,4),by decide⟩,⟨(0,2,5),by decide⟩,⟨(0,1,6),by decide⟩,⟨(0,0,7),by decide⟩}
  rw[evalV,←Finset.sum_subset (Finset.subset_univ S)]
  · simp only[S,Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,Finset.mem_singleton,Subtype.mk.injEq,Prod.mk.injEq,Nat.reduceEqDiff,and_false,false_and,or_self,not_false_eq_true,mapV,wHom012_V7,Int.coe_castRingHom,Int.cast_neg,Int.cast_ofNat,pow_zero,pow_one,mul_one];ring
  · intro m _ hm;have h0:wHom012_V7 m=0:=by revert m hm;decide
    simp[mapV,h0]
private lemma toAffFunc_wHom012_V7 (F:Type*) [Field F]:toAffFunc 7 (mV F wHom012_V7)=q3LToAff F wHom012Q3:=by
  have hY:algebraMap (Polynomial F) (QfAffRing F) Polynomial.X=affY F:=rfl;rw[toAffFunc_eq_evalV,show mapV 7 (algebraMap F (QfAffRing F)) (mV F wHom012_V7)=mV (QfAffRing F) wHom012_V7 by ext m;simp[mapV],evalV_wHom012_V7]
  simp only[wHom012Q3,q3LToAff,ipToPoly,map_add,map_mul,map_zero,algMap_C_int,hY];push_cast;ring
private lemma bez_implies_dvd {p1 p2:List ℤ} {b:List ℤ × List ℤ × ℤ}
    (hbez:ipEq0 (ipAddR (ipMulR b.1 p1) (ipMulR b.2.1 p2)) [b.2.2])
    {q:ℕ} {y:ZMod q} (h1:ipEval p1 y=0) (h2:ipEval p2 y=0):(q:ℤ) ∣ b.2.2:=by
  have hev:=congrArg (fun l=>ipEval l y) hbez
  rw[ipEval_trimR,ipEval_subR,ipEval_addR,ipEval_mulR,ipEval_mulR,h1,h2] at hev;simp only[mul_zero,add_zero,ipEval,zero_sub,neg_eq_zero] at hev;exact (ZMod.intCast_zmod_eq_zero_iff_dvd b.2.2 q).mp hev
private lemma zmod_ne_zero_of_coprime {q:ℕ} [Fact q.Prime] {a b:ℤ}
    (hg:Int.gcd a b=1) (ha:(a:ZMod q)=0):(b:ZMod q)≠0:=fun hb =>
  (Fact.out:q.Prime).not_dvd_one (by
    rw[←hg];exact Nat.dvd_gcd (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp ha))
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp hb)))
private lemma qfPoint_cases {F:Type*} [Field F] (P:QfPoint F) :
    P=P0_pt F\/(P=P1_pt F\/P=P2_pt F)\/∃ a b:F,∃ hQ:qfPoly a b 1=0,P=mkAffPt a b hQ:=by
  induction P using Quotient.inductionOn with
  | h t =>
    by_cases hz:t.z=0
    · have h0:t.x*t.y^2*(t.y-t.x)=0:=by have hQ:=t.hQ;rw[hz] at hQ;simp only[qfPoly] at hQ;linear_combination hQ
      rcases mul_eq_zero.mp h0 with hxy | hyx
      · rcases mul_eq_zero.mp hxy with hx0 | hy2
        · have hyne:t.y≠0:=by rcases t.hne with h | h | h <;> first | exact h | exact absurd hx0 h | exact absurd hz h
          right;left;left;exact mkPt_eq_iff.mpr ⟨t.y,hyne,by simp[hx0],by simp,by simp[hz]⟩
        · have hy0:=eq_zero_of_pow_eq_zero hy2
          have hxne:t.x≠0:=by rcases t.hne with h | h | h <;> first | exact h | exact absurd hy0 h | exact absurd hz h
          left;exact mkPt_eq_iff.mpr ⟨t.x,hxne,by simp,by simp[hy0],by simp[hz]⟩
      · have hxy:=sub_eq_zero.mp hyx
        have hxne:t.x≠0:=by rcases t.hne with h | h | h <;> first | exact h | exact (hxy▸h) | exact absurd hz h
        right;left;right;exact mkPt_eq_iff.mpr ⟨t.x,hxne,by simp,by simp[hxy],by simp[hz]⟩
    · have hQ1:qfPoly (t.x/t.z) (t.y/t.z) 1=0:=by
        have h:=qfPoly_homog t.z⁻¹ t.x t.y t.z;rw[t.hQ,mul_zero,inv_mul_cancel₀ hz,←div_eq_inv_mul,←div_eq_inv_mul] at h;exact h
      right;right;exact ⟨t.x/t.z,t.y/t.z,hQ1,mkPt_eq_iff.mpr ⟨t.z,hz,by field_simp[hz],by field_simp[hz],by ring⟩⟩
private lemma lincomb_toAff {d:ℕ} {ι:Type*} [Fintype ι] (F:ι->V d ℤ) (qF:ι->Q3L)
    (haff:∀ (K:Type) [Field K] (i:ι),toAffFunc d (mV K (F i))=q3LToAff K (qF i)) (K:Type) [Field K] (i j:ι) :
    toAffFunc d (mV K (F i+F j))=q3LToAff K (q3LAdd (qF i) (qF j)):=by rw[mV_add,map_add,haff K i,haff K j,q3LToAff_add]
private lemma lincomb3_toAff {d:ℕ} {ι:Type*} [Fintype ι] (F:ι->V d ℤ) (qF:ι->Q3L)
    (haff:∀ (K:Type) [Field K] (i:ι),toAffFunc d (mV K (F i))=q3LToAff K (qF i)) (K:Type) [Field K] (i j k:ι) :
    toAffFunc d (mV K (F i+F j+F k))=q3LToAff K (q3LAdd (q3LAdd (qF i) (qF j)) (qF k)):=by
  rw[mV_add,mV_add,map_add,map_add,haff K i,haff K j,haff K k,q3LToAff_add,q3LToAff_add]
private lemma norm_certs_A :
    ipEq0 (q3LNorm (phi2Q3 6)) (ipMulR fixA1L rHv2L)/\ipEq0 (q3LNorm (phi2Q3 9)) (ipMulR fixA1L rHw2L)/\ipEq0 (q3LNorm (q3LAdd (q3LAdd (phi2Q3 9) (phi2Q3 0)) (phi2Q3 2))) (ipMulR fixA1L rA1z0L)/\ipEq0 (q3LNorm (a2Q3 0)) (ipMulR d4BW2L rA2_0L)/\ipEq0 (q3LNorm (a2Q3 1)) (ipMulR d4BW2L rA2_1L)/\ipEq0 (q3LNorm (a2Q3 3)) (ipMulR d4BW2L rA2_3L)/\ipEq0 (q3LNorm (q3LAdd (a2Q3 3) (a2Q3 2))) (ipMulR d4BW2L rA2z0L):=by decide +kernel
private lemma norm_certs_B1 :
    ipEq0 (q3LNorm (phi3Q3 0)) (ipMulR fixB1L rHu3L)/\ipEq0 (q3LNorm (phi3Q3 10)) (ipMulR fixB1L rHv3L)/\ipEq0 (q3LNorm (phi3Q3 14)) (ipMulR fixB1L rHw3L)/\ipEq0 (q3LNorm (q3LAdd (phi3Q3 14) (phi3Q3 5))) (ipMulR fixB1L rB1q2L)/\ipEq0 (q3LNorm (q3LAdd (phi3Q3 14) (phi3Q3 0))) (ipMulR fixB1L rB1q3L):=by decide +kernel
private lemma norm_certs_B2 :
    ipEq0 (q3LNorm (b2Q3 0)) (ipMulR d4BW3L rB2_0L)/\ipEq0 (q3LNorm (b2Q3 1)) (ipMulR d4BW3L rB2_1L)/\ipEq0 (q3LNorm (b2Q3 3)) (ipMulR d4BW3L rB2_3L)/\ipEq0 (q3LNorm (b2Q3 4)) (ipMulR d4BW3L rB2_4L)/\ipEq0 (q3LNorm (q3LAdd (q3LAdd (b2Q3 4) (b2Q3 0)) (b2Q3 1))) (ipMulR d4BW3L rB2z0L):=by decide +kernel
private lemma bez_certs_all :
    ipEq0 (ipAddR (ipMulR bez_a1_wv.1 rHw2L) (ipMulR bez_a1_wv.2.1 rHv2L)) [bez_a1_wv.2.2]/\ipEq0 (ipAddR (ipMulR bez_a1_z0v.1 rA1z0L) (ipMulR bez_a1_z0v.2.1 rHv2L)) [bez_a1_z0v.2.2]/\ipEq0 (ipAddR (ipMulR bez_a2_03.1 rA2_0L) (ipMulR bez_a2_03.2.1 rA2_3L)) [bez_a2_03.2.2]/\ipEq0 (ipAddR (ipMulR bez_a2_13.1 rA2_1L) (ipMulR bez_a2_13.2.1 rA2_3L)) [bez_a2_13.2.2]/\ipEq0 (ipAddR (ipMulR bez_a2_0z0.1 rA2_0L) (ipMulR bez_a2_0z0.2.1 rA2z0L)) [bez_a2_0z0.2.2] ∧
    ipEq0 (ipAddR (ipMulR bez_b1_wu.1 rHw3L) (ipMulR bez_b1_wu.2.1 rHu3L)) [bez_b1_wu.2.2]/\ipEq0 (ipAddR (ipMulR bez_b1_uv.1 rHu3L) (ipMulR bez_b1_uv.2.1 rHv3L)) [bez_b1_uv.2.2]/\ipEq0 (ipAddR (ipMulR bez_b2_01.1 rB2_0L) (ipMulR bez_b2_01.2.1 rB2_1L)) [bez_b2_01.2.2]/\ipEq0 (ipAddR (ipMulR bez_b2_03.1 rB2_0L) (ipMulR bez_b2_03.2.1 rB2_3L)) [bez_b2_03.2.2]:=by decide +kernel
private lemma ipToPoly_ne_zero_of_getD' (cs:List ℤ) (k:ℕ) (hk:cs.getD k 0≠0):ipToPoly ℚ cs≠0 :=
  fun h0=>hk (Int.cast_injective (α:=ℚ) (by have:=congrArg (fun p=>p.coeff k) h0;rwa[ipToPoly_coeff',Polynomial.coeff_zero] at this))
private lemma res_ok {d:ℕ} (f:V d ℤ) (qf:Q3L) {fix:DivQ} {fixL rL:List ℤ}
    (haff:toAffFunc d (mV ℚ f)=q3LToAff ℚ qf) (hQ:mVQ f≠0) (hfn:0<= fix) (hle:fix<= divHom d (mVQ f) hQ)
    (hrel:Ideal.relNorm (Polynomial ℚ) (affIdealOf fix)=Ideal.span {ipToPoly ℚ fixL})
    (hfix_ne:ipToPoly ℚ fixL≠0) (hnm:ipEq0 (q3LNorm qf) (ipMulR fixL rL)) (hr_ne:ipToPoly ℚ rL≠0) :
    (∀ (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)] (a b:ZMod q) (hQ':qfPoly a b 1=0),ptPlace (mkAffPt a b hQ')∈(redDiv_ZMod q (divHom d (mVQ f) hQ-fix)).support->ipEval rL b=0)/\(∀ (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)],degDiv (divHom d (mVQ f) hQ-fix)=((rL.length-1:ℕ):ℤ)->(rL.getD (rL.length-1) 0:ZMod q)≠0->Place.inf .P1∉(redDiv_ZMod q (divHom d (mVQ f) hQ-fix)).support ∧
      Place.inf .P2∉(redDiv_ZMod q (divHom d (mVQ f) hQ-fix)).support) :=
  residual_spec_of_q3Norm f qf haff hQ hfn (sub_nonneg.mpr hle) (by abel) hrel hfix_ne hnm hr_ne
private noncomputable abbrev resSup {d:ℕ} (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)]
    (f:V d ℤ) (hQ:mVQ f≠0) (fix:DivQ):Finset (Place (ZMod q)) :=
  (redDiv_ZMod q (divHom d (mVQ f) hQ-fix)).support
private lemma mk1 {d:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι] (F:ι->V d ℤ) (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)] (fix:DivQ) (Pbar:QfPoint (ZMod q))
    (i0:ι) (hq:mV (ZMod q) (F i0)≠0) (hQ:mVQ (F i0)≠0) (hle:fix<= divHom d (mVQ (F i0)) hQ) (hns:ptPlace Pbar∉resSup q (F i0) hQ fix) :
    ∃ c:ι->ℤ,let G:=∑ i:ι,c i•F i
      ∃ (_:mV (ZMod q) G≠0) (hGQ:mVQ G≠0),fix<= divHom d (mVQ G) hGQ/\ptPlace Pbar∉resSup q G hGQ fix :=
  ⟨fun i=>if i=i0 then 1 else 0,by simp only[ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte];exact ⟨hq,hQ,hle,hns⟩⟩
private lemma mk2 {d:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι] (F:ι->V d ℤ) (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)] (fix:DivQ) (Pbar:QfPoint (ZMod q))
    (i0 i1:ι) (hq:mV (ZMod q) (F i0+F i1)≠0) (hQ:mVQ (F i0+F i1)≠0) (hle:fix<= divHom d (mVQ (F i0+F i1)) hQ) (hns:ptPlace Pbar∉resSup q (F i0+F i1) hQ fix) :
    ∃ c:ι->ℤ,let G:=∑ i:ι,c i•F i
      ∃ (_:mV (ZMod q) G≠0) (hGQ:mVQ G≠0),fix<= divHom d (mVQ G) hGQ/\ptPlace Pbar∉resSup q G hGQ fix :=
  ⟨fun i=>(if i=i0 then 1 else 0)+(if i=i1 then 1 else 0),by
    simp only[add_smul,Finset.sum_add_distrib,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte];exact ⟨hq,hQ,hle,hns⟩⟩
private lemma mk3 {d:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι] (F:ι->V d ℤ) (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)] (fix:DivQ) (Pbar:QfPoint (ZMod q))
    (i0 i1 i2:ι) (hq:mV (ZMod q) (F i0+F i1+F i2)≠0) (hQ:mVQ (F i0+F i1+F i2)≠0) (hle:fix<= divHom d (mVQ (F i0+F i1+F i2)) hQ)
    (hns:ptPlace Pbar∉resSup q (F i0+F i1+F i2) hQ fix) :
    ∃ c:ι->ℤ,let G:=∑ i:ι,c i•F i
      ∃ (_:mV (ZMod q) G≠0) (hGQ:mVQ G≠0),fix<= divHom d (mVQ G) hGQ/\ptPlace Pbar∉resSup q G hGQ fix :=
  ⟨fun i=>(if i=i0 then 1 else 0)+(if i=i1 then 1 else 0)+(if i=i2 then 1 else 0),by
    simp only[add_smul,Finset.sum_add_distrib,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte];exact ⟨hq,hQ,hle,hns⟩⟩
private lemma p12_ok {d:ℕ} {f:V d ℤ} {fix:DivQ} {rL:List ℤ}
    {q:ℕ} [Fact q.Prime] [Fact ((13:ZMod q)≠0)] {hQ:mVQ f≠0} {Pbar:QfPoint (ZMod q)}
    (h12:Pbar=P1_pt (ZMod q)\/Pbar=P2_pt (ZMod q))
    (hs:degDiv (divHom d (mVQ f) hQ-fix)=((rL.length-1:ℕ):ℤ)->(rL.getD (rL.length-1) 0:ZMod q)≠0->Place.inf .P1∉resSup q f hQ fix/\Place.inf .P2∉resSup q f hQ fix)
    (hdeg:4*(d:ℤ)-degDiv fix=((rL.length-1:ℕ):ℤ))
    (hlc:(rL.getD (rL.length-1) 0:ZMod q)≠0):ptPlace Pbar∉resSup q f hQ fix:=by
  have h:=hs (by rw[map_sub,degDiv_divHom];exact hdeg) hlc
  rcases h12 with rfl | rfl
  · rw[ptPlace_P1 (ZMod q)];exact h.1
  · rw[ptPlace_P2 (ZMod q)];exact h.2
private lemma eq_prime_of_dvd_pow {q p k:ℕ} [Fact q.Prime] (hp:p.Prime) (h:q ∣ p^k):q=p :=
  (Nat.prime_dvd_prime_iff_eq Fact.out hp).mp ((Fact.out:q.Prime).dvd_of_dvd_pow h)
private lemma g1 {d:ℕ} (f:V d ℤ) (qf:Q3L) (haff:∀ (K:Type) [Field K],toAffFunc d (mV K f)=q3LToAff K qf)
    (s1:Fin 3) (i1:ℕ) (s2:Fin 3) (i2:ℕ) (hg:Int.gcd (q3LGet qf s1 i1) (q3LGet qf s2 i2)=1) (q:ℕ) [Fact q.Prime]:mV (ZMod q) f≠0 :=
  mapV_ne_zero_of_q3L_gcd1 f qf haff s1 i1 s2 i2 hg q
private abbrev rQ:=@mapV_rat_ne_zero_of_zmod
private abbrev ipNe:=@ipToPoly_ne_zero_of_getD'
private lemma wHom012_ne7:mV (ZMod 7) wHom012_V7≠0:=fun h0 =>
  (by decide:(6:ZMod 7)≠0) (by simpa[mapV,wHom012_V7] using congrFun h0 ⟨(0,0,7),by decide⟩)
private lemma mod7_b_eq_zero:∀ b:ZMod 7,ipEval rHw2L b=0->ipEval rHv2L b=0->ipEval rA1z0L b=0->b=0:=by decide
private lemma mod7_a_eq_five:∀ a:ZMod 7,qfPoly a 0 1=0->a≠1->a≠4->a=5:=by decide
private lemma mod7_phi2_ne:evalPhi2Pt (1:ZMod 7) 0 1 9≠0/\evalPhi2Pt (4:ZMod 7) 0 1 6≠0/\ipEval [1,-1] (0:ZMod 7)≠0:=by decide
private lemma mod7_wHom_ne:evalV 7 (mV (ZMod 7) wHom012_V7) 5 0 1≠0:=by rw[evalV_wHom012_V7];decide
private lemma mod3_A2_no_root:∀ y:ZMod 3,ipEval rA2_0L y≠0\/ipEval rA2_1L y≠0\/ipEval rA2_3L y≠0\/ipEval rA2z0L y≠0:=by decide
private lemma mod2_B1_no_root:∀ y:ZMod 2,ipEval rHw3L y≠0:=by decide
private lemma mod2_B2_no_root:∀ y:ZMod 2,ipEval rB2_4L y≠0:=by decide
theorem exists_good_Phi2 (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)] (Pbar:QfPoint (ZMod q)) :
    ∃ c:Fin 10->ℤ,let F:V 7 ℤ:=∑ m:Fin 10,c m•Phi2_V m
      ∃ (_:mapV 7 (Int.castRingHom (ZMod q)) F≠0) (hFQ:mapV 7 (algebraMap ℤ ℚ) F≠0),fixA1<= divHom 7 (mapV 7 (algebraMap ℤ ℚ) F) hFQ/\ptPlace Pbar∉(redDiv_ZMod q (divHom 7 (mapV 7 (algebraMap ℤ ℚ) F) hFQ-fixA1)).support:=by
  let gA m s1 i1 s2 i2 hg:=g1 (Phi2_V m) (phi2Q3 m) (fun K _=>toAffFunc_Phi2_V K m) s1 i1 s2 i2 hg q
  have hq9:=gA 9 0 0 0 3 (by decide +kernel)
  have hq6:=gA 6 0 0 0 1 (by decide +kernel)
  have hq8:=gA 8 0 0 0 1 (by decide +kernel)
  have hqz:=g1 _ (q3LAdd (q3LAdd (phi2Q3 9) (phi2Q3 0)) (phi2Q3 2))
    (fun K _=>lincomb3_toAff Phi2_V phi2Q3 (fun K _ m=>toAffFunc_Phi2_V K m) K 9 0 2) 0 0 0 2 (by decide +kernel) q
  have hQ9:=rQ q hq9;have hQ6:=rQ q hq6;have hQ8:=rQ q hq8;have hQz:=rQ q hqz;have hl9:=fixA1_le_Phi2 9 hQ9;have hl6:=fixA1_le_Phi2 6 hQ6;have hl8:=fixA1_le_Phi2 8 hQ8;have hlz:=fix_le_add3 (fixA1_le_Phi2 9) (fixA1_le_Phi2 0) (fixA1_le_Phi2 2) hQz;have hfne:=ipNe fixA1L 0 (by decide +kernel)
  let rA1 {f:V 7 ℤ} {qf rL} ha hQ hl hn hr:=res_ok (d:=7) f qf ha hQ fixA1_nonneg hl fixA1_relNorm hfne (rL:=rL) hn hr;have hs9:=rA1 (toAffFunc_Phi2_V ℚ 9) hQ9 hl9 norm_certs_A.2.1 (ipNe rHw2L 14 (by decide))
  have hs6:=rA1 (toAffFunc_Phi2_V ℚ 6) hQ6 hl6 norm_certs_A.1 (ipNe rHv2L 9 (by decide))
  have hsz:=rA1 (lincomb3_toAff Phi2_V phi2Q3 (fun K _ m=>toAffFunc_Phi2_V K m) ℚ 9 0 2) hQz hlz norm_certs_A.2.2.1 (ipNe rA1z0L 14 (by decide))
  rcases qfPoint_cases Pbar with rfl | h12 | ⟨a,b,hQ,rfl⟩
  · refine mk1 Phi2_V q fixA1 _ 9 hq9 hQ9 hl9 (P0_not_mem_res_of_approx (Phi2_V 9) (phi2P0Ip 9) fixA1 2 (by decide)
      (fun p _ _=>phi2P0Ip_approx (ZMod p) 9) (fixA1_le_Phi2 9) V_BW2
      (by rw[show fixA1=((2:ℤ)•pInf ℚ .P0+sg1 V_BW2)+(pPt (P5_pt ℚ)+sg1 V_S7) by simp[fixA1];abel]
          exact le_add_of_nonneg_right (add_nonneg (single1_nn _) (single1_nn _)))
      97 (fun h=>by rw[Subsingleton.elim h fact13_97];exact P0_le_redDiv_97_V_BW2) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) q hq9)
  · by_cases h2:((-2:ℤ):ZMod q)≠0
    · exact mk1 Phi2_V q fixA1 _ 9 hq9 hQ9 hl9 (p12_ok h12 (hs9.2 q) (by rw[degDiv_fixA1];decide) (by simpa[rHw2L] using h2))
    · exact mk3 Phi2_V q fixA1 _ 9 0 2 hqz hQz hlz (p12_ok h12 (hsz.2 q) (by rw[degDiv_fixA1];decide)
        (by simpa[rA1z0L] using zmod_ne_zero_of_coprime (a:=-2) (b:=35) (by decide) (not_not.mp h2)))
  · set Pa:=ptPlace (mkAffPt a b hQ)
    by_cases hm1:Pa∉resSup q (Phi2_V 9) hQ9 fixA1
    · exact mk1 Phi2_V q fixA1 _ 9 hq9 hQ9 hl9 hm1
    by_cases hm2:Pa∉resSup q (Phi2_V 6) hQ6 fixA1
    · exact mk1 Phi2_V q fixA1 _ 6 hq6 hQ6 hl6 hm2
    by_cases hm3:Pa∉resSup q (Phi2_V 9+Phi2_V 0+Phi2_V 2) hQz fixA1
    · exact mk3 Phi2_V q fixA1 _ 9 0 2 hqz hQz hlz hm3
    push Not at hm1 hm2 hm3;have hr1:=hs9.1 q a b hQ hm1;have hr2:=hs6.1 q a b hQ hm2;have hr3:=hsz.1 q a b hQ hm3
    have hq7:q=7:=eq_prime_of_dvd_pow (k:=3) factPrime7_res.out (by
      rw[show (7:ℕ)^3=Int.gcd bez_a1_wv.2.2 bez_a1_z0v.2.2 by decide]
      exact Nat.dvd_gcd (Int.natCast_dvd.mp (bez_implies_dvd bez_certs_all.1 hr1 hr2)) (Int.natCast_dvd.mp (bez_implies_dvd bez_certs_all.2.1 hr3 hr2)))
    subst hq7
    have hle_div:∀ (F:V 7 ℤ) (hFq:mV (ZMod 7) F≠0) (hFQ:mVQ F≠0),fixA1<= divHom 7 (mVQ F) hFQ->Pa∈resSup 7 F hFQ fixA1->evalV 7 (mV (ZMod 7) F) a b 1=0:=fun F hFq hFQ hfix hmem=>by
      have hred:=redDiv_ZMod_mono 7 (sub_le_self (divHom 7 (mVQ F) hFQ) fixA1_nonneg)
      have hsp:redDiv_ZMod 7 (divHom 7 (mVQ F) hFQ)=divHom 7 (mV (ZMod 7) F) hFq :=
        specDiv_divHom_primitive (R:=ℤ) (K:=ℚ) (Int.castRingHom (ZMod 7)) F hFq
      rw[hsp] at hred
      have hpos:0< divHom 7 (mV (ZMod 7) F) hFq Pa:=by
        have h1:=redDiv_ZMod_nonneg 7 (sub_nonneg.mpr hfix) Pa;simp only[Finsupp.zero_apply] at h1;have h2:=mSup.mp hmem;have h3:=hred Pa;omega
      exact (divHom_ptPlace_pos_iff 7 _ hFq a b 1 (Or.inr (Or.inr one_ne_zero)) hQ).mp hpos
    have hb0:b=0:=mod7_b_eq_zero b hr1 hr2 hr3;subst hb0;have ha_ne1:a≠1:=fun h1=>by subst h1;have hev:=hle_div (Phi2_V 9) hq9 hQ9 hl9 hm1;rw[evalV_Phi2_eq_evalPhi2Pt _ _ _ hQ] at hev;exact mod7_phi2_ne.1 hev
    have ha_ne4:a≠4:=fun h4=>by subst h4;have hev:=hle_div (Phi2_V 6) hq6 hQ6 hl6 hm2;rw[evalV_Phi2_eq_evalPhi2Pt _ _ _ hQ] at hev;exact mod7_phi2_ne.2.1 hev
    have ha5:a=5:=mod7_a_eq_five a hQ ha_ne1 ha_ne4;subst ha5;refine mk1 Phi2_V 7 fixA1 _ 8 hq8 hQ8 hl8 fun hm8=>?_
    have hq3_id:q3LMul ([-1],[1],[]) (phi2Q3 8)=q3LMul wHom012Q3 (v4ToQ3 f4PrimVec):=by decide +kernel
    have hZ_ne:linFormV1 (0:ℚ) 0 1≠0:=fun h0=>by have:=congrFun h0 ⟨(0,0,1),by decide⟩;norm_num [linFormV1,monToV,redMonCoeff] at this
    have hXZ_ne:linFormV1 (1:ℚ) 0 (-1)≠0:=fun h0=>by have:=congrFun h0 ⟨(1,0,0),by decide⟩;norm_num [linFormV1,monToV,redMonCoeff] at this
    have hw_neQ:=rQ 7 wHom012_ne7;let Z3:V 3 ℚ:=mulV 2 1 (mulV 1 1 (linFormV1 0 0 1) (linFormV1 0 0 1)) (linFormV1 0 0 1);let lhs11:V 11 ℚ:=mulV 4 7 (mulV 3 1 Z3 (linFormV1 1 0 (-1))) (mVQ (Phi2_V 8));let rhs11:V 11 ℚ:=mulV 7 4 (mVQ wHom012_V7) (mVQ F4_V4_prim)
    have haffZ:toAffFunc 1 (linFormV1 (0:ℚ) 0 1)=1:=by
      rw[toAffFunc_eq_evalV,mapV_linFormV1,map_zero,map_one,evalV_linFormV1 _ _ _ _ _ _ (qfPoly_affX_affY ℚ)];ring
    have haffXZ:toAffFunc 1 (linFormV1 (1:ℚ) 0 (-1))=q3LToAff ℚ ([-1],[1],[]):=by
      rw[toAffFunc_eq_evalV,mapV_linFormV1,map_zero,map_one,map_neg,map_one,evalV_linFormV1 _ _ _ _ _ _ (qfPoly_affX_affY ℚ)];simp[q3LToAff,ipToPoly];ring
    have hmq:∀ {d} (f:V d ℤ),mVQ f=mV ℚ f:=fun f=>by ext m;simp[mVQ,mV,mapV]
    have heq11:lhs11=rhs11:=toAffFunc_injective 11 (by
      dsimp only[lhs11,rhs11,Z3];rw[toAffFunc_mulV 4 7,toAffFunc_mulV 3 1,toAffFunc_mulV 2 1,toAffFunc_mulV 1 1,toAffFunc_mulV 7 4,haffZ,haffXZ,one_mul,one_mul,one_mul,hmq,hmq,hmq,toAffFunc_Phi2_V ℚ 8,toAffFunc_wHom012_V7 ℚ,F4_V4_prim,toAffFunc_mkV4R ℚ f4PrimVec,←q3LToAff_mul,←q3LToAff_mul,hq3_id])
    have hlhs_ne:lhs11≠0:=by rw[heq11];exact mulV_ne_zero hw_neQ (mapV_F4_V4_prim_ne_zero ℚ)
    have hZ3_ne:Z3≠0:=mulV_ne_zero (mulV_ne_zero hZ_ne hZ_ne) hZ_ne;set fixF4:DivQ:=pPt (P5_pt ℚ)+sg1 V_S7
    have hF4_le:fixF4<= divHom 4 (mVQ F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ):=by
      have hP5:(1:ℤ)<= divHom 4 (mVQ F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ) (ptPlace (P5_pt ℚ)) :=
        val_ge_one_of_evalV_zero (mapV_F4_V4_prim_ne_zero ℚ) (x:=1) (y:=-1) (z:=1) (Or.inl one_ne_zero)
          (by unfold qfPoly;norm_num) (by have:=evalV_F4_V4_prim (R:=ℚ) 1 (-1) 1;norm_num at this;exact this)
      have hS7:(1:ℤ)<= divHom 4 (mVQ F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ) V_S7 :=
        le_of_single_mem (s7Data.mem_divHom_of_q3 _ (mapV_F4_V4_prim_ne_zero ℚ) (v4ToQ3 f4PrimVec) (toAffFunc_mkV4R ℚ f4PrimVec) (by decide +kernel))
      simpa[fixF4,pPt] using add_single_le (single_le_of_val (divHom_nonneg 4 _ _) hP5)
        (by simp[sNe (deg_ne1 (by rw[placeDeg_V_S7];decide:placeDeg V_S7≠1) (placeDeg_ptPlace _))]) hS7
    have hF4_rel:Ideal.relNorm (Polynomial ℚ) (affIdealOf fixF4)=Ideal.span {ipToPoly ℚ (ipMulR [1,1] s7L)}:=by
      have hP5r:Ideal.relNorm (Polynomial ℚ) (affIdealOf (pPt (P5_pt ℚ)))=Ideal.span {ipToPoly ℚ [1,1]}:=by
        rw[show P5_pt ℚ=mkAffPt 1 (-1) (by unfold qfPoly;norm_num) from rfl,relNorm_single_affPt];congr 1;simp[ipToPoly];ring
      dsimp only[fixF4];rw[affIdealOf_add (single1_nn _) (single1_nn _),map_mul,hP5r,V_S7,s7Data.relNorm_eq,Ideal.span_singleton_mul_span_singleton,ipToPoly_mulR]
    have hspF4:=res_ok F4_V4_prim (v4ToQ3 f4PrimVec) (toAffFunc_mkV4R ℚ f4PrimVec) (mapV_F4_V4_prim_ne_zero ℚ)
      (add_nonneg (single1_nn _) (single1_nn _)) hF4_le hF4_rel (ipNe (ipMulR [1,1] s7L) 0 (by decide +kernel))
      (by decide +kernel) (ipNe [1,-1] 0 (by decide))
    have hF4_ns:Pa∉resSup 7 F4_V4_prim (mapV_F4_V4_prim_ne_zero ℚ) fixF4 :=
      fun h0=>mod7_phi2_ne.2.2 (hspF4.1 7 5 0 hQ h0)
    have hle_R8:divHom 7 (mVQ (Phi2_V 8)) hQ8-fixA1 ≤
        divHom 7 (mVQ wHom012_V7) hw_neQ+(divHom 4 (mVQ F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ)-fixF4):=by
      have hdivL:divHom 11 lhs11 hlhs_ne=divHom 3 Z3 hZ3_ne+divHom 1 (linFormV1 1 0 (-1)) hXZ_ne+divHom 7 (mVQ (Phi2_V 8)) hQ8:=by
        simpa only[lhs11,divHom_mulV 3 1 _ _ hZ3_ne hXZ_ne (mulV_ne_zero hZ3_ne hXZ_ne)] using divHom_mulV 4 7 _ _ (mulV_ne_zero hZ3_ne hXZ_ne) hQ8 hlhs_ne
      have hdivR:divHom 11 lhs11 hlhs_ne=divHom 7 (mVQ wHom012_V7) hw_neQ+divHom 4 (mVQ F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ):=by
        have hcg:∀ {a b:V 11 ℚ} (ha:a≠0) (hb:b≠0),a=b->divHom 11 a ha=divHom 11 b hb:=by rintro _ _ _ _ rfl;rfl
        have hrne:rhs11≠0:=mulV_ne_zero hw_neQ (mapV_F4_V4_prim_ne_zero ℚ);exact (hcg hlhs_ne hrne heq11).trans (divHom_mulV 7 4 (mVQ wHom012_V7) (mVQ F4_V4_prim) hw_neQ (mapV_F4_V4_prim_ne_zero ℚ) hrne)
      have heq:=hdivL.symm.trans hdivR;intro v;have hv:=congrArg (fun D:DivQ=>D v) heq
      have hZ0:=divHom_nonneg 3 Z3 hZ3_ne v;have hXZ0:=divHom_nonneg 1 _ hXZ_ne v;have hP0:=single1_nn (Place.inf .P0) v;have hBW:=single1_nn V_BW2 v;simp only[fixA1,fixF4,Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.zero_apply] at hv hZ0 hXZ0 hP0 hBW ⊢;linarith
    have hred_le:=redDiv_ZMod_mono 7 hle_R8
    rw[map_add,show redDiv_ZMod 7 (divHom 7 (mVQ wHom012_V7) hw_neQ)=divHom 7 (mV (ZMod 7) wHom012_V7) wHom012_ne7 from
      specDiv_divHom_primitive (R:=ℤ) (K:=ℚ) (Int.castRingHom (ZMod 7)) wHom012_V7 wHom012_ne7] at hred_le
    have hpos:0< divHom 7 (mV (ZMod 7) wHom012_V7) wHom012_ne7 Pa:=by
      have h1:=redDiv_ZMod_nonneg 7 (sub_nonneg.mpr hl8) Pa;simp only[Finsupp.zero_apply] at h1;have h2:(redDiv_ZMod 7 (divHom 7 (mVQ (Phi2_V 8)) hQ8-fixA1)) Pa≠0:=mSup.mp hm8;have h3:=hred_le Pa;rw[Finsupp.add_apply,Finsupp.notMem_support_iff.mp hF4_ns,add_zero] at h3;omega
    exact mod7_wHom_ne ((divHom_ptPlace_pos_iff 7 _ wHom012_ne7 5 0 1 (Or.inr (Or.inr one_ne_zero)) hQ).mp hpos)
theorem exists_good_A2 (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)] (Pbar:QfPoint (ZMod q)) :
    ∃ c:Fin 4->ℤ,let F:V 4 ℤ:=∑ k:Fin 4,c k•A2_V k
      ∃ (_:mapV 4 (Int.castRingHom (ZMod q)) F≠0) (hFQ:mapV 4 (algebraMap ℤ ℚ) F≠0),fixA2<= divHom 4 (mapV 4 (algebraMap ℤ ℚ) F) hFQ/\ptPlace Pbar∉(redDiv_ZMod q (divHom 4 (mapV 4 (algebraMap ℤ ℚ) F) hFQ-fixA2)).support:=by
  let gA k s1 i1 s2 i2 hg:=g1 (A2_V k) (a2Q3 k) (fun K _=>toAffFunc_A2_V K k) s1 i1 s2 i2 hg q
  have hq0:=gA 0 0 0 1 0 (by decide +kernel)
  have hq1:=gA 1 0 0 0 3 (by decide +kernel)
  have hq3:=gA 3 0 0 0 4 (by decide +kernel)
  have hqz:=g1 _ (q3LAdd (a2Q3 3) (a2Q3 2))
    (fun K _=>lincomb_toAff A2_V a2Q3 (fun K _ k=>toAffFunc_A2_V K k) K 3 2) 0 0 0 2 (by decide +kernel) q
  have hQ0:=rQ q hq0;have hQ1:=rQ q hq1;have hQ3:=rQ q hq3;have hQz:=rQ q hqz;have hl0:=fixA2_le_A2 0 hQ0;have hl1:=fixA2_le_A2 1 hQ1;have hl3:=fixA2_le_A2 3 hQ3;have hlz:=fix_le_add2 (fixA2_le_A2 3) (fixA2_le_A2 2) hQz;have hne:=ipNe d4BW2L 4 (by decide)
  let rA2 {f:V 4 ℤ} {qf rL} ha hQ hl hn hr:=res_ok (d:=4) f qf ha hQ fixA2_nonneg hl fixA2_relNorm hne (rL:=rL) hn hr;have hs0:=rA2 (toAffFunc_A2_V ℚ 0) hQ0 hl0 norm_certs_A.2.2.2.1 (ipNe rA2_0L 6 (by decide))
  have hs1:=rA2 (toAffFunc_A2_V ℚ 1) hQ1 hl1 norm_certs_A.2.2.2.2.1 (ipNe rA2_1L 8 (by decide))
  have hs3:=rA2 (toAffFunc_A2_V ℚ 3) hQ3 hl3 norm_certs_A.2.2.2.2.2.1 (ipNe rA2_3L 9 (by decide))
  have hsz:=rA2 (lincomb_toAff A2_V a2Q3 (fun K _ k=>toAffFunc_A2_V K k) ℚ 3 2) hQz hlz norm_certs_A.2.2.2.2.2.2 (ipNe rA2z0L 9 (by decide))
  rcases qfPoint_cases Pbar with rfl | h12 | ⟨a,b,hQ,rfl⟩
  · refine mk1 A2_V q fixA2 _ 3 hq3 hQ3 hl3 (P0_not_mem_res_of_approx (A2_V 3) (evalV4Ip 7 (t2CwVec 6) [1] [0,1] p0Z7L) fixA2 3 (by decide)
      (fun p _ _=>p0_v4_approx (ZMod p) (t2CwVec 6)) (fixA2_le_A2 3) V_BW2 (le_refl fixA2)
      97 (fun h=>by rw[Subsingleton.elim h fact13_97];exact P0_le_redDiv_97_V_BW2) (by decide +kernel) (Or.inr (by decide +kernel)) (by decide +kernel) q hq3)
  · by_cases h21:((-21:ℤ):ZMod q)≠0
    · exact mk1 A2_V q fixA2 _ 3 hq3 hQ3 hl3 (p12_ok h12 (hs3.2 q) (by rw[degDiv_fixA2];decide) (by simpa[rA2_3L] using h21))
    · exact mk2 A2_V q fixA2 _ 3 2 hqz hQz hlz (p12_ok h12 (hsz.2 q) (by rw[degDiv_fixA2];decide)
        (by simpa[rA2z0L] using zmod_ne_zero_of_coprime (a:=-21) (b:=-529) (by decide) (not_not.mp h21)))
  · set Pa:=ptPlace (mkAffPt a b hQ)
    by_cases hm0:Pa∉resSup q (A2_V 0) hQ0 fixA2
    · exact mk1 A2_V q fixA2 _ 0 hq0 hQ0 hl0 hm0
    by_cases hm1:Pa∉resSup q (A2_V 1) hQ1 fixA2
    · exact mk1 A2_V q fixA2 _ 1 hq1 hQ1 hl1 hm1
    by_cases hm3:Pa∉resSup q (A2_V 3) hQ3 fixA2
    · exact mk1 A2_V q fixA2 _ 3 hq3 hQ3 hl3 hm3
    by_cases hmz:Pa∉resSup q (A2_V 3+A2_V 2) hQz fixA2
    · exact mk2 A2_V q fixA2 _ 3 2 hqz hQz hlz hmz
    exfalso;push Not at hm0 hm1 hm3 hmz
    have hr0:=hs0.1 q a b hQ hm0;have hr1:=hs1.1 q a b hQ hm1;have hr3:=hs3.1 q a b hQ hm3;have hrz:=hsz.1 q a b hQ hmz
    have hq3':q=3:=eq_prime_of_dvd_pow (k:=2) factPrime3_res.out (by
      rw[show (3:ℕ)^2=Nat.gcd (Int.gcd bez_a2_03.2.2 bez_a2_13.2.2) bez_a2_0z0.2.2.natAbs by decide]
      exact Nat.dvd_gcd (Nat.dvd_gcd (Int.natCast_dvd.mp (bez_implies_dvd bez_certs_all.2.2.1 hr0 hr3))
        (Int.natCast_dvd.mp (bez_implies_dvd bez_certs_all.2.2.2.1 hr1 hr3))) (Int.natCast_dvd.mp (bez_implies_dvd bez_certs_all.2.2.2.2.1 hr0 hrz)))
    subst hq3';rcases mod3_A2_no_root b with h | h | h | h
    · exact h hr0
    · exact h hr1
    · exact h hr3
    · exact h hrz
theorem exists_good_Phi3 (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)] (Pbar:QfPoint (ZMod q)) :
    ∃ c:Fin 15->ℤ,let F:V 9 ℤ:=∑ m:Fin 15,c m•Phi3_V m
      ∃ (_:mapV 9 (Int.castRingHom (ZMod q)) F≠0) (hFQ:mapV 9 (algebraMap ℤ ℚ) F≠0),fixB1<= divHom 9 (mapV 9 (algebraMap ℤ ℚ) F) hFQ/\ptPlace Pbar∉(redDiv_ZMod q (divHom 9 (mapV 9 (algebraMap ℤ ℚ) F) hFQ-fixB1)).support:=by
  let gB m s1 i1 s2 i2 hg:=g1 (Phi3_V m) (phi3Q3 m) (fun K _=>toAffFunc_Phi3_V K m) s1 i1 s2 i2 hg q
  have hqu:=gB 0 0 0 0 2 (by decide +kernel)
  have hqv:=gB 10 0 0 0 1 (by decide +kernel)
  have hqw:=gB 14 0 0 0 12 (by decide +kernel)
  have hq2:=g1 _ (q3LAdd (phi3Q3 14) (phi3Q3 5))
    (fun K _=>lincomb_toAff Phi3_V phi3Q3 (fun K _ m=>toAffFunc_Phi3_V K m) K 14 5) 0 0 0 5 (by decide +kernel) q
  have hq3:=g1 _ (q3LAdd (phi3Q3 14) (phi3Q3 0))
    (fun K _=>lincomb_toAff Phi3_V phi3Q3 (fun K _ m=>toAffFunc_Phi3_V K m) K 14 0) 0 0 0 3 (by decide +kernel) q
  have hQu:=rQ q hqu;have hQv:=rQ q hqv;have hQw:=rQ q hqw;have hQ2:=rQ q hq2;have hQ3:=rQ q hq3;have hlu:=fixB1_le_Phi3 0 hQu;have hlv:=fixB1_le_Phi3 10 hQv;have hlw:=fixB1_le_Phi3 14 hQw;have hl2:=fix_le_add2 (fixB1_le_Phi3 14) (fixB1_le_Phi3 5) hQ2;have hl3:=fix_le_add2 (fixB1_le_Phi3 14) (fixB1_le_Phi3 0) hQ3;have hne:=ipNe fixB1L 0 (by decide +kernel)
  let rB1 {f:V 9 ℤ} {qf rL} ha hQ hl hn hr:=res_ok (d:=9) f qf ha hQ fixB1_nonneg hl fixB1_relNorm hne (rL:=rL) hn hr;have hsu:=rB1 (toAffFunc_Phi3_V ℚ 0) hQu hlu norm_certs_B1.1 (ipNe rHu3L 12 (by decide))
  have hsv:=rB1 (toAffFunc_Phi3_V ℚ 10) hQv hlv norm_certs_B1.2.1 (ipNe rHv3L 14 (by decide))
  have hsw:=rB1 (toAffFunc_Phi3_V ℚ 14) hQw hlw norm_certs_B1.2.2.1 (ipNe rHw3L 20 (by decide))
  have hs2:=rB1 (lincomb_toAff Phi3_V phi3Q3 (fun K _ m=>toAffFunc_Phi3_V K m) ℚ 14 5) hQ2 hl2 norm_certs_B1.2.2.2.1 (ipNe rB1q2L 20 (by decide))
  have hs3:=rB1 (lincomb_toAff Phi3_V phi3Q3 (fun K _ m=>toAffFunc_Phi3_V K m) ℚ 14 0) hQ3 hl3 norm_certs_B1.2.2.2.2 (ipNe rB1q3L 20 (by decide))
  rcases qfPoint_cases Pbar with rfl | h12 | ⟨a,b,hQ,rfl⟩
  · refine mk1 Phi3_V q fixB1 _ 14 hqw hQw hlw (P0_not_mem_res_of_approx (Phi3_V 14) (phi3P0Ip 14) fixB1 2 (by decide)
      (fun p _ _=>phi3P0Ip_approx (ZMod p) 14) (fixB1_le_Phi3 14) V_BW3
      (by rw[show fixB1=((2:ℤ)•pInf ℚ .P0+sg1 V_BW3)+(pInf ℚ .P2+pPt (P6_pt ℚ)+sg1 V_S2+sg1 V_S6) by simp[fixB1];abel]
          exact le_add_of_nonneg_right (add_nonneg (add_nonneg (add_nonneg (single1_nn _) (single1_nn _)) (single1_nn _)) (single1_nn _)))
      83 (fun h=>by rw[Subsingleton.elim h fact13_83];exact P0_le_redDiv_83_V_BW3) (by decide +kernel) (Or.inr (by decide +kernel)) (by decide +kernel) q hqw)
  · by_cases h12':((12:ℤ):ZMod q)≠0
    · exact mk1 Phi3_V q fixB1 _ 14 hqw hQw hlw (p12_ok h12 (hsw.2 q) (by rw[degDiv_fixB1];decide) (by simpa[rHw3L] using h12'))
    by_cases h33:((-33:ℤ):ZMod q)≠0
    · exact mk2 Phi3_V q fixB1 _ 14 5 hq2 hQ2 hl2 (p12_ok h12 (hs2.2 q) (by rw[degDiv_fixB1];decide) (by simpa[rB1q2L] using h33))
    have h22:((22:ℤ):ZMod q)≠0:=fun h0=>(Fact.out:q.Prime).not_dvd_one (by
      simpa using Nat.dvd_gcd (Nat.dvd_gcd (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd 12 q).mp (not_not.mp h12')))
        (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (-33) q).mp (not_not.mp h33))))
        (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd 22 q).mp h0)))
    exact mk2 Phi3_V q fixB1 _ 14 0 hq3 hQ3 hl3 (p12_ok h12 (hs3.2 q) (by rw[degDiv_fixB1];decide) (by simpa[rB1q3L] using h22))
  · set Pa:=ptPlace (mkAffPt a b hQ)
    by_cases hmw:Pa∉resSup q (Phi3_V 14) hQw fixB1
    · exact mk1 Phi3_V q fixB1 _ 14 hqw hQw hlw hmw
    by_cases hmu:Pa∉resSup q (Phi3_V 0) hQu fixB1
    · exact mk1 Phi3_V q fixB1 _ 0 hqu hQu hlu hmu
    by_cases hmv:Pa∉resSup q (Phi3_V 10) hQv fixB1
    · exact mk1 Phi3_V q fixB1 _ 10 hqv hQv hlv hmv
    exfalso;push Not at hmw hmu hmv
    have hrw:=hsw.1 q a b hQ hmw;have hru:=hsu.1 q a b hQ hmu;have hrv:=hsv.1 q a b hQ hmv
    have hq2:q=2:=eq_prime_of_dvd_pow (k:=2) factPrime2_res.out (by
      rw[show (2:ℕ)^2=Int.gcd bez_b1_wu.2.2 bez_b1_uv.2.2 by decide]
      exact Nat.dvd_gcd (Int.natCast_dvd.mp (bez_implies_dvd bez_certs_all.2.2.2.2.2.1 hrw hru)) (Int.natCast_dvd.mp (bez_implies_dvd bez_certs_all.2.2.2.2.2.2.1 hru hrv)))
    subst hq2;exact mod2_B1_no_root b hrw
theorem exists_good_B2 (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)] (Pbar:QfPoint (ZMod q)) :
    ∃ c:Fin 5->ℤ,let F:V 5 ℤ:=∑ k:Fin 5,c k•B2_V k
      ∃ (_:mapV 5 (Int.castRingHom (ZMod q)) F≠0) (hFQ:mapV 5 (algebraMap ℤ ℚ) F≠0),fixB2<= divHom 5 (mapV 5 (algebraMap ℤ ℚ) F) hFQ/\ptPlace Pbar∉(redDiv_ZMod q (divHom 5 (mapV 5 (algebraMap ℤ ℚ) F) hFQ-fixB2)).support:=by
  let gB k s1 i1 s2 i2 hg:=g1 (B2_V k) (b2Q3 k) (fun K _=>toAffFunc_B2_V K k) s1 i1 s2 i2 hg q
  have hq0:=gB 0 0 0 0 2 (by decide +kernel)
  have hq1:=gB 1 0 0 0 3 (by decide +kernel)
  have hq3:=gB 3 0 0 1 1 (by decide +kernel)
  have hq4:=gB 4 0 1 0 4 (by decide +kernel)
  have hqz:=g1 _ (q3LAdd (q3LAdd (b2Q3 4) (b2Q3 0)) (b2Q3 1))
    (fun K _=>lincomb3_toAff B2_V b2Q3 (fun K _ k=>toAffFunc_B2_V K k) K 4 0 1) 0 0 0 4 (by decide +kernel) q
  have hQ0:=rQ q hq0;have hQ1:=rQ q hq1;have hQ3:=rQ q hq3;have hQ4:=rQ q hq4;have hQz:=rQ q hqz;have hl0:=fixB2_le_B2 0 hQ0;have hl1:=fixB2_le_B2 1 hQ1;have hl3:=fixB2_le_B2 3 hQ3;have hl4:=fixB2_le_B2 4 hQ4;have hlz:=fix_le_add3 (fixB2_le_B2 4) (fixB2_le_B2 0) (fixB2_le_B2 1) hQz;have hne:=ipNe d4BW3L 4 (by decide)
  let rB2 {f:V 5 ℤ} {qf rL} ha hQ hl hn hr:=res_ok (d:=5) f qf ha hQ fixB2_nonneg hl fixB2_relNorm hne (rL:=rL) hn hr;have hs0:=rB2 (toAffFunc_B2_V ℚ 0) hQ0 hl0 norm_certs_B2.1 (ipNe rB2_0L 7 (by decide))
  have hs1:=rB2 (toAffFunc_B2_V ℚ 1) hQ1 hl1 norm_certs_B2.2.1 (ipNe rB2_1L 11 (by decide))
  have hs3:=rB2 (toAffFunc_B2_V ℚ 3) hQ3 hl3 norm_certs_B2.2.2.1 (ipNe rB2_3L 11 (by decide))
  have hs4:=rB2 (toAffFunc_B2_V ℚ 4) hQ4 hl4 norm_certs_B2.2.2.2.1 (ipNe rB2_4L 12 (by decide))
  have hsz:=rB2 (lincomb3_toAff B2_V b2Q3 (fun K _ k=>toAffFunc_B2_V K k) ℚ 4 0 1) hQz hlz norm_certs_B2.2.2.2.2 (ipNe rB2z0L 12 (by decide))
  rcases qfPoint_cases Pbar with rfl | h12 | ⟨a,b,hQ,rfl⟩
  · refine mk1 B2_V q fixB2 _ 4 hq4 hQ4 hl4 (P0_not_mem_res_of_approx (B2_V 4) (evalV5Ip 7 (t3CwVec 14) [1] [0,1] p0Z7L) fixB2 4 (by decide)
      (fun p _ _=>p0_v5_approx (ZMod p) (t3CwVec 14)) (fixB2_le_B2 4) V_BW3 (le_refl fixB2)
      83 (fun h=>by rw[Subsingleton.elim h fact13_83];exact P0_le_redDiv_83_V_BW3) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) q hq4)
  · by_cases h64:((64:ℤ):ZMod q)≠0
    · exact mk1 B2_V q fixB2 _ 4 hq4 hQ4 hl4 (p12_ok h12 (hs4.2 q) (by rw[degDiv_fixB2];decide) (by simpa[rB2_4L] using h64))
    · exact mk3 B2_V q fixB2 _ 4 0 1 hqz hQz hlz (p12_ok h12 (hsz.2 q) (by rw[degDiv_fixB2];decide)
        (by simpa[rB2z0L] using zmod_ne_zero_of_coprime (a:=64) (b:=145) (by decide) (not_not.mp h64)))
  · set Pa:=ptPlace (mkAffPt a b hQ)
    by_cases hm0:Pa∉resSup q (B2_V 0) hQ0 fixB2
    · exact mk1 B2_V q fixB2 _ 0 hq0 hQ0 hl0 hm0
    by_cases hm1:Pa∉resSup q (B2_V 1) hQ1 fixB2
    · exact mk1 B2_V q fixB2 _ 1 hq1 hQ1 hl1 hm1
    by_cases hm3:Pa∉resSup q (B2_V 3) hQ3 fixB2
    · exact mk1 B2_V q fixB2 _ 3 hq3 hQ3 hl3 hm3
    by_cases hm4:Pa∉resSup q (B2_V 4) hQ4 fixB2
    · exact mk1 B2_V q fixB2 _ 4 hq4 hQ4 hl4 hm4
    exfalso;push Not at hm0 hm1 hm3 hm4
    have hr0:=hs0.1 q a b hQ hm0;have hr1:=hs1.1 q a b hQ hm1;have hr3:=hs3.1 q a b hQ hm3;have hr4:=hs4.1 q a b hQ hm4
    have hq2:q=2:=eq_prime_of_dvd_pow (k:=4) factPrime2_res.out (by
      rw[show (2:ℕ)^4=Int.gcd bez_b2_01.2.2 bez_b2_03.2.2 by decide]
      exact Nat.dvd_gcd (Int.natCast_dvd.mp (bez_implies_dvd bez_certs_all.2.2.2.2.2.2.2.1 hr0 hr1)) (Int.natCast_dvd.mp (bez_implies_dvd bez_certs_all.2.2.2.2.2.2.2.2 hr0 hr3)))
    subst hq2;exact mod2_B2_no_root b hr4
private instance fact13_alg_loc (F:Type*) [Field F] [CharZero F]:Fact ((13:F)≠0):=⟨by norm_num⟩
noncomputable def tanLineV1 {F:Type*} [Field F] (P:QfPoint F):V 1 F :=
  let t:=Quotient.out P
  linFormV1 (qfDx t.x t.y t.z) (qfDy t.x t.y t.z) (qfDz t.x t.y t.z)
theorem tanLineV1_ne_zero {F:Type*} [Field F] [Fact ((13:F)≠0)] (P:QfPoint F) :
    tanLineV1 P≠0:=fun h0=>by
  set t:=Quotient.out P;have h1:=congrFun h0 ⟨(1,0,0),by decide⟩
  have h2:=congrFun h0 ⟨(0,1,0),by decide⟩
  have h3:=congrFun h0 ⟨(0,0,1),by decide⟩
  have hx:qfDx t.x t.y t.z=0:=by simpa[tanLineV1,linFormV1,monToV,redMonCoeff,t] using h1
  have hy:qfDy t.x t.y t.z=0:=by simpa[tanLineV1,linFormV1,monToV,redMonCoeff,t] using h2
  have hz:qfDz t.x t.y t.z=0:=by simpa[tanLineV1,linFormV1,monToV,redMonCoeff,t] using h3
  rcases Stage2.qf_smooth_away_13_grad_ne_zero (Fact.out:(13:F)≠0) t.hne t.hQ with h | h | h
  · exact h hx
  · exact h hy
  · exact h hz
theorem divHom_tanLineV1_eq {F:Type*} [Field F] [Fact ((13:F)≠0)]
    {x y z:F} (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0)
    (hL:linFormV1 (qfDx x y z) (qfDy x y z) (qfDz x y z)≠0) :
    divHom 1 (tanLineV1 (mkPt x y z hne hQ)) (tanLineV1_ne_zero _) =
      divHom 1 (linFormV1 (qfDx x y z) (qfDy x y z) (qfDz x y z)) hL:=by
  have hrep:mkPt (Quotient.out (mkPt x y z hne hQ)).x (Quotient.out (mkPt x y z hne hQ)).y
      (Quotient.out (mkPt x y z hne hQ)).z (Quotient.out (mkPt x y z hne hQ)).hne
      (Quotient.out (mkPt x y z hne hQ)).hQ=mkPt x y z hne hQ:=Quotient.out_eq _
  rcases mkPt_eq_iff.mp hrep with ⟨c,hc,hx,hy,hz⟩
  have hsc:tanLineV1 (mkPt x y z hne hQ) =
      c^3•linFormV1 (qfDx x y z) (qfDy x y z) (qfDz x y z):=by
    ext m;have hdx:qfDx (c*x) (c*y) (c*z)=c^3*qfDx x y z:=by simp only[qfDx];ring
    have hdy:qfDy (c*x) (c*y) (c*z)=c^3*qfDy x y z:=by simp only[qfDy];ring
    have hdz:qfDz (c*x) (c*y) (c*z)=c^3*qfDz x y z:=by simp only[qfDz];ring
    change qfDx _ _ _*_+qfDy _ _ _*_+qfDz _ _ _*_=c^3*(qfDx x y z*_+qfDy x y z*_+qfDz x y z*_);rw[hx,hy,hz,hdx,hdy,hdz];ring
  have hcongr:∀ {u v:V 1 F} (hu:u≠0) (hv:v≠0),u=v->divHom 1 u hu=divHom 1 v hv:=by
    rintro _ _ _ _ rfl;rfl
  exact (hcongr (tanLineV1_ne_zero _) (smul_ne_zero (pow_ne_zero 3 hc) hL) hsc).trans
    (divHom_smul 1 (pow_ne_zero 3 hc) hL)
noncomputable def tanResDiv (P:QfPoint ℚ):Stage2.Div ℚ :=
  divHom 1 (tanLineV1 P) (tanLineV1_ne_zero P)-(2:ℤ)•Finsupp.single (ptPlace P) 1
theorem degDiv_tanResDiv (P:QfPoint ℚ):degDiv (tanResDiv P)=2:=by
  rw[tanResDiv,map_sub,map_zsmul,degDiv_divHom,degDiv_single,placeDeg_ptPlace];norm_num
lemma taylor_qfPoly_aff {R:Type*} [CommRing R] (a b x y:R) :
    qfPoly x y 1-qfPoly a b 1 =
      qfDx a b 1*(x-a)+qfDy a b 1*(y-b)+(x-a)^2*(3*a-b^2-3+(x-a)-2*b*(y-b)-(y-b)^2)+(x-a)*(y-b)*(-4*a*b+3*b^2+2+(-2*a+3*b)*(y-b)+(y-b)^2)+(y-b)^2*(-a^2+3*a*b+1+a*(y-b)):=by
  simp only[qfPoly,qfDx,qfDy];ring
private lemma toFuncField_linFormV1 {F:Type*} [Field F] (a b c:F) :
    toFuncField 1 (linFormV1 a b c) =
      algebraMap F (QfFuncField F) a*affXK F+algebraMap F (QfFuncField F) b*affYK F+algebraMap F (QfFuncField F) c:=by
  rw[toFuncField_eq_evalV]
  have hm:mapV 1 (algebraMap F (QfFuncField F)) (linFormV1 a b c) =
      linFormV1 (algebraMap F (QfFuncField F) a) (algebraMap F (QfFuncField F) b)
        (algebraMap F (QfFuncField F) c):=by
    simp only[linFormV1,mapV_add,mapV_smul,mapV_monToV]
  rw[hm,evalV_linFormV1 _ _ _ _ _ _ (qfPoly_affXK_affYK F)];ring
private lemma ordAt_neg_one {F:Type*} [Field F] [Fact ((13:F)≠0)] (v:Place F) :
    ordAt v (Units.mk0 (-1:QfFuncField F) (by norm_num))=0:=by
  have hsq:(Units.mk0 (-1:QfFuncField F) (by norm_num))*(Units.mk0 (-1:QfFuncField F) (by norm_num))=1:=by
    ext;norm_num
  have h:=congrArg (ordAt v) hsq;rw[ordAt_mul,ordAt_one] at h;omega
private abbrev mVA {d:ℕ} (R:Type*) [CommRing R] (f:V d ℤ):V d R:=mapV d (Int.castRingHom R) f
private abbrev mVQA {d:ℕ} (f:V d ℤ):V d ℚ:=mapV d (algebraMap ℤ ℚ) f
def p1X7L:List ℤ:=[0,0,-1,3,2,-11,1]
def p2X7L:List ℤ:=[1,1,2,-1,-1,9,0]
private def qfY1Poly (xL:List ℤ):List ℤ :=
  let x2:=ipMulR xL xL;let x3:=ipMulR x2 xL
  ipAddR (ipAddR (ipAddR (ipMulR x3 [0,1]) (ipScaleR (-1) x2))
      (ipAddR (ipScaleR (-3) (ipMulR x2 [0,0,1])) xL))
    (ipAddR (ipAddR (ipScaleR 2 (ipMulR xL [0,0,1])) (ipMulR xL [0,0,0,1])) [0,0,1,-3,1])
private lemma ipEval_qfY1Poly {R:Type*} [CommRing R] (xL:List ℤ) (t:R) :
    qfPoly (ipEval xL t) 1 t=ipEval (qfY1Poly xL) t:=by
  simp only[qfY1Poly,ipEval_addR,ipEval_scaleR,ipEval_mulR,ipEval,qfPoly];ring
private lemma qfY1_p1_take7:(qfY1Poly p1X7L).take 7=List.replicate 7 0:=by decide +kernel
private lemma qfY1_p2_take7:(qfY1Poly p2X7L).take 7=List.replicate 7 0:=by decide +kernel
private lemma qfPoly_y1_factor {R:Type*} [CommRing R] (x x0 t:R) (hQ:qfPoly x 1 t=0) :
    (x-x0)*(1-(x+x0)+t*(x^2+x*x0+x0^2-3*(x+x0)*t+2*t+t^2)) =
      -qfPoly x0 1 t:=by
  unfold qfPoly at hQ ⊢;linear_combination hQ
lemma p1_x_approx (F:Type*) [Field F] [Fact ((13:F)≠0)] :
    let t:QfFuncField F:=1/affYK F;let x:QfFuncField F:=affXK F/affYK F
    HasOrdGe (Place.inf .P1) t 1/\HasOrdGe (Place.inf .P1) x 0/\HasOrdGe (Place.inf .P1) (x-ipEval p1X7L t) 7:=by
  set v:Place F:=Place.inf .P1;set t:=1/affYK F;set x:=affXK F/affYK F
  have ht1:HasOrdGe v t 1:=fun h=>by
    have hu:Units.mk0 t h=(Units.mk0 (affYK F) (affYK_ne_zero F))⁻¹:=Units.ext (one_div _);rw[hu,ordAt_inv,ordAt_inf_affYK_gen F .P1];norm_num
  have hx1:HasOrdGe v x 1:=fun h=>by
    have hu:Units.mk0 x h=Units.mk0 (affXK F) (affXK_ne_zero F)/Units.mk0 (affYK F) (affYK_ne_zero F):=Units.ext rfl;rw[hu,ordAt_div,ordAt_inf_affXK_gen F .P1,ordAt_inf_affYK_gen F .P1];norm_num
  have hx01:HasOrdGe v (ipEval p1X7L t) 1:=(hasOrdGe_ipEval_of_take_zero ht1 2 p1X7L (by decide)).mono (by omega)
  have hqf0:HasOrdGe v (qfPoly (ipEval p1X7L t) 1 t) 7:=by
    rw[ipEval_qfY1Poly];exact hasOrdGe_ipEval_of_take_zero ht1 7 (qfY1Poly p1X7L) qfY1_p1_take7
  refine ⟨ht1,hx1.mono (by omega),?_⟩
  generalize ipEval p1X7L t=x0 at hx01 hqf0 ⊢
  set r:=-(x+x0)+t*(x^2+x*x0+x0^2-3*(x+x0)*t+2*t+t^2);have ht0:=ht1.mono (by omega:(0:ℤ)<= 1);have hx0:=hx1.mono (by omega:(0:ℤ)<= 1);have hx00:=hx01.mono (by omega:(0:ℤ)<= 1)
  have hc2:HasOrdGe v (2:QfFuncField F) 0:=by simpa using HasOrdGe.intCast v 2
  have hc3:HasOrdGe v (3:QfFuncField F) 0:=by simpa using HasOrdGe.intCast v 3
  have hx2:HasOrdGe v (x^2) 0:=by simpa using hx0.pow 2
  have hx02:HasOrdGe v (x0^2) 0:=by simpa using hx00.pow 2
  have ht2:HasOrdGe v (t^2) 0:=by simpa using ht0.pow 2
  have hr1:HasOrdGe v r 1 :=
    (hx1.add hx01).neg.add (ht1.mul_zero_right (((((hx2.add (hx0.mul_zero_right hx00)).add
      hx02).sub ((hc3.mul_zero_left (hx0.add hx00)).mul_zero_right ht0)).add
      (hc2.mul_zero_left ht0)).add ht2))
  obtain ⟨_,hU_ord⟩:=ordAt_eq_zero_of_const_add_pos (c:=(1:F)) one_ne_zero hr1
  have hmul:HasOrdGe v ((x-x0)*(algebraMap F (QfFuncField F) 1+r)) 7:=by
    rw[map_one,show (1:QfFuncField F)+r=1-(x+x0)+t*(x^2+x*x0+x0^2-3*(x+x0)*t+2*t+t^2) by dsimp[r];ring,qfPoly_y1_factor x x0 t (qfPoly_chartY F)]
    exact hqf0.neg
  exact hmul.of_mul_unit hU_ord
lemma p2_x_approx (F:Type*) [Field F] [Fact ((13:F)≠0)] :
    let t:QfFuncField F:=1/affYK F;let x:QfFuncField F:=affXK F/affYK F
    HasOrdGe (Place.inf .P2) t 1/\HasOrdGe (Place.inf .P2) x 0/\HasOrdGe (Place.inf .P2) (x-ipEval p2X7L t) 7:=by
  set v:Place F:=Place.inf .P2;set t:=1/affYK F;set x:=affXK F/affYK F
  have ht1:HasOrdGe v t 1:=fun h=>by
    have hu:Units.mk0 t h=(Units.mk0 (affYK F) (affYK_ne_zero F))⁻¹:=Units.ext (one_div _);rw[hu,ordAt_inv,ordAt_inf_affYK_gen F .P2];norm_num
  have hx_ne:x≠0:=div_ne_zero (affXK_ne_zero F) (affYK_ne_zero F)
  have hx_ord0:ordAt v (Units.mk0 x hx_ne)=0:=by
    have hu:Units.mk0 x hx_ne=Units.mk0 (affXK F) (affXK_ne_zero F)/Units.mk0 (affYK F) (affYK_ne_zero F):=Units.ext rfl;rw[hu,ordAt_div,ordAt_inf_affXK_gen F .P2,ordAt_inf_affYK_gen F .P2];norm_num
  have hx0:HasOrdGe v x 0:=fun _=>by rw[hx_ord0]
  have ht0:=ht1.mono (by omega:(0:ℤ)<= 1)
  have hc2:HasOrdGe v (2:QfFuncField F) 0:=by simpa using HasOrdGe.intCast v 2
  have hc3:HasOrdGe v (3:QfFuncField F) 0:=by simpa using HasOrdGe.intCast v 3
  have hxm1:HasOrdGe v (x-1) 1:=by
    have heq:(x-1)*x=t*(x^3-3*x^2*t+2*x*t+x*t^2+t-3*t^2+t^3):=by
      have hQ:=qfPoly_chartY F;unfold qfPoly at hQ;dsimp only[x,t] at hQ ⊢;linear_combination -hQ
    have hmul:HasOrdGe v ((x-1)*x) 1:=by
      rw[heq];refine ht1.mul_zero_right ?_;have hx2:HasOrdGe v (x^2) 0:=by simpa using hx0.pow 2
      have hx3:HasOrdGe v (x^3) 0:=by simpa using hx0.pow 3
      have ht2:HasOrdGe v (t^2) 0:=by simpa using ht0.pow 2
      have ht3:HasOrdGe v (t^3) 0:=by simpa using ht0.pow 3
      exact (((((hx3.sub ((hc3.mul_zero_left hx2).mul_zero_right ht0)).add ((hc2.mul_zero_left hx0).mul_zero_right ht0)).add
        (hx0.mul_zero_right ht2)).add ht0).sub (hc3.mul_zero_left ht2)).add ht3
    exact hmul.of_mul_unit hx_ord0
  have hx0m1:HasOrdGe v (ipEval p2X7L t-1) 1:=by
    have hsub:ipEval p2X7L t-1=ipEval [0,1,2,-1,-1,9,0] t:=by simp[p2X7L,ipEval]
    rw[hsub];exact hasOrdGe_ipEval_of_take_zero ht1 1 [0,1,2,-1,-1,9,0] (by decide)
  have hqf0:HasOrdGe v (qfPoly (ipEval p2X7L t) 1 t) 7:=by
    rw[ipEval_qfY1Poly];exact hasOrdGe_ipEval_of_take_zero ht1 7 (qfY1Poly p2X7L) qfY1_p2_take7
  refine ⟨ht1,hx0,?_⟩
  generalize ipEval p2X7L t=x0 at hx0m1 hqf0 ⊢
  have hx00:HasOrdGe v x0 0:=by
    have:=(hx0m1.mono (by omega:(0:ℤ)<= 1)).add (HasOrdGe.one v);rwa[sub_add_cancel] at this
  set r:=-((x-1)+(x0-1))+t*(x^2+x*x0+x0^2-3*(x+x0)*t+2*t+t^2);have hx2:HasOrdGe v (x^2) 0:=by simpa using hx0.pow 2
  have hx02:HasOrdGe v (x0^2) 0:=by simpa using hx00.pow 2
  have ht2:HasOrdGe v (t^2) 0:=by simpa using ht0.pow 2
  have hr1:HasOrdGe v r 1 :=
    (hxm1.add hx0m1).neg.add (ht1.mul_zero_right (((((hx2.add (hx0.mul_zero_right hx00)).add
      hx02).sub ((hc3.mul_zero_left (hx0.add hx00)).mul_zero_right ht0)).add
      (hc2.mul_zero_left ht0)).add ht2))
  obtain ⟨_,hU_ord⟩:=ordAt_eq_zero_of_const_add_pos (c:=(-1:F)) (by norm_num) hr1
  have hmul:HasOrdGe v ((x-x0)*(algebraMap F (QfFuncField F) (-1)+r)) 7:=by
    rw[map_neg,map_one,show (-1:QfFuncField F)+r=1-(x+x0)+t*(x^2+x*x0+x0^2-3*(x+x0)*t+2*t+t^2) by dsimp[r];ring,qfPoly_y1_factor x x0 t (qfPoly_chartY F)]
    exact hqf0.neg
  exact hmul.of_mul_unit hU_ord
lemma divHom_P12_of_approx {F:Type*} [Field F] [Fact ((13:F)≠0)]
    {p:InfPlace} (hp:p=.P1\/p=.P2) {d:ℕ} {f:V d ℤ} (hf:mVA F f≠0) {L:List ℤ}
    (happ:HasOrdGe (Place.inf p) (evalV d (mVA (QfFuncField F) f) (affXK F/affYK F) 1 (1/affYK F)-ipEval L (1/affYK F)) 7)
    {k:ℕ} (hk:k<= 6) (hzero:∀ j< k,((L.getD j 0:ℤ):F)=0) :
    (k:ℤ)<= divHom d (mVA F f) hf (Place.inf p):=by
  have ht1:HasOrdGe (Place.inf p) (1/affYK F) 1:=by rcases hp with rfl | rfl;exact (p1_x_approx F).1;exact (p2_x_approx F).1
  have hdrop:HasOrdGe (Place.inf p) (ipEval L (1/affYK F)) k:=by
    rw[ipEval_split_take k L (1/affYK F)]
    have htake0:ipEval (L.take k) (1/affYK F)=0:=by
      have hgen:∀ (n:ℕ) (M:List ℤ),(∀ j< n,((M.getD j 0:ℤ):F)=0)->ipEval (M.take n) (1/affYK F)=0:=by
        intro n;induction n with
        | zero=>intro M _;simp[ipEval]
        | succ m ih =>
          intro M hM;cases M with
          | nil=>simp[ipEval]
          | cons a as =>
            simp only[List.take_succ_cons,ipEval]
            have ha:(a:QfFuncField F)=0:=by
              have h0:(a:F)=0:=hM 0 (Nat.zero_lt_succ m);rw[show (a:QfFuncField F)=algebraMap F (QfFuncField F) (a:F) by simp,h0,map_zero]
            rw[ha,ih as (fun j hj=>hM (j+1) (Nat.succ_lt_succ hj))];ring
      exact hgen k L hzero
    rw[htake0,zero_add];exact (by simpa using ht1.pow k:HasOrdGe (Place.inf p) ((1/affYK F)^k) k).mul_zero_right (hasOrdGe_ipEval_zero ht1 _)
  have hE_ge:HasOrdGe (Place.inf p) (evalV d (mVA (QfFuncField F) f) (affXK F/affYK F) 1 (1/affYK F)) k:=by
    have h:=(happ.mono (by omega:(k:ℤ)<= 7)).add hdrop;rwa[sub_add_cancel] at h
  have hmf:mapV d (algebraMap F (QfFuncField F)) (mVA F f)=mVA (QfFuncField F) f:=by ext m;simp[mVA,mapV]
  refine divHom_ge_of_chartY hf ?_ (by rwa[hmf])
  rcases hp with rfl | rfl
  · rw[H_Z_apply_P1,ordAt_inf_affYK_gen F .P1]
  · rw[H_Z_apply_P2,ordAt_inf_affYK_gen F .P2]
private lemma tanLine_ord_P2 {F:Type*} [Field F] [Fact ((13:F)≠0)] :
    2<= divHom 1 (tanLineV1 (P2_pt F)) (tanLineV1_ne_zero (P2_pt F)) (ptPlace (P2_pt F)):=by
  have hL:mVA F (linFormV1 (-1) 1 1)≠0:=fun h0=>by
    have:=congrFun h0 ⟨(1,0,0),by decide⟩
    simp[mVA,mapV,linFormV1,monToV,redMonCoeff] at this
  have hle:linFormV1 (qfDx (1:F) 1 0) (qfDy 1 1 0) (qfDz 1 1 0)=mVA F (linFormV1 (-1) 1 1):=by
    ext m;simp only[qfDx,qfDy,qfDz,mVA,mapV_linFormV1,Int.coe_castRingHom,Int.cast_neg,Int.cast_one];congr 1 <;> ring
  rw[ptPlace_P2,show P2_pt F=mkPt 1 1 0 (Or.inl one_ne_zero) (by unfold qfPoly;ring) from rfl,divHom_tanLineV1_eq _ _ (hle.symm▸hL)]
  have hcg:∀ {u v:V 1 F} (hu:u≠0) (hv:v≠0),u=v->divHom 1 u hu=divHom 1 v hv:=by rintro _ _ _ _ rfl;rfl
  rw[hcg _ hL hle];obtain ⟨ht1,hx0,hxd⟩:=p2_x_approx F
  have h1z:HasOrdGe (Place.inf .P2) ((1:QfFuncField F)-ipEval [1] (1/affYK F)) 7:=by
    rw[show (1:QfFuncField F)-ipEval [1] (1/affYK F)=0 by simp[ipEval]];exact HasOrdGe.zero _ 7
  have htz:HasOrdGe (Place.inf .P2) ((1/affYK F)-ipEval [0,1] (1/affYK F)) 7:=by
    rw[show (1/affYK F)-ipEval [0,1] (1/affYK F)=0 by simp[ipEval]];exact HasOrdGe.zero _ 7
  have happ:=evalV1Ip_approx ht1 (-1) 1 1 (qfPoly_chartY F) hx0 (HasOrdGe.one _) (ht1.mono (by omega)) hxd h1z htz
  have ht2:(evalV1Ip 7 (-1) 1 1 p2X7L [1] [0,1]).take 2=List.replicate 2 0:=by decide
  exact divHom_P12_of_approx (Or.inr rfl) hL happ (by decide) fun j hj=>by
    rw[list_getD_eq_zero_of_take_replicate ht2 hj,Int.cast_zero]
private lemma tanLine_ord_aff {F:Type*} [Field F] [Fact ((13:F)≠0)] {a b:F} (hQa:qfPoly a b 1=0) :
    2<= divHom 1 (tanLineV1 (mkAffPt a b hQa)) (tanLineV1_ne_zero _) (ptPlace (mkAffPt a b hQa)):=by
  have hL:linFormV1 (qfDx a b 1) (qfDy a b 1) (qfDz a b 1)≠0:=fun h0=>by
    have h1:=congrFun h0 ⟨(1,0,0),by decide⟩
    have h2:=congrFun h0 ⟨(0,1,0),by decide⟩
    have h3:=congrFun h0 ⟨(0,0,1),by decide⟩
    rcases Stage2.qf_smooth_away_13_grad_ne_zero (Fact.out:(13:F)≠0) (Or.inr (Or.inr one_ne_zero)) hQa with h | h | h
    · exact h (by simpa[linFormV1,monToV,redMonCoeff] using h1)
    · exact h (by simpa[linFormV1,monToV,redMonCoeff] using h2)
    · exact h (by simpa[linFormV1,monToV,redMonCoeff] using h3)
  have hdiv:divHom 1 (tanLineV1 (mkAffPt a b hQa)) (tanLineV1_ne_zero _) =
      divHom 1 (linFormV1 (qfDx a b 1) (qfDy a b 1) (qfDz a b 1)) hL :=
    divHom_tanLineV1_eq (Or.inr (Or.inr one_ne_zero)) hQa hL
  rw[hdiv];have hord_ab:=affPt_local_ord hQa;set dx:QfFuncField F:=affXK F-algebraMap F (QfFuncField F) a;set dy:QfFuncField F:=affYK F-algebraMap F (QfFuncField F) b
  have hff:toFuncField 1 (linFormV1 (qfDx a b 1) (qfDy a b 1) (qfDz a b 1)) =
      -(dx^2*(algebraMap F (QfFuncField F) (3*a-b^2-3)+dx-algebraMap F (QfFuncField F) (2*b)*dy-dy^2)+dx*dy*(algebraMap F (QfFuncField F) (-4*a*b+3*b^2+2)+algebraMap F (QfFuncField F) (-2*a+3*b)*dy+dy^2)+dy^2*(algebraMap F (QfFuncField F) (-a^2+3*a*b+1)+algebraMap F (QfFuncField F) a*dy)):=by
    rw[toFuncField_linFormV1];have htay:=taylor_qfPoly_aff (algebraMap F (QfFuncField F) a) (algebraMap F (QfFuncField F) b) (affXK F) (affYK F)
    have hQaK:qfPoly (algebraMap F (QfFuncField F) a) (algebraMap F (QfFuncField F) b) 1=0:=by
      rw[←map_one (algebraMap F (QfFuncField F)),←map_qfPoly,hQa,map_zero]
    have heul:=euler_qfPoly (algebraMap F (QfFuncField F) a) (algebraMap F (QfFuncField F) b) 1;rw[qfPoly_affXK_affYK F,hQaK,sub_self] at htay;rw[hQaK,mul_zero] at heul;have hmx:algebraMap F (QfFuncField F) (qfDx a b 1)=qfDx (algebraMap F (QfFuncField F) a) (algebraMap F (QfFuncField F) b) 1:=by simp[qfDx,map_ofNat]
    have hmy:algebraMap F (QfFuncField F) (qfDy a b 1)=qfDy (algebraMap F (QfFuncField F) a) (algebraMap F (QfFuncField F) b) 1:=by simp[qfDy,map_ofNat]
    have hmz:algebraMap F (QfFuncField F) (qfDz a b 1)=qfDz (algebraMap F (QfFuncField F) a) (algebraMap F (QfFuncField F) b) 1:=by simp[qfDz,map_ofNat]
    rw[hmx,hmy,hmz];simp only[dx,dy,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_one];linear_combination heul-htay
  have hx1:HasOrdGe (ptPlace (mkAffPt a b hQa)) dx 1:=hord_ab.1;have hy1:HasOrdGe (ptPlace (mkAffPt a b hQa)) dy 1:=hord_ab.2.1;have hx0:=hx1.mono (by omega:(0:ℤ)<= 1)
  have hy0:=hy1.mono (by omega:(0:ℤ)<= 1)
  have hdy2_0:HasOrdGe (ptPlace (mkAffPt a b hQa)) (dy^2) 0:=by rw[sq];exact hy0.mul hy0
  have hdx2:HasOrdGe (ptPlace (mkAffPt a b hQa)) (dx^2) 2:=by rw[sq];exact hx1.mul hx1
  have hdy2:HasOrdGe (ptPlace (mkAffPt a b hQa)) (dy^2) 2:=by rw[sq];exact hy1.mul hy1
  have hord_ff:HasOrdGe (ptPlace (mkAffPt a b hQa))
      (toFuncField 1 (linFormV1 (qfDx a b 1) (qfDy a b 1) (qfDz a b 1))) 2:=by
    rw[hff]
    have ht1:HasOrdGe (ptPlace (mkAffPt a b hQa)) (algebraMap F (QfFuncField F) (3*a-b^2-3)+dx-algebraMap F (QfFuncField F) (2*b)*dy-dy^2) 0 :=
      ((((HasOrdGe.const _ _).add hx0).sub ((HasOrdGe.const _ _).mul hy0)).sub hdy2_0)
    have ht2:HasOrdGe (ptPlace (mkAffPt a b hQa)) (algebraMap F (QfFuncField F) (-4*a*b+3*b^2+2)+algebraMap F (QfFuncField F) (-2*a+3*b)*dy+dy^2) 0 :=
      (((HasOrdGe.const _ _).add ((HasOrdGe.const _ _).mul hy0)).add hdy2_0)
    have ht3:HasOrdGe (ptPlace (mkAffPt a b hQa)) (algebraMap F (QfFuncField F) (-a^2+3*a*b+1)+algebraMap F (QfFuncField F) a*dy) 0 :=
      (HasOrdGe.const _ _).add ((HasOrdGe.const _ _).mul hy0)
    exact (((hdx2.mul ht1).add ((hx1.mul hy1).mul ht2)).add (hdy2.mul ht3)).neg
  have hord2:=hord_ff (toFuncFieldUnit 1 (linFormV1 (qfDx a b 1) (qfDy a b 1) (qfDz a b 1)) hL).ne_zero;simp only[divHom,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,divFuncRaw_apply];have hHZ0:H_Z F (ptPlace (mkAffPt a b hQa))=0:=by rw[ptPlace_mkAffPt];exact H_Z_apply_fin _
  rw[hHZ0,mul_zero,add_zero];exact hord2
theorem tanLine_ord_ge_two {F:Type*} [Field F] [Fact ((13:F)≠0)] (P:QfPoint F) :
    2<= divHom 1 (tanLineV1 P) (tanLineV1_ne_zero P) (ptPlace P):=by
  induction P using Quotient.inductionOn with
  | h t =>
    set Q:QfPoint F:=mkPt t.x t.y t.z t.hne t.hQ;change 2<= divHom 1 (tanLineV1 Q) (tanLineV1_ne_zero Q) (ptPlace Q)
    by_cases hz:t.z=0
    · have hfac:t.x*t.y^2*(t.y-t.x)=0:=by have h:=t.hQ;rw[hz] at h;unfold qfPoly at h;linear_combination h
      rcases mul_eq_zero.mp hfac with hxy | hyx
      · rcases mul_eq_zero.mp hxy with hx0 | hy2
        · have hy0:t.y≠0:=by rcases t.hne with h | h | h <;> [exact absurd hx0 h;exact h;exact absurd hz h]
          have hP1:Q=P1_pt F:=mkPt_eq_iff.mpr ⟨t.y,hy0,by simp[hx0],by ring,by simp[hz]⟩
          rw[hP1]
          have hL:linFormV1 (qfDx (0:F) 1 0) (qfDy 0 1 0) (qfDz 0 1 0)≠0:=fun h0=>by
            have:=congrFun h0 ⟨(1,0,0),by decide⟩;simp[qfDx,linFormV1,monToV,redMonCoeff] at this
          rw[ptPlace_P1,show P1_pt F=mkPt 0 1 0 (Or.inr (Or.inl one_ne_zero)) (by unfold qfPoly;ring) from rfl,divHom_tanLineV1_eq _ _ hL]
          have hle:linFormV1 (qfDx (0:F) 1 0) (qfDy 0 1 0) (qfDz 0 1 0)=linFormV1 1 0 0:=by
            ext m;simp only[qfDx,qfDy,qfDz];congr 1 <;> ring
          have hff:toFuncFieldUnit 1 (linFormV1 (qfDx (0:F) 1 0) (qfDy 0 1 0) (qfDz 0 1 0)) hL =
              Units.mk0 (affXK F) (affXK_ne_zero F):=by
            apply Units.ext;change toFuncField 1 _=affXK F;rw[hle,toFuncField_linFormV1];simp only[map_one,map_zero];ring
          simp only[divHom,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,divFuncRaw_apply,hff,ordAt_inf_affXK_gen F .P1,H_Z_apply_P1];norm_num
        · have hy0:t.y=0:=eq_zero_of_pow_eq_zero hy2
          have hx0:t.x≠0:=by rcases t.hne with h | h | h <;> [exact h;exact absurd hy0 h;exact absurd hz h]
          have hP0:Q=P0_pt F:=mkPt_eq_iff.mpr ⟨t.x,hx0,by ring,by simp[hy0],by simp[hz]⟩
          rw[hP0]
          have hL:linFormV1 (qfDx (1:F) 0 0) (qfDy 1 0 0) (qfDz 1 0 0)≠0:=fun h0=>by
            have:=congrFun h0 ⟨(0,0,1),by decide⟩;simp[qfDz,linFormV1,monToV,redMonCoeff] at this
          rw[ptPlace_P0,show P0_pt F=mkPt 1 0 0 (Or.inl one_ne_zero) (by unfold qfPoly;ring) from rfl,divHom_tanLineV1_eq _ _ hL]
          have hle:linFormV1 (qfDx (1:F) 0 0) (qfDy 1 0 0) (qfDz 1 0 0)=linFormV1 0 0 1:=by
            ext m;simp only[qfDx,qfDy,qfDz];congr 1 <;> ring
          have hff:toFuncFieldUnit 1 (linFormV1 (qfDx (1:F) 0 0) (qfDy 1 0 0) (qfDz 1 0 0)) hL=1:=by
            apply Units.ext;change toFuncField 1 _=1;rw[hle,toFuncField_linFormV1];simp only[map_one,map_zero];ring
          simp only[divHom,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,divFuncRaw_apply,hff,ordAt_one,H_Z_apply_P0];norm_num
      · have hye:t.y=t.x:=sub_eq_zero.mp hyx
        have hx0:t.x≠0:=by rcases t.hne with h | h | h <;> [exact h;exact hye▸h;exact absurd hz h]
        have hP2:Q=P2_pt F:=mkPt_eq_iff.mpr ⟨t.x,hx0,by ring,by rw[hye];ring,by simp[hz]⟩
        rw[hP2];exact tanLine_ord_P2
    · set a:=t.x/t.z;set b:=t.y/t.z
      have hQa:qfPoly a b 1=0:=by
        have h:=qfPoly_homog t.z⁻¹ t.x t.y t.z;rw[inv_mul_cancel₀ hz,t.hQ,mul_zero] at h;simpa only[a,b,div_eq_inv_mul] using h
      have hP_aff:Q=mkAffPt a b hQa :=
        mkPt_eq_iff.mpr ⟨t.z,hz,by dsimp[a];field_simp[hz],by dsimp[b];field_simp[hz],by ring⟩
      rw[hP_aff];exact tanLine_ord_aff hQa
theorem tanResDiv_nonneg (P:QfPoint ℚ):0<= tanResDiv P:=by
  have hord:=tanLine_ord_ge_two P;intro v;simp only[tanResDiv,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.zero_apply]
  by_cases hv:v=ptPlace P
  · subst hv;rw[Finsupp.single_eq_same];omega
  · rw[Finsupp.single_eq_of_ne hv,mul_zero,sub_zero];exact divHom_nonneg 1 _ _ v
def L0_V1 (F:Type*) [Field F]:V 1 F:=linFormV1 0 1 3
def L1_V1 (F:Type*) [Field F]:V 1 F:=linFormV1 1 1 1
theorem L0_V1_ne_zero (F:Type*) [Field F]:L0_V1 F≠0:=fun h0=>by
  have:=congrFun h0 ⟨(0,1,0),by decide⟩;simp[L0_V1,linFormV1,monToV,redMonCoeff] at this
theorem L1_V1_ne_zero (F:Type*) [Field F]:L1_V1 F≠0:=linFormV1_111_ne_zero
end Stage4
end BdmtvSplitCartan13

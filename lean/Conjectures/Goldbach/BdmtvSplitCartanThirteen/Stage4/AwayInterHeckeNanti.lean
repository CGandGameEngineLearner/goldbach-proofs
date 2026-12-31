import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayInterHeckePic

-- SPDX-License-Identifier: Apache-2.0

universe u v

namespace BdmtvSplitCartan13
namespace Stage4
open scoped Polynomial Classical
open Stage2
private instance fact13_nanti (F:Type*) [Field F] [CharZero F]:Fact ((13:F)≠0) :=
  ⟨by norm_num⟩
def ipEval {R:Type*} [CommRing R]:List ℤ->R->R
  | [],_=>0
  | c :: cs,t=>(c:R)+t*ipEval cs t
noncomputable def ipToPoly (R:Type*) [CommRing R]:List ℤ->Polynomial R
  | []=>0
  | c :: cs=>Polynomial.C (c:R)+Polynomial.X*ipToPoly R cs
private def ipAdd:List ℤ->List ℤ->List ℤ
  | [],b=>b | a,[]=>a | a :: as,b :: bs=>(a+b) :: ipAdd as bs
private def ipScale (k:ℤ) (a:List ℤ):List ℤ:=a.map (k*·)
private def ipMul:List ℤ->List ℤ->List ℤ
  | [],_=>[] | a :: as,b=>ipAdd (ipScale a b) (0 :: ipMul as b)
private def ipTrim:List ℤ->List ℤ
  | []=>[] | a :: as=>match ipTrim as with | []=>if a=0 then [] else [a] | t=>a :: t
private lemma ipEval_map {R S:Type*} [CommRing R] [CommRing S] (f:R →+* S) (p:List ℤ) (t:R) :
    f (ipEval p t)=ipEval p (f t):=by
  induction p with | nil=>simp[ipEval] | cons c cs ih=>simp[ipEval,ih]
private lemma ipEval_add {R:Type*} [CommRing R] (a b:List ℤ) (t:R) :
    ipEval (ipAdd a b) t=ipEval a t+ipEval b t:=by
  induction a generalizing b with
  | nil=>simp[ipAdd,ipEval]
  | cons x xs ih=>cases b with | nil=>simp[ipAdd,ipEval] | cons y ys=>simp[ipAdd,ipEval,ih];ring
private lemma ipEval_scale {R:Type*} [CommRing R] (k:ℤ) (a:List ℤ) (t:R) :
    ipEval (ipScale k a) t=(k:R)*ipEval a t:=by
  induction a with
  | nil=>simp[ipScale,ipEval]
  | cons x xs ih=>simp only[ipScale,List.map_cons,ipEval,Int.cast_mul];rw[←ipScale,ih];ring
private lemma ipEval_mul {R:Type*} [CommRing R] (a b:List ℤ) (t:R) :
    ipEval (ipMul a b) t=ipEval a t*ipEval b t:=by
  induction a with | nil=>simp[ipMul,ipEval] | cons x xs ih=>simp[ipMul,ipEval,ipEval_add,ipEval_scale,ih];ring
private lemma ipEval_trim {R:Type*} [CommRing R] (a:List ℤ) (t:R) :
    ipEval (ipTrim a) t=ipEval a t:=by
  induction a with
  | nil=>rfl
  | cons x xs ih =>
    rw[ipEval,←ih];dsimp only[ipTrim]
    cases ipTrim xs with
    | nil=>by_cases hx:x=0 <;> simp[ipEval,hx]
    | cons y ys=>rfl
private lemma ipEval_take_zero {R:Type*} [CommRing R] :
    ∀ (k:ℕ) (p:List ℤ) (t:R),p.take k=List.replicate k 0->ipEval p t=t^k*ipEval (p.drop k) t
  | 0,_,_,_=>by simp
  | k+1,[],_,h=>by simp at h
  | k+1,c :: cs,t,h=>by
    simp only[List.take_succ_cons,List.replicate_succ,List.cons.injEq] at h;rw[h.1,ipEval,Int.cast_zero,zero_add,ipEval_take_zero k cs t h.2,List.drop_succ_cons,pow_succ'];ring
private lemma ipEval_eq_eval₂ {R:Type*} [CommRing R] (p:List ℤ) (t:R) :
    ipEval p t=Polynomial.eval₂ (Int.castRingHom R) t (ipToPoly ℤ p):=by
  induction p with
  | nil=>simp[ipEval,ipToPoly]
  | cons c cs ih =>
    rw[ipEval,ipToPoly,Polynomial.eval₂_add,Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,←ih];simp
private lemma ipToPoly_map {R:Type*} [CommRing R] (p:List ℤ) :
    (ipToPoly ℤ p).map (Int.castRingHom R)=ipToPoly R p:=by
  induction p with | nil=>simp[ipToPoly] | cons c cs ih=>simp[ipToPoly,ih]
private lemma ipToPoly_map_zmod {p:ℕ} (cs:List ℤ) :
    (ipToPoly ℤ cs).map (Int.castRingHom (ZMod p))=listToPolyZ (cs.map (Int.cast:ℤ->ZMod p)):=by
  induction cs with | nil=>simp[ipToPoly,listToPolyZ] | cons c cs ih=>simp[ipToPoly,listToPolyZ,ih]
private lemma ipToPoly_coeff (cs:List ℤ):∀ k:ℕ,(ipToPoly ℤ cs).coeff k=cs.getD k 0:=by
  induction cs with
  | nil=>intro k;simp[ipToPoly]
  | cons c cs ih =>
    intro k;cases k with
    | zero=>simp[ipToPoly]
    | succ m=>simp only[ipToPoly,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_X_mul,ih m];simp
private lemma ipToPoly_natDegree_le (cs:List ℤ):(ipToPoly ℤ cs).natDegree<= cs.length-1:=by
  induction cs with
  | nil=>simp[ipToPoly]
  | cons c cs ih =>
    cases cs with
    | nil=>simp[ipToPoly]
    | cons d ds =>
      change (Polynomial.C c+Polynomial.X*ipToPoly ℤ (d :: ds)).natDegree<= (d :: ds).length;have h1:(Polynomial.C c:Polynomial ℤ).natDegree=0:=Polynomial.natDegree_C c
      have h2:(Polynomial.X*ipToPoly ℤ (d :: ds)).natDegree<= 1+(ipToPoly ℤ (d :: ds)).natDegree :=
        Polynomial.natDegree_mul_le.trans (by rw[Polynomial.natDegree_X])
      have hle:=(Polynomial.natDegree_add_le (Polynomial.C c) (Polynomial.X*ipToPoly ℤ (d :: ds))).trans
        (max_le (by omega) h2)
      simp only[List.length_cons,Nat.add_sub_cancel] at ih ⊢;omega
private instance factPrime41_nanti:Fact (Nat.Prime 41):=⟨by decide⟩
private lemma rat_irred_of_mod41 (cs:List ℤ) (c41:List (ZMod 41)) (u:ZMod 41) (hu:u≠0)
    (hlast_ne:cs.getD (cs.length-1) 0≠0)
    (hprim_gcd:Int.gcd (cs.getD 0 0) (cs.getD (cs.length-1) 0)=1)
    (hlc41:((cs.getD (cs.length-1) 0:ℤ):ZMod 41)≠0)
    (hmap41:cs.map (Int.cast:ℤ->ZMod 41)=c41.map (u*·))
    (hirr41:Irreducible (listToPolyZ c41)) :
    Irreducible (ipToPoly ℚ cs)/\(ipToPoly ℚ cs).natDegree=cs.length-1/\((ipToPoly ℤ cs).map (Int.castRingHom (ZMod 41))).natDegree=(ipToPoly ℤ cs).natDegree:=by
  have hdegZ:(ipToPoly ℤ cs).natDegree=cs.length-1 :=
    le_antisymm (ipToPoly_natDegree_le cs)
      (Polynomial.le_natDegree_of_ne_zero (by rw[ipToPoly_coeff];exact hlast_ne))
  have hprim:(ipToPoly ℤ cs).IsPrimitive:=fun r ⟨q,hq⟩=>by
    have h0:=congrArg (fun p=>p.coeff 0) hq;rw[Polynomial.coeff_C_mul,ipToPoly_coeff] at h0
    have hd:=congrArg (fun p=>p.coeff (cs.length-1)) hq;rw[Polynomial.coeff_C_mul,ipToPoly_coeff] at hd
    have h1:(r.natAbs:ℕ) ∣ Int.gcd (cs.getD 0 0) (cs.getD (cs.length-1) 0) :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ⟨q.coeff 0,h0⟩) (Int.natAbs_dvd_natAbs.mpr ⟨q.coeff (cs.length-1),hd⟩)
    rw[hprim_gcd] at h1;exact Int.isUnit_iff_natAbs_eq.mpr (Nat.eq_one_of_dvd_one h1)
  have hlc:((ipToPoly ℤ cs).leadingCoeff:ZMod 41)≠0:=by
    rw[Polynomial.leadingCoeff,hdegZ,ipToPoly_coeff];exact hlc41
  have hsc:∀ l:List (ZMod 41),listToPolyZ (l.map (u*·))=Polynomial.C u*listToPolyZ l:=fun l=>by
    induction l with | nil=>simp[listToPolyZ] | cons a as ih=>simp[listToPolyZ,ih];ring
  have hirrZ41:Irreducible ((ipToPoly ℤ cs).map (Int.castRingHom (ZMod 41))):=by
    rw[ipToPoly_map_zmod,hmap41,hsc];exact (associated_unit_mul_left (listToPolyZ c41) (Polynomial.C u) ((isUnit_iff_ne_zero.mpr hu).map Polynomial.C)).irreducible_iff.mpr hirr41
  have hirrQ:Irreducible (ipToPoly ℚ cs):=by
    rw[←ipToPoly_map (R:=ℚ)];exact rat_irreducible_of_mod_p (ipToPoly ℤ cs) hprim hlc hirrZ41
  have hdegQ:(ipToPoly ℚ cs).natDegree=cs.length-1:=by
    rw[←ipToPoly_map (R:=ℚ),Polynomial.natDegree_map_eq_of_injective Int.cast_injective,hdegZ]
  have hdeg41:((ipToPoly ℤ cs).map (Int.castRingHom (ZMod 41))).natDegree=(ipToPoly ℤ cs).natDegree :=
    le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero (by rw[Polynomial.coeff_map];exact hlc))
  exact ⟨hirrQ,hdegQ,hdeg41⟩
def b0Vec:Fin 18->ℤ:=![0,0,0,0,0,16,8,0,-32,27,-76,29,16,-35,103,-135,160,-96]
def B0_V5 (F:Type*) [CommRing F]:V 5 F:=mkV5 (fun i=>(b0Vec i:F))
lemma B0_V5_ne_zero {F:Type*} [Field F] [CharZero F]:B0_V5 F≠0:=fun h0=>by
  have:=congrFun h0 ⟨(0,0,5),by decide⟩
  simp only[B0_V5,mkV5,b0Vec,Pi.zero_apply] at this;norm_num at this
private def p0Z17L:List ℤ :=
  [0,0,1,-1,3,-8,23,-72,228,-751,2511,-8560,29545,-103199,363857,-1293633,4632024,-16689773]
private def ipQF17Of (z1:List ℤ):List ℤ :=
  let z2:=ipMul z1 z1;let z3:=ipMul z2 z1;let z4:=ipMul z2 z2;let t1:List ℤ:=[0,1];let t2:List ℤ:=[0,0,1];let t3:List ℤ:=[0,0,0,1]
  ipAdd (ipAdd (ipAdd z1 (ipScale (-1) t2)) (ipAdd (ipScale (-3) z2) t3))
    (ipAdd (ipAdd (ipScale 2 (ipMul t1 z2)) z3) (ipAdd (ipMul t2 z2) (ipAdd (ipScale (-3) (ipMul t1 z3)) z4)))
private def ipB017Of (z1:List ℤ):List ℤ :=
  let z2:=ipMul z1 z1;let z3:=ipMul z2 z1;let z4:=ipMul z2 z2;let z5:=ipMul z4 z1;let t1:List ℤ:=[0,1];let t2:List ℤ:=[0,0,1];let t3:List ℤ:=[0,0,0,1];let t4:List ℤ:=[0,0,0,0,1];let t5:List ℤ:=[0,0,0,0,0,1]
  ipAdd (ipAdd (ipScale 16 (ipMul t1 z2)) (ipScale 8 z3))
    (ipAdd (ipAdd (ipScale (-32) (ipMul t3 z1)) (ipScale 27 (ipMul t2 z2)))
      (ipAdd (ipAdd (ipScale (-76) (ipMul t1 z3)) (ipScale 29 z4))
        (ipAdd (ipAdd (ipScale 16 t5) (ipScale (-35) (ipMul t4 z1)))
          (ipAdd (ipAdd (ipScale 103 (ipMul t3 z2)) (ipScale (-135) (ipMul t2 z3)))
            (ipAdd (ipScale 160 (ipMul t1 z4)) (ipScale (-96) z5))))))
private def ipQF17:List ℤ:=ipQF17Of p0Z17L
private def ipB017:List ℤ:=ipB017Of p0Z17L
private lemma ipEval_ipQF17Of {R:Type*} [CommRing R] (z1:List ℤ) (t:R) :
    ipEval (ipQF17Of z1) t=qfPoly 1 t (ipEval z1 t):=by
  simp only[ipQF17Of,ipEval_add,ipEval_scale,ipEval_mul,ipEval,qfPoly];ring
private lemma ipEval_ipB017Of {R:Type*} [CommRing R] (z1:List ℤ) (t:R) :
    ipEval (ipB017Of z1) t=evalDeg5 b0Vec 1 t (ipEval z1 t):=by
  simp only[ipB017Of,ipEval_add,ipEval_scale,ipEval_mul,ipEval,evalDeg5,b0Vec,mon5Val,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero];ring
private lemma ip_z17_checks :
    ipQF17.take 18=List.replicate 18 0/\ipB017.take 16=List.replicate 16 0:=by decide +kernel
private lemma evalDeg5_b0_sub {R:Type*} [CommRing R] (t z z0:R) :
    evalDeg5 b0Vec 1 t z-evalDeg5 b0Vec 1 t z0=(z-z0)*(16*t*(z+z0)+8*(z^2+z*z0+z0^2)-32*t^3+27*t^2*(z+z0)-76*t*(z^2+z*z0+z0^2)+29*(z^3+z^2*z0+z*z0^2+z0^3)-35*t^4+103*t^3*(z+z0)-135*t^2*(z^2+z*z0+z0^2)+160*t*(z^3+z^2*z0+z*z0^2+z0^3)-96*(z^4+z^3*z0+z^2*z0^2+z*z0^3+z0^4)):=by
  simp only[evalDeg5,b0Vec,mon5Val,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero];ring
lemma b0_ord_P0_ge_16:(16:ℤ)<= divHom 5 (B0_V5 ℚ) B0_V5_ne_zero (ptPlace (P0_pt ℚ)):=by
  rw[ptPlace_P0];refine divHom_ge_of_chartX B0_V5_ne_zero (by rw[H_Z_apply_P0,ordAt_inf_affXK_P0]) ?_
  set v:Place ℚ:=Place.inf .P0;set t:QfFuncField ℚ:=affYK ℚ / affXK ℚ;set z:QfFuncField ℚ:=1/affXK ℚ
  have ht1:HasOrdGe v t 1:=fun h=>by
    have hu:Units.mk0 t h=Units.mk0 (affYK ℚ) (affYK_ne_zero ℚ)/Units.mk0 (affXK ℚ) (affXK_ne_zero ℚ):=Units.ext rfl;rw[hu,ordAt_div,ordAt_inf_affYK ℚ .P0,ordAt_inf_affXK_P0 ℚ];norm_num
  have hz1:HasOrdGe v z 1:=fun h=>by
    have hu:Units.mk0 z h=(Units.mk0 (affXK ℚ) (affXK_ne_zero ℚ))⁻¹:=Units.ext (one_div _);rw[hu,ordAt_inv,ordAt_inf_affXK_P0 ℚ];norm_num
  let tR:placeValRing v:=⟨t,mem_valRing_of_HasOrdGe (ht1.mono (by omega))⟩
  let zR:placeValRing v:=⟨z,mem_valRing_of_HasOrdGe (hz1.mono (by omega))⟩
  let z0R:placeValRing v:=ipEval p0Z17L tR;have hsub_ip:∀ p:List ℤ,(ipEval p tR).val=ipEval p t:=fun p=>ipEval_map (placeValRing v).subtype p tR
  have hz0_eq:z0R.val=ipEval p0Z17L t:=hsub_ip p0Z17L
  have hz0_1:HasOrdGe v z0R.val 1:=by
    rw[hz0_eq,ipEval_take_zero 2 p0Z17L t (by decide),←hsub_ip (p0Z17L.drop 2)]
    exact ((ht1.pow 2).mul_zero_right (HasOrdGe.of_valRing _)).mono (by omega)
  have hQz0:HasOrdGe v (qfPoly 1 t z0R.val) 18:=by
    rw[hz0_eq,←ipEval_ipQF17Of p0Z17L t,show ipQF17Of p0Z17L=ipQF17 from rfl,ipEval_take_zero 18 ipQF17 t ip_z17_checks.1,←hsub_ip (ipQF17.drop 18)];exact (ht1.pow 18).mul_zero_right (HasOrdGe.of_valRing _)
  have hz_sub:HasOrdGe v (z-z0R.val) 18 :=
    HasOrdGe_z_sub_of_dz (qfPoly_chartX ℚ) 0 0 (by unfold qfDz;norm_num)
      (by rw[map_zero,sub_zero];exact ht1) (by rw[map_zero,sub_zero];exact hz1)
      (by rw[map_zero,sub_zero];exact hz0_1) hQz0
  have hB0_16:HasOrdGe v (evalDeg5 b0Vec 1 t z0R.val) 16:=by
    rw[hz0_eq,←ipEval_ipB017Of p0Z17L t,show ipB017Of p0Z17L=ipB017 from rfl,ipEval_take_zero 16 ipB017 t ip_z17_checks.2,←hsub_ip (ipB017.drop 16)];exact (ht1.pow 16).mul_zero_right (HasOrdGe.of_valRing _)
  have hev_eq:∀ f:ℚ →+* QfFuncField ℚ,evalV 5 (mapV 5 f (B0_V5 ℚ)) 1 t z=evalDeg5 b0Vec 1 t z:=fun f=>by
    rw[B0_V5,mapV_mkV5,evalV_mkV5,evalDeg5];refine Finset.sum_congr rfl fun i _=>by simp
  rw[hev_eq _,show evalDeg5 b0Vec 1 t z=evalDeg5 b0Vec 1 t z0R.val+(evalDeg5 b0Vec 1 t z-evalDeg5 b0Vec 1 t z0R.val) by ring,evalDeg5_b0_sub]
  let remR:placeValRing v :=
    16*tR*(zR+z0R)+8*(zR^2+zR*z0R+z0R^2)-32*tR^3+27*tR^2*(zR+z0R)-76*tR*(zR^2+zR*z0R+z0R^2)+29*(zR^3+zR^2*z0R+zR*z0R^2+z0R^3)-35*tR^4+103*tR^3*(zR+z0R)-135*tR^2*(zR^2+zR*z0R+z0R^2)+160*tR*(zR^3+zR^2*z0R+zR*z0R^2+z0R^3)-96*(zR^4+zR^3*z0R+zR^2*z0R^2+zR*z0R^3+z0R^4)
  have hrem_val:remR.val =
      16*t*(z+z0R.val)+8*(z^2+z*z0R.val+z0R.val^2)-32*t^3+27*t^2*(z+z0R.val)-76*t*(z^2+z*z0R.val+z0R.val^2)+29*(z^3+z^2*z0R.val+z*z0R.val^2+z0R.val^3)-35*t^4+103*t^3*(z+z0R.val)-135*t^2*(z^2+z*z0R.val+z0R.val^2)+160*t*(z^3+z^2*z0R.val+z*z0R.val^2+z0R.val^3)-96*(z^4+z^3*z0R.val+z^2*z0R.val^2+z*z0R.val^3+z0R.val^4):=by
    change (placeValRing v).subtype remR=_;simp only[remR,map_add,map_sub,map_mul,map_pow,map_ofNat];rfl
  rw[←hrem_val];exact hB0_16.add ((hz_sub.mono (by omega)).mul_zero_right (HasOrdGe.of_valRing remR))
def f1Vec:Fin 18->ℤ :=
  ![-175,1014,-1112,-4746,11187,-13466,4988,4587,-318,-10609,16242,-6579,0,-2848,4961,-3667,-515,1176]
def F1_V5 (F:Type*) [CommRing F]:V 5 F:=mkV5 (fun i=>(f1Vec i:F))
lemma F1_V5_ne_zero {F:Type*} [Field F] [CharZero F]:F1_V5 F≠0:=fun h0=>by
  have:=congrFun h0 ⟨(5,0,0),by decide⟩
  simp only[F1_V5,mkV5,f1Vec,Pi.zero_apply] at this;norm_num at this
def p3L:List ℤ:=[-7,16,-16,6]
def p4L:List ℤ:=[129859,-188661,113271,-97184,44800]
def p12L:List ℤ:=[-40,-596,10370,-61223,201710,-425636,609407,-605708,417950,-195849,59190,-10368,801]
private def c2L:List ℤ:=[1488,-3779,1623,3088,-3701,1364,-175]
private def c1L:List ℤ:=[-4654,13061,-11489,2678,-833,2512,-1189,175]
private def c0L:List ℤ:=[2576,-8107,10071,-6106,3056,-1714,175]
private def lc2L:List ℤ:=[190,-1724,5132,-8163,10313,-9692,5415,-1539,175]
private def AsL:List ℤ:=[-734684,4474818,-4600166,-35629324,159832445,-332126404,424631880,-357821089,200387466,-72550975,15894477,-1832623,75600]
private def BsL:List ℤ:=[1724704,-11907382,25953955,9499839,-158913509,361849629,-436091138,307357985,-113479953,5761188,12115983,-4372922,498400]
private def qF1_2L:List ℤ:=[-175]
private def qF1_1L:List ℤ:=[-525,1014,-175]
private def qF1_0L:List ℤ:=[-1400,3392,-2162,1189,-175]
lemma p3Q_irred:Irreducible (ipToPoly ℚ p3L)/\(ipToPoly ℚ p3L).natDegree=3/\((ipToPoly ℤ p3L).map (Int.castRingHom (ZMod 41))).natDegree=(ipToPoly ℤ p3L).natDegree :=
  rat_irred_of_mod41 p3L h3_41L 6 (by decide) (by decide) (by decide) (by decide) (by decide) h3_41_irred
lemma p4Q_irred:Irreducible (ipToPoly ℚ p4L)/\(ipToPoly ℚ p4L).natDegree=4/\((ipToPoly ℤ p4L).map (Int.castRingHom (ZMod 41))).natDegree=(ipToPoly ℤ p4L).natDegree :=
  rat_irred_of_mod41 p4L g4_41L 28 (by decide) (by decide) (by decide) (by decide) (by decide) g4_41_irred
lemma p12Q_irred:Irreducible (ipToPoly ℚ p12L)/\(ipToPoly ℚ p12L).natDegree=12/\((ipToPoly ℤ p12L).map (Int.castRingHom (ZMod 41))).natDegree=(ipToPoly ℤ p12L).natDegree :=
  rat_irred_of_mod41 p12L h12_41L 22 (by decide) (by decide) (by decide) (by decide) (by decide) h12_41_irred
private lemma sylv_id1 {R:Type*} [CommRing R] (x y:R) :
    evalDeg5 f1Vec x y 1-(ipEval qF1_2L y*x^2+ipEval qF1_1L y*x+ipEval qF1_0L y)*qfPoly x y 1 =
      ipEval c2L y*x^2+ipEval c1L y*x+ipEval c0L y:=by
  simp only[evalDeg5,f1Vec,mon5Val,qfPoly,qF1_2L,qF1_1L,qF1_0L,c2L,c1L,c0L,ipEval,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero];ring
private lemma sylv_id2 {R:Type*} [CommRing R] (x y:R) :
    (ipEval c2L y)^2*qfPoly x y 1-(ipEval c2L y*x+ipEval lc2L y)*(ipEval c2L y*x^2+ipEval c1L y*x+ipEval c0L y) =
      ipEval AsL y*x+ipEval BsL y:=by
  simp only[qfPoly,c2L,c1L,c0L,lc2L,AsL,BsL,ipEval];ring
private lemma sylv_id3_list :
    ipTrim (ipAdd (ipAdd (ipMul c2L (ipMul BsL BsL)) (ipScale (-1) (ipMul c1L (ipMul AsL BsL))))
      (ipAdd (ipMul c0L (ipMul AsL AsL)) (ipMul (ipMul c2L c2L) (ipMul p3L (ipMul p4L p12L)))))=[]:=by
  decide +kernel
private lemma sylv_id3 {R:Type*} [CommRing R] (y:R) :
    ipEval c2L y*(ipEval BsL y)^2-ipEval c1L y*ipEval AsL y*ipEval BsL y+ipEval c0L y*(ipEval AsL y)^2=-(ipEval c2L y)^2*ipEval p3L y*ipEval p4L y*ipEval p12L y:=by
  have h0:=congrArg (fun l=>ipEval l y) sylv_id3_list
  rw[ipEval_trim] at h0;simp only[ipEval_add,ipEval_scale,ipEval_mul,ipEval] at h0;linear_combination h0
private lemma ipEval_ne_zero_of_bez41 (pL gL uL vL:List ℤ)
    (hp_ne:ipToPoly ℤ pL≠0)
    (hdeg41:((ipToPoly ℤ pL).map (Int.castRingHom (ZMod 41))).natDegree=(ipToPoly ℤ pL).natDegree)
    (hbez_eq:listToPolyZ ((ipAdd (ipMul uL pL) (ipMul vL gL)).map (Int.cast:ℤ->ZMod 41))=1)
    {F:Type*} [Field F] [CharZero F] {y:F} (hp0:ipEval pL y=0) :
    ipEval gL y≠0:=by
  have hmp:∀ a b:List ℤ,listToPolyZ ((ipAdd a b).map (Int.cast:ℤ->ZMod 41)) =
        listToPolyZ (a.map (Int.cast:ℤ->ZMod 41))+listToPolyZ (b.map (Int.cast:ℤ->ZMod 41)):=fun a b=>by
    induction a generalizing b with
    | nil=>simp[ipAdd,listToPolyZ]
    | cons x xs ih=>cases b with | nil=>simp[ipAdd,listToPolyZ] | cons w ws=>simp[ipAdd,listToPolyZ,ih];ring
  have hms:∀ (k:ℤ) (a:List ℤ),listToPolyZ ((ipScale k a).map (Int.cast:ℤ->ZMod 41)) =
        Polynomial.C (k:ZMod 41)*listToPolyZ (a.map (Int.cast:ℤ->ZMod 41)):=fun k a=>by
    induction a with
    | nil=>simp[ipScale,listToPolyZ]
    | cons x xs ih=>simp only[ipScale,List.map_cons,Int.cast_mul,listToPolyZ,map_mul];rw[←ipScale,ih];ring
  have hmm:∀ a b:List ℤ,listToPolyZ ((ipMul a b).map (Int.cast:ℤ->ZMod 41)) =
        listToPolyZ (a.map (Int.cast:ℤ->ZMod 41))*listToPolyZ (b.map (Int.cast:ℤ->ZMod 41)):=fun a b=>by
    induction a with
    | nil=>simp[ipMul,listToPolyZ]
    | cons x xs ih=>simp only[ipMul,hmp,hms,List.map_cons,Int.cast_zero,listToPolyZ,map_zero,zero_add,ih];ring
  have hbez':listToPolyZ (uL.map (Int.cast:ℤ->ZMod 41))*(ipToPoly ℤ pL).map (Int.castRingHom (ZMod 41))+listToPolyZ (vL.map (Int.cast:ℤ->ZMod 41))*(ipToPoly ℤ gL).map (Int.castRingHom (ZMod 41))=1:=by
    rw[ipToPoly_map_zmod,ipToPoly_map_zmod,←hmm,←hmm,←hmp];exact hbez_eq
  rcases coprime_of_mod_p_bezout 41 (ipToPoly ℤ pL) (ipToPoly ℤ gL) hp_ne hdeg41 _ _ hbez' y with h1 | h2
  · exact absurd (ipEval_eq_eval₂ pL y▸hp0) h1
  · rwa[ipEval_eq_eval₂]
private lemma listToPolyZ_eq_one_of_list {l:List (ZMod 41)}
    (h:l.reverse.dropWhile (·=0)=[1]):listToPolyZ l=1:=by
  have hcat:∀ u:List (ZMod 41),listToPolyZ (u ++ [0])=listToPolyZ u:=fun u=>by
    induction u with | nil=>simp[listToPolyZ] | cons a as ihu=>simp[listToPolyZ,ihu]
  induction l using List.reverseRecOn with
  | nil=>simp at h
  | append_singleton xs x ih =>
    rw[List.reverse_append,List.reverse_singleton,List.singleton_append] at h
    by_cases hx:x=0
    · subst hx;simp only[List.dropWhile_cons,decide_true,ite_true] at h;rw[hcat];exact ih h
    · simp only[List.dropWhile_cons,decide_eq_false hx,Bool.false_eq_true,ite_false,List.cons.injEq] at h
      have hx1:x=1:=h.1;subst hx1;have hxs:xs=[]:=List.reverse_eq_nil_iff.mp h.2;subst hxs;simp[listToPolyZ]
private lemma adjoinRoot_ipEval_eq_zero (pL:List ℤ) (hirr:Irreducible (ipToPoly ℚ pL)) :
    letI:Fact (Irreducible (ipToPoly ℚ pL)):=⟨hirr⟩
    ipEval pL (AdjoinRoot.root (ipToPoly ℚ pL))=0:=by
  let:Fact (Irreducible (ipToPoly ℚ pL)):=⟨hirr⟩;let L:=AdjoinRoot (ipToPoly ℚ pL)
  have hrt:Polynomial.eval₂ (algebraMap ℚ L) (AdjoinRoot.root (ipToPoly ℚ pL)) (ipToPoly ℚ pL)=0 :=
    AdjoinRoot.eval₂_root (ipToPoly ℚ pL)
  rw[ipEval_eq_eval₂]
  have h1:Polynomial.eval₂ (Int.castRingHom L) (AdjoinRoot.root (ipToPoly ℚ pL)) (ipToPoly ℤ pL) =
      Polynomial.eval₂ (algebraMap ℚ L) (AdjoinRoot.root (ipToPoly ℚ pL)) ((ipToPoly ℤ pL).map (Int.castRingHom ℚ)):=by
    rw[Polynomial.eval₂_map];congr 1
  rw[h1,ipToPoly_map];exact hrt
private def HasSylvPlace (pL:List ℤ) (hirr:Irreducible (ipToPoly ℚ pL)):Prop :=
  letI:Fact (Irreducible (ipToPoly ℚ pL)):=⟨hirr⟩
  let L:=AdjoinRoot (ipToPoly ℚ pL);let y0:L:=AdjoinRoot.root (ipToPoly ℚ pL);let x0:L:=-ipEval BsL y0/ipEval AsL y0
  ∃ (hQ:qfPoly x0 y0 1=0) (hsurj:Function.Surjective (evAffPtAlg (F:=ℚ) x0 y0 hQ)),letI:FiniteDimensional ℚ L:=PowerBasis.finite (AdjoinRoot.powerBasis hirr.ne_zero)
    let v:Place ℚ:=mkFinPlaceOfSurjAlgHom (evAffPtAlg (F:=ℚ) x0 y0 hQ) hsurj
    placeDeg v=(ipToPoly ℚ pL).natDegree/\v∈(divHom 5 (F1_V5 ℚ) F1_V5_ne_zero).support
private lemma mkSylvesterPlace (pL:List ℤ) (hirr:Irreducible (ipToPoly ℚ pL))
    (hdiv:∀ {L:Type} [Field L] (y:L),ipEval pL y=0->ipEval p3L y*ipEval p4L y*ipEval p12L y=0)
    (hAs:∀ {L:Type} [Field L] [CharZero L] (y:L),ipEval pL y=0->ipEval AsL y≠0)
    (hc2:∀ {L:Type} [Field L] [CharZero L] (y:L),ipEval pL y=0->ipEval c2L y≠0) :
    HasSylvPlace pL hirr:=by
  let:Fact (Irreducible (ipToPoly ℚ pL)):=⟨hirr⟩;let L:=AdjoinRoot (ipToPoly ℚ pL);let:FiniteDimensional ℚ L:=PowerBasis.finite (AdjoinRoot.powerBasis hirr.ne_zero);have:CharZero L:=charZero_of_injective_algebraMap (algebraMap ℚ L).injective;let y0:L:=AdjoinRoot.root (ipToPoly ℚ pL);have hp0:ipEval pL y0=0:=adjoinRoot_ipEval_eq_zero pL hirr;have hAs0:ipEval AsL y0≠0:=hAs y0 hp0;have hc20:ipEval c2L y0≠0:=hc2 y0 hp0
  let x0:L:=-ipEval BsL y0/ipEval AsL y0;have hlin:ipEval AsL y0*x0+ipEval BsL y0=0:=by dsimp only[x0];rw[mul_div_cancel₀ _ hAs0];ring
  have hrem0:ipEval c2L y0*x0^2+ipEval c1L y0*x0+ipEval c0L y0=0:=by
    have h1:=sylv_id3 y0;have h0:=hdiv y0 hp0
    have h1':ipEval c2L y0*(ipEval BsL y0)^2-ipEval c1L y0*ipEval AsL y0*ipEval BsL y0+ipEval c0L y0*(ipEval AsL y0)^2=0:=by
      linear_combination h1-(ipEval c2L y0)^2*h0
    have h2:(ipEval AsL y0)^2*(ipEval c2L y0*x0^2+ipEval c1L y0*x0+ipEval c0L y0) =
        ipEval c2L y0*(ipEval BsL y0)^2-ipEval c1L y0*ipEval AsL y0*ipEval BsL y0+ipEval c0L y0*(ipEval AsL y0)^2:=by
      have hx:ipEval AsL y0*x0=-ipEval BsL y0:=by linear_combination hlin
      linear_combination (ipEval c2L y0*(ipEval AsL y0*x0-ipEval BsL y0)+ipEval c1L y0*ipEval AsL y0)*hx
    rw[h1'] at h2;exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hAs0)
  have hQ0:qfPoly x0 y0 1=0:=by
    have h2:=sylv_id2 x0 y0;rw[hrem0,hlin,mul_zero,sub_zero] at h2;exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hc20)
  have hF10:evalDeg5 f1Vec x0 y0 1=0:=by
    have h1:=sylv_id1 x0 y0;rw[hQ0,hrem0,mul_zero,sub_zero] at h1;exact h1
  have hsurj:Function.Surjective (evAffPtAlg (F:=ℚ) x0 y0 hQ0):=fun w=>by
    obtain ⟨p,rfl⟩:=AdjoinRoot.mk_surjective w
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw[map_add];rcases ihp with ⟨a,ha⟩;rcases ihq with ⟨b,hb⟩;exact ⟨a+b,by rw[map_add,ha,hb]⟩
    | monomial n c =>
      rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
      exact ⟨algebraMap ℚ (QfAffRing ℚ) c*(affY ℚ)^n,by
        rw[map_mul,map_pow,AlgHom.commutes,evAffPtAlg_affY];rfl⟩
  refine ⟨hQ0,hsurj,?_,?_⟩
  · rw[placeDeg_mkFinPlaceOfSurjAlgHom]
    let hpb:=AdjoinRoot.powerBasis hirr.ne_zero;rw[hpb.finrank,AdjoinRoot.powerBasis_dim]
  · refine mem_support_divHom_mkFinPlace hQ0 hsurj F1_V5_ne_zero ?_
    rw[F1_V5,mapV_mkV5,evalV_mkV5,show ∑ i:Fin 18,algebraMap ℚ L (f1Vec i:ℚ)*mon5Val x0 y0 1 i =
      evalDeg5 f1Vec x0 y0 1 from Finset.sum_congr rfl fun i _=>by simp]
    exact hF10
private lemma bez41_As_c2 :
    ((ipAdd (ipMul [40,12,19,24,30,13,28,23,37,13,20,10] p3L) (ipMul [34,2,15] AsL)).map (Int.cast:ℤ->ZMod 41)).reverse.dropWhile (·=0)=[1]/\((ipAdd (ipMul [25,28,13,9,33,30] p3L) (ipMul [1,28,35] c2L)).map (Int.cast:ℤ->ZMod 41)).reverse.dropWhile (·=0)=[1]/\((ipAdd (ipMul [22,35,8,0,7,30,1,17,27,15,29,3] p4L) (ipMul [28,31,33,21] AsL)).map (Int.cast:ℤ->ZMod 41)).reverse.dropWhile (·=0)=[1] ∧
    ((ipAdd (ipMul [27,19,28,37,11,2] p4L) (ipMul [38,14,38,20] c2L)).map (Int.cast:ℤ->ZMod 41)).reverse.dropWhile (·=0)=[1]/\((ipAdd (ipMul [13,4,20,29,37,19,27,29,11,25,3,1] p12L) (ipMul [27,4,36,16,8,34,29,13,29,30,16,26] AsL)).map (Int.cast:ℤ->ZMod 41)).reverse.dropWhile (·=0)=[1] ∧
    ((ipAdd (ipMul [13,33,26,4,8,30] p12L) (ipMul [40,0,26,28,32,14,34,31,20,18,30,19] c2L)).map (Int.cast:ℤ->ZMod 41)).reverse.dropWhile (·=0)=[1]:=by
  decide +kernel
private lemma ipToPoly_ne_zero_of_getD (cs:List ℤ) (k:ℕ) (hk:cs.getD k 0≠0):ipToPoly ℤ cs≠0 :=
  fun h0=>hk (by have:=congrArg (fun p=>p.coeff k) h0;rwa[ipToPoly_coeff,Polynomial.coeff_zero] at this)
private lemma mkU3_spec:HasSylvPlace p3L p3Q_irred.1 :=
  mkSylvesterPlace p3L p3Q_irred.1 (fun y h=>by rw[h,zero_mul,zero_mul])
    (fun y h=>ipEval_ne_zero_of_bez41 p3L AsL _ _ (ipToPoly_ne_zero_of_getD p3L 0 (by decide)) p3Q_irred.2.2 (listToPolyZ_eq_one_of_list bez41_As_c2.1) h)
    (fun y h=>ipEval_ne_zero_of_bez41 p3L c2L _ _ (ipToPoly_ne_zero_of_getD p3L 0 (by decide)) p3Q_irred.2.2 (listToPolyZ_eq_one_of_list bez41_As_c2.2.1) h)
private lemma mkV4_spec:HasSylvPlace p4L p4Q_irred.1 :=
  mkSylvesterPlace p4L p4Q_irred.1 (fun y h=>by rw[h,mul_zero,zero_mul])
    (fun y h=>ipEval_ne_zero_of_bez41 p4L AsL _ _ (ipToPoly_ne_zero_of_getD p4L 0 (by decide)) p4Q_irred.2.2 (listToPolyZ_eq_one_of_list bez41_As_c2.2.2.1) h)
    (fun y h=>ipEval_ne_zero_of_bez41 p4L c2L _ _ (ipToPoly_ne_zero_of_getD p4L 0 (by decide)) p4Q_irred.2.2 (listToPolyZ_eq_one_of_list bez41_As_c2.2.2.2.1) h)
private lemma mkU12_spec:HasSylvPlace p12L p12Q_irred.1 :=
  mkSylvesterPlace p12L p12Q_irred.1 (fun y h=>by rw[h,mul_zero])
    (fun y h=>ipEval_ne_zero_of_bez41 p12L AsL _ _ (ipToPoly_ne_zero_of_getD p12L 0 (by decide)) p12Q_irred.2.2 (listToPolyZ_eq_one_of_list bez41_As_c2.2.2.2.2.1) h)
    (fun y h=>ipEval_ne_zero_of_bez41 p12L c2L _ _ (ipToPoly_ne_zero_of_getD p12L 0 (by decide)) p12Q_irred.2.2 (listToPolyZ_eq_one_of_list bez41_As_c2.2.2.2.2.2) h)
private instance fact_p3Q_irred:Fact (Irreducible (ipToPoly ℚ p3L)):=⟨p3Q_irred.1⟩
private instance fact_p4Q_irred:Fact (Irreducible (ipToPoly ℚ p4L)):=⟨p4Q_irred.1⟩
private instance fact_p12Q_irred:Fact (Irreducible (ipToPoly ℚ p12L)):=⟨p12Q_irred.1⟩
private instance:FiniteDimensional ℚ (AdjoinRoot (ipToPoly ℚ p3L)):=PowerBasis.finite (AdjoinRoot.powerBasis p3Q_irred.1.ne_zero)
private instance:FiniteDimensional ℚ (AdjoinRoot (ipToPoly ℚ p4L)):=PowerBasis.finite (AdjoinRoot.powerBasis p4Q_irred.1.ne_zero)
private instance:FiniteDimensional ℚ (AdjoinRoot (ipToPoly ℚ p12L)):=PowerBasis.finite (AdjoinRoot.powerBasis p12Q_irred.1.ne_zero)
noncomputable def U3_F1:Place ℚ :=
  mkFinPlaceOfSurjAlgHom (evAffPtAlg (F:=ℚ) (L:=AdjoinRoot (ipToPoly ℚ p3L)) _ _ mkU3_spec.choose) mkU3_spec.choose_spec.choose
noncomputable def V_R4B0:Place ℚ :=
  mkFinPlaceOfSurjAlgHom (evAffPtAlg (F:=ℚ) (L:=AdjoinRoot (ipToPoly ℚ p4L)) _ _ mkV4_spec.choose) mkV4_spec.choose_spec.choose
noncomputable def U12_F1:Place ℚ :=
  mkFinPlaceOfSurjAlgHom (evAffPtAlg (F:=ℚ) (L:=AdjoinRoot (ipToPoly ℚ p12L)) _ _ mkU12_spec.choose) mkU12_spec.choose_spec.choose
lemma placeDeg_U3_F1:placeDeg U3_F1=3:=mkU3_spec.choose_spec.choose_spec.1.trans p3Q_irred.2.1
lemma placeDeg_V_R4B0:placeDeg V_R4B0=4:=mkV4_spec.choose_spec.choose_spec.1.trans p4Q_irred.2.1
lemma placeDeg_U12_F1:placeDeg U12_F1=12:=mkU12_spec.choose_spec.choose_spec.1.trans p12Q_irred.2.1
theorem divHom_F1_eq :
    divHom 5 (F1_V5 ℚ) F1_V5_ne_zero =
      Finsupp.single (ptPlace (P1_pt ℚ)) 1+Finsupp.single U3_F1 1+Finsupp.single V_R4B0 1+Finsupp.single U12_F1 1:=by
  have hP1:ptPlace (P1_pt ℚ)∈(divHom 5 (F1_V5 ℚ) F1_V5_ne_zero).support:=by
    rw[Finsupp.mem_support_iff]
    have hpos:0< divHom 5 (F1_V5 ℚ) F1_V5_ne_zero (ptPlace (P1_pt ℚ)) :=
      (divHom_ptPlace_pos_iff 5 _ F1_V5_ne_zero (0:ℚ) 1 0 (Or.inr (Or.inl one_ne_zero)) (by norm_num [qfPoly])).mpr (by
        rw[F1_V5,evalV_mkV5];simp[f1Vec,mon5Val,Fin.sum_univ_succ])
    omega
  have hU3:U3_F1∈(divHom 5 (F1_V5 ℚ) F1_V5_ne_zero).support:=mkU3_spec.choose_spec.choose_spec.2;have hV4:V_R4B0∈(divHom 5 (F1_V5 ℚ) F1_V5_ne_zero).support:=mkV4_spec.choose_spec.choose_spec.2;have hU12:U12_F1∈(divHom 5 (F1_V5 ℚ) F1_V5_ne_zero).support:=mkU12_spec.choose_spec.choose_spec.2;have hne:∀ u v:Place ℚ,placeDeg u≠placeDeg v->u≠v:=fun _ _ h heq=>h (congrArg placeDeg heq)
  have d1:=placeDeg_ptPlace (P1_pt ℚ);have d3:=placeDeg_U3_F1;have d4:=placeDeg_V_R4B0;have d12:=placeDeg_U12_F1
  have hle:Finsupp.single (ptPlace (P1_pt ℚ)) 1+Finsupp.single U3_F1 1+Finsupp.single V_R4B0 1+Finsupp.single U12_F1 1<= divHom 5 (F1_V5 ℚ) F1_V5_ne_zero:=fun w=>by
    have hnn:=divHom_nonneg 5 (F1_V5 ℚ) F1_V5_ne_zero w;simp only[Finsupp.zero_apply] at hnn;simp only[Finsupp.add_apply]
    by_cases hw1:w=ptPlace (P1_pt ℚ)
    · subst hw1;rw[Finsupp.single_eq_same,Finsupp.single_eq_of_ne (hne _ _ (by omega)),Finsupp.single_eq_of_ne (hne _ _ (by omega)),Finsupp.single_eq_of_ne (hne _ _ (by omega))]
      have:=Finsupp.mem_support_iff.mp hP1;omega
    · by_cases hw3:w=U3_F1
      · subst hw3;rw[Finsupp.single_eq_of_ne hw1,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (hne _ _ (by omega)),Finsupp.single_eq_of_ne (hne _ _ (by omega))]
        have:=Finsupp.mem_support_iff.mp hU3;omega
      · by_cases hw4:w=V_R4B0
        · subst hw4;rw[Finsupp.single_eq_of_ne hw1,Finsupp.single_eq_of_ne hw3,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (hne _ _ (by omega))]
          have:=Finsupp.mem_support_iff.mp hV4;omega
        · by_cases hw12:w=U12_F1
          · subst hw12;rw[Finsupp.single_eq_of_ne hw1,Finsupp.single_eq_of_ne hw3,Finsupp.single_eq_of_ne hw4,Finsupp.single_eq_same]
            have:=Finsupp.mem_support_iff.mp hU12;omega
          · rw[Finsupp.single_eq_of_ne hw1,Finsupp.single_eq_of_ne hw3,Finsupp.single_eq_of_ne hw4,Finsupp.single_eq_of_ne hw12];omega
  have hdeg:degDiv (Finsupp.single (ptPlace (P1_pt ℚ)) 1+Finsupp.single U3_F1 1+Finsupp.single V_R4B0 1+Finsupp.single U12_F1 1)=degDiv (divHom 5 (F1_V5 ℚ) F1_V5_ne_zero):=by
    rw[degDiv_divHom,map_add,map_add,map_add,degDiv_single,degDiv_single,degDiv_single,degDiv_single,d1,d3,d4,d12];norm_num
  exact (eq_of_le_of_degDiv_eq hle hdeg).symm
def nantiEntries:List (Fin 18 × Fin 18 × ℤ) :=
  [(0,5,2800),(0,6,1400),(0,8,-5600),(0,9,4725),(0,10,-13300),(0,11,5075),(0,12,2800),(0,13,-6125),(0,14,18025),(0,15,-23625),(0,16,28000),(0,17,-16800),(1,4,-11200),(1,5,-124),(1,6,-12137),(1,7,11200),(1,8,5148),(1,9,40347),(1,10,-3086),(1,11,1569),(1,12,-16224),(1,13,10290),(1,14,-46517),(1,15,24540),(1,16,-25390),(1,17,39419),(2,4,39696),(2,5,-28771),(2,6,34493),(2,7,-39696),(2,8,50675),(2,9,-219944),
   (2,10,170600),(2,11,-80905),(2,12,17792),(2,13,59496),(2,14,-80573),(2,15,268818),(2,16,-322078),(2,17,88007),(3,4,16048),(3,5,8127),(3,6,-45240),(3,7,-16048),(3,8,-68015),(3,9,118965),(3,10,-138848),(3,11,184827),(3,12,75936),(3,13,-173630),(3,14,342968),(3,15,-626925),(3,16,693983),(3,17,-342193),(4,5,-52471),(4,6,21805),(4,7,223968),(4,8,-178906),(4,9,521004),(4,10,-292271),(4,11,-108492),(4,12,-178992),(4,13,-7095),(4,14,-48620),
   (4,15,-171428),(4,16,222023),(4,17,155894),(5,6,63989),(5,7,-196448),(5,8,65175),(5,9,-355039),(5,10,51097),(5,11,134117),(5,12,215456),(5,13,-75022),(5,14,306246),(5,15,-312124),(5,16,363868),(5,17,-433784),(6,7,16468),(6,8,38616),(6,9,61223),(6,10,170766),(6,11,-131945),(6,12,-79808),(6,13,106372),(6,14,-310923),(6,15,400134),(6,16,-464938),(6,17,310935),(7,8,32720),(7,9,310723),(7,10,-376822),(7,11,11962),(7,12,-73392),(7,13,161153),
   (7,14,-310639),(7,15,271624),(7,16,-189251),(7,17,156431),(8,9,-865560),(8,10,927702),(8,11,-215194),(8,12,5088),(8,13,-34314),(8,14,221277),(8,15,738121),(8,16,-1192065),(8,17,296708),(9,10,-541776),(9,11,316065),(9,12,169744),(9,13,106733),(9,14,-1032670),(9,15,556357),(9,16,257206),(9,17,-134005),(10,11,-54570),(10,12,-259872),(10,13,-83498),(10,14,918556),(10,15,-795022),(10,16,50792),(10,17,184306),(11,12,105264),(11,13,-56809),(11,14,-11824),(11,15,-120399),
   (11,16,315732),(11,17,-212715),(12,13,-45568),(12,14,79376),(12,15,-58672),(12,16,-8240),(12,17,18816),(13,14,-139203),(13,15,189017),(13,16,-67127),(13,17,-9544),(14,15,-1135533),(14,16,1273574),(14,17,-231857),(15,16,-810637),(15,17,-71045),(16,17,228487)]
def Nanti0 {R:Type*} [CommRing R] (x1 y1 z1 x2 y2 z2:R):R :=
  (nantiEntries.map fun t=>(t.2.2:R)*(mon5Val x1 y1 z1 t.1*mon5Val x2 y2 z2 t.2.1-mon5Val x1 y1 z1 t.2.1*mon5Val x2 y2 z2 t.1)).sum
def nantiCol {R:Type*} [CommRing R] (j:Fin 18) (x y z:R):R :=
  (nantiEntries.map fun t =>
    if t.1=j then (t.2.2:R)*mon5Val x y z t.2.1
    else if t.2.1=j then -(t.2.2:R)*mon5Val x y z t.1 else 0).sum
def Nanti0_V5 {R:Type*} [CommRing R] (x1 y1 z1:R):V 5 R :=
  mkV5 (fun j=>-nantiCol j x1 y1 z1)
lemma map_mon5Val {R S:Type*} [CommRing R] [CommRing S] (f:R →+* S) (x y z:R) (i:Fin 18) :
    f (mon5Val x y z i)=mon5Val (f x) (f y) (f z) i:=by
  fin_cases i <;> simp[mon5Val]
lemma map_nantiCol {R S:Type*} [CommRing R] [CommRing S] (f:R →+* S) (j:Fin 18) (x y z:R) :
    f (nantiCol j x y z)=nantiCol j (f x) (f y) (f z):=by
  unfold nantiCol
  have h:∀ l:List (Fin 18 × Fin 18 × ℤ),f ((l.map fun t =>
      if t.1=j then (t.2.2:R)*mon5Val x y z t.2.1
      else if t.2.1=j then -(t.2.2:R)*mon5Val x y z t.1 else 0).sum) =
      (l.map fun t=>if t.1=j then (t.2.2:S)*mon5Val (f x) (f y) (f z) t.2.1
      else if t.2.1=j then -(t.2.2:S)*mon5Val (f x) (f y) (f z) t.1 else 0).sum:=fun l=>by
    induction l with
    | nil=>simp
    | cons t ts ih =>
      simp only[List.map_cons,List.sum_cons,map_add,ih];congr 1
      split_ifs <;> simp[map_mon5Val]
  exact h nantiEntries
lemma mapV_Nanti0_V5 {R S:Type*} [CommRing R] [CommRing S] (f:R →+* S) (x y z:R) :
    mapV 5 f (Nanti0_V5 x y z)=Nanti0_V5 (f x) (f y) (f z):=by
  rw[Nanti0_V5,mapV_mkV5,Nanti0_V5];congr 1;funext j;rw[map_neg,map_nantiCol]
lemma Nanti0_V5_homog {R:Type*} [CommRing R] (t x y z:R) :
    Nanti0_V5 (t*x) (t*y) (t*z)=t^5•Nanti0_V5 x y z:=by
  have hm:∀ i:Fin 18,mon5Val (t*x) (t*y) (t*z) i=t^5*mon5Val x y z i:=fun i=>by
    fin_cases i <;> simp[mon5Val] <;> ring
  have hc:∀ j:Fin 18,nantiCol j (t*x) (t*y) (t*z)=t^5*nantiCol j x y z:=fun j=>by
    unfold nantiCol
    have h:∀ l:List (Fin 18 × Fin 18 × ℤ),(l.map fun u =>
        if u.1=j then (u.2.2:R)*mon5Val (t*x) (t*y) (t*z) u.2.1
        else if u.2.1=j then -(u.2.2:R)*mon5Val (t*x) (t*y) (t*z) u.1 else 0).sum =
        t^5*(l.map fun u=>if u.1=j then (u.2.2:R)*mon5Val x y z u.2.1
        else if u.2.1=j then -(u.2.2:R)*mon5Val x y z u.1 else 0).sum:=fun l=>by
      induction l with
      | nil=>simp
      | cons u us ih =>
        simp only[List.map_cons,List.sum_cons,ih,mul_add];congr 1
        split_ifs <;> simp only[hm,mul_zero] <;> ring
    exact h nantiEntries
  ext m;rcases m with ⟨⟨a,b,c⟩,_,_⟩
  simp only[Nanti0_V5,Pi.smul_apply,smul_eq_mul,mkV5]
  split <;> simp[hc]
lemma Nanti0_eq_sum_col {R:Type*} [CommRing R] (x1 y1 z1 x2 y2 z2:R) :
    Nanti0 x1 y1 z1 x2 y2 z2=∑ j:Fin 18,mon5Val x1 y1 z1 j*nantiCol j x2 y2 z2:=by
  unfold Nanti0 nantiCol;have hnd:∀ t∈nantiEntries,t.1≠t.2.1:=by decide +kernel
  have h:∀ l:List (Fin 18 × Fin 18 × ℤ),(∀ t∈l,t.1≠t.2.1)->(l.map fun t=>(t.2.2:R)*(mon5Val x1 y1 z1 t.1*mon5Val x2 y2 z2 t.2.1-mon5Val x1 y1 z1 t.2.1*mon5Val x2 y2 z2 t.1)).sum =
      ∑ j:Fin 18,mon5Val x1 y1 z1 j*(l.map fun t =>
        if t.1=j then (t.2.2:R)*mon5Val x2 y2 z2 t.2.1
        else if t.2.1=j then -(t.2.2:R)*mon5Val x2 y2 z2 t.1 else 0).sum:=fun l=>by
    induction l with
    | nil=>intro _;simp
    | cons t ts ih =>
      intro hl;simp only[List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,ih (fun u hu=>hl u (by simp[hu]))]
      congr 1;have hab:t.1≠t.2.1:=hl t (by simp)
      rcases t with ⟨a,b,v⟩;dsimp only at hab ⊢
      rw[Finset.sum_eq_add a b hab]
      · simp[hab];ring
      · intro j _ hja;simp[Ne.symm hja.1,Ne.symm hja.2]
      · intro h;exact absurd (Finset.mem_univ a) h
      · intro h;exact absurd (Finset.mem_univ b) h
  exact h nantiEntries hnd
lemma Nanti0_antisymm {R:Type*} [CommRing R] (x1 y1 z1 x2 y2 z2:R) :
    Nanti0 x1 y1 z1 x2 y2 z2=-Nanti0 x2 y2 z2 x1 y1 z1:=by
  unfold Nanti0
  have h:∀ l:List (Fin 18 × Fin 18 × ℤ),(l.map fun t=>(t.2.2:R)*(mon5Val x1 y1 z1 t.1*mon5Val x2 y2 z2 t.2.1-mon5Val x1 y1 z1 t.2.1*mon5Val x2 y2 z2 t.1)).sum =
      -(l.map fun t=>(t.2.2:R)*(mon5Val x2 y2 z2 t.1*mon5Val x1 y1 z1 t.2.1-mon5Val x2 y2 z2 t.2.1*mon5Val x1 y1 z1 t.1)).sum:=fun l=>by
    induction l with | nil=>simp | cons t ts ih=>simp[ih];ring
  exact h nantiEntries
lemma evalV_Nanti0_V5 {R:Type*} [CommRing R] (x1 y1 z1 x2 y2 z2:R) :
    evalV 5 (Nanti0_V5 x1 y1 z1) x2 y2 z2=Nanti0 x1 y1 z1 x2 y2 z2:=by
  rw[Nanti0_V5,evalV_mkV5,Nanti0_antisymm,Nanti0_eq_sum_col,←Finset.sum_neg_distrib];refine Finset.sum_congr rfl fun j _=>by ring
lemma Nanti0_self {R:Type*} [CommRing R] (x y z:R):Nanti0 x y z x y z=0:=by
  unfold Nanti0;exact List.sum_eq_zero fun r hr=>by rcases List.mem_map.mp hr with ⟨t,_,rfl⟩;ring
lemma Nanti0_P1_eq {R:Type*} [CommRing R] :
    Nanti0_V5 (0:R) 1 0=(16:R)•F1_V5 R:=by
  have hcol:∀ j:Fin 18,-nantiCol j (0:ℤ) 1 0=16*f1Vec j:=by decide +kernel
  have hc:∀ j:Fin 18,-nantiCol j (0:R) 1 0=(16:R)*(f1Vec j:R):=fun j=>by
    have h1:=congrArg (Int.castRingHom R) (hcol j);rw[map_neg,map_nantiCol,map_zero,map_one,map_mul] at h1;simpa only[eq_intCast,Int.cast_ofNat] using h1
  ext m;rcases m with ⟨⟨a,b,c⟩,_,_⟩
  simp only[Nanti0_V5,F1_V5,Pi.smul_apply,smul_eq_mul,mkV5];split <;> simp[hc]
private def r4b0Coeffs:Fin 4->ℚ:=![-129859/44800,188661/44800,-113271/44800,3037/1400]
private def xR4B0Alg:QModAlg 4 r4b0Coeffs:=⟨![-76009/45295,19167/9059,-60311/45295,10640/9059]⟩
private def r4b0Mons:Fin 18->QModAlg 4 r4b0Coeffs :=
  let y:QModAlg 4 r4b0Coeffs:=QModAlg.varY;let x:=xR4B0Alg;let x2:=x*x;let x3:=x2*x;let x4:=x3*x;let x5:=x4*x;let y2:=y*y;let y3:=y2*y;let y4:=y2*y2;let y5:=y4*y
  ![x5,x4*y,x3*y2,x2*y3,x2*y2,x2*y,x2,x*y4,x*y3,x*y2,x*y,x,y5,y4,y3,y2,y,1]
private def checkR4B0Alg:Bool :=
  let hAs:=ipEval AsL (QModAlg.varY:QModAlg 4 r4b0Coeffs)*xR4B0Alg+ipEval BsL QModAlg.varY == 0;let hB0:=(∑ i:Fin 18,(b0Vec i:QModAlg 4 r4b0Coeffs)*r4b0Mons i) == 0
  let hN:=(List.finRange 18).all fun j =>
    (nantiEntries.foldl (fun acc t =>
      if t.1=j then acc+(t.2.2:QModAlg 4 r4b0Coeffs)*r4b0Mons t.2.1
      else if t.2.1=j then acc-(t.2.2:QModAlg 4 r4b0Coeffs)*r4b0Mons t.1 else acc) 0) == 0
  hAs && hB0 && hN
private lemma checkR4B0Alg_true:checkR4B0Alg=true:=by decide +kernel
private lemma eval_V_R4B0_B0_and_nanti :
    let L:=AdjoinRoot (ipToPoly ℚ p4L);let y0:L:=AdjoinRoot.root (ipToPoly ℚ p4L);let x0:L:=-ipEval BsL y0/ipEval AsL y0
    evalDeg5 b0Vec x0 y0 1=0/\∀ j:Fin 18,nantiCol j x0 y0 1=0:=by
  set L:=AdjoinRoot (ipToPoly ℚ p4L);set y0:L:=AdjoinRoot.root (ipToPoly ℚ p4L);have:CharZero L:=charZero_of_injective_algebraMap (algebraMap ℚ L).injective;have hp0:ipEval p4L y0=0:=adjoinRoot_ipEval_eq_zero p4L p4Q_irred.1
  have hy4:y0^4=∑ i:Fin 4,algebraMap ℚ L (r4b0Coeffs i)*y0^i.val:=by
    simp only[Fin.sum_univ_four,r4b0Coeffs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 4).val=3 from rfl,pow_zero,pow_one,mul_one]
    have h44800:algebraMap ℚ L 44800*(y0^4-(algebraMap ℚ L (-129859/44800)+algebraMap ℚ L (188661/44800)*y0+algebraMap ℚ L (-113271/44800)*y0^2+algebraMap ℚ L (3037/1400)*y0^3))=0:=by
      have hm:∀ q:ℚ,algebraMap ℚ L 44800*algebraMap ℚ L q=algebraMap ℚ L (44800*q):=fun q=>(map_mul _ _ _).symm
      simp only[mul_sub,mul_add,←mul_assoc,hm];norm_num;simp only[p4L,ipEval] at hp0;linear_combination hp0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h44800).resolve_left (by norm_num))
  let ev:=QModAlg.evalHom hy4;have hY:ev QModAlg.varY=y0:=by simp[ev,QModAlg.evalHom,QModAlg.eval,QModAlg.varY,Fin.sum_univ_four]
  have hck:=checkR4B0Alg_true;simp only[checkR4B0Alg,Bool.and_eq_true,beq_iff_eq] at hck
  have hAs0:ipEval AsL y0≠0 :=
    ipEval_ne_zero_of_bez41 p4L AsL _ _ (ipToPoly_ne_zero_of_getD p4L 0 (by decide)) p4Q_irred.2.2
      (listToPolyZ_eq_one_of_list bez41_As_c2.2.2.1) hp0
  have hX:ev xR4B0Alg=-ipEval BsL y0/ipEval AsL y0:=by
    have h1:=congrArg ev hck.1.1;rw[map_add,map_mul,ipEval_map,ipEval_map,hY,map_zero] at h1;exact eq_div_of_mul_eq hAs0 (by linear_combination h1)
  have hms:∀ i:Fin 18,ev (r4b0Mons i)=mon5Val (-ipEval BsL y0/ipEval AsL y0) y0 1 i:=fun i=>by
    have hrm:r4b0Mons i =
        let y:QModAlg 4 r4b0Coeffs:=QModAlg.varY;let x:=xR4B0Alg
        [x*x*x*x*x,x*x*x*x*y,x*x*x*(y*y),x*x*(y*y*y),x*x*(y*y),x*x*y,x*x,x*(y*y*(y*y)),x*(y*y*y),x*(y*y),x*y,x,y*y*(y*y)*y,y*y*(y*y),y*y*y,y*y,y,1].getD i.val 0:=by
      rcases i with ⟨k,hk⟩;interval_cases k <;> rfl
    have hm5:∀ (a b c:L),mon5Val a b c i =
        [a^5,a^4*b,a^3*b^2,a^2*b^3,a^2*b^2*c,a^2*b*c^2,a^2*c^3,a*b^4,a*b^3*c,a*b^2*c^2,a*b*c^3,a*c^4,b^5,b^4*c,b^3*c^2,b^2*c^3,b*c^4,c^5].getD i.val 0:=fun a b c=>by
      rcases i with ⟨k,hk⟩;interval_cases k <;> rfl
    rw[hrm,hm5];rcases i with ⟨k,hk⟩
    interval_cases k <;> (simp only[List.getD_cons_zero,List.getD_cons_succ,map_mul,map_one,hX,hY];ring)
  refine ⟨?_,fun j=>?_⟩
  · have h1:=congrArg ev hck.1.2;rw[map_sum,map_zero] at h1
    rw[evalDeg5,←h1];refine Finset.sum_congr rfl fun i _=>by rw[map_mul,map_intCast,hms]
  · have hj:=List.all_eq_true.mp hck.2 j (List.mem_finRange j);rw[beq_iff_eq] at hj
    have hfold:∀ (l:List (Fin 18 × Fin 18 × ℤ)) (acc:QModAlg 4 r4b0Coeffs),ev (l.foldl (fun a t=>if t.1=j then a+(t.2.2:QModAlg 4 r4b0Coeffs)*r4b0Mons t.2.1
          else if t.2.1=j then a-(t.2.2:QModAlg 4 r4b0Coeffs)*r4b0Mons t.1 else a) acc) =
        ev acc+(l.map fun t=>if t.1=j then (t.2.2:L)*mon5Val (-ipEval BsL y0/ipEval AsL y0) y0 1 t.2.1
          else if t.2.1=j then -(t.2.2:L)*mon5Val (-ipEval BsL y0/ipEval AsL y0) y0 1 t.1 else 0).sum:=fun l=>by
      induction l with
      | nil=>intro acc;simp
      | cons t ts ih =>
        intro acc;simp only[List.foldl_cons,List.map_cons,List.sum_cons,ih]
        split_ifs <;> simp[map_add,map_sub,map_mul,map_intCast,hms] <;> ring
    have h1:=congrArg ev hj;rw[hfold,map_zero,zero_add] at h1;exact h1
theorem divHom_B0_eq :
    divHom 5 (B0_V5 ℚ) B0_V5_ne_zero =
      (16:ℤ)•Finsupp.single (ptPlace (P0_pt ℚ)) 1+Finsupp.single V_R4B0 1:=by
  have hV4:V_R4B0∈(divHom 5 (B0_V5 ℚ) B0_V5_ne_zero).support:=by
    refine mem_support_divHom_mkFinPlace (L:=AdjoinRoot (ipToPoly ℚ p4L)) mkV4_spec.choose mkV4_spec.choose_spec.choose B0_V5_ne_zero ?_;rw[B0_V5,mapV_mkV5,evalV_mkV5];simpa only[evalDeg5,map_intCast] using eval_V_R4B0_B0_and_nanti.1
  have hne:ptPlace (P0_pt ℚ)≠V_R4B0:=fun h=>by
    have:=congrArg placeDeg h;rw[placeDeg_ptPlace,placeDeg_V_R4B0] at this;omega
  have hle:(16:ℤ)•Finsupp.single (ptPlace (P0_pt ℚ)) 1+Finsupp.single V_R4B0 1 ≤
      divHom 5 (B0_V5 ℚ) B0_V5_ne_zero:=fun w=>by
    have hnn:=divHom_nonneg 5 (B0_V5 ℚ) B0_V5_ne_zero w;simp only[Finsupp.zero_apply] at hnn;simp only[Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    by_cases hw0:w=ptPlace (P0_pt ℚ)
    · subst hw0;rw[Finsupp.single_eq_same,Finsupp.single_eq_of_ne hne];simpa using b0_ord_P0_ge_16
    · by_cases hw4:w=V_R4B0
      · subst hw4;rw[Finsupp.single_eq_of_ne hw0,Finsupp.single_eq_same]
        have:=Finsupp.mem_support_iff.mp hV4;omega
      · rw[Finsupp.single_eq_of_ne hw0,Finsupp.single_eq_of_ne hw4];omega
  have hdeg:degDiv ((16:ℤ)•Finsupp.single (ptPlace (P0_pt ℚ)) 1+Finsupp.single V_R4B0 1) =
      degDiv (divHom 5 (B0_V5 ℚ) B0_V5_ne_zero):=by
    rw[degDiv_divHom,map_add,map_zsmul,degDiv_single,degDiv_single,placeDeg_ptPlace,placeDeg_V_R4B0];norm_num
  exact (eq_of_le_of_degDiv_eq hle hdeg).symm
theorem nanti0_V_R4B0_zero {K:Type*} [Field K] [CharZero K] (a b c:K) (hN:Nanti0_V5 a b c≠0) :
    mapDiv (Rat.castHom K) (Finsupp.single V_R4B0 1)<= divHom 5 (Nanti0_V5 a b c) hN:=by
  let L:=AlgebraicClosure K;let ιK:K →+* L:=algebraMap K L;let:Algebra ℚ L:=(ιK.comp (Rat.castHom K)).toAlgebra;have hι_comp:ιK.comp (Rat.castHom K)=algebraMap ℚ L:=RingHom.ext fun q=>by simp
  have hle_L:mapDiv (algebraMap ℚ L) (Finsupp.single V_R4B0 1)<= mapDiv ιK (divHom 5 (Nanti0_V5 a b c) hN):=by
    have hN_L:=mapDiv_divHom ιK (Nanti0_V5 a b c) hN;have hsep:((ipToPoly ℚ p4L).map (algebraMap ℚ L)).Separable:=p4Q_irred.1.separable.map;have hspl:((ipToPoly ℚ p4L).map (algebraMap ℚ L)).Splits:=IsAlgClosed.splits _
    have hcard:((ipToPoly ℚ p4L).map (algebraMap ℚ L)).roots.card=4:=by
      rw[hspl.natDegree_eq_card_roots.symm,Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ L).injective,p4Q_irred.2.1]
    let rFin:=((ipToPoly ℚ p4L).map (algebraMap ℚ L)).roots.toFinset;have hcardF:rFin.card=4:=by rw[Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),hcard]
    have hrt_mem:∀ y∈rFin,∃ (hQ:qfPoly (-ipEval BsL y/ipEval AsL y) y 1=0),ptPlace (mkAffPt (-ipEval BsL y/ipEval AsL y) y hQ)∈(mapDiv (algebraMap ℚ L) (Finsupp.single V_R4B0 1)).support/\ptPlace (mkAffPt (-ipEval BsL y/ipEval AsL y) y hQ)∈(mapDiv ιK (divHom 5 (Nanti0_V5 a b c) hN)).support:=by
      intro y hy
      have hy0:Polynomial.aeval y (ipToPoly ℚ p4L)=0:=by
        rw[Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map];exact (Polynomial.mem_roots (Polynomial.map_ne_zero p4Q_irred.1.ne_zero)).mp (Multiset.mem_toFinset.mp hy)
      let σ:AdjoinRoot (ipToPoly ℚ p4L) →ₐ[ℚ] L :=
        { toRingHom:=AdjoinRoot.lift (algebraMap ℚ L) y (by simpa[Polynomial.aeval_def] using hy0),commutes':=fun c=>AdjoinRoot.lift_of (by simpa[Polynomial.aeval_def] using hy0) }
      have hsr:σ (AdjoinRoot.root (ipToPoly ℚ p4L))=y :=
        AdjoinRoot.lift_root (by simpa[Polynomial.aeval_def] using hy0)
      have hσx:σ (-ipEval BsL (AdjoinRoot.root (ipToPoly ℚ p4L))/ipEval AsL (AdjoinRoot.root (ipToPoly ℚ p4L))) =
          -ipEval BsL y/ipEval AsL y:=by
        change σ.toRingHom _=_;rw[map_div₀,map_neg,ipEval_map σ.toRingHom,ipEval_map σ.toRingHom];exact congrArg (fun u=>-ipEval BsL u/ipEval AsL u) hsr
      have hQ:qfPoly (-ipEval BsL y/ipEval AsL y) y 1=0:=by
        have h1:=congrArg σ.toRingHom mkV4_spec.choose;rw[map_qfPoly,map_one,map_zero] at h1;simpa only[AlgHom.toRingHom_eq_coe,RingHom.coe_coe,hσx,hsr] using h1
      have hN0:Nanti0 (ιK a) (ιK b) (ιK c) (-ipEval BsL y/ipEval AsL y) y 1=0:=by
        rw[Nanti0_eq_sum_col];refine Finset.sum_eq_zero fun j _=>?_
        have hcol:nantiCol j (-ipEval BsL y/ipEval AsL y) y 1=0:=by
          have h1:=congrArg σ.toRingHom (eval_V_R4B0_B0_and_nanti.2 j);rw[map_nantiCol,map_one,map_zero] at h1;simpa only[AlgHom.toRingHom_eq_coe,RingHom.coe_coe,hσx,hsr] using h1
        rw[hcol,mul_zero]
      have hN_L_ne:mapV 5 ιK (Nanti0_V5 a b c)≠0:=fun h0 =>
        hN (by ext m;exact ιK.injective ((congrFun h0 m).trans (map_zero _).symm))
      have hmemN:ptPlace (mkAffPt (-ipEval BsL y/ipEval AsL y) y hQ)∈(mapDiv ιK (divHom 5 (Nanti0_V5 a b c) hN)).support:=by
        rw[hN_L,Finsupp.mem_support_iff]
        have hpos:0< divHom 5 (mapV 5 ιK (Nanti0_V5 a b c)) hN_L_ne (ptPlace (mkAffPt (-ipEval BsL y/ipEval AsL y) y hQ)) :=
          (divHom_ptPlace_pos_iff 5 _ hN_L_ne (-ipEval BsL y/ipEval AsL y) y (1:L) (Or.inr (Or.inr one_ne_zero)) hQ).mpr (by
            rw[mapV_Nanti0_V5,evalV_Nanti0_V5];exact hN0)
        omega
      have hmemV4:ptPlace (mkAffPt (-ipEval BsL y/ipEval AsL y) y hQ)∈(mapDiv (algebraMap ℚ L) (Finsupp.single V_R4B0 1)).support:=by
        rw[ptPlace_mkAffPt,Finsupp.mem_support_iff];set w:=affPtSpectrum (-ipEval BsL y/ipEval AsL y) y hQ
        have hcom:(evAffPt (-ipEval BsL y/ipEval AsL y) y hQ).toRingHom.comp (mapAff (algebraMap ℚ L)) =
            σ.toRingHom.comp (evAffPtAlg (F:=ℚ) (L:=AdjoinRoot (ipToPoly ℚ p4L)) _ _ mkV4_spec.choose).toRingHom:=by
          apply AdjoinRoot.ringHom_ext
          · apply Polynomial.ringHom_ext
            · intro c;change evAffPt _ _ hQ (mapAff _ (algebraMap ℚ _ c))=σ (evAffPtAlg _ _ mkV4_spec.choose (algebraMap ℚ _ c))
              rw[mapAff_algebraMap,AlgHom.commutes,AlgHom.commutes,AlgHom.commutes];rfl
            · change evAffPt _ _ hQ (mapAff _ (affY ℚ))=σ (evAffPtAlg _ _ mkV4_spec.choose (affY ℚ))
              rw[mapAff_affY,evAffPt_affY,evAffPtAlg_affY];exact hsr.symm
          · change evAffPt _ _ hQ (mapAff _ (affX ℚ))=σ (evAffPtAlg _ _ mkV4_spec.choose (affX ℚ))
            rw[mapAff_affX,evAffPt_affX,evAffPtAlg_affX];exact hσx.symm
        have hsub:(RingHom.ker (evAffPtAlg (F:=ℚ) (L:=AdjoinRoot (ipToPoly ℚ p4L)) _ _ mkV4_spec.choose).toRingHom).map
            (mapAff (algebraMap ℚ L))<= w.asIdeal:=by
          rw[Ideal.map_le_iff_le_comap];intro u hu;change (evAffPt _ _ hQ).toRingHom (mapAff (algebraMap ℚ L) u)=0;have h1:=RingHom.congr_fun hcom u;dsimp only[RingHom.comp_apply] at h1;rw[h1,(RingHom.mem_ker (f:=(evAffPtAlg (F:=ℚ) (L:=AdjoinRoot (ipToPoly ℚ p4L)) _ _ mkV4_spec.choose).toRingHom)).mp hu,map_zero]
        have hle_hom:homSpace 8 (mapDiv (algebraMap ℚ L) (Finsupp.single V_R4B0 1))<= homSpace 8 (Finsupp.single (Place.fin w) 1):=by
          intro f hf hf0
          have hsp:=specSubspace_homSpace_eq (R:=ℚ) (K:=ℚ) (d:=8) (algebraMap ℚ L)
            (Finsupp.single_nonneg.mpr (by norm_num):0<= Finsupp.single V_R4B0 (1:ℤ))
            (by rw[degDiv_single,placeDeg_V_R4B0];decide)
          have hsf:specEff ℚ (algebraMap ℚ L) (Finsupp.single V_R4B0 1) (Finsupp.single_nonneg.mpr (by norm_num)) =
              mapDiv (algebraMap ℚ L) (Finsupp.single V_R4B0 1) :=
            (specDiv_of_nonneg (R:=ℚ) (algebraMap ℚ L) (Finsupp.single_nonneg.mpr (by norm_num))).symm
          rw[←hsf,←hsp] at hf
          have hmw:toAffFunc 8 f∈w.asIdeal:=by
            refine Submodule.span_induction (p:=fun u _=>toAffFunc 8 u∈w.asIdeal) ?_ ?_ ?_ ?_ hf
            · rintro _ ⟨g,hg,rfl⟩
              have hg_ker:toAffFunc 8 g∈RingHom.ker (evAffPtAlg (F:=ℚ) (L:=AdjoinRoot (ipToPoly ℚ p4L)) _ _ mkV4_spec.choose).toRingHom:=by
                by_cases hg0:g=0
                · rw[hg0,map_zero];exact Ideal.zero_mem _
                · obtain ⟨w0,hw0,hw0_id⟩:∃ w0:IsDedekindDomain.HeightOneSpectrum (QfAffRing ℚ),V_R4B0=Place.fin w0/\w0.asIdeal=RingHom.ker (evAffPtAlg (F:=ℚ) (L:=AdjoinRoot (ipToPoly ℚ p4L)) _ _ mkV4_spec.choose).toRingHom:=⟨_,rfl,rfl⟩
                  have hord:=(mem_homSpace_iff.mp hg) hg0 V_R4B0;rw[hw0] at hord;simp only[divHom,Finsupp.add_apply,divFuncRaw_apply,Finsupp.smul_apply,H_Z_apply_fin,smul_zero,add_zero,Finsupp.single_eq_same] at hord
                  by_contra hnot
                  have hne_g:toAffFunc 8 g≠0:=fun h0=>hnot (h0▸Ideal.zero_mem _)
                  have hu:toFuncFieldUnit 8 g hg0=Units.mk0 (algebraMap (QfAffRing ℚ) (QfFuncField ℚ) (toAffFunc 8 g))
                      (by intro h0;exact hne_g (affToFuncField_injective ℚ (by rwa[map_zero]))):=Units.ext rfl
                  rw[hu,ordAt_fin_algebraMap] at hord
                  have hnd:¬ w0.asIdeal ∣ Ideal.span ({toAffFunc 8 g}:Set (QfAffRing ℚ)):=by
                    rw[Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,hw0_id];exact hnot
                  rw[multiplicity_eq_zero_of_not_dvd hnd] at hord;omega
              have hma:toAffFunc 8 (mapV 8 (algebraMap ℚ L) g)=mapAff (algebraMap ℚ L) (toAffFunc 8 g):=by
                rw[toAffFunc_apply,toAffFunc_apply,map_sum]
                refine Finset.sum_congr rfl fun m _=>by
                  simp only[Algebra.smul_def,map_mul,map_pow,mapAff_algebraMap,mapAff_affX,mapAff_affY,mapV]
              rw[hma];exact hsub (Ideal.mem_map_of_mem _ hg_ker)
            · rw[map_zero];exact Ideal.zero_mem _
            · intro _ _ _ _ ha hb;rw[map_add];exact w.asIdeal.add_mem ha hb
            · intro c _ _ ha;rw[LinearMap.map_smul,Algebra.smul_def];exact w.asIdeal.mul_mem_left _ ha
          intro u;by_cases hu:u=Place.fin w
          · subst hu;simp only[Finsupp.single_eq_same]
            have hne_f:toAffFunc 8 f≠0:=fun h0=>hf0 (toFuncField_injective 8 (by
              rw[map_zero];change algebraMap (QfAffRing L) (QfFuncField L) (toAffFunc 8 f)=0;rw[h0,map_zero]))
            have hunit:toFuncFieldUnit 8 f hf0=Units.mk0 (algebraMap (QfAffRing L) (QfFuncField L) (toAffFunc 8 f))
                (by intro h0;exact hne_f (affToFuncField_injective L (by rwa[map_zero]))):=Units.ext rfl
            simp only[divHom,Finsupp.add_apply,divFuncRaw_apply,Finsupp.smul_apply,H_Z_apply_fin,smul_zero,add_zero];rw[hunit,ordAt_fin_algebraMap];have hdvd:=Ideal.dvd_iff_le.mpr (w.asIdeal.span_singleton_le_iff_mem.mpr hmw)
            exact_mod_cast (FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hne_f)).le_multiplicity_of_pow_dvd (by simpa using hdvd)
          · simp only[Finsupp.single_eq_of_ne hu];exact divHom_nonneg 8 f hf0 u
        have hle_div:Finsupp.single (Place.fin w) 1<= mapDiv (algebraMap ℚ L) (Finsupp.single V_R4B0 1) :=
          le_of_homSpace_le (mapDiv_nonneg _ (Finsupp.single_nonneg.mpr (by norm_num)))
            (Finsupp.single_nonneg.mpr (by norm_num))
            (by rw[degDiv_mapDiv,degDiv_single,placeDeg_V_R4B0,show Place.fin w=ptPlace (mkAffPt (-ipEval BsL y/ipEval AsL y) y hQ) from (ptPlace_mkAffPt _ _ _).symm,degDiv_single,placeDeg_ptPlace];decide)
            hle_hom
        have h1:=hle_div (Place.fin w);simp only[Finsupp.single_eq_same] at h1;omega
      exact ⟨hQ,hmemV4,hmemN⟩
    choose hQ_y hmemV4 hmemN using hrt_mem
    let pts:rFin->Place L:=fun y=>ptPlace (mkAffPt (-ipEval BsL y.1/ipEval AsL y.1) y.1 (hQ_y y.1 y.2))
    have hpts_inj:Function.Injective pts:=fun y1 y2 h=>by
      rcases mkPt_eq_iff.mp (ptPlace_injective L h) with ⟨t,_,_,hy,h1⟩
      have ht1:t=1:=by linear_combination -h1
      rw[ht1,one_mul] at hy;exact Subtype.ext hy
    have hsum_le:∑ y:rFin,Finsupp.single (pts y) (1:ℤ)<= mapDiv (algebraMap ℚ L) (Finsupp.single V_R4B0 1):=fun u=>by
      rw[finsupp_sum_apply]
      by_cases hex:∃ y:rFin,pts y=u
      · rcases hex with ⟨y0,rfl⟩
        rw[Finset.sum_eq_single y0]
        · rw[Finsupp.single_eq_same]
          have hnn:=mapDiv_nonneg (algebraMap ℚ L) (Finsupp.single_nonneg.mpr (by norm_num):(0:Stage2.Div ℚ)<= Finsupp.single V_R4B0 1) (pts y0)
          have hne:=Finsupp.mem_support_iff.mp (hmemV4 y0.1 y0.2);simp only[Finsupp.zero_apply] at hnn;dsimp only[pts] at hnn ⊢;omega
        · intro y _ hy;rw[Finsupp.single_eq_of_ne (fun h=>hy (hpts_inj h.symm))]
        · intro h;exact absurd (Finset.mem_univ _) h
      · push Not at hex;rw[Finset.sum_eq_zero fun y _=>Finsupp.single_eq_of_ne (Ne.symm (hex y))]
        exact mapDiv_nonneg (algebraMap ℚ L) (Finsupp.single_nonneg.mpr (by norm_num)) u
    have hdeg_eq:degDiv (∑ y:rFin,Finsupp.single (pts y) (1:ℤ))=degDiv (mapDiv (algebraMap ℚ L) (Finsupp.single V_R4B0 1)):=by
      rw[map_sum,degDiv_mapDiv,degDiv_single,placeDeg_V_R4B0];simp only[degDiv_single,pts,placeDeg_ptPlace,Nat.cast_one,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_coe,hcardF];rfl
    rw[←eq_of_le_of_degDiv_eq hsum_le hdeg_eq];intro u;rw[finsupp_sum_apply]
    by_cases hex:∃ y:rFin,pts y=u
    · rcases hex with ⟨y0,rfl⟩
      rw[Finset.sum_eq_single y0]
      · rw[Finsupp.single_eq_same]
        have hnn:=mapDiv_nonneg ιK (divHom_nonneg 5 (Nanti0_V5 a b c) hN) (pts y0);have hne:=Finsupp.mem_support_iff.mp (hmemN y0.1 y0.2);simp only[Finsupp.zero_apply] at hnn;dsimp only[pts] at hnn ⊢;omega
      · intro y _ hy;rw[Finsupp.single_eq_of_ne (fun h=>hy (hpts_inj h.symm))]
      · intro h;exact absurd (Finset.mem_univ _) h
    · push Not at hex;rw[Finset.sum_eq_zero fun y _=>Finsupp.single_eq_of_ne (Ne.symm (hex y))]
      exact mapDiv_nonneg ιK (divHom_nonneg 5 (Nanti0_V5 a b c) hN) u
  have hle_K:mapDiv ιK (mapDiv (Rat.castHom K) (Finsupp.single V_R4B0 1))<= mapDiv ιK (divHom 5 (Nanti0_V5 a b c) hN):=by
    rw[←mapDiv_comp,hι_comp];exact hle_L
  intro u;by_contra hlt;push Not at hlt
  have hinf:=mapDiv_inf ιK (mapDiv_nonneg (Rat.castHom K) (Finsupp.single_nonneg.mpr (by norm_num):(0:Stage2.Div ℚ)<= Finsupp.single V_R4B0 1))
    (divHom_nonneg 5 (Nanti0_V5 a b c) hN)
  have heq:mapDiv ιK (mapDiv (Rat.castHom K) (Finsupp.single V_R4B0 1) ⊓ divHom 5 (Nanti0_V5 a b c) hN) =
      mapDiv ιK (mapDiv (Rat.castHom K) (Finsupp.single V_R4B0 1)):=by
    rw[hinf];ext w;rw[Finsupp.inf_apply,min_eq_left (hle_K w)]
  have h1:=congrFun (congrArg DFunLike.coe (mapDiv_injective ιK heq)) u;rw[Finsupp.inf_apply] at h1;omega
private def pad11 {S:Type u} (ops:RingOps S) (p:List (Q3 S)):List (Q3 S) :=
  p ++ List.replicate (11-p.length) (Q3.zero ops)
private def mon5ZPolyOfUV {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S) (U V:List (Q3 S)):List (List (Q3 S)) :=
  let v2:=ZPoly.loMul ops ctx V V;let v3:=ZPoly.loMul ops ctx v2 V;let v4:=ZPoly.loMul ops ctx v3 V;let v5:=ZPoly.loMul ops ctx v4 V;let u2:=ZPoly.loMul ops ctx U U;let u3:=ZPoly.loMul ops ctx u2 U;let u4:=ZPoly.loMul ops ctx u3 U;let u5:=ZPoly.loMul ops ctx u4 U;let u1v4:=ZPoly.loMul ops ctx U v4;let u2v3:=ZPoly.loMul ops ctx u2 v3;let u3v2:=ZPoly.loMul ops ctx u3 v2;let u4v1:=ZPoly.loMul ops ctx u4 V
  let sh:ℕ->List (Q3 S)->List (Q3 S):=fun k p=>List.replicate k (Q3.zero ops) ++ p
  [v5,u1v4,u2v3,u3v2,sh 1 u2v3,sh 2 u1v4,sh 3 v5,u4v1,sh 1 u3v2,sh 2 u2v3,sh 3 u1v4,sh 4 v5,u5,sh 1 u4v1,sh 2 u3v2,sh 3 u2v3,sh 4 u1v4,sh 5 v5]
private def t2UList {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):List (Q3 S) :=
  [Q3.qNeg ops (t2P0Q ops ctx),Q3.qNeg ops (t2P1Q ops ctx),Q3.qNeg ops (t2P2Q ops ctx)]
private def unitVec18 (i:Fin 18):Fin 18->ℤ:=fun j=>if j=i then 1 else 0
private def mon5Q3List {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):List (Q3 S) :=
  (List.finRange 18).map fun i=>mkQ3Deg5 ops ctx (unitVec18 i)
private def t2Mon5Prem {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):List (Q3 S × Q3 S × Q3 S) :=
  (mon5ZPolyOfUV ops ctx (t2UList ops ctx) [t2P3Q ops ctx]).map fun p=>ZPoly.premHorner ops ctx (pad11 ops p)
private def t3Mon5Prem {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):List (Q3 S × Q3 S × Q3 S × Q3 S) :=
  (mon5ZPolyOfUV ops ctx (t3UList ops ctx) (t3VList ops ctx)).map fun p=>prem4Horner ops ctx (pad11 ops p)
private def nantiSumQ {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S) (A B:List (Q3 S)):Q3 S :=
  nantiEntries.foldl (fun acc t =>
    Q3.qAdd ops acc (Q3.qScale ops t.2.2 (Q3.qSub ops
      (Q3.qMul ops ctx (A.getD t.1.val (Q3.zero ops)) (B.getD t.2.1.val (Q3.zero ops)))
      (Q3.qMul ops ctx (A.getD t.2.1.val (Q3.zero ops)) (B.getD t.1.val (Q3.zero ops)))))) (Q3.zero ops)
private def t2PremComp {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S) (b:Fin 3):List (Q3 S) :=
  (t2Mon5Prem ops ctx).map fun r=>match b with | ⟨0,_⟩=>r.1 | ⟨1,_⟩=>r.2.1 | ⟨2,_⟩=>r.2.2
private def t3PremComp {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S) (a:Fin 4):List (Q3 S) :=
  (t3Mon5Prem ops ctx).map fun r=>match a with | ⟨0,_⟩=>r.1 | ⟨1,_⟩=>r.2.1 | ⟨2,_⟩=>r.2.2.1 | ⟨3,_⟩=>r.2.2.2
private def check4aAux (y:ℤ):Bool :=
  let ctx:=Q3.mkCtx zOps y;let mP:=mon5Q3List zOps ctx;let m2:=t2Mon5Prem zOps ctx
  nantiSumQ zOps ctx mP (m2.map (·.1)) == Q3.zero zOps &&
  nantiSumQ zOps ctx mP (m2.map (·.2.1)) == Q3.zero zOps &&
  nantiSumQ zOps ctx mP (m2.map (·.2.2)) == Q3.zero zOps
private def check4bAux (y:ℤ):Bool :=
  let ctx:=Q3.mkCtx zOps y;let m3:=t3Mon5Prem zOps ctx;let m2:=t2Mon5Prem zOps ctx;let aL:=[m3.map (·.1),m3.map (·.2.1),m3.map (·.2.2.1),m3.map (·.2.2.2)];let bL:=[m2.map (·.1),m2.map (·.2.1),m2.map (·.2.2)]
  aL.all fun A=>bL.all fun B=>nantiSumQ zOps ctx A B == Q3.zero zOps
private lemma check4a_true:check4aAux (Int.ofNat (Nat.pow 10 121))=true:=by decide +kernel
private lemma check4b_true:check4bAux (Int.ofNat (Nat.pow 10 226))=true:=by decide +kernel
private lemma check4a_of_aux (y:ℤ) (h:check4aAux y=true) (b:Fin 3) :
    (nantiSumQ zOps (Q3.mkCtx zOps y) (mon5Q3List zOps (Q3.mkCtx zOps y)) (t2PremComp zOps (Q3.mkCtx zOps y) b) == Q3.zero zOps)=true:=by
  dsimp only[check4aAux] at h;simp only[Bool.and_eq_true] at h
  fin_cases b
  · exact h.1.1
  · exact h.1.2
  · exact h.2
private lemma check4b_of_aux (y:ℤ) (h:check4bAux y=true) (a:Fin 4) (b:Fin 3) :
    (nantiSumQ zOps (Q3.mkCtx zOps y) (t3PremComp zOps (Q3.mkCtx zOps y) a) (t2PremComp zOps (Q3.mkCtx zOps y) b) == Q3.zero zOps)=true:=by
  dsimp only[check4bAux] at h;simp only[List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at h;rcases h with ⟨⟨h00,h01,h02⟩,⟨h10,h11,h12⟩,⟨h20,h21,h22⟩,⟨h30,h31,h32⟩⟩
  fin_cases a <;> fin_cases b
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22
  · exact h30
  · exact h31
  · exact h32
private lemma evalLo_append {R:Type u} [CommRing R] (x z':R) (p q:List (Q3 R)) :
    ZPoly.evalLo x z' (p ++ q)=ZPoly.evalLo x z' p+z'^p.length*ZPoly.evalLo x z' q:=by
  induction p with | nil=>simp[ZPoly.evalLo] | cons a as ih=>simp[ZPoly.evalLo,ih,pow_succ'];ring
private lemma evalLo_rep_zero {R:Type u} [CommRing R] (x z':R) (k:ℕ) :
    ZPoly.evalLo x z' (List.replicate k (Q3.zero (ringOps R)))=0:=by
  induction k with | zero=>rfl | succ n ih=>simp[List.replicate_succ,ZPoly.evalLo,ih]
private lemma evalLo_pad11 {R:Type u} [CommRing R] (x z':R) (p:List (Q3 R)) :
    ZPoly.evalLo x z' (pad11 (ringOps R) p)=ZPoly.evalLo x z' p:=by
  rw[pad11,evalLo_append,evalLo_rep_zero,mul_zero,add_zero]
private lemma mapList_pad11 {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (p:List (Q3 S)) :
    ZPoly.mapList φ (pad11 ops₁ p)=pad11 ops₂ (ZPoly.mapList φ p):=by
  simp only[pad11,ZPoly.mapList,List.map_append,List.map_replicate,List.length_map,Q3.map_zero hφ]
private lemma map_mon5ZPolyOfUV {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S) (U V:List (Q3 S)) :
    (mon5ZPolyOfUV ops₁ ctx U V).map (ZPoly.mapList φ) =
      mon5ZPolyOfUV ops₂ (Q3.mapCtx φ ctx) (ZPoly.mapList φ U) (ZPoly.mapList φ V):=by
  have hsh:∀ k p,ZPoly.mapList φ (List.replicate k (Q3.zero ops₁) ++ p) =
      List.replicate k (Q3.zero ops₂) ++ ZPoly.mapList φ p:=fun k p=>by
    simp only[ZPoly.mapList,List.map_append,List.map_replicate,Q3.map_zero hφ]
  simp only[mon5ZPolyOfUV,List.map_cons,List.map_nil,hsh,ZPoly.mapList_loMul hφ]
private lemma map_mon5Q3List {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S) :
    (mon5Q3List ops₁ ctx).map (Q3.map φ)=mon5Q3List ops₂ (Q3.mapCtx φ ctx):=by
  simp only[mon5Q3List,List.map_map];refine List.map_congr_left fun i _=>map_mkQ3Deg5 hφ ctx (unitVec18 i)
private lemma map_nantiSumQ {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S) (A B:List (Q3 S)) :
    Q3.map φ (nantiSumQ ops₁ ctx A B)=nantiSumQ ops₂ (Q3.mapCtx φ ctx) (A.map (Q3.map φ)) (B.map (Q3.map φ)):=by
  have hget:∀ (L:List (Q3 S)) (k:ℕ),Q3.map φ (L.getD k (Q3.zero ops₁)) =
      (L.map (Q3.map φ)).getD k (Q3.zero ops₂):=fun L k=>by
    induction L generalizing k with
    | nil=>simp[Q3.map_zero hφ]
    | cons a as ih=>cases k with | zero=>rfl | succ m=>exact ih m
  have hfold:∀ (l:List (Fin 18 × Fin 18 × ℤ)) (acc:Q3 S),Q3.map φ (l.foldl (fun a t=>Q3.qAdd ops₁ a (Q3.qScale ops₁ t.2.2 (Q3.qSub ops₁
        (Q3.qMul ops₁ ctx (A.getD t.1.val (Q3.zero ops₁)) (B.getD t.2.1.val (Q3.zero ops₁)))
        (Q3.qMul ops₁ ctx (A.getD t.2.1.val (Q3.zero ops₁)) (B.getD t.1.val (Q3.zero ops₁)))))) acc) =
      l.foldl (fun a t=>Q3.qAdd ops₂ a (Q3.qScale ops₂ t.2.2 (Q3.qSub ops₂
        (Q3.qMul ops₂ (Q3.mapCtx φ ctx) ((A.map (Q3.map φ)).getD t.1.val (Q3.zero ops₂)) ((B.map (Q3.map φ)).getD t.2.1.val (Q3.zero ops₂)))
        (Q3.qMul ops₂ (Q3.mapCtx φ ctx) ((A.map (Q3.map φ)).getD t.2.1.val (Q3.zero ops₂)) ((B.map (Q3.map φ)).getD t.1.val (Q3.zero ops₂)))))) (Q3.map φ acc):=fun l=>by
    induction l with
    | nil=>intro _;rfl
    | cons t ts ih =>
      intro acc;simp only[List.foldl_cons,ih,Q3.map_qAdd hφ,Q3.map_qScale hφ,Q3.map_qSub hφ,Q3.map_qMul hφ,hget]
  unfold nantiSumQ;rw[hfold,Q3.map_zero hφ]
private lemma eval_nantiSumQ {R:Type u} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) (A B:List (Q3 R)) :
    Q3.eval (nantiSumQ (ringOps R) (Q3.mkCtx (ringOps R) y) A B) x =
      (nantiEntries.map fun t=>(t.2.2:R)*(Q3.eval (A.getD t.1.val (Q3.zero (ringOps R))) x*Q3.eval (B.getD t.2.1.val (Q3.zero (ringOps R))) x-Q3.eval (A.getD t.2.1.val (Q3.zero (ringOps R))) x*Q3.eval (B.getD t.1.val (Q3.zero (ringOps R))) x)).sum:=by
  have hfold:∀ (l:List (Fin 18 × Fin 18 × ℤ)) (acc:Q3 R),Q3.eval (l.foldl (fun a t=>Q3.qAdd (ringOps R) a (Q3.qScale (ringOps R) t.2.2 (Q3.qSub (ringOps R)
        (Q3.qMul (ringOps R) (Q3.mkCtx (ringOps R) y) (A.getD t.1.val (Q3.zero (ringOps R))) (B.getD t.2.1.val (Q3.zero (ringOps R))))
        (Q3.qMul (ringOps R) (Q3.mkCtx (ringOps R) y) (A.getD t.2.1.val (Q3.zero (ringOps R))) (B.getD t.1.val (Q3.zero (ringOps R))))))) acc) x =
      Q3.eval acc x+(l.map fun t=>(t.2.2:R)*(Q3.eval (A.getD t.1.val (Q3.zero (ringOps R))) x*Q3.eval (B.getD t.2.1.val (Q3.zero (ringOps R))) x-Q3.eval (A.getD t.2.1.val (Q3.zero (ringOps R))) x*Q3.eval (B.getD t.1.val (Q3.zero (ringOps R))) x)).sum:=fun l=>by
    induction l with
    | nil=>intro _;simp
    | cons t ts ih =>
      intro acc;simp only[List.foldl_cons,List.map_cons,List.sum_cons,ih,Q3.eval_qAdd,Q3.eval_qScale,Q3.eval_qSub,Q3.eval_qMul hQ];ring
  unfold nantiSumQ;rw[hfold,Q3.eval_zero,zero_add]
private lemma nantiEntries_bounds :
    (∀ t∈nantiEntries,t.2.2.natAbs<= 10^7)/\nantiEntries.length<= 1000:=by decide +kernel
private lemma hasPow10_nantiSumQ {eA eB:ℕ} {A B:List (Q3 (Polynomial ℤ))}
    (hA:∀ a∈A,Q3.HasPow10 eA a) (hB:∀ b∈B,Q3.HasPow10 eB b) :
    Q3.HasPow10 (eA+eB+13) (nantiSumQ pOps pCtx A B):=by
  have hgetA:∀ k,Q3.HasPow10 eA (A.getD k (Q3.zero pOps)):=fun k=>by
    by_cases hk:k< A.length
    · rw[List.getD_eq_getElem _ _ hk];exact hA _ (List.getElem_mem hk)
    · rw[List.getD_eq_default _ _ (Nat.le_of_not_lt hk)];exact Q3.HasPow10.zero.mono (Nat.zero_le _)
  have hgetB:∀ k,Q3.HasPow10 eB (B.getD k (Q3.zero pOps)):=fun k=>by
    by_cases hk:k< B.length
    · rw[List.getD_eq_getElem _ _ hk];exact hB _ (List.getElem_mem hk)
    · rw[List.getD_eq_default _ _ (Nat.le_of_not_lt hk)];exact Q3.HasPow10.zero.mono (Nat.zero_le _)
  have hterm:∀ t∈nantiEntries,Q3.HasL1 (10^(eA+eB+10))
      (Q3.qScale pOps t.2.2 (Q3.qSub pOps
        (Q3.qMul pOps pCtx (A.getD t.1.val (Q3.zero pOps)) (B.getD t.2.1.val (Q3.zero pOps)))
        (Q3.qMul pOps pCtx (A.getD t.2.1.val (Q3.zero pOps)) (B.getD t.1.val (Q3.zero pOps))))):=fun t ht =>
    (((hgetA _).qMul (hgetB _)).qSub ((hgetA _).qMul (hgetB _))).qScale t.2.2 (nantiEntries_bounds.1 t ht) |>.mono (by omega)
  have hfold:∀ (l:List (Fin 18 × Fin 18 × ℤ)) (acc:Q3 (Polynomial ℤ)) (m:ℕ),Q3.HasL1 (m*10^(eA+eB+10)) acc->(∀ t∈l,t∈nantiEntries)->Q3.HasL1 ((m+l.length)*10^(eA+eB+10)) (l.foldl (fun a t=>Q3.qAdd pOps a (Q3.qScale pOps t.2.2 (Q3.qSub pOps
        (Q3.qMul pOps pCtx (A.getD t.1.val (Q3.zero pOps)) (B.getD t.2.1.val (Q3.zero pOps)))
        (Q3.qMul pOps pCtx (A.getD t.2.1.val (Q3.zero pOps)) (B.getD t.1.val (Q3.zero pOps)))))) acc):=fun l=>by
    induction l with
    | nil=>intro acc m hm _;simpa using hm
    | cons t ts ih =>
      intro acc m hm hmem
      have h1:Q3.HasL1 ((m+1)*10^(eA+eB+10)) _ :=
        (Q3.HasL1.qAdd hm (hterm t (hmem t (by simp)))).mono (by rw[add_mul,one_mul])
      have h2:=ih _ (m+1) h1 (fun x hx=>hmem x (by simp[hx]))
      simpa[add_assoc,Nat.add_comm 1 ts.length] using h2
  have h0:=hfold nantiEntries (Q3.zero pOps) 0 (by simpa using Q3.HasL1.zero) (fun _ h=>h)
  change Q3.HasL1 (10^(eA+eB+13)) _;rw[show 10^(eA+eB+13)=1000*10^(eA+eB+10) by rw[show eA+eB+13=(eA+eB+10)+3 by omega,pow_add,mul_comm];rfl]
  exact h0.mono (Nat.mul_le_mul_right _ (by simpa using nantiEntries_bounds.2))
private lemma mon5ZPolyOfUV_bounds {eU eV:ℕ} {U V:List (Q3 (Polynomial ℤ))}
    (hUlen:U.length=3) (hVlen:V.length<= 2) (hVne:V≠[])
    (hU:ZPoly.HasPow10List eU U) (hV:ZPoly.HasPow10List eV V) (hVU:eV<= eU) :
    ∀ p∈mon5ZPolyOfUV pOps pCtx U V,p.length<= 11/\ZPoly.HasPow10List (5*eU+32) p:=by
  have hUne:U≠[]:=fun h=>by rw[h] at hUlen;simp at hUlen
  have hlm:∀ a b:List (Q3 (Polynomial ℤ)),b≠[]->(ZPoly.loMul pOps pCtx a b).length<= a.length+b.length-1 :=
    fun a b hb=>len_loMul_tight pOps pCtx a b hb
  have hmul_len:∀ a b:List (Q3 (Polynomial ℤ)),(ZPoly.loMul pOps pCtx a b).length<= a.length+b.length:=fun a b=>by
    by_cases hb:b=[]
    · subst hb;induction a with
      | nil=>simp[ZPoly.loMul]
      | cons x xs ih =>
        have h1:=len_loAdd_le pOps (ZPoly.loScale pOps pCtx x []) (Q3.zero pOps :: ZPoly.loMul pOps pCtx xs []);have h2:(ZPoly.loScale pOps pCtx x []).length=0:=len_loScale pOps pCtx x [];change (ZPoly.loAdd pOps (ZPoly.loScale pOps pCtx x []) (Q3.zero pOps :: ZPoly.loMul pOps pCtx xs [])).length<= _;rw[h2,List.length_cons] at h1;simp only[List.length_cons,List.length_nil,add_zero] at ih ⊢;omega
    · exact (hlm a b hb).trans (by omega)
  let v2:=ZPoly.loMul pOps pCtx V V;let v3:=ZPoly.loMul pOps pCtx v2 V;let v4:=ZPoly.loMul pOps pCtx v3 V;let v5:=ZPoly.loMul pOps pCtx v4 V;let u2:=ZPoly.loMul pOps pCtx U U;let u3:=ZPoly.loMul pOps pCtx u2 U;let u4:=ZPoly.loMul pOps pCtx u3 U;let u5:=ZPoly.loMul pOps pCtx u4 U;let u1v4:=ZPoly.loMul pOps pCtx U v4;let u2v3:=ZPoly.loMul pOps pCtx u2 v3;let u3v2:=ZPoly.loMul pOps pCtx u3 v2;let u4v1:=ZPoly.loMul pOps pCtx u4 V
  have hv2l:v2.length<= 3:=(hlm V V hVne).trans (by omega)
  have hv3l:v3.length<= 4:=(hlm v2 V hVne).trans (by omega)
  have hv4l:v4.length<= 5:=(hlm v3 V hVne).trans (by omega)
  have hv5l:v5.length<= 6:=(hlm v4 V hVne).trans (by omega)
  have hu2l:u2.length<= 5:=(hlm U U hUne).trans (by omega)
  have hu3l:u3.length<= 7:=(hlm u2 U hUne).trans (by omega)
  have hu4l:u4.length<= 9:=(hlm u3 U hUne).trans (by omega)
  have hu5l:u5.length<= 11:=(hlm u4 U hUne).trans (by omega)
  have hu1v4l:u1v4.length<= 7:=by
    by_cases h4:v4=[]
    · exact (hmul_len U v4).trans (by rw[h4];simp[hUlen])
    · exact (hlm U v4 h4).trans (by omega)
  have hu2v3l:u2v3.length<= 8:=by
    by_cases h3:v3=[]
    · exact (hmul_len u2 v3).trans (by rw[h3];simp;omega)
    · exact (hlm u2 v3 h3).trans (by omega)
  have hu3v2l:u3v2.length<= 9:=by
    by_cases h2:v2=[]
    · exact (hmul_len u3 v2).trans (by rw[h2];simp;omega)
    · exact (hlm u3 v2 h2).trans (by omega)
  have hu4v1l:u4v1.length<= 10:=(hlm u4 V hVne).trans (by omega)
  have hv2p:ZPoly.HasPow10List (2*eU+4) v2:=(hV.loMul hV).mono (by omega)
  have hv3p:ZPoly.HasPow10List (3*eU+9) v3:=(hv2p.loMul hV).mono (by omega)
  have hv4p:ZPoly.HasPow10List (4*eU+15) v4:=(hv3p.loMul hV).mono (by omega)
  have hv5p:ZPoly.HasPow10List (5*eU+32) v5:=(hv4p.loMul hV).mono (by omega)
  have hu2p:ZPoly.HasPow10List (2*eU+5) u2:=(hU.loMul hU).mono (by omega)
  have hu3p:ZPoly.HasPow10List (3*eU+12) u3:=(hu2p.loMul hU).mono (by omega)
  have hu4p:ZPoly.HasPow10List (4*eU+21) u4:=(hu3p.loMul hU).mono (by omega)
  have hu5p:ZPoly.HasPow10List (5*eU+32) u5:=(hu4p.loMul hU).mono (by omega)
  have hu1v4p:ZPoly.HasPow10List (5*eU+32) u1v4:=(hU.loMul hv4p).mono (by omega)
  have hu2v3p:ZPoly.HasPow10List (5*eU+32) u2v3:=(hu2p.loMul hv3p).mono (by omega)
  have hu3v2p:ZPoly.HasPow10List (5*eU+32) u3v2:=(hu3p.loMul hv2p).mono (by omega)
  have hu4v1p:ZPoly.HasPow10List (5*eU+32) u4v1:=(hu4p.loMul hV).mono (by omega)
  have hsh:∀ k q,q.length+k<= 11->ZPoly.HasPow10List (5*eU+32) q->(List.replicate k (Q3.zero pOps) ++ q).length<= 11/\ZPoly.HasPow10List (5*eU+32) (List.replicate k (Q3.zero pOps) ++ q) :=
    fun k q hl hp=>⟨by simp;omega,fun a ha=>by
      rcases List.mem_append.mp ha with h1 | h2
      · rw[List.eq_of_mem_replicate h1];exact Q3.HasPow10.zero.mono (Nat.zero_le _)
      · exact hp a h2⟩
  intro p hp
  change p∈[v5,u1v4,u2v3,u3v2,List.replicate 1 (Q3.zero pOps) ++ u2v3,List.replicate 2 (Q3.zero pOps) ++ u1v4,List.replicate 3 (Q3.zero pOps) ++ v5,u4v1,List.replicate 1 (Q3.zero pOps) ++ u3v2,List.replicate 2 (Q3.zero pOps) ++ u2v3,List.replicate 3 (Q3.zero pOps) ++ u1v4,List.replicate 4 (Q3.zero pOps) ++ v5,u5,List.replicate 1 (Q3.zero pOps) ++ u4v1,List.replicate 2 (Q3.zero pOps) ++ u3v2,List.replicate 3 (Q3.zero pOps) ++ u2v3,List.replicate 4 (Q3.zero pOps) ++ u1v4,
    List.replicate 5 (Q3.zero pOps) ++ v5] at hp
  simp only[List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact ⟨by omega,hv5p⟩ | exact ⟨by omega,hu1v4p⟩ | exact ⟨by omega,hu2v3p⟩ |
      exact ⟨by omega,hu3v2p⟩ | exact ⟨by omega,hu4v1p⟩ | exact ⟨by omega,hu5p⟩ |
      exact hsh _ _ (by omega) hu2v3p | exact hsh _ _ (by omega) hu1v4p |
      exact hsh _ _ (by omega) hv5p | exact hsh _ _ (by omega) hu3v2p | exact hsh _ _ (by omega) hu4v1p
private lemma mon5Val_getD {R:Type*} [CommRing R] (x y z:R) (i:Fin 18) :
    mon5Val x y z i=[x^5,x^4*y,x^3*y^2,x^2*y^3,x^2*y^2*z,x^2*y*z^2,x^2*z^3,x*y^4,x*y^3*z,x*y^2*z^2,x*y*z^3,x*z^4,y^5,y^4*z,y^3*z^2,y^2*z^3,y*z^4,z^5].getD i.val 0:=by
  rcases i with ⟨k,hk⟩;interval_cases k <;> rfl
private lemma evalLo_mon5ZPolyOfUV {R:Type u} [CommRing R] {x y y' z' vVal:R}
    (hQ:qfPoly x y 1=0) (U V:List (Q3 R))
    (hU:ZPoly.evalLo x z' U=vVal*y') (hV:ZPoly.evalLo x z' V=vVal) (i:Fin 18) :
    ZPoly.evalLo x z' ((mon5ZPolyOfUV (ringOps R) (Q3.mkCtx (ringOps R) y) U V).getD i.val []) =
      vVal^5*mon5Val 1 y' z' i:=by
  have hsh:∀ k p,ZPoly.evalLo x z' (List.replicate k (Q3.zero (ringOps R)) ++ p)=z'^k*ZPoly.evalLo x z' p :=
    fun k p=>by rw[evalLo_append,evalLo_rep_zero,zero_add,List.length_replicate]
  rw[mon5Val_getD];rcases i with ⟨k,hk⟩
  interval_cases k <;>
    (simp only[mon5ZPolyOfUV,List.getD_cons_zero,List.getD_cons_succ,hsh,ZPoly.evalLo_mul hQ,hU,hV];ring)
private lemma hasPow10_t2U:ZPoly.HasPow10List 5 (t2UList pOps pCtx) :=
  ZPoly.HasPow10List.cons ((hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)).qNeg
    (ZPoly.HasPow10List.cons ((hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)).qNeg
      (ZPoly.HasPow10List.cons ((hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)).qNeg (ZPoly.HasPow10List.nil 5)))
private lemma hasPow10_t2PremComp (b:Fin 3) :
    ∀ a∈t2PremComp pOps pCtx b,Q3.HasPow10 105 a:=by
  have hV:ZPoly.HasPow10List 4 [t2P3Q pOps pCtx]:=ZPoly.HasPow10List.cons hasPow10_t2P3Q (ZPoly.HasPow10List.nil 4);have hbd:=mon5ZPolyOfUV_bounds (eU:=5) (eV:=4) rfl (by decide) (by decide) hasPow10_t2U hV (by decide)
  intro a ha;simp only[t2PremComp,t2Mon5Prem,List.mem_map] at ha;rcases ha with ⟨r,⟨p,hp,rfl⟩,rfl⟩
  obtain ⟨hlen,hpow⟩:=hbd p hp
  have hpad_pow:ZPoly.HasPow10List 57 (pad11 pOps p):=fun q hq=>by
    rcases List.mem_append.mp hq with h1 | h2
    · exact hpow q h1
    · rw[List.eq_of_mem_replicate h2];exact Q3.HasPow10.zero.mono (Nat.zero_le _)
  have hpad_len:(pad11 pOps p).length=11:=by simp[pad11];omega
  have hpr:=ZPoly.HasPow10List.premHorner hpad_pow;rw[hpad_len] at hpr
  fin_cases b
  · exact hpr.1.mono (by decide)
  · exact hpr.2.1.mono (by decide)
  · exact hpr.2.2.mono (by decide)
private lemma hasPow10_t3PremComp (a:Fin 4) :
    ∀ u∈t3PremComp pOps pCtx a,Q3.HasPow10 108 u:=by
  have hbd:=mon5ZPolyOfUV_bounds (eU:=4) (eV:=4) rfl (by decide) (by decide) hasPow10_t3U hasPow10_t3V le_rfl
  intro u hu;simp only[t3PremComp,t3Mon5Prem,List.mem_map] at hu;rcases hu with ⟨r,⟨p,hp,rfl⟩,rfl⟩
  obtain ⟨hlen,hpow⟩:=hbd p hp
  have hpad_pow:ZPoly.HasPow10List 52 (pad11 pOps p):=fun q hq=>by
    rcases List.mem_append.mp hq with h1 | h2
    · exact hpow q h1
    · rw[List.eq_of_mem_replicate h2];exact Q3.HasPow10.zero.mono (Nat.zero_le _)
  have hpad_len:(pad11 pOps p).length=11:=by simp[pad11];omega
  have hpr:=hasPow10_prem4Horner hpad_pow;rw[hpad_len] at hpr
  fin_cases a
  · exact hpr.1.mono (by decide)
  · exact hpr.2.1.mono (by decide)
  · exact hpr.2.2.1.mono (by decide)
  · exact hpr.2.2.2.mono (by decide)
private lemma map_t2PremComp {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S) (b:Fin 3) :
    (t2PremComp ops₁ ctx b).map (Q3.map φ)=t2PremComp ops₂ (Q3.mapCtx φ ctx) b:=by
  have hU:ZPoly.mapList φ (t2UList ops₁ ctx)=t2UList ops₂ (Q3.mapCtx φ ctx):=by
    simp only[t2UList,ZPoly.mapList_cons,ZPoly.mapList_nil,Q3.map_qNeg hφ,t2P0Q,t2P1Q,t2P2Q,map_mkQ3Deg3 hφ]
  have hV:ZPoly.mapList φ [t2P3Q ops₁ ctx]=[t2P3Q ops₂ (Q3.mapCtx φ ctx)]:=by
    simp only[ZPoly.mapList_cons,ZPoly.mapList_nil,t2P3Q,map_mkQ3Deg3 hφ]
  simp only[t2PremComp,t2Mon5Prem,List.map_map,←hU,←hV,←map_mon5ZPolyOfUV hφ];refine List.map_congr_left fun p _=>?_
  have hm:=ZPoly.map_premHorner hφ ctx (pad11 ops₁ p);rw[mapList_pad11 hφ] at hm
  fin_cases b
  · exact congrArg Prod.fst hm
  · exact congrArg (fun r=>r.2.1) hm
  · exact congrArg (fun r=>r.2.2) hm
private lemma map_t3PremComp {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S) (a:Fin 4) :
    (t3PremComp ops₁ ctx a).map (Q3.map φ)=t3PremComp ops₂ (Q3.mapCtx φ ctx) a:=by
  simp only[t3PremComp,t3Mon5Prem,List.map_map,←mapList_t3U hφ,←mapList_t3V hφ,←map_mon5ZPolyOfUV hφ];refine List.map_congr_left fun p _=>?_
  have hm:=map_prem4Horner hφ ctx (pad11 ops₁ p);rw[mapList_pad11 hφ] at hm
  fin_cases a
  · exact congrArg Prod.fst hm
  · exact congrArg (fun r=>r.2.1) hm
  · exact congrArg (fun r=>r.2.2.1) hm
  · exact congrArg (fun r=>r.2.2.2) hm
private lemma t2PremComp_eval_sum {R:Type u} [CommRing R] {x y y' z':R}
    (hQ:qfPoly x y 1=0) (hC:t2Cubic x y 1 z'=0) (hY:t2YRel x y 1 y' z'=0) (i:Fin 18) :
    let ctx:=Q3.mkCtx (ringOps R) y
    Q3.eval ((t2PremComp (ringOps R) ctx 0).getD i.val (Q3.zero (ringOps R))) x+Q3.eval ((t2PremComp (ringOps R) ctx 1).getD i.val (Q3.zero (ringOps R))) x*z'+Q3.eval ((t2PremComp (ringOps R) ctx 2).getD i.val (Q3.zero (ringOps R))) x*z'^2 =
      (t2Den x y 1)^8*(t2P3 x y 1)^5*mon5Val 1 y' z' i:=by
  intro ctx;let L:=mon5ZPolyOfUV (ringOps R) ctx (t2UList (ringOps R) ctx) [t2P3Q (ringOps R) ctx];have hLlen:L.length=18:=rfl;have hi:i.val< L.length:=by rw[hLlen];exact i.isLt
  have hget:∀ b:Fin 3,(t2PremComp (ringOps R) ctx b).getD i.val (Q3.zero (ringOps R)) =
      match b with
      | ⟨0,_⟩=>(ZPoly.premHorner (ringOps R) ctx (pad11 (ringOps R) L[i.val])).1
      | ⟨1,_⟩=>(ZPoly.premHorner (ringOps R) ctx (pad11 (ringOps R) L[i.val])).2.1
      | ⟨2,_⟩=>(ZPoly.premHorner (ringOps R) ctx (pad11 (ringOps R) L[i.val])).2.2:=fun b=>by
    rw[t2PremComp,t2Mon5Prem,List.getD_eq_getElem _ _ (by simp only[List.length_map];exact hi),List.getElem_map,List.getElem_map]
  rw[hget 0,hget 1,hget 2];have hpr:=ZPoly.eval_premHorner hQ hC (pad11 (ringOps R) L[i.val])
  have hlen11:(pad11 (ringOps R) L[i.val]).length=11:=by
    have hbd:=mon5ZPolyOfUV_bounds (eU:=5) (eV:=4) rfl (by decide) (by decide) hasPow10_t2U
      (ZPoly.HasPow10List.cons hasPow10_t2P3Q (ZPoly.HasPow10List.nil 4)) (by decide)
    have hmp:=map_mon5ZPolyOfUV (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) pCtx
      (t2UList pOps pCtx) [t2P3Q pOps pCtx]
    have hctx:Q3.mapCtx (Polynomial.eval₂RingHom (Int.castRingHom R) y) pCtx=ctx:=by
      simpa[ctx] using Q3.mapCtx_mkCtx (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) Polynomial.X
    have hU:ZPoly.mapList (Polynomial.eval₂RingHom (Int.castRingHom R) y) (t2UList pOps pCtx)=t2UList (ringOps R) ctx:=by
      rw[←hctx];simp only[t2UList,ZPoly.mapList_cons,ZPoly.mapList_nil,Q3.map_qNeg (ringOpsHom_of_ringHom _),t2P0Q,t2P1Q,t2P2Q,map_mkQ3Deg3 (ringOpsHom_of_ringHom _)]
    have hV:ZPoly.mapList (Polynomial.eval₂RingHom (Int.castRingHom R) y) [t2P3Q pOps pCtx]=[t2P3Q (ringOps R) ctx]:=by
      rw[←hctx];simp only[ZPoly.mapList_cons,ZPoly.mapList_nil,t2P3Q,map_mkQ3Deg3 (ringOpsHom_of_ringHom _)]
    rw[hctx,hU,hV] at hmp
    have hmem:L[i.val]∈(mon5ZPolyOfUV pOps pCtx (t2UList pOps pCtx) [t2P3Q pOps pCtx]).map
        (ZPoly.mapList (Polynomial.eval₂RingHom (Int.castRingHom R) y)):=hmp▸List.getElem_mem hi
    rcases List.mem_map.mp hmem with ⟨q,hq,hqeq⟩
    have hlq:=(hbd q hq).1;rw[pad11,List.length_append,List.length_replicate,←hqeq,ZPoly.mapList,List.length_map];omega
  rw[hlen11,evalLo_pad11] at hpr
  have hU_ev:ZPoly.evalLo x z' (t2UList (ringOps R) ctx)=t2P3 x y 1*y':=by
    dsimp only[ctx];simp only[t2UList,ZPoly.evalLo,Q3.eval_qNeg,eval_t2P0Q hQ,eval_t2P1Q hQ,eval_t2P2Q hQ];unfold t2YRel at hY;linear_combination -hY
  have hV_ev:ZPoly.evalLo x z' [t2P3Q (ringOps R) ctx]=t2P3 x y 1:=by
    dsimp only[ctx];simp[ZPoly.evalLo,eval_t2P3Q hQ]
  have hev:=evalLo_mon5ZPolyOfUV hQ (t2UList (ringOps R) ctx) [t2P3Q (ringOps R) ctx] hU_ev hV_ev i;rw[List.getD_eq_getElem _ _ hi] at hev;rw[hpr,hev];ring
private lemma t3PremComp_eval_sum {R:Type u} [CommRing R] {x y y' z':R}
    (hQ:qfPoly x y 1=0) (hC:t3QuarticHom x y 1 1 z'=0) (hY:t3YRelHom x y 1 1 y' z'=0) (i:Fin 18) :
    let ctx:=Q3.mkCtx (ringOps R) y
    Q3.eval ((t3PremComp (ringOps R) ctx 0).getD i.val (Q3.zero (ringOps R))) x+Q3.eval ((t3PremComp (ringOps R) ctx 1).getD i.val (Q3.zero (ringOps R))) x*z'+Q3.eval ((t3PremComp (ringOps R) ctx 2).getD i.val (Q3.zero (ringOps R))) x*z'^2+Q3.eval ((t3PremComp (ringOps R) ctx 3).getD i.val (Q3.zero (ringOps R))) x*z'^3 =
      (t3Den x y 1)^7*(t3A3 x y 1+t3A4 x y 1*z')^5*mon5Val 1 y' z' i:=by
  intro ctx;let L:=mon5ZPolyOfUV (ringOps R) ctx (t3UList (ringOps R) ctx) (t3VList (ringOps R) ctx);have hLlen:L.length=18:=rfl;have hi:i.val< L.length:=by rw[hLlen];exact i.isLt
  have hget:∀ a:Fin 4,(t3PremComp (ringOps R) ctx a).getD i.val (Q3.zero (ringOps R)) =
      match a with
      | ⟨0,_⟩=>(prem4Horner (ringOps R) ctx (pad11 (ringOps R) L[i.val])).1
      | ⟨1,_⟩=>(prem4Horner (ringOps R) ctx (pad11 (ringOps R) L[i.val])).2.1
      | ⟨2,_⟩=>(prem4Horner (ringOps R) ctx (pad11 (ringOps R) L[i.val])).2.2.1
      | ⟨3,_⟩=>(prem4Horner (ringOps R) ctx (pad11 (ringOps R) L[i.val])).2.2.2:=fun a=>by
    rw[t3PremComp,t3Mon5Prem,List.getD_eq_getElem _ _ (by simp only[List.length_map];exact hi),List.getElem_map,List.getElem_map]
  rw[hget 0,hget 1,hget 2,hget 3];have hpr:=eval_prem4Horner hQ hC (pad11 (ringOps R) L[i.val])
  have hlen11:(pad11 (ringOps R) L[i.val]).length=11:=by
    have hbd:=mon5ZPolyOfUV_bounds (eU:=4) (eV:=4) rfl (by decide) (by decide) hasPow10_t3U hasPow10_t3V le_rfl
    have hmp:=map_mon5ZPolyOfUV (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) pCtx
      (t3UList pOps pCtx) (t3VList pOps pCtx)
    have hctx:Q3.mapCtx (Polynomial.eval₂RingHom (Int.castRingHom R) y) pCtx=ctx:=by
      simpa[ctx] using Q3.mapCtx_mkCtx (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) Polynomial.X
    rw[mapList_t3U (ringOpsHom_of_ringHom _),mapList_t3V (ringOpsHom_of_ringHom _),hctx] at hmp
    have hmem:L[i.val]∈(mon5ZPolyOfUV pOps pCtx (t3UList pOps pCtx) (t3VList pOps pCtx)).map
        (ZPoly.mapList (Polynomial.eval₂RingHom (Int.castRingHom R) y)):=hmp▸List.getElem_mem hi
    rcases List.mem_map.mp hmem with ⟨q,hq,hqeq⟩
    have hlq:=(hbd q hq).1;rw[pad11,List.length_append,List.length_replicate,←hqeq,ZPoly.mapList,List.length_map];omega
  rw[hlen11,evalLo_pad11] at hpr
  have hU_ev:ZPoly.evalLo x z' (t3UList (ringOps R) ctx)=(t3A3 x y 1+t3A4 x y 1*z')*y':=by
    rw[evalLo_t3U hQ];unfold t3YRelHom at hY;linear_combination -hY
  have hV_ev:ZPoly.evalLo x z' (t3VList (ringOps R) ctx)=t3A3 x y 1+t3A4 x y 1*z':=evalLo_t3V hQ;have hev:=evalLo_mon5ZPolyOfUV hQ (t3UList (ringOps R) ctx) (t3VList (ringOps R) ctx) hU_ev hV_ev i;rw[List.getD_eq_getElem _ _ hi] at hev;rw[hpr,hev];ring
theorem nanti0_T2_zero {R:Type u} [CommRing R] {x y y' z':R}
    (hQ:qfPoly x y 1=0) (hC:t2Cubic x y 1 z'=0) (hY:t2YRel x y 1 y' z'=0) :
    (t2Den x y 1)^8*(t2P3 x y 1)^5*Nanti0 x y 1 1 y' z'=0:=by
  have hmP_pow:∀ a∈mon5Q3List pOps pCtx,Q3.HasPow10 3 a:=fun a ha=>by
    rcases List.mem_map.mp ha with ⟨i,_,rfl⟩
    exact hasPow10_mkQ3Deg5 (unitVec18 i) 0 (fun j=>by simp only[unitVec18];split_ifs <;> decide)
  have hpoly0:∀ b:Fin 3,nantiSumQ pOps pCtx (mon5Q3List pOps pCtx) (t2PremComp pOps pCtx b)=Q3.zero pOps:=fun b =>
    Q3.poly_eq_zero_of_kronecker _ (fun k=>nantiSumQ zOps (Q3.mkCtx zOps k) (mon5Q3List zOps (Q3.mkCtx zOps k)) (t2PremComp zOps (Q3.mkCtx zOps k) b))
      (fun k=>by
        rw[map_nantiSumQ (ringOpsHom_evalZ k),map_mon5Q3List (ringOpsHom_evalZ k),map_t2PremComp (ringOpsHom_evalZ k)]
        have hctx:Q3.mapCtx (Polynomial.evalRingHom k) pCtx=Q3.mkCtx zOps k:=by
          simpa using Q3.mapCtx_mkCtx (ringOpsHom_evalZ k) Polynomial.X
        rw[hctx])
      121 ((hasPow10_nantiSumQ hmP_pow (hasPow10_t2PremComp b)).mono (by decide)) (check4a_of_aux _ check4a_true b)
  let φ:=Polynomial.eval₂RingHom (Int.castRingHom R) y;let ctx:=Q3.mkCtx (ringOps R) y
  have hev0:∀ b:Fin 3,Q3.eval (nantiSumQ (ringOps R) ctx (mon5Q3List (ringOps R) ctx) (t2PremComp (ringOps R) ctx b)) x=0:=fun b=>by
    have hm:=congrArg (Q3.map φ) (hpoly0 b);rw[map_nantiSumQ (ringOpsHom_of_ringHom φ),map_mon5Q3List (ringOpsHom_of_ringHom φ),map_t2PremComp (ringOpsHom_of_ringHom φ),Q3.map_zero (ringOpsHom_of_ringHom φ),show Q3.mapCtx φ pCtx=ctx by simpa[φ,ctx] using Q3.mapCtx_mkCtx (ringOpsHom_of_ringHom φ) Polynomial.X] at hm
    have:=congrArg (fun q=>Q3.eval q x) hm;rwa[Q3.eval_zero] at this
  have hsum:Q3.eval (nantiSumQ (ringOps R) ctx (mon5Q3List (ringOps R) ctx) (t2PremComp (ringOps R) ctx 0)) x+z'*Q3.eval (nantiSumQ (ringOps R) ctx (mon5Q3List (ringOps R) ctx) (t2PremComp (ringOps R) ctx 1)) x+z'^2*Q3.eval (nantiSumQ (ringOps R) ctx (mon5Q3List (ringOps R) ctx) (t2PremComp (ringOps R) ctx 2)) x=0:=by
    rw[hev0 0,hev0 1,hev0 2];ring
  have hmP_ev:∀ i:Fin 18,Q3.eval ((mon5Q3List (ringOps R) ctx).getD i.val (Q3.zero (ringOps R))) x=mon5Val x y 1 i:=fun i=>by
    rw[mon5Q3List,List.getD_eq_getElem _ _ (by simp[i.isLt]),List.getElem_map,eval_mkQ3Deg5 hQ,evalDeg5]
    rw[Finset.sum_eq_single i]
    · simp[unitVec18]
    · intro j _ hj;simp[unitVec18,hj]
    · intro h;exact absurd (Finset.mem_univ i) h
  rw[eval_nantiSumQ hQ,eval_nantiSumQ hQ,eval_nantiSumQ hQ] at hsum
  have hcomb:∀ l:List (Fin 18 × Fin 18 × ℤ),(l.map fun t=>(t.2.2:R)*(Q3.eval ((mon5Q3List (ringOps R) ctx).getD t.1.val (Q3.zero (ringOps R))) x*Q3.eval ((t2PremComp (ringOps R) ctx 0).getD t.2.1.val (Q3.zero (ringOps R))) x-Q3.eval ((mon5Q3List (ringOps R) ctx).getD t.2.1.val (Q3.zero (ringOps R))) x*Q3.eval ((t2PremComp (ringOps R) ctx 0).getD t.1.val (Q3.zero (ringOps R))) x)).sum +
      z'*(l.map fun t=>(t.2.2:R)*(Q3.eval ((mon5Q3List (ringOps R) ctx).getD t.1.val (Q3.zero (ringOps R))) x*Q3.eval ((t2PremComp (ringOps R) ctx 1).getD t.2.1.val (Q3.zero (ringOps R))) x-Q3.eval ((mon5Q3List (ringOps R) ctx).getD t.2.1.val (Q3.zero (ringOps R))) x*Q3.eval ((t2PremComp (ringOps R) ctx 1).getD t.1.val (Q3.zero (ringOps R))) x)).sum+z'^2*(l.map fun t=>(t.2.2:R)*(Q3.eval ((mon5Q3List (ringOps R) ctx).getD t.1.val (Q3.zero (ringOps R))) x *
        Q3.eval ((t2PremComp (ringOps R) ctx 2).getD t.2.1.val (Q3.zero (ringOps R))) x-Q3.eval ((mon5Q3List (ringOps R) ctx).getD t.2.1.val (Q3.zero (ringOps R))) x*Q3.eval ((t2PremComp (ringOps R) ctx 2).getD t.1.val (Q3.zero (ringOps R))) x)).sum =
      (t2Den x y 1)^8*(t2P3 x y 1)^5*(l.map fun t=>(t.2.2:R)*(mon5Val x y 1 t.1*mon5Val 1 y' z' t.2.1-mon5Val x y 1 t.2.1*mon5Val 1 y' z' t.1)).sum:=fun l=>by
    induction l with
    | nil=>simp
    | cons t ts ih =>
      simp only[List.map_cons,List.sum_cons,mul_add];have h1:=t2PremComp_eval_sum hQ hC hY t.1;have h2:=t2PremComp_eval_sum hQ hC hY t.2.1;rw[hmP_ev t.1,hmP_ev t.2.1];linear_combination ih+(t.2.2:R)*(mon5Val x y 1 t.1*h2-mon5Val x y 1 t.2.1*h1)
  rw[hcomb nantiEntries] at hsum;exact hsum
theorem nanti0_T3_T2_zero {R:Type u} [CommRing R] {x y y3 z3 y2 z2:R}
    (hQ:qfPoly x y 1=0) (hC3:t3QuarticHom x y 1 1 z3=0) (hY3:t3YRelHom x y 1 1 y3 z3=0)
    (hC2:t2Cubic x y 1 z2=0) (hY2:t2YRel x y 1 y2 z2=0) :
    (t3Den x y 1)^7*(t3A3 x y 1+t3A4 x y 1*z3)^5*(t2Den x y 1)^8*(t2P3 x y 1)^5*Nanti0 1 y3 z3 1 y2 z2=0:=by
  have hpoly0:∀ (a:Fin 4) (b:Fin 3),nantiSumQ pOps pCtx (t3PremComp pOps pCtx a) (t2PremComp pOps pCtx b)=Q3.zero pOps:=fun a b =>
    Q3.poly_eq_zero_of_kronecker _ (fun k=>nantiSumQ zOps (Q3.mkCtx zOps k) (t3PremComp zOps (Q3.mkCtx zOps k) a) (t2PremComp zOps (Q3.mkCtx zOps k) b))
      (fun k=>by
        rw[map_nantiSumQ (ringOpsHom_evalZ k),map_t3PremComp (ringOpsHom_evalZ k),map_t2PremComp (ringOpsHom_evalZ k)]
        have hctx:Q3.mapCtx (Polynomial.evalRingHom k) pCtx=Q3.mkCtx zOps k:=by
          simpa using Q3.mapCtx_mkCtx (ringOpsHom_evalZ k) Polynomial.X
        rw[hctx])
      226 ((hasPow10_nantiSumQ (hasPow10_t3PremComp a) (hasPow10_t2PremComp b)).mono (by decide)) (check4b_of_aux _ check4b_true a b)
  let φ:=Polynomial.eval₂RingHom (Int.castRingHom R) y;let ctx:=Q3.mkCtx (ringOps R) y
  have hev0:∀ (a:Fin 4) (b:Fin 3),Q3.eval (nantiSumQ (ringOps R) ctx (t3PremComp (ringOps R) ctx a) (t2PremComp (ringOps R) ctx b)) x=0:=fun a b=>by
    have hm:=congrArg (Q3.map φ) (hpoly0 a b);rw[map_nantiSumQ (ringOpsHom_of_ringHom φ),map_t3PremComp (ringOpsHom_of_ringHom φ),map_t2PremComp (ringOpsHom_of_ringHom φ),Q3.map_zero (ringOpsHom_of_ringHom φ),show Q3.mapCtx φ pCtx=ctx by simpa[φ,ctx] using Q3.mapCtx_mkCtx (ringOpsHom_of_ringHom φ) Polynomial.X] at hm
    have:=congrArg (fun q=>Q3.eval q x) hm;rwa[Q3.eval_zero] at this
  have hsum:∑ a:Fin 4,∑ b:Fin 3,z3^a.val*z2^b.val*Q3.eval (nantiSumQ (ringOps R) ctx (t3PremComp (ringOps R) ctx a) (t2PremComp (ringOps R) ctx b)) x=0 :=
    Finset.sum_eq_zero fun a _=>Finset.sum_eq_zero fun b _=>by rw[hev0 a b,mul_zero]
  dsimp only[ctx] at hsum;simp only[eval_nantiSumQ hQ] at hsum
  have hcomb:∀ l:List (Fin 18 × Fin 18 × ℤ),(∑ a:Fin 4,∑ b:Fin 3,z3^a.val*z2^b.val*(l.map fun t=>(t.2.2:R)*(Q3.eval ((t3PremComp (ringOps R) ctx a).getD t.1.val (Q3.zero (ringOps R))) x*Q3.eval ((t2PremComp (ringOps R) ctx b).getD t.2.1.val (Q3.zero (ringOps R))) x-Q3.eval ((t3PremComp (ringOps R) ctx a).getD t.2.1.val (Q3.zero (ringOps R))) x*Q3.eval ((t2PremComp (ringOps R) ctx b).getD t.1.val (Q3.zero (ringOps R))) x)).sum) =
      (t3Den x y 1)^7*(t3A3 x y 1+t3A4 x y 1*z3)^5*(t2Den x y 1)^8*(t2P3 x y 1)^5*(l.map fun t=>(t.2.2:R)*(mon5Val 1 y3 z3 t.1*mon5Val 1 y2 z2 t.2.1-mon5Val 1 y3 z3 t.2.1*mon5Val 1 y2 z2 t.1)).sum:=fun l=>by
    induction l with
    | nil=>simp
    | cons t ts ih =>
      simp only[List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,ih];congr 1;have h31:=t3PremComp_eval_sum hQ hC3 hY3 t.1;have h32:=t3PremComp_eval_sum hQ hC3 hY3 t.2.1;have h21:=t2PremComp_eval_sum hQ hC2 hY2 t.1;have h22:=t2PremComp_eval_sum hQ hC2 hY2 t.2.1;simp only[Fin.sum_univ_four,Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 4).val=3 from rfl,pow_zero,pow_one,one_mul]
      linear_combination (t.2.2:R)*(
        (t2Den x y 1^8*t2P3 x y 1^5*mon5Val 1 y2 z2 t.2.1)*h31+(Q3.eval ((t3PremComp (ringOps R) ctx 0).getD t.1.val (Q3.zero (ringOps R))) x+Q3.eval ((t3PremComp (ringOps R) ctx 1).getD t.1.val (Q3.zero (ringOps R))) x*z3+Q3.eval ((t3PremComp (ringOps R) ctx 2).getD t.1.val (Q3.zero (ringOps R))) x*z3^2+Q3.eval ((t3PremComp (ringOps R) ctx 3).getD t.1.val (Q3.zero (ringOps R))) x*z3^3)*h22-(t2Den x y 1^8*t2P3 x y 1^5*mon5Val 1 y2 z2 t.1)*h32 -
        (Q3.eval ((t3PremComp (ringOps R) ctx 0).getD t.2.1.val (Q3.zero (ringOps R))) x+Q3.eval ((t3PremComp (ringOps R) ctx 1).getD t.2.1.val (Q3.zero (ringOps R))) x*z3+Q3.eval ((t3PremComp (ringOps R) ctx 2).getD t.2.1.val (Q3.zero (ringOps R))) x*z3^2+Q3.eval ((t3PremComp (ringOps R) ctx 3).getD t.2.1.val (Q3.zero (ringOps R))) x*z3^3)*h21)
  rw[hcomb nantiEntries] at hsum;exact hsum
def ipAddR:List ℤ->List ℤ->List ℤ
  | [],b=>b | a,[]=>a | a :: as,b :: bs=>(a+b) :: ipAddR as bs
def ipSubR:List ℤ->List ℤ->List ℤ
  | [],b=>b.map (- ·) | a,[]=>a | a :: as,b :: bs=>(a-b) :: ipSubR as bs
def ipScaleR (k:ℤ) (a:List ℤ):List ℤ:=if k=0 then [] else a.map (k*·)
def ipMulR:List ℤ->List ℤ->List ℤ
  | [],_=>[] | a :: as,b=>ipAddR (ipScaleR a b) (0 :: ipMulR as b)
def ipTrimR:List ℤ->List ℤ
  | []=>[] | a :: as=>match ipTrimR as with | []=>if a=0 then [] else [a] | t=>a :: t
def ipMulTrunc (n:ℕ) (a b:List ℤ):List ℤ:=(ipMulR a b).take n
lemma ipEval_addR {R:Type*} [CommRing R] (a b:List ℤ) (t:R) :
    ipEval (ipAddR a b) t=ipEval a t+ipEval b t:=by
  induction a generalizing b with
  | nil=>simp[ipAddR,ipEval]
  | cons x xs ih=>cases b with | nil=>simp[ipAddR,ipEval] | cons y ys=>simp[ipAddR,ipEval,ih];ring
lemma ipEval_subR {R:Type*} [CommRing R] (a b:List ℤ) (t:R) :
    ipEval (ipSubR a b) t=ipEval a t-ipEval b t:=by
  have hneg:∀ l:List ℤ,ipEval (l.map (- ·)) t=-ipEval l t:=fun l=>by
    induction l with | nil=>simp[ipEval] | cons x xs ih=>simp[ipEval,ih];ring
  induction a generalizing b with
  | nil=>simp[ipSubR,ipEval,hneg]
  | cons x xs ih=>cases b with | nil=>simp[ipSubR,ipEval] | cons y ys=>simp[ipSubR,ipEval,ih];ring
lemma ipEval_scaleR {R:Type*} [CommRing R] (k:ℤ) (a:List ℤ) (t:R) :
    ipEval (ipScaleR k a) t=(k:R)*ipEval a t:=by
  by_cases hk:k=0
  · subst hk;simp[ipScaleR,ipEval]
  · simp only[ipScaleR,hk,↓reduceIte]
    induction a with | nil=>simp[ipEval] | cons x xs ih=>simp[ipEval,ih];ring
lemma ipEval_mulR {R:Type*} [CommRing R] (a b:List ℤ) (t:R) :
    ipEval (ipMulR a b) t=ipEval a t*ipEval b t:=by
  induction a with
  | nil=>simp[ipMulR,ipEval]
  | cons x xs ih=>simp[ipMulR,ipEval,ipEval_addR,ipEval_scaleR,ih];ring
lemma ipEval_trimR {R:Type*} [CommRing R] (a:List ℤ) (t:R) :
    ipEval (ipTrimR a) t=ipEval a t:=by
  induction a with
  | nil=>rfl
  | cons x xs ih =>
    rw[ipEval,←ih];dsimp only[ipTrimR]
    cases ipTrimR xs with | nil=>by_cases hx:x=0 <;> simp[ipEval,hx] | cons y ys=>rfl
private lemma ipEval_replicate_append {R:Type*} [CommRing R] (k:ℕ) (a:List ℤ) (t:R) :
    ipEval (List.replicate k 0 ++ a) t=t^k*ipEval a t:=by
  induction k with
  | zero=>simp
  | succ k ih=>rw[List.replicate_succ,List.cons_append,ipEval,ih,Int.cast_zero,zero_add,pow_succ'];ring
lemma ipToPoly_addR {R:Type*} [CommRing R] (a b:List ℤ) :
    ipToPoly R (ipAddR a b)=ipToPoly R a+ipToPoly R b:=by
  induction a generalizing b with
  | nil=>simp[ipAddR,ipToPoly]
  | cons x xs ih=>cases b with | nil=>simp[ipAddR,ipToPoly] | cons y ys=>simp[ipAddR,ipToPoly,ih];ring
lemma ipToPoly_subR {R:Type*} [CommRing R] (a b:List ℤ) :
    ipToPoly R (ipSubR a b)=ipToPoly R a-ipToPoly R b:=by
  have hneg:∀ l:List ℤ,ipToPoly R (l.map (- ·))=-ipToPoly R l:=fun l=>by
    induction l with | nil=>simp[ipToPoly] | cons x xs ih=>simp[ipToPoly,ih];ring
  induction a generalizing b with
  | nil=>simp[ipSubR,ipToPoly,hneg]
  | cons x xs ih=>cases b with | nil=>simp[ipSubR,ipToPoly] | cons y ys=>simp[ipSubR,ipToPoly,ih];ring
lemma ipToPoly_scaleR {R:Type*} [CommRing R] (k:ℤ) (a:List ℤ) :
    ipToPoly R (ipScaleR k a)=Polynomial.C (k:R)*ipToPoly R a:=by
  by_cases hk:k=0
  · subst hk;simp[ipScaleR,ipToPoly]
  · simp only[ipScaleR,hk,↓reduceIte]
    induction a with | nil=>simp[ipToPoly] | cons x xs ih=>simp[ipToPoly,ih];ring
lemma ipToPoly_mulR {R:Type*} [CommRing R] (a b:List ℤ) :
    ipToPoly R (ipMulR a b)=ipToPoly R a*ipToPoly R b:=by
  induction a with
  | nil=>simp[ipMulR,ipToPoly]
  | cons x xs ih=>simp[ipMulR,ipToPoly,ipToPoly_addR,ipToPoly_scaleR,ih];ring
lemma ipToPoly_trimR {R:Type*} [CommRing R] (a:List ℤ) :
    ipToPoly R (ipTrimR a)=ipToPoly R a:=by
  induction a with
  | nil=>rfl
  | cons x xs ih =>
    rw[ipToPoly,←ih];dsimp only[ipTrimR]
    cases ipTrimR xs with | nil=>by_cases hx:x=0 <;> simp[ipToPoly,hx] | cons y ys=>rfl
lemma ipToPoly_eq_of_sub_trim {R:Type*} [CommRing R] {a b:List ℤ}
    (h:ipTrimR (ipSubR a b)=[]):ipToPoly R a=ipToPoly R b:=by
  have h0:ipToPoly R (ipSubR a b)=0:=by rw[←ipToPoly_trimR,h,ipToPoly]
  rw[ipToPoly_subR] at h0;exact sub_eq_zero.mp h0
lemma ipToPoly_coeff' {R:Type*} [CommRing R] (cs:List ℤ) :
    ∀ k:ℕ,(ipToPoly R cs).coeff k=(cs.getD k 0:R):=by
  induction cs with
  | nil=>intro k;simp[ipToPoly]
  | cons c cs ih =>
    intro k;cases k with
    | zero=>simp[ipToPoly]
    | succ m =>
      simp only[ipToPoly,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_X_mul,ih m,Nat.succ_ne_zero,↓reduceIte,zero_add];rfl
lemma ipToPoly_natDegree_le' {R:Type*} [CommRing R] [Nontrivial R] (cs:List ℤ) :
    (ipToPoly R cs).natDegree<= cs.length-1:=by
  induction cs with
  | nil=>simp[ipToPoly]
  | cons c cs ih =>
    cases cs with
    | nil=>simp[ipToPoly]
    | cons d ds =>
      change (Polynomial.C (c:R)+Polynomial.X*ipToPoly R (d :: ds)).natDegree<= (d :: ds).length;have h1:(Polynomial.C (c:R)).natDegree=0:=Polynomial.natDegree_C _
      have h2:(Polynomial.X*ipToPoly R (d :: ds)).natDegree<= 1+(ipToPoly R (d :: ds)).natDegree :=
        Polynomial.natDegree_mul_le.trans (by rw[Polynomial.natDegree_X])
      have hle:=(Polynomial.natDegree_add_le (Polynomial.C (c:R)) (Polynomial.X*ipToPoly R (d :: ds))).trans (max_le (by omega) h2)
      simp only[List.length_cons,Nat.add_sub_cancel] at ih ⊢;omega
lemma ipToPoly_map' {R:Type*} [CommRing R] (p:List ℤ) :
    (ipToPoly ℤ p).map (Int.castRingHom R)=ipToPoly R p:=by
  induction p with | nil=>simp[ipToPoly] | cons c cs ih=>simp[ipToPoly,ih]
lemma ipToPoly_map_zmod' {p:ℕ} (cs:List ℤ) :
    (ipToPoly ℤ cs).map (Int.castRingHom (ZMod p))=listToPolyZ (cs.map (Int.cast:ℤ->ZMod p)):=by
  induction cs with | nil=>simp[ipToPoly,listToPolyZ] | cons c cs ih=>simp[ipToPoly,listToPolyZ,ih]
lemma ipEval_eq_eval₂' {R:Type*} [CommRing R] (p:List ℤ) (t:R) :
    ipEval p t=Polynomial.eval₂ (Int.castRingHom R) t (ipToPoly ℤ p):=by
  induction p with
  | nil=>simp[ipEval,ipToPoly]
  | cons c cs ih =>
    rw[ipEval,ipToPoly,Polynomial.eval₂_add,Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,←ih];simp
lemma ipEval_drop_of_mod_zero {R:Type*} [CommRing R] :
    ∀ (k:ℕ) (p:List ℤ) (t:R),(∀ j< k,(p.getD j 0:R)=0)->ipEval p t=t^k*ipEval (p.drop k) t
  | 0,_,_,_=>by simp
  | k+1,[],_,_=>by simp[ipEval]
  | k+1,c :: cs,t,h=>by
    have hc0:(c:R)=0:=h 0 (Nat.zero_lt_succ k);have hcs:∀ j< k,(cs.getD j 0:R)=0:=fun j hj=>by simpa using h (j+1) (Nat.succ_lt_succ hj)
    rw[ipEval,hc0,zero_add,ipEval_drop_of_mod_zero k cs t hcs,List.drop_succ_cons,pow_succ'];ring
lemma list_getD_eq_zero_of_take_replicate {p:List ℤ} {k j:ℕ} (h:p.take k=List.replicate k 0) (hj:j< k) :
    p.getD j 0=0:=by
  by_cases hlt:j< p.length
  · have h1:(p.take k).getD j 0=(List.replicate k 0).getD j 0:=congrArg (fun l=>l.getD j 0) h
    have h2:(p.take k).getD j 0=p.getD j 0:=by
      rw[List.getD_eq_getElem _ _ (by rw[List.length_take];omega),List.getElem_take,List.getD_eq_getElem _ _ hlt]
    have h3:(List.replicate k (0:ℤ)).getD j 0=0:=by
      rw[List.getD_eq_getElem _ _ (by simp[hj]),List.getElem_replicate]
    exact h2.symm.trans (h1.trans h3)
  · exact List.getD_eq_default _ _ (by omega)
lemma ipEval_take_zero' {R:Type*} [CommRing R] (k:ℕ) (p:List ℤ) (t:R)
    (h:p.take k=List.replicate k 0):ipEval p t=t^k*ipEval (p.drop k) t :=
  ipEval_drop_of_mod_zero k p t fun j hj=>by rw[list_getD_eq_zero_of_take_replicate h hj,Int.cast_zero]
lemma ipEval_split_take {R:Type*} [CommRing R] :
    ∀ (n:ℕ) (p:List ℤ) (t:R),ipEval p t=ipEval (p.take n) t+t^n*ipEval (p.drop n) t
  | 0,_,_=>by simp[ipEval]
  | n+1,[],_=>by simp[ipEval]
  | n+1,c :: cs,t=>by
    simp only[List.take_succ_cons,List.drop_succ_cons,ipEval];rw[ipEval_split_take n cs t,pow_succ'];ring
def ipPseudoRemAux:ℕ->List ℤ->List ℤ->List ℤ
  | 0,_,a=>a
  | fuel+1,p,a =>
    let a':=ipTrimR a
    if a'.length< p.length then a'
    else
      let lc:=p.getD (p.length-1) 0;let alc:=a'.getD (a'.length-1) 0
      ipPseudoRemAux fuel p (ipTrimR (ipSubR (ipScaleR lc a') (List.replicate (a'.length-p.length) 0 ++ ipScaleR alc p)))
def ipPseudoRem (p a:List ℤ):List ℤ:=ipPseudoRemAux (a.length+1) p (ipTrimR a)
private lemma ipEval_pseudoRemAux {F:Type*} [Field F] (p:List ℤ) (y:F)
    (hp0:ipEval p y=0) (hlc:(p.getD (p.length-1) 0:F)≠0) :
    ∀ (fuel:ℕ) (a:List ℤ),ipPseudoRemAux fuel p a=[]->ipEval a y=0
  | 0,a,h=>by simp[ipPseudoRemAux] at h;rw[h,ipEval]
  | fuel+1,a,h=>by
    dsimp only[ipPseudoRemAux] at h;split_ifs at h with hlt
    · rw[←ipEval_trimR,h,ipEval]
    · have hrec:=ipEval_pseudoRemAux p y hp0 hlc fuel _ h
      rw[ipEval_trimR,ipEval_subR,ipEval_scaleR,ipEval_replicate_append,ipEval_scaleR,hp0,mul_zero,mul_zero,sub_zero,ipEval_trimR] at hrec;exact (mul_eq_zero.mp hrec).resolve_left hlc
lemma ipEval_eq_zero_of_pseudoRem {F:Type*} [Field F] {p a:List ℤ} {y:F}
    (hp0:ipEval p y=0) (hlc:(p.getD (p.length-1) 0:F)≠0) (hrem:ipPseudoRem p a=[]) :
    ipEval a y=0:=by
  have h:=ipEval_pseudoRemAux p y hp0 hlc (a.length+1) (ipTrimR a) hrem;rwa[ipEval_trimR] at h
abbrev Q3L:=List ℤ × List ℤ × List ℤ
private def qfC0L:List ℤ:=[-1,3,-1]
private def qfC1L:List ℤ:=[-1,-2,0,-1]
private def qfC2L:List ℤ:=[3,0,1]
def q3LAdd (u v:Q3L):Q3L:=(ipTrimR (ipAddR u.1 v.1),ipTrimR (ipAddR u.2.1 v.2.1),ipTrimR (ipAddR u.2.2 v.2.2))
def q3LScale (k:ℤ) (u:Q3L):Q3L:=(ipTrimR (ipScaleR k u.1),ipTrimR (ipScaleR k u.2.1),ipTrimR (ipScaleR k u.2.2))
def q3LScaleP (p:List ℤ) (u:Q3L):Q3L:=(ipTrimR (ipMulR p u.1),ipTrimR (ipMulR p u.2.1),ipTrimR (ipMulR p u.2.2))
def q3LMulX (u:Q3L):Q3L :=
  (ipTrimR (ipMulR u.2.2 qfC0L),ipTrimR (ipAddR u.1 (ipMulR u.2.2 qfC1L)),ipTrimR (ipAddR u.2.1 (ipMulR u.2.2 qfC2L)))
def q3LMulY (u:Q3L):Q3L:=q3LScaleP [0,1] u
def q3LMul (u v:Q3L):Q3L :=
  let v1:=q3LMulX v;let v2:=q3LMulX v1
  q3LAdd (q3LAdd (q3LScaleP u.1 v) (q3LScaleP u.2.1 v1)) (q3LScaleP u.2.2 v2)
def q3LNorm (u:Q3L):List ℤ :=
  let r0:=u;let r1:=q3LMulX r0;let r2:=q3LMulX r1;let t1:=ipMulR r0.1 (ipSubR (ipMulR r1.2.1 r2.2.2) (ipMulR r2.2.1 r1.2.2));let t2:=ipMulR r1.1 (ipSubR (ipMulR r0.2.1 r2.2.2) (ipMulR r2.2.1 r0.2.2));let t3:=ipMulR r2.1 (ipSubR (ipMulR r0.2.1 r1.2.2) (ipMulR r1.2.1 r0.2.2))
  ipTrimR (ipAddR (ipSubR t1 t2) t3)
def q3LEvalXNum (u:Q3L) (xNum:List ℤ) (xDen:ℤ):List ℤ :=
  ipTrimR (ipAddR (ipAddR (ipScaleR (xDen*xDen) u.1) (ipScaleR xDen (ipMulR u.2.1 xNum)))
    (ipMulR u.2.2 (ipMulR xNum xNum)))
def qfEvalXNum (xNum:List ℤ) (xDen:ℤ):List ℤ :=
  let x2:=ipMulR xNum xNum;let x3:=ipMulR x2 xNum
  ipTrimR (ipAddR (ipAddR x3 (ipScaleR (-xDen) (ipMulR [3,0,1] x2)))
    (ipAddR (ipScaleR (xDen*xDen) (ipMulR [1,2,0,1] xNum)) (ipScaleR (xDen^3) [1,-3,1])))
def q3LGet (u:Q3L) (s:Fin 3) (i:ℕ):ℤ :=
  match s.1 with | 0=>u.1.getD i 0 | 1=>u.2.1.getD i 0 | _=>u.2.2.getD i 0
noncomputable def q3LToAff (F:Type*) [Field F] (u:Q3L):QfAffRing F :=
  algebraMap (Polynomial F) (QfAffRing F) (ipToPoly F u.1)+algebraMap (Polynomial F) (QfAffRing F) (ipToPoly F u.2.1)*affX F+algebraMap (Polynomial F) (QfAffRing F) (ipToPoly F u.2.2)*(affX F)^2
lemma algMap_C_int (F:Type*) [Field F] (z:ℤ) :
    algebraMap (Polynomial F) (QfAffRing F) (Polynomial.C (z:F))=(z:QfAffRing F):=by
  rw[show Polynomial.C (z:F)=(z:Polynomial F) from (map_intCast (Polynomial.C:F →+* Polynomial F) z).symm,map_intCast]
private lemma affX_cube_eq (F:Type*) [Field F] :
    (affX F)^3 =
      algebraMap (Polynomial F) (QfAffRing F) (ipToPoly F qfC0L)+algebraMap (Polynomial F) (QfAffRing F) (ipToPoly F qfC1L)*affX F+algebraMap (Polynomial F) (QfAffRing F) (ipToPoly F qfC2L)*(affX F)^2:=by
  have hQ:=qfPoly_affX_affY F;have hY:algebraMap (Polynomial F) (QfAffRing F) Polynomial.X=affY F:=rfl;simp only[qfC0L,qfC1L,qfC2L,ipToPoly,map_add,map_mul,map_zero,algMap_C_int,hY];simp only[Int.cast_neg,Int.cast_one,Int.cast_zero,Int.cast_ofNat];simp only[qfPoly] at hQ;linear_combination hQ
lemma q3LToAff_add (F:Type*) [Field F] (u v:Q3L) :
    q3LToAff F (q3LAdd u v)=q3LToAff F u+q3LToAff F v:=by
  simp only[q3LAdd,q3LToAff,ipToPoly_trimR,ipToPoly_addR,map_add];ring
lemma q3LToAff_scale (F:Type*) [Field F] (k:ℤ) (u:Q3L) :
    q3LToAff F (q3LScale k u)=(k:QfAffRing F)*q3LToAff F u:=by
  simp only[q3LScale,q3LToAff,ipToPoly_trimR,ipToPoly_scaleR,map_mul,algMap_C_int];ring
lemma q3LToAff_scaleP (F:Type*) [Field F] (p:List ℤ) (u:Q3L) :
    q3LToAff F (q3LScaleP p u)=algebraMap (Polynomial F) (QfAffRing F) (ipToPoly F p)*q3LToAff F u:=by
  simp only[q3LScaleP,q3LToAff,ipToPoly_trimR,ipToPoly_mulR,map_mul];ring
lemma q3LToAff_mulX (F:Type*) [Field F] (u:Q3L) :
    q3LToAff F (q3LMulX u)=q3LToAff F u*affX F:=by
  simp only[q3LMulX,q3LToAff,ipToPoly_trimR,ipToPoly_addR,ipToPoly_mulR,map_add,map_mul];have h3:=affX_cube_eq F;linear_combination -algebraMap (Polynomial F) (QfAffRing F) (ipToPoly F u.2.2)*h3
lemma q3LToAff_mulY (F:Type*) [Field F] (u:Q3L) :
    q3LToAff F (q3LMulY u)=q3LToAff F u*affY F:=by
  rw[q3LMulY,q3LToAff_scaleP];have hY:algebraMap (Polynomial F) (QfAffRing F) Polynomial.X=affY F:=rfl;have hp:ipToPoly F ([0,1]:List ℤ)=Polynomial.X:=by simp[ipToPoly]
  rw[hp,hY,mul_comm]
lemma q3LToAff_mul (F:Type*) [Field F] (u v:Q3L) :
    q3LToAff F (q3LMul u v)=q3LToAff F u*q3LToAff F v:=by
  conv_lhs=>rw[q3LMul,q3LToAff_add,q3LToAff_add,q3LToAff_scaleP,q3LToAff_scaleP,q3LToAff_scaleP,q3LToAff_mulX,q3LToAff_mulX,q3LToAff_mulX]
  conv_rhs=>rw[q3LToAff]
  ring
lemma q3LToAff_norm_eq (F:Type*) [Field F] (u:Q3L) :
    Algebra.norm (Polynomial F) (q3LToAff F u)=ipToPoly F (q3LNorm u):=by
  let pb:=AdjoinRoot.powerBasis' (qfPolyY_monic F);have hdim:pb.dim=3:=by simp[pb,qfPolyY_natDegree]
  let b:Module.Basis (Fin 3) (Polynomial F) (QfAffRing F):=pb.basis.reindex (finCongr hdim);rw[Algebra.norm_eq_matrix_det b]
  have hb:∀ k:Fin 3,b k=(affX F)^(k:ℕ):=fun k=>by
    have h1:b k=pb.basis (finCongr hdim.symm k):=by simp[b]
    rw[h1,pb.basis_eq_pow];simp[pb,affX]
  have hb0:b 0=1:=by simpa using hb 0
  have hb1:b 1=affX F:=by simpa using hb 1
  have hb2:b 2=(affX F)^2:=by simpa using hb 2
  have hrep:∀ w:Q3L,b.repr (q3LToAff F w) 0=ipToPoly F w.1/\b.repr (q3LToAff F w) 1=ipToPoly F w.2.1/\b.repr (q3LToAff F w) 2=ipToPoly F w.2.2:=fun w=>by
    have hcol:q3LToAff F w=ipToPoly F w.1•b 0+ipToPoly F w.2.1•b 1+ipToPoly F w.2.2•b 2:=by
      rw[hb0,hb1,hb2,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,mul_one];rfl
    rw[hcol,map_add,map_add,map_smul,map_smul,map_smul,b.repr_self,b.repr_self,b.repr_self];exact ⟨by simp,by simp,by simp⟩
  set r1:=q3LMulX u;set r2:=q3LMulX r1
  have hm0:∀ i:Fin 3,Algebra.leftMulMatrix b (q3LToAff F u) i 0=b.repr (q3LToAff F u) i:=fun i=>by
    rw[Algebra.leftMulMatrix_eq_repr_mul,hb0,mul_one]
  have hm1:∀ i:Fin 3,Algebra.leftMulMatrix b (q3LToAff F u) i 1=b.repr (q3LToAff F r1) i:=fun i=>by
    rw[Algebra.leftMulMatrix_eq_repr_mul,hb1,←q3LToAff_mulX]
  have hm2:∀ i:Fin 3,Algebra.leftMulMatrix b (q3LToAff F u) i 2=b.repr (q3LToAff F r2) i:=fun i=>by
    rw[Algebra.leftMulMatrix_eq_repr_mul,hb2,sq,←mul_assoc,←q3LToAff_mulX,←q3LToAff_mulX]
  rw[Matrix.det_fin_three,hm0,hm0,hm0,hm1,hm1,hm1,hm2,hm2,hm2,(hrep u).1,(hrep u).2.1,(hrep u).2.2,(hrep r1).1,(hrep r1).2.1,(hrep r1).2.2,(hrep r2).1,(hrep r2).2.1,(hrep r2).2.2];simp only[q3LNorm,r1,r2,ipToPoly_trimR,ipToPoly_addR,ipToPoly_subR,ipToPoly_mulR];ring
private lemma q3LToAff_eq_zero_iff (F:Type*) [Field F] (u:Q3L) :
    q3LToAff F u=0↔ipToPoly F u.1=0/\ipToPoly F u.2.1=0/\ipToPoly F u.2.2=0:=by
  constructor
  · intro h0
    let pb:=AdjoinRoot.powerBasis' (qfPolyY_monic F);have hdim:pb.dim=3:=by simp[pb,qfPolyY_natDegree]
    let b:Module.Basis (Fin 3) (Polynomial F) (QfAffRing F):=pb.basis.reindex (finCongr hdim)
    have hb:∀ k:Fin 3,b k=(affX F)^(k:ℕ):=fun k=>by
      have h1:b k=pb.basis (finCongr hdim.symm k):=by simp[b]
      rw[h1,pb.basis_eq_pow];simp[pb,affX]
    have hb0:b 0=1:=by simpa using hb 0
    have hb1:b 1=affX F:=by simpa using hb 1
    have hb2:b 2=(affX F)^2:=by simpa using hb 2
    have hcol:q3LToAff F u=ipToPoly F u.1•b 0+ipToPoly F u.2.1•b 1+ipToPoly F u.2.2•b 2:=by
      rw[hb0,hb1,hb2,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,mul_one];rfl
    have hrepr:b.repr (q3LToAff F u)=0:=by rw[h0,map_zero]
    rw[hcol,map_add,map_add,map_smul,map_smul,map_smul,b.repr_self,b.repr_self,b.repr_self] at hrepr;exact ⟨by simpa using congrArg (fun f=>f 0) hrepr,by simpa using congrArg (fun f=>f 1) hrepr,by simpa using congrArg (fun f=>f 2) hrepr⟩
  · rintro ⟨h1,h2,h3⟩;simp[q3LToAff,h1,h2,h3]
lemma mapV_ne_zero_of_q3L_gcd1 {d:ℕ} (F:V d ℤ) (u:Q3L)
    (haff:∀ (K:Type) [Field K],toAffFunc d (mapV d (Int.castRingHom K) F)=q3LToAff K u)
    (s1:Fin 3) (i1:ℕ) (s2:Fin 3) (i2:ℕ)
    (hgcd:Int.gcd (q3LGet u s1 i1) (q3LGet u s2 i2)=1) (q:ℕ) [Fact q.Prime] :
    mapV d (Int.castRingHom (ZMod q)) F≠0:=fun h0=>by
  have hq0:q3LToAff (ZMod q) u=0:=by rw[←haff (ZMod q),h0,map_zero]
  obtain ⟨h1,h2,h3⟩:=(q3LToAff_eq_zero_iff (ZMod q) u).mp hq0
  have hdvd:∀ (s:Fin 3) (i:ℕ),(q:ℤ) ∣ q3LGet u s i:=fun s i=>by
    have hz:((q3LGet u s i:ℤ):ZMod q)=0:=by
      fin_cases s
      · have:=congrArg (fun p=>p.coeff i) h1;simpa[q3LGet,ipToPoly_coeff'] using this
      · have:=congrArg (fun p=>p.coeff i) h2;simpa[q3LGet,ipToPoly_coeff'] using this
      · have:=congrArg (fun p=>p.coeff i) h3;simpa[q3LGet,ipToPoly_coeff'] using this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz
  have hq1:q ∣ Int.gcd (q3LGet u s1 i1) (q3LGet u s2 i2) :=
    Nat.dvd_gcd (Int.natCast_dvd.mp (hdvd s1 i1)) (Int.natCast_dvd.mp (hdvd s2 i2))
  rw[hgcd] at hq1;exact (Fact.out:q.Prime).not_dvd_one hq1
lemma mapV_rat_ne_zero_of_zmod {d:ℕ} {F:V d ℤ} (q:ℕ)
    (hq:mapV d (Int.castRingHom (ZMod q)) F≠0) :
    mapV d (algebraMap ℤ ℚ) F≠0:=fun h0=>hq (by
  ext m;have hm:(F m:ℚ)=0:=congrFun h0 m;have hz:F m=0:=Int.cast_injective (α:=ℚ) (by simpa using hm);simp[mapV,hz])
private instance fact13_alg_loc (F:Type*) [Field F] [CharZero F]:Fact ((13:F)≠0):=⟨by norm_num⟩
private lemma mod7_no_lineL1 :
    ∀ x y z:ZMod 7,(x≠0\/y≠0\/z≠0)->qfPoly x y z=0->lineL1 x y z≠0:=by decide
private lemma mod7_no_t2DenW :
    ∀ x y z:ZMod 7,(x≠0\/y≠0\/z≠0)->qfPoly x y z=0->t2DenW x y z≠0:=by decide
private lemma mod7_no_t3DenW :
    ∀ x y z:ZMod 7,(x≠0\/y≠0\/z≠0)->qfPoly x y z=0->t3DenW x y z≠0:=by decide
private lemma mod17_no_Hess_aff :
    ∀ x y:ZMod 17,qfPoly x y 1=0->Hess_prim x y 1≠0:=by decide
private lemma mod17_no_Hess_inf :
    Hess_prim (1:ZMod 17) 0 0≠0/\Hess_prim (0:ZMod 17) 1 0≠0/\Hess_prim (1:ZMod 17) 1 0≠0:=by decide
theorem lineL1_ne_zero_rat {x y z:ℚ} (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0) :
    lineL1 x y z≠0:=by
  obtain ⟨xi,yi,zi,hprim,hQZ,_,_,hP⟩:=exists_prim_Z_rep (mkPt x y z hne hQ);rcases mkPt_eq_iff.mp hP with ⟨c,hc,hx,hy,hz⟩
  intro h0
  have h1:lineL1 (xi:ℚ) (yi:ℚ) (zi:ℚ)=0:=by
    have hs:lineL1 (c*xi) (c*yi) (c*zi)=c*lineL1 (xi:ℚ) (yi:ℚ) (zi:ℚ):=by simp only[lineL1];ring
    rw[←hx,←hy,←hz,h0] at hs;exact (mul_eq_zero.mp hs.symm).resolve_left hc
  have hZ:lineL1 xi yi zi=0:=Int.cast_eq_zero.mp (by simpa[lineL1] using h1)
  have hQ7:qfPoly (xi:ZMod 7) (yi:ZMod 7) (zi:ZMod 7)=0:=by
    have:=congrArg (Int.castRingHom (ZMod 7)) hQZ;simpa only[qfPoly,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,Int.coe_castRingHom] using this
  have hL7:lineL1 (xi:ZMod 7) (yi:ZMod 7) (zi:ZMod 7)=0:=by
    have:=congrArg (Int.castRingHom (ZMod 7)) hZ;simpa only[lineL1,map_add,map_zero,Int.coe_castRingHom] using this
  exact mod7_no_lineL1 _ _ _ (hprim 7 (by decide)) hQ7 hL7
theorem t2DenW_ne_zero_rat {x y z:ℚ} (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0) :
    t2DenW x y z≠0:=by
  obtain ⟨xi,yi,zi,hprim,hQZ,_,_,hP⟩:=exists_prim_Z_rep (mkPt x y z hne hQ);rcases mkPt_eq_iff.mp hP with ⟨c,hc,hx,hy,hz⟩
  intro h0
  have h1:t2DenW (xi:ℚ) (yi:ℚ) (zi:ℚ)=0:=by
    have hs:t2DenW (c*xi) (c*yi) (c*zi)=c^4*t2DenW (xi:ℚ) (yi:ℚ) (zi:ℚ):=by simp only[t2DenW];ring
    rw[←hx,←hy,←hz,h0] at hs;exact (mul_eq_zero.mp hs.symm).resolve_left (pow_ne_zero 4 hc)
  have hZ:t2DenW xi yi zi=0:=Int.cast_eq_zero.mp (by
    rw[←h1];simp only[t2DenW,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat])
  have hQ7:qfPoly (xi:ZMod 7) (yi:ZMod 7) (zi:ZMod 7)=0:=by
    have:=congrArg (Int.castRingHom (ZMod 7)) hQZ;simpa only[qfPoly,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,Int.coe_castRingHom] using this
  have hW7:t2DenW (xi:ZMod 7) (yi:ZMod 7) (zi:ZMod 7)=0:=by
    have:=congrArg (Int.castRingHom (ZMod 7)) hZ;simpa only[t2DenW,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,Int.coe_castRingHom] using this
  exact mod7_no_t2DenW _ _ _ (hprim 7 (by decide)) hQ7 hW7
private lemma mon5Val_homog {R:Type*} [CommRing R] (c x y z:R) (i:Fin 18) :
    mon5Val (c*x) (c*y) (c*z) i=c^5*mon5Val x y z i:=by
  fin_cases i <;> (dsimp[mon5Val];ring)
theorem t3DenW_ne_zero_rat {x y z:ℚ} (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0) :
    t3DenW x y z≠0:=by
  obtain ⟨xi,yi,zi,hprim,hQZ,_,_,hP⟩:=exists_prim_Z_rep (mkPt x y z hne hQ);rcases mkPt_eq_iff.mp hP with ⟨c,hc,hx,hy,hz⟩
  intro h0
  have h1:t3DenW (xi:ℚ) (yi:ℚ) (zi:ℚ)=0:=by
    have hs:t3DenW (c*xi) (c*yi) (c*zi)=c^5*t3DenW (xi:ℚ) (yi:ℚ) (zi:ℚ):=by
      simp only[t3DenW,evalDeg5];rw[Finset.mul_sum];exact Finset.sum_congr rfl fun i _=>by rw[mon5Val_homog];ring
    rw[←hx,←hy,←hz,h0] at hs;exact (mul_eq_zero.mp hs.symm).resolve_left (pow_ne_zero 5 hc)
  have hZ:t3DenW xi yi zi=0:=Int.cast_eq_zero.mp (by
    have hm:=map_evalDeg5 (Int.castRingHom ℚ) (t3CwVec 0) xi yi zi;simpa only[t3DenW,Int.coe_castRingHom] using hm.trans h1)
  have hQ7:qfPoly (xi:ZMod 7) (yi:ZMod 7) (zi:ZMod 7)=0:=by
    have:=congrArg (Int.castRingHom (ZMod 7)) hQZ;simpa only[qfPoly,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,Int.coe_castRingHom] using this
  have hW7:t3DenW (xi:ZMod 7) (yi:ZMod 7) (zi:ZMod 7)=0:=by
    have hm:=map_evalDeg5 (Int.castRingHom (ZMod 7)) (t3CwVec 0) xi yi zi;rw[show evalDeg5 (t3CwVec 0) xi yi zi=0 from hZ,map_zero] at hm;simpa only[t3DenW,Int.coe_castRingHom] using hm.symm
  exact mod7_no_t3DenW _ _ _ (hprim 7 (by decide)) hQ7 hW7
theorem Hess_prim_ne_zero_rat {x y z:ℚ} (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0) :
    Hess_prim x y z≠0:=by
  obtain ⟨xi,yi,zi,hprim,hQZ,_,_,hP⟩:=exists_prim_Z_rep (mkPt x y z hne hQ);rcases mkPt_eq_iff.mp hP with ⟨c,hc,hx,hy,hz⟩
  intro h0
  have h1:Hess_prim (xi:ℚ) (yi:ℚ) (zi:ℚ)=0:=by
    have hs:=Hess_prim_homog c (xi:ℚ) (yi:ℚ) (zi:ℚ);rw[←hx,←hy,←hz,h0] at hs;exact (mul_eq_zero.mp hs.symm).resolve_left (pow_ne_zero 6 hc)
  have hZ:Hess_prim xi yi zi=0:=Int.cast_eq_zero.mp (by
    rw[←h1];simp only[Hess_prim,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat])
  have hQ17:qfPoly (xi:ZMod 17) (yi:ZMod 17) (zi:ZMod 17)=0:=by
    have:=congrArg (Int.castRingHom (ZMod 17)) hQZ;simpa only[qfPoly,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,Int.coe_castRingHom] using this
  have hH17:Hess_prim (xi:ZMod 17) (yi:ZMod 17) (zi:ZMod 17)=0:=by
    have:=congrArg (Int.castRingHom (ZMod 17)) hZ;simpa only[Hess_prim,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,Int.coe_castRingHom] using this
  by_cases hz17:(zi:ZMod 17)=0
  · rw[hz17] at hQ17 hH17
    have hfac:(xi:ZMod 17)*(yi:ZMod 17)^2*((yi:ZMod 17)-(xi:ZMod 17))=0:=by
      unfold qfPoly at hQ17;linear_combination hQ17
    have hne17:(xi:ZMod 17)≠0\/(yi:ZMod 17)≠0:=by
      rcases hprim 17 (by decide) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hz17 h
    rcases mul_eq_zero.mp hfac with hxy | hyx
    · rcases mul_eq_zero.mp hxy with hx0 | hy2
      · have hy0:(yi:ZMod 17)≠0:=hne17.resolve_left (not_not.mpr hx0)
        have hs:=Hess_prim_homog (yi:ZMod 17) 0 1 0;rw[mul_zero,mul_one] at hs;rw[hx0,hs] at hH17;exact mod17_no_Hess_inf.2.1 ((mul_eq_zero.mp hH17).resolve_left (pow_ne_zero 6 hy0))
      · have hy0:(yi:ZMod 17)=0:=eq_zero_of_pow_eq_zero hy2
        have hx0:(xi:ZMod 17)≠0:=hne17.resolve_right (not_not.mpr hy0);have hs:=Hess_prim_homog (xi:ZMod 17) 1 0 0;rw[mul_zero,mul_one] at hs;rw[hy0,hs] at hH17;exact mod17_no_Hess_inf.1 ((mul_eq_zero.mp hH17).resolve_left (pow_ne_zero 6 hx0))
    · have hye:(yi:ZMod 17)=(xi:ZMod 17):=sub_eq_zero.mp hyx
      have hx0:(xi:ZMod 17)≠0:=by rcases hne17 with h | h <;> [exact h;rwa[hye] at h]
      have hs:=Hess_prim_homog (xi:ZMod 17) 1 1 0;rw[mul_zero,mul_one] at hs;rw[hye,hs] at hH17;exact mod17_no_Hess_inf.2.2 ((mul_eq_zero.mp hH17).resolve_left (pow_ne_zero 6 hx0))
  · have hQ1:qfPoly ((xi:ZMod 17)*(zi:ZMod 17)⁻¹) ((yi:ZMod 17)*(zi:ZMod 17)⁻¹) 1=0:=by
      have h:=qfPoly_homog (zi:ZMod 17)⁻¹ (xi:ZMod 17) (yi:ZMod 17) (zi:ZMod 17);rw[inv_mul_cancel₀ hz17,mul_comm _ (xi:ZMod 17),mul_comm _ (yi:ZMod 17),hQ17,mul_zero] at h;exact h
    have hH1:Hess_prim ((xi:ZMod 17)*(zi:ZMod 17)⁻¹) ((yi:ZMod 17)*(zi:ZMod 17)⁻¹) 1=0:=by
      have h:=Hess_prim_homog (zi:ZMod 17)⁻¹ (xi:ZMod 17) (yi:ZMod 17) (zi:ZMod 17);rw[inv_mul_cancel₀ hz17,mul_comm _ (xi:ZMod 17),mul_comm _ (yi:ZMod 17),hH17,mul_zero] at h;exact h
    exact mod17_no_Hess_aff _ _ hQ1 hH1
theorem nine_factors_ne_zero {x y z:ℚ} (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0)
    (hNK:NotKnownRatPt (mkPt x y z hne hQ)) :
    z≠0/\x-z≠0/\x-y - z≠0/\lineL1 x y z≠0/\Hess_prim x y z≠0/\lineL0 x y z≠0/\qfDx x y z≠0/\F4_prim x y z≠0/\G5_prim x y z≠0:=by
  have hz:z≠0:=fun h0=>by
    subst h0;have hfac:x*y^2*(y-x)=0:=by unfold qfPoly at hQ;linear_combination hQ
    rcases mul_eq_zero.mp hfac with hxy | hyx
    · rcases mul_eq_zero.mp hxy with rfl | hy2
      · have hy0:y≠0:=by rcases hne with h | h | h <;> [exact absurd rfl h;exact h;exact absurd rfl h]
        exact hNK.2.1 (mkPt_eq_iff.mpr ⟨y,hy0,by ring,by ring,by ring⟩)
      · have hy0:y=0:=eq_zero_of_pow_eq_zero hy2;subst hy0
        have hx0:x≠0:=by rcases hne with h | h | h <;> [exact h;exact absurd rfl h;exact absurd rfl h]
        exact hNK.1 (mkPt_eq_iff.mpr ⟨x,hx0,by ring,by ring,by ring⟩)
    · have hye:y=x:=sub_eq_zero.mp hyx;subst hye
      have hy0:y≠0:=by rcases hne with h | h | h <;> [exact h;exact h;exact absurd rfl h]
      exact hNK.2.2.1 (mkPt_eq_iff.mpr ⟨y,hy0,by ring,by ring,by ring⟩)
  set xa:=x/z;set ya:=y/z
  have hQa:qfPoly xa ya 1=0:=by
    have h:=qfPoly_homog z⁻¹ x y z;rw[inv_mul_cancel₀ hz,←div_eq_inv_mul,←div_eq_inv_mul,hQ,mul_zero] at h;exact h
  have hP_aff:mkPt x y z hne hQ=mkAffPt xa ya hQa :=
    mkPt_eq_iff.mpr ⟨z,hz,by dsimp only[xa];field_simp[hz],by dsimp only[ya];field_simp[hz],by ring⟩
  have hxz:x-z≠0:=fun h0=>by
    have hxa:xa=1:=by dsimp[xa];exact div_eq_one_iff_eq hz |>.mpr (sub_eq_zero.mp h0)
    rw[hxa] at hQa;have hfac:ya*(ya-1)*(ya+1)=0:=by unfold qfPoly at hQa;linear_combination hQa
    rcases mul_eq_zero.mp hfac with hy01 | hym1
    · rcases mul_eq_zero.mp hy01 with hy0 | hy1
      · exact hNK.2.2.2.1 (hP_aff.trans (mkPt_eq_iff.mpr ⟨1,one_ne_zero,by simp[hxa],by simp[hy0],by ring⟩))
      · exact hNK.2.2.2.2.1 (hP_aff.trans (mkPt_eq_iff.mpr ⟨1,one_ne_zero,by simp[hxa],by linarith,by ring⟩))
    · exact hNK.2.2.2.2.2.1 (hP_aff.trans (mkPt_eq_iff.mpr ⟨1,one_ne_zero,by simp[hxa],by linarith,by ring⟩))
  have hxyz:x-y - z≠0:=fun h0=>by
    have hxa:xa=ya+1:=by dsimp[xa,ya];field_simp[hz];linear_combination h0
    rw[hxa] at hQa;have hfac:ya*(2*ya-3)=0:=by unfold qfPoly at hQa;linear_combination hQa
    rcases mul_eq_zero.mp hfac with hy0 | hy32
    · exact hNK.2.2.2.1 (hP_aff.trans (mkPt_eq_iff.mpr ⟨1,one_ne_zero,by linarith,by linarith,by ring⟩))
    · exact hNK.2.2.2.2.2.2 (hP_aff.trans (mkPt_eq_iff.mpr ⟨1/2,by norm_num,by linarith,by linarith,by ring⟩))
  have hL0:lineL0 x y z≠0:=fun h0=>by
    have hya:ya=-3:=by dsimp[ya];unfold lineL0 at h0;field_simp[hz];linear_combination h0
    rw[hya] at hQa;have hcub:(19:ℚ)+(-32)*xa+(-12)*xa^2+1*xa^3=0:=by unfold qfPoly at hQa;linear_combination hQa
    exact rat_root_mod_p (d:=3) 7 ![19,-32,-12,1]
      (by decide:∀ a b:ZMod 7,(a≠0\/b≠0)->∑ i:Fin 4,((![19,-32,-12,1]:Fin 4->ℤ) i:ZMod 7)*a^i.val*b^(3-i.val)≠0)
      xa (by simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,Matrix.cons_val_zero,pow_zero,add_zero];push_cast;linear_combination hcub)
  have hqx:qfDx x y z≠0:=fun h0=>by
    have hqa:qfDx xa ya 1=0:=by
      have h:qfDx (z⁻¹*x) (z⁻¹*y) (z⁻¹*z)=z⁻¹^3*qfDx x y z:=by simp only[qfDx];ring
      rw[inv_mul_cancel₀ hz,←div_eq_inv_mul,←div_eq_inv_mul,h0,mul_zero] at h;exact h
    have hR:=qfDx_elim xa ya;rw[hQa,hqa,mul_zero,mul_zero,add_zero] at hR
    exact rat_root_mod_p (d:=10) 3 ![-32,96,-165,308,-382,248,-119,52,-14,4,-1]
      (by decide:∀ a b:ZMod 3,(a≠0\/b≠0)->∑ i:Fin 11,((![-32,96,-165,308,-382,248,-119,52,-14,4,-1]:Fin 11->ℤ) i:ZMod 3)*a^i.val*b^(10-i.val)≠0)
      ya (by simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,Matrix.cons_val_zero,pow_zero,add_zero];push_cast;unfold R_qx at hR;linear_combination -hR)
  have hy_ne_1:ya≠1:=fun hy1=>by
    rw[hy1] at hQa;have hfac:(xa-1)*(xa^2-3*xa+1)=0:=by unfold qfPoly at hQa;linear_combination hQa
    rcases mul_eq_zero.mp hfac with hx1 | hquad
    · exact hNK.2.2.2.2.1 (hP_aff.trans (mkPt_eq_iff.mpr ⟨1,one_ne_zero,by linarith,by linarith,by ring⟩))
    · exact rat_root_mod_p (d:=2) 3 ![1,-3,1]
        (by decide:∀ a b:ZMod 3,(a≠0\/b≠0)->∑ i:Fin 3,((![1,-3,1]:Fin 3->ℤ) i:ZMod 3)*a^i.val*b^(2-i.val)≠0)
        xa (by simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,Matrix.cons_val_zero,pow_zero,add_zero];push_cast;linear_combination hquad)
  have hy_ne_m1:ya≠-1:=fun hym1=>by
    rw[hym1] at hQa;have hfac:(xa-1)*(xa^2-3*xa-5)=0:=by unfold qfPoly at hQa;linear_combination hQa
    rcases mul_eq_zero.mp hfac with hx1 | hquad
    · exact hNK.2.2.2.2.2.1 (hP_aff.trans (mkPt_eq_iff.mpr ⟨1,one_ne_zero,by linarith,by linarith,by ring⟩))
    · exact rat_root_mod_p (d:=2) 3 ![-5,-3,1]
        (by decide:∀ a b:ZMod 3,(a≠0\/b≠0)->∑ i:Fin 3,((![-5,-3,1]:Fin 3->ℤ) i:ZMod 3)*a^i.val*b^(2-i.val)≠0)
        xa (by simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,Matrix.cons_val_zero,pow_zero,add_zero];push_cast;linear_combination hquad)
  have hF4:F4_prim x y z≠0:=fun h0=>by
    have hfa:F4 xa ya 1=0:=by
      have h1:=F4_prim_homog z⁻¹ x y z;rw[inv_mul_cancel₀ hz,h0,mul_zero] at h1;have h2:=nine_mul_F4_prim xa ya 1;rw[←div_eq_inv_mul,←div_eq_inv_mul] at h1;rw[h1,hQa] at h2;linear_combination -h2
    have hel:=Stage2.F4_elim xa ya;rw[hfa,hQa,mul_zero,mul_zero,add_zero] at hel
    have hS7:S7Poly ya=0:=by
      have h1:=(mul_eq_zero.mp hel.symm).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hy_ne_1))
        (by intro h;exact hy_ne_m1 (by linarith)))
      exact h1
    exact rat_root_mod_p (d:=7) 3 ![-224,1088,-2151,2257,-1374,490,-96,8]
      (by decide:∀ a b:ZMod 3,(a≠0\/b≠0)->∑ i:Fin 8,((![-224,1088,-2151,2257,-1374,490,-96,8]:Fin 8->ℤ) i:ZMod 3)*a^i.val*b^(7-i.val)≠0)
      ya (by simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,Matrix.cons_val_zero,pow_zero,add_zero];push_cast;unfold S7Poly at hS7;linear_combination hS7)
  have hG5:G5_prim x y z≠0:=fun h0=>by
    have hga:G5 xa ya 1=0:=by
      have h1:=G5_prim_homog z⁻¹ x y z;rw[inv_mul_cancel₀ hz,h0,mul_zero] at h1;have h2:=four_mul_G5_prim xa ya 1;rw[←div_eq_inv_mul,←div_eq_inv_mul] at h1;rw[h1,hQa] at h2;linear_combination -h2
    have hel:=Stage2.G5_elim xa ya;rw[hga,hQa,mul_zero,mul_zero,add_zero] at hel
    have hprod:S2Poly ya*S6Poly ya=0:=by
      have h1:(64*(ya+1))*(S2Poly ya*S6Poly ya)=0:=by linear_combination -hel
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) (by intro h;exact hy_ne_m1 (by linarith)))
    rcases mul_eq_zero.mp hprod with hS2 | hS6
    · exact rat_root_mod_p (d:=2) 2 ![-1,-1,3]
        (by decide:∀ a b:ZMod 2,(a≠0\/b≠0)->∑ i:Fin 3,((![-1,-1,3]:Fin 3->ℤ) i:ZMod 2)*a^i.val*b^(2-i.val)≠0)
        ya (by simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,Matrix.cons_val_zero,pow_zero,add_zero];push_cast;unfold S2Poly at hS2;linear_combination hS2)
    · exact rat_root_mod_p (d:=6) 2 ![75,-35,-34,-79,-2,-3,3]
        (by decide:∀ a b:ZMod 2,(a≠0\/b≠0)->∑ i:Fin 7,((![75,-35,-34,-79,-2,-3,3]:Fin 7->ℤ) i:ZMod 2)*a^i.val*b^(6-i.val)≠0)
        ya (by simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,Matrix.cons_val_zero,pow_zero,add_zero];push_cast;unfold S6Poly at hS6;linear_combination hS6)
  exact ⟨hz,hxz,hxyz,lineL1_ne_zero_rat hne hQ,Hess_prim_ne_zero_rat hne hQ,hL0,hqx,hF4,hG5⟩
theorem psi1PrimVal_ne_zero {P:QfPoint ℚ} (hNK:NotKnownRatPt P):psi1PrimVal P≠0:=by
  induction P using Quotient.inductionOn with
  | h t =>
    obtain ⟨hz,_,_,hL1,hH,hL0,hqx,hF4,_⟩:=nine_factors_ne_zero t.hne t.hQ hNK;change psi1PrimVal (mkPt t.x t.y t.z t.hne t.hQ)≠0;rw[psi1PrimVal_mkPt]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hF4) hqx) (pow_ne_zero 13 hL0))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 9 hz) hH) (pow_ne_zero 13 hL1))
theorem psi2PrimVal_ne_zero {P:QfPoint ℚ} (hNK:NotKnownRatPt P):psi2PrimVal P≠0:=by
  induction P using Quotient.inductionOn with
  | h t =>
    obtain ⟨hz,hxz,hxyz,_,_,_,_,hF4,hG5⟩:=nine_factors_ne_zero t.hne t.hQ hNK;change psi2PrimVal (mkPt t.x t.y t.z t.hne t.hQ)≠0;rw[psi2PrimVal_mkPt];exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hG5 hxyz)) (mul_ne_zero (mul_ne_zero hF4 hxz) hz)
end Stage4
end BdmtvSplitCartan13

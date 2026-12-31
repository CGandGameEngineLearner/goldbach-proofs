import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayInterResidual
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis

-- SPDX-License-Identifier: Apache-2.0

namespace BdmtvSplitCartan13
namespace Stage4
open scoped Polynomial Classical
open Stage2
open Finsupp (single single_eq_same single_eq_of_ne single_nonneg support_single_subset support_add mem_support_iff notMem_support_iff)
open IsLocalRing (residue ResidueField maximalIdeal mem_maximalIdeal residue_surjective)
open MvPolynomial (C X aeval monomial coeff_C_mul coeff_X coeff_sum coeff_map coeff_monomial eval_C eval_X eval_map eval₂_C eval₂_X aeval_C aeval_X algebraMap_eq C_ne_zero funext_iff)
private instance fact13_alg_top (F:Type*) [Field F] [CharZero F]:Fact ((13:F)≠0):=⟨by norm_num⟩
private abbrev mVA {d:ℕ} (R:Type*) [CommRing R] (f:V d ℤ):V d R:=mapV d (Int.castRingHom R) f
private abbrev mVQA {d:ℕ} (f:V d ℤ):V d ℚ:=mapV d (algebraMap ℤ ℚ) f
noncomputable def D0_alt:Stage2.Div ℚ :=
  divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ)-(divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ)-Finsupp.single (ptPlace (P0_pt ℚ)) 1)
theorem degDiv_D0_alt:degDiv D0_alt=1:=by
  rw[D0_alt,map_sub,map_sub,degDiv_divHom,degDiv_divHom,degDiv_single,placeDeg_ptPlace];norm_num
theorem D0_alt_sub_P0_eq_divFunc :
    D0_alt-Finsupp.single (ptPlace (P0_pt ℚ)) 1 =
      divFuncRaw (toFuncFieldUnit 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ) /
        toFuncFieldUnit 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ)):=by
  have h1:D0_alt-Finsupp.single (ptPlace (P0_pt ℚ)) 1 =
      divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ)-divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ):=by
    dsimp only[D0_alt];abel
  rw[h1];ext v;simp only[divHom,divFuncRaw_apply,ordAt_div,Finsupp.sub_apply,Finsupp.add_apply];ring
noncomputable def ptDiff (P Q:QfPoint ℚ):Stage2.Div0 ℚ :=
  ⟨Finsupp.single (ptPlace P) 1-Finsupp.single (ptPlace Q) 1,by
    show degDiv _=0
    rw[map_sub,degDiv_single,degDiv_single,placeDeg_ptPlace,placeDeg_ptPlace,sub_self]⟩
noncomputable def Eclean1 (P:QfPoint ℚ):Stage2.Div0 ℚ :=
  ⟨(3:ℤ)•T2Div (Finsupp.single (ptPlace P) 1)-tanResDiv P+(3:ℤ)•Finsupp.single (ptPlace (P1_pt ℚ)) 1+(3:ℤ)•Finsupp.single (ptPlace (P4_pt ℚ)) 1-(13:ℤ)•D0_alt,by
    show degDiv _=0
    rw[map_sub,map_add,map_add,map_sub,map_zsmul,map_zsmul,map_zsmul,map_zsmul,degDiv_T2Div,degDiv_tanResDiv,degDiv_D0_alt,degDiv_single,degDiv_single,degDiv_single,placeDeg_ptPlace,placeDeg_ptPlace,placeDeg_ptPlace];norm_num⟩
noncomputable def Eclean2 (P:QfPoint ℚ):Stage2.Div0 ℚ :=
  ⟨T3DivPt P-T2Div (Finsupp.single (ptPlace P) 1)-Finsupp.single (ptPlace (P1_pt ℚ)) 1+(2:ℤ)•Finsupp.single (ptPlace (P2_pt ℚ)) 1-(2:ℤ)•Finsupp.single (ptPlace (P4_pt ℚ)) 1,by
    show degDiv _=0
    rw[map_sub,map_add,map_sub,map_sub,map_zsmul,map_zsmul,degDiv_T3DivPt,degDiv_T2Div,degDiv_single,degDiv_single,degDiv_single,degDiv_single,placeDeg_ptPlace,placeDeg_ptPlace,placeDeg_ptPlace,placeDeg_ptPlace];norm_num⟩
private lemma mkPic0_ptDiff_eq_jEmb (P:QfPoint ℚ) :
    mkPic0 (ptDiff P (P0_pt ℚ)).1 (ptDiff P (P0_pt ℚ)).2=jEmb P:=by
  change QuotientAddGroup.mk _=QuotientAddGroup.mk _;congr 1;apply Subtype.ext
  change Finsupp.single (ptPlace P) 1-Finsupp.single (ptPlace (P0_pt ℚ)) 1 =
    Finsupp.single (ptPlace P) 1-Finsupp.single (Place.inf .P0) 1
  rw[ptPlace_P0]
private lemma H_Z_eq_sum_inf :
    H_Z ℚ=(2:ℤ)•Finsupp.single (ptPlace (P0_pt ℚ)) 1+Finsupp.single (ptPlace (P1_pt ℚ)) 1+Finsupp.single (ptPlace (P2_pt ℚ)) 1:=by
  ext v;simp only[Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,ptPlace_P0,ptPlace_P1,ptPlace_P2]
  cases v with
  | inl p =>
    rw[H_Z_apply_fin,Finsupp.single_eq_of_ne (by simp),Finsupp.single_eq_of_ne (by simp),Finsupp.single_eq_of_ne (by simp)];norm_num
  | inr i =>
    cases i <;> simp[H_Z_apply_P0,H_Z_apply_P1,H_Z_apply_P2]
theorem mkPic0_Eclean1 (P:QfPoint ℚ) :
    mkPic0 (Eclean1 P).1 (Eclean1 P).2 =
      (3:ℤ)•T2Endo (jEmb P)+(2:ℤ)•jEmb P+((2:ℤ)•D1_pic0 ℚ - D2_pic0 ℚ+(3:ℤ)•D4_pic0 ℚ):=by
  set uT:(QfFuncField ℚ)ˣ:=toFuncFieldUnit 1 (tanLineV1 P) (tanLineV1_ne_zero P)
  set uL:(QfFuncField ℚ)ˣ :=
    toFuncFieldUnit 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ)/toFuncFieldUnit 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ)
  have hdiv_T:divHom 1 (tanLineV1 P) (tanLineV1_ne_zero P)-H_Z ℚ=divFuncRaw uT:=by
    ext v;simp only[divHom,uT,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul];ring
  have hT2P0:T2Div (Finsupp.single (ptPlace (P0_pt ℚ)) 1)=(3:ℤ)•Finsupp.single (ptPlace (P0_pt ℚ)) 1:=by
    rw[T2Div_single_one,ptPlace_P0,T2Place_P0 ℚ]
  have hdecomp:(Eclean1 P).1 =
      (3:ℤ)•T2Div (ptDiff P (P0_pt ℚ)).1+(2:ℤ)•(ptDiff P (P0_pt ℚ)).1+((2:ℤ)•(ptDiff (P1_pt ℚ) (P0_pt ℚ)).1-(ptDiff (P2_pt ℚ) (P0_pt ℚ)).1+(3:ℤ)•(ptDiff (P4_pt ℚ) (P0_pt ℚ)).1)-divFuncRaw uT-(13:ℤ)•divFuncRaw uL:=by
    have hD0:D0_alt=Finsupp.single (ptPlace (P0_pt ℚ)) 1+divFuncRaw uL:=by
      rw[←D0_alt_sub_P0_eq_divFunc];abel
    have hTR:tanResDiv P=H_Z ℚ+divFuncRaw uT-(2:ℤ)•Finsupp.single (ptPlace P) 1:=by
      rw[tanResDiv,←hdiv_T];abel
    change (3:ℤ)•T2Div (Finsupp.single (ptPlace P) 1)-tanResDiv P+(3:ℤ)•Finsupp.single (ptPlace (P1_pt ℚ)) 1+(3:ℤ)•Finsupp.single (ptPlace (P4_pt ℚ)) 1-(13:ℤ)•D0_alt=_;rw[hTR,hD0,H_Z_eq_sum_inf];simp only[ptDiff,map_sub,hT2P0];module
  have hprin:(Eclean1 P).1-((3:ℤ)•T2Div (ptDiff P (P0_pt ℚ)).1+(2:ℤ)•(ptDiff P (P0_pt ℚ)).1+((2:ℤ)•(ptDiff (P1_pt ℚ) (P0_pt ℚ)).1-(ptDiff (P2_pt ℚ) (P0_pt ℚ)).1+(3:ℤ)•(ptDiff (P4_pt ℚ) (P0_pt ℚ)).1)) =
      divFuncRaw (uT⁻¹*uL^(-13:ℤ)):=by
    have hzpow:divFuncRaw (uL^(-13:ℤ))=(-13:ℤ)•divFuncRaw uL:=by
      ext v;rw[divFuncRaw_apply,Finsupp.smul_apply,smul_eq_mul,divFuncRaw_apply,ordAt_zpow]
    rw[hdecomp,divFuncRaw_mul,divFuncRaw_inv,hzpow];module
  rw[←mkPic0_ptDiff_eq_jEmb P,T2Endo_mkPic0 _ (ptDiff P (P0_pt ℚ)).2]
  have hD1:D1_pic0 ℚ=mkPic0 (ptDiff (P1_pt ℚ) (P0_pt ℚ)).1 (ptDiff (P1_pt ℚ) (P0_pt ℚ)).2 :=
    (mkPic0_ptDiff_eq_jEmb (P1_pt ℚ)).symm
  have hD2:D2_pic0 ℚ=mkPic0 (ptDiff (P2_pt ℚ) (P0_pt ℚ)).1 (ptDiff (P2_pt ℚ) (P0_pt ℚ)).2 :=
    (mkPic0_ptDiff_eq_jEmb (P2_pt ℚ)).symm
  have hD4:D4_pic0 ℚ=mkPic0 (ptDiff (P4_pt ℚ) (P0_pt ℚ)).1 (ptDiff (P4_pt ℚ) (P0_pt ℚ)).2 :=
    (mkPic0_ptDiff_eq_jEmb (P4_pt ℚ)).symm
  rw[hD1,hD2,hD4];apply sub_eq_zero.mp;change QuotientAddGroup.mk _-((3:ℤ)•QuotientAddGroup.mk _+(2:ℤ)•QuotientAddGroup.mk _+((2:ℤ)•QuotientAddGroup.mk _-QuotientAddGroup.mk _+(3:ℤ)•QuotientAddGroup.mk _))=0
  rw[←QuotientAddGroup.mk_zsmul,←QuotientAddGroup.mk_zsmul,←QuotientAddGroup.mk_zsmul,←QuotientAddGroup.mk_zsmul,←QuotientAddGroup.mk_sub,←QuotientAddGroup.mk_add,←QuotientAddGroup.mk_add,←QuotientAddGroup.mk_add,←QuotientAddGroup.mk_sub,QuotientAddGroup.eq_zero_iff];exact ⟨uT⁻¹*uL^(-13:ℤ),Subtype.ext hprin.symm⟩
theorem mkPic0_Eclean2 (P:QfPoint ℚ) :
    mkPic0 (Eclean2 P).1 (Eclean2 P).2 =
      -T2Endo (T2Endo (jEmb P))-(3:ℤ)•T2Endo (jEmb P)+(-D1_pic0 ℚ+(2:ℤ)•D2_pic0 ℚ - (2:ℤ)•D4_pic0 ℚ):=by
  have hT3:=T3DivPt_pic0_eq P
  have hT2P0:T2Div (Finsupp.single (ptPlace (P0_pt ℚ)) 1)=(3:ℤ)•Finsupp.single (ptPlace (P0_pt ℚ)) 1:=by
    rw[T2Div_single_one,ptPlace_P0,T2Place_P0 ℚ]
  have hdecomp:(Eclean2 P).1 =
      (T3DivPt P-(4:ℤ)•Finsupp.single (ptPlace (P0_pt ℚ)) 1)-T2Div (ptDiff P (P0_pt ℚ)).1+(-(ptDiff (P1_pt ℚ) (P0_pt ℚ)).1+(2:ℤ)•(ptDiff (P2_pt ℚ) (P0_pt ℚ)).1-(2:ℤ)•(ptDiff (P4_pt ℚ) (P0_pt ℚ)).1):=by
    change T3DivPt P-T2Div (Finsupp.single (ptPlace P) 1)-Finsupp.single (ptPlace (P1_pt ℚ)) 1+(2:ℤ)•Finsupp.single (ptPlace (P2_pt ℚ)) 1-(2:ℤ)•Finsupp.single (ptPlace (P4_pt ℚ)) 1=_;simp only[ptDiff,map_sub,hT2P0];module
  have hD1:D1_pic0 ℚ=mkPic0 (ptDiff (P1_pt ℚ) (P0_pt ℚ)).1 (ptDiff (P1_pt ℚ) (P0_pt ℚ)).2 :=
    (mkPic0_ptDiff_eq_jEmb (P1_pt ℚ)).symm
  have hD2:D2_pic0 ℚ=mkPic0 (ptDiff (P2_pt ℚ) (P0_pt ℚ)).1 (ptDiff (P2_pt ℚ) (P0_pt ℚ)).2 :=
    (mkPic0_ptDiff_eq_jEmb (P2_pt ℚ)).symm
  have hD4:D4_pic0 ℚ=mkPic0 (ptDiff (P4_pt ℚ) (P0_pt ℚ)).1 (ptDiff (P4_pt ℚ) (P0_pt ℚ)).2 :=
    (mkPic0_ptDiff_eq_jEmb (P4_pt ℚ)).symm
  have hrel:mkPic0 (Eclean2 P).1 (Eclean2 P).2 =
      mkPic0 (T3DivPt P-(4:ℤ)•Finsupp.single (ptPlace (P0_pt ℚ)) 1) (by
        rw[map_sub,map_zsmul,degDiv_T3DivPt,degDiv_single,placeDeg_ptPlace];norm_num)-T2Endo (jEmb P)+(-D1_pic0 ℚ+(2:ℤ)•D2_pic0 ℚ - (2:ℤ)•D4_pic0 ℚ):=by
    rw[←mkPic0_ptDiff_eq_jEmb P,T2Endo_mkPic0 _ (ptDiff P (P0_pt ℚ)).2,hD1,hD2,hD4];change QuotientAddGroup.mk _=QuotientAddGroup.mk _-QuotientAddGroup.mk _+(-QuotientAddGroup.mk _+(2:ℤ)•QuotientAddGroup.mk _-(2:ℤ)•QuotientAddGroup.mk _);rw[←QuotientAddGroup.mk_neg,←QuotientAddGroup.mk_zsmul,←QuotientAddGroup.mk_zsmul,←QuotientAddGroup.mk_add,←QuotientAddGroup.mk_sub,←QuotientAddGroup.mk_sub,←QuotientAddGroup.mk_add];congr 1;exact Subtype.ext hdecomp
  rw[hrel,hT3];module
private noncomputable abbrev pInfA (F:Type*) [Field F] (i:InfPlace):Stage2.Div F:=Finsupp.single (Place.inf i) 1
private noncomputable abbrev pPtA {F:Type*} [Field F] (P:QfPoint F):Stage2.Div F:=Finsupp.single (ptPlace P) 1
def g5PrimVec:Fin 18->ℤ:=![0,-1,4,-2,-3,6,-4,-1,0,-9,0,3,0,0,-1,3,-5,4]
def G5_V5_prim:V 5 ℤ:=mkV5 g5PrimVec
lemma evalV_G5_V5_prim {R:Type*} [CommRing R] (x y z:R) :
    evalV 5 (mVA R G5_V5_prim) x y z=G5_prim x y z:=by
  rw[mVA,G5_V5_prim,mapV_mkV5,evalV_mkV5];simp only[mon5Val,g5PrimVec,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,G5_prim,Int.coe_castRingHom,Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat,zero_mul,add_zero,zero_add];ring
lemma mapV_G5_V5_prim_ne_zero (R:Type*) [CommRing R] [Nontrivial R]:mVA R G5_V5_prim≠0:=fun h0=>by
  have:=congrFun h0 ⟨(4,1,0),by decide⟩
  simp[mVA,mapV,G5_V5_prim,mkV5,g5PrimVec] at this
private lemma hasOrdGe_const1_sub (p:InfPlace) :
    HasOrdGe (F:=ℚ) (Place.inf p) ((1:QfFuncField ℚ)-ipEval [1] (1/affYK ℚ)) 7:=by
  rw[show (1:QfFuncField ℚ)-ipEval [1] (1/affYK ℚ)=0 by simp[ipEval]];exact HasOrdGe.zero _ 7
private lemma hasOrdGe_t_sub (p:InfPlace) :
    HasOrdGe (F:=ℚ) (Place.inf p) ((1/affYK ℚ)-ipEval [0,1] (1/affYK ℚ)) 7:=by
  rw[show (1/affYK ℚ)-ipEval [0,1] (1/affYK ℚ)=0 by simp[ipEval]];exact HasOrdGe.zero _ 7
lemma divHom_F4_V4_prim_eq :
    divHom 4 (mVQA F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ) =
      (4:ℤ)•pInfA ℚ .P1+(3:ℤ)•pInfA ℚ .P2+pPtA (P4_pt ℚ)+pPtA (P5_pt ℚ)+Finsupp.single V_S7 1:=by
  have hQ:=mapV_F4_V4_prim_ne_zero ℚ
  have hP1:(4:ℤ)<= divHom 4 (mVQA F4_V4_prim) hQ (Place.inf .P1):=by
    obtain ⟨ht1,hx0,hxd⟩:=p1_x_approx ℚ;have happ:=evalV4Ip_approx ht1 f4PrimVec hx0 (HasOrdGe.one _) (ht1.mono (by omega)) hxd (hasOrdGe_const1_sub .P1) (hasOrdGe_t_sub .P1)
    have ht4:(evalV4Ip 7 f4PrimVec p1X7L [1] [0,1]).take 4=List.replicate 4 0:=by decide +kernel
    exact divHom_P12_of_approx (Or.inl rfl) hQ happ (by decide) fun j hj=>by rw[list_getD_eq_zero_of_take_replicate ht4 hj,Int.cast_zero]
  have hP2:(3:ℤ)<= divHom 4 (mVQA F4_V4_prim) hQ (Place.inf .P2):=by
    obtain ⟨ht1,hx0,hxd⟩:=p2_x_approx ℚ;have happ:=evalV4Ip_approx ht1 f4PrimVec hx0 (HasOrdGe.one _) (ht1.mono (by omega)) hxd (hasOrdGe_const1_sub .P2) (hasOrdGe_t_sub .P2)
    have ht3:(evalV4Ip 7 f4PrimVec p2X7L [1] [0,1]).take 3=List.replicate 3 0:=by decide +kernel
    exact divHom_P12_of_approx (Or.inr rfl) hQ happ (by decide) fun j hj=>by rw[list_getD_eq_zero_of_take_replicate ht3 hj,Int.cast_zero]
  have hP4:(1:ℤ)<= divHom 4 (mVQA F4_V4_prim) hQ (ptPlace (P4_pt ℚ)) :=
    val_ge_one_of_evalV_zero hQ (x:=1) (y:=1) (z:=1) (Or.inl one_ne_zero) (by unfold qfPoly;norm_num)
      (by have:=evalV_F4_V4_prim (R:=ℚ) 1 1 1;norm_num at this;exact this)
  have hP5:(1:ℤ)<= divHom 4 (mVQA F4_V4_prim) hQ (ptPlace (P5_pt ℚ)) :=
    val_ge_one_of_evalV_zero hQ (x:=1) (y:=-1) (z:=1) (Or.inl one_ne_zero) (by unfold qfPoly;norm_num)
      (by have:=evalV_F4_V4_prim (R:=ℚ) 1 (-1) 1;norm_num at this;exact this)
  have hS7:(1:ℤ)<= divHom 4 (mVQA F4_V4_prim) hQ V_S7 :=
    le_of_single_mem (s7Data.mem_divHom_of_q3 _ hQ (v4ToQ3 f4PrimVec) (toAffFunc_mkV4R ℚ f4PrimVec) (by decide +kernel))
  have h45:ptPlace (P4_pt ℚ)≠ptPlace (P5_pt ℚ):=fun h=>by
    rcases mkPt_eq_iff.mp (ptPlace_injective ℚ h) with ⟨c,_,hx,hy,_⟩;linarith
  have hS7d:placeDeg V_S7≠1:=by rw[placeDeg_V_S7];decide
  have h1:=single_le_of_val (divHom_nonneg 4 _ hQ) hP1;have h2:=add_single_le h1 (by simp) hP2
  have h3:=add_single_le h2 (by
    have h14:Place.inf .P1≠ptPlace (P4_pt ℚ):=(mkPt_ne_inf _ _ one_ne_zero .P1).symm;have h24:Place.inf .P2≠ptPlace (P4_pt ℚ):=(mkPt_ne_inf _ _ one_ne_zero .P2).symm;simp[h14,h24]) hP4
  have h4:=add_single_le h3 (by
    have h15:Place.inf .P1≠ptPlace (P5_pt ℚ):=(mkPt_ne_inf _ _ one_ne_zero .P1).symm;have h25:Place.inf .P2≠ptPlace (P5_pt ℚ):=(mkPt_ne_inf _ _ one_ne_zero .P2).symm;simp[h15,h25,h45]) hP5
  have h5:=add_single_le h4 (by
    have hP1S7:Place.inf .P1≠V_S7:=place_ne_of_deg_ne (by rw[placeDeg_inf .P1];exact hS7d.symm)
    have hP2S7:Place.inf .P2≠V_S7:=place_ne_of_deg_ne (by rw[placeDeg_inf .P2];exact hS7d.symm)
    have h4S7:ptPlace (P4_pt ℚ)≠V_S7:=place_ne_of_deg_ne (by rw[placeDeg_ptPlace];exact hS7d.symm)
    have h5S7:ptPlace (P5_pt ℚ)≠V_S7:=place_ne_of_deg_ne (by rw[placeDeg_ptPlace];exact hS7d.symm)
    simp[hP1S7,hP2S7,h4S7,h5S7]) hS7
  refine (eq_of_le_of_degDiv_eq (by
    have hsm:(4:ℤ)•pInfA ℚ .P1+(3:ℤ)•pInfA ℚ .P2+pPtA (P4_pt ℚ)+pPtA (P5_pt ℚ)+Finsupp.single V_S7 1 =
        (4:ℤ)•Finsupp.single (Place.inf .P1) 1+(3:ℤ)•Finsupp.single (Place.inf .P2) 1+(1:ℤ)•Finsupp.single (ptPlace (P4_pt ℚ)) 1+(1:ℤ)•Finsupp.single (ptPlace (P5_pt ℚ)) 1+(1:ℤ)•Finsupp.single V_S7 1:=by simp[pInfA,pPtA]
    rw[hsm];exact h5) ?_).symm
  simp only[map_add,map_zsmul,degDiv_divHom,degDiv_single,pInfA,pPtA,placeDeg_inf,placeDeg_ptPlace,placeDeg_V_S7];norm_num
lemma divHom_G5_V5_prim_eq :
    divHom 5 (mVQA G5_V5_prim) (mapV_G5_V5_prim_ne_zero ℚ) =
      pInfA ℚ .P0+(5:ℤ)•pInfA ℚ .P1+(5:ℤ)•pInfA ℚ .P2+pPtA (P5_pt ℚ)+Finsupp.single V_S2 1+Finsupp.single V_S6 1:=by
  have hQ:=mapV_G5_V5_prim_ne_zero ℚ;have hP0:(1:ℤ)<= divHom 5 (mVQA G5_V5_prim) hQ (Place.inf .P0):=p0_mkV5_ge hQ (k:=1) (by decide) (by decide +kernel)
  have hP1:(5:ℤ)<= divHom 5 (mVQA G5_V5_prim) hQ (Place.inf .P1):=by
    obtain ⟨ht1,hx0,hxd⟩:=p1_x_approx ℚ;have happ:=evalV5Ip_approx ht1 g5PrimVec hx0 (HasOrdGe.one _) (ht1.mono (by omega)) hxd (hasOrdGe_const1_sub .P1) (hasOrdGe_t_sub .P1)
    have ht5:(evalV5Ip 7 g5PrimVec p1X7L [1] [0,1]).take 5=List.replicate 5 0:=by decide +kernel
    exact divHom_P12_of_approx (Or.inl rfl) hQ happ (by decide) fun j hj=>by rw[list_getD_eq_zero_of_take_replicate ht5 hj,Int.cast_zero]
  have hP2:(5:ℤ)<= divHom 5 (mVQA G5_V5_prim) hQ (Place.inf .P2):=by
    obtain ⟨ht1,hx0,hxd⟩:=p2_x_approx ℚ;have happ:=evalV5Ip_approx ht1 g5PrimVec hx0 (HasOrdGe.one _) (ht1.mono (by omega)) hxd (hasOrdGe_const1_sub .P2) (hasOrdGe_t_sub .P2)
    have ht5:(evalV5Ip 7 g5PrimVec p2X7L [1] [0,1]).take 5=List.replicate 5 0:=by decide +kernel
    exact divHom_P12_of_approx (Or.inr rfl) hQ happ (by decide) fun j hj=>by rw[list_getD_eq_zero_of_take_replicate ht5 hj,Int.cast_zero]
  have hP5:(1:ℤ)<= divHom 5 (mVQA G5_V5_prim) hQ (ptPlace (P5_pt ℚ)) :=
    val_ge_one_of_evalV_zero hQ (x:=1) (y:=-1) (z:=1) (Or.inl one_ne_zero) (by unfold qfPoly;norm_num)
      (by have:=evalV_G5_V5_prim (R:=ℚ) 1 (-1) 1;norm_num [G5_prim] at this;exact this)
  have hS2:(1:ℤ)<= divHom 5 (mVQA G5_V5_prim) hQ V_S2 :=
    le_of_single_mem (s2Data.mem_divHom_of_q3 _ hQ (v5ToQ3 g5PrimVec) (toAffFunc_mkV5 ℚ g5PrimVec) (by decide +kernel))
  have hS6:(1:ℤ)<= divHom 5 (mVQA G5_V5_prim) hQ V_S6 :=
    le_of_single_mem (s6Data.mem_divHom_of_q3 _ hQ (v5ToQ3 g5PrimVec) (toAffFunc_mkV5 ℚ g5PrimVec) (by decide +kernel))
  have hS2d:placeDeg V_S2≠1:=by rw[placeDeg_V_S2];decide
  have hS6d:placeDeg V_S6≠1:=by rw[placeDeg_V_S6];decide
  have h26:V_S2≠V_S6:=place_ne_of_deg_ne (by rw[placeDeg_V_S2,placeDeg_V_S6];decide)
  have h1:=single_le_of_val (divHom_nonneg 5 _ hQ) hP0;have h2:=add_single_le h1 (by simp) hP1
  have h3:=add_single_le h2 (by simp) hP2
  have h4:=add_single_le h3 (by
    have h05:Place.inf .P0≠ptPlace (P5_pt ℚ):=(mkPt_ne_inf _ _ one_ne_zero .P0).symm;have h15:Place.inf .P1≠ptPlace (P5_pt ℚ):=(mkPt_ne_inf _ _ one_ne_zero .P1).symm;have h25:Place.inf .P2≠ptPlace (P5_pt ℚ):=(mkPt_ne_inf _ _ one_ne_zero .P2).symm;simp[h05,h15,h25]) hP5
  have h5:=add_single_le h4 (by
    have h0:Place.inf .P0≠V_S2:=place_ne_of_deg_ne (by rw[placeDeg_inf .P0];exact hS2d.symm)
    have h1':Place.inf .P1≠V_S2:=place_ne_of_deg_ne (by rw[placeDeg_inf .P1];exact hS2d.symm)
    have h2':Place.inf .P2≠V_S2:=place_ne_of_deg_ne (by rw[placeDeg_inf .P2];exact hS2d.symm)
    have h5':ptPlace (P5_pt ℚ)≠V_S2:=place_ne_of_deg_ne (by rw[placeDeg_ptPlace];exact hS2d.symm)
    simp[h0,h1',h2',h5']) hS2
  have h6:=add_single_le h5 (by
    have h0:Place.inf .P0≠V_S6:=place_ne_of_deg_ne (by rw[placeDeg_inf .P0];exact hS6d.symm)
    have h1':Place.inf .P1≠V_S6:=place_ne_of_deg_ne (by rw[placeDeg_inf .P1];exact hS6d.symm)
    have h2':Place.inf .P2≠V_S6:=place_ne_of_deg_ne (by rw[placeDeg_inf .P2];exact hS6d.symm)
    have h5':ptPlace (P5_pt ℚ)≠V_S6:=place_ne_of_deg_ne (by rw[placeDeg_ptPlace];exact hS6d.symm)
    simp[h0,h1',h2',h5',h26]) hS6
  refine (eq_of_le_of_degDiv_eq (by
    have hsm:pInfA ℚ .P0+(5:ℤ)•pInfA ℚ .P1+(5:ℤ)•pInfA ℚ .P2+pPtA (P5_pt ℚ)+Finsupp.single V_S2 1+Finsupp.single V_S6 1 =
        (1:ℤ)•Finsupp.single (Place.inf .P0) 1+(5:ℤ)•Finsupp.single (Place.inf .P1) 1+(5:ℤ)•Finsupp.single (Place.inf .P2) 1+(1:ℤ)•Finsupp.single (ptPlace (P5_pt ℚ)) 1+(1:ℤ)•Finsupp.single V_S2 1+(1:ℤ)•Finsupp.single V_S6 1:=by simp[pInfA,pPtA]
    rw[hsm];exact h6) ?_).symm
  simp only[map_add,map_zsmul,degDiv_divHom,degDiv_single,pInfA,pPtA,placeDeg_inf,placeDeg_ptPlace,placeDeg_V_S2,placeDeg_V_S6];norm_num
lemma div_cancel_Eclean1 :
    (3:ℤ)•(fixA1-fixA2)+(3:ℤ)•pPtA (P1_pt ℚ)+(3:ℤ)•pPtA (P4_pt ℚ)-(15:ℤ)•pPtA (P0_pt ℚ) =
      (3:ℤ)•divHom 4 (mVQA F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ)-(9:ℤ)•H_Z ℚ:=by
  rw[divHom_F4_V4_prim_eq,H_Z_eq_sum_inf,fixA1,fixA2];simp only[pInfA,pPtA,ptPlace_P0,ptPlace_P1,ptPlace_P2];module
lemma div_cancel_Eclean2 {certLineXmYmZ_ne_zero : certLineXmYmZ_V1 ≠ 0} {certLineXmZ_ne_zero : certLineXmZ_V1 ≠ 0} :
    (fixB1-fixB2)-(fixA1-fixA2)-pPtA (P1_pt ℚ)+(2:ℤ)•pPtA (P2_pt ℚ)-(2:ℤ)•pPtA (P4_pt ℚ) =
      divHom 5 (mVQA G5_V5_prim) (mapV_G5_V5_prim_ne_zero ℚ)+divHom 1 certLineXmYmZ_V1 certLineXmYmZ_ne_zero-divHom 4 (mVQA F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ)-divHom 1 certLineXmZ_V1 certLineXmZ_ne_zero-H_Z ℚ:=by
  rw[divHom_G5_V5_prim_eq,divHom_certLineXmYmZ,divHom_F4_V4_prim_eq,divHom_certLineXmZ,H_Z_eq_sum_inf,fixA1,fixA2,fixB1,fixB2];simp only[pInfA,pPtA,ptPlace_P0,ptPlace_P1,ptPlace_P2];module
def mon3 {R:Type*} [CommRing R] (u v w:R):Fin 10->R
  | 0=>u^3 | 1=>u^2*v | 2=>u^2*w | 3=>u*v^2 | 4=>u*v*w
  | 5=>u*w^2 | 6=>v^3 | 7=>v^2*w | 8=>v*w^2 | 9=>w^3
def mon4 {R:Type*} [CommRing R] (u v w:R):Fin 15->R
  | 0=>u^4 | 1=>u^3*v | 2=>u^3*w | 3=>u^2*v^2 | 4=>u^2*v*w
  | 5=>u^2*w^2 | 6=>u*v^3 | 7=>u*v^2*w | 8=>u*v*w^2 | 9=>u*w^3
  | 10=>v^4 | 11=>v^3*w | 12=>v^2*w^2 | 13=>v*w^3 | 14=>w^4
private lemma sum_mon3_pow3R {R:Type*} [CommRing R] (f:R) (l1 l2 l3:Fin 3->R) (u v w:R) :
    ∑ m:Fin 10,mon3 u v w m*pow3R f l1 l2 l3 m =
      f*(l1 0*u+l1 1*v+l1 2*w)*(l2 0*u+l2 1*v+l2 2*w)*(l3 0*u+l3 1*v+l3 2*w):=by
  simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue,Fin.reduceSucc,mon3,pow3R,mul2to3,mul1to2,add_zero];ring
private lemma sum_mon4_pow4R {R:Type*} [CommRing R] (f:R) (l1 l2 l3 l4:Fin 3->R) (u v w:R) :
    ∑ m:Fin 15,mon4 u v w m*pow4R f l1 l2 l3 l4 m =
      f*(l1 0*u+l1 1*v+l1 2*w)*(l2 0*u+l2 1*v+l2 2*w)*(l3 0*u+l3 1*v+l3 2*w)*(l4 0*u+l4 1*v+l4 2*w):=by
  simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue,Fin.reduceSucc,mon4,pow4R,mul3to4,mul2to3,mul1to2,add_zero];ring
lemma evalV_Phi2_sum {R:Type*} [CommRing R] {x y z:R} (hQ:qfPoly x y z=0) (u v w:R) :
    ∑ m:Fin 10,mon3 u v w m*evalV 7 (mVA R (Phi2_V m)) x y z =
      t2ChowW (z*v-y*w) (-z*u-z*v+(x+y)*w) (y*u+(-x-z)*v+y*w) x y z:=by
  have heq:∀ m,evalV 7 (mVA R (Phi2_V m)) x y z=evalPhi2Pt x y z m:=evalV_Phi2_eq_evalPhi2Pt x y z hQ;simp_rw[heq,evalPhi2Pt,combPhi2];simp only[mul_add,Finset.sum_add_distrib];rw[sum_mon3_pow3R,sum_mon3_pow3R,sum_mon3_pow3R,sum_mon3_pow3R,sum_mon3_pow3R,sum_mon3_pow3R,sum_mon3_pow3R,sum_mon3_pow3R,sum_mon3_pow3R,sum_mon3_pow3R];set A:=z*v-y*w;set B:=-z*u-z*v+(x+y)*w;set C:=y*u+(-x-z)*v+y*w
  have hA:(![(0:R),z,-y]:Fin 3->R) 0*u+(![(0:R),z,-y]:Fin 3->R) 1*v+(![(0:R),z,-y]:Fin 3->R) 2*w=A:=by
    change 0*u+z*v+-y*w=A;dsimp[A];ring
  have hB:(![-z,-z,x+y]:Fin 3->R) 0*u+(![-z,-z,x+y]:Fin 3->R) 1*v+(![-z,-z,x+y]:Fin 3->R) 2*w=B:=by
    change -z*u+-z*v+(x+y)*w=B;dsimp[B];ring
  have hC:(![y,-x-z,y]:Fin 3->R) 0*u+(![y,-x-z,y]:Fin 3->R) 1*v+(![y,-x-z,y]:Fin 3->R) 2*w=C:=by
    change y*u+(-x-z)*v+y*w=C;rfl
  rw[hA,hB,hC];change t2DenW x y z*A*A*A+t2E1yw x y z*A*A*B+t2E1w x y z*A*A*C+t2E2yw x y z*A*B*B+t2E2w x y z*A*C*C+t2M11w x y z*A*B*C+t2E3yw x y z*B*B*B+t2M12w x y z*B*B*C+t2M21w x y z*B*C*C+t2E3w x y z*C*C*C=t2ChowW A B C x y z;unfold t2ChowW;ring
lemma evalV_A2_sum {R:Type*} [CommRing R] (x y z v w:R) :
    ∑ k:Fin 4,v^k.1*w^(3-k.1)*evalV 4 (mVA R (A2_V k)) x y z=t2ChowW 0 v w x y z:=by
  obtain ⟨_,_,_,_,_,_,h6,h7,h8,h9⟩:=evalV_t2VecZ x y z;rw[Fin.sum_univ_four];change v^0*w^3*evalV 4 (mVA R (t2VecZ 9)) x y z+v^1*w^2*evalV 4 (mVA R (t2VecZ 8)) x y z+v^2*w^1*evalV 4 (mVA R (t2VecZ 7)) x y z+v^3*w^0*evalV 4 (mVA R (t2VecZ 6)) x y z=_;rw[h6,h7,h8,h9];unfold t2ChowW;ring
lemma evalV_Phi3_sum {R:Type*} [CommRing R] {x y z:R} (hQ:qfPoly x y z=0) (u v w:R) :
    ∑ m:Fin 15,mon4 u v w m*evalV 9 (mVA R (Phi3_V m)) x y z =
      t3ChowW (z*v-y*w) (-z*u-z*v+(x+y)*w) (y*u+(-x-z)*v+y*w) x y z:=by
  have heq:∀ m,evalV 9 (mVA R (Phi3_V m)) x y z=evalPhi3Pt x y z m:=evalV_Phi3_eq_evalPhi3Pt x y z hQ;simp_rw[heq,evalPhi3Pt,combPhi3];simp only[mul_add,Finset.sum_add_distrib];rw[sum_mon4_pow4R,sum_mon4_pow4R,sum_mon4_pow4R,sum_mon4_pow4R,sum_mon4_pow4R,sum_mon4_pow4R,sum_mon4_pow4R,sum_mon4_pow4R,sum_mon4_pow4R,sum_mon4_pow4R,sum_mon4_pow4R,sum_mon4_pow4R,sum_mon4_pow4R,sum_mon4_pow4R,sum_mon4_pow4R]
  set A:=z*v-y*w;set B:=-z*u-z*v+(x+y)*w;set C:=y*u+(-x-z)*v+y*w
  have hA:(![(0:R),z,-y]:Fin 3->R) 0*u+(![(0:R),z,-y]:Fin 3->R) 1*v+(![(0:R),z,-y]:Fin 3->R) 2*w=A:=by
    change 0*u+z*v+-y*w=A;dsimp[A];ring
  have hB:(![-z,-z,x+y]:Fin 3->R) 0*u+(![-z,-z,x+y]:Fin 3->R) 1*v+(![-z,-z,x+y]:Fin 3->R) 2*w=B:=by
    change -z*u+-z*v+(x+y)*w=B;dsimp[B];ring
  have hC:(![y,-x-z,y]:Fin 3->R) 0*u+(![y,-x-z,y]:Fin 3->R) 1*v+(![y,-x-z,y]:Fin 3->R) 2*w=C:=by
    change y*u+(-x-z)*v+y*w=C;rfl
  rw[hA,hB,hC];unfold t3ChowW;ring
lemma evalV_B2_sum {R:Type*} [CommRing R] (x y z v w:R) :
    ∑ k:Fin 5,v^k.1*w^(4-k.1)*evalV 5 (mVA R (B2_V k)) x y z=t3ChowW 0 v w x y z:=by
  have ht3:∀ i:Fin 15,evalV 5 (mVA R (t3VecZ i)) x y z=evalDeg5 (t3CwVec i) x y z:=fun i=>by
    rw[mVA,t3VecZ,mapV_mkV5,evalV_mkV5,evalDeg5];simp only[Int.coe_castRingHom]
  rw[Fin.sum_univ_five];change v^0*w^4*evalV 5 (mVA R (t3VecZ 4)) x y z+v^1*w^3*evalV 5 (mVA R (t3VecZ 8)) x y z+v^2*w^2*evalV 5 (mVA R (t3VecZ 11)) x y z+v^3*w^1*evalV 5 (mVA R (t3VecZ 13)) x y z+v^4*w^0*evalV 5 (mVA R (t3VecZ 14)) x y z=_;rw[ht3 4,ht3 8,ht3 11,ht3 13,ht3 14];unfold t3ChowW;ring
section ValEvalV
lemma dHc {F:Type*} [Field F] [Fact ((13:F)≠0)] {d:ℕ} {u v:V d F} (hu:u≠0) (hv:v≠0) (h:u=v) :
  divHom d u hu=divHom d v hv:=by subst h;rfl
lemma aM_ne {R K:Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] {a:R} (ha:a≠0) :
  algebraMap R K a≠0:=fun h0=>ha (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
lemma isUnit_of_res_ne {R:Type*} [CommRing R] [IsLocalRing R] {a:R} (ha:residue R a≠0):IsUnit a:=by
  by_contra hnu;exact ha (Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_maximalIdeal a).mpr hnu))
private lemma res_zero_of_not_unit {R:Type*} [CommRing R] [IsLocalRing R] {a:R} (ha:¬IsUnit a):residue R a=0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_maximalIdeal a).mpr ha)
private lemma u_mul_inv_eq {R:Type*} [CommRing R] (r:R) (u:Rˣ):r=u.1*(r*(u⁻¹:Rˣ).1):=by
  rw[mul_comm r,←mul_assoc,Units.mul_inv,one_mul]
lemma evalV_mapV {A B:Type*} [CommRing A] [CommRing B] (φ:A →+* B) {d:ℕ} (F:V d A) (x y z:A) :
  φ (evalV d F x y z)=evalV d (mapV d φ F) (φ x) (φ y) (φ z):=by simp[evalV,mapV,map_sum,map_mul,map_pow]
private lemma hasOrdGe_finset_sum {F:Type*} [Field F] [Fact ((13:F)≠0)] {ι:Type*} (s:Finset ι) (f:ι->QfFuncField F) {v:Place F} {n:ℤ}
  (hf:∀ i∈s,HasOrdGe v (f i) n):HasOrdGe v (∑ i∈s,f i) n:=by
  induction s using Finset.induction_on with
  | empty=>simp;exact HasOrdGe.zero v n
  | insert a s ha ih=>rw[Finset.sum_insert ha];exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi=>hf i (Finset.mem_insert_of_mem hi))
lemma map_qfPoly_zero {A B:Type*} [CommRing A] [CommRing B] (φ:A →+* B) {x y z:A} (hQ:qfPoly x y z=0):qfPoly (φ x) (φ y) (φ z)=0:=by
  rw[←Stage2.map_qfPoly,hQ,map_zero]
private lemma PrimPt.specPt_eq {R K:Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Fact ((13:K)≠0)] [Algebra R K] [IsFractionRing R K] [Fact ((13:ResidueField R)≠0)]
  {P:QfPoint K} (p:PrimPt R P) :
  specPt R (residue R) P=mkPt (residue R p.x) (residue R p.y) (residue R p.z) p.hred (map_qfPoly_zero (residue R) p.hQ):=by
  rcases p with ⟨x,y,z,hQ,hprim,hmk⟩;subst hmk;exact specPt_mkPt_primitive (R:=R) (residue R) hQ _
lemma evalDiv_neg_right {F:Type*} [Field F] [Fact ((13:F)≠0)] (f:(QfFuncField F)ˣ) {E:Stage2.Div F} (hord:∀ v∈E.support,ordAt v f=0) :
  evalDiv f (-E)=(evalDiv f E)⁻¹:=by rw[←neg_one_zsmul E,evalDiv_zsmul f (-1) hord,zpow_neg_one]
lemma mapPt_comp {F L M:Type*} [Field F] [Field L] [Field M] (φ:F →+* L) (ψ:L →+* M) (P:QfPoint F) :
  mapPt (ψ.comp φ) P=mapPt ψ (mapPt φ P):=by rcases Quotient.exists_rep P with ⟨t,rfl⟩;rfl
lemma mapDiv_T2Place {F L:Type*} [Field F] [Field L] [CharZero F] [CharZero L] (φ:F →+* L) (P:QfPoint F) :
  mapDiv φ (T2Place (ptPlace P))=T2Place (ptPlace (mapPt φ P)):=by rw[←T2Div_single_one,mapDiv_T2Div,mapDiv_ptPlace,T2Div_single_one]
lemma mapDiv_ptPlace_apply_self {F L:Type*} [Field F] [Field L] [Fact ((13:F)≠0)] [Fact ((13:L)≠0)] (φ:F →+* L) (D:Stage2.Div F) (P:QfPoint F) :
  mapDiv φ D (ptPlace (mapPt φ P))=D (ptPlace P):=by
  have heff:∀ (E:Stage2.Div F),0<= E->mapDiv φ E (ptPlace (mapPt φ P))=E (ptPlace P):=fun E hE=>by
    set m:ℤ:=E (ptPlace P);set E':Stage2.Div F:=E-m•single (ptPlace P) 1;have hE'_nn:0<= E':=fun v=>by by_cases hv:v=ptPlace P;subst hv;simp[E',m];simp[E',Ne.symm hv];exact hE v
    have hE'P:E' (ptPlace P)=0:=by simp[E',m]
    let d:ℕ:=(degDiv E').toNat+8;obtain ⟨f,hf,hf_mem,hf_av⟩:=Stage3.exists_avoiding_homSpace (F:=F) hE'_nn {ptPlace P} d (by simp only[Finset.sum_singleton,placeDeg_ptPlace,d];omega)
    have hle:E'<= divHom d f hf:=(mem_homSpace_iff.mp hf_mem) hf;have hfP0:divHom d f hf (ptPlace P)=0:=by have h1:=hf_av (ptPlace P) (Finset.mem_singleton_self _);simpa[Finsupp.sub_apply,hE'P] using h1
    have hfL:mapV d φ f≠0:=fun h0=>hf (by ext k;exact φ.injective ((congrFun h0 k).trans (map_zero _).symm))
    have hfLP0:divHom d (mapV d φ f) hfL (ptPlace (mapPt φ P))=0:=by
      refine le_antisymm (not_lt.mp fun hpos=>?_) (divHom_nonneg d _ hfL _)
      rcases Quotient.exists_rep P with ⟨t,rfl⟩
      have hneL:φ t.x≠0\/φ t.y≠0\/φ t.z≠0:=by
        rcases t.hne with h | h | h;exact Or.inl ((map_ne_zero_iff φ φ.injective).mpr h)
        exact Or.inr (Or.inl ((map_ne_zero_iff φ φ.injective).mpr h));exact Or.inr (Or.inr ((map_ne_zero_iff φ φ.injective).mpr h))
      have hev0:evalV d f t.x t.y t.z=0:=φ.injective (by rw[evalV_mapV,(divHom_ptPlace_pos_iff d _ hfL _ _ _ hneL (map_qfPoly_zero φ t.hQ)).mp hpos,map_zero])
      have hposF:=(divHom_ptPlace_pos_iff d _ hf t.x t.y t.z t.hne t.hQ).mpr hev0;exact absurd hposF (by rw[show mkPt t.x t.y t.z t.hne t.hQ=⟦t⟧ from rfl,hfP0];omega)
    have hE'L0:mapDiv φ E' (ptPlace (mapPt φ P))=0:=by
      have hnn:0<= mapDiv φ E' (ptPlace (mapPt φ P)):=by simpa using mapDiv_nonneg φ hE'_nn (ptPlace (mapPt φ P))
      have h1:=mapDiv_nonneg φ (sub_nonneg.mpr hle) (ptPlace (mapPt φ P));rw[Finsupp.zero_apply,map_sub,Finsupp.sub_apply,mapDiv_divHom φ f hf,hfLP0] at h1;omega
    have hE_eq:E=m•single (ptPlace P) 1+E':=(add_sub_cancel _ _).symm;rw[hE_eq,map_add,map_zsmul,mapDiv_ptPlace,Finsupp.add_apply,Finsupp.smul_apply,single_eq_same,hE'L0];ring
  rw[←divPosPart_sub_divNegPart D,map_sub,Finsupp.sub_apply,Finsupp.sub_apply,heff _ (divPosPart_nonneg D),heff _ (divNegPart_nonneg D)]
lemma map_t2DenW {A B:Type*} [CommRing A] [CommRing B] (φ:A →+* B) (x y z:A) :
  φ (t2DenW x y z)=t2DenW (φ x) (φ y) (φ z):=by simp only[t2DenW,map_add,map_sub,map_mul,map_pow,map_ofNat]
lemma map_t2ChowW {A B:Type*} [CommRing A] [CommRing B] (φ:A →+* B) (a b c x y z:A) :
  φ (t2ChowW a b c x y z)=t2ChowW (φ a) (φ b) (φ c) (φ x) (φ y) (φ z):=by
  simp only[t2ChowW,t2DenW,t2E1w,t2E1yw,t2E2w,t2E2yw,t2E3w,t2E3yw,t2M11w,t2M12w,t2M21w,map_add,map_sub,map_mul,map_pow,map_ofNat,map_neg]
lemma map_t3DenW {A B:Type*} [CommRing A] [CommRing B] (φ:A →+* B) (x y z:A) :
  φ (t3DenW x y z)=t3DenW (φ x) (φ y) (φ z):=map_evalDeg5 φ _ x y z
lemma map_t3ChowW {A B:Type*} [CommRing A] [CommRing B] (φ:A →+* B) (a b c x y z:A) :
  φ (t3ChowW a b c x y z)=t3ChowW (φ a) (φ b) (φ c) (φ x) (φ y) (φ z):=by simp only[t3ChowW,map_add,map_mul,map_pow,map_evalDeg5]
lemma mv_coeff_lin3 {K:Type*} [CommRing K] (a b c:K) :
  (C a*X (0:Fin 3)+C b*X 1+C c*X 2).coeff (single 0 1)=a/\(C a*X (0:Fin 3)+C b*X 1+C c*X 2).coeff (single 1 1)=b/\(C a*X (0:Fin 3)+C b*X 1+C c*X 2).coeff (single 2 1)=c:=by
  refine ⟨?_,?_,?_⟩ <;> simp[coeff_C_mul,coeff_X,Finsupp.single_eq_single_iff]
lemma mv_coeff_lin2 {K:Type*} [CommRing K] (a b:K) :
  (C a*X (0:Fin 2)+C b*X 1).coeff (single 0 1)=a/\(C a*X (0:Fin 2)+C b*X 1).coeff (single 1 1)=b:=by
  refine ⟨?_,?_⟩ <;> simp[coeff_C_mul,coeff_X,Finsupp.single_eq_single_iff]
lemma smul_linFormV1 {A:Type*} [CommRing A] (c a b d:A):c•linFormV1 a b d=linFormV1 (c*a) (c*b) (c*d):=by
  simp only[linFormV1,smul_add,smul_smul]
lemma H_Z_eq_sum_inf_gen (F:Type*) [Field F] [Fact ((13:F)≠0)] :
  H_Z F=(2:ℤ)•single (Place.inf .P0) (1:ℤ)+single (Place.inf .P1) (1:ℤ)+single (Place.inf .P2) (1:ℤ):=by
  let D:Stage2.Div F:=(2:ℤ)•single (Place.inf .P0) 1+single (Place.inf .P1) 1+single (Place.inf .P2) 1;change H_Z F=D;ext u;cases u with
  | inl w=>change H_Z F (Place.fin w)=D (Place.fin w);simp[D,H_Z_apply_fin]
  | inr i=>change H_Z F (Place.inf i)=D (Place.inf i);cases i <;> simp[D,H_Z_apply_P0,H_Z_apply_P1,H_Z_apply_P2]
lemma mapPt_P0 {F L:Type*} [Field F] [Field L] (φ:F →+* L):mapPt φ (P0_pt F)=P0_pt L :=
  mkPt_eq_iff.mpr ⟨1,one_ne_zero,by simp,by simp,by simp⟩
lemma mapV_comp_eq {A B C:Type*} [CommRing A] [CommRing B] [CommRing C] (d:ℕ) (φ:A →+* B) (ψ:B →+* C) (f:V d A) :
  mapV d ψ (mapV d φ f)=mapV d (ψ.comp φ) f:=rfl
lemma linFormV1_ne_zero_of_z {A:Type*} [CommRing A] {a b c:A} (hc:c≠0):linFormV1 a b c≠0:=fun h0=>hc (by
  simpa[linFormV1,monToV,redMonCoeff] using congrFun h0 ⟨(0,0,1),by decide⟩)
lemma certLineXmZ_ne_zero_q:certLineXmZ_V1≠0:=fun h0=>by
  have h:=congrArg (fun f=>evalV 1 f (1:ℚ) 0 0) h0
  rw[evalV_zero,certLineXmZ_V1,evalV_linFormV1 (1:ℚ) 0 (-1) 1 0 0 (by unfold qfPoly;ring)] at h;norm_num at h
lemma certLineXmYmZ_ne_zero_q:certLineXmYmZ_V1≠0:=fun h0=>by
  have h:=congrArg (fun f=>evalV 1 f (1:ℚ) 0 0) h0
  rw[evalV_zero,certLineXmYmZ_V1,evalV_linFormV1 (1:ℚ) (-1) (-1) 1 0 0 (by unfold qfPoly;ring)] at h;norm_num at h
lemma map_qfDx {A B:Type*} [CommRing A] [CommRing B] (φ:A →+* B) (x y z:A):φ (qfDx x y z)=qfDx (φ x) (φ y) (φ z):=by simp only[qfDx,map_add,map_sub,map_mul,map_pow,map_ofNat]
lemma map_qfDy {A B:Type*} [CommRing A] [CommRing B] (φ:A →+* B) (x y z:A):φ (qfDy x y z)=qfDy (φ x) (φ y) (φ z):=by simp only[qfDy,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
lemma map_qfDz {A B:Type*} [CommRing A] [CommRing B] (φ:A →+* B) (x y z:A):φ (qfDz x y z)=qfDz (φ x) (φ y) (φ z):=by simp only[qfDz,map_add,map_sub,map_mul,map_pow,map_ofNat]
lemma map_F4_prim {A B:Type*} [CommRing A] [CommRing B] (φ:A →+* B) (x y z:A):φ (F4_prim x y z)=F4_prim (φ x) (φ y) (φ z):=by simp only[F4_prim,map_add,map_sub,map_mul,map_pow,map_ofNat]
lemma map_G5_prim {A B:Type*} [CommRing A] [CommRing B] (φ:A →+* B) (x y z:A):φ (G5_prim x y z)=G5_prim (φ x) (φ y) (φ z):=by simp only[G5_prim,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
lemma map_Hess_prim {A B:Type*} [CommRing A] [CommRing B] (φ:A →+* B) (x y z:A):φ (Hess_prim x y z)=Hess_prim (φ x) (φ y) (φ z):=by simp only[Hess_prim,map_add,map_sub,map_mul,map_pow,map_ofNat]
lemma qfDx_homog {A:Type*} [CommRing A] (c x y z:A):qfDx (c*x) (c*y) (c*z)=c^3*qfDx x y z:=by simp only[qfDx];ring
lemma qfDy_homog {A:Type*} [CommRing A] (c x y z:A):qfDy (c*x) (c*y) (c*z)=c^3*qfDy x y z:=by simp only[qfDy];ring
lemma qfDz_homog {A:Type*} [CommRing A] (c x y z:A):qfDz (c*x) (c*y) (c*z)=c^3*qfDz x y z:=by simp only[qfDz];ring
lemma div_nonneg_apply {F:Type*} [Field F] {D:Stage2.Div F} (hD:0<= D) (v:Place F):0<= D v:=by simpa using hD v
lemma normRes_primPt_divHomRatio {R K:Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Fact ((13:K)≠0)] [Algebra R K] [IsFractionRing R K] {d:ℕ} (A B:V d K) {P:QfPoint K} (p:PrimPt R P)
  (hB:evalV d B (algebraMap R K p.x) (algebraMap R K p.y) (algebraMap R K p.z)≠0) :
  normRes (ptPlace P) (toFuncField d A/toFuncField d B) =
    evalV d A (algebraMap R K p.x) (algebraMap R K p.y) (algebraMap R K p.z)/evalV d B (algebraMap R K p.x) (algebraMap R K p.y) (algebraMap R K p.z):=by
  rcases p with ⟨x,y,z,hQ,hprim,hmk⟩;subst hmk;exact normRes_ptPlace_divHomRatio A B _ _ hB
lemma minVal3_swap23 {R:Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (a b c:R):minVal3 R a b c=minVal3 R a c b:=by
  by_cases h:a=0/\b=0/\c=0;rcases h with ⟨rfl,rfl,rfl⟩;rfl
  exact le_antisymm (minVal3_ge R (by tauto) (minVal3_le R).1 (minVal3_le R).2.2 (minVal3_le R).2.1) (minVal3_ge R (by tauto) (minVal3_le R).1 (minVal3_le R).2.2 (minVal3_le R).2.1)
private lemma minVal3_swap12 {R:Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (a b c:R):minVal3 R a b c=minVal3 R b a c:=by
  by_cases h:a=0/\b=0/\c=0;rcases h with ⟨rfl,rfl,rfl⟩;rfl
  exact le_antisymm (minVal3_ge R (by tauto) (minVal3_le R).2.1 (minVal3_le R).1 (minVal3_le R).2.2) (minVal3_ge R (by tauto) (minVal3_le R).2.1 (minVal3_le R).1 (minVal3_le R).2.2)
private lemma minVal3_neg1 {R:Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (a b c:R):minVal3 R (-a) b c=minVal3 R a b c:=by
  by_cases h:a=0/\b=0/\c=0;rcases h with ⟨rfl,rfl,rfl⟩;simp[minVal3]
  have h1:a≠0\/b≠0\/c≠0:=by tauto
  have h2:-a≠0\/b≠0\/c≠0:=by rcases h1 with h | h | h;exact Or.inl (neg_ne_zero.mpr h);exact Or.inr (Or.inl h);exact Or.inr (Or.inr h)
  exact le_antisymm (minVal3_ge R h1 (fun ha=>by simpa[valR_neg] using (minVal3_le R).1 (neg_ne_zero.mpr ha)) (minVal3_le R).2.1 (minVal3_le R).2.2)
    (minVal3_ge R h2 (fun ha=>by rw[valR_neg];exact (minVal3_le R).1 (neg_ne_zero.mp ha)) (minVal3_le R).2.1 (minVal3_le R).2.2)
lemma minVal3_neg2 {R:Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (a b c:R):minVal3 R a (-b) c=minVal3 R a b c:=by rw[minVal3_swap12,minVal3_neg1,minVal3_swap12]
lemma minVal3_neg3 {R:Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (a b c:R):minVal3 R a b (-c)=minVal3 R a b c:=by rw[minVal3_swap23,minVal3_neg2,minVal3_swap23]
lemma single_le_of_mem_supp {F:Type*} [Field F] {E:Stage2.Div F} (hE:0<= E) {v:Place F} (hv:v∈E.support):single v (1:ℤ)<= E:=fun w=>by
  rcases eq_or_ne w v with rfl | hw
  · have h0:=hE w;rw[Finsupp.zero_apply] at h0;have:=mem_support_iff.mp hv;simp at this ⊢;omega
  · simp[Ne.symm hw];exact hE w
private lemma specDiv_mono {R K k:Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Field k]
  [Fact ((13:K)≠0)] [Fact ((13:k)≠0)] [Algebra R K] [IsFractionRing R K] (φ:R →+* k) {A B:Stage2.Div K} (h:A<= B) :
  specDiv R φ A<= specDiv R φ B:=by
  have hnn:0<= specDiv R φ (B-A):=by rw[specDiv_of_nonneg (R:=R) φ (sub_nonneg.mpr h)];exact specEff_nonneg (R:=R) φ _
  rw[map_sub] at hnn;exact sub_nonneg.mp hnn
private lemma specPt_mem_specDiv_of_mem {R K k:Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Field k]
  [Fact ((13:K)≠0)] [Fact ((13:k)≠0)] [Algebra R K] [IsFractionRing R K] (φ:R →+* k)
  {E:Stage2.Div K} (hE:0<= E) {Q:QfPoint K} (hQ:ptPlace Q∈E.support) :
  ptPlace (specPt R φ Q)∈(specDiv R φ E).support:=by
  have hle:=specDiv_mono φ (single_le_of_mem_supp hE hQ);rw[specDiv_ptPlace (R:=R) φ Q] at hle;have:=hle (ptPlace (specPt R φ Q));simp at this;exact mem_support_iff.mpr (by omega)
private lemma disj_of_specDiv_disj {R K k:Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Field k]
  [Fact ((13:K)≠0)] [Fact ((13:k)≠0)] [Algebra R K] [IsFractionRing R K] (φ:R →+* k)
  {E1 E2:Stage2.Div K} (h1:0<= E1) (h2:0<= E2) (hd:Disjoint (specDiv R φ E1).support (specDiv R φ E2).support) :
  Disjoint E1.support E2.support:=by
  rw[Finset.disjoint_left];intro v hv1 hv2
  have hne:specDiv R φ (single v 1)≠0:=fun h0=>by
    have hd0:=degDiv_specDiv (R:=R) φ (single v 1);rw[h0,map_zero,degDiv_single] at hd0;have:=placeDeg_pos v;omega
  obtain ⟨w,hw⟩:=Finsupp.support_nonempty_iff.mpr hne
  have hwp:0< specDiv R φ (single v 1) w :=
    lt_of_le_of_ne (by rw[specDiv_of_nonneg (R:=R) φ (single_nonneg.mpr (by norm_num))];exact specEff_nonneg (R:=R) φ _ w) (Ne.symm (mem_support_iff.mp hw))
  exact Finset.disjoint_left.mp hd
    (mem_support_iff.mpr (ne_of_gt (lt_of_lt_of_le hwp (specDiv_mono φ (single_le_of_mem_supp h1 hv1) w))))
    (mem_support_iff.mpr (ne_of_gt (lt_of_lt_of_le hwp (specDiv_mono φ (single_le_of_mem_supp h2 hv2) w))))
private lemma divFuncRaw_div_supp {F:Type*} [Field F] [Fact ((13:F)≠0)] {d:ℕ} {A B:V d F} (hA:A≠0) (hB:B≠0) :
  (divFuncRaw (toFuncFieldUnit d A hA/toFuncFieldUnit d B hB)).support⊆(divHom d A hA).support ∪ (divHom d B hB).support:=by
  have:divFuncRaw (toFuncFieldUnit d A hA/toFuncFieldUnit d B hB)=divHom d A hA-divHom d B hB:=by
    ext v;simp[divFuncRaw_apply,ordAt_div,divHom]
  rw[this,sub_eq_add_neg];exact Finset.Subset.trans support_add (by simp)
private lemma valK_evalDiv_eq_zero_of_disj_specDiv
  {R K:Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  [Fact ((13:ResidueField R)≠0)] {d:ℕ} {A B:V d R} (hA_bar:mapV d (residue R) A≠0) (hB_bar:mapV d (residue R) B≠0)
  (hAK:mapV d (algebraMap R K) A≠0) (hBK:mapV d (algebraMap R K) B≠0) {E:Stage2.Div K} (hE:0<= E)
  (hdisjA:Disjoint (divHom d (mapV d (residue R) A) hA_bar).support (specDiv R (residue R) E).support)
  (hdisjB:Disjoint (divHom d (mapV d (residue R) B) hB_bar).support (specDiv R (residue R) E).support)
  (hdisj_u:Disjoint (divFuncRaw (toFuncFieldUnit d (mapV d (algebraMap R K) A) hAK/toFuncFieldUnit d (mapV d (algebraMap R K) B) hBK)).support E.support) :
  valK R (evalDiv (toFuncFieldUnit d (mapV d (algebraMap R K) A) hAK/toFuncFieldUnit d (mapV d (algebraMap R K) B) hBK) E)=0:=by
  let k:=ResidueField R;let φ:R →+* k:=residue R;let iR:=algebraMap R K
  obtain ⟨M,hMF,hMC,ιK,S,hSR,hSD,hSDVR,hAlgS,hSFrac,ιRS,kS,hkSF,ψ,ιk,hψ_surj,hψ_ker,hcommK,hcommk,hsplit⟩ :=
    exists_splitting_dvr_over_anyChar φ residue_surjective IsLocalRing.ker_residue E hE
  have:Fact ((13:kS)≠0):=⟨fun h0=>(Fact.out:(13:k)≠0) (ιk.injective (by rw[map_ofNat,h0,map_zero]))⟩
  let u:=toFuncFieldUnit d (mapV d iR A) hAK/toFuncFieldUnit d (mapV d iR B) hBK;have hAM:mapV d ιK (mapV d iR A)≠0:=fun h0=>hAK (by ext m;exact ιK.injective ((congrFun h0 m).trans (map_zero _).symm))
  have hBM:mapV d ιK (mapV d iR B)≠0:=fun h0=>hBK (by ext m;exact ιK.injective ((congrFun h0 m).trans (map_zero _).symm))
  have huM:mapFuncFieldUnit ιK u=toFuncFieldUnit d (mapV d ιK (mapV d iR A)) hAM/toFuncFieldUnit d (mapV d ιK (mapV d iR B)) hBM:=by
    dsimp only[u];rw[map_div];congr 1 <;> (apply Units.ext;exact mapFuncField_toFuncField ιK d _)
  have hspec_comm:=specDiv_mapDiv_comm ιRS ιK φ ψ ιk residue_surjective hcommK hcommk E;have hAkS:mapV d ιk (mapV d φ A)≠0:=fun h0=>hA_bar (by ext m;exact ιk.injective ((congrFun h0 m).trans (map_zero _).symm))
  have hBkS:mapV d ιk (mapV d φ B)≠0:=fun h0=>hB_bar (by ext m;exact ιk.injective ((congrFun h0 m).trans (map_zero _).symm))
  have hsp_nn:0<= specDiv R φ E:=by rw[specDiv_of_nonneg (R:=R) φ hE];exact specEff_nonneg (R:=R) φ hE
  have hdisjAkS:Disjoint (divHom d (mapV d ιk (mapV d φ A)) hAkS).support (specDiv S ψ (mapDiv ιK E)).support:=by
    rw[hspec_comm,←mapDiv_divHom ιk (mapV d φ A) hA_bar];exact disjoint_mapDiv_eff ιk (divHom_nonneg d _ hA_bar) hsp_nn hdisjA
  have hdisjBkS:Disjoint (divHom d (mapV d ιk (mapV d φ B)) hBkS).support (specDiv S ψ (mapDiv ιK E)).support:=by
    rw[hspec_comm,←mapDiv_divHom ιk (mapV d φ B) hB_bar];exact disjoint_mapDiv_eff ιk (divHom_nonneg d _ hB_bar) hsp_nn hdisjB
  have hev_u:∀ (G:V d R) (hGk:mapV d ιk (mapV d φ G)≠0) (hdG:Disjoint (divHom d (mapV d ιk (mapV d φ G)) hGk).support (specDiv S ψ (mapDiv ιK E)).support)
      {Q:QfPoint M} (hQs:ptPlace (specPt S ψ Q)∈(specDiv S ψ (mapDiv ιK E)).support) {x y z:S} (hQS:qfPoly x y z=0)
      (hredS:ψ x≠0\/ψ y≠0\/ψ z≠0) {hneS:algebraMap S M x≠0\/algebraMap S M y≠0\/algebraMap S M z≠0}
      {hQS_M:qfPoly (algebraMap S M x) (algebraMap S M y) (algebraMap S M z)=0} (hQmk:Q=mkPt (algebraMap S M x) (algebraMap S M y) (algebraMap S M z) hneS hQS_M),IsUnit (evalV d (mapV d ιRS G) x y z)/\evalV d (mapV d ιK (mapV d iR G)) (algebraMap S M x) (algebraMap S M y) (algebraMap S M z)=algebraMap S M (evalV d (mapV d ιRS G) x y z):=by
    intro G hGk hdG Q hQs x y z hQS hredS hneS hQS_M hQmk;have hQkS:=map_qfPoly_zero ψ hQS;have hspQ:specPt S ψ Q=mkPt (ψ x) (ψ y) (ψ z) hredS hQkS:=by rw[hQmk];exact specPt_mkPt_primitive (R:=S) ψ hQS hredS
    have hψG:ψ (evalV d (mapV d ιRS G) x y z)≠0:=by
      have h1:ψ (evalV d (mapV d ιRS G) x y z)=evalV d (mapV d ιk (mapV d φ G)) (ψ x) (ψ y) (ψ z):=by
        simp only[evalV,map_sum,map_mul,map_pow,mapV];exact Finset.sum_congr rfl fun m _=>by rw[show ψ (ιRS (G m))=ιk (φ (G m)) from RingHom.congr_fun hcommk (G m)]
      rw[h1];intro h0;exact Finset.disjoint_left.mp hdG (hspQ▸ptPlace_mem_support_divHom_of_evalV_zero hGk (hne:=hredS) (hQ:=hQkS) h0) hQs
    refine ⟨by by_contra h;exact hψG (RingHom.mem_ker.mp (hψ_ker▸(mem_maximalIdeal _).mpr h)),?_⟩
    simp only[evalV,map_sum,map_mul,map_pow,mapV];exact Finset.sum_congr rfl fun m _=>by rw[show ιK (iR (G m))=algebraMap S M (ιRS (G m)) from (RingHom.congr_fun hcommK (G m)).symm]
  have hunit_v:∀ v∈(mapDiv ιK E).support,∃ sv:Sˣ,algebraMap S M sv.1=normRes v (mapFuncFieldUnit ιK u).val:=by
    intro v hv;obtain ⟨Q,rfl⟩:=hsplit v hv;obtain ⟨x,y,z,hQS,hredS,hQ_mk⟩:=Stage2.exists_primitive_pt (R:=S) ψ Q;have hQ_supp:=specPt_mem_specDiv_of_mem ψ (mapDiv_nonneg ιK hE) hv;obtain ⟨haU,haM⟩:=hev_u A hAkS hdisjAkS hQ_supp hQS hredS hQ_mk;obtain ⟨hbU,hbM⟩:=hev_u B hBkS hdisjBkS hQ_supp hQS hredS hQ_mk;refine ⟨haU.unit/hbU.unit,?_⟩
    have hdivS:algebraMap S M (haU.unit/hbU.unit).1=algebraMap S M (evalV d (mapV d ιRS A) x y z)/algebraMap S M (evalV d (mapV d ιRS B) x y z):=by
      change ((Units.map (algebraMap S M).toMonoidHom (haU.unit/hbU.unit)).1:M)=_;rw[map_div,Units.val_div_eq_div_val];rfl
    rw[hdivS,huM,hQ_mk,Units.val_div_eq_div_val];change _=normRes _ (toFuncField d _/toFuncField d _);rw[normRes_ptPlace_divHomRatio _ _ _ _ (hbM.symm▸aM_ne hbU.ne_zero),haM,hbM]
  choose sv hsv using hunit_v
  let prodU:Sˣ:=∏ v∈(mapDiv ιK E).support.attach,(sv v.1 v.2)^(mapDiv ιK E v.1)
  have hprod:algebraMap S M prodU.1=ιK (evalDiv u E):=by
    rw[←evalDiv_mapDiv ιK u hdisj_u,evalDiv];let fSM:Sˣ →* M:=(algebraMap S M).toMonoidHom.comp (Units.coeHom S);change fSM prodU=_;dsimp only[prodU];rw[map_prod,←Finset.prod_attach (mapDiv ιK E).support];refine Finset.prod_congr rfl fun v _=>?_
    change ((Units.map (algebraMap S M).toMonoidHom ((sv v.1 v.2)^(mapDiv ιK E v.1))).1:M)=_;rw[map_zpow,Units.val_zpow_eq_zpow_val];change (algebraMap S M (sv v.1 v.2).1)^_=_;rw[hsv v.1 v.2]
  set r:=evalDiv u E;have hr_ne:r≠0:=fun h0=>by rw[h0,map_zero] at hprod;exact aM_ne prodU.ne_zero hprod
  have hlocal:∀ a:R,IsUnit (ιRS a)->IsUnit a:=fun a hiu=>by
    by_contra hnu
    have h0:ψ (ιRS a)=0:=by rw[show ψ (ιRS a)=ιk (φ a) from RingHom.congr_fun hcommk a,res_zero_of_not_unit hnu,map_zero]
    exact (mem_maximalIdeal (ιRS a)).mp (hψ_ker▸RingHom.mem_ker.mpr h0) hiu
  by_contra hval;rcases lt_or_gt_of_ne hval with hlt | hgt
  · obtain ⟨a,ha⟩:=exists_mem_R_of_valK_nonneg R (K:=K) (inv_ne_zero hr_ne) (by rw[valK_inv R hr_ne];omega)
    have ha_ne:a≠0:=fun h0=>(inv_ne_zero hr_ne) (by rw[←ha,h0,map_zero])
    have ha_nu:¬IsUnit a:=fun hu=>by have:=(valK_algebraMap_eq_zero_iff_isUnit R (K:=K) ha_ne).mpr hu;rw[ha,valK_inv R hr_ne] at this;omega
    have hmul:ιRS a*prodU.1=1:=IsFractionRing.injective S M (by
      rw[map_mul,map_one,hprod,show algebraMap S M (ιRS a)=ιK (iR a) from RingHom.congr_fun hcommK a,ha,←map_mul,inv_mul_cancel₀ hr_ne,map_one])
    exact ha_nu (hlocal a (isUnit_iff_exists_inv.mpr ⟨prodU.1,hmul⟩))
  · obtain ⟨a,ha⟩:=exists_mem_R_of_valK_nonneg R (K:=K) hr_ne (by omega)
    have ha_ne:a≠0:=fun h0=>hr_ne (by rw[←ha,h0,map_zero])
    have ha_nu:¬IsUnit a:=fun hu=>by have:=(valK_algebraMap_eq_zero_iff_isUnit R (K:=K) ha_ne).mpr hu;rw[ha] at this;omega
    have hEq:ιRS a=prodU.1:=IsFractionRing.injective S M (by rw[hprod,show algebraMap S M (ιRS a)=ιK (iR a) from RingHom.congr_fun hcommK a,ha])
    exact ha_nu (hlocal a (hEq▸prodU.isUnit))
private lemma pow_taylor {A:Type*} [CommRing A] (a dx:A) (k:ℕ) :
  ∃ r:A,(a+dx)^k=a^k+(k:A)*a^(k-1)*dx+dx^2*r:=by
  induction k with
  | zero=>exact ⟨0,by simp⟩
  | succ n ih =>
    rcases ih with ⟨r,hr⟩;cases n with
    | zero=>exact ⟨0,by simp⟩
    | succ m=>exact ⟨a*r+((m+1:ℕ):A)*a^m+dx*r,by rw[pow_succ,hr];push_cast;ring⟩
private lemma mon_taylor2 {A:Type*} [CommRing A] (a b dx dy:A) (i j:ℕ) :
  ∃ r20 r11 r02:A,(a+dx)^i*(b+dy)^j-a^i*b^j =
    dx*((i:A)*a^(i-1)*b^j)+dy*(a^i*((j:A)*b^(j-1)))+dx^2*r20+dx*dy*r11+dy^2*r02:=by
  obtain ⟨ri,hi⟩:=pow_taylor a dx i;obtain ⟨rj,hj⟩:=pow_taylor b dy j;exact ⟨ri*(b+dy)^j,(i:A)*a^(i-1)*((j:A)*b^(j-1)),(a^i+(i:A)*a^(i-1)*dx)*rj,by rw[hi,hj];ring⟩
private def evalVDx {A:Type*} [CommRing A] (d:ℕ) (U:V d A) (x y z:A):A :=
  ∑ m:ReducedMon d,U m*((m.1.1:A)*x^(m.1.1-1)*y^m.1.2.1*z^m.1.2.2)
private def evalVDy {A:Type*} [CommRing A] (d:ℕ) (U:V d A) (x y z:A):A :=
  ∑ m:ReducedMon d,U m*(x^m.1.1*((m.1.2.1:A)*y^(m.1.2.1-1))*z^m.1.2.2)
private def evalVDz {A:Type*} [CommRing A] (d:ℕ) (U:V d A) (x y z:A):A :=
  ∑ m:ReducedMon d,U m*(x^m.1.1*y^m.1.2.1*((m.1.2.2:A)*z^(m.1.2.2-1)))
private lemma map_evalVDx {A B:Type*} [CommRing A] [CommRing B] (φ:A →+* B) (d:ℕ) (U:V d A) (x y z:A) :
  φ (evalVDx d U x y z)=evalVDx d (mapV d φ U) (φ x) (φ y) (φ z):=by simp[evalVDx,mapV,map_sum,map_mul,map_pow]
private lemma map_evalVDy {A B:Type*} [CommRing A] [CommRing B] (φ:A →+* B) (d:ℕ) (U:V d A) (x y z:A) :
  φ (evalVDy d U x y z)=evalVDy d (mapV d φ U) (φ x) (φ y) (φ z):=by simp[evalVDy,mapV,map_sum,map_mul,map_pow]
private lemma map_evalVDz {A B:Type*} [CommRing A] [CommRing B] (φ:A →+* B) (d:ℕ) (U:V d A) (x y z:A) :
  φ (evalVDz d U x y z)=evalVDz d (mapV d φ U) (φ x) (φ y) (φ z):=by simp[evalVDz,mapV,map_sum,map_mul,map_pow]
private lemma evalV_taylor_z1 {A:Type*} [CommRing A] {d:ℕ} (U:V d A) (a b dx dy:A) :
  ∃ r20 r11 r02:A,evalV d U (a+dx) (b+dy) 1-evalV d U a b 1 =
    dx*evalVDx d U a b 1+dy*evalVDy d U a b 1+dx^2*r20+dx*dy*r11+dy^2*r02:=by
  choose r20 r11 r02 hr using fun m:ReducedMon d=>mon_taylor2 a b dx dy m.1.1 m.1.2.1
  refine ⟨∑ m,U m*r20 m,∑ m,U m*r11 m,∑ m,U m*r02 m,?_⟩;simp only[evalV,evalVDx,evalVDy,one_pow,mul_one,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib];refine Finset.sum_congr rfl fun m _=>?_;linear_combination U m*hr m
private lemma evalV_taylor_x1 {A:Type*} [CommRing A] {d:ℕ} (U:V d A) (b c dy dz:A) :
  ∃ r20 r11 r02:A,evalV d U 1 (b+dy) (c+dz)-evalV d U 1 b c =
    dy*evalVDy d U 1 b c+dz*evalVDz d U 1 b c+dy^2*r20+dy*dz*r11+dz^2*r02:=by
  choose r20 r11 r02 hr using fun m:ReducedMon d=>mon_taylor2 b c dy dz m.1.2.1 m.1.2.2
  refine ⟨∑ m,U m*r20 m,∑ m,U m*r11 m,∑ m,U m*r02 m,?_⟩;simp only[evalV,evalVDy,evalVDz,one_pow,mul_one,one_mul,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib];refine Finset.sum_congr rfl fun m _=>?_;linear_combination U m*hr m
private lemma evalV_taylor_y1 {A:Type*} [CommRing A] {d:ℕ} (U:V d A) (a c dx dz:A) :
  ∃ r20 r11 r02:A,evalV d U (a+dx) 1 (c+dz)-evalV d U a 1 c =
    dx*evalVDx d U a 1 c+dz*evalVDz d U a 1 c+dx^2*r20+dx*dz*r11+dz^2*r02:=by
  choose r20 r11 r02 hr using fun m:ReducedMon d=>mon_taylor2 a c dx dz m.1.1 m.1.2.2
  refine ⟨∑ m,U m*r20 m,∑ m,U m*r11 m,∑ m,U m*r02 m,?_⟩;simp only[evalV,evalVDx,evalVDz,one_pow,mul_one,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib];refine Finset.sum_congr rfl fun m _=>?_;linear_combination U m*hr m
private lemma qfPoly_taylor_x1 {A:Type*} [CommRing A] (b c dy dz:A) :
  ∃ a20 a11 a02:A,qfPoly 1 (b+dy) (c+dz)-qfPoly 1 b c =
    dy*qfDy 1 b c+dz*qfDz 1 b c+dy^2*a20+dy*dz*a11+dz^2*a02 :=
  ⟨3*b+c^2+dy-1,4*b*c+2*b*dz-9*c^2+2*c*dy-9*c*dz+4*c+dy*dz-3*dz^2+2*dz,b^2-9*b*c-3*b*dz+2*b+6*c^2+4*c*dz+3*c+dz^2+dz-3,by simp only[qfPoly,qfDy,qfDz];ring⟩
private lemma qfPoly_taylor_y1 {A:Type*} [CommRing A] (a c dx dz:A) :
  ∃ a20 a11 a02:A,qfPoly (a+dx) 1 (c+dz)-qfPoly a 1 c =
    dx*qfDx a 1 c+dz*qfDz a 1 c+dx^2*a20+dx*dz*a11+dz^2*a02 :=
  ⟨3*a*c-3*c^2+c*dx-1,3*a^2-12*a*c+3*a*dx-6*a*dz+3*c^2-6*c*dx+3*c*dz+4*c+dx^2-3*dx*dz+dz^2+2*dz,-3*a^2+3*a*c+a*dz+2*a+6*c^2+4*c*dz-9*c+dz^2-3*dz+1,by simp only[qfPoly,qfDx,qfDz];ring⟩
private lemma valR_unif_of_chart {R:Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {s t ds dt qs qt us ut a20 a11 a02 b20 b11 b02 uval:R}
  (hds:ds∈maximalIdeal R) (hdt:dt∈maximalIdeal R) (hne:ds≠0\/dt≠0) (hqt:IsUnit qt) (hdet:IsUnit (us*qt-ut*qs))
  (hQ:0=ds*qs+dt*qt+ds^2*a20+ds*dt*a11+dt^2*a02)
  (hU:uval=ds*us+dt*ut+ds^2*b20+ds*dt*b11+dt^2*b02) :
  uval≠0/\(valR R uval:ℤ)=minVal3 R (-ds) (-dt) (s*dt-t*ds):=by
  let mR:=maximalIdeal R
  have hunit_add:∀ {u r:R},IsUnit u->r∈mR->IsUnit (u+r):=fun {u r} hu hr=>by
    by_contra hnu;exact (mem_maximalIdeal u).mp (by rw[show u=(u+r)-r by ring];exact mR.sub_mem ((mem_maximalIdeal _).mpr hnu) hr) hu
  have hqDen_u:IsUnit (qt+(ds*a11+dt*a02)):=hunit_add hqt (mR.add_mem (mR.mul_mem_right _ hds) (mR.mul_mem_right _ hdt));have hdt_eq:dt*(qt+(ds*a11+dt*a02))=-ds*(qs+ds*a20):=by linear_combination -hQ
  obtain ⟨uQ,huQ⟩:=hqDen_u;set lam:R:=-(qs+ds*a20)*(uQ⁻¹:Rˣ).1
  have hdt_mul:dt=ds*lam:=by
    have:=congrArg (·*(uQ⁻¹:Rˣ).1) hdt_eq;rw[←huQ,mul_assoc,Units.mul_inv,mul_one] at this;dsimp only[lam];linear_combination this
  have hds_ne:ds≠0:=fun h0=>by rw[h0,zero_mul] at hdt_mul;exact hne.elim (· h0) (· hdt_mul)
  have hmin_eq:minVal3 R (-ds) (-dt) (s*dt-t*ds)=(valR R ds:ℤ) :=
    le_antisymm (by simpa[valR_neg] using (minVal3_le R).1 (neg_ne_zero.mpr hds_ne))
      (minVal3_ge R (Or.inl (neg_ne_zero.mpr hds_ne)) (fun _=>by rw[valR_neg])
        (fun hdt0=>by rw[valR_neg,hdt_mul,valR_mul R hds_ne (right_ne_zero_of_mul (hdt_mul▸neg_ne_zero.mp hdt0))];omega)
        (fun h3 => by have heq : s * dt - t * ds = ds * (s * lam - t) := by rw [hdt_mul]; ring
                      rw[heq,valR_mul R hds_ne (right_ne_zero_of_mul (heq▸h3))];omega))
  set rem:=us*(ds*a11+dt*a02)-ut*(ds*a20)+(ds*b20+dt*b11+dt*lam*b02)*uQ.1
  have hfactor:uval*uQ.1=ds*((us*qt-ut*qs)+rem):=by
    have h1:dt*uQ.1=-ds*(qs+ds*a20):=by rw[huQ];exact hdt_eq
    dsimp only[rem];linear_combination uQ.1*hU+us*ds*huQ+ut*h1+b02*uQ.1*dt*hdt_mul
  have hrem_m:rem∈mR:=mR.add_mem (mR.sub_mem (mR.mul_mem_left _ (mR.add_mem (mR.mul_mem_right _ hds) (mR.mul_mem_right _ hdt)))
    (mR.mul_mem_left _ (mR.mul_mem_right _ hds))) (mR.mul_mem_right _ (mR.add_mem (mR.add_mem (mR.mul_mem_right _ hds) (mR.mul_mem_right _ hdt)) (mR.mul_mem_right _ (mR.mul_mem_right _ hdt))))
  have hcoeff_u:IsUnit ((us*qt-ut*qs)+rem):=hunit_add hdet hrem_m;have huval_ne:uval≠0:=fun h0=>by rw[h0,zero_mul] at hfactor;exact mul_ne_zero hds_ne hcoeff_u.ne_zero hfactor.symm
  have hv:=congrArg (valR R) hfactor;rw[valR_mul R huval_ne uQ.ne_zero,valR_mul R hds_ne hcoeff_u.ne_zero,(valR_eq_zero_iff_isUnit R uQ.ne_zero).mpr uQ.isUnit,(valR_eq_zero_iff_isUnit R hcoeff_u.ne_zero).mpr hcoeff_u,add_zero,add_zero] at hv;exact ⟨huval_ne,by rw[hv,hmin_eq]⟩
private lemma hasOrdGe_pow_taylor {F:Type*} [Field F] [Fact ((13:F)≠0)] {v:Place F} (a:F) {dx:QfFuncField F} (hdx:HasOrdGe v dx 1) (k:ℕ) :
  HasOrdGe v ((algebraMap F (QfFuncField F) a+dx)^k-algebraMap F (QfFuncField F) (a^k)-(k:QfFuncField F)*algebraMap F (QfFuncField F) (a^(k-1))*dx) 2:=by
  let ι:=algebraMap F (QfFuncField F)
  induction k with
  | zero=>simp;exact HasOrdGe.zero v 2
  | succ n ih =>
    cases n with
    | zero=>simp;exact HasOrdGe.zero v 2
    | succ m =>
      set r:=(ι a+dx)^(m+1) - ι (a^(m+1))-((m+1:ℕ):QfFuncField F)*ι (a^m)*dx
      have heq:(ι a+dx)^(m+2) - ι (a^(m+2))-((m+2:ℕ):QfFuncField F)*ι (a^(m+1))*dx =
          (ι a+dx)*r+((m+1:ℕ):QfFuncField F)*ι (a^m)*(dx*dx):=by
        dsimp only[r];simp only[ι,map_pow,Nat.cast_add,Nat.cast_one];ring
      simp only[Nat.add_sub_cancel];change HasOrdGe v ((ι a+dx)^(m+2) - ι (a^(m+2))-_) 2;rw[heq]
      exact (((HasOrdGe.const v a).add (hdx.mono (by omega))).mul_zero_left ih).add
        (((HasOrdGe.natCast v (m+1)).mul_zero_left (HasOrdGe.const v (a^m))).mul_zero_left (hdx.mul hdx))
private lemma hasOrdGe_mon_taylor2 {F:Type*} [Field F] [Fact ((13:F)≠0)] {v:Place F} (a b:F) {dx dy:QfFuncField F}
  (hdx:HasOrdGe v dx 1) (hdy:HasOrdGe v dy 1) (i j:ℕ) :
  HasOrdGe v ((algebraMap F (QfFuncField F) a+dx)^i*(algebraMap F (QfFuncField F) b+dy)^j-algebraMap F (QfFuncField F) (a^i*b^j)-dx*algebraMap F (QfFuncField F) ((i:F)*a^(i-1)*b^j)-dy*algebraMap F (QfFuncField F) (a^i*((j:F)*b^(j-1)))) 2:=by
  let ι:=algebraMap F (QfFuncField F);set ri:=(ι a+dx)^i - ι (a^i)-(i:QfFuncField F)*ι (a^(i-1))*dx;set rj:=(ι b+dy)^j - ι (b^j)-(j:QfFuncField F)*ι (b^(j-1))*dy
  have heq:(ι a+dx)^i*(ι b+dy)^j - ι (a^i*b^j)-dx*ι ((i:F)*a^(i-1)*b^j)-dy*ι (a^i*((j:F)*b^(j-1))) =
      (ι a+dx)^i*rj+(ι (b^j)+(j:QfFuncField F)*ι (b^(j-1))*dy)*ri+ι ((i:F)*a^(i-1)*((j:F)*b^(j-1)))*(dx*dy):=by
    dsimp only[ri,rj];simp only[ι,map_mul,map_pow,map_natCast];ring
  change HasOrdGe v ((ι a+dx)^i*(ι b+dy)^j-_ - _-_) 2;rw[heq];have hA0:HasOrdGe v ((ι a+dx)^i) 0:=by simpa using ((HasOrdGe.const v a).add (hdx.mono (by omega))).pow i
  have hB0:HasOrdGe v (ι (b^j)+(j:QfFuncField F)*ι (b^(j-1))*dy) 0 :=
    (HasOrdGe.const v _).add (((HasOrdGe.natCast v j).mul_zero_left (HasOrdGe.const v _)).mul_zero_right (hdy.mono (by omega)))
  exact ((hA0.mul_zero_left (hasOrdGe_pow_taylor b hdy j)).add (hB0.mul_zero_left (hasOrdGe_pow_taylor a hdx i))).add ((HasOrdGe.const v _).mul_zero_left (hdx.mul hdy))
private lemma hasOrdGe_evalV_taylor_y1 {F:Type*} [Field F] [Fact ((13:F)≠0)] {v:Place F} {d:ℕ} (U:V d F) (a c:F)
  {dx dz:QfFuncField F} (hdx:HasOrdGe v dx 1) (hdz:HasOrdGe v dz 1) :
  HasOrdGe v (evalV d (mapV d (algebraMap F (QfFuncField F)) U) (algebraMap F (QfFuncField F) a+dx) 1 (algebraMap F (QfFuncField F) c+dz)-algebraMap F (QfFuncField F) (evalV d U a 1 c)-dx*algebraMap F (QfFuncField F) (evalVDx d U a 1 c)-dz*algebraMap F (QfFuncField F) (evalVDz d U a 1 c)) 2:=by
  let ι:=algebraMap F (QfFuncField F)
  have hsum:evalV d (mapV d ι U) (ι a+dx) 1 (ι c+dz) - ι (evalV d U a 1 c)-dx*ι (evalVDx d U a 1 c)-dz*ι (evalVDz d U a 1 c) =
      ∑ m:ReducedMon d,ι (U m)*((ι a+dx)^m.1.1*(ι c+dz)^m.1.2.2 - ι (a^m.1.1*c^m.1.2.2)-dx*ι ((m.1.1:F)*a^(m.1.1-1)*c^m.1.2.2)-dz*ι (a^m.1.1*((m.1.2.2:F)*c^(m.1.2.2-1)))):=by
    simp only[evalV,evalVDx,evalVDz,mapV,one_pow,mul_one,map_sum,map_mul,map_pow,map_natCast,Finset.mul_sum,←Finset.sum_sub_distrib];exact Finset.sum_congr rfl fun m _=>by ring
  change HasOrdGe v (evalV d (mapV d ι U) _ _ _-_ - _-_) 2;rw[hsum];exact hasOrdGe_finset_sum _ _ fun m _=>(HasOrdGe.const v (U m)).mul_zero_left (hasOrdGe_mon_taylor2 a c hdx hdz m.1.1 m.1.2.2)
private lemma hasOrdGe_evalV_taylor_x1 {F:Type*} [Field F] [Fact ((13:F)≠0)] {v:Place F} {d:ℕ} (U:V d F) (b c:F)
  {dy dz:QfFuncField F} (hdy:HasOrdGe v dy 1) (hdz:HasOrdGe v dz 1) :
  HasOrdGe v (evalV d (mapV d (algebraMap F (QfFuncField F)) U) 1 (algebraMap F (QfFuncField F) b+dy) (algebraMap F (QfFuncField F) c+dz)-algebraMap F (QfFuncField F) (evalV d U 1 b c)-dy*algebraMap F (QfFuncField F) (evalVDy d U 1 b c)-dz*algebraMap F (QfFuncField F) (evalVDz d U 1 b c)) 2:=by
  let ι:=algebraMap F (QfFuncField F)
  have hsum:evalV d (mapV d ι U) 1 (ι b+dy) (ι c+dz) - ι (evalV d U 1 b c)-dy*ι (evalVDy d U 1 b c)-dz*ι (evalVDz d U 1 b c) =
      ∑ m:ReducedMon d,ι (U m)*((ι b+dy)^m.1.2.1*(ι c+dz)^m.1.2.2 - ι (b^m.1.2.1*c^m.1.2.2)-dy*ι ((m.1.2.1:F)*b^(m.1.2.1-1)*c^m.1.2.2)-dz*ι (b^m.1.2.1*((m.1.2.2:F)*c^(m.1.2.2-1)))):=by
    simp only[evalV,evalVDy,evalVDz,mapV,one_pow,mul_one,one_mul,map_sum,map_mul,map_pow,map_natCast,Finset.mul_sum,←Finset.sum_sub_distrib];exact Finset.sum_congr rfl fun m _=>by ring
  change HasOrdGe v (evalV d (mapV d ι U) _ _ _-_ - _-_) 2;rw[hsum];exact hasOrdGe_finset_sum _ _ fun m _=>(HasOrdGe.const v (U m)).mul_zero_left (hasOrdGe_mon_taylor2 b c hdy hdz m.1.2.1 m.1.2.2)
private lemma aff_jacobian_ne_zero_of_ord1 {k:Type*} [Field k] [Fact ((13:k)≠0)] {d0:ℕ} {U:V d0 k} (hU:U≠0)
  {a b:k} (hQ:qfPoly a b 1=0) (hU0:evalV d0 U a b 1=0) (hord1:divHom d0 U hU (ptPlace (mkAffPt a b hQ))=1) :
  evalVDx d0 U a b 1*qfDy a b 1-evalVDy d0 U a b 1*qfDx a b 1≠0:=by
  intro hdet;let ι:=algebraMap k (QfAffRing k);let w:=affPtSpectrum a b hQ;let m:=w.asIdeal;let dx:QfAffRing k:=affX k - ι a;let dy:QfAffRing k:=affY k - ι b;have hdx_m:dx∈m:=by change evAffPt a b hQ dx=0;simp[dx,ι,evAffPt_affX]
  have hdy_m:dy∈m:=by change evAffPt a b hQ dy=0;simp[dy,ι,evAffPt_affY]
  have hq2:∀ r20 r11 r02:QfAffRing k,dx^2*r20+dx*dy*r11+dy^2*r02∈m^2:=fun r20 r11 r02=>by
    have hm2:∀ r s,r∈m->s∈m->r*s∈m^2:=fun r s hr hs=>by rw[sq];exact Ideal.mul_mem_mul hr hs
    exact (m^2).add_mem ((m^2).add_mem ((m^2).mul_mem_right _ (by rw[show dx^2=dx*dx from sq dx];exact hm2 dx dx hdx_m hdx_m))
      ((m^2).mul_mem_right _ (hm2 dx dy hdx_m hdy_m))) ((m^2).mul_mem_right _ (by rw[show dy^2=dy*dy from sq dy];exact hm2 dy dy hdy_m hdy_m))
  obtain ⟨r20,r11,r02,hUt⟩:=evalV_taylor_z1 (mapV d0 ι U) (ι a) (ι b) dx dy;rw[show ι a+dx=affX k by dsimp[dx];ring,show ι b+dy=affY k by dsimp[dy];ring,←toAffFunc_eq_evalV] at hUt
  have hU_m2:toAffFunc d0 U-(dx*ι (evalVDx d0 U a b 1)+dy*ι (evalVDy d0 U a b 1))∈m^2:=by
    rw[show evalV d0 (mapV d0 ι U) (ι a) (ι b) 1=0 by rw[←map_one ι,←evalV_mapV,hU0,map_zero],sub_zero,show evalVDx d0 (mapV d0 ι U) (ι a) (ι b) 1=ι (evalVDx d0 U a b 1) by rw[←map_one ι,←map_evalVDx],show evalVDy d0 (mapV d0 ι U) (ι a) (ι b) 1=ι (evalVDy d0 U a b 1) by rw[←map_one ι,←map_evalVDy]] at hUt
    rw[show toAffFunc d0 U-(dx*ι (evalVDx d0 U a b 1)+dy*ι (evalVDy d0 U a b 1))=dx^2*r20+dx*dy*r11+dy^2*r02 by linear_combination hUt]
    exact hq2 r20 r11 r02
  have hQ_m2:dx*ι (qfDx a b 1)+dy*ι (qfDy a b 1)∈m^2:=by
    have ht:=taylor_qfPoly_aff (ι a) (ι b) (affX k) (affY k);rw[qfPoly_affX_affY k,show qfPoly (ι a) (ι b) 1=0 by rw[←map_one ι,←Stage2.map_qfPoly,hQ,map_zero],sub_self] at ht
    have hqx':qfDx (ι a) (ι b) 1=ι (qfDx a b 1):=by simp[qfDx,map_ofNat]
    have hqy':qfDy (ι a) (ι b) 1=ι (qfDy a b 1):=by simp[qfDy,map_ofNat]
    have hlin:dx*ι (qfDx a b 1)+dy*ι (qfDy a b 1)=-(dx^2*(3*ι a-(ι b)^2-3+dx-2*ι b*dy-dy^2)+dx*dy*(-4*ι a*ι b+3*(ι b)^2+2+(-2*ι a+3*ι b)*dy+dy^2)+dy^2*(-(ι a)^2+3*ι a*ι b+1+ι a*dy)):=by
      dsimp only[dx,dy];rw[←hqx',←hqy'];linear_combination -ht
    rw[hlin];exact (m^2).neg_mem (hq2 _ _ _)
  have hmem_m2:toAffFunc d0 U∈m^2:=by
    have hgrad':qfDx a b 1≠0\/qfDy a b 1≠0:=by
      by_contra h0;push Not at h0
      have he:=euler_qfPoly a b 1;rw[hQ,mul_zero,one_mul,h0.1,h0.2,mul_zero,mul_zero,zero_add,zero_add] at he;rcases Stage2.qf_smooth_away_13_grad_ne_zero (Fact.out:(13:k)≠0) (Or.inr (Or.inr one_ne_zero)) hQ with h | h | h
      · exact h h0.1
      · exact h h0.2
      · exact h he
    have hdiv_m2:∀ {c:k},c≠0->ι c*toAffFunc d0 U∈m^2->toAffFunc d0 U∈m^2:=fun {c} hc hm=>by
      have:=(m^2).mul_mem_left (ι c⁻¹) hm;rwa[←mul_assoc,←map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at this
    rcases hgrad' with hqx | hqy
    · refine hdiv_m2 hqx ?_
      have hc:ι (qfDx a b 1)*toAffFunc d0 U=ι (qfDx a b 1)*(toAffFunc d0 U-(dx*ι (evalVDx d0 U a b 1)+dy*ι (evalVDy d0 U a b 1)))+ι (evalVDx d0 U a b 1)*(dx*ι (qfDx a b 1)+dy*ι (qfDy a b 1))-dy*ι (evalVDx d0 U a b 1*qfDy a b 1-evalVDy d0 U a b 1*qfDx a b 1):=by
        simp only[map_sub,map_mul];ring
      rw[hc,hdet,map_zero,mul_zero,sub_zero];exact (m^2).add_mem ((m^2).mul_mem_left _ hU_m2) ((m^2).mul_mem_left _ hQ_m2)
    · refine hdiv_m2 hqy ?_
      have hc:ι (qfDy a b 1)*toAffFunc d0 U=ι (qfDy a b 1)*(toAffFunc d0 U-(dx*ι (evalVDx d0 U a b 1)+dy*ι (evalVDy d0 U a b 1)))+ι (evalVDy d0 U a b 1)*(dx*ι (qfDx a b 1)+dy*ι (qfDy a b 1))+dx*ι (evalVDx d0 U a b 1*qfDy a b 1-evalVDy d0 U a b 1*qfDx a b 1):=by
        simp only[map_sub,map_mul];ring
      rw[hc,hdet,map_zero,mul_zero,add_zero];exact (m^2).add_mem ((m^2).mul_mem_left _ hU_m2) ((m^2).mul_mem_left _ hQ_m2)
  have hne_aff:toAffFunc d0 U≠0:=fun h0=>hU (toFuncField_injective d0 (by rw[map_zero];change algebraMap (QfAffRing k) (QfFuncField k) (toAffFunc d0 U)=0;rw[h0,map_zero]))
  have hord_eq:ordAt (Place.fin w) (toFuncFieldUnit d0 U hU)=(multiplicity w.asIdeal (Ideal.span ({toAffFunc d0 U}:Set (QfAffRing k))):ℤ):=by
    have hu:toFuncFieldUnit d0 U hU=Units.mk0 (algebraMap (QfAffRing k) (QfFuncField k) (toAffFunc d0 U)) (fun h0=>hne_aff (affToFuncField_injective k (by rwa[map_zero]))):=Units.ext rfl
    rw[hu];exact ordAt_fin_algebraMap w hne_aff
  have h2le:2<= multiplicity w.asIdeal (Ideal.span ({toAffFunc d0 U}:Set (QfAffRing k))) :=
    (FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hne_aff)).le_multiplicity_of_pow_dvd (Ideal.dvd_iff_le.mpr ((m^2).span_singleton_le_iff_mem.mpr hmem_m2))
  rw[ptPlace_mkAffPt] at hord1;change divHom d0 U hU (Place.fin w)=1 at hord1;simp only[divHom,Finsupp.add_apply,divFuncRaw_apply,Finsupp.smul_apply,nsmul_eq_mul,H_Z_apply_fin,mul_zero,add_zero] at hord1;rw[hord_eq] at hord1;omega
private lemma valK_evalV_unif_eq_ptInterS
  {R K:Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  [Fact ((13:ResidueField R)≠0)] {d0:ℕ} {U:V d0 R} (hU_bar:mapV d0 (residue R) U≠0)
  {P Q:QfPoint K} (hPQ:P≠Q) (p:PrimPt R P) (q:PrimPt R Q) (hspec:specPt R (residue R) Q=specPt R (residue R) P)
  (hUP:evalV d0 U p.x p.y p.z=0) (hord1:divHom d0 (mapV d0 (residue R) U) hU_bar (ptPlace (specPt R (residue R) P))=1) :
  evalV d0 U q.x q.y q.z≠0/\valK R (algebraMap R K (evalV d0 U q.x q.y q.z))=ptInterS R P Q:=by
  let k:=ResidueField R;let ψ:R →+* k:=residue R;let mR:=maximalIdeal R;have hQkP:=map_qfPoly_zero ψ p.hQ;have hQkQ:=map_qfPoly_zero ψ q.hQ;rcases mkPt_eq_iff.mp ((q.specPt_eq.symm.trans hspec).trans p.specPt_eq) with ⟨ck,hck,hqxk,hqyk,hqzk⟩
  have hUK_eq:evalV d0 (mapV d0 ψ U) (ψ p.x) (ψ p.y) (ψ p.z)=0:=by rw[←evalV_mapV,hUP,map_zero]
  have hdiff_mR:∀ {r1 r2 s1 s2:R} (u1 u2:Rˣ),u1.1=s1->u2.1=s2->ψ s1≠0->ψ s2=ck*ψ s1->ψ r2=ck*ψ r1->r2*(u2⁻¹:Rˣ).1-r1*(u1⁻¹:Rˣ).1∈mR:=fun {r1 r2 s1 s2} u1 u2 hu1 hu2 hs1 hsc hrc =>
    Ideal.Quotient.eq_zero_iff_mem.mp (by
      have h1:ψ r1=ψ s1*ψ (r1*(u1⁻¹:Rˣ).1):=by rw[←hu1,←map_mul,←u_mul_inv_eq]
      have h2:ψ r2=ψ s2*ψ (r2*(u2⁻¹:Rˣ).1):=by rw[←hu2,←map_mul,←u_mul_inv_eq]
      have hs2:ψ s2≠0:=by rw[hsc];exact mul_ne_zero hck hs1
      rw[map_sub,sub_eq_zero];apply mul_left_cancel₀ hs2;change ψ s2*ψ (r2*(u2⁻¹:Rˣ).1)=ψ s2*ψ (r1*(u1⁻¹:Rˣ).1);rw[←h2,hrc,h1,hsc];ring)
  have hne_pair:∀ {r1 r2 s1 s2 t1 t2:R} (u v:Rˣ),r1=u.1*(r1*(u⁻¹:Rˣ).1)->s1=u.1*(s1*(u⁻¹:Rˣ).1)->t1=u.1->r2=v.1*(r2*(v⁻¹:Rˣ).1)->s2=v.1*(s2*(v⁻¹:Rˣ).1)->t2=v.1->r2*(v⁻¹:Rˣ).1=r1*(u⁻¹:Rˣ).1->s2*(v⁻¹:Rˣ).1=s1*(u⁻¹:Rˣ).1->∃ c:K,c≠0/\algebraMap R K r1=c*algebraMap R K r2/\algebraMap R K s1=c*algebraMap R K s2/\algebraMap R K t1=c*algebraMap R K t2:=by
    intro r1 r2 s1 s2 t1 t2 u v hr1 hs1 ht1 hr2 hs2 ht2 hre hse;have hv1:(v⁻¹:Rˣ).1*v.1=1:=Units.inv_mul v;refine ⟨algebraMap R K (u.1*(v⁻¹:Rˣ).1),aM_ne (mul_ne_zero u.ne_zero (v⁻¹:Rˣ).ne_zero),?_,?_,?_⟩
    · rw[←map_mul];congr 1;rw[hr1,hr2,hre];linear_combination -(u.1*(r1*(u⁻¹:Rˣ).1))*hv1
    · rw[←map_mul];congr 1;rw[hs1,hs2,hse];linear_combination -(u.1*(s1*(u⁻¹:Rˣ).1))*hv1
    · rw[←map_mul];congr 1;rw[ht1,ht2];linear_combination -u.1*hv1
  have hsc_val:∀ (v:Rˣ) (a' b' c':R),q.x=v.1*a'->q.y=v.1*b'->q.z=v.1*c'->evalV d0 U a' b' c'≠0->evalV d0 U q.x q.y q.z≠0/\valK R (algebraMap R K (evalV d0 U q.x q.y q.z))=(valR R (evalV d0 U a' b' c'):ℤ):=by
    intro v a' b' c' hx hy hz hne;have hsc:evalV d0 U q.x q.y q.z=(v^d0).1*evalV d0 U a' b' c':=by rw[hx,hy,hz,evalV_homog_ring,Units.val_pow_eq_pow_val]
    have hqne:evalV d0 U q.x q.y q.z≠0:=by rw[hsc];exact mul_ne_zero (v^d0).ne_zero hne
    refine ⟨hqne,?_⟩;rw[valK_algebraMap R hqne,hsc,valR_mul R (v^d0).ne_zero hne,(valR_eq_zero_iff_isUnit R (v^d0).ne_zero).mpr (v^d0).isUnit,zero_add]
  have hfinish_y:∀ (hpy:ψ p.y≠0) (uy:Rˣ) (huy:uy.1=p.y),IsUnit (qfDx (p.x*(uy⁻¹:Rˣ).1) 1 (p.z*(uy⁻¹:Rˣ).1))->IsUnit (evalVDz d0 U (p.x*(uy⁻¹:Rˣ).1) 1 (p.z*(uy⁻¹:Rˣ).1)*qfDx (p.x*(uy⁻¹:Rˣ).1) 1 (p.z*(uy⁻¹:Rˣ).1)-evalVDx d0 U (p.x*(uy⁻¹:Rˣ).1) 1 (p.z*(uy⁻¹:Rˣ).1)*qfDz (p.x*(uy⁻¹:Rˣ).1) 1 (p.z*(uy⁻¹:Rˣ).1))->evalV d0 U q.x q.y q.z≠0/\valK R (algebraMap R K (evalV d0 U q.x q.y q.z))=ptInterS R P Q:=by
    intro hpy uy huy hqt hdet;obtain ⟨vy,hvy⟩:=isUnit_of_res_ne (by rw[hqyk];exact mul_ne_zero hck hpy)
    let a:=p.x*(uy⁻¹:Rˣ).1;let c:=p.z*(uy⁻¹:Rˣ).1;let a':=q.x*(vy⁻¹:Rˣ).1;let c':=q.z*(vy⁻¹:Rˣ).1;have hpx_eq:=u_mul_inv_eq p.x uy;have hpz_eq:=u_mul_inv_eq p.z uy;have hqx_eq:=u_mul_inv_eq q.x vy;have hqz_eq:=u_mul_inv_eq q.z vy;have hQa:qfPoly a 1 c=0:=by have h:=qfPoly_homog uy.1 a 1 c;dsimp only[a,c] at h;rw[←hpx_eq,←hpz_eq,mul_one,huy,p.hQ] at h;exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 (huy▸uy.ne_zero))
    have hQa':qfPoly a' 1 c'=0:=by have h:=qfPoly_homog vy.1 a' 1 c';dsimp only[a',c'] at h;rw[←hqx_eq,←hqz_eq,mul_one,hvy,q.hQ] at h;exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 (hvy▸vy.ne_zero))
    have hUa:evalV d0 U a 1 c=0:=by have h:=evalV_homog_ring d0 U uy.1 a 1 c;dsimp only[a,c] at h;rw[←hpx_eq,←hpz_eq,mul_one,huy,hUP] at h;exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero d0 (huy▸uy.ne_zero))
    have hne_dc:c'-c≠0\/a'-a≠0:=by
      by_contra h0;push Not at h0;apply hPQ;rw[p.hmk,q.hmk];apply mkPt_eq_iff.mpr
      obtain ⟨cK,hcK,hx,hz,hy⟩:=hne_pair uy vy hpx_eq hpz_eq huy.symm hqx_eq hqz_eq hvy.symm (sub_eq_zero.mp h0.2) (sub_eq_zero.mp h0.1);exact ⟨cK,hcK,hx,hy,hz⟩
    obtain ⟨a20,a11,a02,hQt⟩:=qfPoly_taylor_y1 a c (a'-a) (c'-c);rw[add_sub_cancel,add_sub_cancel,hQa,hQa',sub_self] at hQt;obtain ⟨b20,b11,b02,hUt⟩:=evalV_taylor_y1 U a c (a'-a) (c'-c);rw[add_sub_cancel,add_sub_cancel,hUa,sub_zero] at hUt
    obtain ⟨hu_ne,hu_val⟩:=valR_unif_of_chart (s:=c) (t:=a) (ds:=c'-c) (dt:=a'-a) (qs:=qfDz a 1 c) (qt:=qfDx a 1 c)
      (us:=evalVDz d0 U a 1 c) (ut:=evalVDx d0 U a 1 c) (a20:=a02) (a11:=a11) (a02:=a20) (b20:=b02) (b11:=b11) (b02:=b20)
      (uval:=evalV d0 U a' 1 c') (hdiff_mR uy vy huy hvy hpy hqyk hqzk) (hdiff_mR uy vy huy hvy hpy hqyk hqxk) hne_dc hqt hdet (by linear_combination hQt) (by linear_combination hUt)
    obtain ⟨hq_ne,hqv⟩:=hsc_val vy a' 1 c' hqx_eq (by rw[←hvy,mul_one]) hqz_eq hu_ne
    refine ⟨hq_ne,?_⟩;rw[hqv,hu_val,ptInterS_eq_of_primPt R hPQ p q];have hm1:p.y*q.z-p.z*q.y=(uy*vy).1*(c'-c):=by rw[←huy,←hvy,hpz_eq,hqz_eq];simp;ring
    have hm2:p.z*q.x-p.x*q.z=(uy*vy).1*(c*(a'-a)-a*(c'-c)):=by rw[hpx_eq,hpz_eq,hqx_eq,hqz_eq];simp;ring
    have hm3:p.x*q.y-p.y*q.x=(uy*vy).1*(-(a'-a)):=by rw[←huy,←hvy,hpx_eq,hqx_eq];simp;ring
    rw[hm1,hm2,hm3,minVal3_unit_mul,minVal3_swap23,minVal3_neg1]
  by_cases hpz:ψ p.z=0
  · have hfac:ψ p.x*(ψ p.y)^2*(ψ p.y - ψ p.x)=0:=by rw[hpz] at hQkP;unfold qfPoly at hQkP;linear_combination hQkP
    rcases mul_eq_zero.mp hfac with hxy | hyx
    · rcases mul_eq_zero.mp hxy with hpx | hpy2
      · have hpy:ψ p.y≠0:=by rcases p.hred with h | h | h <;> first | exact h | exact absurd hpx h | exact absurd hpz h
        obtain ⟨uy,huy⟩:=isUnit_of_res_ne hpy;let a:=p.x*(uy⁻¹:Rˣ).1;let c:=p.z*(uy⁻¹:Rˣ).1;have hψa:ψ a=0:=by have:=congrArg ψ (u_mul_inv_eq p.x uy);rw[map_mul,hpx,huy] at this;exact (mul_eq_zero.mp this.symm).resolve_left hpy
        have hψc:ψ c=0:=by have:=congrArg ψ (u_mul_inv_eq p.z uy);rw[map_mul,hpz,huy] at this;exact (mul_eq_zero.mp this.symm).resolve_left hpy
        have hP1:specPt R ψ P=P1_pt k:=by rw[p.specPt_eq];exact mkPt_eq_iff.mpr ⟨ψ p.y,hpy,by change ψ p.x=_;simp[hpx],by ring,by change ψ p.z=_;simp[hpz]⟩
        rw[hP1,ptPlace_P1] at hord1
        have hUz_ne:evalVDz d0 (mapV d0 ψ U) 0 1 0≠0:=fun hUz0=>by
          obtain ⟨ht1,_,hxd⟩:=p1_x_approx k
          have hx2:HasOrdGe (Place.inf .P1) (affXK k/affYK k) 2:=by
            have h:=(hxd.mono (by omega:(2:ℤ)<= 7)).add (hasOrdGe_ipEval_of_take_zero ht1 2 p1X7L (by decide));rwa[sub_add_cancel] at h
          have hU010:evalV d0 (mapV d0 ψ U) 0 1 0=0:=by
            have h:=evalV_homog_ring d0 (mapV d0 ψ U) (ψ p.y) 0 1 0;have hL:evalV d0 (mapV d0 ψ U) (ψ p.y*0) (ψ p.y*1) (ψ p.y*0)=evalV d0 (mapV d0 ψ U) (ψ p.x) (ψ p.y) (ψ p.z):=by rw[mul_zero,mul_one,hpx,hpz]
            rw[hL,hUK_eq] at h;exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero d0 hpy)
          have htay:=hasOrdGe_evalV_taylor_y1 (v:=Place.inf .P1) (mapV d0 ψ U) 0 0 (hx2.mono (by omega)) ht1
          rw[hU010,hUz0,map_zero,zero_add,zero_add,sub_zero,mul_zero,sub_zero] at htay;have hord2:=htay.add (hx2.mul_zero_right (HasOrdGe.const _ (evalVDx d0 (mapV d0 ψ U) 0 1 0)));rw[sub_add_cancel] at hord2;have:=divHom_ge_of_chartY hU_bar (by rw[H_Z_apply_P1,ordAt_inf_affYK_gen k .P1]) hord2;omega
        exact hfinish_y hpy uy huy (isUnit_of_res_ne (by change ψ (qfDx a 1 c)≠0;simp[qfDx,hψa,hψc,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat]))
          (isUnit_of_res_ne (by change ψ (evalVDz d0 U a 1 c * qfDx a 1 c - evalVDx d0 U a 1 c * qfDz a 1 c) ≠ 0
                                rw[map_sub,map_mul,map_mul,map_evalVDz,map_evalVDx];simp[qfDx,qfDz,hψa,hψc,hUz_ne,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat]))
      · have hpy:ψ p.y=0:=eq_zero_of_pow_eq_zero hpy2
        have hpx:ψ p.x≠0:=by rcases p.hred with h | h | h <;> first | exact h | exact absurd hpy h | exact absurd hpz h
        obtain ⟨ux,hux⟩:=isUnit_of_res_ne hpx;obtain ⟨vx,hvx⟩:=isUnit_of_res_ne (by rw[hqxk];exact mul_ne_zero hck hpx)
        let b:=p.y*(ux⁻¹:Rˣ).1;let c:=p.z*(ux⁻¹:Rˣ).1;let b':=q.y*(vx⁻¹:Rˣ).1;let c':=q.z*(vx⁻¹:Rˣ).1;have hpy_eq:=u_mul_inv_eq p.y ux;have hpz_eq:=u_mul_inv_eq p.z ux;have hqy_eq:=u_mul_inv_eq q.y vx;have hqz_eq:=u_mul_inv_eq q.z vx;have hψb:ψ b=0:=by have:=congrArg ψ hpy_eq;rw[map_mul,hpy,hux] at this;exact (mul_eq_zero.mp this.symm).resolve_left hpx
        have hψc:ψ c=0:=by have:=congrArg ψ hpz_eq;rw[map_mul,hpz,hux] at this;exact (mul_eq_zero.mp this.symm).resolve_left hpx
        have hQb:qfPoly 1 b c=0:=by have h:=qfPoly_homog ux.1 1 b c;dsimp only[b,c] at h;rw[←hpy_eq,←hpz_eq,mul_one,hux,p.hQ] at h;exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 (hux▸ux.ne_zero))
        have hQb':qfPoly 1 b' c'=0:=by have h:=qfPoly_homog vx.1 1 b' c';dsimp only[b',c'] at h;rw[←hqy_eq,←hqz_eq,mul_one,hvx,q.hQ] at h;exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 (hvx▸vx.ne_zero))
        have hUb:evalV d0 U 1 b c=0:=by have h:=evalV_homog_ring d0 U ux.1 1 b c;dsimp only[b,c] at h;rw[←hpy_eq,←hpz_eq,mul_one,hux,hUP] at h;exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero d0 (hux▸ux.ne_zero))
        have hP0:specPt R ψ P=P0_pt k:=by rw[p.specPt_eq];exact mkPt_eq_iff.mpr ⟨ψ p.x,hpx,by ring,by change ψ p.y=_;simp[hpy],by change ψ p.z=_;simp[hpz]⟩
        rw[hP0,ptPlace_P0] at hord1
        have hUy_ne:evalVDy d0 (mapV d0 ψ U) 1 0 0≠0:=fun hUy0=>by
          obtain ⟨ht1,_,hzd⟩:=p0_z_approx k
          have hz2:HasOrdGe (Place.inf .P0) (1/affXK k) 2:=by
            have h:=(hzd.mono (by omega:(2:ℤ)<= 7)).add (hasOrdGe_ipEval_of_take_zero ht1 2 p0Z7L (by decide));rwa[sub_add_cancel] at h
          have hU100:evalV d0 (mapV d0 ψ U) 1 0 0=0:=by
            have h:=evalV_homog_ring d0 (mapV d0 ψ U) (ψ p.x) 1 0 0;have hL:evalV d0 (mapV d0 ψ U) (ψ p.x*1) (ψ p.x*0) (ψ p.x*0)=evalV d0 (mapV d0 ψ U) (ψ p.x) (ψ p.y) (ψ p.z):=by rw[mul_one,mul_zero,hpy,hpz]
            rw[hL,hUK_eq] at h;exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero d0 hpx)
          have htay:=hasOrdGe_evalV_taylor_x1 (v:=Place.inf .P0) (mapV d0 ψ U) 0 0 ht1 (hz2.mono (by omega))
          rw[hU100,hUy0,map_zero,zero_add,zero_add,sub_zero,mul_zero,sub_zero] at htay;have hord2:=htay.add (hz2.mul_zero_right (HasOrdGe.const _ (evalVDz d0 (mapV d0 ψ U) 1 0 0)));rw[sub_add_cancel] at hord2;have:=divHom_ge_of_chartX hU_bar (by rw[H_Z_apply_P0,ordAt_inf_affXK_gen k .P0]) hord2;omega
        have hne_bc:b'-b≠0\/c'-c≠0:=by
          by_contra h0;push Not at h0;apply hPQ;rw[p.hmk,q.hmk];apply mkPt_eq_iff.mpr
          obtain ⟨cK,hcK,hy,hz,hx⟩:=hne_pair ux vx hpy_eq hpz_eq hux.symm hqy_eq hqz_eq hvx.symm (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2);exact ⟨cK,hcK,hx,hy,hz⟩
        obtain ⟨a20,a11,a02,hQt⟩:=qfPoly_taylor_x1 b c (b'-b) (c'-c);rw[add_sub_cancel,add_sub_cancel,hQb,hQb',sub_self] at hQt;obtain ⟨b20,b11,b02,hUt⟩:=evalV_taylor_x1 U b c (b'-b) (c'-c);rw[add_sub_cancel,add_sub_cancel,hUb,sub_zero] at hUt
        obtain ⟨hu_ne,hu_val⟩:=valR_unif_of_chart (s:=b) (t:=c) (ds:=b'-b) (dt:=c'-c) (qs:=qfDy 1 b c) (qt:=qfDz 1 b c)
          (us:=evalVDy d0 U 1 b c) (ut:=evalVDz d0 U 1 b c) (a20:=a20) (a11:=a11) (a02:=a02) (b20:=b20) (b11:=b11) (b02:=b02)
          (uval:=evalV d0 U 1 b' c') (hdiff_mR ux vx hux hvx hpx hqxk hqyk) (hdiff_mR ux vx hux hvx hpx hqxk hqzk) hne_bc
          (isUnit_of_res_ne (by change ψ (qfDz 1 b c)≠0;simp[qfDz,hψb,hψc,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat]))
          (isUnit_of_res_ne (by change ψ (evalVDy d0 U 1 b c * qfDz 1 b c - evalVDz d0 U 1 b c * qfDy 1 b c) ≠ 0
                                rw[map_sub,map_mul,map_mul,map_evalVDy,map_evalVDz];simp[qfDy,qfDz,hψb,hψc,hUy_ne,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat]))
          (by linear_combination hQt) (by linear_combination hUt)
        obtain ⟨hq_ne,hqv⟩:=hsc_val vx 1 b' c' (by rw[←hvx,mul_one]) hqy_eq hqz_eq hu_ne
        refine ⟨hq_ne,?_⟩;rw[hqv,hu_val,ptInterS_eq_of_primPt R hPQ p q];have hm1:p.y*q.z-p.z*q.y=(ux*vx).1*(b*(c'-c)-c*(b'-b)):=by rw[hpy_eq,hpz_eq,hqy_eq,hqz_eq];simp;ring
        have hm2:p.z*q.x-p.x*q.z=(ux*vx).1*(-(c'-c)):=by rw[←hux,←hvx,hpz_eq,hqz_eq];simp;ring
        have hm3:p.x*q.y-p.y*q.x=(ux*vx).1*(b'-b):=by rw[←hux,←hvx,hpy_eq,hqy_eq];simp;ring
        rw[hm1,hm2,hm3,minVal3_unit_mul,minVal3_neg1,minVal3_swap12,minVal3_swap23,minVal3_swap12]
    · have hpxy:ψ p.y=ψ p.x:=sub_eq_zero.mp hyx
      have hpy:ψ p.y≠0:=by rcases p.hred with h | h | h <;> first | exact h | exact (hpxy.symm▸h) | exact absurd hpz h
      obtain ⟨uy,huy⟩:=isUnit_of_res_ne hpy;let a:=p.x*(uy⁻¹:Rˣ).1;let c:=p.z*(uy⁻¹:Rˣ).1;have hψa:ψ a=1:=by have:=congrArg ψ (u_mul_inv_eq p.x uy);rw[map_mul,huy,←hpxy] at this;exact mul_left_cancel₀ hpy (by rw[mul_one,←this])
      have hψc:ψ c=0:=by have:=congrArg ψ (u_mul_inv_eq p.z uy);rw[map_mul,hpz,huy] at this;exact (mul_eq_zero.mp this.symm).resolve_left hpy
      have hP2:specPt R ψ P=P2_pt k:=by rw[p.specPt_eq];exact mkPt_eq_iff.mpr ⟨ψ p.y,hpy,by change ψ p.x=_;rw[hpxy];ring,by ring,by change ψ p.z=_;simp[hpz]⟩
      rw[hP2,ptPlace_P2] at hord1
      have hUxz_ne:evalVDx d0 (mapV d0 ψ U) 1 1 0+evalVDz d0 (mapV d0 ψ U) 1 1 0≠0:=fun hUxz0=>by
        obtain ⟨ht1,_,hxd⟩:=p2_x_approx k;set XK:=affXK k/affYK k;set TK:=1/affYK k
        have hx1:HasOrdGe (Place.inf .P2) (XK-1 - TK) 2:=by
          have h1:HasOrdGe (Place.inf .P2) (ipEval p2X7L TK-1 - TK) 2:=by
            rw[show ipEval p2X7L TK-1 - TK=ipEval [0,0,2,-1,-1,9,0] TK by simp[p2X7L,ipEval];ring]
            exact hasOrdGe_ipEval_of_take_zero ht1 2 [0,0,2,-1,-1,9,0] (by decide)
          have h2:=(hxd.mono (by omega:(2:ℤ)<= 7)).add h1
          rwa[show XK-ipEval p2X7L TK+(ipEval p2X7L TK-1 - TK)=XK-1 - TK by ring] at h2
        have hxm1:HasOrdGe (Place.inf .P2) (XK-1) 1:=by have h:=(hx1.mono (by omega:(1:ℤ)<= 2)).add ht1;rwa[sub_add_cancel] at h
        have hU110:evalV d0 (mapV d0 ψ U) 1 1 0=0:=by
          have h:=evalV_homog_ring d0 (mapV d0 ψ U) (ψ p.y) 1 1 0;have hL:evalV d0 (mapV d0 ψ U) (ψ p.y*1) (ψ p.y*1) (ψ p.y*0)=evalV d0 (mapV d0 ψ U) (ψ p.x) (ψ p.y) (ψ p.z):=by rw[mul_one,mul_zero,hpxy,hpz]
          rw[hL,hUK_eq] at h;exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero d0 hpy)
        have htay:=hasOrdGe_evalV_taylor_y1 (v:=Place.inf .P2) (mapV d0 ψ U) 1 0 hxm1 ht1;rw[hU110,map_one,map_zero,add_sub_cancel,zero_add,sub_zero] at htay;have hord2:=htay.add (hx1.mul_zero_right (HasOrdGe.const _ (evalVDx d0 (mapV d0 ψ U) 1 1 0)))
        rw[show evalV d0 (mapV d0 (algebraMap k (QfFuncField k)) (mapV d0 ψ U)) XK 1 TK-(XK-1)*algebraMap k (QfFuncField k) (evalVDx d0 (mapV d0 ψ U) 1 1 0)-TK*algebraMap k (QfFuncField k) (evalVDz d0 (mapV d0 ψ U) 1 1 0)+(XK-1 - TK)*algebraMap k (QfFuncField k) (evalVDx d0 (mapV d0 ψ U) 1 1 0) =
            evalV d0 (mapV d0 (algebraMap k (QfFuncField k)) (mapV d0 ψ U)) XK 1 TK-TK*algebraMap k (QfFuncField k) (evalVDx d0 (mapV d0 ψ U) 1 1 0+evalVDz d0 (mapV d0 ψ U) 1 1 0) by rw[map_add];ring,hUxz0,map_zero,mul_zero,sub_zero] at hord2
        have:=divHom_ge_of_chartY hU_bar (by rw[H_Z_apply_P2,ordAt_inf_affYK_gen k .P2]) hord2;omega
      have hqx1:ψ (qfDx a 1 c)=-1:=by simp[qfDx,hψa,hψc,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat];ring
      have hqz1:ψ (qfDz a 1 c)=1:=by simp[qfDz,hψa,hψc,map_add,map_sub,map_mul,map_pow,map_ofNat]
      exact hfinish_y hpy uy huy (isUnit_of_res_ne (by rw[hqx1];exact neg_ne_zero.mpr one_ne_zero))
        (isUnit_of_res_ne (by change ψ (evalVDz d0 U a 1 c * qfDx a 1 c - evalVDx d0 U a 1 c * qfDz a 1 c) ≠ 0
                              rw[map_sub,map_mul,map_mul,map_evalVDz,map_evalVDx,hqx1,hqz1,hψa,hψc,map_one];intro h0;exact hUxz_ne (by linear_combination -h0)))
  · obtain ⟨uz,huz⟩:=isUnit_of_res_ne hpz;obtain ⟨vz,hvz⟩:=isUnit_of_res_ne (by rw[hqzk];exact mul_ne_zero hck hpz)
    let a:=p.x*(uz⁻¹:Rˣ).1;let b:=p.y*(uz⁻¹:Rˣ).1;let a':=q.x*(vz⁻¹:Rˣ).1;let b':=q.y*(vz⁻¹:Rˣ).1;have hpx_eq:=u_mul_inv_eq p.x uz;have hpy_eq:=u_mul_inv_eq p.y uz;have hqx_eq:=u_mul_inv_eq q.x vz;have hqy_eq:=u_mul_inv_eq q.y vz;have hQa:qfPoly a b 1=0:=by have h:=qfPoly_homog uz.1 a b 1;dsimp only[a,b] at h;rw[←hpx_eq,←hpy_eq,mul_one,huz,p.hQ] at h;exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 (huz▸uz.ne_zero))
    have hQa':qfPoly a' b' 1=0:=by have h:=qfPoly_homog vz.1 a' b' 1;dsimp only[a',b'] at h;rw[←hqx_eq,←hqy_eq,mul_one,hvz,q.hQ] at h;exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 (hvz▸vz.ne_zero))
    have hUa:evalV d0 U a b 1=0:=by have h:=evalV_homog_ring d0 U uz.1 a b 1;dsimp only[a,b] at h;rw[←hpx_eq,←hpy_eq,mul_one,huz,hUP] at h;exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero d0 (huz▸uz.ne_zero))
    have hQka:qfPoly (ψ a) (ψ b) 1=0:=by simpa[map_one] using map_qfPoly_zero ψ hQa
    have hUka:evalV d0 (mapV d0 ψ U) (ψ a) (ψ b) 1=0:=by have:=evalV_mapV ψ U a b 1;rw[hUa,map_zero,map_one] at this;exact this.symm
    rw[show specPt R ψ P=mkAffPt (ψ a) (ψ b) hQka by rw[p.specPt_eq];exact mkPt_eq_iff.mpr ⟨ψ p.z,hpz,by rw[←huz,←map_mul,←hpx_eq],by rw[←huz,←map_mul,←hpy_eq],by ring⟩] at hord1
    have hdet_R:IsUnit (evalVDx d0 U a b 1*qfDy a b 1-evalVDy d0 U a b 1*qfDx a b 1):=isUnit_of_res_ne (by
      rw[map_sub,map_mul,map_mul,map_evalVDx,map_evalVDy];simpa[qfDx,qfDy,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] using aff_jacobian_ne_zero_of_ord1 hU_bar hQka hUka hord1)
    have hne_ab:a'-a≠0\/b'-b≠0:=by
      by_contra h0;push Not at h0;apply hPQ;rw[p.hmk,q.hmk];apply mkPt_eq_iff.mpr
      exact hne_pair uz vz hpx_eq hpy_eq huz.symm hqx_eq hqy_eq hvz.symm (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2)
    have hQt:=taylor_qfPoly_aff a b a' b';rw[hQa,hQa',sub_self] at hQt;obtain ⟨b20,b11,b02,hUt⟩:=evalV_taylor_z1 U a b (a'-a) (b'-b);rw[add_sub_cancel,add_sub_cancel,hUa,sub_zero] at hUt
    have hgrad:qfDy (ψ a) (ψ b) 1≠0\/qfDx (ψ a) (ψ b) 1≠0:=by
      by_contra h0;push Not at h0
      have he:=euler_qfPoly (ψ a) (ψ b) 1;rw[hQka,mul_zero,one_mul,h0.1,h0.2,mul_zero,mul_zero,zero_add,zero_add] at he;rcases Stage2.qf_smooth_away_13_grad_ne_zero (Fact.out:(13:k)≠0) (Or.inr (Or.inr one_ne_zero)) hQka with h | h | h
      · exact h h0.2
      · exact h h0.1
      · exact h he
    have hmin_ab:ptInterS R P Q=minVal3 R (-(a'-a)) (-(b'-b)) (a*(b'-b)-b*(a'-a)):=by
      rw[ptInterS_eq_of_primPt R hPQ p q];have hm1:p.y*q.z-p.z*q.y=(uz*vz).1*(-(b'-b)):=by rw[←huz,←hvz,hpy_eq,hqy_eq];simp;ring
      have hm2:p.z*q.x-p.x*q.z=(uz*vz).1*(a'-a):=by rw[←huz,←hvz,hpx_eq,hqx_eq];simp;ring
      have hm3:p.x*q.y-p.y*q.x=(uz*vz).1*(a*(b'-b)-b*(a'-a)):=by rw[hpx_eq,hpy_eq,hqx_eq,hqy_eq];simp;ring
      rw[hm1,hm2,hm3,minVal3_unit_mul,minVal3_swap12,←minVal3_neg1]
    set q20:R:=3*a-b^2-3+(a'-a)-2*b*(b'-b)-(b'-b)^2;set q11:R:=-4*a*b+3*b^2+2+(-2*a+3*b)*(b'-b)+(b'-b)^2;set q02:R:=-a^2+3*a*b+1+a*(b'-b);rcases hgrad with hqy | hqx
    · obtain ⟨hu_ne,hu_val⟩:=valR_unif_of_chart (s:=a) (t:=b) (ds:=a'-a) (dt:=b'-b) (qs:=qfDx a b 1) (qt:=qfDy a b 1)
        (us:=evalVDx d0 U a b 1) (ut:=evalVDy d0 U a b 1) (a20:=q20) (a11:=q11) (a02:=q02) (b20:=b20) (b11:=b11) (b02:=b02)
        (uval:=evalV d0 U a' b' 1) (hdiff_mR uz vz huz hvz hpz hqzk hqxk) (hdiff_mR uz vz huz hvz hpz hqzk hqyk) hne_ab
        (isUnit_of_res_ne (by simpa[qfDy,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] using hqy)) hdet_R (by linear_combination hQt) (by linear_combination hUt)
      obtain ⟨hq_ne,hqv⟩:=hsc_val vz a' b' 1 hqx_eq hqy_eq (by rw[←hvz,mul_one]) hu_ne
      exact ⟨hq_ne,by rw[hqv,hu_val,hmin_ab]⟩
    · obtain ⟨hu_ne,hu_val⟩:=valR_unif_of_chart (s:=b) (t:=a) (ds:=b'-b) (dt:=a'-a) (qs:=qfDy a b 1) (qt:=qfDx a b 1)
        (us:=evalVDy d0 U a b 1) (ut:=evalVDx d0 U a b 1) (a20:=q02) (a11:=q11) (a02:=q20) (b20:=b02) (b11:=b11) (b02:=b20)
        (uval:=evalV d0 U a' b' 1) (hdiff_mR uz vz huz hvz hpz hqzk hqyk) (hdiff_mR uz vz huz hvz hpz hqzk hqxk) hne_ab.symm
        (isUnit_of_res_ne (by simpa[qfDx,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] using hqx)) (by simpa[neg_sub] using hdet_R.neg)
        (by linear_combination hQt) (by linear_combination hUt)
      obtain ⟨hq_ne,hqv⟩:=hsc_val vz a' b' 1 hqx_eq hqy_eq (by rw[←hvz,mul_one]) hu_ne
      exact ⟨hq_ne,by rw[hqv,hu_val,hmin_ab,show b*(a'-a)-a*(b'-b)=-(a*(b'-b)-b*(a'-a)) by ring,minVal3_swap12,minVal3_neg3]⟩
theorem valK_evalV_eq_pairS
  {R K:Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  [Fact ((13:ResidueField R)≠0)] {d:ℕ} {F:V d R} (hF_bar:mapV d (residue R) F≠0) (hFK:mapV d (algebraMap R K) F≠0)
  (hsplit:∀ v∈(divHom d (mapV d (algebraMap R K) F) hFK).support,∃ Q:QfPoint K,ptPlace Q=v)
  {P:QfPoint K} (p:PrimPt R P) (hFp:evalV d F p.x p.y p.z≠0) :
  valK R (algebraMap R K (evalV d F p.x p.y p.z))=pairS R P (divHom d (mapV d (algebraMap R K) F) hFK):=by
  let k:=ResidueField R;let ψ:R →+* k:=residue R;let iR:=algebraMap R K;let Pbar:=specPt R ψ P
  have hlift:∀ {m:ℕ} {E:Stage2.Div K} {w:V m k},w∈specSubspace R ψ m (homSpace m E)->∃ v:V m R,mapV m iR v∈homSpace m E/\mapV m ψ v=w:=fun {m E w} hw=>by
    refine Submodule.span_induction (p:=fun u _=>∃ v:V m R,mapV m iR v∈homSpace m E/\mapV m ψ v=u) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨v,hv,rfl⟩;exact ⟨v,hv,rfl⟩
    · exact ⟨0,by rw[mapV_zero];exact (homSpace m E).zero_mem,mapV_zero m _⟩
    · rintro _ _ _ _ ⟨v1,h1,rfl⟩ ⟨v2,h2,rfl⟩;exact ⟨v1+v2,by rw[mapV_add];exact (homSpace m E).add_mem h1 h2,mapV_add m _ v1 v2⟩
    · rintro c _ _ ⟨v,hv,rfl⟩;obtain ⟨r,rfl⟩:=residue_surjective c;exact ⟨r•v,by rw[mapV_smul];exact (homSpace m E).smul_mem _ hv,mapV_smul m ψ r v⟩
  have hK_ne:∀ {m:ℕ} {v:V m R},mapV m ψ v≠0->mapV m iR v≠0:=fun {m v} hv h0 =>
    hv (by ext j;simp only[mapV,Pi.zero_apply];rw[show v j=0 from IsFractionRing.injective R K ((congrFun h0 j).trans (map_zero _).symm),map_zero])
  have hu_ev:∀ {m:ℕ} {G:V m R} (hGb:mapV m ψ G≠0) {Q:QfPoint K} (q:PrimPt R Q),ptPlace (specPt R ψ Q)∉(divHom m (mapV m ψ G) hGb).support->IsUnit (evalV m G q.x q.y q.z):=fun {m G} hGb {Q} q hnot=>by
    by_contra hnu;apply hnot;rw[q.specPt_eq];exact ptPlace_mem_support_divHom_of_evalV_zero hGb (by rw[←evalV_mapV,res_zero_of_not_unit hnu])
  obtain ⟨H_bar,hH_bar,_,hH_av⟩:=Stage3.exists_avoiding_homSpace (F:=k) (E:=0) le_rfl {ptPlace Pbar} 5 (by simp[placeDeg_ptPlace])
  obtain ⟨C_bar,hC_bar,_,hC_av⟩:=Stage3.exists_avoiding_homSpace (F:=k) (E:=0) le_rfl {ptPlace Pbar} (d+5) (by simp[placeDeg_ptPlace];omega)
  choose liftR hliftR using residue_surjective (R:=R)
  let H:V 5 R:=fun m=>liftR (H_bar m);let C:V (d+5) R:=fun m=>liftR (C_bar m)
  have hH_red:mapV 5 ψ H=H_bar:=by ext m;exact hliftR (H_bar m)
  have hC_red:mapV (d+5) ψ C=C_bar:=by ext m;exact hliftR (C_bar m)
  have hH_bar':mapV 5 ψ H≠0:=hH_red.symm▸hH_bar;have hC_bar':mapV (d+5) ψ C≠0:=hC_red.symm▸hC_bar;have hHK:=hK_ne hH_bar';have hCK:=hK_ne hC_bar';let FH:V (d+5) R:=mulV d 5 F H;have hFH_bar:mapV (d+5) ψ FH≠0:=by rw[mapV_mulV];exact mulV_ne_zero hF_bar hH_bar'
  have hFHK:=hK_ne hFH_bar;let S1:Finset (Place k):=(divHom d (mapV d ψ F) hF_bar).support ∪ (divHom 5 (mapV 5 ψ H) hH_bar').support ∪ (divHom (d+5) (mapV (d+5) ψ C) hC_bar').support ∪ {ptPlace Pbar};let d0:ℕ:=(∑ v∈S1,placeDeg v)+9;obtain ⟨U_bar,hU_bar,hU_mem,hU_av⟩:=Stage3.exists_avoiding_homSpace (F:=k) (E:=single (ptPlace Pbar) 1) (single_nonneg.mpr (by norm_num:(0:ℤ)<= 1)) S1 d0 (by rw[degDiv_single,placeDeg_ptPlace];dsimp only[d0];omega)
  obtain ⟨B_bar,hB_bar,_,hB_av⟩:=Stage3.exists_avoiding_homSpace (F:=k) (E:=0) le_rfl S1 d0 (by dsimp only[d0];simp;omega)
  have hspP:specSubspace R ψ d0 (homSpace d0 (single (ptPlace P) 1))=homSpace d0 (single (ptPlace Pbar) 1):=by
    have h1:=specSubspace_homSpace_eq (R:=R) (K:=K) (d:=d0) ψ (E:=single (ptPlace P) 1) (single_nonneg.mpr (by norm_num:(0:ℤ)<= 1)) (by rw[degDiv_single,placeDeg_ptPlace];dsimp only[d0];omega)
    rwa[←specDiv_of_nonneg (R:=R) ψ (single_nonneg.mpr (by norm_num:(0:ℤ)<= 1)),specDiv_ptPlace (R:=R) ψ P] at h1
  obtain ⟨U,hU_hom,hU_red⟩:=hlift (hspP.symm▸hU_mem);let B:V d0 R:=fun m=>liftR (B_bar m);have hB_red:mapV d0 ψ B=B_bar:=by ext m;exact hliftR (B_bar m)
  have hU_bar':mapV d0 ψ U≠0:=hU_red.symm▸hU_bar;have hB_bar':mapV d0 ψ B≠0:=hB_red.symm▸hB_bar;have hUK:=hK_ne hU_bar';have hBK:=hK_ne hB_bar';let RU:Stage2.Div K:=divHom d0 (mapV d0 iR U) hUK-single (ptPlace P) 1;have hRU_nn:0<= RU:=sub_nonneg.mpr ((mem_homSpace_iff.mp hU_hom) hUK)
  have hspec_RU:specDiv R ψ RU=divHom d0 U_bar hU_bar-single (ptPlace Pbar) 1:=by
    dsimp only[RU];rw[map_sub,specDiv_divHom_primitive (R:=R) ψ U hU_bar',specDiv_ptPlace (R:=R) ψ P,dHc hU_bar' hU_bar hU_red]
  have hdisj_RU:Disjoint (specDiv R ψ RU).support S1:=Finset.disjoint_right.mpr fun v hv=>by rw[notMem_support_iff,hspec_RU];exact hU_av v hv
  have hdisj_B:Disjoint (divHom d0 (mapV d0 ψ B) hB_bar').support S1:=Finset.disjoint_right.mpr fun v hv=>by rw[notMem_support_iff,dHc hB_bar' hB_bar hB_red];simpa using hB_av v hv
  have hordU1:divHom d0 (mapV d0 ψ U) hU_bar' (ptPlace Pbar)=1:=by
    have h1:=hU_av (ptPlace Pbar) (Finset.mem_union_right _ (Finset.mem_singleton_self _));rw[dHc hU_bar' hU_bar hU_red];simp only[Finsupp.sub_apply,single_eq_same] at h1;omega
  have hUP0:evalV d0 U p.x p.y p.z=0:=by
    have hpos:0< divHom d0 (mapV d0 iR U) hUK (ptPlace P):=by have:=(mem_homSpace_iff.mp hU_hom) hUK (ptPlace P);simp at this;omega
    rw[p.hmk] at hpos;exact IsFractionRing.injective R K (by rw[map_zero,←(divHom_ptPlace_pos_iff d0 _ hUK _ _ _ _ _).mp hpos,←evalV_mapV])
  have hC_supp:(divHom (d+5) (mapV (d+5) ψ C) hC_bar').support⊆S1:=Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left;have hH_supp:(divHom 5 (mapV 5 ψ H) hH_bar').support⊆S1:=Finset.Subset.trans Finset.subset_union_right (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
  have hF_supp:(divHom d (mapV d ψ F) hF_bar).support⊆S1:=Finset.Subset.trans Finset.subset_union_left (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
  have hFH_supp:(divHom (d+5) (mapV (d+5) ψ FH) hFH_bar).support⊆S1:=by
    rw[(dHc hFH_bar (mulV_ne_zero hF_bar hH_bar') (mapV_mulV d 5 ψ F H)).trans (divHom_mulV d 5 _ _ hF_bar hH_bar' _)];exact Finset.Subset.trans support_add (Finset.union_subset hF_supp hH_supp)
  have hP_not_H:ptPlace Pbar∉(divHom 5 (mapV 5 ψ H) hH_bar').support:=by rw[notMem_support_iff,dHc hH_bar' hH_bar hH_red];simpa using hH_av (ptPlace Pbar) (Finset.mem_singleton_self _)
  have hP_not_C:ptPlace Pbar∉(divHom (d+5) (mapV (d+5) ψ C) hC_bar').support:=by rw[notMem_support_iff,dHc hC_bar' hC_bar hC_red];simpa using hC_av (ptPlace Pbar) (Finset.mem_singleton_self _)
  have hUe:divHom d0 (mapV d0 ψ U) hU_bar'=specDiv R ψ RU+single (ptPlace Pbar) 1:=by rw[hspec_RU,dHc hU_bar' hU_bar hU_red];abel
  have hU_disj_HC:∀ {m:ℕ} {G:V m R} (hGb:mapV m ψ G≠0),(divHom m (mapV m ψ G) hGb).support⊆S1->ptPlace Pbar∉(divHom m (mapV m ψ G) hGb).support->Disjoint (divHom d0 (mapV d0 ψ U) hU_bar').support (divHom m (mapV m ψ G) hGb).support:=fun hGb hsub hnp=>by
    rw[hUe];exact Disjoint.mono_left support_add (Finset.disjoint_union_left.mpr ⟨hdisj_RU.mono_right hsub,Finset.disjoint_left.mpr fun v hv hvG=>hnp (Finset.mem_singleton.mp (support_single_subset hv)▸hvG)⟩)
  let f:=toFuncFieldUnit (d+5) (mapV (d+5) iR FH) hFHK/toFuncFieldUnit (d+5) (mapV (d+5) iR C) hCK;let g:=toFuncFieldUnit d0 (mapV d0 iR U) hUK/toFuncFieldUnit d0 (mapV d0 iR B) hBK
  have hdiv_f:divFuncRaw f=divHom d (mapV d iR F) hFK+divHom 5 (mapV 5 iR H) hHK-divHom (d+5) (mapV (d+5) iR C) hCK:=by
    rw[show divFuncRaw f=divHom (d+5) (mapV (d+5) iR FH) hFHK-divHom (d+5) (mapV (d+5) iR C) hCK by ext v;simp[f,divFuncRaw_apply,ordAt_div,divHom],(dHc hFHK (mulV_ne_zero hFK hHK) (mapV_mulV d 5 iR F H)).trans (divHom_mulV d 5 _ _ hFK hHK _)]
  have hdiv_g:divFuncRaw g=single (ptPlace P) 1+RU-divHom d0 (mapV d0 iR B) hBK:=by ext v;simp[g,RU,divFuncRaw_apply,ordAt_div,divHom]
  have hP_not_F:ptPlace P∉(divHom d (mapV d iR F) hFK).support:=by
    rw[notMem_support_iff,p.hmk];exact le_antisymm (not_lt.mp fun hp=>hFp (IsFractionRing.injective R K (by rw[map_zero,←(divHom_ptPlace_pos_iff d _ hFK _ _ _ _ _).mp hp,←evalV_mapV]))) (divHom_nonneg d _ _ _)
  have hP_not_K:∀ {m:ℕ} {G:V m R} (hGb:mapV m ψ G≠0) (hGK:mapV m iR G≠0),ptPlace Pbar∉(divHom m (mapV m ψ G) hGb).support->ptPlace P∉(divHom m (mapV m iR G) hGK).support :=
    fun hGb hGK hnp=>Finset.disjoint_left.mp (disj_of_specDiv_disj ψ (single_nonneg.mpr (by norm_num:(0:ℤ)<= 1)) (divHom_nonneg _ _ hGK) (by
      rw[specDiv_ptPlace (R:=R) ψ P,specDiv_divHom_primitive (R:=R) ψ _ hGb];exact Finset.disjoint_left.mpr fun v hv=>by rw[Finset.mem_singleton.mp (support_single_subset hv)];exact hnp)) (by simp)
  have hdisj_f_RU:Disjoint (divFuncRaw f).support RU.support:=Disjoint.mono_left (divFuncRaw_div_supp hFHK hCK) (Finset.disjoint_union_left.mpr
    ⟨disj_of_specDiv_disj ψ (divHom_nonneg _ _ hFHK) hRU_nn (by rw[specDiv_divHom_primitive (R:=R) ψ FH hFH_bar];exact hdisj_RU.symm.mono_left hFH_supp),disj_of_specDiv_disj ψ (divHom_nonneg _ _ hCK) hRU_nn (by rw[specDiv_divHom_primitive (R:=R) ψ C hC_bar'];exact hdisj_RU.symm.mono_left hC_supp)⟩)
  have hdisj_f_B:Disjoint (divFuncRaw f).support (divHom d0 (mapV d0 iR B) hBK).support:=Disjoint.mono_left (divFuncRaw_div_supp hFHK hCK) (Finset.disjoint_union_left.mpr
    ⟨disj_of_specDiv_disj ψ (divHom_nonneg _ _ hFHK) (divHom_nonneg d0 _ hBK) (by rw[specDiv_divHom_primitive (R:=R) ψ FH hFH_bar,specDiv_divHom_primitive (R:=R) ψ B hB_bar'];exact hdisj_B.symm.mono_left hFH_supp),disj_of_specDiv_disj ψ (divHom_nonneg _ _ hCK) (divHom_nonneg d0 _ hBK) (by rw[specDiv_divHom_primitive (R:=R) ψ C hC_bar',specDiv_divHom_primitive (R:=R) ψ B hB_bar'];exact hdisj_B.symm.mono_left hC_supp)⟩)
  have hdisj_f_P:Disjoint (divFuncRaw f).support (single (ptPlace P) (1:ℤ)).support:=by
    rw[Finset.disjoint_right];intro v hv;rw[Finset.mem_singleton.mp (support_single_subset hv),notMem_support_iff,hdiv_f];simp[notMem_support_iff.mp hP_not_F,notMem_support_iff.mp (hP_not_K hH_bar' hHK hP_not_H),notMem_support_iff.mp (hP_not_K hC_bar' hCK hP_not_C)]
  have hg_sub:(divFuncRaw g).support⊆(single (ptPlace P) (1:ℤ)).support ∪ RU.support ∪ (divHom d0 (mapV d0 iR B) hBK).support:=by
    rw[hdiv_g,sub_eq_add_neg];exact Finset.Subset.trans support_add (Finset.union_subset_union support_add (by simp))
  have hweil:=weil_reciprocity (f:=f) (g:=g) (Disjoint.mono_right hg_sub (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdisj_f_P,hdisj_f_RU⟩,hdisj_f_B⟩))
  have hord0:∀ {u:(QfFuncField K)ˣ} {E:Stage2.Div K},Disjoint (divFuncRaw u).support E.support->∀ v∈E.support,ordAt v u=0 :=
    fun hd v hv=>by simpa[divFuncRaw_apply] using notMem_support_iff.mp (Finset.disjoint_right.mp hd hv)
  have hev_ne:∀ {u:(QfFuncField K)ˣ} {E:Stage2.Div K},Disjoint (divFuncRaw u).support E.support->evalDiv u E≠0 :=
    fun hd=>Finset.prod_ne_zero_iff.mpr fun v hv=>zpow_ne_zero _ (normRes_ne_zero v (hord0 hd v hv))
  have hval_split:∀ (u:(QfFuncField K)ˣ) {E1 E2 E3:Stage2.Div K},Disjoint (divFuncRaw u).support E1.support->Disjoint (divFuncRaw u).support E2.support->Disjoint (divFuncRaw u).support E3.support->valK R (evalDiv u E2)=0->valK R (evalDiv u E3)=0->valK R (evalDiv u (E1+E2-E3))=valK R (evalDiv u E1):=fun u {E1 E2 E3} hd1 hd2 hd3 h2 h3=>by
    have hd12:Disjoint (divFuncRaw u).support (E1+E2).support:=Disjoint.mono_right support_add (Finset.disjoint_union_right.mpr ⟨hd1,hd2⟩);rw[sub_eq_add_neg,evalDiv_add u (hord0 hd12) (fun v hv=>hord0 hd3 v (by simpa using hv)),evalDiv_add u (hord0 hd1) (hord0 hd2),evalDiv_neg_right u (hord0 hd3),valK_mul R (mul_ne_zero (hev_ne hd1) (hev_ne hd2)) (inv_ne_zero (hev_ne hd3)),valK_mul R (hev_ne hd1) (hev_ne hd2),valK_inv R (hev_ne hd3),h2,h3];ring
  have hval_LHS:valK R (evalDiv f (divFuncRaw g))=valK R (iR (evalV d F p.x p.y p.z)):=by
    rw[hdiv_g,hval_split f hdisj_f_P hdisj_f_RU hdisj_f_B
      (valK_evalDiv_eq_zero_of_disj_specDiv hFH_bar hC_bar' hFHK hCK hRU_nn (hdisj_RU.symm.mono_left hFH_supp) (hdisj_RU.symm.mono_left hC_supp) hdisj_f_RU)
      (valK_evalDiv_eq_zero_of_disj_specDiv hFH_bar hC_bar' hFHK hCK (divHom_nonneg d0 _ hBK)
        (by rw[specDiv_divHom_primitive (R:=R) ψ B hB_bar'];exact hdisj_B.symm.mono_left hFH_supp)
        (by rw[specDiv_divHom_primitive (R:=R) ψ B hB_bar'];exact hdisj_B.symm.mono_left hC_supp) hdisj_f_B)]
    have hHp_u:=hu_ev hH_bar' p hP_not_H;have hCp_u:=hu_ev hC_bar' p hP_not_C
    have hevP:evalDiv f (single (ptPlace P) 1)=iR (evalV d F p.x p.y p.z)*iR (evalV 5 H p.x p.y p.z)/iR (evalV (d+5) C p.x p.y p.z):=by
      rw[evalDiv,Finset.prod_subset support_single_subset (fun v _ hv=>by rw[notMem_support_iff.mp hv,zpow_zero]),Finset.prod_singleton,single_eq_same,zpow_one]
      dsimp only[f];rw[Units.val_div_eq_div_val];change normRes _ (toFuncField (d+5) _/toFuncField (d+5) _)=_;rw[normRes_primPt_divHomRatio _ _ p (by rw[←evalV_mapV];exact aM_ne hCp_u.ne_zero),←evalV_mapV,←evalV_mapV,show evalV (d+5) FH p.x p.y p.z=evalV d F p.x p.y p.z*evalV 5 H p.x p.y p.z from evalV_mulV d 5 F H p.x p.y p.z p.hQ,map_mul]
    rw[hevP,valK_div R (mul_ne_zero (aM_ne hFp) (aM_ne hHp_u.ne_zero)) (aM_ne hCp_u.ne_zero),valK_mul R (aM_ne hFp) (aM_ne hHp_u.ne_zero),(valK_algebraMap_eq_zero_iff_isUnit R hHp_u.ne_zero).mpr hHp_u,(valK_algebraMap_eq_zero_iff_isUnit R hCp_u.ne_zero).mpr hCp_u];ring
  have hval_RHS:valK R (evalDiv g (divFuncRaw f))=pairS R P (divHom d (mapV d iR F) hFK):=by
    have hdisj_g_G:∀ {m:ℕ} {G:V m R} (hGb:mapV m ψ G≠0) (hGK:mapV m iR G≠0),(divHom m (mapV m ψ G) hGb).support⊆S1->ptPlace Pbar∉(divHom m (mapV m ψ G) hGb).support->Disjoint (divFuncRaw g).support (divHom m (mapV m iR G) hGK).support/\valK R (evalDiv g (divHom m (mapV m iR G) hGK))=0:=fun {m G} hGb hGK hsub hnp=>by
      have hd:Disjoint (divFuncRaw g).support (divHom m (mapV m iR G) hGK).support:=Disjoint.mono_left (divFuncRaw_div_supp hUK hBK) (Finset.disjoint_union_left.mpr
        ⟨disj_of_specDiv_disj ψ (divHom_nonneg d0 _ hUK) (divHom_nonneg m _ hGK) (by rw[specDiv_divHom_primitive (R:=R) ψ U hU_bar',specDiv_divHom_primitive (R:=R) ψ _ hGb];exact hU_disj_HC hGb hsub hnp),disj_of_specDiv_disj ψ (divHom_nonneg d0 _ hBK) (divHom_nonneg m _ hGK) (by rw[specDiv_divHom_primitive (R:=R) ψ B hB_bar',specDiv_divHom_primitive (R:=R) ψ _ hGb];exact hdisj_B.mono_right hsub)⟩)
      exact ⟨hd,valK_evalDiv_eq_zero_of_disj_specDiv hU_bar' hB_bar' hUK hBK (divHom_nonneg m _ hGK)
        (by rw[specDiv_divHom_primitive (R:=R) ψ _ hGb];exact hU_disj_HC hGb hsub hnp)
        (by rw[specDiv_divHom_primitive (R:=R) ψ _ hGb];exact hdisj_B.mono_right hsub) hd⟩
    obtain ⟨hdisj_g_H,hv_H⟩:=hdisj_g_G hH_bar' hHK hH_supp hP_not_H;obtain ⟨hdisj_g_C,hv_C⟩:=hdisj_g_G hC_bar' hCK hC_supp hP_not_C
    have hdisj_g_F:Disjoint (divFuncRaw g).support (divHom d (mapV d iR F) hFK).support:=Disjoint.mono_left hg_sub (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun v hv=>by rw[Finset.mem_singleton.mp (support_single_subset hv)];exact hP_not_F,disj_of_specDiv_disj ψ hRU_nn (divHom_nonneg d _ hFK) (by rw[specDiv_divHom_primitive (R:=R) ψ F hF_bar];exact hdisj_RU.mono_right hF_supp)⟩,
       disj_of_specDiv_disj ψ (divHom_nonneg d0 _ hBK) (divHom_nonneg d _ hFK) (by rw[specDiv_divHom_primitive (R:=R) ψ B hB_bar',specDiv_divHom_primitive (R:=R) ψ F hF_bar];exact hdisj_B.mono_right hF_supp)⟩)
    rw[hdiv_f,hval_split g hdisj_g_F hdisj_g_H hdisj_g_C hv_H hv_C,evalDiv,valK_prod R _ _ (fun v hv=>zpow_ne_zero _ (normRes_ne_zero v (hord0 hdisj_g_F v hv))),pairS]
    refine Finset.sum_congr rfl fun v hv=>?_;obtain ⟨Q,rfl⟩:=hsplit v hv
    rw[ptOfPlace_ptPlace,valK_zpow R (normRes_ne_zero _ (hord0 hdisj_g_F _ hv))];congr 1;obtain ⟨q⟩:=exists_primPt R Q;have hPQ:P≠Q:=fun h=>hP_not_F (h▸hv)
    have hQ_in_Fbar:ptPlace (specPt R ψ Q)∈(divHom d (mapV d ψ F) hF_bar).support:=by
      have:=specPt_mem_specDiv_of_mem ψ (divHom_nonneg d _ hFK) hv;rwa[specDiv_divHom_primitive (R:=R) ψ F hF_bar] at this
    have hBq_u:=hu_ev hB_bar' q (fun hm=>Finset.disjoint_left.mp hdisj_B hm (hF_supp hQ_in_Fbar))
    have hnr_eq:normRes (ptPlace Q) g.val=iR (evalV d0 U q.x q.y q.z)/iR (evalV d0 B q.x q.y q.z):=by
      dsimp only[g];rw[Units.val_div_eq_div_val];change normRes _ (toFuncField d0 _/toFuncField d0 _)=_;rw[normRes_primPt_divHomRatio _ _ q (by rw[←evalV_mapV];exact aM_ne hBq_u.ne_zero),←evalV_mapV,←evalV_mapV]
    rw[hnr_eq]
    by_cases hsp_eq:specPt R ψ Q=Pbar
    · obtain ⟨hUq_ne,hUq_val⟩:=valK_evalV_unif_eq_ptInterS hU_bar' hPQ p q hsp_eq hUP0 hordU1
      rw[valK_div R (aM_ne hUq_ne) (aM_ne hBq_u.ne_zero),(valK_algebraMap_eq_zero_iff_isUnit R hBq_u.ne_zero).mpr hBq_u,sub_zero,hUq_val]
    · have hUq_u:=hu_ev hU_bar' q (fun hm=>by
        rw[hUe] at hm;rcases Finset.mem_union.mp (support_add hm) with h1 | h2
        · exact Finset.disjoint_left.mp hdisj_RU h1 (hF_supp hQ_in_Fbar)
        · exact hsp_eq (ptPlace_injective k (Finset.mem_singleton.mp (support_single_subset h2))))
      rw[valK_div R (aM_ne hUq_u.ne_zero) (aM_ne hBq_u.ne_zero),(valK_algebraMap_eq_zero_iff_isUnit R hUq_u.ne_zero).mpr hUq_u,(valK_algebraMap_eq_zero_iff_isUnit R hBq_u.ne_zero).mpr hBq_u,sub_zero,ptInterS_eq_zero_of_specPt_ne R (Ne.symm hsp_eq)]
  rw[←hval_LHS,hweil,hval_RHS]
lemma valK_evalV_ge_pairS
  {R K:Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  [Fact ((13:ResidueField R)≠0)] {d:ℕ} {F:V d R} (hFK:mapV d (algebraMap R K) F≠0)
  (hsplit:∀ v∈(divHom d (mapV d (algebraMap R K) F) hFK).support,∃ Q:QfPoint K,ptPlace Q=v)
  {P:QfPoint K} (p:PrimPt R P) (hFp:evalV d F p.x p.y p.z≠0) :
  pairS R P (divHom d (mapV d (algebraMap R K) F) hFK)<= valK R (algebraMap R K (evalV d F p.x p.y p.z)):=by
  classical
  obtain ⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible R;have hϖ0:=hϖ.ne_zero;have hϖK:=aM_ne (K:=K) hϖ0;have hvϖ:=valR_uniformizer R hϖ;let S:Finset (ReducedMon d):=Finset.univ.filter fun m=>F m≠0
  have hSne:S.Nonempty:=by
    by_contra h0;rw[Finset.not_nonempty_iff_eq_empty] at h0;apply hFK;ext m
    have hm:F m=0:=by by_contra h;exact Finset.notMem_empty m (h0▸Finset.mem_filter.mpr ⟨Finset.mem_univ m,h⟩)
    simp[mapV,hm]
  let e:ℕ:=(S.image fun m=>valR R (F m)).min' (hSne.image _)
  obtain ⟨m0,hm0S,hm0e⟩:=Finset.mem_image.mp (Finset.min'_mem (S.image fun m=>valR R (F m)) (hSne.image _))
  have hm0_ne:F m0≠0:=(Finset.mem_filter.mp hm0S).2
  choose G hG using fun m=>(by
    by_cases hm:F m=0;exact ⟨0,by simp[hm]⟩
    exact (valR_le_iff_dvd R (pow_ne_zero e hϖ0) hm).mp (by rw[valR_pow R hϖ0 e,hvϖ,mul_one];exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ m,hm⟩))):∃ g:R,F m=ϖ^e*g)
  have hG_red:mapV d (residue R) G≠0:=fun h0=>by
    have hGm0_ne:G m0≠0:=fun hz=>hm0_ne (by rw[hG m0,hz,mul_zero])
    have hv:=congrArg (valR R) (hG m0);rw[valR_mul R (pow_ne_zero e hϖ0) hGm0_ne,valR_pow R hϖ0 e,hvϖ,mul_one,hm0e] at hv;exact (mem_maximalIdeal (G m0)).mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h0 m0)) ((valR_eq_zero_iff_isUnit R hGm0_ne).mp (by omega))
  have hF_sc:mapV d (algebraMap R K) F=(algebraMap R K ϖ^e)•mapV d (algebraMap R K) G:=by ext m;simp[mapV,hG m,map_mul,map_pow]
  have hGK:mapV d (algebraMap R K) G≠0:=fun h0=>hFK (by rw[hF_sc,h0,smul_zero])
  have hdiv_eq:divHom d (mapV d (algebraMap R K) F) hFK=divHom d (mapV d (algebraMap R K) G) hGK :=
    (dHc hFK (smul_ne_zero (pow_ne_zero e hϖK) hGK) hF_sc).trans (divHom_smul d (pow_ne_zero e hϖK) hGK)
  have hev_eq:evalV d F p.x p.y p.z=ϖ^e*evalV d G p.x p.y p.z:=by simp only[evalV,hG,mul_assoc,Finset.mul_sum]
  have hGp_ne:evalV d G p.x p.y p.z≠0:=fun h0=>hFp (by rw[hev_eq,h0,mul_zero])
  rw[hdiv_eq,←valK_evalV_eq_pairS hG_red hGK (hdiv_eq▸hsplit) p hGp_ne,hev_eq,map_mul,map_pow,valK_mul R (pow_ne_zero e hϖK) (aM_ne hGp_ne),valK_pow R hϖK e,valK_algebraMap R hϖ0,hvϖ];omega
end ValEvalV
section GoodPrimesEval
lemma lin_ne_zero_of_coords {A:Type*} [CommRing A] {a b c:A} (h:a≠0\/b≠0\/c≠0):linFormV1 a b c≠0:=fun h0=>by
  rcases h with h | h | h
  · exact h (by simpa[linFormV1,monToV,redMonCoeff] using congrFun h0 ⟨(1,0,0),by decide⟩)
  · exact h (by simpa[linFormV1,monToV,redMonCoeff] using congrFun h0 ⟨(0,1,0),by decide⟩)
  · exact h (by simpa[linFormV1,monToV,redMonCoeff] using congrFun h0 ⟨(0,0,1),by decide⟩)
lemma mem_supp_sum_single {F:Type*} [Field F] {n:ℕ} (Qs:Fin n->QfPoint F) (i:Fin n) :
  ptPlace (Qs i)∈(∑ j:Fin n,single (ptPlace (Qs j)) (1:ℤ)).support:=by
  rw[mem_support_iff,finsupp_sum_apply]
  have:(1:ℤ)<= ∑ j:Fin n,single (ptPlace (Qs j)) (1:ℤ) (ptPlace (Qs i)) :=
    le_trans (by simp) (Finset.single_le_sum (fun j _=>single_nonneg.mpr (by norm_num) _) (Finset.mem_univ i))
  omega
lemma ex_of_mem_supp_sum_single {F:Type*} [Field F] {n:ℕ} {s:Finset (Fin n)} {Qs:Fin n->QfPoint F} {v:Place F}
  (hv:v∈(∑ i∈s,single (ptPlace (Qs i)) (1:ℤ)).support):∃ i∈s,v=ptPlace (Qs i):=by
  by_contra hnot;push Not at hnot
  exact mem_support_iff.mp hv (by rw[finsupp_sum_apply];exact Finset.sum_eq_zero fun i hi=>single_eq_of_ne (hnot i hi))
lemma ordAt_div_zero_of_disj {L:Type*} [Field L] [Fact ((13:L)≠0)] {d:ℕ} {A B:V d L} (hA:A≠0) (hB:B≠0)
  {D:Stage2.Div L} (hdA:Disjoint (divHom d A hA).support D.support) (hdB:Disjoint (divHom d B hB).support D.support)
  {v:Place L} (hv:v∈D.support):ordAt v (toFuncFieldUnit d A hA/toFuncFieldUnit d B hB)=0:=by
  have h1:=notMem_support_iff.mp (Finset.disjoint_right.mp hdA hv);have h2:=notMem_support_iff.mp (Finset.disjoint_right.mp hdB hv);rw[ordAt_div];simp only[divHom,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,divFuncRaw_apply] at h1 h2;omega
lemma chow_poly_eq_of_eval {K:Type*} [Field K] [CharZero K] {n:ℕ}
  (x y z:Fin n->K) (hne:∀ i,x i≠0\/y i≠0\/z i≠0) (h111:∀ i,x i+y i+z i≠0)
  (D_K:K) (hDK:D_K≠0) (H:MvPolynomial (Fin 3) K)
  (heval:∀ a b c:K,(∀ i,a*x i+b*y i+c*z i≠0)->(∏ i:Fin n,((a*x i+b*y i+c*z i)/(x i+y i+z i)))=MvPolynomial.eval ![a,b,c] H/D_K) :
  C D_K*(∏ i:Fin n,(X 0*C (x i)+X 1*C (y i)+X 2*C (z i)))=C (∏ i:Fin n,(x i+y i+z i))*H:=by
  let P_lin:MvPolynomial (Fin 3) K:=∏ i:Fin n,(X 0*C (x i)+X 1*C (y i)+X 2*C (z i));let Δ:MvPolynomial (Fin 3) K:=C D_K*P_lin-C (∏ i:Fin n,(x i+y i+z i))*H
  have hP_ne:P_lin≠0:=Finset.prod_ne_zero_iff.mpr fun i _ h0=>by
    have h0':C (x i)*X (0:Fin 3)+C (y i)*X 1+C (z i)*X 2=0:=by rw[←h0];ring
    rcases hne i with hx | hy | hz
    · exact hx ((mv_coeff_lin3 (x i) (y i) (z i)).1.symm.trans (by rw[h0'];rfl))
    · exact hy ((mv_coeff_lin3 (x i) (y i) (z i)).2.1.symm.trans (by rw[h0'];rfl))
    · exact hz ((mv_coeff_lin3 (x i) (y i) (z i)).2.2.symm.trans (by rw[h0'];rfl))
  have hzero:Δ*P_lin=0:=funext_iff.mpr fun f=>by
    rw[map_mul,map_zero];by_cases hall:∀ i,f 0*x i+f 1*y i+f 2*z i≠0
    · have h1:=heval (f 0) (f 1) (f 2) hall
      rw[show ![f 0,f 1,f 2]=f from funext fun j=>by fin_cases j <;> rfl,Finset.prod_div_distrib] at h1
      have hcr:=(div_eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _=>h111 i) hDK).mp h1
      have hΔ0:MvPolynomial.eval f Δ=0:=by dsimp only[Δ,P_lin];simp only[map_sub,map_mul,map_prod,map_add,eval_C,eval_X];linear_combination hcr
      rw[hΔ0,zero_mul]
    · push Not at hall;rcases hall with ⟨i0,hi0⟩
      have hP0:MvPolynomial.eval f P_lin=0:=by dsimp only[P_lin];simp only[map_prod,map_add,map_mul,eval_C,eval_X];exact Finset.prod_eq_zero (Finset.mem_univ i0) hi0
      rw[hP0,mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hP_ne)
def H_tan {A:Type*} [CommRing A] (qx qy qz u v:A):A :=
  let X0:=-u*qz+v*qy
  X0^3*u+qx*(-X0^2*(v^2+3*u^2))+qx^2*(X0*(-v^3-2*v*u^2+u^3))+qx^3*(v^2*u^2+3*v*u^3+u^4)
lemma qx_mul_H_tan {A:Type*} [CommRing A] (qx qy qz u v:A) :
  qx*H_tan qx qy qz u v=qfPoly (-u*qz+v*qy) (-v*qx) (u*qx):=by simp only[H_tan,qfPoly];ring
lemma H_tan_prim_over_field {k:Type*} [Field k] [Fact ((13:k)≠0)] {qx qy qz:k} (hgrad:qx≠0\/qy≠0\/qz≠0) :
  H_tan (C qx) (C qy) (C qz) (X (0:Fin 2)) (X 1)≠0:=by
  intro h0;by_cases hqx:qx=0
  · by_cases hqz:qz=0
    · have hqy:qy≠0:=by rcases hgrad with h | h | h <;> tauto
      have he:=congrArg (MvPolynomial.eval ![1,1]) h0;simp[H_tan,hqx,hqz,pow_ne_zero 3 hqy] at he
    · have he:=congrArg (MvPolynomial.eval ![1,0]) h0;simp[H_tan,hqx] at he;exact hqz he
  · let L:=AlgebraicClosure k;let ι:k →+* L:=algebraMap k L
    have:Fact ((13:L)≠0):=⟨fun h=>(Fact.out:(13:k)≠0) (ι.injective (by rw[map_ofNat,h,map_zero]))⟩
    have hqxL:ι qx≠0:=(map_ne_zero_iff ι ι.injective).mpr hqx;have hline_ne:linFormV1 (ι qx) (ι qy) (ι qz)≠0:=lin_ne_zero_of_coords (Or.inl hqxL)
    have hQ_all:∀ t:L,qfPoly (-t*ι qz+ι qy) (-ι qx) (t*ι qx)=0:=fun t=>by
      have he:=congrArg (MvPolynomial.eval₂ ι ![t,1]) h0;rw[show MvPolynomial.eval₂ ι ![t,1] (H_tan (C qx) (C qy) (C qz) (X 0) (X 1))=H_tan (ι qx) (ι qy) (ι qz) t 1 by simp[H_tan],MvPolynomial.eval₂_zero] at he
      have hq:=qx_mul_H_tan (ι qx) (ι qy) (ι qz) t 1;rw[he,mul_zero,one_mul,show (-1:L)*ι qx=-ι qx by ring] at hq;exact hq.symm
    let hpt:L->QfPoint L:=fun t=>mkPt (-t*ι qz+ι qy) (-ι qx) (t*ι qx) (Or.inr (Or.inl (neg_ne_zero.mpr hqxL))) (hQ_all t)
    have hpt_inj:Function.Injective hpt:=fun t1 t2 heq=>by
      rcases mkPt_eq_iff.mp heq with ⟨c,_,_,hy,hz⟩
      rw[mul_right_cancel₀ (neg_ne_zero.mpr hqxL) (by linear_combination -hy:c*(-ι qx)=1*(-ι qx)),one_mul] at hz;exact mul_right_cancel₀ hqxL hz
    have hsub:(fun t:L=>ptPlace (hpt t)) '' Set.univ⊆↑(divHom 1 (linFormV1 (ι qx) (ι qy) (ι qz)) hline_ne).support:=by
      rintro _ ⟨t,_,rfl⟩;exact ptPlace_mem_support_divHom_of_evalV_zero hline_ne (hne:=Or.inr (Or.inl (neg_ne_zero.mpr hqxL))) (hQ:=hQ_all t)
        (by rw[evalV_linFormV1 _ _ _ _ _ _ (hQ_all t)];ring)
    exact Set.infinite_univ (Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) ((ptPlace_injective L).comp hpt_inj).injOn)
lemma qfPoly_tanLine_expand {A:Type*} [CommRing A] {x y z:A} (hQ:qfPoly x y z=0) (s t:A) :
  let qy:=qfDy x y z;let qz:=qfDz x y z;let c13:=qy^3*x-3*qy^3*y+4*qy^3*z-2*qy^2*qz*x-2*qy^2*qz*y+9*qy^2*qz*z+2*qy*qz^2*z-qz^3*x;let c04:=qy^4+3*qy^3*qz+qy^2*qz^2
  qfPoly (s*x) (s*y-t*qz) (s*z+t*qy)=t^2*(-(x^2*Hess_prim x y z)*s^2+c13*s*t+c04*t^2):=by
  have hcurv:=curvX_half_eq x y z;rw[hQ,mul_zero,add_zero] at hcurv;simp only[qfPoly,qfDy,qfDz,qfDyyHalf,qfDyz,qfDzzHalf] at hQ hcurv ⊢;linear_combination s^4*hQ+s^2*t^2*hcurv
lemma x_ne_zero_of_notKnownRatPt {x y z:ℚ} (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0) (hNK:NotKnownRatPt (mkPt x y z hne hQ)):x≠0:=by
  obtain ⟨hz,_,_,_,_,_,_,_,_⟩:=nine_factors_ne_zero hne hQ hNK;intro hx0;rw[hx0] at hQ;set ya:=y/z
  have hquad:(1:ℚ)+(-3)*ya+1*ya^2=0:=by
    have h2:=qfPoly_homog z⁻¹ 0 y z;rw[hQ,mul_zero,mul_zero,inv_mul_cancel₀ hz,←div_eq_inv_mul] at h2;unfold qfPoly at h2;linear_combination h2
  exact rat_root_mod_p (d:=2) 3 ![1,-3,1]
    (by decide:∀ a b:ZMod 3,(a≠0\/b≠0)->∑ i:Fin 3,((![1,-3,1]:Fin 3->ℤ) i:ZMod 3)*a^i.val*b^(2-i.val)≠0)
    ya (by simp only[Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Matrix.cons_val_zero,pow_zero];push_cast;linear_combination hquad)
lemma divHom_L0_P0_eq1 {F:Type*} [Field F] [Fact ((13:F)≠0)] (hF:mapV 1 (Int.castRingHom F) (linFormV1 0 1 3)≠0) :
  divHom 1 (mapV 1 (Int.castRingHom F) (linFormV1 0 1 3)) hF (Place.inf .P0)=1:=by
  obtain ⟨ht1,hz0,hzd⟩:=p0_z_approx F;have h1z:HasOrdGe (Place.inf .P0) ((1:QfFuncField F)-ipEval [1] (affYK F/affXK F)) 7:=by rw[show (1:QfFuncField F)-ipEval [1] _=0 by simp[ipEval]];exact HasOrdGe.zero _ 7
  have htz:HasOrdGe (Place.inf .P0) ((affYK F/affXK F)-ipEval [0,1] (affYK F/affXK F)) 7:=by rw[show (affYK F/affXK F)-ipEval [0,1] _=0 by simp[ipEval]];exact HasOrdGe.zero _ 7
  have happ:=evalV1Ip_approx ht1 0 1 3 (qfPoly_chartX F) (HasOrdGe.one _) (ht1.mono (by omega)) hz0 h1z htz hzd
  have hL:(evalV1Ip 7 0 1 3 [1] [0,1] p0Z7L).getD 0 0=0/\(evalV1Ip 7 0 1 3 [1] [0,1] p0Z7L).getD 1 0=1:=by decide
  exact (divHom_P0_of_approx hF happ (k:=1) (by decide) (fun j hj=>by have h0:j=0:=(by omega);subst h0;rw[hL.1,Int.cast_zero])).2 (by rw[hL.2,Int.cast_one];exact one_ne_zero)
lemma pairS_sub_D0_alt (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)]
  {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [Fact ((13:ResidueField R)≠0)]
  (_hq_mem:(q:R)∈maximalIdeal R) {P:QfPoint ℚ} (hNK:NotKnownRatPt P) (p:PrimPt R (mapPt (Rat.castHom K) P))
  (hsplitL1:∀ v∈(mapDiv (Rat.castHom K) (divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ))).support,∃ Q:QfPoint K,ptPlace Q=v)
  (hsplitL0:∀ v∈(mapDiv (Rat.castHom K) (divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ))).support,∃ Q:QfPoint K,ptPlace Q=v) :
  pairS R (mapPt (Rat.castHom K) P) (mapDiv (Rat.castHom K) D0_alt)-pairS R (P0_pt K) (mapDiv (Rat.castHom K) D0_alt) =
    valK R (algebraMap R K (lineL1 p.x p.y p.z))-valK R (algebraMap R K (lineL0 p.x p.y p.z))+ptInterS R (mapPt (Rat.castHom K) P) (P0_pt K):=by
  let ιK:=Rat.castHom K;let ψ:=residue R;let k:=ResidueField R;let iR:=algebraMap R K;have hL1R:mapV 1 iR (linFormV1 (1:R) 1 1)=mapV 1 ιK (L1_V1 ℚ):=by simp[L1_V1,mapV_linFormV1]
  have hL0R:mapV 1 iR (linFormV1 (0:R) 1 3)=mapV 1 ιK (L0_V1 ℚ):=by simp[L0_V1,mapV_linFormV1,map_ofNat]
  have hL1_bar:mapV 1 ψ (linFormV1 (1:R) 1 1)≠0:=by rw[mapV_linFormV1];simp only[map_one];exact linFormV1_111_ne_zero
  have hL0_bar:mapV 1 ψ (linFormV1 (0:R) 1 3)≠0:=by rw[mapV_linFormV1,map_one];exact lin_ne_zero_of_coords (Or.inr (Or.inl one_ne_zero))
  have hL1K:mapV 1 iR (linFormV1 (1:R) 1 1)≠0:=by rw[mapV_linFormV1];simp only[map_one];exact linFormV1_111_ne_zero
  have hL0K:mapV 1 iR (linFormV1 (0:R) 1 3)≠0:=by rw[mapV_linFormV1,map_one];exact lin_ne_zero_of_coords (Or.inr (Or.inl one_ne_zero))
  have hmL1:mapDiv ιK (divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ))=divHom 1 (mapV 1 iR (linFormV1 (1:R) 1 1)) hL1K:=by rw[mapDiv_divHom];exact dHc _ hL1K hL1R.symm
  have hmL0:mapDiv ιK (divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ))=divHom 1 (mapV 1 iR (linFormV1 (0:R) 1 3)) hL0K:=by rw[mapDiv_divHom];exact dHc _ hL0K hL0R.symm
  have hLp_ne:lineL1 p.x p.y p.z≠0/\lineL0 p.x p.y p.z≠0:=by
    rcases Quotient.exists_rep P with ⟨t,rfl⟩;obtain ⟨_,_,_,hL1,_,hL0,_,_,_⟩:=nine_factors_ne_zero t.hne t.hQ hNK
    rcases mkPt_eq_iff.mp p.hmk with ⟨c,_,hx,hy,hz⟩
    refine ⟨fun h0=>hL1 (ιK.injective (by have hs:lineL1 (c*iR p.x) (c*iR p.y) (c*iR p.z)=c*iR (lineL1 p.x p.y p.z):=(by simp[lineL1];ring);rw[←hx,←hy,←hz,h0,map_zero,mul_zero] at hs;simpa[lineL1] using hs)),fun h0=>hL0 (ιK.injective (by have hs:lineL0 (c*iR p.x) (c*iR p.y) (c*iR p.z)=c*iR (lineL0 p.x p.y p.z):=(by simp[lineL0,map_ofNat];ring);rw[←hx,←hy,←hz,h0,map_zero,mul_zero] at hs;simpa[lineL0] using hs))⟩
  have hL1p_ev:evalV 1 (linFormV1 (1:R) 1 1) p.x p.y p.z=lineL1 p.x p.y p.z:=by rw[evalV_linFormV1 _ _ _ _ _ _ p.hQ];simp only[lineL1];ring
  have hL0p_ev:evalV 1 (linFormV1 (0:R) 1 3) p.x p.y p.z=lineL0 p.x p.y p.z:=by rw[evalV_linFormV1 _ _ _ _ _ _ p.hQ];simp only[lineL0];ring
  have hP_L1:valK R (iR (lineL1 p.x p.y p.z))=pairS R (mapPt ιK P) (mapDiv ιK (divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ))):=by
    rw[hmL1,←hL1p_ev];exact valK_evalV_eq_pairS hL1_bar hL1K (hmL1▸hsplitL1) p (hL1p_ev.symm▸hLp_ne.1)
  have hP_L0:valK R (iR (lineL0 p.x p.y p.z))=pairS R (mapPt ιK P) (mapDiv ιK (divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ))):=by
    rw[hmL0,←hL0p_ev];exact valK_evalV_eq_pairS hL0_bar hL0K (hmL0▸hsplitL0) p (hL0p_ev.symm▸hLp_ne.2)
  let p0:PrimPt R (P0_pt K):=⟨1,0,0,by unfold qfPoly;ring,Or.inl isUnit_one,by simp[P0_pt]⟩
  have hL1_p0:evalV 1 (linFormV1 (1:R) 1 1) p0.x p0.y p0.z=1:=by rw[evalV_linFormV1 _ _ _ _ _ _ p0.hQ];simp[p0]
  have hP0_L1:pairS R (P0_pt K) (mapDiv ιK (divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ)))=0:=by
    rw[hmL1,←valK_evalV_eq_pairS hL1_bar hL1K (hmL1▸hsplitL1) p0 (by rw[hL1_p0];exact one_ne_zero),hL1_p0,map_one,valK_one]
  let R30:Stage2.Div ℚ:=divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ)-single (ptPlace (P0_pt ℚ)) 1
  have hR30_nn:0<= R30:=fun v=>by
    simp only[R30,Finsupp.sub_apply,Finsupp.zero_apply];by_cases hv:v=ptPlace (P0_pt ℚ)
    · subst hv;rw[single_eq_same,ptPlace_P0]
      have hQ:mapV 1 (Int.castRingHom ℚ) (linFormV1 0 1 3)=L0_V1 ℚ:=by simp[L0_V1,mapV_linFormV1]
      rw[←dHc (hQ.symm▸L0_V1_ne_zero ℚ) (L0_V1_ne_zero ℚ) hQ,divHom_L0_P0_eq1 (F:=ℚ) (hQ.symm▸L0_V1_ne_zero ℚ)];omega
    · rw[single_eq_of_ne hv,sub_zero];exact divHom_nonneg 1 _ _ v
  have hP0_R30:pairS R (P0_pt K) (mapDiv ιK R30)=0:=by
    refine pairS_eq_zero_of_disj_specDiv R (mapDiv_nonneg ιK hR30_nn) (fun v hv=>hsplitL0 v ?_) ?_
    · have hle:mapDiv ιK R30<= mapDiv ιK (divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ)):=sub_nonneg.mp (by
        rw[←map_sub,show divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ)-R30=single (ptPlace (P0_pt ℚ)) 1 from sub_sub_cancel _ _];exact mapDiv_nonneg ιK (single_nonneg.mpr (by norm_num:(0:ℤ)<= 1)))
      have h1:=div_nonneg_apply (mapDiv_nonneg ιK hR30_nn) v;have h2:=mem_support_iff.mp hv;have h3:=hle v;exact mem_support_iff.mpr (ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne h1 (Ne.symm h2)) h3))
    · have hsp0:specPt R ψ (P0_pt K)=P0_pt k:=by rw[p0.specPt_eq];exact mkPt_eq_iff.mpr ⟨1,one_ne_zero,by simp[p0],by simp[p0],by simp[p0]⟩
      rw[hsp0,ptPlace_P0,notMem_support_iff]
      have hsp_eq:specDiv R ψ (mapDiv ιK R30)=divHom 1 (mapV 1 ψ (linFormV1 (0:R) 1 3)) hL0_bar-single (Place.inf .P0) 1:=by
        dsimp only[R30];rw[map_sub,map_sub,hmL0,mapDiv_ptPlace,mapPt_P0,specDiv_divHom_primitive (R:=R) ψ _ hL0_bar,specDiv_ptPlace (R:=R) ψ (P0_pt K),hsp0,ptPlace_P0]
      rw[hsp_eq,Finsupp.sub_apply,single_eq_same];have hkeq:mapV 1 (Int.castRingHom k) (linFormV1 0 1 3)=mapV 1 ψ (linFormV1 (0:R) 1 3):=by simp[mapV_linFormV1,map_ofNat]
      rw[←dHc (hkeq.symm▸hL0_bar) hL0_bar hkeq,divHom_L0_P0_eq1 (F:=k) (hkeq.symm▸hL0_bar),sub_self]
  have hD0_eq:mapDiv ιK D0_alt=mapDiv ιK (divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ))-mapDiv ιK R30:=by dsimp only[D0_alt,R30];rw[map_sub]
  have hP_R30:pairS R (mapPt ιK P) (mapDiv ιK R30)=valK R (iR (lineL0 p.x p.y p.z))-ptInterS R (mapPt ιK P) (P0_pt K):=by
    dsimp only[R30];rw[map_sub,pairS_sub,←hP_L0,mapDiv_ptPlace,mapPt_P0,pairS_single,one_mul]
  rw[hD0_eq,pairS_sub,pairS_sub,hP0_L1,hP0_R30,sub_zero,sub_zero,←hP_L1,hP_R30];ring
lemma tanLine_double_root_ord2 {L:Type*} [Field L] [CharZero L] [Fact ((13:L)≠0)] {x y z r1:L} (hQ:qfPoly x y z=0)
  (hx0:x≠0) (hqx0:qfDx x y z≠0) (hLL_ne:linFormV1 (qfDx x y z) (qfDy x y z) (qfDz x y z)≠0)
  (hmk1:r1*x≠0\/r1*y-qfDz x y z≠0\/r1*z+qfDy x y z≠0) (hQ1:qfPoly (r1*x) (r1*y-qfDz x y z) (r1*z+qfDy x y z)=0)
  (hpoly:∀ t:L,qfPoly (r1*x+t*x) (r1*y-qfDz x y z+t*y) (r1*z+qfDy x y z+t*z)=-(x^2*Hess_prim x y z)*t^2) :
  (2:ℤ)<= divHom 1 (linFormV1 (qfDx x y z) (qfDy x y z) (qfDz x y z)) hLL_ne (ptPlace (mkPt (r1*x) (r1*y-qfDz x y z) (r1*z+qfDy x y z) hmk1 hQ1)):=by
  let qx:=qfDx x y z;let qy:=qfDy x y z;let qz:=qfDz x y z;set x1:=r1*x;set y1:=r1*y-qz;set z1:=r1*z+qy;have heulL:x*qx+y*qy+z*qz=0:=by have:=euler_qfPoly x y z;rwa[hQ,mul_zero] at this
  have hderiv:x*qfDx x1 y1 z1+y*qfDy x1 y1 z1+z*qfDz x1 y1 z1=0:=by
    have hlin:(8*(qfPoly (x1+1*x) (y1+1*y) (z1+1*z)-qfPoly (x1+(-1)*x) (y1+(-1)*y) (z1+(-1)*z))-(qfPoly (x1+2*x) (y1+2*y) (z1+2*z)-qfPoly (x1+(-2)*x) (y1+(-2)*y) (z1+(-2)*z))) =
        12*(x*qfDx x1 y1 z1+y*qfDy x1 y1 z1+z*qfDz x1 y1 z1):=by simp only[qfPoly,qfDx,qfDy,qfDz];ring
    rw[hpoly 1,hpoly (-1),hpoly 2,hpoly (-2)] at hlin;exact mul_left_cancel₀ (by norm_num:(12:L)≠0) (by linear_combination -hlin)
  have heul1:x1*qfDx x1 y1 z1+y1*qfDy x1 y1 z1+z1*qfDz x1 y1 z1=0:=by have:=euler_qfPoly x1 y1 z1;rwa[hQ1,mul_zero] at this
  have hgrad1:=Stage2.qf_smooth_away_13_grad_ne_zero (Fact.out:(13:L)≠0) hmk1 hQ1;have hsub:-qz*qfDy x1 y1 z1+qy*qfDz x1 y1 z1=0:=by linear_combination heul1-r1*hderiv
  have hL1_ne:linFormV1 (qfDx x1 y1 z1) (qfDy x1 y1 z1) (qfDz x1 y1 z1)≠0:=lin_ne_zero_of_coords hgrad1
  obtain ⟨c,hc,hcx,hcy,hcz⟩:=exists_scale_of_cross_zero (x2:=qx) (y2:=qy) (z2:=qz) hgrad1 (Or.inl hqx0)
    (by linear_combination -hsub)
    (by linear_combination -(mul_left_cancel₀ hx0 (by linear_combination qz*hderiv-qfDz x1 y1 z1*heulL+y*hsub:x*(qz*qfDx x1 y1 z1)=x*(qx*qfDz x1 y1 z1))))
    (by linear_combination -(mul_left_cancel₀ hx0 (by linear_combination qfDy x1 y1 z1*heulL-qy*hderiv+z*hsub:x*(qx*qfDy x1 y1 z1)=x*(qy*qfDx x1 y1 z1))))
  have hL_eq:divHom 1 (linFormV1 qx qy qz) hLL_ne=divHom 1 (tanLineV1 (mkPt x1 y1 z1 hmk1 hQ1)) (tanLineV1_ne_zero _):=by
    rw[divHom_tanLineV1_eq _ _ hL1_ne];exact ((dHc hL1_ne (smul_ne_zero hc hLL_ne) (by rw[smul_linFormV1,hcx,hcy,hcz])).trans (divHom_smul 1 hc hLL_ne)).symm
  rw[hL_eq];exact tanLine_ord_ge_two _
lemma tanLine_quad_roots {L:Type*} [Field L] [IsAlgClosed L] (a b c:L) (ha:a≠0) :
  ∃ r1 r2:L,∀ s t:L,a*s^2+b*s*t+c*t^2=a*(s-r1*t)*(s-r2*t):=by
  let Qp:Polynomial L:=Polynomial.C a*Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c;have hQc2:Qp.coeff 2=a:=by simp only[Qp,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C];simp
  have hQdeg:Qp.natDegree=2:=le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn=>by
    have hn0:n≠0:=by omega
    have hn1:n≠1:=by omega
    have hn2:n≠2:=by omega
    simp only[Qp,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C,hn0,hn1.symm,hn2,ite_false,mul_zero,add_zero])
    (Polynomial.le_natDegree_of_ne_zero (by rw[hQc2];exact ha))
  have hsp:=IsAlgClosed.splits Qp;obtain ⟨r1,r2,hr⟩:=Multiset.card_eq_two.mp (by rw[Polynomial.splits_iff_card_roots.mp hsp,hQdeg])
  have hr_fac:Qp=Polynomial.C a*(Polynomial.X-Polynomial.C r1)*(Polynomial.X-Polynomial.C r2):=by
    have h1:=Polynomial.Splits.eq_prod_roots hsp;rw[Polynomial.leadingCoeff,hQdeg,hQc2,hr] at h1;simpa[mul_assoc] using h1
  refine ⟨r1,r2,fun s t=>?_⟩
  have h1:=congrArg (Polynomial.eval 1) hr_fac;have h0:=congrArg (Polynomial.eval 0) hr_fac;simp only[Qp,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_sub,one_pow,mul_one,zero_pow (by decide:2≠0),mul_zero,zero_add,add_zero] at h1 h0
  rw[show b=a*(-(r1+r2)) by linear_combination h1-h0,show c=a*(r1*r2) by linear_combination h0];ring
end GoodPrimesEval
end Stage4
end BdmtvSplitCartan13

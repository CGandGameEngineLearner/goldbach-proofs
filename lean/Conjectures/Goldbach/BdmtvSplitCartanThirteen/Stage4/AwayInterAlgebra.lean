import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayInterAlgebraCore

-- SPDX-License-Identifier: Apache-2.0

namespace BdmtvSplitCartan13
namespace Stage4
open scoped Polynomial Classical
open Stage2
open Finsupp (single single_eq_same single_eq_of_ne single_nonneg support_single_subset support_add mem_support_iff notMem_support_iff)
open IsLocalRing (residue ResidueField maximalIdeal mem_maximalIdeal residue_surjective)
open MvPolynomial (C X aeval monomial coeff_C_mul coeff_X coeff_sum coeff_map coeff_monomial eval_C eval_X eval_map eval₂_C eval₂_X aeval_C aeval_X algebraMap_eq C_ne_zero funext_iff)
private instance fact13_alg_top (F:Type*) [Field F] [CharZero F]:Fact ((13:F)≠0):=⟨by norm_num⟩
section GoodPrimesEval
private lemma divHom_eq_2P_add_2Q {L:Type*} [Field L] [Fact ((13:L)≠0)] {D:Stage2.Div L} (hnn:0<= D) (hdeg:degDiv D=4)
  {P Q:QfPoint L} (hQP:Q≠P) (h2P:(2:ℤ)<= D (ptPlace P)) (h2Q:(2:ℤ)<= D (ptPlace Q)) :
  D=(2:ℤ)•single (ptPlace P) 1+single (ptPlace Q) 1+single (ptPlace Q) 1:=by
  have hle:=add_single_le (single_le_of_val hnn h2P) (by simp only[Finsupp.smul_apply,zsmul_eq_mul,single_eq_of_ne (fun h=>hQP (ptPlace_injective L h)),mul_zero]) h2Q
  have hsm:(2:ℤ)•single (ptPlace P) (1:ℤ)+single (ptPlace Q) 1+single (ptPlace Q) 1=(2:ℤ)•single (ptPlace P) 1+(2:ℤ)•single (ptPlace Q) 1:=by
    ext u;simp only[Finsupp.add_apply,Finsupp.smul_apply,zsmul_eq_mul];ring
  exact (eq_of_le_of_degDiv_eq (hsm.symm▸hle) (by rw[hdeg];simp only[map_add,map_zsmul,degDiv_single,placeDeg_ptPlace];norm_num)).symm
private lemma divHom_eq_2P_add_Q1_Q2 {L:Type*} [Field L] [Fact ((13:L)≠0)] {D:Stage2.Div L} (hnn:0<= D) (hdeg:degDiv D=4)
  {P Q1 Q2:QfPoint L} (h1P:Q1≠P) (h2P_ne:Q2≠P) (h12:Q1≠Q2)
  (h2P:(2:ℤ)<= D (ptPlace P)) (h1:(1:ℤ)<= D (ptPlace Q1)) (h2:(1:ℤ)<= D (ptPlace Q2)) :
  D=(2:ℤ)•single (ptPlace P) 1+single (ptPlace Q1) 1+single (ptPlace Q2) 1:=by
  have h01:((2:ℤ)•single (ptPlace P) (1:ℤ)) (ptPlace Q1)=0:=by simp only[Finsupp.smul_apply,zsmul_eq_mul,single_eq_of_ne (fun h=>h1P (ptPlace_injective L h)),mul_zero]
  have h02:((2:ℤ)•single (ptPlace P) (1:ℤ)+(1:ℤ)•single (ptPlace Q1) 1:Stage2.Div L) (ptPlace Q2)=0:=by
    simp only[Finsupp.add_apply,Finsupp.smul_apply,zsmul_eq_mul,single_eq_of_ne (fun h=>h2P_ne (ptPlace_injective L h)),single_eq_of_ne (fun h=>h12 (ptPlace_injective L h).symm),mul_zero,add_zero]
  have hle:=add_single_le (add_single_le (single_le_of_val hnn h2P) h01 h1) h02 h2;rw[one_smul,one_smul] at hle;exact (eq_of_le_of_degDiv_eq hle (by rw[hdeg];simp only[map_add,map_zsmul,degDiv_single,placeDeg_ptPlace];norm_num)).symm
private lemma tanLine_divHom_roots {L:Type*} [Field L] [CharZero L] [IsAlgClosed L] [Fact ((13:L)≠0)]
  {x y z qx qy qz H c13 c04:L} (hQ:qfPoly x y z=0) (hqx:qfDx x y z=qx) (hqy:qfDy x y z=qy) (hqz:qfDz x y z=qz) (hH:Hess_prim x y z=H)
  (hx0:x≠0) (hqx0:qx≠0) (hH0:H≠0) (hLL_ne:linFormV1 qx qy qz≠0)
  (hexp:∀ s t:L,qfPoly (s*x) (s*y-t*qz) (s*z+t*qy)=t^2*(-(x^2*H)*s^2+c13*s*t+c04*t^2)) :
  ∃ (r1 r2:L) (Q1 Q2:QfPoint L),(∀ s t:L,-(x^2*H)*s^2+c13*s*t+c04*t^2=-(x^2*H)*(s-r1*t)*(s-r2*t))/\(∀ (a b c:L) (hne:a≠0\/b≠0\/c≠0) (hQa:qfPoly a b c=0),mkPt a b c hne hQa=Q1->∃ u:L,u≠0/\a=u*(r1*x)/\b=u*(r1*y-qz)/\c=u*(r1*z+qy)) ∧
    (∀ (a b c:L) (hne:a≠0\/b≠0\/c≠0) (hQa:qfPoly a b c=0),mkPt a b c hne hQa=Q2->∃ u:L,u≠0/\a=u*(r2*x)/\b=u*(r2*y-qz)/\c=u*(r2*z+qy))/\Q1≠mkPt x y z (Or.inl hx0) hQ/\Q2≠mkPt x y z (Or.inl hx0) hQ/\divHom 1 (linFormV1 qx qy qz) hLL_ne=(2:ℤ)•single (ptPlace (mkPt x y z (Or.inl hx0) hQ)) 1+single (ptPlace Q1) 1+single (ptPlace Q2) 1:=by
  let P_L:QfPoint L:=mkPt x y z (Or.inl hx0) hQ;obtain ⟨r1,r2,hQ_eval⟩:=tanLine_quad_roots (-(x^2*H)) c13 c04 (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hx0) hH0));have heulL:x*qx+y*qy+z*qz=0:=by have:=euler_qfPoly x y z;rwa[hQ,mul_zero,hqx,hqy,hqz] at this
  have hmkQ:∀ r:L,r*x≠0\/r*y-qz≠0\/r*z+qy≠0:=fun r=>by
    by_contra hall;push Not at hall;have hr0:=(mul_eq_zero.mp hall.1).resolve_right hx0
    simp only[hr0,zero_mul,zero_sub,zero_add] at hall;rw[hall.2.2,neg_eq_zero.mp hall.2.1,mul_zero,mul_zero,add_zero,add_zero] at heulL;exact mul_ne_zero hx0 hqx0 heulL
  have hQ_r:∀ r:L,r=r1\/r=r2->qfPoly (r*x) (r*y-qz) (r*z+qy)=0:=fun r hr=>by
    have h1:=hexp r 1;rw[one_mul,one_mul,hQ_eval r 1] at h1;rw[h1];rcases hr with rfl | rfl <;> ring
  have hQ1:=hQ_r r1 (Or.inl rfl);have hQ2:=hQ_r r2 (Or.inr rfl);let Q1:QfPoint L:=mkPt (r1*x) (r1*y-qz) (r1*z+qy) (hmkQ r1) hQ1;let Q2:QfPoint L:=mkPt (r2*x) (r2*y-qz) (r2*z+qy) (hmkQ r2) hQ2
  have hQ_ne_P:∀ (r:L) (hQr:qfPoly (r*x) (r*y-qz) (r*z+qy)=0),mkPt (r*x) (r*y-qz) (r*z+qy) (hmkQ r) hQr≠P_L:=fun r _ heq=>by
    rcases mkPt_eq_iff.mp heq with ⟨c,_,_,hy1,hz1⟩
    have:y*qy+z*qz=0:=by linear_combination (by rw[hy1,hz1];ring:y*(r*z+qy)-z*(r*y-qz)=0)
    exact mul_ne_zero hx0 hqx0 (by linear_combination heulL-this)
  have hLL':linFormV1 (qfDx x y z) (qfDy x y z) (qfDz x y z)≠0:=by rwa[hqx,hqy,hqz]
  have hdiv_eq':divHom 1 (linFormV1 qx qy qz) hLL_ne=divHom 1 (linFormV1 (qfDx x y z) (qfDy x y z) (qfDz x y z)) hLL':=dHc hLL_ne hLL' (by rw[hqx,hqy,hqz])
  have h2P:(2:ℤ)<= divHom 1 (linFormV1 qx qy qz) hLL_ne (ptPlace P_L):=by rw[hdiv_eq',←divHom_tanLineV1_eq (Or.inl hx0) hQ hLL'];exact tanLine_ord_ge_two P_L
  have hQ_on_L:∀ (r:L) (hQr:qfPoly (r*x) (r*y-qz) (r*z+qy)=0),(1:ℤ)<= divHom 1 (linFormV1 qx qy qz) hLL_ne (ptPlace (mkPt (r*x) (r*y-qz) (r*z+qy) (hmkQ r) hQr)):=fun r hQr=>by
    have hp:=(divHom_ptPlace_pos_iff 1 (linFormV1 qx qy qz) hLL_ne _ _ _ (hmkQ r) hQr).mpr (by rw[evalV_linFormV1 _ _ _ _ _ _ hQr];linear_combination r*heulL);omega
  have hdeg:degDiv (divHom 1 (linFormV1 qx qy qz) hLL_ne)=4:=by rw[degDiv_divHom];norm_num
  refine ⟨r1,r2,Q1,Q2,hQ_eval,fun _ _ _ _ _ h=>mkPt_eq_iff.mp h,fun _ _ _ _ _ h=>mkPt_eq_iff.mp h,hQ_ne_P r1 hQ1,hQ_ne_P r2 hQ2,?_⟩
  by_cases hr12:r1=r2
  · rw[show Q2=Q1 from mkPt_eq_iff.mpr ⟨1,one_ne_zero,by rw[hr12];ring,by rw[hr12];ring,by rw[hr12];ring⟩]
    refine divHom_eq_2P_add_2Q (divHom_nonneg 1 _ hLL_ne) hdeg (hQ_ne_P r1 hQ1) h2P ?_;have hmk1':r1*x≠0\/r1*y-qfDz x y z≠0\/r1*z+qfDy x y z≠0:=by rw[hqy,hqz];exact hmkQ r1
    have hQ1':qfPoly (r1*x) (r1*y-qfDz x y z) (r1*z+qfDy x y z)=0:=by rwa[hqy,hqz]
    rw[hdiv_eq',show Q1=mkPt (r1*x) (r1*y-qfDz x y z) (r1*z+qfDy x y z) hmk1' hQ1' from mkPt_eq_iff.mpr ⟨1,one_ne_zero,by ring,by rw[hqz];ring,by rw[hqy];ring⟩]
    exact tanLine_double_root_ord2 hQ hx0 (hqx.symm▸hqx0) hLL' hmk1' hQ1' fun t=>by
      have h1:=hexp (r1+t) 1;rw[one_mul,one_mul,hQ_eval (r1+t) 1,←hr12] at h1;rw[show qfPoly (r1*x+t*x) (r1*y-qfDz x y z+t*y) (r1*z+qfDy x y z+t*z)=qfPoly ((r1+t)*x) ((r1+t)*y-qz) ((r1+t)*z+qy) by rw[hqy,hqz];congr 1 <;> ring,h1,hH];ring
  · have hQ12:Q1≠Q2:=fun h=>by
      rcases mkPt_eq_iff.mp h with ⟨c,_,_,hy1,hz1⟩
      have h2:(r1-r2)*(y*qy+z*qz)=0:=by linear_combination (by rw[hy1,hz1];ring:(r1*y-qz)*(r2*z+qy)-(r1*z+qy)*(r2*y-qz)=0)
      rcases mul_eq_zero.mp h2 with hr | hyz;exact hr12 (sub_eq_zero.mp hr);exact mul_ne_zero hx0 hqx0 (by linear_combination heulL-hyz)
    exact divHom_eq_2P_add_Q1_Q2 (divHom_nonneg 1 _ hLL_ne) hdeg (hQ_ne_P r1 hQ1) (hQ_ne_P r2 hQ2) hQ12 h2P (hQ_on_L r1 hQ1) (hQ_on_L r2 hQ2)
private lemma map_H_tan {A B:Type*} [CommRing A] [CommRing B] (φ:A →+* B) (qx qy qz u v:A) :
  φ (H_tan qx qy qz u v)=H_tan (φ qx) (φ qy) (φ qz) (φ u) (φ v):=by simp only[H_tan,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
private abbrev aZQ:ℤ →+* ℚ:=algebraMap ℤ ℚ
private abbrev iZR (A:Type*) [Ring A]:ℤ →+* A:=Int.castRingHom A
private abbrev AlgCl (K:Type*) [Field K]:=AlgebraicClosure K
private abbrev SplitsK (K:Type*) [Field K] [CharZero K] (D:Stage2.Div ℚ):Prop :=
  ∀ v∈(mapDiv (Rat.castHom K) D).support,∃ Q:QfPoint K,ptPlace Q=v
open Finset (mem_univ sum_congr prod_congr prod_ne_zero_iff sum_eq_single prod_eq_zero mem_insert_self mem_insert_of_mem mem_insert mem_union subset_union_left subset_union_right union_subset)
private lemma pairS_sub_tanResDiv_gauss
  {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [Fact ((13:ResidueField R)≠0)]
  {PK R1 R2:QfPoint K} (p:PrimPt R PK) (q1:PrimPt R R1) (q2:PrimPt R R2)
  (hx0:p.x≠0) (hz0:p.z≠0) (hqx0:qfDx p.x p.y p.z≠0) (hH0:Hess_prim p.x p.y p.z≠0)
  (hR1_ne_PK:R1≠PK) (hR2_ne_PK:R2≠PK) (hR1_ne_P0:R1≠P0_pt K) (hR2_ne_P0:R2≠P0_pt K)
  (s1 s2 c1 c2:AlgCl K) (hc1:c1≠0) (hc2:c2≠0)
  (hs_eq:∀ s t:AlgCl K,let fR:=(algebraMap K (AlgCl K)).comp (algebraMap R K)
    qfPoly (s*fR p.x) (s*fR p.y-t*fR (qfDz p.x p.y p.z)) (s*fR p.z+t*fR (qfDy p.x p.y p.z))=t^2*(-(fR p.x^2*fR (Hess_prim p.x p.y p.z))*(s-s1*t)*(s-s2*t)))
  (h1x:(algebraMap K (AlgCl K)) (algebraMap R K q1.x)=c1*(s1*(algebraMap K (AlgCl K)) (algebraMap R K p.x)))
  (h1y:(algebraMap K (AlgCl K)) (algebraMap R K q1.y)=c1*(s1*(algebraMap K (AlgCl K)) (algebraMap R K p.y)-(algebraMap K (AlgCl K)) (algebraMap R K (qfDz p.x p.y p.z))))
  (h1z:(algebraMap K (AlgCl K)) (algebraMap R K q1.z)=c1*(s1*(algebraMap K (AlgCl K)) (algebraMap R K p.z)+(algebraMap K (AlgCl K)) (algebraMap R K (qfDy p.x p.y p.z))))
  (h2x:(algebraMap K (AlgCl K)) (algebraMap R K q2.x)=c2*(s2*(algebraMap K (AlgCl K)) (algebraMap R K p.x)))
  (h2y:(algebraMap K (AlgCl K)) (algebraMap R K q2.y)=c2*(s2*(algebraMap K (AlgCl K)) (algebraMap R K p.y)-(algebraMap K (AlgCl K)) (algebraMap R K (qfDz p.x p.y p.z))))
  (h2z:(algebraMap K (AlgCl K)) (algebraMap R K q2.z)=c2*(s2*(algebraMap K (AlgCl K)) (algebraMap R K p.z)+(algebraMap K (AlgCl K)) (algebraMap R K (qfDy p.x p.y p.z)))) :
  ptInterS R PK R1+ptInterS R PK R2-(ptInterS R (P0_pt K) R1+ptInterS R (P0_pt K) R2) =
    valK R (algebraMap R K (Hess_prim p.x p.y p.z))-valK R (algebraMap R K (qfDx p.x p.y p.z))+2*ptInterS R PK (P0_pt K):=by
  let ψ:=residue R;let k:=ResidueField R;let iR:=algebraMap R K;let L:=AlgCl K;let ιL:K →+* L:=algebraMap K L;let fR:R →+* L:=ιL.comp iR;let x:=p.x;let y:=p.y;let z:=p.z;let qx:=qfDx x y z;let qy:=qfDy x y z;let qz:=qfDz x y z;let H:=Hess_prim x y z;have hfR_ne:∀ {a:R},a≠0->fR a≠0:=fun ha=>(map_ne_zero_iff ιL ιL.injective).mpr (aM_ne ha)
  have heulL:fR x*fR qx+fR y*fR qy+fR z*fR qz=0:=by have:=congrArg fR (euler_qfPoly x y z);rw[p.hQ,mul_zero,map_zero] at this;simpa[map_add,map_mul] using this
  let μL:L:=-(fR H/(fR x^2*fR qx*c1*c2));have hμL_ne:μL≠0:=neg_ne_zero.mpr (div_ne_zero (hfR_ne hH0) (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hfR_ne hx0)) (hfR_ne hqx0)) hc1) hc2));let linY:R->R->MvPolynomial (Fin 2) K:=fun a b=>C (iR a)*X 0+C (iR b)*X 1
  let HK:MvPolynomial (Fin 2) K:=H_tan (C (iR qx)) (C (iR qy)) (C (iR qz)) (X 0) (X 1);let RHS0:MvPolynomial (Fin 2) K:=linY y z^2*linY q1.y q1.z*linY q2.y q2.z
  have hpolyL:MvPolynomial.map ιL HK=C μL*MvPolynomial.map ιL RHS0:=funext_iff.mpr fun f=>by
    rw[eval_map,map_mul,eval_C,eval_map];set u:=f 0;set v:=f 1;rw[show MvPolynomial.eval₂ ιL f HK=H_tan (fR qx) (fR qy) (fR qz) u v by simpa[HK,fR,u,v] using map_H_tan (MvPolynomial.eval₂Hom ιL f) (C (iR qx)) (C (iR qy)) (C (iR qz)) (X 0) (X 1),show MvPolynomial.eval₂ ιL f RHS0=(fR y*u+fR z*v)^2*(fR q1.y*u+fR q1.z*v)*(fR q2.y*u+fR q2.z*v) by simp[RHS0,linY,fR,u,v]]
    set s:=-u*fR qz+v*fR qy;set t:=-(u*fR y+v*fR z)
    have hQeq:qfPoly (s*fR x) (s*fR y-t*fR qz) (s*fR z+t*fR qy)=fR x^4*fR qx*H_tan (fR qx) (fR qy) (fR qz) u v:=by
      rw[show s*fR x=fR x*(-u*fR qz+v*fR qy) by ring,show s*fR y-t*fR qz=fR x*(-v*fR qx) by linear_combination v*heulL,show s*fR z+t*fR qy=fR x*(u*fR qx) by linear_combination -u*heulL,qfPoly_homog,←qx_mul_H_tan];ring
    have hexp:=hs_eq s t;dsimp only at hexp;rw[hQeq] at hexp;have hf1:fR q1.y*u+fR q1.z*v=c1*(s-s1*t):=by change ιL (iR q1.y)*u+ιL (iR q1.z)*v=_;rw[h1y,h1z];simp only[s,t,fR,iR,ιL,x,y,z,qy,qz,RingHom.comp_apply];ring
    have hf2:fR q2.y*u+fR q2.z*v=c2*(s-s2*t):=by change ιL (iR q2.y)*u+ιL (iR q2.z)*v=_;rw[h2y,h2z];simp only[s,t,fR,iR,ιL,x,y,z,qy,qz,RingHom.comp_apply];ring
    rw[hf1,hf2];apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 (hfR_ne hx0)) (hfR_ne hqx0));rw[←mul_assoc,hexp];change t^2*(-(fR x^2*fR H)*(s-s1*t)*(s-s2*t))=_;have hfx:fR x≠0:=hfR_ne hx0;have hfqx:fR qx≠0:=hfR_ne hqx0;dsimp only[μL,t];field_simp[hfx,hfqx,hc1,hc2];ring
  have hne_yz:∀ {Q:QfPoint K} (hQ:Q≠P0_pt K) (q:PrimPt R Q),q.y≠0\/q.z≠0:=fun hQ q=>by
    by_contra h0;push Not at h0;apply hQ;rw[q.hmk]
    exact mkPt_eq_iff.mpr ⟨iR q.x,(by rcases q.hneK with h | h | h;exact h;exact absurd (by simp[h0.1]) h;exact absurd (by simp[h0.2]) h),by ring,by simp[h0.1],by simp[h0.2]⟩
  have hlin_ne:∀ {a b:R},(a≠0\/b≠0)->linY a b≠0:=fun hab h0=>by
    rcases hab with ha | hb
    · exact aM_ne ha (by have:=congrArg (fun P=>P.coeff (single 0 1)) h0;simpa[linY,mv_coeff_lin2] using this)
    · exact aM_ne hb (by have:=congrArg (fun P=>P.coeff (single 1 1)) h0;simpa[linY,mv_coeff_lin2] using this)
  have hRHS0_ne:RHS0≠0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hlin_ne (Or.inr hz0))) (hlin_ne (hne_yz hR1_ne_P0 q1))) (hlin_ne (hne_yz hR2_ne_P0 q2));obtain ⟨m0,hm0⟩:∃ m0,RHS0.coeff m0≠0:=by by_contra h;push Not at h;exact hRHS0_ne (MvPolynomial.ext _ _ fun m=>h m)
  let μ:K:=HK.coeff m0/RHS0.coeff m0
  have hμ_eq:ιL μ=μL:=by
    have hcm:=congrArg (fun P=>P.coeff m0) hpolyL;rw[coeff_map,coeff_C_mul,coeff_map] at hcm
    rw[map_div₀];exact (div_eq_iff ((map_ne_zero_iff ιL ιL.injective).mpr hm0)).mpr hcm
  have hμ_ne:μ≠0:=fun h0=>hμL_ne (by rw[←hμ_eq,h0,map_zero])
  have hpolyK:HK=C μ*RHS0:=MvPolynomial.ext _ _ fun m=>ιL.injective (by
    have hcm:=congrArg (fun P=>P.coeff m) hpolyL;rw[coeff_map,coeff_C_mul,coeff_map] at hcm;rw[hcm,coeff_C_mul,map_mul,hμ_eq])
  have hgrad_prim:ψ qx≠0\/ψ qy≠0\/ψ qz≠0:=by
    simpa[qx,qy,qz,qfDx,qfDy,qfDz,map_add,map_sub,map_mul,map_pow,map_ofNat] using
      Stage2.qf_smooth_away_13_grad_ne_zero (Fact.out:(13:k)≠0) p.hred (map_qfPoly_zero ψ p.hQ)
  have hgrad_min0:minVal3 R qx qy qz=0:=(minVal3_eq_zero_iff R (Or.inl hqx0)).mpr (by
    rcases hgrad_prim with h | h | h;exact Or.inl (isUnit_of_res_ne h);exact Or.inr (Or.inl (isUnit_of_res_ne h));exact Or.inr (Or.inr (isUnit_of_res_ne h)))
  have hγ_step:∀ {R0:QfPoint K} (hR0:R0≠PK) (q0:PrimPt R R0) (s0 c0:L) (hc0:c0≠0),ιL (iR q0.x)=c0*(s0*ιL (iR p.x))->ιL (iR q0.y)=c0*(s0*ιL (iR p.y) - ιL (iR qz))->ιL (iR q0.z)=c0*(s0*ιL (iR p.z)+ιL (iR qy))->∃ γ:K,γ≠0/\ιL γ=-fR x*c0/\ptInterS R PK R0=valK R γ:=fun {R0} hR0 q0 s0 c0 hc0 h0x h0y h0z=>by
    let γ:K:=iR (p.y*q0.z-p.z*q0.y)/iR qx
    have hγL:ιL γ=-fR x*c0:=by
      have hnum:fR (p.y*q0.z-p.z*q0.y)=-fR x*c0*fR qx:=by
        simp only[map_sub,map_mul];change fR p.y*ιL (iR q0.z)-fR p.z*ιL (iR q0.y)=_;rw[h0y,h0z];dsimp only[fR,iR,x,y,z,qx,qy,qz] at heulL ⊢;linear_combination c0*heulL
      rw[show ιL γ=fR (p.y*q0.z-p.z*q0.y)/fR qx by simp[γ,fR],hnum,mul_div_cancel_right₀ _ (hfR_ne hqx0)]
    have hγ_ne:γ≠0:=fun h0=>mul_ne_zero (neg_ne_zero.mpr (hfR_ne hx0)) hc0 (by rw[←hγL,h0,map_zero])
    refine ⟨γ,hγ_ne,hγL,?_⟩;rw[ptInterS_eq_of_primPt R (Ne.symm hR0) p q0,←minValPoly_lin3 R (K:=K) (plucker_ne_zero_of_ne R (Ne.symm hR0) p q0)];have h1:iR (p.y*q0.z-p.z*q0.y)=γ*iR qx:=(div_mul_cancel₀ _ (aM_ne hqx0)).symm;have h2:iR (p.z*q0.x-p.x*q0.z)=γ*iR qy:=ιL.injective (by simp only[map_sub,map_mul,hγL];rw[h0x,h0z];simp only[fR,iR,ιL,x,y,z,qy,RingHom.comp_apply];ring)
    have h3:iR (p.x*q0.y-p.y*q0.x)=γ*iR qz:=ιL.injective (by simp only[map_sub,map_mul,hγL];rw[h0x,h0y];simp only[fR,iR,ιL,x,y,z,qz,RingHom.comp_apply];ring)
    have heq:C (iR (p.y*q0.z-p.z*q0.y))*X (0:Fin 3)+C (iR (p.z*q0.x-p.x*q0.z))*X 1+C (iR (p.x*q0.y-p.y*q0.x))*X 2 =
        C γ*(C (iR qx)*X 0+C (iR qy)*X 1+C (iR qz)*X 2):=by rw[h1,h2,h3,map_mul,map_mul,map_mul];ring
    have hq_ne:C (iR qx)*X (0:Fin 3)+C (iR qy)*X 1+C (iR qz)*X 2≠0:=fun h0=>aM_ne hqx0 (by have:=congrArg (fun P=>P.coeff (single 0 1)) h0;simpa[mv_coeff_lin3] using this)
    rw[heq,minValPoly_C_mul R hγ_ne hq_ne,minValPoly_lin3 R (K:=K) (Or.inl hqx0),hgrad_min0,add_zero]
  obtain ⟨γ1,hγ1_ne,hγ1L,hI1⟩:=hγ_step hR1_ne_PK q1 s1 c1 hc1 h1x h1y h1z;obtain ⟨γ2,hγ2_ne,hγ2L,hI2⟩:=hγ_step hR2_ne_PK q2 s2 c2 hc2 h2x h2y h2z
  have hprod_eq:μ*γ1*γ2*iR qx=-iR H:=ιL.injective (by
    simp only[map_mul,map_neg,hμ_eq,hγ1L,hγ2L];change μL*(-fR x*c1)*(-fR x*c2)*fR qx=-fR H;have hfx:fR x≠0:=hfR_ne hx0;have hfqx:fR qx≠0:=hfR_ne hqx0;dsimp only[μL];field_simp[hfx,hfqx,hc1,hc2])
  have hval_prod:valK R μ+ptInterS R PK R1+ptInterS R PK R2+valK R (iR qx)=valK R (iR H):=by
    have:=congrArg (valK R) hprod_eq;rwa[valK_mul R (mul_ne_zero (mul_ne_zero hμ_ne hγ1_ne) hγ2_ne) (aM_ne hqx0),valK_mul R (mul_ne_zero hμ_ne hγ1_ne) hγ2_ne,valK_mul R hμ_ne hγ1_ne,valK_neg,←hI1,←hI2] at this
  have hHK_min0:minValPoly R HK=0:=by
    let HR:MvPolynomial (Fin 2) R:=H_tan (C qx) (C qy) (C qz) (X 0) (X 1);rw[←(by simpa[HR,HK] using map_H_tan (MvPolynomial.map (σ:=Fin 2) iR) (C qx) (C qy) (C qz) (X 0) (X 1):MvPolynomial.map iR HR=HK)]
    refine minValPoly_map_eq_zero R HR ?_;have h1:=map_H_tan (MvPolynomial.map (σ:=Fin 2) ψ) (C qx) (C qy) (C qz) (X 0) (X 1);simp only[MvPolynomial.map_C,MvPolynomial.map_X] at h1;rw[show MvPolynomial.map ψ HR=H_tan (C (ψ qx)) (C (ψ qy)) (C (ψ qz)) (X 0) (X 1) from h1];exact H_tan_prim_over_field (k:=k) hgrad_prim
  have hmin_lin_P0:∀ {Q:QfPoint K} (hQ:Q≠P0_pt K) (q:PrimPt R Q),minValPoly R (linY q.y q.z)=ptInterS R (P0_pt K) Q:=fun hQ q=>by
    rw[minValPoly_lin2 R (K:=K) (hne_yz hQ q),ptInterS_P0_eq R hQ q];conv_rhs=>rw[minVal3_swap23,minVal3_neg3]
  have hPK_ne_P0:PK≠P0_pt K:=fun h0=>by rw[p.hmk] at h0;rcases mkPt_eq_iff.mp h0 with ⟨_,_,_,_,hz⟩;exact hz0 (by simpa using hz)
  have hmin_RHS:0=valK R μ+2*ptInterS R (P0_pt K) PK+ptInterS R (P0_pt K) R1+ptInterS R (P0_pt K) R2:=by
    have h1:=congrArg (minValPoly R) hpolyK;rw[hHK_min0,minValPoly_C_mul R hμ_ne hRHS0_ne] at h1;dsimp only[RHS0] at h1
    rw[minValPoly_mul R (mul_ne_zero (pow_ne_zero 2 (hlin_ne (Or.inr hz0))) (hlin_ne (hne_yz hR1_ne_P0 q1))) (hlin_ne (hne_yz hR2_ne_P0 q2)),minValPoly_mul R (pow_ne_zero 2 (hlin_ne (Or.inr hz0))) (hlin_ne (hne_yz hR1_ne_P0 q1)),sq,minValPoly_mul R (hlin_ne (Or.inr hz0)) (hlin_ne (Or.inr hz0)),hmin_lin_P0 hPK_ne_P0 p,hmin_lin_P0 hR1_ne_P0 q1,hmin_lin_P0 hR2_ne_P0 q2] at h1;linarith
  rw[ptInterS_symm R PK (P0_pt K)];linarith
private lemma pairS_sub_tanResDiv
  {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [Fact ((13:ResidueField R)≠0)]
  {P:QfPoint ℚ} (hNK:NotKnownRatPt P) (p:PrimPt R (mapPt (Rat.castHom K) P))
  (hsplitT:SplitsK K (tanResDiv P)) :
  ptPlace (mapPt (Rat.castHom K) P)∉(mapDiv (Rat.castHom K) (tanResDiv P)).support/\ptPlace (P0_pt K)∉(mapDiv (Rat.castHom K) (tanResDiv P)).support/\pairS R (mapPt (Rat.castHom K) P) (mapDiv (Rat.castHom K) (tanResDiv P))-pairS R (P0_pt K) (mapDiv (Rat.castHom K) (tanResDiv P)) =
    valK R (algebraMap R K (Hess_prim p.x p.y p.z))-valK R (algebraMap R K (qfDx p.x p.y p.z))+2*ptInterS R (mapPt (Rat.castHom K) P) (P0_pt K):=by
  let ιK:=Rat.castHom K;let iR:=algebraMap R K;let PK:=mapPt ιK P;obtain ⟨Qs,hQs⟩:=effDiv_eq_sum_fin_of_split (mapDiv_nonneg ιK (tanResDiv_nonneg P)) hsplitT;have hdeg2:(degDiv (mapDiv ιK (tanResDiv P))).toNat=2:=by rw[degDiv_mapDiv,degDiv_tanResDiv];rfl
  let R1:QfPoint K:=Qs ⟨0,by omega⟩;let R2:QfPoint K:=Qs ⟨1,by omega⟩
  have hT_eq:mapDiv ιK (tanResDiv P)=single (ptPlace R1) 1+single (ptPlace R2) 1:=by
    rw[hQs,(Fintype.sum_equiv (finCongr hdeg2.symm) _ _ fun _=>rfl).symm,Fin.sum_univ_two];rfl
  set x:=p.x;set y:=p.y;set z:=p.z;set qx:=qfDx x y z;set qy:=qfDy x y z;set qz:=qfDz x y z;set H:=Hess_prim x y z
  have hfac_ne:x≠0/\z≠0/\qx≠0/\H≠0:=by
    rcases Quotient.exists_rep P with ⟨t,rfl⟩;obtain ⟨hz,_,_,_,hH,_,hqx,_,_⟩:=nine_factors_ne_zero t.hne t.hQ hNK
    have hx:=x_ne_zero_of_notKnownRatPt t.hne t.hQ hNK;rcases mkPt_eq_iff.mp p.hmk with ⟨c,_,hcx,hcy,hcz⟩
    have hto:∀ {a:R},iR a≠0->a≠0:=fun ha h0=>ha (by rw[h0,map_zero])
    refine ⟨hto fun h0=>(map_ne_zero_iff ιK ιK.injective).mpr hx (by rw[hcx,h0,mul_zero]),hto fun h0=>(map_ne_zero_iff ιK ιK.injective).mpr hz (by rw[hcz,h0,mul_zero]),hto fun h0=>hqx (ιK.injective (by have hs:ιK (qfDx t.x t.y t.z)=c^3*iR qx:=(by rw[map_qfDx,hcx,hcy,hcz,qfDx_homog,←map_qfDx]);rw[hs,h0,mul_zero,map_zero])),hto fun h0=>hH (ιK.injective (by have hs:ιK (Hess_prim t.x t.y t.z)=c^6*iR H:=(by rw[map_Hess_prim,hcx,hcy,hcz,Hess_prim_homog,←map_Hess_prim]);rw[hs,h0,mul_zero,map_zero]))⟩
  obtain ⟨hx0,hz0,hqx0,hH0⟩:=hfac_ne;have hLK_ne:linFormV1 (iR qx) (iR qy) (iR qz)≠0:=lin_ne_zero_of_coords (Or.inl (aM_ne hqx0))
  have hdiv_tanK:mapDiv ιK (divHom 1 (tanLineV1 P) (tanLineV1_ne_zero P))=divHom 1 (linFormV1 (iR qx) (iR qy) (iR qz)) hLK_ne:=by
    rcases Quotient.exists_rep P with ⟨t,rfl⟩;rcases mkPt_eq_iff.mp p.hmk with ⟨c,hc,hcx,hcy,hcz⟩
    have hLℚ:linFormV1 (qfDx t.x t.y t.z) (qfDy t.x t.y t.z) (qfDz t.x t.y t.z)≠0 :=
      lin_ne_zero_of_coords (Or.inl (nine_factors_ne_zero t.hne t.hQ hNK).2.2.2.2.2.2.1)
    rw[show (⟦t⟧:QfPoint ℚ)=mkPt t.x t.y t.z t.hne t.hQ from rfl,divHom_tanLineV1_eq t.hne t.hQ hLℚ,mapDiv_divHom]
    have hsc:mapV 1 ιK (linFormV1 (qfDx t.x t.y t.z) (qfDy t.x t.y t.z) (qfDz t.x t.y t.z))=(c^3)•linFormV1 (iR qx) (iR qy) (iR qz):=by
      rw[mapV_linFormV1,show ιK (qfDx t.x t.y t.z)=c^3*iR qx by rw[map_qfDx,hcx,hcy,hcz,qfDx_homog,←map_qfDx],show ιK (qfDy t.x t.y t.z)=c^3*iR qy by rw[map_qfDy,hcx,hcy,hcz,qfDy_homog,←map_qfDy],show ιK (qfDz t.x t.y t.z)=c^3*iR qz by rw[map_qfDz,hcx,hcy,hcz,qfDz_homog,←map_qfDz],←smul_linFormV1]
    exact (dHc _ (smul_ne_zero (pow_ne_zero 3 hc) hLK_ne) hsc).trans (divHom_smul 1 (pow_ne_zero 3 hc) hLK_ne)
  let L:=AlgCl K;let ιL:K →+* L:=algebraMap K L;let fR:R →+* L:=ιL.comp iR;have hfR_ne:∀ {a:R},a≠0->fR a≠0:=fun ha=>(map_ne_zero_iff ιL ιL.injective).mpr (aM_ne ha)
  have hQL:=map_qfPoly_zero fR p.hQ;have hLL_ne:linFormV1 (fR qx) (fR qy) (fR qz)≠0:=lin_ne_zero_of_coords (Or.inl (hfR_ne hqx0));let c13:R:=qy^3*x-3*qy^3*y+4*qy^3*z-2*qy^2*qz*x-2*qy^2*qz*y+9*qy^2*qz*z+2*qy*qz^2*z-qz^3*x;let c04:R:=qy^4+3*qy^3*qz+qy^2*qz^2
  have htan_eval:∀ s t:L,qfPoly (s*fR x) (s*fR y-t*fR qz) (s*fR z+t*fR qy)=t^2*(-(fR x^2*fR H)*s^2+fR c13*s*t+fR c04*t^2):=fun s t=>by
    have hexp:=qfPoly_tanLine_expand hQL s t;dsimp only at hexp
    rwa[(map_qfDy fR x y z).symm,(map_qfDz fR x y z).symm,(map_Hess_prim fR x y z).symm,show fR qy^3*fR x-3*fR qy^3*fR y+4*fR qy^3*fR z-2*fR qy^2*fR qz*fR x-2*fR qy^2*fR qz*fR y+9*fR qy^2*fR qz*fR z+2*fR qy*fR qz^2*fR z-fR qz^3*fR x=fR c13 by simp only[c13,map_add,map_sub,map_mul,map_pow,map_ofNat],
      show fR qy^4+3*fR qy^3*fR qz+fR qy^2*fR qz^2=fR c04 by simp only[c04,map_add,map_mul,map_pow,map_ofNat]] at hexp
  obtain ⟨r1,r2,Q1,Q2,hQ_eval,hQ1_sc,hQ2_sc,hQ1_ne',hQ2_ne',hdivL_fac'⟩ :=
    tanLine_divHom_roots hQL (map_qfDx fR x y z).symm (map_qfDy fR x y z).symm (map_qfDz fR x y z).symm (map_Hess_prim fR x y z).symm
      (hfR_ne hx0) (hfR_ne hqx0) (hfR_ne hH0) hLL_ne htan_eval
  have hpL:mapPt ιL PK=mkPt (fR x) (fR y) (fR z) (Or.inl (hfR_ne hx0)) hQL:=(congrArg (mapPt ιL) p.hmk).trans rfl
  have hT_add2:mapDiv ιK (tanResDiv P)+(2:ℤ)•single (ptPlace PK) 1=divHom 1 (linFormV1 (iR qx) (iR qy) (iR qz)) hLK_ne:=by
    rw[tanResDiv,map_sub,map_zsmul,mapDiv_ptPlace,hdiv_tanK];exact sub_add_cancel _ _
  have hsum_eq:single (ptPlace (mapPt ιL R1)) (1:ℤ)+single (ptPlace (mapPt ιL R2)) 1=single (ptPlace Q1) 1+single (ptPlace Q2) 1:=by
    have h2:=congrArg (mapDiv ιL) hT_add2;rw[hT_eq,map_add,map_add,map_zsmul,mapDiv_ptPlace,mapDiv_ptPlace,mapDiv_ptPlace,mapDiv_divHom,dHc _ hLL_ne (by simp[mapV_linFormV1,fR]),hdivL_fac',←hpL] at h2
    exact add_right_cancel (by rw[h2,add_assoc,add_comm ((2:ℤ)•_)])
  have hR_pair:(mapPt ιL R1=Q1/\mapPt ιL R2=Q2)\/(mapPt ιL R1=Q2/\mapPt ιL R2=Q1):=by
    have hsing_eq:∀ {A B:QfPoint L},single (ptPlace A) (1:ℤ)=single (ptPlace B) 1->A=B:=fun {A B} h=>by
      have hv:=congrArg (fun f:Stage2.Div L=>f (ptPlace A)) h;simp only[single_eq_same] at hv
      by_contra hne;rw[single_eq_of_ne (fun e=>hne (ptPlace_injective L e))] at hv;omega
    by_cases h1:mapPt ιL R1=Q1
    · exact Or.inl ⟨h1,hsing_eq (add_left_cancel (by rwa[h1] at hsum_eq))⟩
    · have h12:mapPt ιL R1=Q2:=by
        have hv:=congrArg (fun f:Stage2.Div L=>f (ptPlace (mapPt ιL R1))) hsum_eq
        simp only[Finsupp.add_apply,single_eq_same] at hv
        by_contra h2;rw[single_eq_of_ne (fun e=>h1 (ptPlace_injective L e)),single_eq_of_ne (fun e=>h2 (ptPlace_injective L e))] at hv
        have:(0:ℤ)<= single (ptPlace (mapPt ιL R2)) (1:ℤ) (ptPlace (mapPt ιL R1)):=single_nonneg.mpr (by norm_num) _;omega
      exact Or.inr ⟨h12,hsing_eq (add_left_cancel (by rw[h12,add_comm (single (ptPlace Q1) 1)] at hsum_eq;exact hsum_eq))⟩
  have hR1_ne_PK:R1≠PK:=fun h=>by rcases hR_pair with ⟨h1,_⟩ | ⟨h1,_⟩;exact (hpL▸hQ1_ne') (h1.symm.trans (congrArg (mapPt ιL) h));exact (hpL▸hQ2_ne') (h1.symm.trans (congrArg (mapPt ιL) h))
  have hR2_ne_PK:R2≠PK:=fun h=>by rcases hR_pair with ⟨_,h2⟩ | ⟨_,h2⟩;exact (hpL▸hQ2_ne') (h2.symm.trans (congrArg (mapPt ιL) h));exact (hpL▸hQ1_ne') (h2.symm.trans (congrArg (mapPt ιL) h))
  have hR_ne_P0:∀ R0:QfPoint K,R0=R1\/R0=R2->R0≠P0_pt K:=fun R0 hR0 h0=>by
    have hpos:(0:ℤ)< divHom 1 (linFormV1 (iR qx) (iR qy) (iR qz)) hLK_ne (ptPlace (P0_pt K)):=by
      rw[←hT_add2,hT_eq,Finsupp.add_apply,Finsupp.add_apply];have hnn1:(0:ℤ)<= single (ptPlace R1) (1:ℤ) (ptPlace (P0_pt K)):=single_nonneg.mpr (by norm_num) _
      have hnn2:(0:ℤ)<= single (ptPlace R2) (1:ℤ) (ptPlace (P0_pt K)):=single_nonneg.mpr (by norm_num) _
      have hnn3:(0:ℤ)<= ((2:ℤ)•single (ptPlace PK) (1:ℤ)) (ptPlace (P0_pt K)):=by simp only[Finsupp.smul_apply,zsmul_eq_mul];exact mul_nonneg (by norm_num) (single_nonneg.mpr (by norm_num) _)
      rcases hR0 with rfl | rfl <;> rw[h0] at*<;> simp only[single_eq_same] at*<;> omega
    have h0':=(divHom_ptPlace_pos_iff 1 _ hLK_ne 1 0 0 (Or.inl one_ne_zero) (by unfold qfPoly;ring)).mp hpos
    rw[evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly;ring)] at h0';exact aM_ne hqx0 (by linear_combination h0')
  have hR1_ne_P0:=hR_ne_P0 R1 (Or.inl rfl);have hR2_ne_P0:=hR_ne_P0 R2 (Or.inr rfl);refine ⟨by rw[hT_eq,notMem_support_iff,Finsupp.add_apply,single_eq_of_ne (fun h=>hR1_ne_PK (ptPlace_injective K h).symm),single_eq_of_ne (fun h=>hR2_ne_PK (ptPlace_injective K h).symm),add_zero],by rw[hT_eq,notMem_support_iff,Finsupp.add_apply,single_eq_of_ne (fun h=>hR1_ne_P0 (ptPlace_injective K h).symm),single_eq_of_ne (fun h=>hR2_ne_P0 (ptPlace_injective K h).symm),add_zero],?_⟩
  obtain ⟨q1⟩:=exists_primPt R R1;obtain ⟨q2⟩:=exists_primPt R R2
  obtain ⟨s1,s2,hs_eq,⟨c1,hc1,h1x,h1y,h1z⟩,⟨c2,hc2,h2x,h2y,h2z⟩⟩:∃ (s1 s2:L),(∀ s t:L,qfPoly (s*fR x) (s*fR y-t*fR qz) (s*fR z+t*fR qy)=t^2*(-(fR x^2*fR H)*(s-s1*t)*(s-s2*t)))/\(∃ c1:L,c1≠0/\fR q1.x=c1*(s1*fR x)/\fR q1.y=c1*(s1*fR y-fR qz)/\fR q1.z=c1*(s1*fR z+fR qy))/\(∃ c2:L,c2≠0/\fR q2.x=c2*(s2*fR x)/\fR q2.y=c2*(s2*fR y-fR qz)/\fR q2.z=c2*(s2*fR z+fR qy)):=by
    rcases hR_pair with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw[q1.hmk] at h1;rw[q2.hmk] at h2;exact ⟨r1,r2,fun s t=>by rw[htan_eval,hQ_eval],hQ1_sc _ _ _ _ _ h1,hQ2_sc _ _ _ _ _ h2⟩
    · rw[q1.hmk] at h1;rw[q2.hmk] at h2;exact ⟨r2,r1,fun s t=>by rw[htan_eval,hQ_eval];ring,hQ2_sc _ _ _ _ _ h1,hQ1_sc _ _ _ _ _ h2⟩
  rw[hT_eq,pairS_add,pairS_add,pairS_single,pairS_single,pairS_single,pairS_single,one_mul,one_mul,one_mul,one_mul];exact pairS_sub_tanResDiv_gauss p q1 q2 hx0 hz0 hqx0 hH0 hR1_ne_PK hR2_ne_PK hR1_ne_P0 hR2_ne_P0 s1 s2 c1 c2 hc1 hc2 hs_eq h1x h1y h1z h2x h2y h2z
private lemma specPt_mapPt_redZMod (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)]
  {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [Fact ((13:ResidueField R)≠0)]
  (ιk:ZMod q →+* ResidueField R) (hcomm:(residue R).comp (iZR R)=ιk.comp (iZR (ZMod q))) (Q:QfPoint ℚ) :
  specPt R (residue R) (mapPt (Rat.castHom K) Q)=mapPt ιk (redPt_ZMod q Q):=by
  have h1:=specDiv_mapDiv_eq_mapDiv_redDiv_ZMod q (R:=R) (K:=K) (residue R) ιk hcomm (single (ptPlace Q) 1);rw[mapDiv_ptPlace,specDiv_ptPlace (R:=R) (residue R) (mapPt (Rat.castHom K) Q),show redDiv_ZMod q (single (ptPlace Q) 1)=single (ptPlace (redPt_ZMod q Q)) 1 from specDiv_ptPlace (R:=ℤ) _ Q,mapDiv_ptPlace] at h1;have hv:=congrArg (fun D:Stage2.Div (ResidueField R)=>D (ptPlace (specPt R (residue R) (mapPt (Rat.castHom K) Q)))) h1
  simp only[single_eq_same] at hv;by_contra hne;rw[single_eq_of_ne (fun h=>hne (ptPlace_injective _ h))] at hv;omega
private lemma mapV_int_bar_ne (q:ℕ) [Fact q.Prime] {R:Type} [CommRing R] [IsLocalRing R] (ιk:ZMod q →+* ResidueField R)
  (hcomm:(residue R).comp (iZR R)=ιk.comp (iZR (ZMod q))) {d:ℕ} {F:V d ℤ}
  (hFq:mapV d (iZR (ZMod q)) F≠0):mapV d (residue R) (mapV d (iZR R) F)≠0:=fun h0=>hFq (by
  ext m;apply ιk.injective;have hm:=congrFun h0 m;simp only[mapV,Pi.zero_apply,map_zero] at hm ⊢;rwa[←RingHom.comp_apply,hcomm] at hm)
private lemma minVal_evalV_family (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)]
  {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [Fact ((13:ResidueField R)≠0)]
  (hq_mem:(q:R)∈maximalIdeal R) {P:QfPoint ℚ} (p:PrimPt R (mapPt (Rat.castHom K) P))
  {d:ℕ} {ι σ:Type*} [Fintype ι] [DecidableEq ι] (Ffam:ι->V d ℤ) (fix:Stage2.Div ℚ) (hfix_nn:0<= fix) (hnotP:ptPlace P∉fix.support)
  (hfix_le:∀ i (hQ:mapV d aZQ (Ffam i)≠0),fix<= divHom d (mapV d aZQ (Ffam i)) hQ) (c:ι->ℤ)
  (hFq:mapV d (iZR (ZMod q)) (∑ i:ι,c i•Ffam i)≠0) (hFQ:mapV d aZQ (∑ i:ι,c i•Ffam i)≠0)
  (hfix_F:fix<= divHom d (mapV d aZQ (∑ i:ι,c i•Ffam i)) hFQ)
  (hnot_res:ptPlace (redPt_ZMod q P)∉(redDiv_ZMod q (divHom d (mapV d aZQ (∑ i:ι,c i•Ffam i)) hFQ-fix)).support)
  (hsplit_all:∀ i (hQ:mapV d aZQ (Ffam i)≠0),SplitsK K (divHom d (mapV d aZQ (Ffam i)) hQ))
  (hsplit_F:SplitsK K (divHom d (mapV d aZQ (∑ i:ι,c i•Ffam i)) hFQ))
  (e:ι->(σ →₀ ℕ)) (he:Function.Injective e) :
  (∃ i:ι,evalV d (mapV d (iZR R) (Ffam i)) p.x p.y p.z≠0)/\minValPoly R (∑ i:ι,monomial (e i) (algebraMap R K (evalV d (mapV d (iZR R) (Ffam i)) p.x p.y p.z)))=pairS R (mapPt (Rat.castHom K) P) (mapDiv (Rat.castHom K) fix):=by
  let ιK:=Rat.castHom K;let ψ:=residue R;let k:=ResidueField R;let iR:=algebraMap R K;let PK:=mapPt ιK P;have hqk0:(q:k)=0:=by have h0:ψ (q:R)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hq_mem;rwa[map_natCast] at h0
  have:CharP k q:=(CharP.charP_iff_prime_eq_zero Fact.out).mpr hqk0;let ιk:ZMod q →+* k:=ZMod.castHom (dvd_refl q) k;have hcomm:ψ.comp (iZR R)=ιk.comp (iZR (ZMod q)):=by ext n;simp[ιk]
  set F:V d ℤ:=∑ i:ι,c i•Ffam i;have hF_bar:=mapV_int_bar_ne q ιk hcomm hFq;have hFR_K:mapV d iR (mapV d (iZR R) F)=mapV d ιK (mapV d aZQ F):=by ext m;simp[mapV,iR,ιK]
  have hFK:mapV d iR (mapV d (iZR R) F)≠0:=by rw[hFR_K];exact fun h0=>hFQ (by ext m;exact ιK.injective ((congrFun h0 m).trans (map_zero _).symm))
  have hdivF_K:divHom d (mapV d iR (mapV d (iZR R) F)) hFK=mapDiv ιK (divHom d (mapV d aZQ F) hFQ):=by rw[mapDiv_divHom];exact dHc hFK _ hFR_K
  have hFp_ne:evalV d (mapV d (iZR R) F) p.x p.y p.z≠0:=fun h0=>by
    have hposK:0< divHom d (mapV d iR (mapV d (iZR R) F)) hFK (ptPlace PK):=by
      dsimp only[PK];rw[p.hmk];exact (divHom_ptPlace_pos_iff d _ hFK _ _ _ p.hneK _).mpr (by rw[←evalV_mapV,h0,map_zero])
    rw[hdivF_K,mapDiv_ptPlace_apply_self] at hposK
    have hle1:single (ptPlace P) (1:ℤ)<= divHom d (mapV d aZQ F) hFQ-fix:=fun v=>by
      by_cases hv:v=ptPlace P;subst hv;simp only[single_eq_same,Finsupp.sub_apply,notMem_support_iff.mp hnotP,sub_zero];omega
      rw[single_eq_of_ne hv];exact div_nonneg_apply (sub_nonneg.mpr hfix_F) v
    have hred1:=redDiv_ZMod_mono q hle1;rw[show redDiv_ZMod q (single (ptPlace P) 1)=single (ptPlace (redPt_ZMod q P)) 1 from specDiv_ptPlace (R:=ℤ) _ P] at hred1;have hmem:=hred1 (ptPlace (redPt_ZMod q P));rw[single_eq_same] at hmem;exact hnot_res (mem_support_iff.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one hmem)))
  have hsum_Fp:evalV d (mapV d (iZR R) F) p.x p.y p.z=∑ i:ι,(c i:R)*evalV d (mapV d (iZR R) (Ffam i)) p.x p.y p.z:=by
    have hF_m:∀ m:ReducedMon d,(iZR R) (F m)=∑ i:ι,(c i:R)*(iZR R) (Ffam i m):=fun m=>by
      simp only[F,Finset.sum_apply,map_sum,zsmul_eq_mul,Pi.mul_apply,Pi.intCast_apply,map_mul,map_intCast]
    have h1:∀ m:ReducedMon d,(iZR R) (F m)*p.x^m.1.1*p.y^m.1.2.1*p.z^m.1.2.2 =
        ∑ i:ι,(c i:R)*((iZR R) (Ffam i m)*p.x^m.1.1*p.y^m.1.2.1*p.z^m.1.2.2):=fun m=>by
      rw[hF_m m,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul];exact sum_congr rfl fun i _=>by ring
    simp only[evalV,mapV,h1,Finset.mul_sum];exact Finset.sum_comm
  have hval_Fp:valK R (iR (evalV d (mapV d (iZR R) F) p.x p.y p.z))=pairS R PK (mapDiv ιK fix):=by
    rw[valK_evalV_eq_pairS hF_bar hFK (hdivF_K.symm▸hsplit_F) p hFp_ne,hdivF_K];set Res:=divHom d (mapV d aZQ F) hFQ-fix;have hRes_nn:0<= Res:=sub_nonneg.mpr hfix_F
    have hF_eq:mapDiv ιK (divHom d (mapV d aZQ F) hFQ)=mapDiv ιK fix+mapDiv ιK Res:=by
      rw[show divHom d (mapV d aZQ F) hFQ=fix+Res by rw[add_comm];exact (sub_add_cancel _ _).symm,map_add]
    rw[hF_eq,pairS_add]
    have hRes_split:∀ v∈(mapDiv ιK Res).support,∃ Q:QfPoint K,ptPlace Q=v:=fun v hv=>hsplit_F v (by
      have h1:=div_nonneg_apply (mapDiv_nonneg ιK hRes_nn) v;have h2:=mem_support_iff.mp hv;have h3:=div_nonneg_apply (mapDiv_nonneg ιK hfix_nn) v;rw[hF_eq,mem_support_iff,Finsupp.add_apply];omega)
    have hnot_ResK:ptPlace (specPt R ψ PK)∉(specDiv R ψ (mapDiv ιK Res)).support:=by
      rw[specDiv_mapDiv_eq_mapDiv_redDiv_ZMod q (R:=R) (K:=K) ψ ιk hcomm Res,specPt_mapPt_redZMod q ιk hcomm P,notMem_support_iff,mapDiv_ptPlace_apply_self];exact notMem_support_iff.mp hnot_res
    rw[pairS_eq_zero_of_disj_specDiv R (mapDiv_nonneg ιK hRes_nn) hRes_split hnot_ResK,add_zero]
  have hsum_le:∀ (s:Finset ι) (a:ι->R),(∑ i∈s,a i)≠0->∃ i∈s,a i≠0/\valK R (iR (a i))<= valK R (iR (∑ j∈s,a j)):=by
    intro s;induction s using Finset.induction_on with
    | empty=>intro a h0;exact absurd rfl h0
    | insert x s hx ih =>
      intro a hne;rw[Finset.sum_insert hx] at hne ⊢
      by_cases hax:a x=0
      · rw[hax,zero_add] at hne ⊢;obtain ⟨i,hi,hia,hle⟩:=ih a hne;exact ⟨i,mem_insert_of_mem hi,hia,hle⟩
      · by_cases hs0:(∑ j∈s,a j)=0
        · rw[hs0,add_zero];exact ⟨x,mem_insert_self _ _,hax,le_rfl⟩
        · obtain ⟨i,hi,hia,hle⟩:=ih a hs0
          have hm:=valK_add_ge_min R (aM_ne (K:=K) hax) (aM_ne (K:=K) hs0) (by rw[←map_add];exact aM_ne hne);rw[←map_add] at hm
          change min (valK R (iR (a x))) (valK R (iR (∑ j∈s,a j)))<= valK R (iR (a x+∑ j∈s,a j)) at hm;rcases le_total (valK R (iR (a x))) (valK R (iR (∑ j∈s,a j))) with h1 | h1
          · rw[min_eq_left h1] at hm;exact ⟨x,mem_insert_self _ _,hax,hm⟩
          · rw[min_eq_right h1] at hm;exact ⟨i,mem_insert_of_mem hi,hia,le_trans hle hm⟩
  obtain ⟨i0,_,hterm,hle⟩:=hsum_le Finset.univ (fun i=>(c i:R)*evalV d (mapV d (iZR R) (Ffam i)) p.x p.y p.z) (hsum_Fp▸hFp_ne)
  rw[←hsum_Fp,hval_Fp,map_mul,valK_mul R (aM_ne (left_ne_zero_of_mul hterm)) (aM_ne (right_ne_zero_of_mul hterm))] at hle;have hi0_ne:=right_ne_zero_of_mul hterm
  have hi0_le:valK R (iR (evalV d (mapV d (iZR R) (Ffam i0)) p.x p.y p.z))<= pairS R PK (mapDiv ιK fix):=by
    have:=valK_algebraMap_nonneg R (K:=K) (c i0:R);dsimp only[iR] at hle ⊢;omega
  refine ⟨⟨i0,hi0_ne⟩,?_⟩;have hb:=minValPoly_sum_monomial_bounds R e he (fun i=>iR (evalV d (mapV d (iZR R) (Ffam i)) p.x p.y p.z))
  refine le_antisymm (le_trans (hb.1 i0 (aM_ne hi0_ne)) hi0_le) (hb.2 _ ⟨i0,aM_ne hi0_ne⟩ fun i hiK=>?_)
  have hiR:evalV d (mapV d (iZR R) (Ffam i)) p.x p.y p.z≠0:=fun h0=>hiK (by rw[h0,map_zero])
  have hiQ:mapV d aZQ (Ffam i)≠0:=fun h0=>hiK (by
    have h1:mapV d iR (mapV d (iZR R) (Ffam i))=0:=by ext m;have:=congrFun h0 m;simp[mapV,iR];exact_mod_cast (by simpa[mapV] using this:((Ffam i m:ℚ)=0))
    rw[evalV_mapV,h1,evalV_zero])
  have hi_eq:mapV d iR (mapV d (iZR R) (Ffam i))=mapV d ιK (mapV d aZQ (Ffam i)):=by ext m;simp[mapV,iR,ιK]
  have hiK':mapV d iR (mapV d (iZR R) (Ffam i))≠0:=by rw[hi_eq];exact fun h0=>hiQ (by ext m;exact ιK.injective ((congrFun h0 m).trans (map_zero _).symm))
  have hdiv_i:divHom d (mapV d iR (mapV d (iZR R) (Ffam i))) hiK'=mapDiv ιK (divHom d (mapV d aZQ (Ffam i)) hiQ):=by rw[mapDiv_divHom];exact dHc hiK' _ hi_eq
  have hle_div:mapDiv ιK fix<= divHom d (mapV d iR (mapV d (iZR R) (Ffam i))) hiK':=by
    rw[hdiv_i];intro v;have hnn:=div_nonneg_apply (mapDiv_nonneg ιK (sub_nonneg.mpr (hfix_le i hiQ))) v;rw[map_sub,Finsupp.sub_apply] at hnn;omega
  exact le_trans (pairS_mono R PK hle_div) (valK_evalV_ge_pairS hiK' (hdiv_i.symm▸hsplit_all i hiQ) p hiR)
private noncomputable def toExp3 (t:ℕ × ℕ × ℕ):Fin 3 →₀ ℕ:=single 0 t.1+single 1 t.2.1+single 2 t.2.2
private lemma toExp3_inj:Function.Injective toExp3:=fun ⟨_,_,_⟩ ⟨_,_,_⟩ h=>by
  have h0:=congrArg (fun f:Fin 3 →₀ ℕ=>f 0) h;have h1:=congrArg (fun f:Fin 3 →₀ ℕ=>f 1) h;have h2:=congrArg (fun f:Fin 3 →₀ ℕ=>f 2) h
  simp[toExp3] at h0 h1 h2;exact Prod.ext h0 (Prod.ext h1 h2)
private lemma monomial_toExp3 {K:Type*} [CommRing K] (a b c:ℕ) (r:K) :
  monomial (toExp3 (a,b,c)) r=X (0:Fin 3)^a*X 1^b*X 2^c*C r:=by
  rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,MvPolynomial.C_apply,MvPolynomial.monomial_mul_monomial,MvPolynomial.monomial_mul_monomial,MvPolynomial.monomial_mul_monomial];simp[toExp3]
private def e3Tup:Fin 10->ℕ × ℕ × ℕ:=![(3,0,0),(2,1,0),(2,0,1),(1,2,0),(1,1,1),(1,0,2),(0,3,0),(0,2,1),(0,1,2),(0,0,3)]
private def e4Tup:Fin 15->ℕ × ℕ × ℕ:=![(4,0,0),(3,1,0),(3,0,1),(2,2,0),(2,1,1),(2,0,2),(1,3,0),(1,2,1),(1,1,2),(1,0,3),(0,4,0),(0,3,1),(0,2,2),(0,1,3),(0,0,4)]
private lemma e3_inj:Function.Injective (fun m=>toExp3 (e3Tup m)):=toExp3_inj.comp (by decide:Function.Injective e3Tup)
private lemma e4_inj:Function.Injective (fun m=>toExp3 (e4Tup m)):=toExp3_inj.comp (by decide:Function.Injective e4Tup)
private noncomputable def e2Pow (n:ℕ) (k:Fin (n+1)):Fin 2 →₀ ℕ:=single 0 k.1+single 1 (n-k.1)
private lemma e2Pow_inj (n:ℕ):Function.Injective (e2Pow n):=fun _ _ h=>Fin.ext (by have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 0) h;simpa[e2Pow] using this)
private lemma monomial_e2Pow {K:Type*} [CommRing K] (n:ℕ) (k:Fin (n+1)) (r:K) :
  monomial (e2Pow n k) r=X (0:Fin 2)^k.1*X 1^(n-k.1)*C r:=by
  rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,MvPolynomial.C_apply,MvPolynomial.monomial_mul_monomial,MvPolynomial.monomial_mul_monomial];simp[e2Pow]
private lemma evalDiv_sum_single_lin {L:Type*} [Field L] [Fact ((13:L)≠0)] {n:ℕ}
  (u:(QfFuncField L)ˣ) (Qs:Fin n->QfPoint L) (hord0:∀ i:Fin n,ordAt (ptPlace (Qs i)) u=0) :
  evalDiv u (∑ i:Fin n,single (ptPlace (Qs i)) (1:ℤ))=∏ i:Fin n,normRes (ptPlace (Qs i)) u.val:=by
  have hgen:∀ s:Finset (Fin n),evalDiv u (∑ i∈s,single (ptPlace (Qs i)) (1:ℤ))=∏ i∈s,normRes (ptPlace (Qs i)) u.val:=fun s=>by
    induction s using Finset.induction_on with
    | empty=>simp[evalDiv]
    | insert j s hj ih =>
      rw[Finset.sum_insert hj,Finset.prod_insert hj,evalDiv_add u (fun v hv=>by rw[Finset.mem_singleton.mp (support_single_subset hv)];exact hord0 j)
        (fun v hv=>by rcases ex_of_mem_supp_sum_single hv with ⟨i,_,rfl⟩;exact hord0 i),ih]
      congr 1;rw[evalDiv,Finset.prod_subset support_single_subset (fun v _ hv=>by rw[notMem_support_iff.mp hv,zpow_zero]),Finset.prod_singleton,single_eq_same,zpow_one]
  exact hgen Finset.univ
private lemma chow_poly_of_evalDiv_sum
  {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]
  {D:Stage2.Div ℚ} {n:ℕ} (hn_pos:0< n) (Qs:Fin n->QfPoint K) (qs:(i:Fin n)->PrimPt R (Qs i))
  (hD_sum:mapDiv (Rat.castHom K) D=∑ i:Fin n,single (ptPlace (Qs i)) (1:ℤ)) (D_K:K) (hDK:D_K≠0) (H:MvPolynomial (Fin 3) K)
  (hdisj111:Disjoint (divHom 1 (linFormV1 (1:AlgCl K) 1 1) linFormV1_111_ne_zero).support (mapDiv (Rat.castHom (AlgCl K)) D).support)
  (hchowL:∀ (a b c:K) (hL:linFormV1 (algebraMap K (AlgCl K) a) (algebraMap K (AlgCl K) b) (algebraMap K (AlgCl K) c)≠0),Disjoint (divHom 1 (linFormV1 (algebraMap K (AlgCl K) a) (algebraMap K (AlgCl K) b) (algebraMap K (AlgCl K) c)) hL).support (mapDiv (Rat.castHom (AlgCl K)) D).support->evalDiv (toFuncFieldUnit 1 (linFormV1 (algebraMap K (AlgCl K) a) (algebraMap K (AlgCl K) b) (algebraMap K (AlgCl K) c)) hL /
      toFuncFieldUnit 1 (linFormV1 (1:AlgCl K) 1 1) linFormV1_111_ne_zero) (mapDiv (Rat.castHom (AlgCl K)) D)=algebraMap K (AlgCl K) (MvPolynomial.eval ![a,b,c] H/D_K)) :
  (∀ i:Fin n,algebraMap R K (qs i).x+algebraMap R K (qs i).y+algebraMap R K (qs i).z≠0)/\C D_K*(∏ i:Fin n,(X 0*C (algebraMap R K (qs i).x)+X 1*C (algebraMap R K (qs i).y)+X 2*C (algebraMap R K (qs i).z))) =
    C (∏ i:Fin n,(algebraMap R K (qs i).x+algebraMap R K (qs i).y+algebraMap R K (qs i).z))*H:=by
  let ιK:=Rat.castHom K;let iR:=algebraMap R K;let L:=AlgCl K;let ιL:K →+* L:=algebraMap K L;let xQ:Fin n->K:=fun i=>iR (qs i).x;let yQ:Fin n->K:=fun i=>iR (qs i).y;let zQ:Fin n->K:=fun i=>iR (qs i).z
  have hDL_sum:mapDiv (Rat.castHom L) D=∑ i:Fin n,single (ptPlace (mapPt ιL (Qs i))) (1:ℤ):=by
    rw[←(Subsingleton.elim _ _:ιL.comp ιK=Rat.castHom L),mapDiv_comp,hD_sum,map_sum];exact sum_congr rfl fun i _=>mapDiv_ptPlace ιL (Qs i)
  have hQiL:∀ i:Fin n,qfPoly (ιL (xQ i)) (ιL (yQ i)) (ιL (zQ i))=0:=fun i=>map_qfPoly_zero ιL (map_qfPoly_zero iR (qs i).hQ)
  have h111:∀ i:Fin n,xQ i+yQ i+zQ i≠0:=fun i h0 =>
    Finset.disjoint_left.mp hdisj111 (by rw[(qs i).hmk];exact ptPlace_mem_support_divHom_of_evalV_zero linFormV1_111_ne_zero (by rw[evalV_linFormV1 _ _ _ _ _ _ (hQiL i)];simpa[xQ,yQ,zQ] using congrArg ιL h0))
      (hDL_sum▸mem_supp_sum_single (fun j=>mapPt ιL (Qs j)) i)
  refine ⟨h111,chow_poly_eq_of_eval xQ yQ zQ (fun i=>(qs i).hneK) h111 D_K hDK H fun a b c hall=>ιL.injective ?_⟩
  have habc:a≠0\/b≠0\/c≠0:=by have hne:=hall ⟨0,hn_pos⟩;by_contra h0;push Not at h0;exact hne (by simp[h0.1,h0.2.1,h0.2.2])
  have hL_ne:linFormV1 (ιL a) (ιL b) (ιL c)≠0:=lin_ne_zero_of_coords (by
    rcases habc with h | h | h;exact Or.inl ((map_ne_zero_iff ιL ιL.injective).mpr h)
    exact Or.inr (Or.inl ((map_ne_zero_iff ιL ιL.injective).mpr h));exact Or.inr (Or.inr ((map_ne_zero_iff ιL ιL.injective).mpr h)))
  have hdisjL:Disjoint (divHom 1 (linFormV1 (ιL a) (ιL b) (ιL c)) hL_ne).support (mapDiv (Rat.castHom L) D).support:=by
    rw[hDL_sum];refine Finset.disjoint_right.mpr fun v hv=>?_;rcases ex_of_mem_supp_sum_single hv with ⟨i,_,rfl⟩
    rw[notMem_support_iff,(qs i).hmk];refine le_antisymm (not_lt.mp fun hpos=>(map_ne_zero_iff ιL ιL.injective).mpr (hall i) ?_) (divHom_nonneg 1 _ hL_ne _)
    have hev:=(divHom_ptPlace_pos_iff 1 _ hL_ne _ _ _ _ _).mp hpos;rw[evalV_linFormV1 _ _ _ _ _ _ (hQiL i)] at hev;simpa[xQ,yQ,zQ] using hev
  rw[←hchowL a b c hL_ne hdisjL,hDL_sum,map_prod];let u:=toFuncFieldUnit 1 (linFormV1 (ιL a) (ιL b) (ιL c)) hL_ne/toFuncFieldUnit 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero;rw[evalDiv_sum_single_lin u (fun i=>mapPt ιL (Qs i)) (fun i=>ordAt_div_zero_of_disj hL_ne linFormV1_111_ne_zero hdisjL hdisj111 (hDL_sum▸mem_supp_sum_single _ i))]
  refine prod_congr rfl fun i _=>?_
  have hQi_eq:mapPt ιL (Qs i)=mkPt (ιL (xQ i)) (ιL (yQ i)) (ιL (zQ i))
      (by rcases (qs i).hneK with h | h | h;exact Or.inl ((map_ne_zero_iff ιL ιL.injective).mpr h);exact Or.inr (Or.inl ((map_ne_zero_iff ιL ιL.injective).mpr h));exact Or.inr (Or.inr ((map_ne_zero_iff ιL ιL.injective).mpr h))) (hQiL i):=(congrArg (mapPt ιL) (qs i).hmk).trans rfl
  rw[hQi_eq];dsimp only[u];rw[Units.val_div_eq_div_val];change _=normRes _ (toFuncField 1 _/toFuncField 1 _);rw[normRes_ptPlace_divHomRatio _ _ _ _ (by rw[evalV_linFormV1 _ _ _ _ _ _ (hQiL i)];simpa[←map_add] using (map_ne_zero_iff ιL ιL.injective).mpr (h111 i)),evalV_linFormV1 _ _ _ _ _ _ (hQiL i),evalV_linFormV1 _ _ _ _ _ _ (hQiL i)];simp only[map_div₀,map_add,map_mul,one_mul]
private lemma pairS_sub_of_chow_families (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)]
  {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [Fact ((13:ResidueField R)≠0)]
  (hq_mem:(q:R)∈maximalIdeal R) {P:QfPoint ℚ} (p:PrimPt R (mapPt (Rat.castHom K) P))
  {D:Stage2.Div ℚ} (hD_nn:0<= D) {n:ℕ} (hn_pos:0< n) (hD_deg:degDiv D=n)
  (hsplitD:SplitsK K D) (D_K:K) (hDK:D_K≠0) (H:MvPolynomial (Fin 3) K)
  (hdisj111:Disjoint (divHom 1 (linFormV1 (1:AlgCl K) 1 1) linFormV1_111_ne_zero).support (mapDiv (Rat.castHom (AlgCl K)) D).support)
  (hchowL:∀ (a b c:K) (hL:linFormV1 (algebraMap K (AlgCl K) a) (algebraMap K (AlgCl K) b) (algebraMap K (AlgCl K) c)≠0),Disjoint (divHom 1 (linFormV1 (algebraMap K (AlgCl K) a) (algebraMap K (AlgCl K) b) (algebraMap K (AlgCl K) c)) hL).support (mapDiv (Rat.castHom (AlgCl K)) D).support->evalDiv (toFuncFieldUnit 1 (linFormV1 (algebraMap K (AlgCl K) a) (algebraMap K (AlgCl K) b) (algebraMap K (AlgCl K) c)) hL /
      toFuncFieldUnit 1 (linFormV1 (1:AlgCl K) 1 1) linFormV1_111_ne_zero) (mapDiv (Rat.castHom (AlgCl K)) D)=algebraMap K (AlgCl K) (MvPolynomial.eval ![a,b,c] H/D_K))
  {d1 d2:ℕ} {ι1 ι2:Type} [Fintype ι1] [DecidableEq ι1] [Fintype ι2] [DecidableEq ι2]
  (F1:ι1->V d1 ℤ) (fix1:Stage2.Div ℚ) (hfix1_nn:0<= fix1) (hnotP1:ptPlace P∉fix1.support)
  (hfix1_le:∀ i (hQ:mapV d1 aZQ (F1 i)≠0),fix1<= divHom d1 (mapV d1 aZQ (F1 i)) hQ)
  (c1:ι1->ℤ) (hFq1:mapV d1 (iZR (ZMod q)) (∑ i,c1 i•F1 i)≠0) (hFQ1:mapV d1 aZQ (∑ i,c1 i•F1 i)≠0)
  (hfix1_F:fix1<= divHom d1 (mapV d1 aZQ (∑ i,c1 i•F1 i)) hFQ1)
  (hnot_res1:ptPlace (redPt_ZMod q P)∉(redDiv_ZMod q (divHom d1 (mapV d1 aZQ (∑ i,c1 i•F1 i)) hFQ1-fix1)).support)
  (hsplit1:∀ i (hQ:mapV d1 aZQ (F1 i)≠0),SplitsK K (divHom d1 (mapV d1 aZQ (F1 i)) hQ))
  (hsplitF1:SplitsK K (divHom d1 (mapV d1 aZQ (∑ i,c1 i•F1 i)) hFQ1))
  (e1:ι1->(Fin 3 →₀ ℕ)) (he1:Function.Injective e1)
  (hH1:aeval ![C (algebraMap R K p.z)*X (1:Fin 3)-C (algebraMap R K p.y)*X 2,-C (algebraMap R K p.z)*X 0+C (algebraMap R K p.x)*X 2,C (algebraMap R K p.y)*X 0-C (algebraMap R K p.x)*X 1] H =
    ∑ i:ι1,monomial (e1 i) (algebraMap R K (evalV d1 (mapV d1 (iZR R) (F1 i)) p.x p.y p.z)))
  (F2:ι2->V d2 ℤ) (fix2:Stage2.Div ℚ) (hfix2_nn:0<= fix2) (hnotP2:ptPlace P∉fix2.support)
  (hfix2_le:∀ i (hQ:mapV d2 aZQ (F2 i)≠0),fix2<= divHom d2 (mapV d2 aZQ (F2 i)) hQ)
  (c2:ι2->ℤ) (hFq2:mapV d2 (iZR (ZMod q)) (∑ i,c2 i•F2 i)≠0) (hFQ2:mapV d2 aZQ (∑ i,c2 i•F2 i)≠0)
  (hfix2_F:fix2<= divHom d2 (mapV d2 aZQ (∑ i,c2 i•F2 i)) hFQ2)
  (hnot_res2:ptPlace (redPt_ZMod q P)∉(redDiv_ZMod q (divHom d2 (mapV d2 aZQ (∑ i,c2 i•F2 i)) hFQ2-fix2)).support)
  (hsplit2:∀ i (hQ:mapV d2 aZQ (F2 i)≠0),SplitsK K (divHom d2 (mapV d2 aZQ (F2 i)) hQ))
  (hsplitF2:SplitsK K (divHom d2 (mapV d2 aZQ (∑ i,c2 i•F2 i)) hFQ2))
  (e2:ι2->(Fin 2 →₀ ℕ)) (he2:Function.Injective e2)
  (hH2:aeval ![0,X (0:Fin 2),X 1] H=∑ i:ι2,monomial (e2 i) (algebraMap R K (evalV d2 (mapV d2 (iZR R) (F2 i)) p.x p.y p.z))) :
  ptPlace (mapPt (Rat.castHom K) P)∉(mapDiv (Rat.castHom K) D).support/\ptPlace (P0_pt K)∉(mapDiv (Rat.castHom K) D).support/\pairS R (mapPt (Rat.castHom K) P) (mapDiv (Rat.castHom K) D)-pairS R (P0_pt K) (mapDiv (Rat.castHom K) D)=pairS R (mapPt (Rat.castHom K) P) (mapDiv (Rat.castHom K) (fix1-fix2)):=by
  let ιK:=Rat.castHom K;let iR:=algebraMap R K;let PK:=mapPt ιK P;obtain ⟨Qs0,hQs0⟩:=effDiv_eq_sum_fin_of_split (mapDiv_nonneg ιK hD_nn) hsplitD;have hdegn:(degDiv (mapDiv ιK D)).toNat=n:=by rw[degDiv_mapDiv,hD_deg];exact Int.toNat_natCast n
  let Qs:Fin n->QfPoint K:=fun i=>Qs0 (i.cast hdegn.symm)
  have hD_sum:mapDiv ιK D=∑ i:Fin n,single (ptPlace (Qs i)) (1:ℤ):=by rw[hQs0];exact (Fintype.sum_equiv (finCongr hdegn.symm) _ _ fun _=>rfl).symm
  let qs:(i:Fin n)->PrimPt R (Qs i):=fun i=>Classical.choice (exists_primPt R (Qs i))
  let xQ:Fin n->K:=fun i=>iR (qs i).x;let yQ:Fin n->K:=fun i=>iR (qs i).y;let zQ:Fin n->K:=fun i=>iR (qs i).z
  obtain ⟨h111,hchow_poly⟩:=chow_poly_of_evalDiv_sum hn_pos Qs qs hD_sum D_K hDK H hdisj111 hchowL;obtain ⟨⟨i1,hi1⟩,hmin1⟩:=minVal_evalV_family q hq_mem p F1 fix1 hfix1_nn hnotP1 hfix1_le c1 hFq1 hFQ1 hfix1_F hnot_res1 hsplit1 hsplitF1 e1 he1;obtain ⟨⟨i2,hi2⟩,hmin2⟩:=minVal_evalV_family q hq_mem p F2 fix2 hfix2_nn hnotP2 hfix2_le c2 hFq2 hFQ2 hfix2_F hnot_res2 hsplit2 hsplitF2 e2 he2
  have hprod111_ne:(∏ i:Fin n,(xQ i+yQ i+zQ i))≠0:=prod_ne_zero_iff.mpr fun i _=>h111 i
  have hsum_ne:∀ {σ ι:Type} [Fintype ι] [DecidableEq ι] (e:ι->(σ →₀ ℕ)) (he:Function.Injective e) (v:ι->K) (i0:ι),v i0≠0->(∑ m:ι,monomial (e m) (v m))≠0 :=
    fun {σ ι} _ _ e he v i0 hi0 h0=>hi0 (by
      have hc:=congrArg (fun P=>P.coeff (e i0)) h0
      rw[coeff_sum,sum_eq_single i0 (fun j _ hji=>by simp[coeff_monomial,he.ne hji]) (fun h=>absurd (mem_univ _) h)] at hc
      simpa[coeff_monomial] using hc)
  have hsub1:C D_K*(∏ i:Fin n,(C (iR (p.y*(qs i).z-p.z*(qs i).y))*X (0:Fin 3)+C (iR (p.z*(qs i).x-p.x*(qs i).z))*X 1+C (iR (p.x*(qs i).y-p.y*(qs i).x))*X 2)) =
      C (∏ i:Fin n,(xQ i+yQ i+zQ i))*∑ m:ι1,monomial (e1 m) (iR (evalV d1 (mapV d1 (iZR R) (F1 m)) p.x p.y p.z)):=by
    let φ1:MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K:=aeval ![C (iR p.z)*X (1:Fin 3)-C (iR p.y)*X 2,-C (iR p.z)*X 0+C (iR p.x)*X 2,C (iR p.y)*X 0-C (iR p.x)*X 1];have h:=congrArg φ1 hchow_poly;rw[map_mul,map_mul,aeval_C,aeval_C,algebraMap_eq] at h;dsimp only[φ1,iR] at h;rw[hH1] at h;rw[←h];congr 1
    rw[map_prod];exact prod_congr rfl fun i _=>by
      simp only[map_add,map_mul,aeval_C,algebraMap_eq,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,iR,map_sub];ring
  have hsum1_ne:=hsum_ne e1 he1 (fun m=>iR (evalV d1 (mapV d1 (iZR R) (F1 m)) p.x p.y p.z)) i1 (by exact aM_ne hi1)
  have hQ_ne_PK:∀ i:Fin n,PK≠Qs i:=fun i heq=>by
    have heq':mapPt (Rat.castHom K) P=Qs i:=heq;obtain ⟨u,hux,huy,huz⟩:=p.exists_unit_scale R (heq'.symm▸qs i);have hcast:∀ {A B:QfPoint K} (h:A=B) (q':PrimPt R B),(h.symm▸q':PrimPt R A).x=q'.x/\(h.symm▸q':PrimPt R A).y=q'.y/\(h.symm▸q':PrimPt R A).z=q'.z:=by rintro _ _ rfl _;exact ⟨rfl,rfl,rfl⟩
    obtain ⟨hx',hy',hz'⟩:=hcast heq' (qs i);rw[hx'] at hux;rw[hy'] at huy;rw[hz'] at huz
    have hLHS0:C D_K*(∏ j:Fin n,(C (iR (p.y*(qs j).z-p.z*(qs j).y))*X (0:Fin 3)+C (iR (p.z*(qs j).x-p.x*(qs j).z))*X 1+C (iR (p.x*(qs j).y-p.y*(qs j).x))*X 2))=0:=by
      rw[prod_eq_zero (mem_univ i) (by rw[hux,huy,huz];simp[show u.1*(qs i).y*(qs i).z-u.1*(qs i).z*(qs i).y=0 by ring,show u.1*(qs i).z*(qs i).x-u.1*(qs i).x*(qs i).z=0 by ring,show u.1*(qs i).x*(qs i).y-u.1*(qs i).y*(qs i).x=0 by ring]),mul_zero]
    rw[hsub1] at hLHS0;exact mul_ne_zero (C_ne_zero.mpr hprod111_ne) hsum1_ne hLHS0
  have hsub2:C D_K*(∏ i:Fin n,(C (yQ i)*X (0:Fin 2)+C (zQ i)*X 1)) =
      C (∏ i:Fin n,(xQ i+yQ i+zQ i))*∑ m:ι2,monomial (e2 m) (iR (evalV d2 (mapV d2 (iZR R) (F2 m)) p.x p.y p.z)):=by
    let φ2:MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K:=aeval ![0,X (0:Fin 2),X 1];have h:=congrArg φ2 hchow_poly;rw[map_mul,map_mul,aeval_C,aeval_C,algebraMap_eq] at h;dsimp only[φ2] at h;rw[hH2] at h;rw[←h];congr 1
    rw[map_prod];exact prod_congr rfl fun i _=>by
      simp only[map_add,map_mul,aeval_C,algebraMap_eq,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons];ring
  have hsum2_ne:=hsum_ne e2 he2 (fun m=>iR (evalV d2 (mapV d2 (iZR R) (F2 m)) p.x p.y p.z)) i2 (by exact aM_ne hi2)
  have hQ_ne_P0:∀ i:Fin n,Qs i≠P0_pt K:=fun i heq=>by
    rw[(qs i).hmk] at heq;rcases mkPt_eq_iff.mp heq with ⟨_,_,_,hy,hz⟩;simp only[mul_zero] at hy hz
    have hLHS0:C D_K*(∏ j:Fin n,(C (yQ j)*X (0:Fin 2)+C (zQ j)*X 1))=0:=by rw[prod_eq_zero (mem_univ i) (by simp[yQ,zQ,iR,hy,hz]),mul_zero]
    rw[hsub2] at hLHS0;exact mul_ne_zero (C_ne_zero.mpr hprod111_ne) hsum2_ne hLHS0
  have hhyz:∀ i:Fin n,(qs i).y≠0\/(qs i).z≠0:=fun i=>by
    by_contra h;push Not at h;apply hQ_ne_P0 i;rw[(qs i).hmk]
    exact mkPt_eq_iff.mpr ⟨iR (qs i).x,(by rcases (qs i).hneK with h1 | h1 | h1;exact h1;exact absurd (by simp[h.1]) h1;exact absurd (by simp[h.2]) h1),by ring,by simp[h.1],by simp[h.2]⟩
  refine ⟨by rw[hD_sum,notMem_support_iff,finsupp_sum_apply];exact Finset.sum_eq_zero fun i _=>single_eq_of_ne (fun h=>hQ_ne_PK i (ptPlace_injective K h)),by rw[hD_sum,notMem_support_iff,finsupp_sum_apply];exact Finset.sum_eq_zero fun i _=>single_eq_of_ne (fun h=>hQ_ne_P0 i (ptPlace_injective K h).symm),?_⟩
  have hfac1_ne:∀ i:Fin n,C (iR (p.y*(qs i).z-p.z*(qs i).y))*X (0:Fin 3)+C (iR (p.z*(qs i).x-p.x*(qs i).z))*X 1+C (iR (p.x*(qs i).y-p.y*(qs i).x))*X 2≠0:=fun i h0=>by
    rcases plucker_ne_zero_of_ne R (hQ_ne_PK i) p (qs i) with h | h | h
    · exact aM_ne h ((mv_coeff_lin3 _ _ _).1.symm.trans (by rw[h0];rfl))
    · exact aM_ne h ((mv_coeff_lin3 _ _ _).2.1.symm.trans (by rw[h0];rfl))
    · exact aM_ne h ((mv_coeff_lin3 _ _ _).2.2.symm.trans (by rw[h0];rfl))
  have hfac2_ne:∀ i:Fin n,C (yQ i)*X (0:Fin 2)+C (zQ i)*X 1≠0:=fun i h0=>by
    rcases hhyz i with hy | hz
    · exact aM_ne hy ((mv_coeff_lin2 (yQ i) (zQ i)).1.symm.trans (by rw[h0];rfl))
    · exact aM_ne hz ((mv_coeff_lin2 (yQ i) (zQ i)).2.symm.trans (by rw[h0];rfl))
  have hm1:=congrArg (minValPoly R) hsub1;rw[minValPoly_C_mul R hDK (prod_ne_zero_iff.mpr fun i _=>hfac1_ne i),minValPoly_prod R Finset.univ _ (fun i _=>hfac1_ne i),minValPoly_C_mul R hprod111_ne hsum1_ne,hmin1] at hm1
  have hm2:=congrArg (minValPoly R) hsub2;rw[minValPoly_C_mul R hDK (prod_ne_zero_iff.mpr fun i _=>hfac2_ne i),minValPoly_prod R Finset.univ _ (fun i _=>hfac2_ne i),minValPoly_C_mul R hprod111_ne hsum2_ne,hmin2] at hm2
  have hps:∀ (A:QfPoint K) (s:Finset (Fin n)),pairS R A (∑ i∈s,single (ptPlace (Qs i)) (1:ℤ))=∑ i∈s,ptInterS R A (Qs i):=fun A s=>by
    induction s using Finset.induction_on with | empty=>simp[pairS_zero] | insert a s ha ih=>rw[Finset.sum_insert ha,Finset.sum_insert ha,pairS_add,pairS_single,one_mul,ih]
  have hS1:(∑ i:Fin n,minValPoly R (C (iR (p.y*(qs i).z-p.z*(qs i).y))*X (0:Fin 3)+C (iR (p.z*(qs i).x-p.x*(qs i).z))*X 1+C (iR (p.x*(qs i).y-p.y*(qs i).x))*X 2))=pairS R PK (mapDiv ιK D):=by
    rw[hD_sum,hps PK Finset.univ];exact sum_congr rfl fun i _=>by rw[minValPoly_lin3 R (K:=K) (plucker_ne_zero_of_ne R (hQ_ne_PK i) p (qs i)),←ptInterS_eq_of_primPt R (hQ_ne_PK i) p (qs i)]
  have hS2:(∑ i:Fin n,minValPoly R (C (yQ i)*X (0:Fin 2)+C (zQ i)*X 1))=pairS R (P0_pt K) (mapDiv ιK D):=by
    rw[hD_sum,hps (P0_pt K) Finset.univ];exact sum_congr rfl fun i _=>by rw[minValPoly_lin2 R (K:=K) (hhyz i),ptInterS_P0_eq R (hQ_ne_P0 i) (qs i),minVal3_swap23,←minVal3_neg2]
  rw[hS1] at hm1;rw[hS2] at hm2;rw[map_sub,pairS_sub];linarith
private lemma not_mem_fix_of_notKnownRatPt {P:QfPoint ℚ} (hNK:NotKnownRatPt P) :
  ptPlace P∉fixA1.support/\ptPlace P∉fixA2.support/\ptPlace P∉fixB1.support/\ptPlace P∉fixB2.support:=by
  have h0:ptPlace P≠Place.inf .P0:=fun h=>hNK.1 (ptPlace_injective ℚ (h.trans (ptPlace_P0 ℚ).symm))
  have h2:ptPlace P≠Place.inf .P2:=fun h=>hNK.2.2.1 (ptPlace_injective ℚ (h.trans (ptPlace_P2 ℚ).symm))
  have h5:ptPlace P≠ptPlace (P5_pt ℚ):=fun h=>hNK.2.2.2.2.2.1 (ptPlace_injective ℚ h)
  have h6:ptPlace P≠ptPlace (P6_pt ℚ):=fun h=>hNK.2.2.2.2.2.2 (ptPlace_injective ℚ h)
  have hd:∀ v:Place ℚ,placeDeg v≠1->ptPlace P≠v:=fun v hv=>place_ne_of_deg_ne (by rw[placeDeg_ptPlace];exact hv.symm)
  exact ⟨by simp[fixA1,h0.symm,h5.symm,(hd V_BW2 (by rw[placeDeg_V_BW2];decide)).symm,(hd V_S7 (by rw[placeDeg_V_S7];decide)).symm],by simp[fixA2,h0.symm,(hd V_BW2 (by rw[placeDeg_V_BW2];decide)).symm],by simp[fixB1,h0.symm,h2.symm,h6.symm,(hd V_BW3 (by rw[placeDeg_V_BW3];decide)).symm,(hd V_S2 (by rw[placeDeg_V_S2];decide)).symm,(hd V_S6 (by rw[placeDeg_V_S6];decide)).symm],by simp[fixB2,h0.symm,(hd V_BW3 (by rw[placeDeg_V_BW3];decide)).symm]⟩
private lemma pairS_sub_T2Div (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)]
  {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [Fact ((13:ResidueField R)≠0)]
  (hq_mem:(q:R)∈maximalIdeal R) {P:QfPoint ℚ} (hNK:NotKnownRatPt P) (p:PrimPt R (mapPt (Rat.castHom K) P))
  (c1:Fin 10->ℤ) (hFq1:mapV 7 (iZR (ZMod q)) (∑ m,c1 m•Phi2_V m)≠0) (hFQ1:mapV 7 aZQ (∑ m,c1 m•Phi2_V m)≠0)
  (hfix1_F:fixA1<= divHom 7 (mapV 7 aZQ (∑ m,c1 m•Phi2_V m)) hFQ1)
  (hnot1:ptPlace (redPt_ZMod q P)∉(redDiv_ZMod q (divHom 7 (mapV 7 aZQ (∑ m,c1 m•Phi2_V m)) hFQ1-fixA1)).support)
  (c2:Fin 4->ℤ) (hFq2:mapV 4 (iZR (ZMod q)) (∑ k,c2 k•A2_V k)≠0) (hFQ2:mapV 4 aZQ (∑ k,c2 k•A2_V k)≠0)
  (hfix2_F:fixA2<= divHom 4 (mapV 4 aZQ (∑ k,c2 k•A2_V k)) hFQ2)
  (hnot2:ptPlace (redPt_ZMod q P)∉(redDiv_ZMod q (divHom 4 (mapV 4 aZQ (∑ k,c2 k•A2_V k)) hFQ2-fixA2)).support)
  (hsplitD:SplitsK K (T2Div (single (ptPlace P) 1)))
  (hsplit1:∀ m (hQ:mapV 7 aZQ (Phi2_V m)≠0),SplitsK K (divHom 7 (mapV 7 aZQ (Phi2_V m)) hQ))
  (hsplitF1:SplitsK K (divHom 7 (mapV 7 aZQ (∑ m,c1 m•Phi2_V m)) hFQ1))
  (hsplit2:∀ k (hQ:mapV 4 aZQ (A2_V k)≠0),SplitsK K (divHom 4 (mapV 4 aZQ (A2_V k)) hQ))
  (hsplitF2:SplitsK K (divHom 4 (mapV 4 aZQ (∑ k,c2 k•A2_V k)) hFQ2)) :
  ptPlace (mapPt (Rat.castHom K) P)∉(mapDiv (Rat.castHom K) (T2Div (single (ptPlace P) 1))).support/\ptPlace (P0_pt K)∉(mapDiv (Rat.castHom K) (T2Div (single (ptPlace P) 1))).support/\pairS R (mapPt (Rat.castHom K) P) (mapDiv (Rat.castHom K) (T2Div (single (ptPlace P) 1)))-pairS R (P0_pt K) (mapDiv (Rat.castHom K) (T2Div (single (ptPlace P) 1))) =
    pairS R (mapPt (Rat.castHom K) P) (mapDiv (Rat.castHom K) (fixA1-fixA2)):=by
  let ιK:=Rat.castHom K;let iR:=algebraMap R K;let L:=AlgCl K;let ιL:K →+* L:=algebraMap K L;let x:=iR p.x;let y:=iR p.y;let z:=iR p.z;have hQ_K:=map_qfPoly_zero iR p.hQ
  have hW_K:t2DenW x y z≠0:=by
    rcases Quotient.exists_rep P with ⟨t,rfl⟩;rcases mkPt_eq_iff.mp p.hmk with ⟨c,_,hcx,hcy,hcz⟩;intro h0
    have hsc:t2DenW (ιK t.x) (ιK t.y) (ιK t.z)=c^4*t2DenW x y z:=by rw[hcx,hcy,hcz,t2DenW_homog]
    rw[h0,mul_zero,←map_t2DenW] at hsc;exact t2DenW_ne_zero_rat t.hne t.hQ (ιK.injective (hsc.trans (map_zero _).symm))
  have hneL:ιL x≠0\/ιL y≠0\/ιL z≠0:=by
    rcases p.hneK with h | h | h;exact Or.inl ((map_ne_zero_iff ιL ιL.injective).mpr h)
    exact Or.inr (Or.inl ((map_ne_zero_iff ιL ιL.injective).mpr h));exact Or.inr (Or.inr ((map_ne_zero_iff ιL ιL.injective).mpr h))
  have hQL:=map_qfPoly_zero ιL hQ_K;have hchow:=evalDiv_T2Place_chowW (L:=L) hneL hQL (by rw[←map_t2DenW];exact (map_ne_zero_iff ιL ιL.injective).mpr hW_K)
  have hT2_eq:mapDiv (Rat.castHom L) (T2Div (single (ptPlace P) 1))=T2Place (ptPlace (mkPt (ιL x) (ιL y) (ιL z) hneL hQL)):=by
    rw[T2Div_single_one,mapDiv_T2Place,show mapPt (Rat.castHom L) P=mkPt (ιL x) (ιL y) (ιL z) hneL hQL by rw[←(Subsingleton.elim _ _:ιL.comp ιK=Rat.castHom L),mapPt_comp,p.hmk];rfl]
  let H:MvPolynomial (Fin 3) K:=t2ChowW (X 0) (X 1-X 0) (X 2-X 0) (C x) (C y) (C z)
  have hH1:aeval ![C z*X (1:Fin 3)-C y*X 2,-C z*X 0+C x*X 2,C y*X 0-C x*X 1] H =
      ∑ m:Fin 10,monomial (toExp3 (e3Tup m)) (iR (evalV 7 (mapV 7 (iZR R) (Phi2_V m)) p.x p.y p.z)):=by
    have h1:=evalV_Phi2_sum (R:=MvPolynomial (Fin 3) K) (x:=C x) (y:=C y) (z:=C z) (map_qfPoly_zero C hQ_K) (X 0) (X 1) (X 2)
    have h2:aeval ![C z*X (1:Fin 3)-C y*X 2,-C z*X 0+C x*X 2,C y*X 0-C x*X 1] H =
        t2ChowW (C z*X 1-C y*X 2) (-C z*X 0-C z*X 1+(C x+C y)*X 2) (C y*X 0+(-C x-C z)*X 1+C y*X 2) (C x) (C y) (C z):=by
      change (aeval _).toRingHom H=_;dsimp only[H];rw[map_t2ChowW];simp only[AlgHom.toRingHom_eq_coe,RingHom.coe_coe,map_sub,aeval_X,aeval_C,algebraMap_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons];congr 1 <;> ring
    rw[h2,←h1];refine sum_congr rfl fun m _=>?_
    rw[show evalV 7 (mapV 7 (iZR (MvPolynomial (Fin 3) K)) (Phi2_V m)) (C x) (C y) (C z)=C (iR (evalV 7 (mapV 7 (iZR R) (Phi2_V m)) p.x p.y p.z)) by simp[evalV,mapV,x,y,z]]
    fin_cases m <;> simp[mon3,e3Tup,monomial_toExp3,mul_assoc,mul_comm]
  have hH2:aeval ![0,X (0:Fin 2),X 1] H=∑ k:Fin 4,monomial (e2Pow 3 k) (iR (evalV 4 (mapV 4 (iZR R) (A2_V k)) p.x p.y p.z)):=by
    have h1:=evalV_A2_sum (R:=MvPolynomial (Fin 2) K) (C x) (C y) (C z) (X 0) (X 1)
    have h2:aeval ![0,X (0:Fin 2),X 1] H=t2ChowW 0 (X 0) (X 1) (C x) (C y) (C z):=by
      change (aeval _).toRingHom H=_;dsimp only[H];rw[map_t2ChowW];simp only[AlgHom.toRingHom_eq_coe,RingHom.coe_coe,map_sub,aeval_X,aeval_C,algebraMap_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,sub_zero]
    rw[h2,←h1];refine sum_congr rfl fun k _=>?_
    rw[show evalV 4 (mapV 4 (iZR (MvPolynomial (Fin 2) K)) (A2_V k)) (C x) (C y) (C z)=C (iR (evalV 4 (mapV 4 (iZR R) (A2_V k)) p.x p.y p.z)) by simp[evalV,mapV,x,y,z],monomial_e2Pow]
  have hnot:=not_mem_fix_of_notKnownRatPt hNK
  exact pairS_sub_of_chow_families q hq_mem p (T2Div_nonneg (single_nonneg.mpr (by norm_num))) (n:=3) (by decide)
    (by rw[degDiv_T2Div,degDiv_single,placeDeg_ptPlace];norm_num) hsplitD (t2DenW x y z) hW_K H (hT2_eq.symm▸hchow.1)
    (fun a b c hL hd=>by rw[hT2_eq,hchow.2 (ιL a) (ιL b) (ιL c) hL (hT2_eq▸hd),show MvPolynomial.eval ![a,b,c] H=t2ChowW a (b-a) (c-a) x y z by dsimp only[H];rw[map_t2ChowW];simp,map_div₀,map_t2ChowW,map_t2DenW,map_sub,map_sub])
    Phi2_V fixA1 fixA1_nonneg hnot.1 fixA1_le_Phi2 c1 hFq1 hFQ1 hfix1_F hnot1 hsplit1 hsplitF1 (fun m=>toExp3 (e3Tup m)) e3_inj hH1
    A2_V fixA2 fixA2_nonneg hnot.2.1 fixA2_le_A2 c2 hFq2 hFQ2 hfix2_F hnot2 hsplit2 hsplitF2 (e2Pow 3) (e2Pow_inj 3) hH2
private lemma pairS_sub_T3DivPt (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)]
  {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [Fact ((13:ResidueField R)≠0)]
  (hq_mem:(q:R)∈maximalIdeal R) {P:QfPoint ℚ} (hNK:NotKnownRatPt P) (p:PrimPt R (mapPt (Rat.castHom K) P))
  (c1:Fin 15->ℤ) (hFq1:mapV 9 (iZR (ZMod q)) (∑ m,c1 m•Phi3_V m)≠0) (hFQ1:mapV 9 aZQ (∑ m,c1 m•Phi3_V m)≠0)
  (hfix1_F:fixB1<= divHom 9 (mapV 9 aZQ (∑ m,c1 m•Phi3_V m)) hFQ1)
  (hnot1:ptPlace (redPt_ZMod q P)∉(redDiv_ZMod q (divHom 9 (mapV 9 aZQ (∑ m,c1 m•Phi3_V m)) hFQ1-fixB1)).support)
  (c2:Fin 5->ℤ) (hFq2:mapV 5 (iZR (ZMod q)) (∑ k,c2 k•B2_V k)≠0) (hFQ2:mapV 5 aZQ (∑ k,c2 k•B2_V k)≠0)
  (hfix2_F:fixB2<= divHom 5 (mapV 5 aZQ (∑ k,c2 k•B2_V k)) hFQ2)
  (hnot2:ptPlace (redPt_ZMod q P)∉(redDiv_ZMod q (divHom 5 (mapV 5 aZQ (∑ k,c2 k•B2_V k)) hFQ2-fixB2)).support)
  (hsplitD:SplitsK K (T3DivPt P))
  (hsplit1:∀ m (hQ:mapV 9 aZQ (Phi3_V m)≠0),SplitsK K (divHom 9 (mapV 9 aZQ (Phi3_V m)) hQ))
  (hsplitF1:SplitsK K (divHom 9 (mapV 9 aZQ (∑ m,c1 m•Phi3_V m)) hFQ1))
  (hsplit2:∀ k (hQ:mapV 5 aZQ (B2_V k)≠0),SplitsK K (divHom 5 (mapV 5 aZQ (B2_V k)) hQ))
  (hsplitF2:SplitsK K (divHom 5 (mapV 5 aZQ (∑ k,c2 k•B2_V k)) hFQ2)) :
  ptPlace (mapPt (Rat.castHom K) P)∉(mapDiv (Rat.castHom K) (T3DivPt P)).support/\ptPlace (P0_pt K)∉(mapDiv (Rat.castHom K) (T3DivPt P)).support/\pairS R (mapPt (Rat.castHom K) P) (mapDiv (Rat.castHom K) (T3DivPt P))-pairS R (P0_pt K) (mapDiv (Rat.castHom K) (T3DivPt P)) =
    pairS R (mapPt (Rat.castHom K) P) (mapDiv (Rat.castHom K) (fixB1-fixB2)):=by
  let ιK:=Rat.castHom K;let iR:=algebraMap R K;let L:=AlgCl K;let ιL:K →+* L:=algebraMap K L;let x:=iR p.x;let y:=iR p.y;let z:=iR p.z;have hQ_K:=map_qfPoly_zero iR p.hQ;rcases Quotient.exists_rep P with ⟨t,rfl⟩;rcases mkPt_eq_iff.mp p.hmk with ⟨c,hc,hcx,hcy,hcz⟩
  have hW_K:t3DenW x y z≠0:=fun h0=>by
    have hsc:t3DenW (ιK t.x) (ιK t.y) (ιK t.z)=c^5*t3DenW x y z:=by rw[hcx,hcy,hcz];exact evalDeg5_homog _ c x y z
    rw[h0,mul_zero,←map_t3DenW] at hsc;exact t3DenW_ne_zero_rat t.hne t.hQ (ιK.injective (hsc.trans (map_zero _).symm))
  let L0:=AlgCl ℚ;let ι0L:L0 →+* L:=(IsAlgClosed.lift (R:=ℚ) (S:=L0) (M:=L)).toRingHom;have hcomp0:ι0L.comp (Rat.castHom L0)=Rat.castHom L:=Subsingleton.elim _ _;have hchow0:=evalDiv_T3DivPt_chowW t.hne t.hQ
  have hdisj111:Disjoint (divHom 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero).support (mapDiv (Rat.castHom L) (T3DivPt (mkPt t.x t.y t.z t.hne t.hQ))).support:=by
    rw[←hcomp0,mapDiv_comp,show divHom 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero=mapDiv ι0L (divHom 1 (linFormV1 (1:L0) 1 1) linFormV1_111_ne_zero) by rw[mapDiv_divHom];exact (dHc _ linFormV1_111_ne_zero (by simp[mapV_linFormV1])).symm]
    exact disjoint_mapDiv_eff ι0L (divHom_nonneg 1 _ _) (mapDiv_nonneg _ (T3DivPt_nonneg _)) hchow0.1
  let H:MvPolynomial (Fin 3) K:=t3ChowW (X 0) (X 1-X 0) (X 2-X 0) (C x) (C y) (C z);have hH_eval:∀ a b c0:K,MvPolynomial.eval ![a,b,c0] H=t3ChowW a (b-a) (c0-a) x y z:=fun a b c0=>by dsimp only[H];rw[map_t3ChowW];simp
  have hchowL:∀ (a b c0:K) (hL:linFormV1 (ιL a) (ιL b) (ιL c0)≠0),Disjoint (divHom 1 (linFormV1 (ιL a) (ιL b) (ιL c0)) hL).support (mapDiv (Rat.castHom L) (T3DivPt (mkPt t.x t.y t.z t.hne t.hQ))).support->evalDiv (toFuncFieldUnit 1 (linFormV1 (ιL a) (ιL b) (ιL c0)) hL/toFuncFieldUnit 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero)
        (mapDiv (Rat.castHom L) (T3DivPt (mkPt t.x t.y t.z t.hne t.hQ)))=ιL (MvPolynomial.eval ![a,b,c0] H/t3DenW x y z):=by
    obtain ⟨Qs0,hQs0⟩:=effDiv_eq_sum_fin_of_split (mapDiv_nonneg (Rat.castHom L0) (T3DivPt_nonneg (mkPt t.x t.y t.z t.hne t.hQ))) (fun v _=>Stage3.exists_ptPlace_of_isAlgClosed v)
    have hdeg4:(degDiv (mapDiv (Rat.castHom L0) (T3DivPt (mkPt t.x t.y t.z t.hne t.hQ)))).toNat=4:=by rw[degDiv_mapDiv,degDiv_T3DivPt];rfl
    let Q4:Fin 4->QfPoint L0:=fun i=>Qs0 (i.cast hdeg4.symm)
    have hD0_sum:mapDiv (Rat.castHom L0) (T3DivPt (mkPt t.x t.y t.z t.hne t.hQ))=∑ i:Fin 4,single (ptPlace (Q4 i)) (1:ℤ):=by rw[hQs0];exact (Fintype.sum_equiv (finCongr hdeg4.symm) _ _ fun _=>rfl).symm
    choose reps hreps using fun i:Fin 4=>Quotient.exists_rep (Q4 i)
    let x0:Fin 4->L0:=fun i=>(reps i).x;let y0:Fin 4->L0:=fun i=>(reps i).y;let z0:Fin 4->L0:=fun i=>(reps i).z
    have h111_0:∀ i:Fin 4,x0 i+y0 i+z0 i≠0:=fun i h0 =>
      Finset.disjoint_left.mp hchow0.1 (by rw[←hreps i];exact ptPlace_mem_support_divHom_of_evalV_zero linFormV1_111_ne_zero (by rw[evalV_linFormV1 _ _ _ _ _ _ (reps i).hQ];simpa[x0,y0,z0] using h0))
        (hD0_sum▸mem_supp_sum_single Q4 i)
    have hden0:t3DenW (Rat.castHom L0 t.x) (Rat.castHom L0 t.y) (Rat.castHom L0 t.z)≠0:=by
      rw[←map_t3DenW];exact (map_ne_zero_iff (Rat.castHom L0) (Rat.castHom L0).injective).mpr (t3DenW_ne_zero_rat t.hne t.hQ)
    let H0:MvPolynomial (Fin 3) L0:=t3ChowW (X 0) (X 1-X 0) (X 2-X 0) (C (Rat.castHom L0 t.x)) (C (Rat.castHom L0 t.y)) (C (Rat.castHom L0 t.z))
    have hpoly0:C (t3DenW (Rat.castHom L0 t.x) (Rat.castHom L0 t.y) (Rat.castHom L0 t.z))*(∏ i:Fin 4,(X 0*C (x0 i)+X 1*C (y0 i)+X 2*C (z0 i)))=C (∏ i:Fin 4,(x0 i+y0 i+z0 i))*H0:=by
      refine chow_poly_eq_of_eval x0 y0 z0 (fun i=>(reps i).hne) h111_0 _ hden0 H0 fun a b c0 hall=>?_
      have hL0:linFormV1 a b c0≠0:=lin_ne_zero_of_coords (by by_contra h0;push Not at h0;exact hall 0 (by simp[h0.1,h0.2.1,h0.2.2]))
      have hdisj0:Disjoint (divHom 1 (linFormV1 a b c0) hL0).support (mapDiv (Rat.castHom L0) (T3DivPt (mkPt t.x t.y t.z t.hne t.hQ))).support:=by
        rw[hD0_sum];refine Finset.disjoint_right.mpr fun v hv=>?_;rcases ex_of_mem_supp_sum_single hv with ⟨i,_,rfl⟩
        rw[notMem_support_iff,←hreps i];refine le_antisymm (not_lt.mp fun hp=>hall i ?_) (divHom_nonneg 1 _ hL0 _)
        have hev:=(divHom_ptPlace_pos_iff 1 _ hL0 _ _ _ _ _).mp hp;rwa[evalV_linFormV1 _ _ _ _ _ _ (reps i).hQ] at hev
      rw[show MvPolynomial.eval ![a,b,c0] H0=t3ChowW a (b-a) (c0-a) (Rat.castHom L0 t.x) (Rat.castHom L0 t.y) (Rat.castHom L0 t.z) by dsimp only[H0];rw[map_t3ChowW];simp,←hchow0.2 a b c0 hL0 hdisj0,hD0_sum]
      let u0:=toFuncFieldUnit 1 (linFormV1 a b c0) hL0/toFuncFieldUnit 1 (linFormV1 (1:L0) 1 1) linFormV1_111_ne_zero;rw[evalDiv_sum_single_lin u0 Q4 (fun i=>ordAt_div_zero_of_disj hL0 linFormV1_111_ne_zero hdisj0 hchow0.1 (hD0_sum▸mem_supp_sum_single Q4 i))]
      refine prod_congr rfl fun i _=>?_
      rw[show Q4 i=mkPt (x0 i) (y0 i) (z0 i) (reps i).hne (reps i).hQ from (hreps i).symm];dsimp only[u0];rw[Units.val_div_eq_div_val];change _=normRes _ (toFuncField 1 _/toFuncField 1 _);rw[normRes_ptPlace_divHomRatio _ _ (reps i).hne (reps i).hQ (by rw[evalV_linFormV1 _ _ _ _ _ _ (reps i).hQ];simpa[x0,y0,z0] using h111_0 i),evalV_linFormV1 _ _ _ _ _ _ (reps i).hQ,evalV_linFormV1 _ _ _ _ _ _ (reps i).hQ];simp[x0,y0,z0]
    intro a b c0 hL hdisj
    have hDL_sum:mapDiv (Rat.castHom L) (T3DivPt (mkPt t.x t.y t.z t.hne t.hQ))=∑ i:Fin 4,single (ptPlace (mapPt ι0L (Q4 i))) (1:ℤ):=by
      rw[←hcomp0,mapDiv_comp,hD0_sum,map_sum];exact sum_congr rfl fun i _=>mapDiv_ptPlace ι0L (Q4 i)
    let u:=toFuncFieldUnit 1 (linFormV1 (ιL a) (ιL b) (ιL c0)) hL/toFuncFieldUnit 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero
    have hev_sum:evalDiv u (mapDiv (Rat.castHom L) (T3DivPt (mkPt t.x t.y t.z t.hne t.hQ)))=∏ i:Fin 4,((ιL a*ι0L (x0 i)+ιL b*ι0L (y0 i)+ιL c0*ι0L (z0 i))/(ι0L (x0 i)+ι0L (y0 i)+ι0L (z0 i))):=by
      rw[hDL_sum,evalDiv_sum_single_lin u (fun i=>mapPt ι0L (Q4 i)) (fun i=>ordAt_div_zero_of_disj hL linFormV1_111_ne_zero hdisj hdisj111 (hDL_sum▸mem_supp_sum_single _ i))]
      refine prod_congr rfl fun i _=>?_
      have hneL0:ι0L (x0 i)≠0\/ι0L (y0 i)≠0\/ι0L (z0 i)≠0:=by rcases (reps i).hne with h | h | h;exact Or.inl ((map_ne_zero_iff ι0L ι0L.injective).mpr h);exact Or.inr (Or.inl ((map_ne_zero_iff ι0L ι0L.injective).mpr h));exact Or.inr (Or.inr ((map_ne_zero_iff ι0L ι0L.injective).mpr h))
      have hQL0:=map_qfPoly_zero ι0L (reps i).hQ;rw[show mapPt ι0L (Q4 i)=mkPt (ι0L (x0 i)) (ι0L (y0 i)) (ι0L (z0 i)) hneL0 hQL0 from (congrArg (mapPt ι0L) (hreps i).symm).trans rfl];dsimp only[u];rw[Units.val_div_eq_div_val];change normRes _ (toFuncField 1 _/toFuncField 1 _)=_
      rw[normRes_ptPlace_divHomRatio _ _ hneL0 hQL0 (by rw[evalV_linFormV1 _ _ _ _ _ _ hQL0];simpa[←map_add] using (map_ne_zero_iff ι0L ι0L.injective).mpr (h111_0 i)),evalV_linFormV1 _ _ _ _ _ _ hQL0,evalV_linFormV1 _ _ _ _ _ _ hQL0];simp[x0,y0,z0]
    have hev0:=congrArg (MvPolynomial.eval₂Hom ι0L ![ιL a,ιL b,ιL c0]) hpoly0;simp only[map_mul,map_prod,map_add,MvPolynomial.coe_eval₂Hom,eval₂_C,eval₂_X,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] at hev0;have hcompKL:ιL.comp ιK=Rat.castHom L:=Subsingleton.elim _ _;have htx:ι0L (Rat.castHom L0 t.x)=ιL c*ιL x:=by rw[←RingHom.comp_apply,hcomp0,←hcompKL,RingHom.comp_apply,hcx,map_mul]
    have hty:ι0L (Rat.castHom L0 t.y)=ιL c*ιL y:=by rw[←RingHom.comp_apply,hcomp0,←hcompKL,RingHom.comp_apply,hcy,map_mul]
    have htz:ι0L (Rat.castHom L0 t.z)=ιL c*ιL z:=by rw[←RingHom.comp_apply,hcomp0,←hcompKL,RingHom.comp_apply,hcz,map_mul]
    have hRHS_ev:MvPolynomial.eval₂ ι0L ![ιL a,ιL b,ιL c0] H0=ιL (c^5*MvPolynomial.eval ![a,b,c0] H):=by
      change MvPolynomial.eval₂Hom ι0L ![ιL a,ιL b,ιL c0] H0=_;rw[hH_eval,map_mul,map_pow,map_t3ChowW ιL,map_sub,map_sub];dsimp only[H0];rw[map_t3ChowW (MvPolynomial.eval₂Hom ι0L ![ιL a,ιL b,ιL c0])];simp only[map_sub,MvPolynomial.coe_eval₂Hom,eval₂_C,eval₂_X,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,htx,hty,htz,t3ChowW,evalDeg5_homog];ring
    have hden_ev:ι0L (t3DenW (Rat.castHom L0 t.x) (Rat.castHom L0 t.y) (Rat.castHom L0 t.z))=ιL (c^5*t3DenW x y z):=by
      rw[map_t3DenW,htx,hty,htz,map_mul,map_pow,map_t3DenW];exact evalDeg5_homog _ _ _ _ _
    rw[hev_sum,Finset.prod_div_distrib,map_div₀,div_eq_div_iff (prod_ne_zero_iff.mpr fun i _=>by simpa[←map_add] using (map_ne_zero_iff ι0L ι0L.injective).mpr (h111_0 i)) ((map_ne_zero_iff ιL ιL.injective).mpr hW_K)]
    apply mul_left_cancel₀ (pow_ne_zero 5 ((map_ne_zero_iff ιL ιL.injective).mpr hc));rw[hRHS_ev,hden_ev,map_mul,map_mul,map_pow] at hev0;linear_combination hev0
  have hH1:aeval ![C z*X (1:Fin 3)-C y*X 2,-C z*X 0+C x*X 2,C y*X 0-C x*X 1] H =
      ∑ m:Fin 15,monomial (toExp3 (e4Tup m)) (iR (evalV 9 (mapV 9 (iZR R) (Phi3_V m)) p.x p.y p.z)):=by
    have h1:=evalV_Phi3_sum (R:=MvPolynomial (Fin 3) K) (x:=C x) (y:=C y) (z:=C z) (map_qfPoly_zero C hQ_K) (X 0) (X 1) (X 2)
    have h2:aeval ![C z*X (1:Fin 3)-C y*X 2,-C z*X 0+C x*X 2,C y*X 0-C x*X 1] H =
        t3ChowW (C z*X 1-C y*X 2) (-C z*X 0-C z*X 1+(C x+C y)*X 2) (C y*X 0+(-C x-C z)*X 1+C y*X 2) (C x) (C y) (C z):=by
      change (aeval _).toRingHom H=_;dsimp only[H];rw[map_t3ChowW];simp only[AlgHom.toRingHom_eq_coe,RingHom.coe_coe,map_sub,aeval_X,aeval_C,algebraMap_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons];congr 1 <;> ring
    rw[h2,←h1];refine sum_congr rfl fun m _=>?_
    rw[show evalV 9 (mapV 9 (iZR (MvPolynomial (Fin 3) K)) (Phi3_V m)) (C x) (C y) (C z)=C (iR (evalV 9 (mapV 9 (iZR R) (Phi3_V m)) p.x p.y p.z)) by simp[evalV,mapV,x,y,z]]
    fin_cases m <;> simp[mon4,e4Tup,monomial_toExp3,mul_assoc,mul_comm]
  have hH2:aeval ![0,X (0:Fin 2),X 1] H=∑ k:Fin 5,monomial (e2Pow 4 k) (iR (evalV 5 (mapV 5 (iZR R) (B2_V k)) p.x p.y p.z)):=by
    have h1:=evalV_B2_sum (R:=MvPolynomial (Fin 2) K) (C x) (C y) (C z) (X 0) (X 1)
    have h2:aeval ![0,X (0:Fin 2),X 1] H=t3ChowW 0 (X 0) (X 1) (C x) (C y) (C z):=by
      change (aeval _).toRingHom H=_;dsimp only[H];rw[map_t3ChowW];simp only[AlgHom.toRingHom_eq_coe,RingHom.coe_coe,map_sub,aeval_X,aeval_C,algebraMap_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,sub_zero]
    rw[h2,←h1];refine sum_congr rfl fun k _=>?_
    rw[show evalV 5 (mapV 5 (iZR (MvPolynomial (Fin 2) K)) (B2_V k)) (C x) (C y) (C z)=C (iR (evalV 5 (mapV 5 (iZR R) (B2_V k)) p.x p.y p.z)) by simp[evalV,mapV,x,y,z],monomial_e2Pow]
  have hnot:=not_mem_fix_of_notKnownRatPt hNK
  exact pairS_sub_of_chow_families q hq_mem p (T3DivPt_nonneg _) (n:=4) (by decide) (by rw[degDiv_T3DivPt];rfl) hsplitD (t3DenW x y z) hW_K H hdisj111 hchowL
    Phi3_V fixB1 fixB1_nonneg hnot.2.2.1 fixB1_le_Phi3 c1 hFq1 hFQ1 hfix1_F hnot1 hsplit1 hsplitF1 (fun m=>toExp3 (e4Tup m)) e4_inj hH1
    B2_V fixB2 fixB2_nonneg hnot.2.2.2 fixB2_le_B2 c2 hFq2 hFQ2 hfix2_F hnot2 hsplit2 hsplitF2 (e2Pow 4) (e2Pow_inj 4) hH2
private lemma exists_moving_forms_ZMod (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)] (E:Div0 ℚ) (S:Finset (Place (ZMod q))) :
  ∃ (d:ℕ) (g0 h0:V d ℤ) (_:mapV d (iZR (ZMod q)) g0≠0) (_:mapV d (iZR (ZMod q)) h0≠0)
    (hgQ:mapV d aZQ g0≠0) (hhQ:mapV d aZQ h0≠0),divNegPart E.1<= divHom d (mapV d aZQ g0) hgQ/\divPosPart E.1<= divHom d (mapV d aZQ h0) hhQ/\Disjoint (redDiv_ZMod q (divHom d (mapV d aZQ g0) hgQ-divNegPart E.1)).support S/\Disjoint (redDiv_ZMod q (divHom d (mapV d aZQ h0) hhQ-divPosPart E.1)).support S:=by
  let φ:ℤ →+* ZMod q:=iZR (ZMod q);let Ep:=divPosPart E.1;let En:=divNegPart E.1;have hEp_nn:=divPosPart_nonneg E.1;have hEn_nn:=divNegPart_nonneg E.1;have hdeg_eq:degDiv Ep=degDiv En:=by have h0:degDiv E.1=0:=E.2;rw[←divPosPart_sub_divNegPart E.1,map_sub] at h0;dsimp only[Ep,En];omega
  let d:ℕ:=(degDiv Ep).toNat+(∑ v∈S,placeDeg v)+7;have hEp_d:=degDiv_nonneg_of_nonneg hEp_nn;have hEn_d:=degDiv_nonneg_of_nonneg hEn_nn;obtain ⟨gb,hgb_ne,hgb_mem,hgb_av⟩:=Stage3.exists_avoiding_homSpace (redDiv_ZMod_nonneg q hEn_nn) S d (by rw[redDiv_ZMod,degDiv_specDiv (R:=ℤ) φ En,←hdeg_eq];dsimp only[d];omega)
  obtain ⟨hb,hhb_ne,hhb_mem,hhb_av⟩:=Stage3.exists_avoiding_homSpace (redDiv_ZMod_nonneg q hEp_nn) S d (by rw[redDiv_ZMod,degDiv_specDiv (R:=ℤ) φ Ep];dsimp only[d];omega)
  have hsp_n:specSubspace ℤ φ d (homSpace d En)=homSpace d (redDiv_ZMod q En):=by
    rw[redDiv_ZMod,specDiv_of_nonneg (R:=ℤ) φ hEn_nn];exact specSubspace_homSpace_eq (R:=ℤ) φ hEn_nn (by dsimp only[d];rw[show degDiv (divPosPart E.1)=degDiv (divNegPart E.1) from hdeg_eq];omega)
  have hsp_p:specSubspace ℤ φ d (homSpace d Ep)=homSpace d (redDiv_ZMod q Ep):=by
    rw[redDiv_ZMod,specDiv_of_nonneg (R:=ℤ) φ hEp_nn];exact specSubspace_homSpace_eq (R:=ℤ) φ hEp_nn (by dsimp only[d,Ep];omega)
  obtain ⟨g0,hg0_hom,hg0_red⟩:=exists_lift_specSubspace_ZMod q (homSpace d En) (hsp_n.symm▸hgb_mem);obtain ⟨h0,hh0_hom,hh0_red⟩:=exists_lift_specSubspace_ZMod q (homSpace d Ep) (hsp_p.symm▸hhb_mem);have hg_bar:mapV d φ g0≠0:=hg0_red.symm▸hgb_ne;have hh_bar:mapV d φ h0≠0:=hh0_red.symm▸hhb_ne;have hgQ:mapV d aZQ g0≠0:=fun h=>hg_bar (by ext m;have hm:=congrFun h m;simp[mapV] at hm ⊢;rw[hm];exact Int.cast_zero)
  have hhQ:mapV d aZQ h0≠0:=fun h=>hh_bar (by ext m;have hm:=congrFun h m;simp[mapV] at hm ⊢;rw[hm];exact Int.cast_zero)
  refine ⟨d,g0,h0,hg_bar,hh_bar,hgQ,hhQ,(mem_homSpace_iff.mp hg0_hom) hgQ,(mem_homSpace_iff.mp hh0_hom) hhQ,Finset.disjoint_right.mpr fun v hv=>by rw[notMem_support_iff,redDiv_ZMod,map_sub,specDiv_divHom_primitive (R:=ℤ) φ g0 hg_bar,dHc hg_bar hgb_ne hg0_red];exact hgb_av v hv,Finset.disjoint_right.mpr fun v hv=>by rw[notMem_support_iff,redDiv_ZMod,map_sub,specDiv_divHom_primitive (R:=ℤ) φ h0 hh_bar,dHc hh_bar hhb_ne hh0_red];exact hhb_av v hv⟩
private lemma valK_evalDiv_ptDiff {P:QfPoint ℚ} {d:ℕ} {g0 h0:V d ℤ}
  {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]
  (hgQ:mapV d aZQ g0≠0) (hhQ:mapV d aZQ h0≠0)
  (hgK:mapV d (algebraMap R K) (mapV d (iZR R) g0)≠0) (hhK:mapV d (algebraMap R K) (mapV d (iZR R) h0)≠0)
  (hgRK:mapV d (algebraMap R K) (mapV d (iZR R) g0)=mapV d (Rat.castHom K) (mapV d aZQ g0))
  (hhRK:mapV d (algebraMap R K) (mapV d (iZR R) h0)=mapV d (Rat.castHom K) (mapV d aZQ h0))
  (hdisj_fD:Disjoint (divFuncRaw (toFuncFieldUnit d (mapV d aZQ g0) hgQ/toFuncFieldUnit d (mapV d aZQ h0) hhQ)).support (ptDiff P (P0_pt ℚ)).1.support)
  (p:PrimPt R (mapPt (Rat.castHom K) P)) (p0:PrimPt R (P0_pt K))
  (hgp:evalV d (mapV d (iZR R) g0) p.x p.y p.z≠0) (hhp:evalV d (mapV d (iZR R) h0) p.x p.y p.z≠0)
  (hgp0:evalV d (mapV d (iZR R) g0) p0.x p0.y p0.z≠0) (hhp0:evalV d (mapV d (iZR R) h0) p0.x p0.y p0.z≠0) :
  valK R (Rat.castHom K (evalDiv (toFuncFieldUnit d (mapV d aZQ g0) hgQ/toFuncFieldUnit d (mapV d aZQ h0) hhQ) (ptDiff P (P0_pt ℚ)).1)) =
    (valK R (algebraMap R K (evalV d (mapV d (iZR R) g0) p.x p.y p.z))-valK R (algebraMap R K (evalV d (mapV d (iZR R) h0) p.x p.y p.z)))-(valK R (algebraMap R K (evalV d (mapV d (iZR R) g0) p0.x p0.y p0.z))-valK R (algebraMap R K (evalV d (mapV d (iZR R) h0) p0.x p0.y p0.z))):=by
  let ιK:=Rat.castHom K;let iR:=algebraMap R K;let PK:=mapPt ιK P;let f:(QfFuncField ℚ)ˣ:=toFuncFieldUnit d (mapV d aZQ g0) hgQ/toFuncFieldUnit d (mapV d aZQ h0) hhQ
  have hmap_f:mapFuncFieldUnit ιK f=toFuncFieldUnit d (mapV d iR (mapV d (iZR R) g0)) hgK/toFuncFieldUnit d (mapV d iR (mapV d (iZR R) h0)) hhK:=by
    dsimp only[f];rw[map_div];congr 1
    · apply Units.ext;change mapFuncField ιK (toFuncField d _)=_;rw[mapFuncField_toFuncField];exact congrArg (toFuncField d) hgRK.symm
    · apply Units.ext;change mapFuncField ιK (toFuncField d _)=_;rw[mapFuncField_toFuncField];exact congrArg (toFuncField d) hhRK.symm
  have hord1:∀ {Q:QfPoint K} (q':PrimPt R Q),evalV d (mapV d (iZR R) g0) q'.x q'.y q'.z≠0->evalV d (mapV d (iZR R) h0) q'.x q'.y q'.z≠0->ordAt (ptPlace Q) (mapFuncFieldUnit ιK f)=0:=fun {Q} q' hg' hh'=>by
    rw[hmap_f,ordAt_div];have hg0':divHom d (mapV d iR (mapV d (iZR R) g0)) hgK (ptPlace Q)=0:=le_antisymm (not_lt.mp fun hp=>aM_ne (K:=K) hg' (by rw[q'.hmk] at hp;rw[evalV_mapV];exact (divHom_ptPlace_pos_iff d _ hgK _ _ _ q'.hneK (map_qfPoly_zero iR q'.hQ)).mp hp)) (divHom_nonneg d _ _ _)
    have hh0':divHom d (mapV d iR (mapV d (iZR R) h0)) hhK (ptPlace Q)=0:=le_antisymm (not_lt.mp fun hp=>aM_ne (K:=K) hh' (by rw[q'.hmk] at hp;rw[evalV_mapV];exact (divHom_ptPlace_pos_iff d _ hhK _ _ _ q'.hneK (map_qfPoly_zero iR q'.hQ)).mp hp)) (divHom_nonneg d _ _ _)
    simp only[divHom,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,divFuncRaw_apply] at hg0' hh0';omega
  have hord_P0:∀ v∈(single (ptPlace (P0_pt K)) (1:ℤ)).support,ordAt v (mapFuncFieldUnit ιK f)=0:=fun v hv=>by rw[Finset.mem_singleton.mp (support_single_subset hv)];exact hord1 p0 hgp0 hhp0
  have hev1:∀ {Q:QfPoint K} (q':PrimPt R Q),evalV d (mapV d (iZR R) h0) q'.x q'.y q'.z≠0->evalDiv (mapFuncFieldUnit ιK f) (single (ptPlace Q) 1)=iR (evalV d (mapV d (iZR R) g0) q'.x q'.y q'.z)/iR (evalV d (mapV d (iZR R) h0) q'.x q'.y q'.z):=fun q' hh'=>by
    rw[evalDiv,Finset.prod_subset support_single_subset (fun v _ hv=>by rw[notMem_support_iff.mp hv,zpow_zero]),Finset.prod_singleton,single_eq_same,zpow_one,hmap_f,Units.val_div_eq_div_val]
    change normRes _ (toFuncField d _/toFuncField d _)=_;rw[normRes_primPt_divHomRatio _ _ q' (by rw[←evalV_mapV];exact aM_ne hh'),←evalV_mapV,←evalV_mapV]
  have hev_rat:ιK (evalDiv f (ptDiff P (P0_pt ℚ)).1)=(iR (evalV d (mapV d (iZR R) g0) p.x p.y p.z)/iR (evalV d (mapV d (iZR R) h0) p.x p.y p.z)) /
      (iR (evalV d (mapV d (iZR R) g0) p0.x p0.y p0.z)/iR (evalV d (mapV d (iZR R) h0) p0.x p0.y p0.z)):=by
    rw[←evalDiv_mapDiv ιK f hdisj_fD,show mapDiv ιK (ptDiff P (P0_pt ℚ)).1=single (ptPlace PK) 1-single (ptPlace (P0_pt K)) 1 by simp[ptDiff,map_sub,mapDiv_ptPlace,mapPt_P0,PK],sub_eq_add_neg,evalDiv_add _ (fun v hv=>by rw[Finset.mem_singleton.mp (support_single_subset hv)];exact hord1 p hgp hhp) (fun v hv=>hord_P0 v (by simpa using hv)),evalDiv_neg_right _ hord_P0,←div_eq_mul_inv,hev1 p hhp,hev1 p0 hhp0]
  rw[hev_rat,valK_div R (div_ne_zero (aM_ne hgp) (aM_ne hhp)) (div_ne_zero (aM_ne hgp0) (aM_ne hhp0)),valK_div R (aM_ne hgp) (aM_ne hhp),valK_div R (aM_ne hgp0) (aM_ne hhp0)]
private lemma split_of_le {K:Type} [Field K] [CharZero K] {A B:Stage2.Div ℚ} (hA:0<= A) (hAB:A<= B)
  (hsp:SplitsK K B) :
  SplitsK K A:=fun v hv=>hsp v (by
  have h1:=div_nonneg_apply (mapDiv_nonneg (Rat.castHom K) hA) v;have h2:=mem_support_iff.mp hv;have h3:=div_nonneg_apply (mapDiv_nonneg (Rat.castHom K) (sub_nonneg.mpr hAB)) v;rw[map_sub,Finsupp.sub_apply] at h3;exact mem_support_iff.mpr (by omega))
private lemma pairS_cancel_Rg_Rh (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)]
  {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [Fact ((13:ResidueField R)≠0)]
  (hq_mem:(q:R)∈maximalIdeal R) {P:QfPoint ℚ} (E:Div0 ℚ) {dg dh:Stage2.Div ℚ}
  (hEn:divNegPart E.1<= dg) (hEp:divPosPart E.1<= dh)
  (hdg:Disjoint (redDiv_ZMod q (dg-divNegPart E.1)).support {ptPlace (redPt_ZMod q P),ptPlace (redPt_ZMod q (P0_pt ℚ))})
  (hdh:Disjoint (redDiv_ZMod q (dh-divPosPart E.1)).support {ptPlace (redPt_ZMod q P),ptPlace (redPt_ZMod q (P0_pt ℚ))})
  (hsplit_g:SplitsK K dg)
  (hsplit_h:SplitsK K dh) :
  -((pairS R (mapPt (Rat.castHom K) P) (mapDiv (Rat.castHom K) dg)-pairS R (mapPt (Rat.castHom K) P) (mapDiv (Rat.castHom K) dh))-(pairS R (P0_pt K) (mapDiv (Rat.castHom K) dg)-pairS R (P0_pt K) (mapDiv (Rat.castHom K) dh))) =
    pairS R (mapPt (Rat.castHom K) P) (mapDiv (Rat.castHom K) E.1)-pairS R (P0_pt K) (mapDiv (Rat.castHom K) E.1):=by
  let ιK:=Rat.castHom K;let ψ:=residue R;let k:=ResidueField R;have hqk0:(q:k)=0:=by have h0:ψ (q:R)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hq_mem;rwa[map_natCast] at h0
  have:CharP k q:=(CharP.charP_iff_prime_eq_zero Fact.out).mpr hqk0;let ιk:ZMod q →+* k:=ZMod.castHom (dvd_refl q) k;have hcomm:ψ.comp (iZR R)=ιk.comp (iZR (ZMod q)):=by ext n;simp[ιk]
  let Rg:=dg-divNegPart E.1;let Rh:=dh-divPosPart E.1;have hRg_nn:0<= Rg:=sub_nonneg.mpr hEn;have hRh_nn:0<= Rh:=sub_nonneg.mpr hEp
  have hzero_R:∀ (Q:QfPoint ℚ) (hQ:ptPlace (redPt_ZMod q Q)∈({ptPlace (redPt_ZMod q P),ptPlace (redPt_ZMod q (P0_pt ℚ))}:Finset _)),pairS R (mapPt ιK Q) (mapDiv ιK Rg)=0/\pairS R (mapPt ιK Q) (mapDiv ιK Rh)=0:=fun Q hQ=>⟨
    pairS_eq_zero_of_disj_specDiv R (mapDiv_nonneg ιK hRg_nn) (split_of_le hRg_nn (fun v=>by simp only[Rg,Finsupp.sub_apply];linarith [div_nonneg_apply (divNegPart_nonneg E.1) v]) hsplit_g)
      (by rw[specDiv_mapDiv_eq_mapDiv_redDiv_ZMod q (R:=R) (K:=K) ψ ιk hcomm Rg,specPt_mapPt_redZMod q ιk hcomm Q,notMem_support_iff,mapDiv_ptPlace_apply_self];exact notMem_support_iff.mp (Finset.disjoint_right.mp hdg hQ)),pairS_eq_zero_of_disj_specDiv R (mapDiv_nonneg ιK hRh_nn) (split_of_le hRh_nn (fun v=>by simp only[Rh,Finsupp.sub_apply];linarith [div_nonneg_apply (divPosPart_nonneg E.1) v]) hsplit_h)
      (by rw[specDiv_mapDiv_eq_mapDiv_redDiv_ZMod q (R:=R) (K:=K) ψ ιk hcomm Rh,specPt_mapPt_redZMod q ιk hcomm Q,notMem_support_iff,mapDiv_ptPlace_apply_self];exact notMem_support_iff.mp (Finset.disjoint_right.mp hdh hQ))⟩
  have h1:=hzero_R P (by simp);have h2:=hzero_R (P0_pt ℚ) (by simp);rw[mapPt_P0] at h2
  rw[show dg=divNegPart E.1+Rg by rw[add_comm];exact (sub_add_cancel _ _).symm,show dh=divPosPart E.1+Rh by rw[add_comm];exact (sub_add_cancel _ _).symm,map_add,map_add,pairS_add,pairS_add,pairS_add,pairS_add,h1.1,h1.2,h2.1,h2.2]
  conv_rhs=>rw[←divPosPart_sub_divNegPart E.1,map_sub,pairS_sub,pairS_sub]
  ring
private lemma interGood_eq_pairS_sub (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)] {P:QfPoint ℚ} (hP0:P≠P0_pt ℚ) (E:Div0 ℚ)
  (hdisj:Disjoint (ptDiff P (P0_pt ℚ)).1.support E.1.support) {d:ℕ} {g0 h0:V d ℤ}
  (hg_bar:mapV d (iZR (ZMod q)) g0≠0) (hh_bar:mapV d (iZR (ZMod q)) h0≠0)
  (hgQ:mapV d aZQ g0≠0) (hhQ:mapV d aZQ h0≠0)
  (hEn:divNegPart E.1<= divHom d (mapV d aZQ g0) hgQ) (hEp:divPosPart E.1<= divHom d (mapV d aZQ h0) hhQ)
  (hdg:Disjoint (redDiv_ZMod q (divHom d (mapV d aZQ g0) hgQ-divNegPart E.1)).support {ptPlace (redPt_ZMod q P),ptPlace (redPt_ZMod q (P0_pt ℚ))})
  (hdh:Disjoint (redDiv_ZMod q (divHom d (mapV d aZQ h0) hhQ-divPosPart E.1)).support {ptPlace (redPt_ZMod q P),ptPlace (redPt_ZMod q (P0_pt ℚ))})
  {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [Fact ((13:ResidueField R)≠0)]
  (hq_mem:(q:R)∈maximalIdeal R)
  (hsplit_g:SplitsK K (divHom d (mapV d aZQ g0) hgQ))
  (hsplit_h:SplitsK K (divHom d (mapV d aZQ h0) hhQ)) :
  valK R ((q:ℕ):K)*interGood q (ptDiff P (P0_pt ℚ)) E=pairS R (mapPt (Rat.castHom K) P) (mapDiv (Rat.castHom K) E.1)-pairS R (P0_pt K) (mapDiv (Rat.castHom K) E.1):=by
  let ιK:=Rat.castHom K;let ψ:=residue R;let k:=ResidueField R;let iR:=algebraMap R K;let PK:=mapPt ιK P;have hqk0:(q:k)=0:=by have h0:ψ (q:R)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hq_mem;rwa[map_natCast] at h0
  have:CharP k q:=(CharP.charP_iff_prime_eq_zero Fact.out).mpr hqk0;let ιk:ZMod q →+* k:=ZMod.castHom (dvd_refl q) k;have hcomm:ψ.comp (iZR R)=ιk.comp (iZR (ZMod q)):=by ext n;simp[ιk]
  let f:(QfFuncField ℚ)ˣ:=toFuncFieldUnit d (mapV d aZQ g0) hgQ/toFuncFieldUnit d (mapV d aZQ h0) hhQ;let Rg:=divHom d (mapV d aZQ g0) hgQ-divNegPart E.1;let Rh:=divHom d (mapV d aZQ h0) hhQ-divPosPart E.1;have hRg_nn:0<= Rg:=sub_nonneg.mpr hEn;have hRh_nn:0<= Rh:=sub_nonneg.mpr hEp
  have hEf:E.1+divFuncRaw f=Rg-Rh:=by
    have hdivf:divFuncRaw f=divHom d (mapV d aZQ g0) hgQ-divHom d (mapV d aZQ h0) hhQ:=by ext v;simp[f,divFuncRaw_apply,ordAt_div,divHom]
    ext v;rw[Finsupp.add_apply,hdivf,←divPosPart_sub_divNegPart E.1];simp only[Rg,Rh,Finsupp.sub_apply];ring
  have hS_sub:(redAbs q (ptDiff P (P0_pt ℚ)).1).support⊆{ptPlace (redPt_ZMod q P),ptPlace (redPt_ZMod q (P0_pt ℚ))}:=by
    change (redAbs q (single (ptPlace P) 1-single (ptPlace (P0_pt ℚ)) 1)).support⊆_;rw[sub_eq_add_neg];refine Finset.Subset.trans (support_redAbs_add_subset q (single (ptPlace P) 1) (-single (ptPlace (P0_pt ℚ)) 1)) ?_
    rw[redAbs_of_nonneg q (single_nonneg.mpr (by norm_num:(0:ℤ)<= 1)),redAbs_neg,redAbs_of_nonneg q (single_nonneg.mpr (by norm_num:(0:ℤ)<= 1)),show redDiv_ZMod q (single (ptPlace P) 1)=single (ptPlace (redPt_ZMod q P)) 1 from specDiv_ptPlace (R:=ℤ) _ P,show redDiv_ZMod q (single (ptPlace (P0_pt ℚ)) 1)=single (ptPlace (redPt_ZMod q (P0_pt ℚ))) 1 from specDiv_ptPlace (R:=ℤ) _ (P0_pt ℚ)]
    exact union_subset (Finset.Subset.trans support_single_subset (by simp)) (Finset.Subset.trans support_single_subset (by simp))
  have hdisj_red:Disjoint (redAbs q (E.1+divFuncRaw f)).support (redAbs q (ptDiff P (P0_pt ℚ)).1).support:=by
    rw[hEf,sub_eq_add_neg];refine Disjoint.mono (support_redAbs_add_subset q Rg (-Rh)) hS_sub ?_;rw[redAbs_of_nonneg q hRg_nn,redAbs_neg,redAbs_of_nonneg q hRh_nn];exact Finset.disjoint_union_left.mpr ⟨hdg,hdh⟩
  rw[interGood_symm q (ptDiff P (P0_pt ℚ)) E,interGood_eq_neg_padicValRat q hdisj.symm f hdisj_red]
  have hdisj_fD:Disjoint (divFuncRaw f).support (ptDiff P (P0_pt ℚ)).1.support:=by
    have hd_all:=disjoint_of_disjoint_redAbs q hdisj_red;rw[Finset.disjoint_right];intro v hv hvf;have hnotEf:=Finset.disjoint_right.mp hd_all hv;rw[notMem_support_iff,Finsupp.add_apply,notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hv),zero_add] at hnotEf;exact mem_support_iff.mp hvf hnotEf
  have hev_ne:evalDiv f (ptDiff P (P0_pt ℚ)).1≠0:=prod_ne_zero_iff.mpr fun v hv =>
    zpow_ne_zero _ (normRes_ne_zero v (by simpa[divFuncRaw_apply] using notMem_support_iff.mp (Finset.disjoint_right.mp hdisj_fD hv)))
  rw[mul_neg,←valK_rat_eq_mul_padicValRat R q hq_mem hev_ne];obtain ⟨p⟩:=exists_primPt R PK;let p0:PrimPt R (P0_pt K):=⟨1,0,0,by unfold qfPoly;ring,Or.inl isUnit_one,by simp[P0_pt]⟩
  have hgR_bar:=mapV_int_bar_ne q ιk hcomm hg_bar;have hhR_bar:=mapV_int_bar_ne q ιk hcomm hh_bar;have hgRK:mapV d iR (mapV d (iZR R) g0)=mapV d ιK (mapV d aZQ g0):=by ext m;simp[mapV,iR,ιK]
  have hhRK:mapV d iR (mapV d (iZR R) h0)=mapV d ιK (mapV d aZQ h0):=by ext m;simp[mapV,iR,ιK]
  have hgK:mapV d iR (mapV d (iZR R) g0)≠0:=by rw[hgRK];exact fun h0=>hgQ (by ext m;exact ιK.injective ((congrFun h0 m).trans (map_zero _).symm))
  have hhK:mapV d iR (mapV d (iZR R) h0)≠0:=by rw[hhRK];exact fun h0=>hhQ (by ext m;exact ιK.injective ((congrFun h0 m).trans (map_zero _).symm))
  have hdiv_gK:divHom d (mapV d iR (mapV d (iZR R) g0)) hgK=mapDiv ιK (divHom d (mapV d aZQ g0) hgQ):=by rw[mapDiv_divHom];exact dHc hgK _ hgRK
  have hdiv_hK:divHom d (mapV d iR (mapV d (iZR R) h0)) hhK=mapDiv ιK (divHom d (mapV d aZQ h0) hhQ):=by rw[mapDiv_divHom];exact dHc hhK _ hhRK
  have hne_eval:∀ {Q:QfPoint ℚ} (hQ_mem:ptPlace Q∈(ptDiff P (P0_pt ℚ)).1.support) (q':PrimPt R (mapPt ιK Q)),evalV d (mapV d (iZR R) g0) q'.x q'.y q'.z≠0/\evalV d (mapV d (iZR R) h0) q'.x q'.y q'.z≠0:=fun {Q} hQ_mem q'=>by
    have hE0:E.1 (ptPlace Q)=0:=notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hQ_mem)
    have hQ_in:ptPlace (redPt_ZMod q Q)∈({ptPlace (redPt_ZMod q P),ptPlace (redPt_ZMod q (P0_pt ℚ))}:Finset _):=by
      have:Q=P\/Q=P0_pt ℚ:=by
        by_contra hn;push Not at hn
        have h1:ptPlace P≠ptPlace Q:=fun e=>hn.1 (ptPlace_injective ℚ e).symm
        have h2:ptPlace (P0_pt ℚ)≠ptPlace Q:=fun e=>hn.2 (ptPlace_injective ℚ e).symm
        exact mem_support_iff.mp hQ_mem (by simp[ptDiff,h1,h2])
      rcases this with rfl | rfl <;> simp
    have hnot_R:∀ (R0:Stage2.Div ℚ),0<= R0->Disjoint (redDiv_ZMod q R0).support {ptPlace (redPt_ZMod q P),ptPlace (redPt_ZMod q (P0_pt ℚ))}->R0 (ptPlace Q)=0:=fun R0 hR0_nn hd0=>by
      by_contra hne0
      have hr:=redDiv_ZMod_mono q (single_le_of_mem_supp hR0_nn (mem_support_iff.mpr hne0));rw[show redDiv_ZMod q (single (ptPlace Q) 1)=single (ptPlace (redPt_ZMod q Q)) 1 from specDiv_ptPlace (R:=ℤ) _ Q] at hr;have hm:=hr (ptPlace (redPt_ZMod q Q));rw[single_eq_same] at hm;exact Finset.disjoint_left.mp hd0 (mem_support_iff.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one hm))) hQ_in
    have hnot_g:divHom d (mapV d aZQ g0) hgQ (ptPlace Q)=0:=by
      have h1:=hnot_R Rg hRg_nn hdg;have hEn0:divNegPart E.1 (ptPlace Q)=0:=by simp[divNegPart,hE0]
      simp only[Rg,Finsupp.sub_apply,hEn0,sub_zero] at h1;exact h1
    have hnot_h:divHom d (mapV d aZQ h0) hhQ (ptPlace Q)=0:=by
      have h1:=hnot_R Rh hRh_nn hdh;have hEp0:divPosPart E.1 (ptPlace Q)=0:=by simp[divPosPart,hE0]
      simp only[Rh,Finsupp.sub_apply,hEp0,sub_zero] at h1;exact h1
    refine ⟨fun hz=>?_,fun hz=>?_⟩
    · have hp:=(divHom_ptPlace_pos_iff d _ hgK _ _ _ q'.hneK (map_qfPoly_zero iR q'.hQ)).mpr (by rw[←evalV_mapV,hz,map_zero]);rw[←q'.hmk,hdiv_gK,mapDiv_ptPlace_apply_self,hnot_g] at hp;omega
    · have hp:=(divHom_ptPlace_pos_iff d _ hhK _ _ _ q'.hneK (map_qfPoly_zero iR q'.hQ)).mpr (by rw[←evalV_mapV,hz,map_zero]);rw[←q'.hmk,hdiv_hK,mapDiv_ptPlace_apply_self,hnot_h] at hp;omega
  have hP_inD:ptPlace P∈(ptDiff P (P0_pt ℚ)).1.support:=by rw[mem_support_iff,ptDiff,Finsupp.sub_apply,single_eq_same,single_eq_of_ne (fun h=>hP0 (ptPlace_injective ℚ h))];norm_num
  have hP0_inD:ptPlace (P0_pt ℚ)∈(ptDiff P (P0_pt ℚ)).1.support:=by rw[mem_support_iff,ptDiff,Finsupp.sub_apply,single_eq_same,single_eq_of_ne (fun h=>hP0 (ptPlace_injective ℚ h).symm)];norm_num
  let p0':PrimPt R (mapPt ιK (P0_pt ℚ)):=⟨1,0,0,by unfold qfPoly;ring,Or.inl isUnit_one,by rw[mapPt_P0];simp[P0_pt]⟩
  obtain ⟨hgp,hhp⟩:=hne_eval hP_inD p;obtain ⟨hgp0,hhp0⟩:=hne_eval hP0_inD p0';rw[valK_evalDiv_ptDiff hgQ hhQ hgK hhK hgRK hhRK hdisj_fD p p0 hgp hhp hgp0 hhp0,valK_evalV_eq_pairS hgR_bar hgK (hdiv_gK.symm▸hsplit_g) p hgp,valK_evalV_eq_pairS hhR_bar hhK (hdiv_hK.symm▸hsplit_h) p hhp,valK_evalV_eq_pairS hgR_bar hgK (hdiv_gK.symm▸hsplit_g) p0 hgp0,valK_evalV_eq_pairS hhR_bar hhK (hdiv_hK.symm▸hsplit_h) p0 hhp0,hdiv_gK,hdiv_hK]
  exact pairS_cancel_Rg_Rh q hq_mem E hEn hEp hdg hdh hsplit_g hsplit_h
private structure SplittingDVR (q:ℕ) (E:Stage2.Div ℚ) where
  K:Type
  [hKF:Field K]
  [hKC:CharZero K]
  R:Type
  [hRR:CommRing R]
  [hRD:IsDomain R]
  [hDVR:IsDiscreteValuationRing R]
  [hAlg:Algebra R K]
  [hFR:IsFractionRing R K]
  [h13:Fact ((13:ResidueField R)≠0)]
  hq_mem:(q:R)∈maximalIdeal R
  hsplit:SplitsK K E
private lemma exists_splitting_dvr_over_q (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)] (E:Stage2.Div ℚ) (hE:0<= E):Nonempty (SplittingDVR q E):=by
  let pZ:Ideal ℤ:=Ideal.span {(q:ℤ)};have:pZ.IsPrime:=(Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr (Fact.out:q.Prime).ne_zero)).mpr (Nat.prime_iff_prime_int.mp Fact.out);have hpZ_ne_bot:pZ≠⊥:=fun h0=>(Fact.out:q.Prime).ne_zero (Int.natCast_eq_zero.mp (by have hm:(q:ℤ)∈pZ:=Ideal.subset_span (Set.mem_singleton _);rwa[h0,Ideal.mem_bot] at hm))
  let R0:=Localization.subalgebra ℚ pZ.primeCompl (fun x hx=>mem_nonZeroDivisors_of_ne_zero fun h0=>hx (h0▸pZ.zero_mem))
  have:IsDiscreteValuationRing R0:=IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hpZ_ne_bot R0;have hq0_mem:(q:R0)∈maximalIdeal R0:=by rw[show (q:R0)=algebraMap ℤ R0 (q:ℤ) by simp];exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R0 pZ _).mpr (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨M,hMF,hMC,ιK,S,hSR,hSD,hSDVR,hAlgS,hSFrac,ιRS,kS,hkSF,ψ,ιk,hψ_surj,hψ_ker,hcommK,hcommk,hsplit⟩ :=
    exists_splitting_dvr_over_anyChar (R:=R0) (K:=ℚ) (residue R0) residue_surjective IsLocalRing.ker_residue E hE
  have hιK_eq:ιK=Rat.castHom M:=Subsingleton.elim _ _
  have hqS_mem:(q:S)∈maximalIdeal S:=by
    rw[show (q:S)=ιRS (q:R0) by simp,←hψ_ker,RingHom.mem_ker];change (ψ.comp ιRS) (q:R0)=0
    rw[RingHom.congr_fun hcommk (q:R0),RingHom.comp_apply,(IsLocalRing.residue_eq_zero_iff _).mpr hq0_mem,map_zero]
  have h13_S:Fact ((13:ResidueField S)≠0):=by
    have:CharP (ResidueField S) q:=(CharP.charP_iff_prime_eq_zero Fact.out).mpr (by have h0:residue S (q:S)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hqS_mem;rwa[map_natCast] at h0)
    let f:ZMod q →+* ResidueField S:=ZMod.castHom (dvd_refl q) _;exact ⟨fun h0=>(Fact.out:(13:ZMod q)≠0) (f.injective (by rw[map_ofNat,h0,map_zero]))⟩
  exact ⟨@SplittingDVR.mk q E M hMF hMC S hSR hSD hSDVR hAlgS hSFrac h13_S hqS_mem (by rw[SplitsK,←hιK_eq];exact hsplit)⟩
private noncomputable def divHom_rat_opt {d:ℕ} (f:V d ℤ):Stage2.Div ℚ:=if h:mapV d aZQ f≠0 then divHom d (mapV d aZQ f) h else 0
private lemma divHom_rat_opt_nonneg {d:ℕ} (f:V d ℤ):0<= divHom_rat_opt f:=by unfold divHom_rat_opt;split_ifs;exact divHom_nonneg d _ _;exact le_rfl
private lemma divHom_sum_opt_nonneg {d:ℕ} {ι:Type*} [Fintype ι] (Ffam:ι->V d ℤ):(0:Stage2.Div ℚ)<= ∑ j:ι,divHom_rat_opt (Ffam j):=fun v=>by
  rw[Finsupp.zero_apply,finsupp_sum_apply];exact Finset.sum_nonneg fun j _=>divHom_rat_opt_nonneg (Ffam j) v
private lemma divHom_le_sum_opt {d:ℕ} {ι:Type*} [Fintype ι] (Ffam:ι->V d ℤ) (i:ι) (hQ:mapV d aZQ (Ffam i)≠0) :
  divHom d (mapV d aZQ (Ffam i)) hQ<= ∑ j:ι,divHom_rat_opt (Ffam j):=by
  rw[show divHom d (mapV d aZQ (Ffam i)) hQ=divHom_rat_opt (Ffam i) by unfold divHom_rat_opt;split_ifs;rfl]
  intro v;rw[finsupp_sum_apply];exact Finset.single_le_sum (fun j _=>div_nonneg_apply (divHom_rat_opt_nonneg (Ffam j)) v) (mem_univ i)
private lemma ptInterS_P0_known {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] :
  ptInterS R (P0_pt K) (P1_pt K)=0/\ptInterS R (P0_pt K) (P2_pt K)=0/\ptInterS R (P0_pt K) (P4_pt K)=0:=by
  have h1:P1_pt K≠P0_pt K:=fun h=>by rcases mkPt_eq_iff.mp h with ⟨_,_,_,hy,_⟩;simp at hy
  have h2:P2_pt K≠P0_pt K:=fun h=>by rcases mkPt_eq_iff.mp h with ⟨_,_,_,hy,_⟩;simp at hy
  have h4:P4_pt K≠P0_pt K:=fun h=>by rcases mkPt_eq_iff.mp h with ⟨_,_,_,hy,_⟩;simp at hy
  let p1:PrimPt R (P1_pt K):=⟨0,1,0,by unfold qfPoly;ring,Or.inr (Or.inl isUnit_one),by simp[P1_pt]⟩
  let p2:PrimPt R (P2_pt K):=⟨1,1,0,by unfold qfPoly;ring,Or.inl isUnit_one,by simp[P2_pt]⟩
  let p4:PrimPt R (P4_pt K):=⟨1,1,1,by unfold qfPoly;ring,Or.inl isUnit_one,by simp[P4_pt]⟩
  exact ⟨by rw[ptInterS_P0_eq R h1 p1,minVal3_eq_zero_iff R (Or.inr (Or.inr one_ne_zero))];exact Or.inr (Or.inr isUnit_one),by rw[ptInterS_P0_eq R h2 p2,minVal3_eq_zero_iff R (Or.inr (Or.inr one_ne_zero))];exact Or.inr (Or.inr isUnit_one),by rw[ptInterS_P0_eq R h4 p4,minVal3_eq_zero_iff R (Or.inr (Or.inr one_ne_zero))];exact Or.inr (Or.inr isUnit_one)⟩
private lemma not_mem_of_mapDiv_not_mem {K:Type} [Field K] [CharZero K] {Q:QfPoint ℚ} {D:Stage2.Div ℚ}
  (h:ptPlace (mapPt (Rat.castHom K) Q)∉(mapDiv (Rat.castHom K) D).support):ptPlace Q∉D.support:=by
  rw[notMem_support_iff] at h ⊢;rwa[mapDiv_ptPlace_apply_self] at h
private lemma pairS_H_Z {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [Fact ((13:ResidueField R)≠0)]
  {P:QfPoint ℚ} (p:PrimPt R (mapPt (Rat.castHom K) P)) (hz:p.z≠0) (hspZ:SplitsK K (H_Z ℚ)) :
  pairS R (mapPt (Rat.castHom K) P) (mapDiv (Rat.castHom K) (H_Z ℚ))=valK R (algebraMap R K p.z):=by
  let ιK:=Rat.castHom K;let iR:=algebraMap R K;have hZ_bar:mapV 1 (residue R) (linFormV1 (0:R) 0 1)≠0:=by rw[mapV_linFormV1,map_one];exact linFormV1_ne_zero_of_z one_ne_zero
  have hZK:mapV 1 iR (linFormV1 (0:R) 0 1)≠0:=by rw[mapV_linFormV1,map_one];exact linFormV1_ne_zero_of_z one_ne_zero
  have hdivZ:divHom 1 (mapV 1 iR (linFormV1 (0:R) 0 1)) hZK=mapDiv ιK (H_Z ℚ):=by
    rw[H_Z_eq_sum_inf_gen ℚ,map_add,map_add,map_zsmul,←ptPlace_P0,←ptPlace_P1,←ptPlace_P2,mapDiv_ptPlace,mapDiv_ptPlace,mapDiv_ptPlace,mapPt_P0,mapPt_P1,mapPt_P2,ptPlace_P0,ptPlace_P1,ptPlace_P2]
    have hff:toFuncFieldUnit 1 (mapV 1 iR (linFormV1 (0:R) 0 1)) hZK=1:=Units.ext (by
      change toFuncField 1 _=1;rw[mapV_linFormV1,map_zero,map_one,toFuncField_eq_evalV,show mapV 1 (algebraMap K (QfFuncField K)) (linFormV1 (0:K) 0 1)=linFormV1 0 0 1 by simp[mapV_linFormV1],evalV_linFormV1 _ _ _ _ _ _ (qfPoly_affXK_affYK K)];ring)
    ext v;simp only[divHom,divFuncRaw_apply,hff,ordAt_one,Finsupp.add_apply,Finsupp.smul_apply,one_smul,zero_add];rw[H_Z_eq_sum_inf_gen K];simp only[Finsupp.add_apply,Finsupp.smul_apply,zsmul_eq_mul,Finsupp.single_apply]
  have hev:evalV 1 (linFormV1 (0:R) 0 1) p.x p.y p.z=p.z:=by rw[evalV_linFormV1 _ _ _ _ _ _ p.hQ];ring
  rw[←hdivZ,←hev,valK_evalV_eq_pairS hZ_bar hZK (hdivZ.symm▸hspZ) p (hev.symm▸hz)]
private lemma split_pair {K:Type} [Field K] [CharZero K] {A B:Stage2.Div ℚ} (hA:0<= A) (hB:0<= B)
  (h:SplitsK K (A+B)) :
  (SplitsK K A)/\(SplitsK K B) :=
  ⟨split_of_le hA (le_add_of_nonneg_right hB) h,split_of_le hB (le_add_of_nonneg_left hA) h⟩
private lemma split4 {K:Type} [Field K] [CharZero K] {A B C D:Stage2.Div ℚ} (hA:0<= A) (hB:0<= B) (hC:0<= C) (hD:0<= D)
  (h:SplitsK K ((A+B)+(C+D))) :
  (SplitsK K A)/\(SplitsK K B)/\(SplitsK K C)/\(SplitsK K D):=by
  obtain ⟨hAB,hCD⟩:=split_pair (add_nonneg hA hB) (add_nonneg hC hD) h;obtain ⟨sA,sB⟩:=split_pair hA hB hAB;obtain ⟨sC,sD⟩:=split_pair hC hD hCD;exact ⟨sA,sB,sC,sD⟩
private lemma H_Z_nonneg (F:Type*) [Field F] [Fact ((13:F)≠0)]:(0:Stage2.Div F)<= H_Z F:=by
  rw[H_Z_eq_sum_inf_gen];exact add_nonneg (add_nonneg (smul_nonneg (by norm_num) (single_nonneg.mpr (by norm_num))) (single_nonneg.mpr (by norm_num))) (single_nonneg.mpr (by norm_num))
private lemma pairS_primIntForm {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [Fact ((13:ResidueField R)≠0)]
  {P:QfPoint ℚ} (p:PrimPt R (mapPt (Rat.castHom K) P)) {d:ℕ} (F:V d ℤ) (hFb:mapV d (residue R) (mapV d (iZR R) F)≠0) (hFQ:mapV d aZQ F≠0)
  (hspF:SplitsK K (divHom d (mapV d aZQ F) hFQ))
  (hne:evalV d (mapV d (iZR R) F) p.x p.y p.z≠0) :
  pairS R (mapPt (Rat.castHom K) P) (mapDiv (Rat.castHom K) (divHom d (mapV d aZQ F) hFQ))=valK R (algebraMap R K (evalV d (mapV d (iZR R) F) p.x p.y p.z)):=by
  let ιK:=Rat.castHom K;let iR:=algebraMap R K;have hFR:mapV d iR (mapV d (iZR R) F)=mapV d ιK (mapV d aZQ F):=by ext m;simp[mapV,iR,ιK]
  have hFK:mapV d iR (mapV d (iZR R) F)≠0:=by rw[hFR];exact fun h0=>hFQ (by ext m;exact ιK.injective ((congrFun h0 m).trans (map_zero _).symm))
  have hdiv:divHom d (mapV d iR (mapV d (iZR R) F)) hFK=mapDiv ιK (divHom d (mapV d aZQ F) hFQ):=by rw[mapDiv_divHom];exact dHc hFK _ hFR
  rw[←hdiv,valK_evalV_eq_pairS hFb hFK (hdiv.symm▸hspF) p hne]
private lemma pairS_linForm_int {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [Fact ((13:ResidueField R)≠0)]
  {P:QfPoint ℚ} (p:PrimPt R (mapPt (Rat.castHom K) P)) (b c:ℤ) {L:V 1 ℚ} (hL:L≠0) (heqQ:mapV 1 aZQ (linFormV1 1 b c)=L)
  (hsp:SplitsK K (divHom 1 L hL)) (hne:p.x+(b:R)*p.y+(c:R)*p.z≠0) :
  ∀ h:L≠0,pairS R (mapPt (Rat.castHom K) P) (mapDiv (Rat.castHom K) (divHom 1 L h))=valK R (algebraMap R K (p.x+(b:R)*p.y+(c:R)*p.z)):=fun h=>by
  have hev:evalV 1 (mapV 1 (iZR R) (linFormV1 1 b c)) p.x p.y p.z=p.x+(b:R)*p.y+(c:R)*p.z:=by
    rw[mapV_linFormV1,evalV_linFormV1 _ _ _ _ _ _ p.hQ];simp
  rw[←dHc (heqQ.symm▸h) h heqQ,pairS_primIntForm p (linFormV1 1 b c)
    (by rw[mapV_linFormV1,mapV_linFormV1,map_one,map_one];exact lin_ne_zero_of_coords (Or.inl one_ne_zero))
    (heqQ.symm▸h) (by rw[dHc (heqQ.symm▸h) hL heqQ];exact hsp) (hev.symm▸hne),hev]
private lemma disj_ptDiff_Eclean1 {P:QfPoint ℚ} (hNK:NotKnownRatPt P)
  (hP_T2:ptPlace P∉(T2Div (single (ptPlace P) 1)).support) (hP0_T2:ptPlace (P0_pt ℚ)∉(T2Div (single (ptPlace P) 1)).support)
  (hP_T:ptPlace P∉(tanResDiv P).support) (hP0_T:ptPlace (P0_pt ℚ)∉(tanResDiv P).support) :
  Disjoint (ptDiff P (P0_pt ℚ)).1.support (Eclean1 P).1.support:=by
  have hD0_not:ptPlace P∉D0_alt.support/\ptPlace (P0_pt ℚ)∉D0_alt.support:=by
    rcases Quotient.exists_rep P with ⟨t,rfl⟩;obtain ⟨_,_,_,hL1,_,hL0,_,_,_⟩:=nine_factors_ne_zero t.hne t.hQ hNK
    have hL1P:divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ) (ptPlace (mkPt t.x t.y t.z t.hne t.hQ))=0 :=
      le_antisymm (not_lt.mp fun hp=>hL1 (by have:=(divHom_ptPlace_pos_iff 1 _ (L1_V1_ne_zero ℚ) t.x t.y t.z t.hne t.hQ).mp hp;rw[L1_V1,evalV_linFormV1 _ _ _ _ _ _ t.hQ] at this;simpa[lineL1] using this)) (divHom_nonneg 1 _ _ _)
    have hL0P:divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ) (ptPlace (mkPt t.x t.y t.z t.hne t.hQ))=0 :=
      le_antisymm (not_lt.mp fun hp=>hL0 (by have:=(divHom_ptPlace_pos_iff 1 _ (L0_V1_ne_zero ℚ) t.x t.y t.z t.hne t.hQ).mp hp;rw[L0_V1,evalV_linFormV1 _ _ _ _ _ _ t.hQ] at this;simpa[lineL0] using this)) (divHom_nonneg 1 _ _ _)
    have hL1_0:divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ) (ptPlace (P0_pt ℚ))=0 :=
      le_antisymm (not_lt.mp fun hp=>one_ne_zero (by have:=(divHom_ptPlace_pos_iff 1 _ (L1_V1_ne_zero ℚ) 1 0 0 (Or.inl one_ne_zero) (by unfold qfPoly;ring)).mp hp;rw[L1_V1,evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly;ring)] at this;linear_combination this)) (divHom_nonneg 1 _ _ _)
    have hL0_0:divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ) (ptPlace (P0_pt ℚ))=1:=by
      rw[ptPlace_P0];have hQ:mapV 1 (iZR ℚ) (linFormV1 0 1 3)=L0_V1 ℚ:=by simp[L0_V1,mapV_linFormV1]
      rw[←dHc (hQ.symm▸L0_V1_ne_zero ℚ) (L0_V1_ne_zero ℚ) hQ];exact divHom_L0_P0_eq1 (F:=ℚ) (hQ.symm▸L0_V1_ne_zero ℚ)
    have hne0:ptPlace (P0_pt ℚ)≠ptPlace (mkPt t.x t.y t.z t.hne t.hQ):=fun h=>hNK.1 (ptPlace_injective ℚ h).symm
    exact ⟨by rw[notMem_support_iff];change D0_alt (ptPlace (mkPt t.x t.y t.z t.hne t.hQ))=0;simp[D0_alt,hL1P,hL0P,hne0],by simp[D0_alt,hL1_0,hL0_0]⟩
  rw[Finset.disjoint_left];intro v hv;have hcases:v=ptPlace P\/v=ptPlace (P0_pt ℚ):=by by_contra h;push Not at h;exact mem_support_iff.mp hv (by simp[ptDiff,Ne.symm h.1,Ne.symm h.2])
  have h10:ptPlace (P1_pt ℚ)≠ptPlace (P0_pt ℚ):=fun h=>by rcases mkPt_eq_iff.mp (ptPlace_injective ℚ h) with ⟨_,_,_,hy,_⟩;simp at hy
  have h40:ptPlace (P4_pt ℚ)≠ptPlace (P0_pt ℚ):=fun h=>by rcases mkPt_eq_iff.mp (ptPlace_injective ℚ h) with ⟨_,_,_,hy,_⟩;simp at hy
  rcases hcases with rfl | rfl
  · have h1P:ptPlace (P1_pt ℚ)≠ptPlace P:=fun h=>hNK.2.1 (ptPlace_injective ℚ h).symm
    have h4P:ptPlace (P4_pt ℚ)≠ptPlace P:=fun h=>hNK.2.2.2.2.1 (ptPlace_injective ℚ h).symm
    simp[Eclean1,notMem_support_iff.mp hP_T2,notMem_support_iff.mp hP_T,notMem_support_iff.mp hD0_not.1,h1P,h4P]
  · simp[Eclean1,notMem_support_iff.mp hP0_T2,notMem_support_iff.mp hP0_T,notMem_support_iff.mp hD0_not.2,h10,h40]
private lemma disj_ptDiff_Eclean2 {P:QfPoint ℚ} (hNK:NotKnownRatPt P)
  (hP_T2:ptPlace P∉(T2Div (single (ptPlace P) 1)).support) (hP0_T2:ptPlace (P0_pt ℚ)∉(T2Div (single (ptPlace P) 1)).support)
  (hP_T3:ptPlace P∉(T3DivPt P).support) (hP0_T3:ptPlace (P0_pt ℚ)∉(T3DivPt P).support) :
  Disjoint (ptDiff P (P0_pt ℚ)).1.support (Eclean2 P).1.support:=by
  rw[Finset.disjoint_left];intro v hv;have hcases:v=ptPlace P\/v=ptPlace (P0_pt ℚ):=by by_contra h;push Not at h;exact mem_support_iff.mp hv (by simp[ptDiff,Ne.symm h.1,Ne.symm h.2])
  have h10:ptPlace (P1_pt ℚ)≠ptPlace (P0_pt ℚ):=fun h=>by rcases mkPt_eq_iff.mp (ptPlace_injective ℚ h) with ⟨_,_,_,hy,_⟩;simp at hy
  have h20:ptPlace (P2_pt ℚ)≠ptPlace (P0_pt ℚ):=fun h=>by rcases mkPt_eq_iff.mp (ptPlace_injective ℚ h) with ⟨_,_,_,hy,_⟩;simp at hy
  have h40:ptPlace (P4_pt ℚ)≠ptPlace (P0_pt ℚ):=fun h=>by rcases mkPt_eq_iff.mp (ptPlace_injective ℚ h) with ⟨_,_,_,hy,_⟩;simp at hy
  rcases hcases with rfl | rfl
  · have h1P:ptPlace (P1_pt ℚ)≠ptPlace P:=fun h=>hNK.2.1 (ptPlace_injective ℚ h).symm
    have h2P:ptPlace (P2_pt ℚ)≠ptPlace P:=fun h=>hNK.2.2.1 (ptPlace_injective ℚ h).symm
    have h4P:ptPlace (P4_pt ℚ)≠ptPlace P:=fun h=>hNK.2.2.2.2.1 (ptPlace_injective ℚ h).symm
    simp[Eclean2,notMem_support_iff.mp hP_T3,notMem_support_iff.mp hP_T2,h1P,h2P,h4P]
  · simp[Eclean2,notMem_support_iff.mp hP0_T3,notMem_support_iff.mp hP0_T2,h10,h20,h40]
private lemma valK_psi1PrimVal_eq {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]
  {P:QfPoint ℚ} (hNK:NotKnownRatPt P) (p:PrimPt R (mapPt (Rat.castHom K) P)) :
  3*valK R (algebraMap R K (F4_prim p.x p.y p.z))-9*valK R (algebraMap R K p.z)+valK R (algebraMap R K (qfDx p.x p.y p.z))-valK R (algebraMap R K (Hess_prim p.x p.y p.z))+13*valK R (algebraMap R K (lineL0 p.x p.y p.z))-13*valK R (algebraMap R K (lineL1 p.x p.y p.z)) =
    valK R (Rat.castHom K (psi1PrimVal P)):=by
  let ιK:=Rat.castHom K;let iR:=algebraMap R K;rcases Quotient.exists_rep P with ⟨t,rfl⟩
  obtain ⟨hz,_,_,hL1,hH,hL0,hqx,hF4,_⟩:=nine_factors_ne_zero t.hne t.hQ hNK;rcases mkPt_eq_iff.mp p.hmk with ⟨c,hc,hcx,hcy,hcz⟩
  change ιK t.x=c*iR p.x at hcx;change ιK t.y=c*iR p.y at hcy;change ιK t.z=c*iR p.z at hcz;have hf4:ιK (F4_prim t.x t.y t.z)=c^4*iR (F4_prim p.x p.y p.z):=by rw[map_F4_prim,hcx,hcy,hcz,F4_prim_homog,←map_F4_prim]
  have hqx':ιK (qfDx t.x t.y t.z)=c^3*iR (qfDx p.x p.y p.z):=by rw[map_qfDx,hcx,hcy,hcz,qfDx_homog,←map_qfDx]
  have hL0':ιK (lineL0 t.x t.y t.z)=c*iR (lineL0 p.x p.y p.z):=by simp only[lineL0,map_add,map_mul,map_ofNat,hcy,hcz];ring
  have hH':ιK (Hess_prim t.x t.y t.z)=c^6*iR (Hess_prim p.x p.y p.z):=by rw[map_Hess_prim,hcx,hcy,hcz,Hess_prim_homog,←map_Hess_prim]
  have hL1':ιK (lineL1 t.x t.y t.z)=c*iR (lineL1 p.x p.y p.z):=by simp only[lineL1,map_add,hcx,hcy,hcz];ring
  have hne_f4:iR (F4_prim p.x p.y p.z)≠0:=fun h0=>hF4 (ιK.injective (by rw[hf4,h0,mul_zero,map_zero]))
  have hne_qx:iR (qfDx p.x p.y p.z)≠0:=fun h0=>hqx (ιK.injective (by rw[hqx',h0,mul_zero,map_zero]))
  have hne_L0:iR (lineL0 p.x p.y p.z)≠0:=fun h0=>hL0 (ιK.injective (by rw[hL0',h0,mul_zero,map_zero]))
  have hne_z:iR p.z≠0:=fun h0=>hz (ιK.injective (by rw[hcz,h0,mul_zero,map_zero]))
  have hne_H:iR (Hess_prim p.x p.y p.z)≠0:=fun h0=>hH (ιK.injective (by rw[hH',h0,mul_zero,map_zero]))
  have hne_L1:iR (lineL1 p.x p.y p.z)≠0:=fun h0=>hL1 (ιK.injective (by rw[hL1',h0,mul_zero,map_zero]))
  have hpsi_eq:ιK (psi1PrimVal (mkPt t.x t.y t.z t.hne t.hQ))=(iR (F4_prim p.x p.y p.z)^3*iR (qfDx p.x p.y p.z)*iR (lineL0 p.x p.y p.z)^13)/(iR p.z^9*iR (Hess_prim p.x p.y p.z)*iR (lineL1 p.x p.y p.z)^13):=by
    rw[psi1PrimVal_mkPt];simp only[psi1PrimNum,psi1PrimDen,map_div₀,map_mul,map_pow,hf4,hqx',hL0',hcz,hH',hL1'];have hne_d:=mul_ne_zero (mul_ne_zero (pow_ne_zero 9 hne_z) hne_H) (pow_ne_zero 13 hne_L1);dsimp only[iR] at hne_d ⊢;field_simp[hc,hne_d]
  change _=valK R (ιK (psi1PrimVal (mkPt t.x t.y t.z t.hne t.hQ)))
  rw[hpsi_eq,valK_div R (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hne_f4) hne_qx) (pow_ne_zero 13 hne_L0)) (mul_ne_zero (mul_ne_zero (pow_ne_zero 9 hne_z) hne_H) (pow_ne_zero 13 hne_L1)),valK_mul R (mul_ne_zero (pow_ne_zero 3 hne_f4) hne_qx) (pow_ne_zero 13 hne_L0),valK_mul R (pow_ne_zero 3 hne_f4) hne_qx,valK_mul R (mul_ne_zero (pow_ne_zero 9 hne_z) hne_H) (pow_ne_zero 13 hne_L1),valK_mul R (pow_ne_zero 9 hne_z) hne_H,
    valK_pow R hne_f4 3,valK_pow R hne_L0 13,valK_pow R hne_z 9,valK_pow R hne_L1 13];dsimp only[iR];push_cast;ring
private lemma valK_psi2PrimVal_eq {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]
  {P:QfPoint ℚ} (hNK:NotKnownRatPt P) (p:PrimPt R (mapPt (Rat.castHom K) P)) :
  valK R (algebraMap R K (G5_prim p.x p.y p.z))+valK R (algebraMap R K (p.x-p.y-p.z))-valK R (algebraMap R K (F4_prim p.x p.y p.z))-valK R (algebraMap R K (p.x-p.z))-valK R (algebraMap R K p.z)=valK R (Rat.castHom K (psi2PrimVal P)):=by
  let ιK:=Rat.castHom K;let iR:=algebraMap R K;rcases Quotient.exists_rep P with ⟨t,rfl⟩
  obtain ⟨hz,hxmz,hxmymz,_,_,_,_,hF4,hG5⟩:=nine_factors_ne_zero t.hne t.hQ hNK;rcases mkPt_eq_iff.mp p.hmk with ⟨c,hc,hcx,hcy,hcz⟩
  change ιK t.x=c*iR p.x at hcx;change ιK t.y=c*iR p.y at hcy;change ιK t.z=c*iR p.z at hcz;have hsc_G5:ιK (G5_prim t.x t.y t.z)=c^5*iR (G5_prim p.x p.y p.z):=by rw[map_G5_prim,hcx,hcy,hcz,G5_prim_homog,←map_G5_prim]
  have hsc_F4:ιK (F4_prim t.x t.y t.z)=c^4*iR (F4_prim p.x p.y p.z):=by rw[map_F4_prim,hcx,hcy,hcz,F4_prim_homog,←map_F4_prim]
  have hsc_xmymz:ιK (t.x-t.y-t.z)=c*iR (p.x-p.y-p.z):=by simp only[map_sub,hcx,hcy,hcz];ring
  have hsc_xmz:ιK (t.x-t.z)=c*iR (p.x-p.z):=by simp only[map_sub,hcx,hcz];ring
  have hne_G5K:iR (G5_prim p.x p.y p.z)≠0:=fun h0=>hG5 (ιK.injective (by rw[hsc_G5,h0,mul_zero,map_zero]))
  have hne_F4K:iR (F4_prim p.x p.y p.z)≠0:=fun h0=>hF4 (ιK.injective (by rw[hsc_F4,h0,mul_zero,map_zero]))
  have hne_xmymzK:iR (p.x-p.y-p.z)≠0:=fun h0=>hxmymz (ιK.injective (by rw[hsc_xmymz,h0,mul_zero,map_zero]))
  have hne_xmzK:iR (p.x-p.z)≠0:=fun h0=>hxmz (ιK.injective (by rw[hsc_xmz,h0,mul_zero,map_zero]))
  have hne_zK:iR p.z≠0:=fun h0=>hz (ιK.injective (by rw[hcz,h0,mul_zero,map_zero]))
  have hpsi2_eq:ιK (psi2PrimVal (mkPt t.x t.y t.z t.hne t.hQ))=-(iR (G5_prim p.x p.y p.z)*iR (p.x-p.y-p.z))/(iR (F4_prim p.x p.y p.z)*iR (p.x-p.z)*iR p.z):=by
    rw[psi2PrimVal_mkPt];simp only[psi2PrimNum,psi2PrimDen,map_div₀,map_neg,map_mul,hsc_G5,hsc_xmymz,hsc_F4,hsc_xmz,hcz];have hne_d:=mul_ne_zero (mul_ne_zero hne_F4K hne_xmzK) hne_zK;dsimp only[iR] at hne_d ⊢;field_simp[hc,hne_d]
  change _=valK R (ιK (psi2PrimVal (mkPt t.x t.y t.z t.hne t.hQ)));rw[hpsi2_eq,valK_div R (neg_ne_zero.mpr (mul_ne_zero hne_G5K hne_xmymzK)) (mul_ne_zero (mul_ne_zero hne_F4K hne_xmzK) hne_zK),valK_neg,valK_mul R hne_G5K hne_xmymzK,valK_mul R (mul_ne_zero hne_F4K hne_xmzK) hne_zK,valK_mul R hne_F4K hne_xmzK];dsimp only[iR];ring
private lemma primPt_nine_factors_ne_zero {K R:Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]
  {P:QfPoint ℚ} (hNK:NotKnownRatPt P) (p:PrimPt R (mapPt (Rat.castHom K) P)) :
  p.z≠0/\p.x-p.z≠0/\p.x-p.y-p.z≠0/\F4_prim p.x p.y p.z≠0/\G5_prim p.x p.y p.z≠0:=by
  let ιK:=Rat.castHom K;let iR:=algebraMap R K;rcases Quotient.exists_rep P with ⟨t,rfl⟩
  obtain ⟨hz,hxmz,hxmymz,_,_,_,_,hF4,hG5⟩:=nine_factors_ne_zero t.hne t.hQ hNK;rcases mkPt_eq_iff.mp p.hmk with ⟨c,_,hcx,hcy,hcz⟩
  change ιK t.x=c*iR p.x at hcx;change ιK t.y=c*iR p.y at hcy;change ιK t.z=c*iR p.z at hcz;have h0:∀ {a:R},iR a≠0->a≠0:=fun ha h=>ha (by rw[h,map_zero])
  exact ⟨h0 (fun e=>hz (ιK.injective (by rw[hcz,e,mul_zero,map_zero]))),h0 (fun e=>hxmz (ιK.injective (by rw[show ιK (t.x-t.z)=c*iR (p.x-p.z) by simp only[map_sub,hcx,hcz];ring,e,mul_zero,map_zero]))),h0 (fun e=>hxmymz (ιK.injective (by rw[show ιK (t.x-t.y-t.z)=c*iR (p.x-p.y-p.z) by simp only[map_sub,hcx,hcy,hcz];ring,e,mul_zero,map_zero]))),
    h0 (fun e=>hF4 (ιK.injective (by rw[show ιK (F4_prim t.x t.y t.z)=c^4*iR (F4_prim p.x p.y p.z) by rw[map_F4_prim,hcx,hcy,hcz,F4_prim_homog,←map_F4_prim],e,mul_zero,map_zero]))),h0 (fun e=>hG5 (ιK.injective (by rw[show ιK (G5_prim t.x t.y t.z)=c^5*iR (G5_prim p.x p.y p.z) by rw[map_G5_prim,hcx,hcy,hcz,G5_prim_homog,←map_G5_prim],e,mul_zero,map_zero])))⟩
theorem interGood_Eclean1 (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)] (P:QfPoint ℚ) (hNK:NotKnownRatPt P) :
  interGood q (ptDiff P (P0_pt ℚ)) (Eclean1 P)=padicValRat q (psi1PrimVal P):=by
  obtain ⟨c1,hFq1,hFQ1,hfix1_F,hnot1⟩:=exists_good_Phi2 q (redPt_ZMod q P);obtain ⟨c2,hFq2,hFQ2,hfix2_F,hnot2⟩:=exists_good_A2 q (redPt_ZMod q P);obtain ⟨dm,g0,h0,hg_bar,hh_bar,hgQ,hhQ,hEn,hEp,hdg,hdh⟩:=exists_moving_forms_ZMod q (Eclean1 P) {ptPlace (redPt_ZMod q P),ptPlace (redPt_ZMod q (P0_pt ℚ))};have hn0:=divHom_nonneg dm _ hgQ;have hn1:=divHom_nonneg dm _ hhQ
  have hn2:=T2Div_nonneg (single_nonneg.mpr (by norm_num:(0:ℤ)<= 1):(0:Stage2.Div ℚ)<= single (ptPlace P) 1);have hn3:=tanResDiv_nonneg P
  have hn4:=divHom_nonneg 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ);have hn5:=divHom_nonneg 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ);have hn6:=divHom_nonneg 4 (mapV 4 aZQ F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ);have hn7:=H_Z_nonneg ℚ;have hn8:=divHom_sum_opt_nonneg Phi2_V;have hn9:=divHom_nonneg 7 _ hFQ1;have hn10:=divHom_sum_opt_nonneg A2_V;have hn11:=divHom_nonneg 4 _ hFQ2
  have hG1:=add_nonneg (add_nonneg hn0 hn1) (add_nonneg hn2 hn3);have hG2:=add_nonneg (add_nonneg hn4 hn5) (add_nonneg hn6 hn7);have hG3:=add_nonneg (add_nonneg hn8 hn9) (add_nonneg hn10 hn11);rcases exists_splitting_dvr_over_q q _ (add_nonneg (add_nonneg hG1 hG2) hG3) with ⟨⟨K,R,hq_mem,hsplit⟩⟩
  obtain ⟨hG12,sG3⟩:=split_pair (add_nonneg hG1 hG2) hG3 hsplit;obtain ⟨sG1,sG2⟩:=split_pair hG1 hG2 hG12;obtain ⟨s0,s1,s2,s3⟩:=split4 hn0 hn1 hn2 hn3 sG1;obtain ⟨s4,s5,s6,s7⟩:=split4 hn4 hn5 hn6 hn7 sG2;obtain ⟨s8,s9,s10,s11⟩:=split4 hn8 hn9 hn10 hn11 sG3;let ιK:=Rat.castHom K;let iR:=algebraMap R K;let PK:=mapPt ιK P;obtain ⟨p⟩:=exists_primPt R PK
  have hA:=pairS_sub_T2Div q hq_mem hNK p c1 hFq1 hFQ1 hfix1_F hnot1 c2 hFq2 hFQ2 hfix2_F hnot2 s2
    (fun m hm=>split_of_le (divHom_nonneg 7 _ hm) (divHom_le_sum_opt Phi2_V m hm) s8) s9 (fun k hk=>split_of_le (divHom_nonneg 4 _ hk) (divHom_le_sum_opt A2_V k hk) s10) s11
  have hC:=pairS_sub_tanResDiv hNK p s3;have hD:=pairS_sub_D0_alt q hq_mem hNK p s4 s5
  have hbridge:=interGood_eq_pairS_sub q hNK.1 (Eclean1 P)
    (disj_ptDiff_Eclean1 hNK (not_mem_of_mapDiv_not_mem hA.1) (not_mem_of_mapDiv_not_mem (K:=K) (by rw[mapPt_P0];exact hA.2.1)) (not_mem_of_mapDiv_not_mem hC.1) (not_mem_of_mapDiv_not_mem (K:=K) (by rw[mapPt_P0];exact hC.2.1)))
    hg_bar hh_bar hgQ hhQ hEn hEp hdg hdh hq_mem s0 s1
  obtain ⟨hz,_,_,hF4,_⟩:=primPt_nine_factors_ne_zero hNK p
  have hF4_val:pairS R PK (mapDiv ιK (divHom 4 (mapV 4 aZQ F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ)))=valK R (iR (F4_prim p.x p.y p.z)):=by
    have hev:evalV 4 (mapV 4 (iZR R) F4_V4_prim) p.x p.y p.z=F4_prim p.x p.y p.z:=evalV_F4_V4_prim p.x p.y p.z;rw[pairS_primIntForm p F4_V4_prim (by rw[mapV_comp_eq,show (residue R).comp (iZR R)=iZR _ from Subsingleton.elim _ _];exact mapV_F4_V4_prim_ne_zero _) (mapV_F4_V4_prim_ne_zero ℚ) s6 (hev.symm▸hF4),hev]
  have hknown0:=ptInterS_P0_known (K:=K) (R:=R)
  have hE1_exp:pairS R PK (mapDiv ιK (Eclean1 P).1)-pairS R (P0_pt K) (mapDiv ιK (Eclean1 P).1) =
      pairS R PK (mapDiv ιK ((3:ℤ)•(fixA1-fixA2)+(3:ℤ)•single (ptPlace (P1_pt ℚ)) 1+(3:ℤ)•single (ptPlace (P4_pt ℚ)) 1-(15:ℤ)•single (ptPlace (P0_pt ℚ)) 1))+valK R (iR (qfDx p.x p.y p.z))-valK R (iR (Hess_prim p.x p.y p.z))+13*valK R (iR (lineL0 p.x p.y p.z))-13*valK R (iR (lineL1 p.x p.y p.z)):=by
    dsimp only[Eclean1];simp only[map_sub,map_add,map_zsmul,pairS_sub,pairS_add,pairS_zsmul,mapDiv_ptPlace,mapPt_P0,mapPt_P1,mapPt_P4,pairS_single,one_mul,hknown0.1,hknown0.2.2];have hA':=hA.2.2;rw[map_sub,pairS_sub] at hA';dsimp only[PK,ιK,iR];linarith [hA',hC.2.2,hD]
  have hRHS_eq:pairS R PK (mapDiv ιK (Eclean1 P).1)-pairS R (P0_pt K) (mapDiv ιK (Eclean1 P).1)=valK R (ιK (psi1PrimVal P)):=by
    rw[hE1_exp,div_cancel_Eclean1,map_sub,map_zsmul,map_zsmul,pairS_sub,pairS_zsmul,pairS_zsmul,hF4_val,pairS_H_Z p hz s7];exact valK_psi1PrimVal_eq hNK p
  rw[hRHS_eq,valK_rat_eq_mul_padicValRat R q hq_mem (psi1PrimVal_ne_zero hNK)] at hbridge;exact mul_left_cancel₀ (ne_of_gt (valK_prime_pos R q hq_mem)) hbridge
theorem interGood_Eclean2 (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)] (P:QfPoint ℚ) (hNK:NotKnownRatPt P) :
  interGood q (ptDiff P (P0_pt ℚ)) (Eclean2 P)=padicValRat q (psi2PrimVal P):=by
  obtain ⟨c1,hFq1,hFQ1,hfix1_F,hnot1⟩:=exists_good_Phi2 q (redPt_ZMod q P);obtain ⟨c2,hFq2,hFQ2,hfix2_F,hnot2⟩:=exists_good_A2 q (redPt_ZMod q P);obtain ⟨d1,hFq3,hFQ3,hfix3_F,hnot3⟩:=exists_good_Phi3 q (redPt_ZMod q P);obtain ⟨d2,hFq4,hFQ4,hfix4_F,hnot4⟩:=exists_good_B2 q (redPt_ZMod q P);obtain ⟨dm,g0,h0,hg_bar,hh_bar,hgQ,hhQ,hEn,hEp,hdg,hdh⟩:=exists_moving_forms_ZMod q (Eclean2 P) {ptPlace (redPt_ZMod q P),ptPlace (redPt_ZMod q (P0_pt ℚ))}
  have hn0:=divHom_nonneg dm _ hgQ;have hn1:=divHom_nonneg dm _ hhQ;have hn2:=T3DivPt_nonneg P;have hn3:=T2Div_nonneg (single_nonneg.mpr (by norm_num:(0:ℤ)<= 1):(0:Stage2.Div ℚ)<= single (ptPlace P) 1)
  have hn4:=divHom_nonneg 5 (mapV 5 aZQ G5_V5_prim) (mapV_G5_V5_prim_ne_zero ℚ);have hn5:=divHom_nonneg 1 certLineXmYmZ_V1 certLineXmYmZ_ne_zero_q;have hn6:=divHom_nonneg 4 (mapV 4 aZQ F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ);have hn7:=divHom_nonneg 1 certLineXmZ_V1 certLineXmZ_ne_zero_q;have hn8:=H_Z_nonneg ℚ;have hn9:=divHom_sum_opt_nonneg Phi2_V;have hn10:=divHom_nonneg 7 _ hFQ1;have hn11:=divHom_sum_opt_nonneg A2_V;have hn12:=divHom_nonneg 4 _ hFQ2
  have hn13:=divHom_sum_opt_nonneg Phi3_V;have hn14:=divHom_nonneg 9 _ hFQ3;have hn15:=divHom_sum_opt_nonneg B2_V;have hn16:=divHom_nonneg 5 _ hFQ4;have hG1:=add_nonneg (add_nonneg hn0 hn1) (add_nonneg hn2 hn3);have hG2:=add_nonneg (add_nonneg hn4 hn5) (add_nonneg hn6 hn7);have hG3:=add_nonneg (add_nonneg hn9 hn10) (add_nonneg hn11 hn12);have hG4:=add_nonneg (add_nonneg hn13 hn14) (add_nonneg hn15 hn16);have hG1234:=add_nonneg (add_nonneg hG1 hG2) (add_nonneg hG3 hG4)
  rcases exists_splitting_dvr_over_q q _ (add_nonneg hG1234 hn8) with ⟨⟨K,R,hq_mem,hsplit⟩⟩
  obtain ⟨sG1234,s8⟩:=split_pair hG1234 hn8 hsplit;obtain ⟨sG12,sG34⟩:=split_pair (add_nonneg hG1 hG2) (add_nonneg hG3 hG4) sG1234;obtain ⟨sG1,sG2⟩:=split_pair hG1 hG2 sG12;obtain ⟨sG3,sG4⟩:=split_pair hG3 hG4 sG34;obtain ⟨s0,s1,s2,s3⟩:=split4 hn0 hn1 hn2 hn3 sG1;obtain ⟨s4,s5,s6,s7⟩:=split4 hn4 hn5 hn6 hn7 sG2;obtain ⟨s9,s10,s11,s12⟩:=split4 hn9 hn10 hn11 hn12 sG3;obtain ⟨s13,s14,s15,s16⟩:=split4 hn13 hn14 hn15 hn16 sG4
  let ιK:=Rat.castHom K;let iR:=algebraMap R K;let PK:=mapPt ιK P;obtain ⟨p⟩:=exists_primPt R PK
  have hA:=pairS_sub_T2Div q hq_mem hNK p c1 hFq1 hFQ1 hfix1_F hnot1 c2 hFq2 hFQ2 hfix2_F hnot2 s3
    (fun m hm=>split_of_le (divHom_nonneg 7 _ hm) (divHom_le_sum_opt Phi2_V m hm) s9) s10 (fun k hk=>split_of_le (divHom_nonneg 4 _ hk) (divHom_le_sum_opt A2_V k hk) s11) s12
  have hB:=pairS_sub_T3DivPt q hq_mem hNK p d1 hFq3 hFQ3 hfix3_F hnot3 d2 hFq4 hFQ4 hfix4_F hnot4 s2
    (fun m hm=>split_of_le (divHom_nonneg 9 _ hm) (divHom_le_sum_opt Phi3_V m hm) s13) s14 (fun k hk=>split_of_le (divHom_nonneg 5 _ hk) (divHom_le_sum_opt B2_V k hk) s15) s16
  have hbridge:=interGood_eq_pairS_sub q hNK.1 (Eclean2 P)
    (disj_ptDiff_Eclean2 hNK (not_mem_of_mapDiv_not_mem hA.1) (not_mem_of_mapDiv_not_mem (K:=K) (by rw[mapPt_P0];exact hA.2.1)) (not_mem_of_mapDiv_not_mem hB.1) (not_mem_of_mapDiv_not_mem (K:=K) (by rw[mapPt_P0];exact hB.2.1)))
    hg_bar hh_bar hgQ hhQ hEn hEp hdg hdh hq_mem s0 s1
  obtain ⟨hz,hxmz,hxmymz,hF4,hG5⟩:=primPt_nine_factors_ne_zero hNK p
  have hG5_val:pairS R PK (mapDiv ιK (divHom 5 (mapV 5 aZQ G5_V5_prim) (mapV_G5_V5_prim_ne_zero ℚ)))=valK R (iR (G5_prim p.x p.y p.z)):=by
    have hev:=evalV_G5_V5_prim p.x p.y p.z;rw[pairS_primIntForm p G5_V5_prim (by rw[mapV_comp_eq,show (residue R).comp (iZR R)=iZR _ from Subsingleton.elim _ _];exact mapV_G5_V5_prim_ne_zero _) (mapV_G5_V5_prim_ne_zero ℚ) s4 (hev.symm▸hG5),hev]
  have hF4_val:pairS R PK (mapDiv ιK (divHom 4 (mapV 4 aZQ F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ)))=valK R (iR (F4_prim p.x p.y p.z)):=by
    have hev:evalV 4 (mapV 4 (iZR R) F4_V4_prim) p.x p.y p.z=F4_prim p.x p.y p.z:=evalV_F4_V4_prim p.x p.y p.z;rw[pairS_primIntForm p F4_V4_prim (by rw[mapV_comp_eq,show (residue R).comp (iZR R)=iZR _ from Subsingleton.elim _ _];exact mapV_F4_V4_prim_ne_zero _) (mapV_F4_V4_prim_ne_zero ℚ) s6 (hev.symm▸hF4),hev]
  have hxmymz_val:=pairS_linForm_int p (-1) (-1) certLineXmYmZ_ne_zero_q (by simp[certLineXmYmZ_V1,mapV_linFormV1]) s5 (by simpa[sub_eq_add_neg,add_assoc] using hxmymz)
  have hxmz_val:=pairS_linForm_int p 0 (-1) certLineXmZ_ne_zero_q (by simp[certLineXmZ_V1,mapV_linFormV1]) s7 (by simpa[sub_eq_add_neg] using hxmz)
  have hknown0:=ptInterS_P0_known (K:=K) (R:=R)
  have hE2_exp:pairS R PK (mapDiv ιK (Eclean2 P).1)-pairS R (P0_pt K) (mapDiv ιK (Eclean2 P).1) =
      pairS R PK (mapDiv ιK ((fixB1-fixB2)-(fixA1-fixA2)-single (ptPlace (P1_pt ℚ)) 1+(2:ℤ)•single (ptPlace (P2_pt ℚ)) 1-(2:ℤ)•single (ptPlace (P4_pt ℚ)) 1)):=by
    dsimp only[Eclean2];simp only[map_sub,map_add,map_zsmul,pairS_sub,pairS_add,pairS_zsmul,mapDiv_ptPlace,mapPt_P1,mapPt_P2,mapPt_P4,pairS_single,one_mul,hknown0.1,hknown0.2.1,hknown0.2.2];have hA':=hA.2.2;have hB':=hB.2.2;rw[map_sub,pairS_sub] at hA' hB';dsimp only[PK,ιK];linarith [hA',hB']
  have hRHS_eq:pairS R PK (mapDiv ιK (Eclean2 P).1)-pairS R (P0_pt K) (mapDiv ιK (Eclean2 P).1)=valK R (ιK (psi2PrimVal P)):=by
    rw[hE2_exp,div_cancel_Eclean2 (certLineXmYmZ_ne_zero:=certLineXmYmZ_ne_zero_q) (certLineXmZ_ne_zero:=certLineXmZ_ne_zero_q),map_sub,map_sub,map_sub,map_add,pairS_sub,pairS_sub,pairS_sub,pairS_add,hG5_val,hxmymz_val certLineXmYmZ_ne_zero_q,hF4_val,hxmz_val certLineXmZ_ne_zero_q,pairS_H_Z p hz s8];simpa[sub_eq_add_neg,add_assoc] using valK_psi2PrimVal_eq hNK p
  rw[hRHS_eq,valK_rat_eq_mul_padicValRat R q hq_mem (psi2PrimVal_ne_zero hNK)] at hbridge;exact mul_left_cancel₀ (ne_of_gt (valK_prime_pos R q hq_mem)) hbridge
end GoodPrimesEval
end Stage4
end BdmtvSplitCartan13

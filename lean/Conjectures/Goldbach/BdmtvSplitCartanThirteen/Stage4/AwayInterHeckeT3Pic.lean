import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckePoints
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelJacobi
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayInterHeckeNanti
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayLocalGood

-- SPDX-License-Identifier: Apache-2.0

namespace BdmtvSplitCartan13
namespace Stage4
open scoped Polynomial Classical
open Stage2
private instance fact13_t3pic (F:Type*) [Field F] [CharZero F]:Fact ((13:F)≠0) :=
  ⟨by norm_num⟩
private lemma single_le_of_mem_supp {F:Type*} [Field F] [Fact ((13:F)≠0)]
    {D:Stage2.Div F} (hD:0<= D) {v:Place F} (hv:v∈D.support) :
    Finsupp.single v (1:ℤ)<= D:=fun u=>by
  by_cases hu:u=v
  · subst hu;rw[Finsupp.single_eq_same];have h1:=hD u;simp only[Finsupp.zero_apply] at h1
    have h2:=Finsupp.mem_support_iff.mp hv;omega
  · rw[Finsupp.single_eq_of_ne hu];exact hD u
private lemma mapDiv_mono {F L:Type*} [Field F] [Field L] [Fact ((13:F)≠0)] [Fact ((13:L)≠0)]
    (φ:F →+* L) {A B:Stage2.Div F} (h:A<= B):mapDiv φ A<= mapDiv φ B:=by
  have hnn:=mapDiv_nonneg φ (sub_nonneg.mpr h);rw[map_sub] at hnn;exact sub_nonneg.mp hnn
private lemma specDiv_mono {R K k:Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field K] [Fact ((13:K)≠0)] [Algebra R K] [IsFractionRing R K] [Field k] [Fact ((13:k)≠0)]
    (φ:R →+* k) {A B:Stage2.Div K} (h:A<= B):specDiv R φ A<= specDiv R φ B:=by
  have hnn:=specEff_nonneg (R:=R) φ (sub_nonneg.mpr h);rw[←specDiv_of_nonneg (R:=R) φ,map_sub] at hnn;exact sub_nonneg.mp hnn
private lemma specDiv_nonneg {R K k:Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field K] [Fact ((13:K)≠0)] [Algebra R K] [IsFractionRing R K] [Field k] [Fact ((13:k)≠0)]
    (φ:R →+* k) {E:Stage2.Div K} (hE:0<= E):0<= specDiv R φ E:=by
  rw[specDiv_of_nonneg (R:=R) φ hE];exact specEff_nonneg (R:=R) φ hE
private lemma specDiv_single_ne_zero {R K k:Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field K] [Fact ((13:K)≠0)] [Algebra R K] [IsFractionRing R K] [Field k] [Fact ((13:k)≠0)]
    (φ:R →+* k) (v:Place K):specDiv R φ (Finsupp.single v 1)≠0:=fun h0=>by
  have hd:=congrArg degDiv h0;rw[degDiv_specDiv (R:=R) φ,degDiv_single,map_zero] at hd;have:=placeDeg_pos v;omega
private lemma exists_mem_support_of_specDiv_mem {R K k:Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field K] [Fact ((13:K)≠0)] [Algebra R K] [IsFractionRing R K] [Field k] [Fact ((13:k)≠0)]
    (φ:R →+* k) {D:Stage2.Div K} {w:Place k} (hw:w∈(specDiv R φ D).support) :
    ∃ v∈D.support,w∈(specDiv R φ (Finsupp.single v 1)).support:=by
  by_contra hno;push Not at hno
  refine Finsupp.mem_support_iff.mp hw ?_
  conv_lhs=>rw[←Finsupp.sum_single D]
  rw[Finsupp.sum,map_sum,finsupp_sum_apply];refine Finset.sum_eq_zero fun v hv=>?_
  rw[show Finsupp.single v (D v)=D v•Finsupp.single v 1 by ext u;by_cases hu:u=v <;> simp[hu],map_zsmul,Finsupp.smul_apply,smul_eq_mul,Finsupp.notMem_support_iff.mp (hno v hv),mul_zero]
private lemma mem_support_of_le_pos {F:Type*} [Field F] [Fact ((13:F)≠0)]
    {A B:Stage2.Div F} (hA:0<= A) (hAB:A<= B) {v:Place F} (hv:v∈A.support):v∈B.support:=by
  have h1:=hA v;simp only[Finsupp.zero_apply] at h1;have h2:=Finsupp.mem_support_iff.mp hv;have h3:=hAB v;exact Finsupp.mem_support_iff.mpr (by omega)
private lemma poly_eq_zero_of_cofinite_roots {L:Type*} [Field L] [CharZero L]
    (p:Polynomial L) (S:Finset L) (h:∀ a:L,a∉S->p.eval a=0):p=0:=by
  by_contra hp
  obtain ⟨a,ha⟩:=Infinite.exists_notMem_finset (p.roots.toFinset ∪ S);rw[Finset.mem_union,not_or] at ha;exact ha.1 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (h a ha.2)))
private lemma effDiv_eq_sum_fin_ptPlace {L:Type*} [Field L] [CharZero L] [IsAlgClosed L] :
    ∀ (n:ℕ) {D:Stage2.Div L},0<= D->degDiv D=n->∃ Q:Fin n->QfPoint L,D=∑ i:Fin n,Finsupp.single (ptPlace (Q i)) (1:ℤ)
  | 0,D,hnn,hdeg=>⟨Fin.elim0,by
      simp only[Finset.univ_eq_empty,Finset.sum_empty];exact (eq_of_le_of_degDiv_eq hnn (by rw[map_zero,hdeg];rfl)).symm⟩
  | n+1,D,hnn,hdeg=>by
      have hne:D≠0:=fun h0=>by rw[h0,map_zero] at hdeg;omega
      obtain ⟨v,hv⟩:=Finsupp.support_nonempty_iff.mpr hne;obtain ⟨P,rfl⟩:=Stage3.exists_ptPlace_of_isAlgClosed v;have hsub_nn:0<= D-Finsupp.single (ptPlace P) 1:=sub_nonneg.mpr (single_le_of_mem_supp hnn hv)
      have hsub_deg:degDiv (D-Finsupp.single (ptPlace P) 1)=(n:ℤ):=by
        rw[map_sub,degDiv_single,placeDeg_ptPlace,hdeg];push_cast;ring
      obtain ⟨Q',hQ'⟩:=effDiv_eq_sum_fin_ptPlace n hsub_nn hsub_deg;refine ⟨Fin.cons P Q',?_⟩;rw[Fin.sum_univ_succ,Fin.cons_zero];simp only[Fin.cons_succ,←hQ'];abel
private lemma t2MCol_det_eq_prod_vieta {R:Type*} [CommRing R] {a b c x y z0 z1 z2:R}
    (he1:t2E1z x y 1=t2Den x y 1*(z0+z1+z2))
    (he2:t2E2z x y 1=t2Den x y 1*(z0*z1+z0*z2+z1*z2))
    (he3:t2E3z x y 1=t2Den x y 1*(z0*z1*z2)) :
    (t2MCol a (b-a) (c-a) x y 1).det =
      (t2Den x y 1)^3*(a*t2P3 x y 1-b*(t2P0 x y 1+t2P1 x y 1*z0+t2P2 x y 1*z0^2)+c*t2P3 x y 1*z0)*(a*t2P3 x y 1-b*(t2P0 x y 1+t2P1 x y 1*z1+t2P2 x y 1*z1^2)+c*t2P3 x y 1*z1)*(a*t2P3 x y 1-b*(t2P0 x y 1+t2P1 x y 1*z2+t2P2 x y 1*z2^2)+c*t2P3 x y 1*z2):=by
  simp only[t2MCol,Matrix.det_fin_three,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,he1,he2,he3];ring
private lemma t2Place_support_primary {L:Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {x y:L} (hQ:qfPoly x y 1=0) (hD:t2Den x y 1≠0) (hP3:t2P3 x y 1≠0)
    (u:Place L) (hu:u∈(T2Place (ptPlace (mkAffPt x y hQ))).support) :
    ∃ y' z':L,∃ hQ':qfPoly 1 y' z'=0,u=ptPlace (mkPt 1 y' z' (Or.inl one_ne_zero) hQ')/\t2Cubic x y 1 z'=0/\t2YRel x y 1 y' z'=0:=by
  have hchow:=evalDiv_T2Place_chowX hQ hD hP3;set P:=mkPt x y 1 (Or.inr (Or.inr one_ne_zero)) hQ;change u∈(T2Place (ptPlace P)).support at hu;have hnn:0<= T2Place (ptPlace P):=by rw[←T2Div_single_one];exact T2Div_nonneg (Finsupp.single_nonneg.mpr (by norm_num))
  obtain ⟨Q',hQ'_sum⟩:=effDiv_eq_sum_fin_ptPlace 3 hnn (by rw[degDiv_T2Place,placeDeg_ptPlace];norm_num)
  have hQ'_coords:∀ i:Fin 3,∃ y' z':L,∃ hQi:qfPoly 1 y' z'=0,Q' i=mkPt 1 y' z' (Or.inl one_ne_zero) hQi:=fun i=>by
    have hmem:ptPlace (Q' i)∈(T2Place (ptPlace P)).support:=by
      rw[hQ'_sum,Finsupp.mem_support_iff,finsupp_sum_apply]
      have h1:0< ∑ j:Fin 3,Finsupp.single (ptPlace (Q' j)) (1:ℤ) (ptPlace (Q' i)) :=
        Finset.sum_pos' (fun j _=>Finsupp.single_nonneg.mpr (by norm_num) _)
          ⟨i,Finset.mem_univ i,by rw[Finsupp.single_eq_same];norm_num⟩
      omega
    have hnotX:=Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hchow.1 hmem)
    induction hqi:Q' i using Quotient.inductionOn with
    | h t =>
      have htx:t.x≠0:=fun h0=>by
        have hpos:0< divHom 1 (linFormV1 (1:L) 0 0) linFormV1_100_ne_zero (ptPlace (Q' i)):=by
          rw[hqi];exact (divHom_ptPlace_pos_iff 1 _ linFormV1_100_ne_zero t.x t.y t.z t.hne t.hQ).mpr (by
            rw[evalV_linFormV1 _ _ _ _ _ _ t.hQ];simp[h0])
        omega
      have hQ1:qfPoly 1 (t.y*t.x⁻¹) (t.z*t.x⁻¹)=0:=by
        have h1:=qfPoly_homog t.x⁻¹ t.x t.y t.z;rw[inv_mul_cancel₀ htx,mul_comm t.x⁻¹ t.y,mul_comm t.x⁻¹ t.z,t.hQ,mul_zero] at h1;exact h1
      exact ⟨t.y*t.x⁻¹,t.z*t.x⁻¹,hQ1,mkPt_eq_iff.mpr ⟨t.x,htx,by ring,by field_simp[htx],by field_simp[htx]⟩⟩
  choose y' z' hQ'_i hQ'_eq using hQ'_coords
  let Pz:Polynomial L:=Polynomial.C (t2Den x y 1)*Polynomial.X^3-Polynomial.C (t2E1z x y 1)*Polynomial.X^2+Polynomial.C (t2E2z x y 1)*Polynomial.X-Polynomial.C (t2E3z x y 1)
  have hPz_deg:Pz.natDegree=3:=by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
      simp[Pz,hD]))
    have hd:∀ (a:L) (k:ℕ),(Polynomial.C a*Polynomial.X^k).natDegree<= k:=fun a k =>
      Polynomial.natDegree_mul_le.trans (by rw[Polynomial.natDegree_C,Polynomial.natDegree_X_pow,zero_add])
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le (hd _ 3) ((hd _ 2).trans (by decide))))
        ((by simpa using hd (t2E2z x y 1) 1:_<= 1).trans (by decide)))) (by rw[Polynomial.natDegree_C];decide))
  have hPz_lc:Pz.leadingCoeff=t2Den x y 1:=by
    rw[Polynomial.leadingCoeff,hPz_deg];simp[Pz]
  have hPz_spl:Pz.Splits:=IsAlgClosed.splits Pz;have hPz_card:Pz.roots.card=3:=by rw[←hPz_spl.natDegree_eq_card_roots,hPz_deg]
  let rl:=Pz.roots.toList;have hrl_len:rl.length=3:=by rw[Multiset.length_toList,hPz_card]
  let zr:Fin 3->L:=fun j=>rl.get (j.cast hrl_len.symm)
  have hPz_fac:Pz=Polynomial.C (t2Den x y 1)*((Polynomial.X-Polynomial.C (zr 0))*(Polynomial.X-Polynomial.C (zr 1))*(Polynomial.X-Polynomial.C (zr 2))):=by
    have h1:=hPz_spl.eq_prod_roots;rw[hPz_lc] at h1
    have hm:(Pz.roots.map fun a=>Polynomial.X-Polynomial.C a).prod =
        (Polynomial.X-Polynomial.C (zr 0))*(Polynomial.X-Polynomial.C (zr 1))*(Polynomial.X-Polynomial.C (zr 2)):=by
      rw[show Pz.roots=(rl:Multiset L) from (Multiset.coe_toList _).symm,Multiset.map_coe,Multiset.prod_coe]
      match hrl:rl with
      | [r0,r1,r2]=>simp[zr,hrl,mul_assoc]
      | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _=>simp at hrl_len
    rwa[hm] at h1
  have hPz_exp:Pz=Polynomial.C (t2Den x y 1)*Polynomial.X^3-Polynomial.C (t2Den x y 1*(zr 0+zr 1+zr 2))*Polynomial.X^2+Polynomial.C (t2Den x y 1*(zr 0*zr 1+zr 0*zr 2+zr 1*zr 2))*Polynomial.X-Polynomial.C (t2Den x y 1*(zr 0*zr 1*zr 2)):=by
    rw[hPz_fac];simp only[map_add,map_mul];ring
  have he1:t2E1z x y 1=t2Den x y 1*(zr 0+zr 1+zr 2):=by
    have hc:=congrArg (fun p=>p.coeff 2) hPz_exp
    simp only[Pz,Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C] at hc;norm_num at hc;exact hc
  have he2:t2E2z x y 1=t2Den x y 1*(zr 0*zr 1+zr 0*zr 2+zr 1*zr 2):=by
    have hc:=congrArg (fun p=>p.coeff 1) hPz_exp
    simp only[Pz,Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C] at hc;norm_num at hc;exact hc
  have he3:t2E3z x y 1=t2Den x y 1*(zr 0*zr 1*zr 2):=by
    have hc:=congrArg (fun p=>p.coeff 0) hPz_exp
    simp only[Pz,Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C] at hc;norm_num at hc;exact hc
  let yr:Fin 3->L:=fun j=>-(t2P0 x y 1+t2P1 x y 1*zr j+t2P2 x y 1*zr j^2)/t2P3 x y 1
  have hprod_eq:∀ a b c:L,∏ i:Fin 3,(a+b*y' i+c*z' i)=∏ j:Fin 3,(a+b*yr j+c*zr j):=fun a b c=>by
    let Fp:Polynomial L :=
      (∏ i:Fin 3,(Polynomial.X+Polynomial.C (b*y' i+c*z' i)))-(∏ j:Fin 3,(Polynomial.X+Polynomial.C (b*yr j+c*zr j)))
    have hFp0:Fp=0:=poly_eq_zero_of_cofinite_roots Fp
      (Finset.univ.image (fun i:Fin 3=>-(b*y' i+c*z' i)) ∪ {0}) fun a0 ha0=>by
        rw[Finset.mem_union,Finset.mem_image,Finset.mem_singleton,not_or] at ha0
        have ha_ne:∀ i:Fin 3,a0+b*y' i+c*z' i≠0:=fun i h0 =>
          ha0.1 ⟨i,Finset.mem_univ i,by linear_combination -h0⟩
        have hL0:linFormV1 a0 b c≠0:=fun h0=>ha0.2 (by
          have:=congrFun h0 ⟨(1,0,0),by decide⟩
          simpa[linFormV1,monToV,redMonCoeff] using this)
        have hdisj:Disjoint (divHom 1 (linFormV1 a0 b c) hL0).support (T2Place (ptPlace P)).support:=by
          rw[hQ'_sum,Finset.disjoint_right];intro v hv
          have hex:∃ i:Fin 3,v=ptPlace (Q' i):=by
            by_contra hno;push Not at hno
            exact Finsupp.mem_support_iff.mp hv (by rw[finsupp_sum_apply];exact Finset.sum_eq_zero fun i _=>Finsupp.single_eq_of_ne (hno i))
          rcases hex with ⟨i,rfl⟩;rw[hQ'_eq i,Finsupp.notMem_support_iff]
          exact le_antisymm (not_lt.mp fun hp=>ha_ne i (by
            have h1:=(divHom_ptPlace_pos_iff 1 _ hL0 1 (y' i) (z' i) (Or.inl one_ne_zero) (hQ'_i i)).mp hp;rw[evalV_linFormV1 _ _ _ _ _ _ (hQ'_i i)] at h1;simpa using h1)) (divHom_nonneg 1 _ hL0 _)
        have hev:=hchow.2 a0 b c hL0 hdisj;rw[hQ'_sum] at hev
        have hevL:evalDiv (toFuncFieldUnit 1 (linFormV1 a0 b c) hL0 /
            toFuncFieldUnit 1 (linFormV1 (1:L) 0 0) linFormV1_100_ne_zero)
            (∑ i:Fin 3,Finsupp.single (ptPlace (Q' i)) 1)=∏ i:Fin 3,(a0+b*y' i+c*z' i):=by
          rw[show (∑ i:Fin 3,Finsupp.single (ptPlace (Q' i)) (1:ℤ)) =
              ∑ i:Fin 3,Finsupp.single (ptPlace (mkPt 1 (y' i) (z' i) (Or.inl one_ne_zero) (hQ'_i i))) 1 from
            Finset.sum_congr rfl fun i _=>by rw[hQ'_eq i],evalDiv_sum_ptPlace]
          · exact Finset.prod_congr rfl fun i _=>by rw[evalV_linFormV1 _ _ _ _ _ _ (hQ'_i i),evalV_linFormV1 _ _ _ _ _ _ (hQ'_i i)];simp
          · intro i;rw[evalV_linFormV1 _ _ _ _ _ _ (hQ'_i i)];simpa using ha_ne i
          · intro i;rw[evalV_linFormV1 _ _ _ _ _ _ (hQ'_i i)];simp
        rw[hevL,t2MCol_det_eq_prod_vieta he1 he2 he3] at hev
        have hrhs:(t2Den x y 1^3*(a0*t2P3 x y 1-b*(t2P0 x y 1+t2P1 x y 1*zr 0+t2P2 x y 1*zr 0^2)+c*t2P3 x y 1*zr 0)*(a0*t2P3 x y 1-b*(t2P0 x y 1+t2P1 x y 1*zr 1+t2P2 x y 1*zr 1^2)+c*t2P3 x y 1*zr 1)*(a0*t2P3 x y 1-b*(t2P0 x y 1+t2P1 x y 1*zr 2+t2P2 x y 1*zr 2^2)+c*t2P3 x y 1*zr 2)) /
            (t2Den x y 1^3*t2P3 x y 1^3)=∏ j:Fin 3,(a0+b*yr j+c*zr j):=by
          rw[Fin.prod_univ_three];dsimp only[yr];field_simp[hD,hP3];ring
        rw[hrhs] at hev;simp only[Fp,Polynomial.eval_sub,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,←add_assoc];linear_combination hev
    have h0:=congrArg (Polynomial.eval a) hFp0;simp only[Fp,Polynomial.eval_sub,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_zero,←add_assoc] at h0;exact sub_eq_zero.mp h0
  have hex_i:∃ i0:Fin 3,u=ptPlace (Q' i0):=by
    by_contra hno;push Not at hno
    exact Finsupp.mem_support_iff.mp hu (by rw[hQ'_sum,finsupp_sum_apply];exact Finset.sum_eq_zero fun i _=>Finsupp.single_eq_of_ne (hno i))
  rcases hex_i with ⟨i0,rfl⟩
  have hvan:∀ t:L,∃ j:Fin 3,(yr j-y' i0)+t*(zr j-z' i0)=0:=fun t=>by
    have h1:=hprod_eq (-y' i0-t*z' i0) 1 t;rw[Finset.prod_eq_zero (Finset.mem_univ i0) (by ring)] at h1
    obtain ⟨j,_,hj⟩:=Finset.prod_eq_zero_iff.mp h1.symm;exact ⟨j,by linear_combination hj⟩
  choose f hf using fun k:Fin 4=>hvan (k.val:L)
  obtain ⟨k1,k2,hne,hfeq⟩:=Fintype.exists_ne_map_eq_of_card_lt f (by decide:Fintype.card (Fin 3)< Fintype.card (Fin 4))
  set j:=f k1;have h1:=hf k1;have h2:=hf k2;rw[←hfeq] at h2;have hkne:((k1.val:L)-(k2.val:L))≠0:=fun h0=>hne (Fin.ext (Nat.cast_injective (sub_eq_zero.mp h0)))
  have hz_eq:z' i0=zr j :=
    (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h1-h2:((k1.val:L)-(k2.val:L))*(zr j-z' i0)=0)).resolve_left hkne)).symm
  have hy_eq:y' i0=yr j:=by rw[hz_eq,sub_self,mul_zero,add_zero] at h1;exact (sub_eq_zero.mp h1).symm
  refine ⟨y' i0,z' i0,hQ'_i i0,congrArg ptPlace (hQ'_eq i0),?_,?_⟩
  · rw[hz_eq]
    have h0:Pz.eval (zr j)=0:=by rw[hPz_fac];simp only[Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C];clear_value j;fin_cases j <;> simp
    simpa[Pz,t2Cubic] using h0
  · rw[hy_eq,hz_eq];dsimp only[yr,t2YRel];field_simp[hP3];ring
private lemma chowW_prod_eq_of_evalDiv {L:Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {n:ℕ} {D:Stage2.Div L} (hnn:0<= D) (hdeg:degDiv D=n)
    {den:L} (hden:den≠0) (cwPoly:L->L->L->Polynomial L) (cwVal:L->L->L->L)
    (hcw_eval:∀ a0 b0 c0 s:L,(cwPoly a0 b0 c0).eval s=cwVal (s+a0) (s+b0) (s+c0))
    (hdisjW:Disjoint (divHom 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero).support D.support)
    (heval:∀ (a b c:L) (hL:linFormV1 a b c≠0),Disjoint (divHom 1 (linFormV1 a b c) hL).support D.support->evalDiv (toFuncFieldUnit 1 (linFormV1 a b c) hL /
        toFuncFieldUnit 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero) D=cwVal a b c/den) :
    ∃ Qs:Fin n->QfPoint L,D=∑ i:Fin n,Finsupp.single (ptPlace (Qs i)) (1:ℤ)/\(∀ i:Fin n,(Quotient.out (Qs i)).x+(Quotient.out (Qs i)).y+(Quotient.out (Qs i)).z≠0)/\∀ a0 b0 c0:L,(∏ i:Fin n,(a0*(Quotient.out (Qs i)).x+b0*(Quotient.out (Qs i)).y+c0*(Quotient.out (Qs i)).z))*den =
        (∏ i:Fin n,((Quotient.out (Qs i)).x+(Quotient.out (Qs i)).y+(Quotient.out (Qs i)).z))*cwVal a0 b0 c0:=by
  obtain ⟨Qs,hQs⟩:=effDiv_eq_sum_fin_ptPlace n hnn hdeg;let cx:Fin n->L:=fun i=>(Quotient.out (Qs i)).x
  let cy:Fin n->L:=fun i=>(Quotient.out (Qs i)).y
  let cz:Fin n->L:=fun i=>(Quotient.out (Qs i)).z
  have hQ_out:∀ i:Fin n,Qs i=mkPt (cx i) (cy i) (cz i) (Quotient.out (Qs i)).hne (Quotient.out (Qs i)).hQ :=
    fun i=>(Quotient.out_eq (Qs i)).symm
  have hw_ne:∀ i:Fin n,cx i+cy i+cz i≠0:=fun i h0=>by
    have hmem:ptPlace (Qs i)∈D.support:=by
      rw[hQs,Finsupp.mem_support_iff,finsupp_sum_apply]
      have h1:0< ∑ j:Fin n,Finsupp.single (ptPlace (Qs j)) (1:ℤ) (ptPlace (Qs i)) :=
        Finset.sum_pos' (fun j _=>Finsupp.single_nonneg.mpr (by norm_num) _)
          ⟨i,Finset.mem_univ i,by rw[Finsupp.single_eq_same];norm_num⟩
      omega
    have hpos:0< divHom 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero (ptPlace (Qs i)):=by
      rw[hQ_out i];exact (divHom_ptPlace_pos_iff 1 _ linFormV1_111_ne_zero _ _ _ _ _).mpr (by
        rw[evalV_linFormV1 _ _ _ _ _ _ (Quotient.out (Qs i)).hQ];simpa using h0)
    exact Finset.disjoint_left.mp hdisjW (Finsupp.mem_support_iff.mpr (ne_of_gt hpos)) hmem
  refine ⟨Qs,hQs,hw_ne,fun a0 b0 c0=>?_⟩
  let Fp:Polynomial L :=
    (∏ i:Fin n,(Polynomial.C (cx i+cy i+cz i)*Polynomial.X+Polynomial.C (a0*cx i+b0*cy i+c0*cz i)))*Polynomial.C den-Polynomial.C (∏ i:Fin n,(cx i+cy i+cz i))*cwPoly a0 b0 c0
  have hFp0:Fp=0:=poly_eq_zero_of_cofinite_roots Fp
    (Finset.univ.image (fun i:Fin n=>-(a0*cx i+b0*cy i+c0*cz i)/(cx i+cy i+cz i)) ∪ {-a0}) fun s hs=>by
      rw[Finset.mem_union,Finset.mem_image,Finset.mem_singleton,not_or] at hs
      have hs_ne:∀ i:Fin n,(s+a0)*cx i+(s+b0)*cy i+(s+c0)*cz i≠0:=fun i h0 =>
        hs.1 ⟨i,Finset.mem_univ i,(eq_div_of_mul_eq (hw_ne i) (by have hlin:s*(cx i+cy i+cz i)=-(a0*cx i+b0*cy i+c0*cz i):=(by linear_combination h0);exact hlin)).symm⟩
      have hLs:linFormV1 (s+a0) (s+b0) (s+c0)≠0:=fun h0=>hs.2 (by
        have:=congrFun h0 ⟨(1,0,0),by decide⟩
        have h1:s+a0=0:=by simpa[linFormV1,monToV,redMonCoeff] using this
        linear_combination h1)
      have hdisj:Disjoint (divHom 1 (linFormV1 (s+a0) (s+b0) (s+c0)) hLs).support D.support:=by
        rw[hQs,Finset.disjoint_right];intro v hv
        have hex:∃ i:Fin n,v=ptPlace (Qs i):=by
          by_contra hno;push Not at hno
          exact Finsupp.mem_support_iff.mp hv (by rw[finsupp_sum_apply];exact Finset.sum_eq_zero fun i _=>Finsupp.single_eq_of_ne (hno i))
        rcases hex with ⟨i,rfl⟩;rw[hQ_out i,Finsupp.notMem_support_iff]
        exact le_antisymm (not_lt.mp fun hp=>hs_ne i (by
          have h1:=(divHom_ptPlace_pos_iff 1 _ hLs _ _ _ _ _).mp hp;rw[evalV_linFormV1 _ _ _ _ _ _ (Quotient.out (Qs i)).hQ] at h1;exact h1)) (divHom_nonneg 1 _ hLs _)
      have hev:=heval (s+a0) (s+b0) (s+c0) hLs hdisj;rw[hQs] at hev
      have hevL:evalDiv (toFuncFieldUnit 1 (linFormV1 (s+a0) (s+b0) (s+c0)) hLs /
          toFuncFieldUnit 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero)
          (∑ i:Fin n,Finsupp.single (ptPlace (Qs i)) 1) =
          ∏ i:Fin n,(((s+a0)*cx i+(s+b0)*cy i+(s+c0)*cz i)/(cx i+cy i+cz i)):=by
        rw[show (∑ i:Fin n,Finsupp.single (ptPlace (Qs i)) (1:ℤ)) =
            ∑ i:Fin n,Finsupp.single (ptPlace (mkPt (cx i) (cy i) (cz i) (Quotient.out (Qs i)).hne (Quotient.out (Qs i)).hQ)) 1 from
          Finset.sum_congr rfl fun i _=>congrArg (fun p=>Finsupp.single (ptPlace p) (1:ℤ)) (hQ_out i),evalDiv_sum_ptPlace]
        · exact Finset.prod_congr rfl fun i _=>by rw[evalV_linFormV1 _ _ _ _ _ _ (Quotient.out (Qs i)).hQ,evalV_linFormV1 _ _ _ _ _ _ (Quotient.out (Qs i)).hQ];simp[cx,cy,cz]
        · intro i;rw[evalV_linFormV1 _ _ _ _ _ _ (Quotient.out (Qs i)).hQ];exact hs_ne i
        · intro i;rw[evalV_linFormV1 _ _ _ _ _ _ (Quotient.out (Qs i)).hQ];simpa using hw_ne i
      rw[hevL,Finset.prod_div_distrib,div_eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _=>hw_ne i) hden] at hev
      simp only[Fp,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,hcw_eval]
      rw[show (∏ i:Fin n,((cx i+cy i+cz i)*s+(a0*cx i+b0*cy i+c0*cz i))) =
          ∏ i:Fin n,((s+a0)*cx i+(s+b0)*cy i+(s+c0)*cz i) from
        Finset.prod_congr rfl fun i _=>by ring]
      linear_combination hev
  have h0:=congrArg (Polynomial.eval 0) hFp0;simp only[Fp,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_zero,mul_zero,zero_add,hcw_eval] at h0;exact sub_eq_zero.mp h0
private lemma T2Place_not_mem_Z0_of_chowW {x y z:ℚ} (hne:x≠0\/y≠0\/z≠0)
    (hQ:qfPoly x y z=0) (hW:t2DenW x y z≠0) (hZ:t2ChowW 0 0 1 x y z≠0) :
    let P:=mkPt x y z hne hQ
    (Place.inf .P1:Place ℚ)∉(T2Place (ptPlace P)).support/\(Place.inf .P2:Place ℚ)∉(T2Place (ptPlace P)).support:=by
  intro P;set L:=AlgebraicClosure ℚ;set ι:=Rat.castHom L
  have hWL:t2DenW (ι x) (ι y) (ι z)≠0:=fun h0=>hW (ι.injective (by
    rw[map_zero,←h0];simp[t2DenW,map_add,map_sub,map_mul,map_pow,map_ofNat]))
  have hZL:t2ChowW 0 0 1 (ι x) (ι y) (ι z)≠0:=fun h0=>hZ (ι.injective (by
    rw[map_zero,←h0];simp[t2ChowW,t2E3w,map_add,map_sub,map_mul,map_pow,map_ofNat]))
  have hneL:ι x≠0\/ι y≠0\/ι z≠0:=by
    rcases hne with h | h | h
    · exact Or.inl ((map_ne_zero_iff ι ι.injective).mpr h)
    · exact Or.inr (Or.inl ((map_ne_zero_iff ι ι.injective).mpr h))
    · exact Or.inr (Or.inr ((map_ne_zero_iff ι ι.injective).mpr h))
  have hQL:qfPoly (ι x) (ι y) (ι z)=0:=by rw[←map_qfPoly ι,hQ,map_zero]
  have hchow:=evalDiv_T2Place_chowW hneL hQL hWL;set PL:=mkPt (ι x) (ι y) (ι z) hneL hQL;have hnn:0<= T2Place (ptPlace PL):=by rw[←T2Div_single_one];exact T2Div_nonneg (Finsupp.single_nonneg.mpr (by norm_num))
  obtain ⟨Qs,hQs,hw_ne,hprod⟩:=chowW_prod_eq_of_evalDiv (n:=3) hnn (by rw[degDiv_T2Place,placeDeg_ptPlace];norm_num) hWL
    (fun a0 b0 c0=>t2ChowW (Polynomial.X+Polynomial.C a0) (Polynomial.C (b0-a0)) (Polynomial.C (c0-a0))
      (Polynomial.C (ι x)) (Polynomial.C (ι y)) (Polynomial.C (ι z)))
    (fun a b c=>t2ChowW a (b-a) (c-a) (ι x) (ι y) (ι z))
    (fun a0 b0 c0 s=>by
      change Polynomial.evalRingHom s _=_;simp only[t2ChowW,t2DenW,t2E1w,t2E2w,t2E3w,t2E1yw,t2E2yw,t2E3yw,t2M11w,t2M12w,t2M21w,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat,Polynomial.coe_evalRingHom,Polynomial.eval_X,Polynomial.eval_C];have h1:s+b0-(s+a0)=b0-a0:=by ring
      have h2:s+c0-(s+a0)=c0-a0:=by ring
      rw[h1,h2])
    hchow.1 hchow.2
  have hcz_ne:∀ i:Fin 3,(Quotient.out (Qs i)).z≠0:=fun i hzi=>by
    have h1:=hprod 0 0 1;simp only[zero_mul,zero_add,one_mul,sub_zero] at h1;rw[Finset.prod_eq_zero (Finset.mem_univ i) hzi,zero_mul] at h1;exact (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _=>hw_ne j) hZL) h1.symm
  have hnot_inf:∀ (Q0:QfPoint ℚ) (hx0 hy0:L) (hne0:hx0≠0\/hy0≠0\/(0:L)≠0) (hQ0:qfPoly hx0 hy0 0=0),mapPt ι Q0=mkPt hx0 hy0 0 hne0 hQ0->ptPlace Q0∉(T2Place (ptPlace P)).support:=fun Q0 hx0 hy0 hne0 hQ0 hmapQ hmem=>by
    have hmap:mapDiv ι (T2Place (ptPlace P))=T2Place (ptPlace PL):=by
      rw[←T2Div_single_one,mapDiv_T2Div,mapDiv_ptPlace,T2Div_single_one];rfl
    have hmemL:ptPlace (mapPt ι Q0)∈(T2Place (ptPlace PL)).support:=by
      rw[←hmap];refine mem_support_of_le_pos (mapDiv_nonneg ι (Finsupp.single_nonneg.mpr (by norm_num)))
        (mapDiv_mono ι (single_le_of_mem_supp (by rw[←T2Div_single_one];exact T2Div_nonneg (Finsupp.single_nonneg.mpr (by norm_num))) hmem)) ?_
      rw[mapDiv_ptPlace,Finsupp.mem_support_iff,Finsupp.single_eq_same];decide
    rw[hQs,Finsupp.mem_support_iff,finsupp_sum_apply] at hmemL
    have hex:∃ i:Fin 3,ptPlace (Qs i)=ptPlace (mapPt ι Q0):=by
      by_contra hno;push Not at hno
      exact hmemL (Finset.sum_eq_zero fun i _=>Finsupp.single_eq_of_ne (Ne.symm (hno i)))
    rcases hex with ⟨i,hi⟩
    have hpt:=(Quotient.out_eq (Qs i)).trans ((ptPlace_injective L hi).trans hmapQ);rcases mkPt_eq_iff.mp hpt with ⟨c,_,_,_,hz_eq⟩
    rw[mul_zero] at hz_eq;exact hcz_ne i hz_eq
  exact ⟨by rw[←ptPlace_P1];exact hnot_inf (P1_pt ℚ) 0 1 (Or.inr (Or.inl one_ne_zero)) (by unfold qfPoly;ring) (mapPt_P1 ι),by rw[←ptPlace_P2];exact hnot_inf (P2_pt ℚ) 1 1 (Or.inl one_ne_zero) (by unfold qfPoly;ring) (mapPt_P2 ι)⟩
private lemma t3Cw_P3_vals :
    ∀ i:Fin 15,evalDeg5 (t3CwVec i) (1:ℤ) 0 1 =
      (![-164400,-155280,-64080,-12720,-960,-200520,-142560,-37800,-3600,-88560,-42120,-5400,-16560,-3960,-1080]:Fin 15->ℤ) i:=by decide +kernel
private lemma t3ChowW_P3_on_P6 {R:Type*} [CommRing R] (t:R) :
    t3ChowW (2+3*t) (-5*t-(2+3*t)) (-5-(2+3*t)) 1 0 1=0:=by
  have hv:∀ i:Fin 15,evalDeg5 (t3CwVec i) (1:R) 0 1 =
      ((![-164400,-155280,-64080,-12720,-960,-200520,-142560,-37800,-3600,-88560,-42120,-5400,-16560,-3960,-1080]:Fin 15->ℤ) i:R):=fun i=>by
    have h:=congrArg (Int.castRingHom R) (t3Cw_P3_vals i);rw[map_evalDeg5,map_one,map_zero] at h;simpa using h
  unfold t3ChowW;simp only[hv];norm_num;ring
private lemma P6_mem_support_T3DivPt_P3:ptPlace (P6_pt ℚ)∈(T3DivPt (P3_pt ℚ)).support:=by
  set L:=AlgebraicClosure ℚ;set ι:=Rat.castHom L;have hchow:=evalDiv_T3DivPt_chowW (x:=(1:ℚ)) (y:=0) (z:=1) (Or.inl one_ne_zero) (by unfold qfPoly;ring)
  change Disjoint _ (mapDiv ι (T3DivPt (P3_pt ℚ))).support/\_ at hchow
  have hdenW:t3DenW (1:L) 0 1≠0:=by
    have h:=congrArg (Int.castRingHom L) (t3Cw_P3_vals 0);rw[map_evalDeg5,map_one,map_zero] at h;change evalDeg5 (t3CwVec 0) (1:L) 0 1≠0;rw[h];norm_num
  obtain ⟨Qs,hQs,_,hprod⟩:=chowW_prod_eq_of_evalDiv (mapDiv_nonneg ι (T3DivPt_nonneg _))
    (by rw[degDiv_mapDiv,degDiv_T3DivPt];rfl) hdenW
    (fun a0 b0 c0=>t3ChowW (Polynomial.X+Polynomial.C a0) (Polynomial.C (b0-a0)) (Polynomial.C (c0-a0)) 1 0 1)
    (fun a b c=>t3ChowW a (b-a) (c-a) 1 0 1)
    (fun a0 b0 c0 s=>by
      change Polynomial.evalRingHom s _=_;simp only[t3ChowW,map_add,map_mul,map_pow,map_evalDeg5 (Polynomial.evalRingHom s),Polynomial.coe_evalRingHom,Polynomial.eval_X,Polynomial.eval_C,map_one,map_zero];have h1:s+b0-(s+a0)=b0-a0:=by ring
      have h2:s+c0-(s+a0)=c0-a0:=by ring
      rw[h1,h2])
    hchow.1 (fun a b c hL hd=>by have h2:=hchow.2 a b c hL hd;simp only[map_one,map_zero] at h2;exact h2)
  have hvan:∀ t:L,∃ i:Fin 4,(2*(Quotient.out (Qs i)).x-5*(Quotient.out (Qs i)).z)+t*(3*(Quotient.out (Qs i)).x-5*(Quotient.out (Qs i)).y)=0:=fun t=>by
    have h1:=hprod (2+3*t) (-5*t) (-5);rw[t3ChowW_P3_on_P6 t,mul_zero] at h1;obtain ⟨i,_,hi⟩:=Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_right hdenW);exact ⟨i,by linear_combination hi⟩
  choose f hf using fun k:Fin 5=>hvan (k.val:L)
  obtain ⟨k1,k2,hne,hfeq⟩:=Fintype.exists_ne_map_eq_of_card_lt f (by decide:Fintype.card (Fin 4)< Fintype.card (Fin 5))
  set i0:=f k1;have h1:=hf k1;have h2:=hf k2;rw[←hfeq] at h2;have hkne:((k1.val:L)-(k2.val:L))≠0:=fun h0=>hne (Fin.ext (Nat.cast_injective (sub_eq_zero.mp h0)))
  have h35:3*(Quotient.out (Qs i0)).x-5*(Quotient.out (Qs i0)).y=0 :=
    (mul_eq_zero.mp (by linear_combination h1-h2:((k1.val:L)-(k2.val:L))*_=0)).resolve_left hkne
  have h25:2*(Quotient.out (Qs i0)).x-5*(Quotient.out (Qs i0)).z=0:=by rw[h35,mul_zero,add_zero] at h1;exact h1
  have hQi0:Qs i0=P6_pt L:=by
    rw[←Quotient.out_eq (Qs i0)]
    generalize Quotient.out (Qs i0)=t0 at h25 h35 ⊢
    have hcz0:t0.z≠0:=fun hz0=>by
      have hx0:t0.x=0:=by linear_combination (1/2:L)*(h25+5*hz0)
      have hy0:t0.y=0:=by linear_combination (1/5:L)*(3*hx0-h35)
      rcases t0.hne with h | h | h <;> [exact h hx0;exact h hy0;exact h hz0]
    exact mkPt_eq_iff.mpr ⟨t0.z/2,div_ne_zero hcz0 (by norm_num),by linear_combination (1/2:L)*h25,by linear_combination (1/10:L)*(3*h25-2*h35),by ring⟩
  have hmemL:ptPlace (P6_pt L)∈(mapDiv ι (T3DivPt (P3_pt ℚ))).support:=by
    rw[hQs,Finsupp.mem_support_iff,finsupp_sum_apply]
    have hpos:0< ∑ j:Fin 4,Finsupp.single (ptPlace (Qs j)) (1:ℤ) (ptPlace (P6_pt L)) :=
      Finset.sum_pos' (fun j _=>Finsupp.single_nonneg.mpr (by norm_num) _)
        ⟨i0,Finset.mem_univ i0,by rw[hQi0,Finsupp.single_eq_same];norm_num⟩
    exact ne_of_gt hpos
  by_contra hnot
  have hdisj:Disjoint (Finsupp.single (ptPlace (P6_pt ℚ)) (1:ℤ)).support (T3DivPt (P3_pt ℚ)).support:=by
    rw[Finset.disjoint_left];intro v hv;rw[Finset.mem_singleton.mp (Finsupp.support_single_subset hv)];exact hnot
  have hdisjL:=disjoint_mapDiv_eff ι (Finsupp.single_nonneg.mpr (by norm_num)) (T3DivPt_nonneg _) hdisj
  rw[mapDiv_ptPlace,mapPt_P6 ι] at hdisjL;exact Finset.disjoint_left.mp hdisjL (Finsupp.mem_support_iff.mpr (by simp)) hmemL
private lemma specDiv_resAtPt_mapDiv (P:QfPoint ℚ) (D:Stage2.Div ℚ) :
    specDiv (placeValRing (ptPlace P)) (resAtPt P).toRingHom (mapDiv (Rat.castHom (QfFuncField ℚ)) D)=D:=by
  let R:=placeValRing (ptPlace P)
  have h:=specDiv_mapDiv_comm (R:=ℚ) (S:=R) (K:=ℚ) (KS:=QfFuncField ℚ) (k:=ℚ) (kS:=ℚ)
    (algebraMap ℚ R) (Rat.castHom (QfFuncField ℚ)) (RingHom.id ℚ) (resAtPt P).toRingHom (RingHom.id ℚ)
    Function.surjective_id (by ext q;simp) (by ext q;exact (resAtPt P).commutes q) D
  rw[h,mapDiv_id];exact mapDiv_id D
private lemma map_t3_prefactors {A B:Type} [CommRing A] [CommRing B] (f:A →+* B) (a b c:A) :
    f (t3Den a b c)=t3Den (f a) (f b) (f c)/\f (t2Den a b c)=t2Den (f a) (f b) (f c)/\f (t2P3 a b c)=t2P3 (f a) (f b) (f c)/\f (t3A3 a b c)=t3A3 (f a) (f b) (f c)/\f (t3A4 a b c)=t3A4 (f a) (f b) (f c) :=
  ⟨by simp[t3Den,map_ofNat],by simp[t2Den,map_ofNat],by simp[t2P3,map_ofNat],by simp[t3A3,map_ofNat],by simp[t3A4,map_ofNat]⟩
private lemma V4_T3_prefactors_ne_zero :
    let K:=QfFuncField ℚ;let L:=AlgebraicClosure K;let ι:=algebraMap K L
    ∀ (zk yk:L),t3QuarticHom (ι (affXK ℚ)) (ι (affYK ℚ)) 1 1 zk=0->t3YRelHom (ι (affXK ℚ)) (ι (affYK ℚ)) 1 1 yk zk=0->zk≠0->t3Den zk⁻¹ (yk*zk⁻¹) 1≠0/\t2Den zk⁻¹ (yk*zk⁻¹) 1≠0/\t2P3 zk⁻¹ (yk*zk⁻¹) 1≠0/\t3A3 zk⁻¹ (yk*zk⁻¹) 1+t3A4 zk⁻¹ (yk*zk⁻¹) 1*(ι (affXK ℚ))⁻¹≠0:=by
  intro K L ι;set R3:=placeValRing (ptPlace (P3_pt ℚ));set φ3:=(resAtPt (P3_pt ℚ)).toRingHom
  obtain ⟨M,_,_,ιM,S,_,_,_,_,_,ιRS,kS,_,_,ψ,ιk,_,_,hcommK,hcommk,hsplitM⟩ :=
    exists_splitting_dvr_over φ3 (resAtPt_surj (P3_pt ℚ)) (resAtPt_ker (P3_pt ℚ)) E3_K (Finsupp.single_nonneg.mpr (by norm_num))
  have:CharZero M:=⟨fun a b h=>Nat.cast_injective ((ιM.comp (Rat.castHom K)).injective (by simpa using h))⟩
  have:CharZero kS:=⟨fun a b h=>Nat.cast_injective (ιk.injective (by simpa using h))⟩
  have hE3M_nn:0<= mapDiv ιM E3_K:=mapDiv_nonneg ιM (Finsupp.single_nonneg.mpr (by norm_num))
  have hspecM:specDiv S ψ (mapDiv ιM E3_K)=mapDiv ιk (T3DivPt (P3_pt ℚ)) :=
    specDiv_mapDiv_comm ιRS ιM φ3 ψ ιk (resAtPt_surj (P3_pt ℚ)) hcommK hcommk E3_K
  have hP6_kS:ptPlace (P6_pt kS)∈(specDiv S ψ (mapDiv ιM E3_K)).support:=by
    rw[hspecM];refine mem_support_of_le_pos (mapDiv_nonneg ιk (Finsupp.single_nonneg.mpr (by norm_num)))
      (mapDiv_mono ιk (single_le_of_mem_supp (T3DivPt_nonneg _) P6_mem_support_T3DivPt_P3)) ?_
    rw[mapDiv_ptPlace,mapPt_P6 ιk,Finsupp.mem_support_iff,Finsupp.single_eq_same];decide
  obtain ⟨v0,hv0,hP6_v0⟩:=exists_mem_support_of_specDiv_mem ψ hP6_kS;obtain ⟨Q0,rfl⟩:=hsplitM v0 hv0
  have hQ0_spec:specPt S ψ Q0=P6_pt kS:=by
    rw[specDiv_ptPlace (R:=S) ψ Q0] at hP6_v0;exact ptPlace_injective kS (Finset.mem_singleton.mp (Finsupp.support_single_subset hP6_v0)).symm
  obtain ⟨xS,yS,zS,hQS,hprimS,hQ0_mk⟩:=Stage2.exists_primitive_pt (R:=S) ψ Q0;rcases mkPt_eq_iff.mp ((specPt_mkPt_primitive (R:=S) ψ hQS hprimS).symm.trans (hQ0_mk▸hQ0_spec)) with ⟨c6,hc6,hx6,hy6,hz6⟩
  obtain ⟨haffX_R3,_,hφx3,_⟩:=resAtPt_aff (a:=(1:ℚ)) (b:=0) (by unfold qfPoly;ring)
  let xS_aff:S:=ιRS ⟨affXK ℚ,haffX_R3⟩;have hxS_aff_M:algebraMap S M xS_aff=ιM (affXK ℚ):=RingHom.congr_fun hcommK ⟨affXK ℚ,haffX_R3⟩
  have hψ_xaff:ψ xS_aff=1:=by
    have h1:=RingHom.congr_fun hcommk ⟨affXK ℚ,haffX_R3⟩;dsimp only[RingHom.comp_apply] at h1;rw[h1,show φ3 ⟨affXK ℚ,haffX_R3⟩=1 from hφx3,map_one]
  set LM:=AlgebraicClosure M;let:Algebra K LM:=((algebraMap M LM).comp ιM).toAlgebra;let eM:L →ₐ[K] LM:=IsAlgClosed.lift;have heM_ι:∀ c:QfFuncField ℚ,eM (algebraMap (QfFuncField ℚ) (AlgebraicClosure (QfFuncField ℚ)) c)=algebraMap M LM (ιM c):=fun c=>eM.commutes c
  obtain ⟨zkL,ykL,hQL,_,hzkL_ne,hCL,hYL,_,hsplL⟩:=mapDiv_E3_K_splits
  have hQ0_LM:ptPlace (mapPt (algebraMap M LM) Q0)∈(mapDiv ((algebraMap M LM).comp ιM) E3_K).support:=by
    rw[mapDiv_comp];refine mem_support_of_le_pos (mapDiv_nonneg _ (Finsupp.single_nonneg.mpr (by norm_num)))
      (mapDiv_mono (algebraMap M LM) (single_le_of_mem_supp hE3M_nn hv0)) ?_
    rw[mapDiv_ptPlace,Finsupp.mem_support_iff,Finsupp.single_eq_same];decide
  have hspl_LM:mapDiv ((algebraMap M LM).comp ιM) E3_K =
      ∑ k:Fin 4,Finsupp.single (ptPlace (mapPt eM.toRingHom (mkPt 1 (ykL k) (zkL k) (Or.inl one_ne_zero) (hQL k)))) 1:=by
    rw[show (algebraMap M LM).comp ιM=eM.toRingHom.comp (algebraMap K (AlgebraicClosure K)) from
      RingHom.ext fun c=>(heM_ι c).symm,mapDiv_comp,hsplL,map_sum]
    exact Finset.sum_congr rfl fun k _=>mapDiv_ptPlace eM.toRingHom _
  rw[hspl_LM,Finsupp.mem_support_iff,finsupp_sum_apply] at hQ0_LM
  have hex_k0:∃ k0:Fin 4,mapPt (algebraMap M LM) Q0 =
      mapPt eM.toRingHom (mkPt 1 (ykL k0) (zkL k0) (Or.inl one_ne_zero) (hQL k0)):=by
    by_contra hno;push Not at hno
    exact hQ0_LM (Finset.sum_eq_zero fun k _=>Finsupp.single_eq_of_ne (fun h=>hno k (ptPlace_injective LM h)))
  rcases hex_k0 with ⟨k0,hk0⟩
  let:Fact (Irreducible q4K):=⟨q4K_irred_and_aux.1⟩;let z4:L4_T3:=AdjoinRoot.root q4K
  have hden_z4:algebraMap K L4_T3 (t3A3 (affXK ℚ) (affYK ℚ) 1)+algebraMap K L4_T3 (t3A4 (affXK ℚ) (affYK ℚ) 1)*z4≠0:=fun h0=>by
    let P1:Polynomial K:=Polynomial.C (t3A3 (affXK ℚ) (affYK ℚ) 1)+Polynomial.C (t3A4 (affXK ℚ) (affYK ℚ) 1)*Polynomial.X
    have hP1_ne:P1≠0:=fun hp0=>by
      have hc0:t3A3 (affXK ℚ) (affYK ℚ) 1=0:=by simpa[P1] using congrArg (fun p=>p.coeff 0) hp0
      have hc1:t3A4 (affXK ℚ) (affYK ℚ) 1=0:=by simpa[P1] using congrArg (fun p=>p.coeff 1) hp0
      rcases q4K_irred_and_aux.2.2.2.2.2 with h | h <;> [exact h hc0;exact h hc1]
    have hP1_deg:P1.natDegree<= 1:=(Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    have hdvd:q4K ∣ P1:=AdjoinRoot.mk_eq_zero.mp (by rw[←AdjoinRoot.aeval_eq];simpa[P1,z4] using h0)
    have hle:=Polynomial.natDegree_le_of_dvd hdvd hP1_ne;rw[q4K_irred_and_aux.2.1] at hle;omega
  let y4:L4_T3:=-(algebraMap K L4_T3 (t3A0 (affXK ℚ) (affYK ℚ) 1)+algebraMap K L4_T3 (t3A1 (affXK ℚ) (affYK ℚ) 1)*z4+algebraMap K L4_T3 (t3A2 (affXK ℚ) (affYK ℚ) 1)*z4^2) /
    (algebraMap K L4_T3 (t3A3 (affXK ℚ) (affYK ℚ) 1)+algebraMap K L4_T3 (t3A4 (affXK ℚ) (affYK ℚ) 1)*z4)
  have hlift:∀ {F':Type} [Field F'] (φ:K →+* F') (z y:F'),t3QuarticHom (φ (affXK ℚ)) (φ (affYK ℚ)) 1 1 z=0->t3YRelHom (φ (affXK ℚ)) (φ (affYK ℚ)) 1 1 y z=0->∃ σ:L4_T3 →+* F',(∀ c:K,σ (algebraMap K L4_T3 c)=φ c)/\σ z4=z/\σ y4=y:=fun {F'} _ φ z y hC hY=>by
    have hrt:Polynomial.eval₂ φ z q4K=0:=by
      have heq:Polynomial.eval₂ φ z q4K=t3QuarticHom (φ (affXK ℚ)) (φ (affYK ℚ)) 1 1 z:=by
        simp only[q4K,Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X_pow,Polynomial.eval₂_X];simp only[t3QuarticHom,t3Den,t3E1z,t3E2z,t3E3z,t3E4z,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat,map_one];ring
      rw[heq,hC]
    let σ:L4_T3 →+* F':=AdjoinRoot.lift φ z hrt;have hσc:∀ c:K,σ (algebraMap K L4_T3 c)=φ c:=fun _=>AdjoinRoot.lift_of hrt
    have hσz:σ z4=z:=AdjoinRoot.lift_root hrt
    have hdenF:t3A3 (φ (affXK ℚ)) (φ (affYK ℚ)) 1+t3A4 (φ (affXK ℚ)) (φ (affYK ℚ)) 1*z≠0:=by
      have hm:=(map_ne_zero_iff σ σ.injective).mpr hden_z4;rw[map_add,map_mul,hσc,hσc,hσz] at hm;simpa[t3A3,t3A4,map_add,map_sub,map_mul,map_pow,map_ofNat] using hm
    refine ⟨σ,hσc,hσz,?_⟩;simp only[y4,map_div₀,map_neg,map_add,map_mul,map_pow,hσc,hσz];have ha0:φ (t3A0 (affXK ℚ) (affYK ℚ) 1)=t3A0 (φ (affXK ℚ)) (φ (affYK ℚ)) 1:=by simp[t3A0,map_ofNat]
    have ha1:φ (t3A1 (affXK ℚ) (affYK ℚ) 1)=t3A1 (φ (affXK ℚ)) (φ (affYK ℚ)) 1:=by simp[t3A1,map_ofNat]
    have ha2:φ (t3A2 (affXK ℚ) (affYK ℚ) 1)=t3A2 (φ (affXK ℚ)) (φ (affYK ℚ)) 1:=by simp[t3A2,map_ofNat]
    have ha3:φ (t3A3 (affXK ℚ) (affYK ℚ) 1)=t3A3 (φ (affXK ℚ)) (φ (affYK ℚ)) 1:=by simp[t3A3,map_ofNat]
    have ha4:φ (t3A4 (affXK ℚ) (affYK ℚ) 1)=t3A4 (φ (affXK ℚ)) (φ (affYK ℚ)) 1:=by simp[t3A4,map_ofNat]
    rw[ha0,ha1,ha2,ha3,ha4];exact div_eq_of_eq_mul hdenF (by unfold t3YRelHom at hY;linear_combination -hY)
  have hC0:t3QuarticHom (((algebraMap M LM).comp ιM) (affXK ℚ)) (((algebraMap M LM).comp ιM) (affYK ℚ)) 1 1 (eM (zkL k0))=0:=by
    have h1:=congrArg eM.toRingHom (hCL k0);rw[map_zero] at h1;rw[←h1];simp only[t3QuarticHom,t3Den,t3E1z,t3E2z,t3E3z,t3E4z,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat,map_one,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,heM_ι]
  have hY0:t3YRelHom (((algebraMap M LM).comp ιM) (affXK ℚ)) (((algebraMap M LM).comp ιM) (affYK ℚ)) 1 1 (eM (ykL k0)) (eM (zkL k0))=0:=by
    have h1:=congrArg eM.toRingHom (hYL k0);rw[map_zero] at h1;rw[←h1];simp only[t3YRelHom,t3A0,t3A1,t3A2,t3A3,t3A4,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat,map_one,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,heM_ι]
  obtain ⟨σ0,hσ0c,hσ0z,hσ0y⟩:=hlift ((algebraMap M LM).comp ιM) (eM (zkL k0)) (eM (ykL k0)) hC0 hY0;rw[hQ0_mk] at hk0;rcases mkPt_eq_iff.mp hk0 with ⟨cM,hcM,hxM,hyM,hzM⟩
  dsimp only[AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom] at hxM hyM hzM;simp only[map_one] at hxM
  have hkill:∀ (d:ℕ) (F:∀ {A:Type} [CommRing A],A->A->A->A->A),(∀ {A B:Type} [CommRing A] [CommRing B] (f:A →+* B) u a b c,f (F u a b c)=F (f u) (f a) (f b) (f c))->(∀ {A:Type} [CommRing A] (t u a b c:A),F u (t*a) (t*b) (t*c)=t^d*F u a b c)->F (1:kS) 5 3 2≠0->F (algebraMap K L4_T3 (affXK ℚ)) z4⁻¹ (y4*z4⁻¹) 1≠0:=fun d F hmap hhom hP6 h0=>by
    have h1:F (algebraMap M LM (ιM (affXK ℚ))) 1 (eM (ykL k0)) (eM (zkL k0))=0:=by
      have h2:=congrArg σ0 h0;rw[hmap,map_zero,map_inv₀,map_mul,map_inv₀,map_one,hσ0c,hσ0z,hσ0y] at h2;dsimp only[RingHom.comp_apply] at h2;have hz0:eM (zkL k0)≠0:=(map_ne_zero_iff eM.toRingHom eM.toRingHom.injective).mpr (hzkL_ne k0);have h3:=hhom (eM (zkL k0)) (algebraMap M LM (ιM (affXK ℚ))) (eM (zkL k0))⁻¹ (eM (ykL k0)*(eM (zkL k0))⁻¹) 1;rwa[h2,mul_zero,mul_inv_cancel₀ hz0,mul_one,mul_comm (eM (zkL k0)),mul_assoc,inv_mul_cancel₀ hz0,mul_one] at h3
    have hS0:F xS_aff xS yS zS=0:=by
      apply IsFractionRing.injective S M;apply (algebraMap M LM).injective;rw[map_zero,map_zero,hmap,hmap,hxS_aff_M,hxM,hyM,hzM,hhom,h1,mul_zero]
    have hψ0:=congrArg ψ hS0;rw[hmap,map_zero,hψ_xaff,hx6,hy6,hz6,hhom] at hψ0;exact hP6 ((mul_eq_zero.mp hψ0).resolve_left (pow_ne_zero d hc6))
  have h1:=hkill 4 (fun _ a b c=>t3Den a b c) (fun f _ a b c=>(map_t3_prefactors f a b c).1)
    (fun t _ a b c=>by simp only[t3Den];ring) (by unfold t3Den;norm_num)
  have h2:=hkill 3 (fun _ a b c=>t2Den a b c) (fun f _ a b c=>(map_t3_prefactors f a b c).2.1)
    (fun t _ a b c=>by simp only[t2Den];ring) (by unfold t2Den;norm_num)
  have h3:=hkill 3 (fun _ a b c=>t2P3 a b c) (fun f _ a b c=>(map_t3_prefactors f a b c).2.2.1)
    (fun t _ a b c=>by simp only[t2P3];ring) (by unfold t2P3;norm_num)
  have h4:=hkill 4 (fun u a b c=>u*t3A3 a b c+t3A4 a b c)
    (fun f u a b c=>by rw[map_add,map_mul,(map_t3_prefactors f a b c).2.2.2.1,(map_t3_prefactors f a b c).2.2.2.2])
    (fun t u a b c=>by simp only[t3A3,t3A4];ring) (by unfold t3A3 t3A4;norm_num)
  intro zk yk hC hY _;obtain ⟨σ,hσc,hσz,hσy⟩:=hlift ι zk yk hC hY;have hxL:ι (affXK ℚ)≠0:=(map_ne_zero_iff ι ι.injective).mpr (affXK_ne_zero ℚ);have hmσ:=map_t3_prefactors σ z4⁻¹ (y4*z4⁻¹) 1;have hz_im:σ z4⁻¹=zk⁻¹:=by rw[map_inv₀,hσz]
  have hy_im:σ (y4*z4⁻¹)=yk*zk⁻¹:=by rw[map_mul,map_inv₀,hσy,hσz]
  refine ⟨fun h0=>h1 (σ.injective (by rw[map_zero,hmσ.1,hz_im,hy_im,map_one,h0])),fun h0=>h2 (σ.injective (by rw[map_zero,hmσ.2.1,hz_im,hy_im,map_one,h0])),fun h0=>h3 (σ.injective (by rw[map_zero,hmσ.2.2.1,hz_im,hy_im,map_one,h0])),fun h0=>h4 (σ.injective (by
      rw[map_zero,map_add,map_mul,hσc,hmσ.2.2.2.1,hmσ.2.2.2.2,hz_im,hy_im,map_one];have hm:ι (affXK ℚ)*(t3A3 zk⁻¹ (yk*zk⁻¹) 1+t3A4 zk⁻¹ (yk*zk⁻¹) 1*(ι (affXK ℚ))⁻¹)=0:=by rw[h0,mul_zero]
      linear_combination hm-t3A4 zk⁻¹ (yk*zk⁻¹) 1*mul_inv_cancel₀ hxL))⟩
private lemma Nanti0_V5_gen_ne_zero:Nanti0_V5 (affXK ℚ) (affYK ℚ) 1≠0:=fun h0=>by
  have hev:=congrArg (fun v=>evalV 5 v 0 1 0) h0
  rw[evalV_Nanti0_V5,show evalV 5 (0:V 5 (QfFuncField ℚ)) 0 1 0=0 by simp[evalV],Nanti0_antisymm,←evalV_Nanti0_V5,Nanti0_P1_eq] at hev
  have h1:evalV 5 ((16:QfFuncField ℚ)•F1_V5 (QfFuncField ℚ)) (affXK ℚ) (affYK ℚ) 1=0:=by linear_combination -hev
  have hm:∀ f:ℚ →+* QfFuncField ℚ,mapV 5 f (F1_V5 ℚ)=F1_V5 (QfFuncField ℚ):=fun f=>by
    rw[F1_V5,F1_V5,mapV_mkV5];congr 1;funext i;simp
  have h2:(16:QfFuncField ℚ)*toFuncField 5 (F1_V5 ℚ)=0:=by
    rw[toFuncField_eq_evalV,hm _,←h1];simp[evalV,Finset.mul_sum,mul_assoc]
  exact F1_V5_ne_zero (toFuncField_injective 5 ((mul_eq_zero.mp h2).resolve_left (by norm_num) |>.trans (map_zero _).symm))
private lemma specDiv_D_K_P1 :
    let R1:=placeValRing (ptPlace (P1_pt ℚ));let φ1:=(resAtPt (P1_pt ℚ)).toRingHom
    specDiv R1 φ1 (divHom 5 (Nanti0_V5 (affXK ℚ) (affYK ℚ) 1) Nanti0_V5_gen_ne_zero) =
      Finsupp.single (ptPlace (P1_pt ℚ)) 1+Finsupp.single U3_F1 1+Finsupp.single V_R4B0 1+Finsupp.single U12_F1 1:=by
  intro R1 φ1;set D_K:Stage2.Div (QfFuncField ℚ):=divHom 5 (Nanti0_V5 (affXK ℚ) (affYK ℚ) 1) Nanti0_V5_gen_ne_zero;rw[←divHom_F1_eq]
  have hx1:HasOrdGe (ptPlace (P1_pt ℚ)) (affXK ℚ / affYK ℚ) 2:=fun hne=>by
    have hu:Units.mk0 (affXK ℚ / affYK ℚ) hne=Units.mk0 (affXK ℚ) (affXK_ne_zero ℚ)/Units.mk0 (affYK ℚ) (affYK_ne_zero ℚ):=Units.ext rfl;rw[ptPlace_P1,hu,ordAt_div,ordAt_inf_affXK_P1 ℚ,ordAt_inf_affYK ℚ .P1];norm_num
  have hz1:HasOrdGe (ptPlace (P1_pt ℚ)) (1/affYK ℚ) 1:=fun hne=>by
    have hu:Units.mk0 (1/affYK ℚ) hne=(Units.mk0 (affYK ℚ) (affYK_ne_zero ℚ))⁻¹:=Units.ext (one_div _);rw[ptPlace_P1,hu,ordAt_inv,ordAt_inf_affYK ℚ .P1];norm_num
  let x1R:R1:=⟨affXK ℚ / affYK ℚ,mem_valRing_of_HasOrdGe (hx1.mono (by omega))⟩
  let z1R:R1:=⟨1/affYK ℚ,mem_valRing_of_HasOrdGe (hz1.mono (by omega))⟩
  have hφ1_0:∀ (r:R1),HasOrdGe (ptPlace (P1_pt ℚ)) r.val 1->φ1 r=0:=fun r hr =>
    (RingHom.mem_ker (f:=φ1)).mp (by
      rw[resAtPt_ker];by_cases h0:r.val=0
      · rw[show r=0 from Subtype.ext h0];exact Ideal.zero_mem _
      · exact (mem_maximalIdeal_placeValRing_iff _ _).mpr (Or.inr ⟨h0,hr h0⟩))
  have hmap_red:mapV 5 φ1 (Nanti0_V5 x1R 1 z1R)=(16:ℚ)•F1_V5 ℚ:=by
    rw[mapV_Nanti0_V5,hφ1_0 x1R (hx1.mono (by omega)),map_one,hφ1_0 z1R hz1,Nanti0_P1_eq]
  have hred_ne:mapV 5 φ1 (Nanti0_V5 x1R 1 z1R)≠0:=by rw[hmap_red];exact smul_ne_zero (by norm_num) F1_V5_ne_zero
  have hN_sc:Nanti0_V5 (affXK ℚ) (affYK ℚ) 1=(affYK ℚ)^5•mapV 5 (algebraMap R1 (QfFuncField ℚ)) (Nanti0_V5 x1R 1 z1R):=by
    rw[mapV_Nanti0_V5,←Nanti0_V5_homog];congr 1
    · change affXK ℚ=affYK ℚ*(affXK ℚ / affYK ℚ);field_simp[affYK_ne_zero ℚ]
    · simp
    · change (1:QfFuncField ℚ)=affYK ℚ*(1/affYK ℚ);field_simp[affYK_ne_zero ℚ]
  have hgK:mapV 5 (algebraMap R1 (QfFuncField ℚ)) (Nanti0_V5 x1R 1 z1R)≠0:=fun h0=>by rw[h0,smul_zero] at hN_sc;exact Nanti0_V5_gen_ne_zero hN_sc
  have hDK_eq:D_K=divHom 5 (mapV 5 (algebraMap R1 (QfFuncField ℚ)) (Nanti0_V5 x1R 1 z1R)) hgK:=by
    have h1:=divHom_smul 5 (pow_ne_zero 5 (affYK_ne_zero ℚ)) hgK;have hcongr:∀ {u v:V 5 (QfFuncField ℚ)} (hu:u≠0) (hv:v≠0),u=v->divHom 5 u hu=divHom 5 v hv:=by rintro _ _ _ _ rfl;rfl
    exact (hcongr Nanti0_V5_gen_ne_zero (smul_ne_zero (pow_ne_zero 5 (affYK_ne_zero ℚ)) hgK) hN_sc).trans h1
  rw[hDK_eq,specDiv_divHom_primitive (R:=R1) φ1 (Nanti0_V5 x1R 1 z1R) hred_ne];have hcongrQ:∀ {u v:V 5 ℚ} (hu:u≠0) (hv:v≠0),u=v->divHom 5 u hu=divHom 5 v hv:=by rintro _ _ _ _ rfl;rfl
  exact (hcongrQ hred_ne (smul_ne_zero (by norm_num:(16:ℚ)≠0) F1_V5_ne_zero) hmap_red).trans
    (divHom_smul 5 (by norm_num:(16:ℚ)≠0) F1_V5_ne_zero)
private lemma T2Div_E3_K_support_subset_D_K :
    (T2Div E3_K).support⊆(divHom 5 (Nanti0_V5 (affXK ℚ) (affYK ℚ) 1) Nanti0_V5_gen_ne_zero).support:=by
  set K:=QfFuncField ℚ;set D_K:Stage2.Div K:=divHom 5 (Nanti0_V5 (affXK ℚ) (affYK ℚ) 1) Nanti0_V5_gen_ne_zero;set L:=AlgebraicClosure K;set ι:=algebraMap K L
  have hN_L_ne:mapV 5 ι (Nanti0_V5 (affXK ℚ) (affYK ℚ) 1)≠0:=fun h0 =>
    Nanti0_V5_gen_ne_zero (by ext m;exact ι.injective ((congrFun h0 m).trans (map_zero _).symm))
  have hQgen:qfPoly (ι (affXK ℚ)) (ι (affYK ℚ)) 1=0:=by
    rw[←map_one ι,←map_qfPoly ι,qfPoly_affXK_affYK,map_zero]
  have hT2E3_nn:0<= T2Div E3_K:=T2Div_nonneg (Finsupp.single_nonneg.mpr (by norm_num))
  intro v hv
  have hne:mapDiv ι (Finsupp.single v 1)≠0:=fun h0=>by
    have hd:=congrArg degDiv h0;rw[degDiv_mapDiv,degDiv_single,map_zero] at hd;have:=placeDeg_pos v;omega
  obtain ⟨u,hu0⟩:=Finsupp.support_nonempty_iff.mpr hne
  have hu:u∈(mapDiv ι (T2Div E3_K)).support:=mem_support_of_le_pos
    (mapDiv_nonneg ι (Finsupp.single_nonneg.mpr (by norm_num))) (mapDiv_mono ι (single_le_of_mem_supp hT2E3_nn hv)) hu0
  have huD:u∈(mapDiv ι D_K).support:=by
    obtain ⟨zk,yk,hQk,_,hzk_ne,hCk,hYk,hdyk,hspl⟩:=mapDiv_E3_K_splits;rw[mapDiv_T2Div,hspl,map_sum,Finsupp.mem_support_iff,finsupp_sum_apply] at hu
    have hex_k:∃ k:Fin 4,u∈(T2Place (ptPlace (mkPt 1 (yk k) (zk k) (Or.inl one_ne_zero) (hQk k)))).support:=by
      by_contra hno;push Not at hno
      exact hu (Finset.sum_eq_zero fun k _=>by rw[T2Div_single_one];exact Finsupp.notMem_support_iff.mp (hno k))
    rcases hex_k with ⟨k,huk⟩
    set x3:=(zk k)⁻¹;set y3:=yk k*(zk k)⁻¹
    have hQ3:qfPoly x3 y3 1=0:=by
      have h:=qfPoly_homog (zk k)⁻¹ (1:L) (yk k) (zk k);rwa[mul_one,mul_comm (zk k)⁻¹ (yk k),inv_mul_cancel₀ (hzk_ne k),hQk k,mul_zero] at h
    have hpt3:mkPt (1:L) (yk k) (zk k) (Or.inl one_ne_zero) (hQk k)=mkPt x3 y3 1 (Or.inr (Or.inr one_ne_zero)) hQ3:=mkPt_eq_iff.mpr ⟨zk k,hzk_ne k,(mul_inv_cancel₀ (hzk_ne k)).symm,by dsimp only[y3];field_simp[hzk_ne k],by ring⟩
    rw[hpt3] at huk;obtain ⟨ht3D,ht2D,ht2P3,ht3dy⟩:=V4_T3_prefactors_ne_zero (zk k) (yk k) (hCk k) (hYk k) (hzk_ne k);obtain ⟨y2,z2,hQ2,rfl,hC2,hY2⟩:=t2Place_support_primary hQ3 ht2D ht2P3 u huk
    have ht3D_gen:t3Den (ι (affXK ℚ)) (ι (affYK ℚ)) 1≠0:=by
      have h1:=(map_ne_zero_iff ι ι.injective).mpr q4K_irred_and_aux.2.2.1;simpa[t3Den,map_add,map_sub,map_mul,map_pow,map_ofNat] using h1
    have hsym_C:=(mul_eq_zero.mp (t3_symm_quartic hQgen (hCk k) (hYk k))).resolve_left (mul_ne_zero (pow_ne_zero 5 ht3D_gen) (pow_ne_zero 4 (hdyk k)));have hsym_Y:=(mul_eq_zero.mp (t3_symm_yrel hQgen (hCk k) (hYk k))).resolve_left (mul_ne_zero (pow_ne_zero 5 ht3D_gen) (pow_ne_zero 4 (hdyk k)));have hx_ne:ι (affXK ℚ)≠0:=(map_ne_zero_iff ι ι.injective).mpr (affXK_ne_zero ℚ)
    have hC3:t3QuarticHom x3 y3 1 1 (ι (affXK ℚ))⁻¹=0:=by
      have h1:t3QuarticHom ((zk k)⁻¹*1) ((zk k)⁻¹*yk k) ((zk k)⁻¹*zk k) ((ι (affXK ℚ))⁻¹*ι (affXK ℚ)) ((ι (affXK ℚ))⁻¹*1) =
          (zk k)⁻¹^4*(ι (affXK ℚ))⁻¹^4*t3QuarticHom 1 (yk k) (zk k) (ι (affXK ℚ)) 1:=by
        simp only[t3QuarticHom,t3Den,t3E1z,t3E2z,t3E3z,t3E4z];ring
      rw[mul_one,mul_one,mul_comm (zk k)⁻¹ (yk k),inv_mul_cancel₀ (hzk_ne k),inv_mul_cancel₀ hx_ne,hsym_C,mul_zero] at h1;exact h1
    have hY3:t3YRelHom x3 y3 1 1 (ι (affYK ℚ)*(ι (affXK ℚ))⁻¹) (ι (affXK ℚ))⁻¹=0:=by
      have h1:t3YRelHom ((zk k)⁻¹*1) ((zk k)⁻¹*yk k) ((zk k)⁻¹*zk k) ((ι (affXK ℚ))⁻¹*ι (affXK ℚ))
          ((ι (affXK ℚ))⁻¹*ι (affYK ℚ)) ((ι (affXK ℚ))⁻¹*1) =
          (zk k)⁻¹^4*(ι (affXK ℚ))⁻¹^2*t3YRelHom 1 (yk k) (zk k) (ι (affXK ℚ)) (ι (affYK ℚ)) 1:=by
        simp only[t3YRelHom,t3A0,t3A1,t3A2,t3A3,t3A4];ring
      rw[mul_one,mul_one,mul_comm (zk k)⁻¹ (yk k),inv_mul_cancel₀ (hzk_ne k),inv_mul_cancel₀ hx_ne,mul_comm (ι (affXK ℚ))⁻¹ (ι (affYK ℚ)),hsym_Y,mul_zero] at h1;exact h1
    have hN0_sc:=(mul_eq_zero.mp (nanti0_T3_T2_zero hQ3 hC3 hY3 hC2 hY2)).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 7 ht3D) (pow_ne_zero 5 ht3dy)) (pow_ne_zero 8 ht2D)) (pow_ne_zero 5 ht2P3))
    have hN0:Nanti0 (ι (affXK ℚ)) (ι (affYK ℚ)) 1 1 y2 z2=0:=by
      have hsc:=Nanti0_V5_homog (ι (affXK ℚ)) 1 (ι (affYK ℚ)*(ι (affXK ℚ))⁻¹) (ι (affXK ℚ))⁻¹;rw[mul_one,mul_comm (ι (affXK ℚ)),mul_assoc,inv_mul_cancel₀ hx_ne,mul_one,mul_inv_cancel₀ hx_ne] at hsc
      rw[←evalV_Nanti0_V5,hsc,show evalV 5 ((ι (affXK ℚ))^5•Nanti0_V5 1 (ι (affYK ℚ)*(ι (affXK ℚ))⁻¹) (ι (affXK ℚ))⁻¹) 1 y2 z2 =
          (ι (affXK ℚ))^5*evalV 5 (Nanti0_V5 1 (ι (affYK ℚ)*(ι (affXK ℚ))⁻¹) (ι (affXK ℚ))⁻¹) 1 y2 z2 by
          simp[evalV,Finset.mul_sum,mul_assoc],evalV_Nanti0_V5,hN0_sc,mul_zero]
    rw[mapDiv_divHom ι,Finsupp.mem_support_iff]
    exact ne_of_gt ((divHom_ptPlace_pos_iff 5 _ hN_L_ne 1 y2 z2 (Or.inl one_ne_zero) hQ2).mpr (by
      rw[mapV_Nanti0_V5,map_one,evalV_Nanti0_V5];exact hN0))
  by_contra hnot
  have hdisj:Disjoint (Finsupp.single v (1:ℤ)).support D_K.support:=by
    rw[Finset.disjoint_left];intro w hw;rw[Finset.mem_singleton.mp (Finsupp.support_single_subset hw)];exact hnot
  exact Finset.disjoint_left.mp (disjoint_mapDiv_eff ι (Finsupp.single_nonneg.mpr (by norm_num)) (divHom_nonneg 5 _ _) hdisj) hu0 huD
private lemma D_K_eq_split :
    let K:=QfFuncField ℚ;let Pgen:QfPoint K:=mkAffPt (affXK ℚ) (affYK ℚ) (qfPoly_affXK_affYK ℚ)
    divHom 5 (Nanti0_V5 (affXK ℚ) (affYK ℚ) 1) Nanti0_V5_gen_ne_zero =
      Finsupp.single (ptPlace Pgen) 1+T2Div (Finsupp.single (ptPlace Pgen) 1)+mapDiv (Rat.castHom K) (Finsupp.single V_R4B0 1)+T2Div E3_K:=by
  set K:=QfFuncField ℚ;set Pgen:QfPoint K:=mkAffPt (affXK ℚ) (affYK ℚ) (qfPoly_affXK_affYK ℚ);set D_K:Stage2.Div K:=divHom 5 (Nanti0_V5 (affXK ℚ) (affYK ℚ) 1) Nanti0_V5_gen_ne_zero;set L:=AlgebraicClosure K;set ι:=algebraMap K L
  have hN_L_ne:mapV 5 ι (Nanti0_V5 (affXK ℚ) (affYK ℚ) 1)≠0:=fun h0 =>
    Nanti0_V5_gen_ne_zero (by ext m;exact ι.injective ((congrFun h0 m).trans (map_zero _).symm))
  set W1:Stage2.Div K:=Finsupp.single (ptPlace Pgen) 1;set W3:Stage2.Div K:=T2Div W1;set W4:Stage2.Div K:=mapDiv (Rat.castHom K) (Finsupp.single V_R4B0 1);have hW1_nn:0<= W1:=Finsupp.single_nonneg.mpr (by norm_num)
  have hW3_nn:0<= W3:=T2Div_nonneg hW1_nn;have hW4_nn:0<= W4:=mapDiv_nonneg _ (Finsupp.single_nonneg.mpr (by norm_num))
  have hW1_le:W1<= D_K:=single_le_of_mem_supp (divHom_nonneg 5 _ _) (Finsupp.mem_support_iff.mpr (ne_of_gt (
    (divHom_ptPlace_pos_iff 5 _ Nanti0_V5_gen_ne_zero (affXK ℚ) (affYK ℚ) 1 (Or.inr (Or.inr one_ne_zero))
      (qfPoly_affXK_affYK ℚ)).mpr (by rw[evalV_Nanti0_V5];exact Nanti0_self _ _ _))))
  have hW4_le:W4<= D_K:=nanti0_V_R4B0_zero (affXK ℚ) (affYK ℚ) 1 Nanti0_V5_gen_ne_zero
  have hQgen:qfPoly (ι (affXK ℚ)) (ι (affYK ℚ)) 1=0:=by
    rw[←map_one ι,←map_qfPoly ι,qfPoly_affXK_affYK,map_zero]
  have hsupp_via_L:∀ {E:Stage2.Div K},0<= E->(∀ u∈(mapDiv ι E).support,u∈(mapDiv ι D_K).support)->E.support⊆D_K.support:=fun {E} hE hL v hv=>by
    have hne:mapDiv ι (Finsupp.single v 1)≠0:=fun h0=>by
      have hd:=congrArg degDiv h0;rw[degDiv_mapDiv,degDiv_single,map_zero] at hd;have:=placeDeg_pos v;omega
    obtain ⟨u,hu⟩:=Finsupp.support_nonempty_iff.mpr hne
    have huD:=hL u (mem_support_of_le_pos (mapDiv_nonneg ι (Finsupp.single_nonneg.mpr (by norm_num)))
      (mapDiv_mono ι (single_le_of_mem_supp hE hv)) hu)
    by_contra hnot
    have hdisj:Disjoint (Finsupp.single v (1:ℤ)).support D_K.support:=by
      rw[Finset.disjoint_left];intro w hw;rw[Finset.mem_singleton.mp (Finsupp.support_single_subset hw)];exact hnot
    exact Finset.disjoint_left.mp (disjoint_mapDiv_eff ι (Finsupp.single_nonneg.mpr (by norm_num)) (divHom_nonneg 5 _ _) hdisj) hu huD
  have hW3_supp:W3.support⊆D_K.support:=hsupp_via_L hW3_nn fun u hu=>by
    rw[mapDiv_T2Div,mapDiv_ptPlace,T2Div_single_one] at hu
    have hP_eq:mapPt ι Pgen=mkAffPt (ι (affXK ℚ)) (ι (affYK ℚ)) hQgen :=
      mkPt_eq_iff.mpr ⟨1,one_ne_zero,by simp,by simp,by simp⟩
    rw[hP_eq] at hu
    have hD_L:t2Den (ι (affXK ℚ)) (ι (affYK ℚ)) 1≠0:=by
      have h1:=(map_ne_zero_iff ι ι.injective).mpr (t2DenK_ne_zero ℚ);simpa[t2Den,map_add,map_sub,map_mul,map_pow,map_ofNat] using h1
    have hP3_L:t2P3 (ι (affXK ℚ)) (ι (affYK ℚ)) 1≠0:=by
      have h1:=(map_ne_zero_iff ι ι.injective).mpr (t2P3K_ne_zero ℚ);simpa[t2P3,map_add,map_sub,map_mul,map_pow,map_ofNat] using h1
    obtain ⟨y',z',hQ',rfl,hC,hY⟩:=t2Place_support_primary hQgen hD_L hP3_L u hu;have hN0:=(mul_eq_zero.mp (nanti0_T2_zero hQgen hC hY)).resolve_left (mul_ne_zero (pow_ne_zero 8 hD_L) (pow_ne_zero 5 hP3_L));rw[mapDiv_divHom ι,Finsupp.mem_support_iff]
    exact ne_of_gt ((divHom_ptPlace_pos_iff 5 _ hN_L_ne 1 y' z' (Or.inl one_ne_zero) hQ').mpr (by
      rw[mapV_Nanti0_V5,map_one,evalV_Nanti0_V5];exact hN0))
  set R1:=placeValRing (ptPlace (P1_pt ℚ));set φ1:=(resAtPt (P1_pt ℚ)).toRingHom
  have hspec_DK:specDiv R1 φ1 D_K =
      Finsupp.single (ptPlace (P1_pt ℚ)) 1+Finsupp.single U3_F1 1+Finsupp.single V_R4B0 1+Finsupp.single U12_F1 1:=specDiv_D_K_P1
  have hspec_W1:specDiv R1 φ1 W1=Finsupp.single (ptPlace (P1_pt ℚ)) 1:=by
    rw[specDiv_ptPlace (R:=R1) φ1 Pgen,specPt_Pgen_eq]
  have hspec_W4:specDiv R1 φ1 W4=Finsupp.single V_R4B0 1:=specDiv_resAtPt_mapDiv (P1_pt ℚ) _
  have hspec_W3_eq:specDiv R1 φ1 W3=T2Place (ptPlace (P1_pt ℚ)):=by
    rw[specDiv_T2Div φ1 (resAtPt_surj (P1_pt ℚ)) (resAtPt_ker (P1_pt ℚ)) W1,hspec_W1,T2Div_single_one]
  have hP1_not_T2:ptPlace (P1_pt ℚ)∉(T2Place (ptPlace (P1_pt ℚ))).support:=by
    have h:=(T2Place_not_mem_Z0_of_chowW (x:=0) (y:=1) (z:=0) (Or.inr (Or.inl one_ne_zero))
      (by unfold qfPoly;ring) (by unfold t2DenW;norm_num) (by unfold t2ChowW t2E3w;norm_num)).1
    rwa[←ptPlace_P1] at h
  have hspec_W3:specDiv R1 φ1 W3=Finsupp.single U3_F1 1:=by
    have hnn3:0<= T2Place (ptPlace (P1_pt ℚ)):=by rw[←T2Div_single_one];exact T2Div_nonneg (Finsupp.single_nonneg.mpr (by norm_num))
    have hdeg3:degDiv (T2Place (ptPlace (P1_pt ℚ)))=3:=by rw[degDiv_T2Place,placeDeg_ptPlace];norm_num
    have honly:∀ w∈(T2Place (ptPlace (P1_pt ℚ))).support,w=U3_F1:=fun w hw=>by
      obtain ⟨v,hvW3,hwv⟩:=exists_mem_support_of_specDiv_mem φ1 (hspec_W3_eq.symm▸hw)
      have hwD:=mem_support_of_le_pos (specDiv_nonneg (R:=R1) φ1 (Finsupp.single_nonneg.mpr (by norm_num)))
        (specDiv_mono (R:=R1) φ1 (single_le_of_mem_supp (divHom_nonneg 5 _ _) (hW3_supp hvW3))) hwv
      rw[hspec_DK] at hwD
      have hmem4:w=ptPlace (P1_pt ℚ)\/w=U3_F1\/w=V_R4B0\/w=U12_F1:=by
        by_contra hno;push Not at hno
        exact Finsupp.mem_support_iff.mp hwD (by simp[Finsupp.single_eq_of_ne hno.1,Finsupp.single_eq_of_ne hno.2.1,Finsupp.single_eq_of_ne hno.2.2.1,Finsupp.single_eq_of_ne hno.2.2.2])
      have hdw:placeDeg w<= 3:=by
        have hdn:=degDiv_nonneg_of_nonneg (sub_nonneg.mpr (single_le_of_mem_supp hnn3 hw));rw[map_sub,hdeg3,degDiv_single] at hdn;omega
      rcases hmem4 with rfl | rfl | rfl | rfl
      · exact absurd hw hP1_not_T2
      · rfl
      · rw[placeDeg_V_R4B0] at hdw;omega
      · rw[placeDeg_U12_F1] at hdw;omega
    have hval1:T2Place (ptPlace (P1_pt ℚ)) U3_F1=1:=by
      have heq:T2Place (ptPlace (P1_pt ℚ))=Finsupp.single U3_F1 (T2Place (ptPlace (P1_pt ℚ)) U3_F1):=by
        ext w;by_cases hw:w=U3_F1
        · subst hw;simp
        · rw[Finsupp.single_eq_of_ne hw];by_contra hne;exact hw (honly w (Finsupp.mem_support_iff.mpr hne))
      rw[heq,degDiv_single,placeDeg_U3_F1] at hdeg3;omega
    rw[hspec_W3_eq];ext w;by_cases hw:w=U3_F1
    · subst hw;rw[Finsupp.single_eq_same,hval1]
    · rw[Finsupp.single_eq_of_ne hw];by_contra hne;exact hw (honly w (Finsupp.mem_support_iff.mpr hne))
  have hW3_le:W3<= D_K:=fun v=>by
    by_cases hv:v∈W3.support
    · have hv1:W3 v<= 1:=by
        by_contra hgt;push Not at hgt
        have hle:(2:ℤ)•Finsupp.single v 1<= W3:=fun u=>by
          by_cases hu:u=v
          · subst hu;simp only[Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one];omega
          · simp only[Finsupp.smul_apply,Finsupp.single_eq_of_ne hu,smul_zero];exact hW3_nn u
        obtain ⟨w,hw⟩:=Finsupp.support_nonempty_iff.mpr (specDiv_single_ne_zero (R:=R1) φ1 v)
        have hpos:0< specDiv R1 φ1 (Finsupp.single v 1) w :=
          lt_of_le_of_ne (specDiv_nonneg (R:=R1) φ1 (Finsupp.single_nonneg.mpr (by norm_num)) w) (Ne.symm (Finsupp.mem_support_iff.mp hw))
        have hle_w:=specDiv_mono (R:=R1) φ1 hle w;rw[map_zsmul,hspec_W3] at hle_w;simp only[Finsupp.smul_apply,smul_eq_mul] at hle_w
        by_cases hwu:w=U3_F1
        · subst hwu;rw[Finsupp.single_eq_same] at hle_w;omega
        · rw[Finsupp.single_eq_of_ne hwu] at hle_w;omega
      have hDK_nn:0<= D_K:=divHom_nonneg 5 _ _;have hposD:=single_le_of_mem_supp hDK_nn (hW3_supp hv) v;rw[Finsupp.single_eq_same] at hposD;omega
    · rw[Finsupp.notMem_support_iff.mp hv];exact divHom_nonneg 5 _ _ v
  have hdisj_spec:∀ {A B:Stage2.Div K},0<= A->0<= B->Disjoint (specDiv R1 φ1 A).support (specDiv R1 φ1 B).support->Disjoint A.support B.support:=fun hA hB hsp=>by
    rw[Finset.disjoint_left];intro v hvA hvB;obtain ⟨w,hw⟩:=Finsupp.support_nonempty_iff.mpr (specDiv_single_ne_zero (R:=R1) φ1 v)
    exact Finset.disjoint_left.mp hsp
      (mem_support_of_le_pos (specDiv_nonneg (R:=R1) φ1 (Finsupp.single_nonneg.mpr (by norm_num))) (specDiv_mono (R:=R1) φ1 (single_le_of_mem_supp hA hvA)) hw)
      (mem_support_of_le_pos (specDiv_nonneg (R:=R1) φ1 (Finsupp.single_nonneg.mpr (by norm_num))) (specDiv_mono (R:=R1) φ1 (single_le_of_mem_supp hB hvB)) hw)
  have hdisj_sgl:∀ {a b:Place ℚ},placeDeg a≠placeDeg b->Disjoint (Finsupp.single a (1:ℤ)).support (Finsupp.single b (1:ℤ)).support:=fun hne=>by
    rw[Finset.disjoint_left];intro w h1 h2
    exact hne (congrArg placeDeg ((Finset.mem_singleton.mp (Finsupp.support_single_subset h1)).symm.trans
      (Finset.mem_singleton.mp (Finsupp.support_single_subset h2))))
  have hd13:=hdisj_spec hW1_nn hW3_nn (by rw[hspec_W1,hspec_W3];refine hdisj_sgl ?_;rw[placeDeg_ptPlace,placeDeg_U3_F1];decide)
  have hd14:=hdisj_spec hW1_nn hW4_nn (by rw[hspec_W1,hspec_W4];refine hdisj_sgl ?_;rw[placeDeg_ptPlace,placeDeg_V_R4B0];decide)
  have hd34:=hdisj_spec hW3_nn hW4_nn (by rw[hspec_W3,hspec_W4];refine hdisj_sgl ?_;rw[placeDeg_U3_F1,placeDeg_V_R4B0];decide)
  have h134_le:W1+W3+W4<= D_K:=fun v=>by
    simp only[Finsupp.add_apply]
    by_cases h1:v∈W1.support
    · rw[Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hd13 h1),Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hd14 h1),add_zero,add_zero];exact hW1_le v
    · rw[Finsupp.notMem_support_iff.mp h1,zero_add]
      by_cases h3:v∈W3.support
      · rw[Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hd34 h3),add_zero];exact hW3_le v
      · rw[Finsupp.notMem_support_iff.mp h3,zero_add];exact hW4_le v
  set R12:Stage2.Div K:=D_K-(W1+W3+W4);have hR12_nn:0<= R12:=sub_nonneg.mpr h134_le
  have hR12_spec:specDiv R1 φ1 R12=Finsupp.single U12_F1 1:=by
    rw[map_sub,map_add,map_add,hspec_DK,hspec_W1,hspec_W3,hspec_W4];abel
  have hR12_ne:R12≠0:=fun h0=>by
    rw[h0,map_zero] at hR12_spec;have:=congrArg (fun d=>d U12_F1) hR12_spec;simp at this
  obtain ⟨W12,hW12_mem⟩:=Finsupp.support_nonempty_iff.mpr hR12_ne
  have hR12_eq:R12=Finsupp.single W12 1:=by
    have hle:=single_le_of_mem_supp hR12_nn hW12_mem;have hsp_le:specDiv R1 φ1 (Finsupp.single W12 1)<= Finsupp.single U12_F1 1:=(specDiv_mono (R:=R1) φ1 hle).trans hR12_spec.le;obtain ⟨u,hu⟩:=Finsupp.support_nonempty_iff.mpr (specDiv_single_ne_zero (R:=R1) φ1 W12)
    have hu_eq:u=U12_F1:=by
      by_contra hnu;have h1:=hsp_le u;rw[Finsupp.single_eq_of_ne hnu] at h1
      have h2:=specDiv_nonneg (R:=R1) φ1 (Finsupp.single_nonneg.mpr (by norm_num):(0:Stage2.Div K)<= Finsupp.single W12 1) u
      have h3:=Finsupp.mem_support_iff.mp hu;simp only[Finsupp.zero_apply] at h2;omega
    subst hu_eq
    have hsp_eq:specDiv R1 φ1 (Finsupp.single W12 1)=Finsupp.single U12_F1 1:=by
      ext w;by_cases hw:w=U12_F1
      · subst hw;rw[Finsupp.single_eq_same];have h1:=hsp_le U12_F1;rw[Finsupp.single_eq_same] at h1
        have h2:=specDiv_nonneg (R:=R1) φ1 (Finsupp.single_nonneg.mpr (by norm_num):(0:Stage2.Div K)<= Finsupp.single W12 1) U12_F1
        have h3:=Finsupp.mem_support_iff.mp hu;simp only[Finsupp.zero_apply] at h2;omega
      · rw[Finsupp.single_eq_of_ne hw];have h1:=hsp_le w;rw[Finsupp.single_eq_of_ne hw] at h1
        have h2:=specDiv_nonneg (R:=R1) φ1 (Finsupp.single_nonneg.mpr (by norm_num):(0:Stage2.Div K)<= Finsupp.single W12 1) w
        simp only[Finsupp.zero_apply] at h2;omega
    exact (eq_of_le_of_degDiv_eq hle (by rw[←degDiv_specDiv (R:=R1) φ1,hsp_eq,←hR12_spec,degDiv_specDiv (R:=R1) φ1])).symm
  have hT2E3_nn:0<= T2Div E3_K:=T2Div_nonneg (Finsupp.single_nonneg.mpr (by norm_num))
  have hT2E3_supp:(T2Div E3_K).support⊆D_K.support:=T2Div_E3_K_support_subset_D_K;set R3:=placeValRing (ptPlace (P3_pt ℚ));set φ3:=(resAtPt (P3_pt ℚ)).toRingHom
  have hP2_in_T2T3:(Place.inf .P2:Place ℚ)∈(specDiv R3 φ3 (T2Div E3_K)).support:=by
    rw[specDiv_T2Div φ3 (resAtPt_surj (P3_pt ℚ)) (resAtPt_ker (P3_pt ℚ)) E3_K];change (Place.inf .P2:Place ℚ)∈(T2Div (T3DivPt (P3_pt ℚ))).support;have hle2:=T2Div_nonneg (sub_nonneg.mpr (single_le_of_mem_supp (T3DivPt_nonneg _) P6_mem_support_T3DivPt_P3));rw[map_sub,T2Div_single_one] at hle2;have h1:=(sub_nonneg.mp hle2) (Place.inf .P2);have hT2P6:=T2Place_P6 ℚ;change T2Place (ptPlace (P6_pt ℚ))=_ at hT2P6
    rw[hT2P6,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one] at h1;exact Finsupp.mem_support_iff.mpr (by omega)
  have hP2_not_134:(Place.inf .P2:Place ℚ)∉(specDiv R3 φ3 (W1+W3+W4)).support:=by
    rw[map_add,map_add,specDiv_ptPlace (R:=R3) φ3 Pgen,specPt_Pgen_eq,specDiv_T2Div φ3 (resAtPt_surj (P3_pt ℚ)) (resAtPt_ker (P3_pt ℚ)) W1,specDiv_ptPlace (R:=R3) φ3 Pgen,specPt_Pgen_eq,T2Div_single_one,specDiv_resAtPt_mapDiv (P3_pt ℚ)]
    have h1:(Place.inf .P2:Place ℚ)≠ptPlace (P3_pt ℚ):=fun h=>by
      rw[←ptPlace_P2] at h;rcases mkPt_eq_iff.mp (ptPlace_injective ℚ h) with ⟨c,hc,_,_,hz⟩;norm_num at hz;exact hc hz.symm
    have h2:(Place.inf .P2:Place ℚ)∉(T2Place (ptPlace (P3_pt ℚ))).support :=
      (T2Place_not_mem_Z0_of_chowW (x:=1) (y:=0) (z:=1) (Or.inl one_ne_zero)
        (by unfold qfPoly;ring) (by unfold t2DenW;norm_num) (by unfold t2ChowW t2E3w;norm_num)).2
    have h3:(Place.inf .P2:Place ℚ)≠V_R4B0:=fun h=>by
      have:=congrArg placeDeg h;rw[←ptPlace_P2,placeDeg_ptPlace,placeDeg_V_R4B0] at this;omega
    rw[Finsupp.notMem_support_iff,Finsupp.add_apply,Finsupp.add_apply,Finsupp.single_eq_of_ne h1,Finsupp.notMem_support_iff.mp h2,Finsupp.single_eq_of_ne h3];norm_num
  have hW12_in_T2E3:W12∈(T2Div E3_K).support:=by
    by_contra hnot
    obtain ⟨v,hv,hP2v⟩:=exists_mem_support_of_specDiv_mem (R:=R3) φ3 hP2_in_T2T3
    have hv134:v∈(W1+W3+W4).support:=by
      have hvD:v∈D_K.support:=hT2E3_supp hv;have hvn:v≠W12:=fun h=>hnot (h▸hv)
      have hDK_s:D_K=W1+W3+W4+Finsupp.single W12 1:=by rw[←hR12_eq];dsimp only[R12];abel
      rw[hDK_s,Finsupp.mem_support_iff,Finsupp.add_apply,Finsupp.single_eq_of_ne hvn,add_zero] at hvD;exact Finsupp.mem_support_iff.mpr hvD
    exact hP2_not_134 (mem_support_of_le_pos (specDiv_nonneg (R:=R3) φ3 (Finsupp.single_nonneg.mpr (by norm_num)))
      (specDiv_mono (R:=R3) φ3 (single_le_of_mem_supp (add_nonneg (add_nonneg hW1_nn hW3_nn) hW4_nn) hv134)) hP2v)
  have hdegW12:degDiv (Finsupp.single W12 (1:ℤ))=12:=by
    rw[←hR12_eq,←degDiv_specDiv (R:=R1) φ1,hR12_spec,degDiv_single,placeDeg_U12_F1];norm_num
  have hdegT2E3:degDiv (T2Div E3_K)=12:=by
    rw[degDiv_T2Div,show E3_K=Finsupp.single V4_T3 1 from rfl,degDiv_single,placeDeg_V4_T3];norm_num
  have hT2E3_eq:T2Div E3_K=Finsupp.single W12 1 :=
    (eq_of_le_of_degDiv_eq (single_le_of_mem_supp hT2E3_nn hW12_in_T2E3) (hdegW12.trans hdegT2E3.symm)).symm
  rw[hT2E3_eq,←hR12_eq];dsimp only[R12];abel
theorem T3DivPt_pic0_eq (P:QfPoint ℚ) :
    mkPic0 (T3DivPt P-(4:ℤ)•Finsupp.single (ptPlace (P0_pt ℚ)) 1) (by
      rw[map_sub,map_zsmul,degDiv_T3DivPt,degDiv_single,placeDeg_ptPlace];norm_num) =
    -T2Endo (T2Endo (jEmb P))-(2:ℤ)•T2Endo (jEmb P):=by
  set K:=QfFuncField ℚ;set Pgen:QfPoint K:=mkAffPt (affXK ℚ) (affYK ℚ) (qfPoly_affXK_affYK ℚ)
  set f:(QfFuncField K)ˣ :=
    toFuncFieldUnit 5 (Nanti0_V5 (affXK ℚ) (affYK ℚ) 1) Nanti0_V5_gen_ne_zero /
    toFuncFieldUnit 5 (B0_V5 K) B0_V5_ne_zero
  have hB0_map:mapDiv (Rat.castHom K) (divHom 5 (B0_V5 ℚ) B0_V5_ne_zero)=divHom 5 (B0_V5 K) B0_V5_ne_zero:=by
    rw[mapDiv_divHom (Rat.castHom K)];have hm:mapV 5 (Rat.castHom K) (B0_V5 ℚ)=B0_V5 K:=by rw[B0_V5,B0_V5,mapV_mkV5];congr 1;funext i;simp
    congr 1
  have hdiv_f:divFuncRaw f =
      (Finsupp.single (ptPlace Pgen) 1-Finsupp.single (ptPlace (P0_pt K)) 1)+(T2Div (Finsupp.single (ptPlace Pgen) 1)-(3:ℤ)•Finsupp.single (ptPlace (P0_pt K)) 1)+(T2Div E3_K-(12:ℤ)•Finsupp.single (ptPlace (P0_pt K)) 1):=by
    have h1:divFuncRaw f =
        divHom 5 (Nanti0_V5 (affXK ℚ) (affYK ℚ) 1) Nanti0_V5_gen_ne_zero-divHom 5 (B0_V5 K) B0_V5_ne_zero:=by
      ext u;simp only[f,divFuncRaw_apply,ordAt_div,divHom,Finsupp.sub_apply,Finsupp.add_apply];ring
    have hB0_K:divHom 5 (B0_V5 K) B0_V5_ne_zero =
        (16:ℤ)•Finsupp.single (ptPlace (P0_pt K)) 1+mapDiv (Rat.castHom K) (Finsupp.single V_R4B0 1):=by
      rw[←hB0_map,divHom_B0_eq,map_add,map_zsmul,mapDiv_ptPlace,show mapPt (Rat.castHom K) (P0_pt ℚ)=P0_pt K from mkPt_eq_iff.mpr ⟨1,one_ne_zero,by simp,by simp,by simp⟩]
    rw[h1,D_K_eq_split,hB0_K];module
  set R:=placeValRing (ptPlace P);set φ:=(resAtPt P).toRingHom
  have hP0_spec:specDiv R φ (Finsupp.single (ptPlace (P0_pt K)) 1)=Finsupp.single (ptPlace (P0_pt ℚ)) 1:=by
    rw[show Finsupp.single (ptPlace (P0_pt K)) (1:ℤ)=mapDiv (Rat.castHom K) (Finsupp.single (ptPlace (P0_pt ℚ)) 1) by
      rw[mapDiv_ptPlace];congr 2;exact mkPt_eq_iff.mpr ⟨1,one_ne_zero,by simp,by simp,by simp⟩]
    exact specDiv_resAtPt_mapDiv P _
  have hspec_f:specDiv R φ (divFuncRaw f) =
      (Finsupp.single (ptPlace P) 1-Finsupp.single (ptPlace (P0_pt ℚ)) 1)+T2Div (Finsupp.single (ptPlace P) 1-Finsupp.single (ptPlace (P0_pt ℚ)) 1)+T2Div (T3DivPt P-(4:ℤ)•Finsupp.single (ptPlace (P0_pt ℚ)) 1):=by
    rw[hdiv_f,map_add,map_add,map_sub,map_sub,map_sub,map_zsmul,map_zsmul,specDiv_ptPlace (R:=R) φ Pgen,specPt_Pgen_eq,hP0_spec,specDiv_T2Div φ (resAtPt_surj P) (resAtPt_ker P),specDiv_ptPlace (R:=R) φ Pgen,specPt_Pgen_eq,specDiv_T2Div φ (resAtPt_surj P) (resAtPt_ker P) E3_K];change _+_+(T2Div (T3DivPt P)-_)=_
    have hT2P0:T2Div (Finsupp.single (ptPlace (P0_pt ℚ)) 1)=(3:ℤ)•Finsupp.single (ptPlace (P0_pt ℚ)) 1:=by
      rw[T2Div_single_one,ptPlace_P0,T2Place_P0 ℚ]
    rw[map_sub,map_sub,map_zsmul,hT2P0];module
  set x:Pic0 ℚ:=jEmb P
  set y:Pic0 ℚ:=mkPic0 (T3DivPt P-(4:ℤ)•Finsupp.single (ptPlace (P0_pt ℚ)) 1) (by
    rw[map_sub,map_zsmul,degDiv_T3DivPt,degDiv_single,placeDeg_ptPlace];norm_num)
  have hsum0:x+T2Endo x+T2Endo y=0:=by
    have hmk0:mkPic0 (specDiv R φ (divFuncRaw f)) (by rw[degDiv_specDiv (R:=R) φ,degDiv_divFuncRaw])=0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (specDiv_mem_Prin (R:=R) φ f)
    have hx_deg:degDiv (Finsupp.single (ptPlace P) 1-Finsupp.single (ptPlace (P0_pt ℚ)) 1)=0:=by
      rw[map_sub,degDiv_single,degDiv_single,placeDeg_ptPlace,placeDeg_ptPlace,sub_self]
    have hy_deg:degDiv (T3DivPt P-(4:ℤ)•Finsupp.single (ptPlace (P0_pt ℚ)) 1)=0:=by
      rw[map_sub,map_zsmul,degDiv_T3DivPt,degDiv_single,placeDeg_ptPlace];norm_num
    have hx_eq:x=mkPic0 (Finsupp.single (ptPlace P) 1-Finsupp.single (ptPlace (P0_pt ℚ)) 1) hx_deg:=by
      change QuotientAddGroup.mk _=QuotientAddGroup.mk _;congr 1;apply Subtype.ext
      change Finsupp.single (ptPlace P) 1-Finsupp.single (Place.inf .P0) 1 =
        Finsupp.single (ptPlace P) 1-Finsupp.single (ptPlace (P0_pt ℚ)) 1
      rw[ptPlace_P0]
    have hrel:mkPic0 (specDiv R φ (divFuncRaw f)) (by rw[degDiv_specDiv (R:=R) φ,degDiv_divFuncRaw]) =
        x+T2Endo x+T2Endo y:=by
      rw[hx_eq,T2Endo_mkPic0 _ hx_deg,T2Endo_mkPic0 _ hy_deg];change QuotientAddGroup.mk _=QuotientAddGroup.mk _+QuotientAddGroup.mk _+QuotientAddGroup.mk _;rw[←QuotientAddGroup.mk_add,←QuotientAddGroup.mk_add];congr 1;exact Subtype.ext hspec_f
    rw[←hrel,hmk0]
  have hTy:T2Endo y=-x-T2Endo x:=by rw[←sub_eq_zero,←hsum0];abel
  have hch_y:=Stage3.T2Endo_charpoly_of_emb (Rat.castHom ℂ) y;have hch_x:=Stage3.T2Endo_charpoly_of_emb (Rat.castHom ℂ) x;have hy_eq:y=T2Endo (T2Endo (T2Endo y))+(2:ℤ)•T2Endo (T2Endo y)-T2Endo y:=(eq_of_sub_eq_zero hch_y).symm;rw[hTy] at hy_eq;simp only[map_sub,map_neg] at hy_eq
  have hdiff:y-(-T2Endo (T2Endo x)-(2:ℤ)•T2Endo x) =
      -(T2Endo (T2Endo (T2Endo x))+(2:ℤ)•T2Endo (T2Endo x)-T2Endo x-x):=by rw[hy_eq];module
  rw[hch_x,neg_zero] at hdiff;exact sub_eq_zero.mp hdiff
private noncomputable def finPart (D:Stage2.Div ℚ):Stage2.Div ℚ :=
  D.filter (fun v=>match v with | Sum.inl _=>true | Sum.inr _=>false)
private lemma finPart_apply_fin (D:Stage2.Div ℚ) (p:IsDedekindDomain.HeightOneSpectrum (QfAffRing ℚ)) :
    finPart D (Place.fin p)=D (Place.fin p):=by simp[finPart,Finsupp.filter_apply_pos]
private lemma finPart_apply_inf (D:Stage2.Div ℚ) (i:InfPlace) :
    finPart D (Place.inf i)=0:=by simp[finPart,Finsupp.filter_apply_neg]
private lemma finPart_le {D:Stage2.Div ℚ} (hD:0<= D):finPart D<= D:=fun v=>by
  cases v with | inl p=>rw[finPart_apply_fin] | inr i=>rw[finPart_apply_inf];exact hD _
private lemma finPart_add (D1 D2:Stage2.Div ℚ):finPart (D1+D2)=finPart D1+finPart D2:=by
  ext v;cases v <;> simp[finPart_apply_fin,finPart_apply_inf]
noncomputable def affIdealOf (R:Stage2.Div ℚ):Ideal (QfAffRing ℚ) :=
  ∏ w∈R.support,match w with
    | Sum.inl p=>p.asIdeal^(R (Place.fin p)).toNat
    | Sum.inr _=>(⊤:Ideal (QfAffRing ℚ))
private lemma affIdealOf_ne_bot (R:Stage2.Div ℚ):affIdealOf R≠⊥:=by
  rw[affIdealOf,ne_eq,←Ideal.zero_eq_bot,Finset.prod_eq_zero_iff];rintro ⟨w,_,hw⟩
  cases w with
  | inl p=>exact pow_ne_zero _ p.ne_bot hw
  | inr i=>exact top_ne_bot (by rwa[Ideal.zero_eq_bot] at hw)
private lemma idealDiv_affIdealOf {R:Stage2.Div ℚ} (hR:0<= R) :
    idealDiv (affIdealOf R) (affIdealOf_ne_bot R)=finPart R:=by
  have haux:∀ (s:Finset (Place ℚ)),let I:Ideal (QfAffRing ℚ):=∏ w∈s,match w with
        | Sum.inl p=>p.asIdeal^(R (Place.fin p)).toNat | Sum.inr _=>⊤
      have hI:I≠⊥:=by
        rw[ne_eq,←Ideal.zero_eq_bot,Finset.prod_eq_zero_iff];rintro ⟨w,_,hw⟩
        cases w with | inl p=>exact pow_ne_zero _ p.ne_bot hw | inr i=>exact top_ne_bot (by rwa[Ideal.zero_eq_bot] at hw)
      idealDiv I hI=∑ w∈s,match w with
        | Sum.inl p=>Finsupp.single (Place.fin p) (R (Place.fin p)) | Sum.inr _=>0:=fun s=>by
    induction s using Finset.induction_on with
    | empty=>simp[idealDiv_top]
    | insert a s ha ih =>
      simp only[Finset.prod_insert ha,Finset.sum_insert ha]
      have hprod_ne:(∏ w∈s,match w with | Sum.inl p=>p.asIdeal^(R (Place.fin p)).toNat | Sum.inr _=>⊤)≠⊥:=by
        rw[ne_eq,←Ideal.zero_eq_bot,Finset.prod_eq_zero_iff];rintro ⟨w,_,hw⟩
        cases w with | inl p=>exact pow_ne_zero _ p.ne_bot hw | inr i=>exact top_ne_bot (by rwa[Ideal.zero_eq_bot] at hw)
      cases a with
      | inr i=>dsimp only;rw[idealDiv_mul top_ne_bot hprod_ne,idealDiv_top,zero_add,zero_add];exact ih
      | inl p =>
        dsimp only;rw[idealDiv_mul (pow_ne_zero _ p.ne_bot) hprod_ne,ih];congr 1
        have hpow:∀ n:ℕ,idealDiv (p.asIdeal^n) (pow_ne_zero n p.ne_bot)=Finsupp.single (Place.fin p) (n:ℤ):=fun n=>by
          induction n with
          | zero=>simp[idealDiv_top]
          | succ n ihn =>
            have hstep:idealDiv (p.asIdeal^(n+1)) (pow_ne_zero (n+1) p.ne_bot) =
                idealDiv (p.asIdeal^n*p.asIdeal) (mul_ne_zero (pow_ne_zero n p.ne_bot) p.ne_bot):=by
              congr 1
            rw[hstep,idealDiv_mul (pow_ne_zero n p.ne_bot) p.ne_bot,ihn,idealDiv_prime p];ext v;by_cases hv:v=Place.fin p <;> simp[hv]
        rw[hpow,Int.toNat_of_nonneg (hR (Place.fin p))]
  dsimp only[affIdealOf];rw[haux R.support];ext v;rw[finsupp_sum_apply]
  cases v with
  | inr i =>
    rw[finPart_apply_inf];refine Finset.sum_eq_zero fun w _=>?_;cases w <;> simp
  | inl p =>
    rw[finPart_apply_fin]
    by_cases hp:Place.fin p∈R.support
    · rw[Finset.sum_eq_single (Place.fin p)]
      · simp
      · intro w _ hne;cases w with | inl q=>simp[hne] | inr j=>simp
      · intro hnot;exact absurd hp hnot
    · rw[Finsupp.notMem_support_iff.mp hp]
      refine Finset.sum_eq_zero fun w hw=>?_
      have hne:w≠Place.fin p:=fun h0=>hp (h0▸hw)
      cases w with | inl q=>simp[hne] | inr j=>simp
lemma affIdealOf_add {R1 R2:Stage2.Div ℚ} (h1:0<= R1) (h2:0<= R2) :
    affIdealOf (R1+R2)=affIdealOf R1*affIdealOf R2 :=
  idealDiv_injective (affIdealOf_ne_bot _) (mul_ne_zero (affIdealOf_ne_bot _) (affIdealOf_ne_bot _)) (by
    rw[idealDiv_affIdealOf (add_nonneg h1 h2),idealDiv_mul (affIdealOf_ne_bot _) (affIdealOf_ne_bot _),idealDiv_affIdealOf h1,idealDiv_affIdealOf h2,finPart_add])
private lemma affIdealOf_divHom {d:ℕ} (f:V d ℚ) (hf:f≠0) :
    affIdealOf (divHom d f hf)=Ideal.span {toAffFunc d f}:=by
  have hne:Ideal.span {toAffFunc d f}≠⊥:=by
    rw[ne_eq,Ideal.span_singleton_eq_bot];exact fun h0=>hf (toAffFunc_injective d (h0.trans (map_zero _).symm))
  refine idealDiv_injective (affIdealOf_ne_bot _) hne ?_;rw[idealDiv_affIdealOf (divHom_nonneg d f hf)];ext v;cases v with
  | inr i=>rw[finPart_apply_inf,idealDiv_apply_inf]
  | inl p =>
    rw[finPart_apply_fin,divHom,Finsupp.add_apply,divFuncRaw_apply,Finsupp.smul_apply,H_Z_apply_fin,smul_zero,add_zero,idealDiv_apply_fin];have ha:toAffFunc d f≠0:=fun h0=>hf (toAffFunc_injective d (h0.trans (map_zero _).symm))
    have hu:toFuncFieldUnit d f hf=Units.mk0 (algebraMap (QfAffRing ℚ) (QfFuncField ℚ) (toAffFunc d f))
        (fun h0=>ha (affToFuncField_injective ℚ (h0.trans (map_zero _).symm))):=Units.ext rfl
    rw[hu,ordAt_fin_algebraMap p ha]
lemma affIdealOf_single_fin (p:IsDedekindDomain.HeightOneSpectrum (QfAffRing ℚ)) :
    affIdealOf (Finsupp.single (Place.fin p) 1)=p.asIdeal :=
  idealDiv_injective (affIdealOf_ne_bot _) p.ne_bot (by
    rw[idealDiv_affIdealOf (Finsupp.single_nonneg.mpr (by norm_num)),idealDiv_prime p]
    ext v;cases v with | inl q=>simp[finPart_apply_fin] | inr i=>simp[finPart_apply_inf])
lemma affIdealOf_single_inf (i:InfPlace) :
    affIdealOf (Finsupp.single (Place.inf i) 1)=⊤ :=
  idealDiv_injective (affIdealOf_ne_bot _) top_ne_bot (by
    rw[idealDiv_affIdealOf (Finsupp.single_nonneg.mpr (by norm_num)),idealDiv_top]
    ext v;cases v with | inl q=>simp[finPart_apply_fin] | inr j=>simp[finPart_apply_inf])
lemma toAffFunc_eq_evalV {d:ℕ} {F:Type*} [Field F] (f:V d F) :
    toAffFunc d f=evalV d (mapV d (algebraMap F (QfAffRing F)) f) (affX F) (affY F) 1:=by
  rw[toAffFunc_apply,evalV];refine Finset.sum_congr rfl fun m _=>?_
  simp[mapV,Algebra.smul_def,mul_assoc]
private lemma ideal_map_relNorm_le (I:Ideal (QfAffRing ℚ)) (hI:I≠⊥) :
    Ideal.map (algebraMap (Polynomial ℚ) (QfAffRing ℚ)) (Ideal.relNorm (Polynomial ℚ) I)<= I:=by
  have:Module.Finite (Polynomial ℚ) (QfAffRing ℚ):=(AdjoinRoot.powerBasis' (qfPolyY_monic ℚ)).finite;have:Algebra.IsIntegral (Polynomial ℚ) (QfAffRing ℚ):=Algebra.IsIntegral.of_finite (Polynomial ℚ) (QfAffRing ℚ)
  have h1:∀ w:IsDedekindDomain.HeightOneSpectrum (QfAffRing ℚ),Ideal.map (algebraMap (Polynomial ℚ) (QfAffRing ℚ)) (Ideal.relNorm (Polynomial ℚ) w.asIdeal)<= w.asIdeal:=fun w=>by
    have hmax:w.asIdeal.IsMaximal:=Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
    have hp_max:(Ideal.under (Polynomial ℚ) w.asIdeal).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap (Polynomial ℚ) (QfAffRing ℚ))
        (Algebra.IsIntegral.isIntegral (R:=Polynomial ℚ) (A:=QfAffRing ℚ)) w.asIdeal
    have:w.asIdeal.LiesOver (Ideal.under (Polynomial ℚ) w.asIdeal):=⟨rfl⟩;rw[Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (Ideal.under (Polynomial ℚ) w.asIdeal),Ideal.map_pow];let _:Field (Polynomial ℚ ⧸ Ideal.under (Polynomial ℚ) w.asIdeal):=Ideal.Quotient.field _
    have:Module.Finite (Polynomial ℚ) (QfAffRing ℚ ⧸ w.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ (Polynomial ℚ) w.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
    have:Module.Finite (Polynomial ℚ ⧸ Ideal.under (Polynomial ℚ) w.asIdeal) (QfAffRing ℚ ⧸ w.asIdeal) :=
      Module.Finite.of_restrictScalars_finite (Polynomial ℚ) _ _
    have hf:1<= w.asIdeal.inertiaDeg (Polynomial ℚ):=by
      rw[Ideal.inertiaDeg_eq_of_isMaximal (Ideal.under (Polynomial ℚ) w.asIdeal) w.asIdeal];exact Module.finrank_pos
    exact (Ideal.pow_le_self (by omega)).trans Ideal.map_comap_le
  have hfin_id:finPart (idealDiv I hI)=idealDiv I hI:=by
    ext v;cases v with | inl p=>exact finPart_apply_fin _ p | inr i=>rw[finPart_apply_inf,idealDiv_apply_inf]
  have heq:affIdealOf (idealDiv I hI)=I :=
    idealDiv_injective (affIdealOf_ne_bot _) hI ((idealDiv_affIdealOf (idealDiv_nonneg hI)).trans hfin_id)
  rw[←heq];dsimp only[affIdealOf];generalize (idealDiv I hI).support=s
  induction s using Finset.induction_on with
  | empty=>simp
  | insert a s ha ih =>
    rw[Finset.prod_insert ha,map_mul,Ideal.map_mul];refine Ideal.mul_mono ?_ ih
    cases a with
    | inr i=>simp
    | inl p =>
      dsimp only;rw[map_pow,Ideal.map_pow]
      induction ((idealDiv I hI) (Place.fin p)).toNat with
      | zero=>simp
      | succ n ihn=>rw[pow_succ,pow_succ];exact Ideal.mul_mono ihn (h1 p)
lemma mapV_linFormV1 {R S:Type*} [CommRing R] [CommRing S] (φ:R →+* S) (a b c:R) :
    mapV 1 φ (linFormV1 a b c)=linFormV1 (φ a) (φ b) (φ c):=by
  ext ⟨⟨i,j,k⟩,hsum,_⟩
  have hcases:(i,j,k)=(1,0,0)\/(i,j,k)=(0,1,0)\/(i,j,k)=(0,0,1):=by
    dsimp at hsum;rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> rcases k with _ | _ | k <;> (try omega) <;> simp
  simp only[mapV,linFormV1,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul];rcases hcases with h | h | h
  · rcases Prod.mk.inj h with ⟨rfl,h2⟩;rcases Prod.mk.inj h2 with ⟨rfl,rfl⟩;simp[monToV,redMonCoeff]
  · rcases Prod.mk.inj h with ⟨rfl,h2⟩;rcases Prod.mk.inj h2 with ⟨rfl,rfl⟩;simp[monToV,redMonCoeff]
  · rcases Prod.mk.inj h with ⟨rfl,h2⟩;rcases Prod.mk.inj h2 with ⟨rfl,rfl⟩;simp[monToV,redMonCoeff]
lemma relNorm_single_affPt {a b:ℚ} (hQ:qfPoly a b 1=0) :
    Ideal.relNorm (Polynomial ℚ) (affIdealOf (Finsupp.single (ptPlace (mkAffPt a b hQ)) 1)) =
      Ideal.span {Polynomial.X-Polynomial.C b}:=by
  let P:=mkAffPt a b hQ
  have hfin:∃ w:IsDedekindDomain.HeightOneSpectrum (QfAffRing ℚ),ptPlace P=Place.fin w/\Ideal.under (Polynomial ℚ) w.asIdeal=Ideal.span {Polynomial.X-Polynomial.C b}:=by
    have hX:toAffFunc 1 (linFormV1 (0:ℚ) 1 (-b))=algebraMap (Polynomial ℚ) (QfAffRing ℚ) (Polynomial.X-Polynomial.C b):=by
      rw[toAffFunc_eq_evalV,mapV_linFormV1,map_zero,map_one,map_neg,evalV_linFormV1 _ _ _ _ _ _ (qfPoly_affX_affY ℚ),map_sub];have hY:algebraMap (Polynomial ℚ) (QfAffRing ℚ) Polynomial.X=affY ℚ:=rfl;have hC:algebraMap (Polynomial ℚ) (QfAffRing ℚ) (Polynomial.C b)=algebraMap ℚ (QfAffRing ℚ) b:=rfl;rw[hY,hC];ring
    cases hp:ptPlace P with
    | inr i =>
      have h0:P=P0_pt ℚ\/P=P1_pt ℚ\/P=P2_pt ℚ:=by
        cases i
        · exact Or.inl (ptPlace_injective ℚ (hp.trans (ptPlace_P0 ℚ).symm))
        · exact Or.inr (Or.inl (ptPlace_injective ℚ (hp.trans (ptPlace_P1 ℚ).symm)))
        · exact Or.inr (Or.inr (ptPlace_injective ℚ (hp.trans (ptPlace_P2 ℚ).symm)))
      exfalso;rcases h0 with h | h | h <;> (obtain ⟨t,ht,_,_,hz⟩:=mkPt_eq_iff.mp h;norm_num at hz)
    | inl w =>
      refine ⟨w,rfl,?_⟩
      have hL_ne:linFormV1 (0:ℚ) 1 (-b)≠0:=fun h0=>by
        have:=congrFun h0 ⟨(0,1,0),by decide⟩;simp[linFormV1,monToV,redMonCoeff] at this
      have hmem_supp:Place.fin w∈(divHom 1 (linFormV1 (0:ℚ) 1 (-b)) hL_ne).support:=by
        change Sum.inl w∈_;rw[←hp,Finsupp.mem_support_iff]
        exact ne_of_gt ((divHom_ptPlace_pos_iff 1 _ hL_ne a b 1 (Or.inr (Or.inr one_ne_zero)) hQ).mpr (by
          rw[evalV_linFormV1 _ _ _ _ _ _ hQ];ring))
      have hdvd:w.asIdeal ∣ Ideal.span {toAffFunc 1 (linFormV1 (0:ℚ) 1 (-b))}:=by
        rw[←affIdealOf_divHom _ hL_ne]
        have hle:Finsupp.single (Place.fin w) 1<= divHom 1 (linFormV1 (0:ℚ) 1 (-b)) hL_ne:=fun u=>by
          by_cases hu:u=Place.fin w
          · subst hu;rw[Finsupp.single_eq_same]
            have h1:=divHom_nonneg 1 _ hL_ne (Place.fin w);simp only[Finsupp.zero_apply] at h1;have h2:=Finsupp.mem_support_iff.mp hmem_supp;omega
          · rw[Finsupp.single_eq_of_ne hu];exact divHom_nonneg 1 _ hL_ne u
        rw[show divHom 1 (linFormV1 (0:ℚ) 1 (-b)) hL_ne =
            Finsupp.single (Place.fin w) 1+(divHom 1 (linFormV1 (0:ℚ) 1 (-b)) hL_ne-Finsupp.single (Place.fin w) 1) by abel,affIdealOf_add (Finsupp.single_nonneg.mpr (by norm_num)) (sub_nonneg.mpr hle),affIdealOf_single_fin]
        exact dvd_mul_right _ _
      have hsub_id:Ideal.span {Polynomial.X-Polynomial.C b}<= Ideal.under (Polynomial ℚ) w.asIdeal:=by
        rw[Ideal.span_singleton_le_iff_mem,Ideal.mem_under,←hX];exact (Ideal.dvd_iff_le.mp hdvd) (Ideal.subset_span (Set.mem_singleton _))
      exact ((PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C b)).eq_of_le
        (Ideal.IsPrime.ne_top inferInstance) hsub_id).symm
  rcases hfin with ⟨w,hw_eq,hunder⟩
  rw[hw_eq,affIdealOf_single_fin];have hmax:w.asIdeal.IsMaximal:=Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
  have hp_max:(Ideal.under (Polynomial ℚ) w.asIdeal).IsMaximal:=by
    rw[hunder];exact PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C b)
  have:w.asIdeal.LiesOver (Ideal.under (Polynomial ℚ) w.asIdeal):=⟨rfl⟩;rw[Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (Ideal.under (Polynomial ℚ) w.asIdeal),hunder]
  have hdeg1:(Module.finrank ℚ (Polynomial ℚ ⧸ Ideal.relNorm (Polynomial ℚ) w.asIdeal):ℤ)=1:=by
    rw[←degDiv_idealDiv_eq_finrank_relNorm w.ne_bot,idealDiv_prime w,degDiv_single,←hw_eq,placeDeg_ptPlace];ring
  rw[Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (Ideal.under (Polynomial ℚ) w.asIdeal),hunder,Ideal.span_singleton_pow] at hdeg1
  have hfin_pow:Module.finrank ℚ (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X-Polynomial.C b)^w.asIdeal.inertiaDeg (Polynomial ℚ)}) =
      w.asIdeal.inertiaDeg (Polynomial ℚ):=by
    let pb:=AdjoinRoot.powerBasis (pow_ne_zero (w.asIdeal.inertiaDeg (Polynomial ℚ)) (Polynomial.X_sub_C_ne_zero b))
    have h1:Module.finrank ℚ (AdjoinRoot ((Polynomial.X-Polynomial.C b)^w.asIdeal.inertiaDeg (Polynomial ℚ))) =
        w.asIdeal.inertiaDeg (Polynomial ℚ):=by
      rw[pb.finrank,AdjoinRoot.powerBasis_dim,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
    exact h1
  have hf_eq:w.asIdeal.inertiaDeg (Polynomial ℚ)=1:=by omega
  rw[hf_eq,pow_one]
private def polyYZ_V (d:ℕ) (pL:List ℤ) (R:Type*) [CommRing R]:V d R :=
  fun m=>if m.1.1=0 then (pL.getD m.1.2.1 0:R) else 0
private lemma mapV_polyYZ_V {R S:Type*} [CommRing R] [CommRing S] (φ:R →+* S) (d:ℕ) (pL:List ℤ) :
    mapV d φ (polyYZ_V d pL R)=polyYZ_V d pL S:=by
  ext m;simp only[mapV,polyYZ_V];split_ifs <;> simp
private lemma evalV_polyYZ_V' {R:Type*} [CommRing R] (d:ℕ) (pL:List ℤ) (x y z:R) :
    evalV d (polyYZ_V d pL R) x y z=∑ k∈Finset.range (d+1),(pL.getD k 0:R)*y^k*z^(d-k):=by
  rw[evalV]
  have hsub:∀ m:ReducedMon d,polyYZ_V d pL R m*x^m.1.1*y^m.1.2.1*z^m.1.2.2 =
      if m.1.1=0 then (pL.getD m.1.2.1 0:R)*y^m.1.2.1*z^m.1.2.2 else 0:=fun m=>by
    simp only[polyYZ_V];split_ifs with h0
    · rw[h0,pow_zero,mul_one]
    · simp
  simp_rw[hsub];rw[←Finset.sum_filter];refine Finset.sum_bij (fun m _=>m.1.2.1) ?_ ?_ ?_ ?_
  · intro m hm;rw[Finset.mem_filter] at hm;rw[Finset.mem_range];have:=m.2.1;omega
  · intro m1 hm1 m2 hm2 heq
    rw[Finset.mem_filter] at hm1 hm2;rcases m1 with ⟨⟨i1,j1,k1⟩,h1a,h1b⟩;rcases m2 with ⟨⟨i2,j2,k2⟩,h2a,h2b⟩
    dsimp only at hm1 hm2 heq h1a h2a;subst heq;have hi1:i1=0:=hm1.2;have hi2:i2=0:=hm2.2;subst hi1;subst hi2;have hk:k1=k2:=by omega
    subst hk;rfl
  · intro k hk;rw[Finset.mem_range] at hk
    refine ⟨⟨(0,k,d-k),⟨by dsimp;omega,by dsimp;omega⟩⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
  · intro m hm;rw[Finset.mem_filter] at hm
    have h1:=m.2.1;have h2:m.1.1=0:=hm.2;rw[show m.1.2.2=d-m.1.2.1 by omega]
private lemma toAffFunc_polyYZ_V {F:Type*} [Field F] {d:ℕ} {pL:List ℤ} (hlen:pL.length<= d+1) :
    toAffFunc d (polyYZ_V d pL F)=algebraMap (Polynomial F) (QfAffRing F) (ipToPoly F pL):=by
  rw[toAffFunc_apply]
  have hev:(∑ m:ReducedMon d,polyYZ_V d pL F m•((affX F)^m.1.1*(affY F)^m.1.2.1)) =
      evalV d (polyYZ_V d pL (QfAffRing F)) (affX F) (affY F) 1:=by
    rw[evalV];refine Finset.sum_congr rfl fun m _=>?_
    simp only[polyYZ_V,one_pow,mul_one,Algebra.smul_def];split_ifs <;> simp[mul_assoc]
  rw[hev,evalV_polyYZ_V']
  have h1:∀ k∈Finset.range (d+1),(pL.getD k 0:QfAffRing F)*(affY F)^k*1^(d-k) =
      algebraMap (Polynomial F) (QfAffRing F) (Polynomial.C (pL.getD k 0:F)*Polynomial.X^k):=fun k _=>by
    rw[map_mul,map_pow,one_pow,mul_one,algMap_C_int];rfl
  rw[Finset.sum_congr rfl h1,←map_sum];congr 1;ext k;change (Polynomial.lcoeff F k) (∑ x∈Finset.range (d+1),Polynomial.C (pL.getD x 0:F)*Polynomial.X^x)=(ipToPoly F pL).coeff k;rw[map_sum,ipToPoly_coeff'];change ∑ x∈Finset.range (d+1),(Polynomial.C (pL.getD x 0:F)*Polynomial.X^x).coeff k=_
  by_cases hk:k< d+1
  · rw[Finset.sum_eq_single k]
    · simp
    · intro j _ hj;simp[Ne.symm hj]
    · intro hn;exact absurd (Finset.mem_range.mpr hk) hn
  · rw[Finset.sum_eq_zero fun j hj=>by simp[show k≠j by rw[Finset.mem_range] at hj;omega]]
    rw[List.getD_eq_default _ _ (by omega),Int.cast_zero]
private lemma evalV_polyYZ_V_aff {R:Type*} [CommRing R] {d:ℕ} {pL:List ℤ} (hlen:pL.length<= d+1) (x y:R) :
    evalV d (polyYZ_V d pL R) x y 1=ipEval pL y:=by
  rw[evalV_polyYZ_V',ipEval_eq_eval₂']
  have hlt:(ipToPoly ℤ pL).natDegree< d+1:=by
    cases pL with
    | nil=>simp[ipToPoly]
    | cons c cs=>exact lt_of_le_of_lt (ipToPoly_natDegree_le' (c :: cs)) (by simp at hlen ⊢;omega)
  rw[Polynomial.eval₂_eq_sum_range' (f:=Int.castRingHom R) (x:=y) (p:=ipToPoly ℤ pL) (n:=d+1) hlt];refine Finset.sum_congr rfl fun k _=>by rw[one_pow,mul_one,ipToPoly_coeff'];simp
private lemma evalV_polyYZ_V_z0 {R:Type*} [CommRing R] (d:ℕ) (pL:List ℤ) (x:R) :
    evalV d (polyYZ_V d pL R) x 1 0=(pL.getD d 0:R):=by
  rw[evalV_polyYZ_V',Finset.sum_eq_single d]
  · simp
  · intro k hk hne;rw[Finset.mem_range] at hk;rw[zero_pow (by omega),mul_zero]
  · intro hn;exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hn
lemma redDiv_ZMod_single_inf (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)] (i:InfPlace) :
    redDiv_ZMod q (Finsupp.single (Place.inf i) 1)=Finsupp.single (Place.inf i) 1:=by
  cases i
  · rw[redDiv_ZMod,←ptPlace_P0 ℚ,specDiv_ptPlace]
    have h1:=specPt_mkPt_primitive (R:=ℤ) (K:=ℚ) (Int.castRingHom (ZMod q)) (x:=1) (y:=0) (z:=0) (by simp[qfPoly]) (Or.inl (by simp))
    simp only[map_one,map_zero] at h1;exact congrArg (fun u=>Finsupp.single u 1) (by simpa[P0_pt] using (congrArg ptPlace h1).trans (ptPlace_P0 (ZMod q)))
  · rw[redDiv_ZMod,←ptPlace_P1 ℚ,specDiv_ptPlace]
    have h1:=specPt_mkPt_primitive (R:=ℤ) (K:=ℚ) (Int.castRingHom (ZMod q)) (x:=0) (y:=1) (z:=0) (by simp[qfPoly]) (Or.inr (Or.inl (by simp)))
    simp only[map_one,map_zero] at h1;exact congrArg (fun u=>Finsupp.single u 1) (by simpa[P1_pt] using (congrArg ptPlace h1).trans (ptPlace_P1 (ZMod q)))
  · rw[redDiv_ZMod,←ptPlace_P2 ℚ,specDiv_ptPlace]
    have h1:=specPt_mkPt_primitive (R:=ℤ) (K:=ℚ) (Int.castRingHom (ZMod q)) (x:=1) (y:=1) (z:=0) (by simp[qfPoly]) (Or.inl (by simp))
    simp only[map_one,map_zero] at h1;exact congrArg (fun u=>Finsupp.single u 1) (by simpa[P2_pt] using (congrArg ptPlace h1).trans (ptPlace_P2 (ZMod q)))
theorem residual_spec_of_q3Norm {d:ℕ} (F:V d ℤ) (u:Q3L)
    (haff:toAffFunc d (mapV d (algebraMap ℤ ℚ) F)=q3LToAff ℚ u)
    (hFQ:mapV d (algebraMap ℤ ℚ) F≠0)
    {D_fix R:Stage2.Div ℚ} (hfix_nn:0<= D_fix) (hR_nn:0<= R)
    (hdiv_eq:divHom d (mapV d (algebraMap ℤ ℚ) F) hFQ=D_fix+R)
    {pFix pR:List ℤ}
    (hfix_norm:Ideal.relNorm (Polynomial ℚ) (affIdealOf D_fix)=Ideal.span {ipToPoly ℚ pFix})
    (hpFix_ne:ipToPoly ℚ pFix≠0)
    (hnorm_eq:ipTrimR (ipSubR (q3LNorm u) (ipMulR pFix pR))=[])
    (hpR_ne:ipToPoly ℚ pR≠0) :
    let dR:=pR.length-1
    (∀ (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)] (a b:ZMod q) (hQ:qfPoly a b 1=0),ptPlace (mkAffPt a b hQ)∈(redDiv_ZMod q R).support->ipEval pR b=0)/\(∀ (q:ℕ) [Fact q.Prime] [Fact ((13:ZMod q)≠0)],degDiv R=(dR:ℤ)->(pR.getD dR 0:ZMod q)≠0->Place.inf .P1∉(redDiv_ZMod q R).support/\Place.inf .P2∉(redDiv_ZMod q R).support):=by
  intro dR;have hlen:pR.length<= dR+1:=by omega
  have hpoly_ne:polyYZ_V dR pR ℚ≠0:=fun h0=>hpR_ne (by
    have h1:=toAffFunc_polyYZ_V (F:=ℚ) hlen;rw[h0,map_zero] at h1;exact (FaithfulSMul.algebraMap_injective (Polynomial ℚ) (QfAffRing ℚ)) (h1.symm.trans (map_zero _).symm))
  have hrel_R:Ideal.relNorm (Polynomial ℚ) (affIdealOf R)=Ideal.span {ipToPoly ℚ pR}:=by
    have h1:Ideal.relNorm (Polynomial ℚ) (affIdealOf (divHom d (mapV d (algebraMap ℤ ℚ) F) hFQ)) =
        Ideal.span {ipToPoly ℚ (q3LNorm u)}:=by
      rw[affIdealOf_divHom,Ideal.relNorm_singleton,Algebra.intNorm_eq_norm,haff,q3LToAff_norm_eq]
    rw[hdiv_eq,affIdealOf_add hfix_nn hR_nn,map_mul,hfix_norm,ipToPoly_eq_of_sub_trim (R:=ℚ) hnorm_eq,ipToPoly_mulR,←Ideal.span_singleton_mul_span_singleton] at h1;exact mul_left_cancel₀ (by rwa[ne_eq,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]) h1
  have hle_fin:finPart R<= divHom dR (polyYZ_V dR pR ℚ) hpoly_ne:=by
    have hmap_le:=ideal_map_relNorm_le (affIdealOf R) (affIdealOf_ne_bot R);rw[hrel_R,Ideal.map_span,Set.image_singleton,←toAffFunc_polyYZ_V (F:=ℚ) hlen,←affIdealOf_divHom (polyYZ_V dR pR ℚ) hpoly_ne] at hmap_le;obtain ⟨J,hJ⟩:=Ideal.dvd_iff_le.mpr hmap_le;have hJ_ne:J≠⊥:=fun h0=>affIdealOf_ne_bot _ (by rw[hJ,h0,Ideal.mul_bot])
    have hdiv_eq':finPart (divHom dR (polyYZ_V dR pR ℚ) hpoly_ne)=finPart R+idealDiv J hJ_ne:=by
      rw[←idealDiv_affIdealOf (divHom_nonneg dR _ hpoly_ne),←idealDiv_affIdealOf hR_nn,←idealDiv_mul (affIdealOf_ne_bot R) hJ_ne];congr 1
    intro v;cases v with
    | inr i=>rw[finPart_apply_inf];exact divHom_nonneg dR _ hpoly_ne _
    | inl p =>
      change finPart R (Place.fin p)<= divHom dR (polyYZ_V dR pR ℚ) hpoly_ne (Place.fin p);have hv:=congrArg (fun D:Stage2.Div ℚ=>D (Place.fin p)) hdiv_eq'
      rw[finPart_apply_fin,Finsupp.add_apply] at hv;have hnn:=idealDiv_nonneg hJ_ne (Place.fin p);simp only[Finsupp.zero_apply] at hnn;omega
  refine ⟨fun q _ _ a b hQ hmem=>?_,fun q _ _ hdegR hlc_ne=>?_⟩
  · by_cases hzero:polyYZ_V dR pR (ZMod q)=0
    · rw[←evalV_polyYZ_V_aff hlen a b,hzero,evalV_zero]
    · have hinf_disj:∀ D:Stage2.Div ℚ,(∀ p,D (Place.fin p)=0)->redDiv_ZMod q D (ptPlace (mkAffPt a b hQ))=0:=fun D hD=>by
        have hdecomp:D=D (Place.inf .P0)•Finsupp.single (Place.inf .P0) 1+D (Place.inf .P1)•Finsupp.single (Place.inf .P1) 1+D (Place.inf .P2)•Finsupp.single (Place.inf .P2) 1:=by
          ext v;cases v with | inl p=>simp[hD p] | inr i=>cases i <;> simp
        rw[hdecomp,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,redDiv_ZMod_single_inf q .P0,redDiv_ZMod_single_inf q .P1,redDiv_ZMod_single_inf q .P2]
        have hne_inf:∀ i:InfPlace,ptPlace (mkAffPt a b hQ)≠Place.inf i:=fun i hi=>by
          have h0:mkAffPt a b hQ=P0_pt (ZMod q)\/mkAffPt a b hQ=P1_pt (ZMod q)\/mkAffPt a b hQ=P2_pt (ZMod q):=by
            cases i
            · exact Or.inl (ptPlace_injective (ZMod q) (hi.trans (ptPlace_P0 (ZMod q)).symm))
            · exact Or.inr (Or.inl (ptPlace_injective (ZMod q) (hi.trans (ptPlace_P1 (ZMod q)).symm)))
            · exact Or.inr (Or.inr (ptPlace_injective (ZMod q) (hi.trans (ptPlace_P2 (ZMod q)).symm)))
          rcases h0 with h | h | h <;> (obtain ⟨t,ht,_,_,hz⟩:=mkPt_eq_iff.mp h;simp at hz)
        simp[hne_inf .P0,hne_inf .P1,hne_inf .P2]
      have hR_val:redDiv_ZMod q R (ptPlace (mkAffPt a b hQ))=redDiv_ZMod q (finPart R) (ptPlace (mkAffPt a b hQ)):=by
        conv_lhs=>rw[show R=finPart R+(R-finPart R) by abel,map_add,Finsupp.add_apply]
        rw[hinf_disj (R-finPart R) (fun p=>by simp[finPart_apply_fin]),add_zero]
      have hpos:0< redDiv_ZMod q (finPart R) (ptPlace (mkAffPt a b hQ)):=by
        have h1:=redDiv_ZMod_nonneg q hR_nn (ptPlace (mkAffPt a b hQ));simp only[Finsupp.zero_apply] at h1;have h2:=Finsupp.mem_support_iff.mp hmem;rw[hR_val] at h1 h2;omega
      have hle_q:redDiv_ZMod q (finPart R)<= divHom dR (polyYZ_V dR pR (ZMod q)) hzero:=by
        have hcongr:∀ {F:Type} [Field F] [Fact ((13:F)≠0)] {u v:V dR F} (hu:u≠0) (hv:v≠0),u=v->divHom dR u hu=divHom dR v hv:=by rintro _ _ _ _ _ _ _ rfl;rfl
        have h1:=redDiv_ZMod_mono q hle_fin;have hbar:mapV dR (Int.castRingHom (ZMod q)) (polyYZ_V dR pR ℤ)≠0:=by rwa[mapV_polyYZ_V]
        have hQ':mapV dR (algebraMap ℤ ℚ) (polyYZ_V dR pR ℤ)≠0:=by rwa[mapV_polyYZ_V]
        have h2:=specDiv_divHom_primitive (R:=ℤ) (K:=ℚ) (Int.castRingHom (ZMod q)) (polyYZ_V dR pR ℤ) hbar;dsimp only at h2;refine h1.trans (le_of_eq ?_);rw[redDiv_ZMod,hcongr hpoly_ne hQ' (mapV_polyYZ_V (algebraMap ℤ ℚ) dR pR).symm,h2,hcongr hbar hzero (mapV_polyYZ_V (Int.castRingHom (ZMod q)) dR pR)]
      have hpos2:0< divHom dR (polyYZ_V dR pR (ZMod q)) hzero (ptPlace (mkAffPt a b hQ)):=lt_of_lt_of_le hpos (hle_q _);have hev0:=(divHom_ptPlace_pos_iff dR _ hzero a b 1 (Or.inr (Or.inr one_ne_zero)) hQ).mp hpos2;rwa[evalV_polyYZ_V_aff hlen] at hev0
  · have hdeg_fin:degDiv (finPart R)=(dR:ℤ):=by
      rw[←idealDiv_affIdealOf hR_nn,degDiv_idealDiv_eq_finrank_relNorm (affIdealOf_ne_bot R),hrel_R]
      have hdeg_pR:(ipToPoly ℚ pR).natDegree=dR :=
        le_antisymm (ipToPoly_natDegree_le' pR) (Polynomial.le_natDegree_of_ne_zero (by
          rw[ipToPoly_coeff'];exact fun h0=>hlc_ne (by
            have hz:pR.getD dR 0=0:=Int.cast_injective (α:=ℚ) (by simpa using h0)
            rw[hz,Int.cast_zero])))
      let pb:=AdjoinRoot.powerBasis hpR_ne
      have hfin:Module.finrank ℚ (AdjoinRoot (ipToPoly ℚ pR))=dR:=by
        rw[pb.finrank,AdjoinRoot.powerBasis_dim,hdeg_pR]
      exact_mod_cast hfin
    have hR_eq:finPart R=R:=eq_of_le_of_degDiv_eq (finPart_le hR_nn) (by rw[hdeg_fin,hdegR])
    have hpoly_q:polyYZ_V dR pR (ZMod q)≠0:=fun h0=>hlc_ne (by
      have:=congrFun h0 ⟨(0,dR,0),⟨by dsimp;omega,by dsimp;omega⟩⟩;simpa[polyYZ_V] using this)
    have hle_q:redDiv_ZMod q R<= divHom dR (polyYZ_V dR pR (ZMod q)) hpoly_q:=by
      have hcongr:∀ {F:Type} [Field F] [Fact ((13:F)≠0)] {u v:V dR F} (hu:u≠0) (hv:v≠0),u=v->divHom dR u hu=divHom dR v hv:=by rintro _ _ _ _ _ _ _ rfl;rfl
      rw[←hR_eq];have h1:=redDiv_ZMod_mono q hle_fin;have hbar:mapV dR (Int.castRingHom (ZMod q)) (polyYZ_V dR pR ℤ)≠0:=by rwa[mapV_polyYZ_V]
      have hQ':mapV dR (algebraMap ℤ ℚ) (polyYZ_V dR pR ℤ)≠0:=by rwa[mapV_polyYZ_V]
      have h2:=specDiv_divHom_primitive (R:=ℤ) (K:=ℚ) (Int.castRingHom (ZMod q)) (polyYZ_V dR pR ℤ) hbar;dsimp only at h2;refine h1.trans (le_of_eq ?_);rw[redDiv_ZMod,hcongr hpoly_ne hQ' (mapV_polyYZ_V (algebraMap ℤ ℚ) dR pR).symm,h2,hcongr hbar hpoly_q (mapV_polyYZ_V (Int.castRingHom (ZMod q)) dR pR)]
    refine ⟨fun hmem=>hlc_ne ?_,fun hmem=>hlc_ne ?_⟩
    · have hpos:0< divHom dR (polyYZ_V dR pR (ZMod q)) hpoly_q (ptPlace (P1_pt (ZMod q))):=by
        rw[ptPlace_P1];have h1:=redDiv_ZMod_nonneg q hR_nn (Place.inf .P1);simp only[Finsupp.zero_apply] at h1;have h2:=Finsupp.mem_support_iff.mp hmem;have h3:=hle_q (Place.inf .P1);omega
      have h0:=(divHom_ptPlace_pos_iff dR _ hpoly_q 0 1 0 (Or.inr (Or.inl one_ne_zero)) (by simp[qfPoly])).mp hpos
      rwa[evalV_polyYZ_V_z0] at h0
    · have hpos:0< divHom dR (polyYZ_V dR pR (ZMod q)) hpoly_q (ptPlace (P2_pt (ZMod q))):=by
        rw[ptPlace_P2];have h1:=redDiv_ZMod_nonneg q hR_nn (Place.inf .P2);simp only[Finsupp.zero_apply] at h1;have h2:=Finsupp.mem_support_iff.mp hmem;have h3:=hle_q (Place.inf .P2);omega
      have h0:=(divHom_ptPlace_pos_iff dR _ hpoly_q 1 1 0 (Or.inl one_ne_zero) (by simp[qfPoly])).mp hpos
      rwa[evalV_polyYZ_V_z0] at h0
instance factPrime2_res:Fact (Nat.Prime 2):=⟨by decide⟩
instance factPrime3_res:Fact (Nat.Prime 3):=⟨by decide⟩
instance factPrime7_res:Fact (Nat.Prime 7):=⟨by decide⟩
instance factPrime83_res:Fact (Nat.Prime 83):=⟨by decide⟩
instance factPrime97_res:Fact (Nat.Prime 97):=⟨by decide⟩
private lemma rat_irred_of_mod_p_list {p:ℕ} [Fact p.Prime] (cs:List ℤ) (cmod:List (ZMod p))
    (u:ZMod p) (hu:u≠0) (i1 i2:ℕ)
    (hlast_ne:cs.getD (cs.length-1) 0≠0)
    (hprim_gcd:Int.gcd (cs.getD i1 0) (cs.getD i2 0)=1)
    (hlc_mod:((cs.getD (cs.length-1) 0:ℤ):ZMod p)≠0)
    (hmap:cs.map (Int.cast:ℤ->ZMod p)=cmod.map (u*·))
    (hirr_mod:Irreducible (listToPolyZ cmod)) :
    Irreducible (ipToPoly ℚ cs)/\(ipToPoly ℚ cs).natDegree=cs.length-1:=by
  have hdegZ:(ipToPoly ℤ cs).natDegree=cs.length-1 :=
    le_antisymm (ipToPoly_natDegree_le' cs)
      (Polynomial.le_natDegree_of_ne_zero (by rw[ipToPoly_coeff'];exact hlast_ne))
  have hprim:(ipToPoly ℤ cs).IsPrimitive:=fun r ⟨q,hq⟩=>by
    have h1:=congrArg (fun f=>f.coeff i1) hq;rw[Polynomial.coeff_C_mul,ipToPoly_coeff'] at h1
    have h2:=congrArg (fun f=>f.coeff i2) hq;rw[Polynomial.coeff_C_mul,ipToPoly_coeff'] at h2
    have hd:(r.natAbs:ℕ) ∣ Int.gcd (cs.getD i1 0) (cs.getD i2 0) :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ⟨q.coeff i1,h1⟩) (Int.natAbs_dvd_natAbs.mpr ⟨q.coeff i2,h2⟩)
    rw[hprim_gcd] at hd;exact Int.isUnit_iff_natAbs_eq.mpr (Nat.eq_one_of_dvd_one hd)
  have hlc:((ipToPoly ℤ cs).leadingCoeff:ZMod p)≠0:=by
    rw[Polynomial.leadingCoeff,hdegZ,ipToPoly_coeff'];exact hlc_mod
  have hsc:∀ l:List (ZMod p),listToPolyZ (l.map (u*·))=Polynomial.C u*listToPolyZ l:=fun l=>by
    induction l with | nil=>simp[listToPolyZ] | cons a as ih=>simp[listToPolyZ,ih];ring
  have hirrZ:Irreducible ((ipToPoly ℤ cs).map (Int.castRingHom (ZMod p))):=by
    rw[ipToPoly_map_zmod',hmap,hsc]
    exact (associated_unit_mul_left (listToPolyZ cmod) (Polynomial.C u)
      ((isUnit_iff_ne_zero.mpr hu).map Polynomial.C)).irreducible_iff.mpr hirr_mod
  have hirrQ:Irreducible (ipToPoly ℚ cs):=by
    rw[←ipToPoly_map' (R:=ℚ)];exact rat_irreducible_of_mod_p (ipToPoly ℤ cs) hprim hlc hirrZ
  exact ⟨hirrQ,by rw[←ipToPoly_map' (R:=ℚ),Polynomial.natDegree_map_eq_of_injective Int.cast_injective,hdegZ]⟩
def d4BW2L:List ℤ:=[-10699,16984,-88,-26837,26384]
def d4BW3L:List ℤ:=[272640,58592,-764280,-409853,147408]
def s7L:List ℤ:=[-224,1088,-2151,2257,-1374,490,-96,8]
def s6L:List ℤ:=[75,-35,-34,-79,-2,-3,3]
def s2L:List ℤ:=[-1,-1,3]
def xBW2Num:List ℤ:=[153459408,-119570265,30372198,125429536]
def xBW2Den:ℤ:=56263309
def xBW3Num:List ℤ:=[-65856656,52008516,140973945,-34935696]
def xBW3Den:ℤ:=11136784
def xS7Num:List ℤ:=[16996,-68269,107387,-82682,34174,-7392,664]
def xS7Den:ℤ:=868
def xS6Num:List ℤ:=[-2200,5785,1944,803,90,-57]
def xS6Den:ℤ:=5750
def xS2Num:List ℤ:=[2,-2]
def xS2Den:ℤ:=1
lemma bw2Q_irred:Irreducible (ipToPoly ℚ d4BW2L)/\(ipToPoly ℚ d4BW2L).natDegree=4 :=
  rat_irred_of_mod_p_list (p:=3) d4BW2L [1,2,1,2,1] 2 (by decide) 0 1
    (by decide) (by decide) (by decide) (by decide)
    (zmod_irreducible_of_frobenius_bezout [1,2,1,2,1] (by decide) (by decide)
      [([1,1,2],[0,2,1,1]),([2,1],[2,2,1])] (by decide) (by decide +kernel))
lemma bw3Q_irred:Irreducible (ipToPoly ℚ d4BW3L)/\(ipToPoly ℚ d4BW3L).natDegree=4 :=
  rat_irred_of_mod_p_list (p:=7) d4BW3L [2,1,4,2,1] 2 (by decide) 0 3
    (by decide) (by decide) (by decide) (by decide)
    (zmod_irreducible_of_frobenius_bezout [2,1,4,2,1] (by decide) (by decide)
      [([4,4],[5,5,2,6]),([0,6,2],[3,3,3,1])] (by decide) (by decide +kernel))
lemma s7Q_irred:Irreducible (ipToPoly ℚ s7L)/\(ipToPoly ℚ s7L).natDegree=7 :=
  rat_irred_of_mod_p_list (p:=3) s7L [2,1,0,2,0,2,0,1] 2 (by decide) 0 2
    (by decide) (by decide) (by decide) (by decide)
    (zmod_irreducible_of_frobenius_bezout [2,1,0,2,0,2,0,1] (by decide) (by decide)
      [([2],[2,0,0,0,1]),([0,2,0,2,2],[1,1,2,2,1,2,2]),([1,2,0,0,1,1],[2,2,1,0,2,1,1])] (by decide) (by decide +kernel))
lemma s6Q_irred:Irreducible (ipToPoly ℚ s6L)/\(ipToPoly ℚ s6L).natDegree=6 :=
  rat_irred_of_mod_p_list (p:=7) s6L [4,0,5,4,4,6,1] 3 (by decide) 0 2
    (by decide) (by decide) (by decide) (by decide)
    (zmod_irreducible_of_frobenius_bezout [4,0,5,4,4,6,1] (by decide) (by decide)
      [([2,3,5,3,1],[0,3,2,6,6,5]),([1,2,6,0,2],[3,3,4,2,2,5]),([6,1,0,4,4],[1,5,4,0,2,4])] (by decide) (by decide +kernel))
lemma s2Q_irred:Irreducible (ipToPoly ℚ s2L)/\(ipToPoly ℚ s2L).natDegree=2 :=
  rat_irred_of_mod_p_list (p:=2) s2L [1,1,1] 1 (by decide) 0 1
    (by decide) (by decide) (by decide) (by decide)
    (zmod_irreducible_of_frobenius_bezout [1,1,1] (by decide) (by decide)
      [([],[1])] (by decide) (by decide +kernel))
structure RatPlaceData (pL xNumL:List ℤ) (xDen:ℤ) (hirr:Irreducible (ipToPoly ℚ pL)) where
  place:Place ℚ
  deg_eq:placeDeg place=(ipToPoly ℚ pL).natDegree
  relNorm_eq:Ideal.relNorm (Polynomial ℚ) (affIdealOf (Finsupp.single place 1))=Ideal.span {ipToPoly ℚ pL}
  mem_divHom_of_q3:∀ {d:ℕ} (F:V d ℚ) (hF:F≠0) (u:Q3L),toAffFunc d F=q3LToAff ℚ u->ipPseudoRem pL (q3LEvalXNum u xNumL xDen)=[]->Finsupp.single place (1:ℤ)<= divHom d F hF
private noncomputable def mkRatPlace (pL xNumL:List ℤ) (xDen:ℤ)
    (hirr:Irreducible (ipToPoly ℚ pL)) (hlc:pL.getD (pL.length-1) 0≠0) (hden:xDen≠0)
    (hqf:ipPseudoRem pL (qfEvalXNum xNumL xDen)=[]):RatPlaceData pL xNumL xDen hirr:=by
  have:Fact (Irreducible (ipToPoly ℚ pL)):=⟨hirr⟩;let L:=AdjoinRoot (ipToPoly ℚ pL);have:FiniteDimensional ℚ L:=PowerBasis.finite (AdjoinRoot.powerBasis hirr.ne_zero);have:CharZero L:=charZero_of_injective_algebraMap (algebraMap ℚ L).injective;let y0:L:=AdjoinRoot.root (ipToPoly ℚ pL);let x0:L:=ipEval xNumL y0/(xDen:L)
  have hp0:ipEval pL y0=0:=by
    rw[ipEval_eq_eval₂']
    have h1:Polynomial.eval₂ (Int.castRingHom L) y0 (ipToPoly ℤ pL) =
        Polynomial.eval₂ (algebraMap ℚ L) y0 ((ipToPoly ℤ pL).map (Int.castRingHom ℚ)):=by
      rw[Polynomial.eval₂_map];congr 1
    rw[h1,ipToPoly_map'];exact AdjoinRoot.eval₂_root (ipToPoly ℚ pL)
  have hlcL:(pL.getD (pL.length-1) 0:L)≠0:=Int.cast_ne_zero.mpr hlc;have hdenL:(xDen:L)≠0:=Int.cast_ne_zero.mpr hden
  have hQ0:qfPoly x0 y0 1=0:=by
    have hrem:=ipEval_eq_zero_of_pseudoRem hp0 hlcL hqf;simp only[qfEvalXNum,ipEval_trimR,ipEval_addR,ipEval_scaleR,ipEval_mulR,ipEval] at hrem
    push_cast at hrem
    have hsc:(xDen:L)^3*qfPoly x0 y0 1 =
        (ipEval xNumL y0)^3+-(xDen:L)*((3+y0^2)*(ipEval xNumL y0)^2)+((xDen:L)^2*((1+2*y0+y0^3)*ipEval xNumL y0)+(xDen:L)^3*(1-3*y0+y0^2)):=by
      dsimp only[x0,qfPoly];field_simp[hdenL];ring
    exact (mul_eq_zero.mp (by rw[hsc];linear_combination hrem)).resolve_left (pow_ne_zero 3 hdenL)
  have hsurj:Function.Surjective (evAffPtAlg (F:=ℚ) x0 y0 hQ0):=fun w=>by
    obtain ⟨p,rfl⟩:=AdjoinRoot.mk_surjective w
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw[map_add];rcases ihp with ⟨a,ha⟩;rcases ihq with ⟨b,hb⟩;exact ⟨a+b,by rw[map_add,ha,hb]⟩
    | monomial n c =>
      rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
      exact ⟨algebraMap ℚ (QfAffRing ℚ) c*(affY ℚ)^n,by
        rw[map_mul,map_pow,AlgHom.commutes,evAffPtAlg_affY];rfl⟩
  let v:=mkFinPlaceOfSurjAlgHom (evAffPtAlg (F:=ℚ) x0 y0 hQ0) hsurj
  have hdeg:placeDeg v=(ipToPoly ℚ pL).natDegree:=by
    rw[placeDeg_mkFinPlaceOfSurjAlgHom];let hpb:=AdjoinRoot.powerBasis hirr.ne_zero;rw[hpb.finrank,AdjoinRoot.powerBasis_dim]
  have hcomp:∀ p:Polynomial ℚ,evAffPtAlg (F:=ℚ) x0 y0 hQ0 (algebraMap (Polynomial ℚ) (QfAffRing ℚ) p) =
      Polynomial.eval₂ (algebraMap ℚ L) y0 p:=fun p=>by
    induction p using Polynomial.induction_on' with
    | add a b iha ihb=>rw[map_add,map_add,Polynomial.eval₂_add,iha,ihb]
    | monomial n c =>
      rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X]
      have hC1:evAffPtAlg (F:=ℚ) x0 y0 hQ0 (algebraMap (Polynomial ℚ) (QfAffRing ℚ) (Polynomial.C c)) =
          algebraMap ℚ L c:=AlgHom.commutes (evAffPtAlg (F:=ℚ) x0 y0 hQ0) c
      have hX1:evAffPtAlg (F:=ℚ) x0 y0 hQ0 (algebraMap (Polynomial ℚ) (QfAffRing ℚ) Polynomial.X)=y0 :=
        evAffPtAlg_affY x0 y0 hQ0
      rw[hC1,hX1]
  have hrel:Ideal.relNorm (Polynomial ℚ) (affIdealOf (Finsupp.single v 1))=Ideal.span {ipToPoly ℚ pL}:=by
    rcases (⟨_,rfl,rfl⟩:∃ w:IsDedekindDomain.HeightOneSpectrum (QfAffRing ℚ),v=Place.fin w/\w.asIdeal=RingHom.ker (evAffPtAlg (F:=ℚ) x0 y0 hQ0).toRingHom) with ⟨w,hw_eq,hker_w⟩
    have hunder:Ideal.under (Polynomial ℚ) w.asIdeal=Ideal.span {ipToPoly ℚ pL}:=by
      have hsub:Ideal.span {ipToPoly ℚ pL}<= Ideal.under (Polynomial ℚ) w.asIdeal:=by
        rw[Ideal.span_singleton_le_iff_mem,Ideal.mem_under,hker_w,RingHom.mem_ker]
        show evAffPtAlg (F:=ℚ) x0 y0 hQ0 (algebraMap (Polynomial ℚ) (QfAffRing ℚ) (ipToPoly ℚ pL))=0
        rw[hcomp];exact AdjoinRoot.eval₂_root (ipToPoly ℚ pL)
      exact ((PrincipalIdealRing.isMaximal_of_irreducible hirr).eq_of_le (Ideal.IsPrime.ne_top inferInstance) hsub).symm
    rw[hw_eq,affIdealOf_single_fin];have hmax:w.asIdeal.IsMaximal:=Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
    have hp_max:(Ideal.under (Polynomial ℚ) w.asIdeal).IsMaximal:=by
      rw[hunder];exact PrincipalIdealRing.isMaximal_of_irreducible hirr
    have:w.asIdeal.LiesOver (Ideal.under (Polynomial ℚ) w.asIdeal):=⟨rfl⟩;rw[Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (Ideal.under (Polynomial ℚ) w.asIdeal),hunder]
    have hdeg_rel:(Module.finrank ℚ (Polynomial ℚ ⧸ Ideal.relNorm (Polynomial ℚ) w.asIdeal):ℤ) =
        ((ipToPoly ℚ pL).natDegree:ℤ):=by
      rw[←degDiv_idealDiv_eq_finrank_relNorm w.ne_bot,idealDiv_prime w,degDiv_single,←hw_eq,hdeg];ring
    rw[Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (Ideal.under (Polynomial ℚ) w.asIdeal),hunder,Ideal.span_singleton_pow] at hdeg_rel
    have hfin_pow:Module.finrank ℚ (Polynomial ℚ ⧸ Ideal.span {(ipToPoly ℚ pL)^w.asIdeal.inertiaDeg (Polynomial ℚ)}) =
        w.asIdeal.inertiaDeg (Polynomial ℚ)*(ipToPoly ℚ pL).natDegree:=by
      let pb:=AdjoinRoot.powerBasis (pow_ne_zero (w.asIdeal.inertiaDeg (Polynomial ℚ)) hirr.ne_zero);change Module.finrank ℚ (AdjoinRoot ((ipToPoly ℚ pL)^w.asIdeal.inertiaDeg (Polynomial ℚ)))=_;rw[pb.finrank,AdjoinRoot.powerBasis_dim,Polynomial.natDegree_pow]
    have hf1:w.asIdeal.inertiaDeg (Polynomial ℚ)=1 :=
      Nat.eq_of_mul_eq_mul_right hirr.natDegree_pos (by omega)
    rw[hf1,pow_one]
  refine ⟨v,hdeg,hrel,fun {d} F hF u haff hrem=>?_⟩
  have hmem:v∈(divHom d F hF).support:=by
    refine mem_support_divHom_mkFinPlace hQ0 hsurj hF ?_;rw[←evAffPtAlg_toAffFunc x0 y0 hQ0 d F,haff]
    have hev_poly:∀ cs:List ℤ,evAffPtAlg (F:=ℚ) x0 y0 hQ0 (algebraMap (Polynomial ℚ) (QfAffRing ℚ) (ipToPoly ℚ cs))=ipEval cs y0:=fun cs=>by
      rw[hcomp];have hmap:ipToPoly ℚ cs=(ipToPoly ℤ cs).map (algebraMap ℤ ℚ):=(ipToPoly_map' (R:=ℚ) cs).symm;rw[hmap,Polynomial.eval₂_map,ipEval_eq_eval₂',Subsingleton.elim ((algebraMap ℚ L).comp (algebraMap ℤ ℚ)) (Int.castRingHom L)]
    simp only[q3LToAff,map_add,map_mul,map_pow,hev_poly,evAffPtAlg_affX];have h0:=ipEval_eq_zero_of_pseudoRem hp0 hlcL hrem;simp only[q3LEvalXNum,ipEval_trimR,ipEval_addR,ipEval_scaleR,ipEval_mulR] at h0
    push_cast at h0
    have hsc:(xDen:L)^2*(ipEval u.1 y0+ipEval u.2.1 y0*x0+ipEval u.2.2 y0*x0^2) =
        (xDen:L)*(xDen:L)*ipEval u.1 y0+(xDen:L)*(ipEval u.2.1 y0*ipEval xNumL y0)+ipEval u.2.2 y0*(ipEval xNumL y0*ipEval xNumL y0):=by
      dsimp only[x0];field_simp[hdenL]
    exact (mul_eq_zero.mp (by rw[hsc];linear_combination h0)).resolve_left (pow_ne_zero 2 hdenL)
  intro s;by_cases hs:s=v
  · subst hs;rw[Finsupp.single_eq_same]
    have h1:=divHom_nonneg d F hF v;simp only[Finsupp.zero_apply] at h1;have h2:=Finsupp.mem_support_iff.mp hmem;omega
  · rw[Finsupp.single_eq_of_ne hs];exact divHom_nonneg d F hF s
noncomputable def bw2Data:RatPlaceData d4BW2L xBW2Num xBW2Den bw2Q_irred.1 :=
  mkRatPlace d4BW2L xBW2Num xBW2Den bw2Q_irred.1 (by decide) (by decide) (by decide +kernel)
noncomputable def bw3Data:RatPlaceData d4BW3L xBW3Num xBW3Den bw3Q_irred.1 :=
  mkRatPlace d4BW3L xBW3Num xBW3Den bw3Q_irred.1 (by decide) (by decide) (by decide +kernel)
noncomputable def s7Data:RatPlaceData s7L xS7Num xS7Den s7Q_irred.1 :=
  mkRatPlace s7L xS7Num xS7Den s7Q_irred.1 (by decide) (by decide) (by decide +kernel)
noncomputable def s6Data:RatPlaceData s6L xS6Num xS6Den s6Q_irred.1 :=
  mkRatPlace s6L xS6Num xS6Den s6Q_irred.1 (by decide) (by decide) (by decide +kernel)
noncomputable def s2Data:RatPlaceData s2L xS2Num xS2Den s2Q_irred.1 :=
  mkRatPlace s2L xS2Num xS2Den s2Q_irred.1 (by decide) (by decide) (by decide +kernel)
noncomputable def V_BW2:Place ℚ:=bw2Data.place
noncomputable def V_BW3:Place ℚ:=bw3Data.place
noncomputable def V_S7:Place ℚ:=s7Data.place
noncomputable def V_S6:Place ℚ:=s6Data.place
noncomputable def V_S2:Place ℚ:=s2Data.place
lemma placeDeg_V_BW2:placeDeg V_BW2=4:=bw2Data.deg_eq.trans bw2Q_irred.2
lemma placeDeg_V_BW3:placeDeg V_BW3=4:=bw3Data.deg_eq.trans bw3Q_irred.2
lemma placeDeg_V_S7:placeDeg V_S7=7:=s7Data.deg_eq.trans s7Q_irred.2
lemma placeDeg_V_S6:placeDeg V_S6=6:=s6Data.deg_eq.trans s6Q_irred.2
lemma placeDeg_V_S2:placeDeg V_S2=2:=s2Data.deg_eq.trans s2Q_irred.2
section ResTop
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
lemma ordAt_inf_affYK_gen (F:Type*) [Field F] [Fact ((13:F)≠0)] (p:InfPlace) :
    ordAt (Place.inf p) (Units.mk0 (affYK F) (affYK_ne_zero F))=-1:=by
  change (infEmb F p (affYK F)).order=-1;rw[show affYK F=algebraMap (QfAffRing F) (QFF F) (affY F) from rfl,infEmb_affY,laurentTInv,HahnSeries.order_single (a:=(-1:ℤ)) (r:=(1:F)) one_ne_zero]
lemma ordAt_inf_affXK_gen (F:Type*) [Field F] [Fact ((13:F)≠0)] (p:InfPlace) :
    ordAt (Place.inf p) (Units.mk0 (affXK F) (affXK_ne_zero F)) =
      match p with | .P0=>-2 | .P1=>1 | .P2=>-1:=by
  change (infEmb F p (affXK F)).order=_;rw[show affXK F=algebraMap (QfAffRing F) (QFF F) (affX F) from rfl,infEmb_affX]
  cases p
  · exact infAlpha_order_P0 F
  · exact infAlpha_order_P1 F
  · exact infAlpha_order_P2 F
def p0Z7L:List ℤ:=[0,0,1,-1,3,-8,23]
def qfP0Poly (zL:List ℤ):List ℤ :=
  let z2:=ipMulR zL zL;let z3:=ipMulR z2 zL;let z4:=ipMulR z2 z2
  ipAddR (ipAddR (ipAddR zL [0,0,-1]) (ipAddR (ipScaleR (-3) z2) [0,0,0,1]))
    (ipAddR (ipAddR (ipScaleR 2 (ipMulR [0,1] z2)) z3)
      (ipAddR (ipMulR [0,0,1] z2) (ipAddR (ipScaleR (-3) (ipMulR [0,1] z3)) z4)))
lemma ipEval_qfP0Poly {R:Type*} [CommRing R] (zL:List ℤ) (t:R) :
    qfPoly 1 t (ipEval zL t)=ipEval (qfP0Poly zL) t:=by
  simp only[qfP0Poly,ipEval_addR,ipEval_scaleR,ipEval_mulR,ipEval,qfPoly];ring
def ipAddTrunc (n:ℕ) (a b:List ℤ):List ℤ:=(ipAddR a b).take n
def ipPowTrunc (n:ℕ) (a:List ℤ):ℕ->List ℤ
  | 0=>[1] | k+1=>ipMulTrunc n a (ipPowTrunc n a k)
def ipTermTrunc (n:ℕ) (c:ℤ) (xL yL zL:List ℤ) (a b d:ℕ):List ℤ :=
  (ipScaleR c (ipMulTrunc n (ipMulTrunc n (ipPowTrunc n xL a) (ipPowTrunc n yL b)) (ipPowTrunc n zL d))).take n
section OrdTrunc
variable {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
lemma hasOrdGe_ipEval_zero {v:Place F} {t:QFF F} (ht:HOrd v t 1) (p:List ℤ) :
    HOrd v (ipEval p t) 0:=by
  induction p with
  | nil=>rw[ipEval];exact HasOrdGe.zero v 0
  | cons c cs ih=>rw[ipEval];exact (HasOrdGe.intCast v c).add ((ht.mono (by omega)).mul_zero_right ih)
lemma hasOrdGe_of_ipEval_take {v:Place F} {t:QFF F} (ht:HOrd v t 1) (n:ℕ) (p:List ℤ) :
    HOrd v (ipEval p t-ipEval (p.take n) t) n:=by
  rw[ipEval_split_take n p t,add_sub_cancel_left];exact (by simpa using ht.pow n:HOrd v (t^n) n).mul_zero_right (hasOrdGe_ipEval_zero ht _)
lemma hasOrdGe_addTrunc {v:Place F} {t:QFF F} (ht:HOrd v t 1) {n:ℕ}
    {A B:QFF F} {p q:List ℤ}
    (hA:HOrd v (A-ipEval p t) n) (hB:HOrd v (B-ipEval q t) n) :
    HOrd v (A+B-ipEval (ipAddTrunc n p q) t) n:=by
  have htr:=hasOrdGe_of_ipEval_take ht n (ipAddR p q);rw[ipEval_addR] at htr;rw[show A+B-ipEval (ipAddTrunc n p q) t=(A-ipEval p t)+(B-ipEval q t)+(ipEval p t+ipEval q t-ipEval ((ipAddR p q).take n) t) by dsimp only[ipAddTrunc];ring]
  exact (hA.add hB).add htr
lemma hasOrdGe_mulTrunc {v:Place F} {t:QFF F} (ht:HOrd v t 1) {n:ℕ}
    {A B:QFF F} {p q:List ℤ}
    (hA0:HOrd v A 0) (hA:HOrd v (A-ipEval p t) n) (hB:HOrd v (B-ipEval q t) n) :
    HOrd v (A*B-ipEval (ipMulTrunc n p q) t) n:=by
  have htr:=hasOrdGe_of_ipEval_take ht n (ipMulR p q);rw[ipEval_mulR] at htr;rw[show A*B-ipEval (ipMulTrunc n p q) t=A*(B-ipEval q t)+(A-ipEval p t)*ipEval q t+(ipEval p t*ipEval q t-ipEval ((ipMulR p q).take n) t) by dsimp only[ipMulTrunc];ring]
  exact ((hA0.mul_zero_left hB).add (hA.mul_zero_right (hasOrdGe_ipEval_zero ht q))).add htr
lemma hasOrdGe_powTrunc {v:Place F} {t:QFF F} (ht:HOrd v t 1) {n:ℕ}
    {A:QFF F} {p:List ℤ} (hA0:HOrd v A 0) (hA:HOrd v (A-ipEval p t) n) :
    ∀ k:ℕ,HOrd v (A^k-ipEval (ipPowTrunc n p k) t) n
  | 0=>by simp[ipPowTrunc,ipEval];exact HasOrdGe.zero v n
  | k+1=>by rw[pow_succ',ipPowTrunc];exact hasOrdGe_mulTrunc ht hA0 hA (hasOrdGe_powTrunc ht hA0 hA k)
lemma hasOrdGe_termTrunc {v:Place F} {t:QFF F} (ht:HOrd v t 1) {n:ℕ} (c:ℤ)
    {X Y Z:QFF F} {xL yL zL:List ℤ}
    (hX0:HOrd v X 0) (hY0:HOrd v Y 0) (hZ0:HOrd v Z 0)
    (hX:HOrd v (X-ipEval xL t) n) (hY:HOrd v (Y-ipEval yL t) n) (hZ:HOrd v (Z-ipEval zL t) n)
    (a b d:ℕ) :
    HOrd v ((c:QFF F)*X^a*Y^b*Z^d-ipEval (ipTermTrunc n c xL yL zL a b d) t) n:=by
  have hXa:HOrd v (X^a) 0:=by simpa using hX0.pow a
  have hYb:HOrd v (Y^b) 0:=by simpa using hY0.pow b
  have hXY:=hasOrdGe_mulTrunc ht hXa (hasOrdGe_powTrunc ht hX0 hX a) (hasOrdGe_powTrunc ht hY0 hY b);have hXYZ:=hasOrdGe_mulTrunc ht (hXa.mul_zero_right hYb) hXY (hasOrdGe_powTrunc ht hZ0 hZ d);set P:=ipMulTrunc n (ipMulTrunc n (ipPowTrunc n xL a) (ipPowTrunc n yL b)) (ipPowTrunc n zL d);have htr:=hasOrdGe_of_ipEval_take ht n (ipScaleR c P);rw[ipEval_scaleR] at htr
  rw[show (c:QFF F)*X^a*Y^b*Z^d-ipEval (ipTermTrunc n c xL yL zL a b d) t =
    (c:QFF F)*(X^a*Y^b*Z^d-ipEval P t)+((c:QFF F)*ipEval P t-ipEval ((ipScaleR c P).take n) t) by
    dsimp only[ipTermTrunc,P];ring]
  exact ((HasOrdGe.intCast v c).mul_zero_left hXYZ).add htr
lemma hasOrdGe_ipEval_of_take_zero {v:Place F} {t:QFF F} (ht:HOrd v t 1)
    (k:ℕ) (p:List ℤ) (h:p.take k=List.replicate k 0):HOrd v (ipEval p t) k:=by
  rw[ipEval_take_zero' k p t h];exact (by simpa using ht.pow k:HOrd v (t^k) k).mul_zero_right (hasOrdGe_ipEval_zero ht (p.drop k))
end OrdTrunc
lemma qfP0_take7:(qfP0Poly p0Z7L).take 7=List.replicate 7 0:=by decide +kernel
lemma qfPoly_1_factor {R:Type*} [CommRing R] (t z z0:R) (hQ:qfPoly 1 t z=0) :
    (z-z0)*(1+((-3+2*t+t^2)*(z+z0)+(1-3*t)*(z^2+z*z0+z0^2)+(z^3+z^2*z0+z*z0^2+z0^3)))=-qfPoly 1 t z0:=by
  unfold qfPoly at hQ ⊢;linear_combination hQ
lemma p0_z_approx (F:Type*) [Field F] [Fact ((13:F)≠0)] :
    let t:QFF F:=affYK F/affXK F;let z:QFF F:=1/affXK F
    HOrd (Place.inf .P0) t 1/\HOrd (Place.inf .P0) z 0/\HOrd (Place.inf .P0) (z-ipEval p0Z7L t) 7:=by
  set v:Place F:=Place.inf .P0;set t:=affYK F/affXK F;set z:=1/affXK F
  have ht1:HOrd v t 1:=fun h=>by
    have hu:Units.mk0 t h=Units.mk0 (affYK F) (affYK_ne_zero F)/Units.mk0 (affXK F) (affXK_ne_zero F):=Units.ext rfl;rw[hu,ordAt_div,ordAt_inf_affYK_gen F .P0,ordAt_inf_affXK_gen F .P0];norm_num
  have hz1:HOrd v z 1:=fun h=>by
    have hu:Units.mk0 z h=(Units.mk0 (affXK F) (affXK_ne_zero F))⁻¹:=Units.ext (one_div _);rw[hu,ordAt_inv,ordAt_inf_affXK_gen F .P0];norm_num
  have hz01:HOrd v (ipEval p0Z7L t) 1:=(hasOrdGe_ipEval_of_take_zero ht1 2 p0Z7L (by decide)).mono (by omega)
  have hqf_z0:HOrd v (qfPoly 1 t (ipEval p0Z7L t)) 7:=by
    rw[ipEval_qfP0Poly];exact hasOrdGe_ipEval_of_take_zero ht1 7 (qfP0Poly p0Z7L) qfP0_take7
  refine ⟨ht1,hz1.mono (by omega),?_⟩
  generalize ipEval p0Z7L t=z0 at hz01 hqf_z0 ⊢
  set r:=(-3+2*t+t^2)*(z+z0)+(1-3*t)*(z^2+z*z0+z0^2)+(z^3+z^2*z0+z*z0^2+z0^3);have ht0:=ht1.mono (by omega:(0:ℤ)<= 1);have hz00:=hz01.mono (by omega:(0:ℤ)<= 1)
  have hc3m:HOrd v (-3:QFF F) 0:=by simpa using HasOrdGe.intCast v (-3)
  have hc2:HOrd v (2:QFF F) 0:=by simpa using HasOrdGe.intCast v 2
  have hc3:HOrd v (3:QFF F) 0:=by simpa using HasOrdGe.intCast v 3
  have hzz2:HOrd v (z^2+z*z0+z0^2) 1 :=
    (((hz1.pow 2).mono (by omega)).add (hz1.mul_zero_right hz00)).add ((hz01.pow 2).mono (by omega))
  have hzz3:HOrd v (z^3+z^2*z0+z*z0^2+z0^3) 1 :=
    ((((hz1.pow 3).mono (by omega)).add (((hz1.pow 2).mono (by omega)).mul_zero_right hz00)).add
      (hz1.mul_zero_right (by simpa using hz00.pow 2))).add ((hz01.pow 3).mono (by omega))
  have hr1:HOrd v r 1 :=
    ((((hc3m.add (hc2.mul_zero_left ht0)).add (by simpa using ht0.pow 2)).mul_zero_left (hz1.add hz01)).add
      (((HasOrdGe.one v).sub (hc3.mul_zero_left ht0)).mul_zero_left hzz2)).add hzz3
  obtain ⟨_,hU_ord⟩:=ordAt_eq_zero_of_const_add_pos (c:=(1:F)) one_ne_zero hr1
  have hmul:HOrd v ((z-z0)*(algebraMap F (QFF F) 1+r)) 7:=by
    rw[map_one,qfPoly_1_factor t z z0 (qfPoly_chartX F)];exact hqf_z0.neg
  exact hmul.of_mul_unit hU_ord
lemma divHom_P0_of_approx {F:Type*} [Field F] [Fact ((13:F)≠0)]
    {d:ℕ} {f:V d ℤ} (hf:mV F f≠0) {L:List ℤ}
    (hdiff7:HOrd (Place.inf .P0) (evalV d (mV (QFF F) f) 1 (affYK F/affXK F) (1/affXK F)-ipEval L (affYK F/affXK F)) 7)
    {k:ℕ} (hk:k<= 6) (hzero:∀ j< k,(L.getD j 0:F)=0) :
    (k:ℤ)<= divHom d (mV F f) hf (Place.inf .P0)/\(((L.getD k 0:ℤ):F)≠0->divHom d (mV F f) hf (Place.inf .P0)=(k:ℤ)):=by
  set v:Place F:=Place.inf .P0;set t:=affYK F/affXK F;set z:=1/affXK F;have ht_ne:t≠0:=div_ne_zero (affYK_ne_zero F) (affXK_ne_zero F)
  have ht_ord:ordAt v (Units.mk0 t ht_ne)=1:=by
    have hu:Units.mk0 t ht_ne=Units.mk0 (affYK F) (affYK_ne_zero F)/Units.mk0 (affXK F) (affXK_ne_zero F):=Units.ext rfl;rw[hu,ordAt_div,ordAt_inf_affYK_gen F .P0,ordAt_inf_affXK_gen F .P0];norm_num
  have ht1:HOrd v t 1:=fun h=>by rw[show Units.mk0 t h=Units.mk0 t ht_ne from Units.ext rfl,ht_ord]
  have hzeroK:∀ j< k,((L.getD j 0:ℤ):QFF F)=0:=fun j hj=>by
    simpa using congrArg (algebraMap F (QFF F)) (hzero j hj)
  have hmap_eq:mapV d (algebraMap F (QFF F)) (mV F f)=mV (QFF F) f:=by ext m;simp[mapV]
  have hLf_k:HOrd v (ipEval L t) k:=by
    rw[ipEval_drop_of_mod_zero k L t hzeroK];exact (by simpa using ht1.pow k:HOrd v (t^k) k).mul_zero_right (hasOrdGe_ipEval_zero ht1 _)
  have hfull_k:HOrd v (evalV d (mapV d (algebraMap F (QFF F)) (mV F f)) 1 t z) k:=by
    rw[hmap_eq];have:=(hdiff7.mono (by omega:(k:ℤ)<= 7)).add hLf_k;rwa[sub_add_cancel] at this
  have hge:=divHom_ge_of_chartX hf (by rw[H_Z_apply_P0,ordAt_inf_affXK_gen F .P0]) hfull_k
  refine ⟨hge,fun hck=>?_⟩
  have hckK:((L.getD k 0:ℤ):QFF F)≠0:=fun h0=>hck ((algebraMap F (QFF F)).injective (by simpa using h0))
  have hdrop_eq:ipEval (L.drop k) t=((L.getD k 0:ℤ):QFF F)+t*ipEval (L.drop (k+1)) t:=by
    have hlt:k< L.length:=by by_contra hge';push Not at hge';rw[List.getD_eq_default _ _ hge',Int.cast_zero] at hckK;exact hckK rfl
    rw[List.drop_eq_getElem_cons hlt,ipEval,List.getD_eq_getElem _ _ hlt]
  set E:=evalV d (mV (QFF F) f) 1 t z
  have hscale:toFuncField d (mV F f)=(affXK F)^d*E:=by
    rw[toFuncField_eq_evalV,hmap_eq,←evalV_homog_ring d _ (affXK F) 1 t z,mul_one,mul_div_cancel₀ _ (affXK_ne_zero F),mul_one_div_cancel (affXK_ne_zero F)]
  have hE_ne:E≠0:=fun h0=>(toFuncFieldUnit d _ hf).ne_zero (by change toFuncField d _=0;rw[hscale,h0,mul_zero])
  have hdiv_eq_ord:divHom d (mV F f) hf v=ordAt v (Units.mk0 E hE_ne):=by
    have hu:toFuncFieldUnit d _ hf=(Units.mk0 (affXK F) (affXK_ne_zero F))^d*Units.mk0 E hE_ne:=Units.ext hscale;rw[divHom,Finsupp.add_apply,divFuncRaw_apply,Finsupp.smul_apply,nsmul_eq_mul,hu,ordAt_mul,ordAt_pow,ordAt_inf_affXK_gen F .P0,H_Z_apply_P0];ring
  rw[hdiv_eq_ord];apply le_antisymm _ (by rwa[←hdiv_eq_ord]);by_contra hgt;push Not at hgt
  have hck_eq:((L.getD k 0:ℤ):QFF F)*t^k=E-(E-ipEval L t)-t^(k+1)*ipEval (L.drop (k+1)) t:=by
    rw[ipEval_drop_of_mod_zero k L t hzeroK,hdrop_eq,pow_succ'];ring
  have hlhs_ne:((L.getD k 0:ℤ):QFF F)*t^k≠0:=mul_ne_zero hckK (pow_ne_zero k ht_ne)
  have hord_lhs:ordAt v (Units.mk0 _ hlhs_ne)=(k:ℤ):=by
    have hc_ne:algebraMap F (QFF F) ((L.getD k 0:ℤ):F)≠0:=by simpa using hckK
    have hu:Units.mk0 _ hlhs_ne=Units.mk0 _ hc_ne*(Units.mk0 t ht_ne)^k:=Units.ext (by simp)
    rw[hu,ordAt_mul,ordAt_pow,ht_ord,ordAt_const v hck,zero_add,mul_one]
  have hr1:HOrd v E (k+1):=fun h=>by rw[show Units.mk0 E h=Units.mk0 E hE_ne from Units.ext rfl];omega
  have hr3:HOrd v (t^(k+1)*ipEval (L.drop (k+1)) t) (k+1) :=
    (by simpa using ht1.pow (k+1):HOrd v (t^(k+1)) (k+1)).mul_zero_right (hasOrdGe_ipEval_zero ht1 _)
  have hge1:((k+1:ℤ))<= ordAt v (Units.mk0 _ hlhs_ne):=by
    have hsum:=(hr1.sub (hdiff7.mono (by omega))).sub hr3;rw[←hck_eq] at hsum;exact hsum hlhs_ne
  omega
end ResTop
end Stage4
end BdmtvSplitCartan13

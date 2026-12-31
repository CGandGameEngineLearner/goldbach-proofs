import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeCorresp
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.WeilPairing
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelJacobi
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayLocalGood
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis

-- SPDX-License-Identifier: Apache-2.0

universe u v

namespace BdmtvSplitCartan13
namespace Stage4
open scoped Polynomial Classical
open Stage2
private abbrev QFF:=QfFuncField
private instance fact13_of_charZero (F:Type*) [Field F] [CharZero F]:Fact ((13:F)≠0) :=
  ⟨by norm_num⟩
lemma mapDiv_injective {F L:Type*} [Field F] [Field L]
    [Fact ((13:F)≠0)] [Fact ((13:L)≠0)] (φ:F →+* L) :
    Function.Injective (mapDiv φ):=by
  intro D1 D2 h;suffices h0:D1-D2=0 from sub_eq_zero.mp h0;set D:=D1-D2;have hmap0:mapDiv φ D=0:=by simp[D,map_sub,h]
  have hdisj:=disjoint_mapDiv_eff φ (divPosPart_nonneg D) (divNegPart_nonneg D) (by
    rw[Finset.disjoint_left];intro v h1 h2;have hv1:=Finsupp.mem_support_iff.mp h1;have hv2:=Finsupp.mem_support_iff.mp h2;simp only[divPosPart,divNegPart,Finsupp.mapRange_apply] at hv1 hv2;omega)
  have hsub:mapDiv φ (divPosPart D)=mapDiv φ (divNegPart D) :=
    sub_eq_zero.mp (by rw[←map_sub,divPosPart_sub_divNegPart,hmap0])
  have hp0:mapDiv φ (divPosPart D)=0:=by
    ext v;by_contra hv;exact Finset.disjoint_left.mp hdisj
      (Finsupp.mem_support_iff.mpr hv) (hsub▸Finsupp.mem_support_iff.mpr hv)
  have hdp:divPosPart D=0 :=
    (eq_of_le_of_degDiv_eq (divPosPart_nonneg D) (by rw[map_zero,←degDiv_mapDiv φ,hp0,map_zero])).symm
  have hdn:divNegPart D=0 :=
    (eq_of_le_of_degDiv_eq (divNegPart_nonneg D) (by rw[map_zero,←degDiv_mapDiv φ,←hsub,hp0,map_zero])).symm
  rw[←divPosPart_sub_divNegPart D,hdp,hdn,sub_zero]
lemma finsupp_sum_apply {α β ι:Type*} [AddCommMonoid β] (s:Finset ι) (f:ι->α →₀ β) (a:α) :
    (∑ i∈s,f i) a=∑ i∈s,f i a:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi _=>simp[Finset.sum_insert hi]
lemma mapDiv_inf {F L:Type*} [Field F] [Field L]
    [Fact ((13:F)≠0)] [Fact ((13:L)≠0)] (φ:F →+* L)
    {E1 E2:Stage2.Div F} (_hE1:0<= E1) (_hE2:0<= E2) :
    mapDiv φ (E1 ⊓ E2)=mapDiv φ E1 ⊓ mapDiv φ E2:=by
  let M:=E1 ⊓ E2;let A:=E1-M;let B:=E2-M;have hA_nn:0<= A:=sub_nonneg.mpr inf_le_left;have hB_nn:0<= B:=sub_nonneg.mpr inf_le_right;have hdisjL:=disjoint_mapDiv_eff φ hA_nn hB_nn (by
    rw[Finset.disjoint_left];intro v hA hB;have ha:E1 v-min (E1 v) (E2 v)≠0:=Finsupp.mem_support_iff.mp hA;have hb:E2 v-min (E1 v) (E2 v)≠0:=Finsupp.mem_support_iff.mp hB;rcases le_total (E1 v) (E2 v) with hle | hle
    · rw[min_eq_left hle,sub_self] at ha;exact ha rfl
    · rw[min_eq_right hle,sub_self] at hb;exact hb rfl)
  have hE1_eq:mapDiv φ E1=mapDiv φ M+mapDiv φ A:=by rw[←map_add,add_sub_cancel]
  have hE2_eq:mapDiv φ E2=mapDiv φ M+mapDiv φ B:=by rw[←map_add,add_sub_cancel]
  ext v;rw[Finsupp.inf_apply,hE1_eq,hE2_eq,Finsupp.add_apply,Finsupp.add_apply];have h0:mapDiv φ A v=0\/mapDiv φ B v=0:=by
    by_contra hnot;push Not at hnot
    exact Finset.disjoint_left.mp hdisjL (Finsupp.mem_support_iff.mpr hnot.1) (Finsupp.mem_support_iff.mpr hnot.2)
  have hAnn:0<= mapDiv φ A v:=mapDiv_nonneg φ hA_nn v;have hBnn:0<= mapDiv φ B v:=mapDiv_nonneg φ hB_nn v;rcases h0 with h | h
  · rw[h,add_zero,min_eq_left (by omega)]
  · rw[h,add_zero,min_eq_right (by omega)]
lemma finsupp_support_sum_sub {α β ι:Type*} [DecidableEq α] [DecidableEq ι] [AddCommMonoid β]
    (s:Finset ι) (f:ι->α →₀ β) :
    (∑ i∈s,f i).support⊆s.biUnion (fun i=>(f i).support):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert a s ha ih =>
    rw[Finset.sum_insert ha,Finset.biUnion_insert];exact Finset.Subset.trans Finsupp.support_add (Finset.union_subset_union_right ih)
theorem effDiv_eq_of_chow_eq_sub {k L:Type*} [Field k] [CharZero k] [Field L] [IsAlgClosed L]
    [Fact ((13:L)≠0)] (ι:k →+* L)
    {E1 E2:Stage2.Div L} (hE1:0<= E1) (hE2:0<= E2)
    (Lref:V 1 k) (hLref:mapV 1 ι Lref≠0)
    (hdisj1:Disjoint (divHom 1 (mapV 1 ι Lref) hLref).support E1.support)
    (hdisj2:Disjoint (divHom 1 (mapV 1 ι Lref) hLref).support E2.support)
    (hchow:∀ (a b c:k) (hl:linFormV1 (ι a) (ι b) (ι c)≠0),Disjoint (divHom 1 (linFormV1 (ι a) (ι b) (ι c)) hl).support E1.support->Disjoint (divHom 1 (linFormV1 (ι a) (ι b) (ι c)) hl).support E2.support->evalDiv (toFuncFieldUnit 1 (linFormV1 (ι a) (ι b) (ι c)) hl /
        toFuncFieldUnit 1 (mapV 1 ι Lref) hLref) E1 =
      evalDiv (toFuncFieldUnit 1 (linFormV1 (ι a) (ι b) (ι c)) hl /
        toFuncFieldUnit 1 (mapV 1 ι Lref) hLref) E2) :
    E1=E2:=by
  let S:Finset (Place L):=E1.support ∪ E2.support;have hS_Lref:∀ v∈S,divHom 1 (mapV 1 ι Lref) hLref v=0:=fun v hv =>
    Finsupp.notMem_support_iff.mp (by rcases Finset.mem_union.mp hv with h | h
                                      · exact Finset.disjoint_right.mp hdisj1 h
                                      · exact Finset.disjoint_right.mp hdisj2 h)
  have hex_coord:∀ v∈S,∃ x y z:L,∃ (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0),ptPlace (mkPt x y z hne hQ)=v/\evalV 1 (mapV 1 ι Lref) x y z=1:=by
    intro v hv;obtain ⟨P,hPv⟩:=Stage3.exists_ptPlace_of_isAlgClosed v
    induction P using Quotient.inductionOn with
    | h t =>
      have hLv_ne:evalV 1 (mapV 1 ι Lref) t.x t.y t.z≠0:=fun h0=>by
        have hpos:=(divHom_ptPlace_pos_iff 1 (mapV 1 ι Lref) hLref t.x t.y t.z t.hne t.hQ).mpr h0;have heq0:divHom 1 (mapV 1 ι Lref) hLref (ptPlace (mkPt t.x t.y t.z t.hne t.hQ))=0:=by
          change divHom 1 _ hLref (ptPlace ⟦t⟧)=0;rw[hPv];exact hS_Lref v hv
        omega
      let s:=(evalV 1 (mapV 1 ι Lref) t.x t.y t.z)⁻¹;have hs:=inv_ne_zero hLv_ne;have hne':s*t.x≠0\/s*t.y≠0\/s*t.z≠0:=by
        rcases t.hne with h | h | h
        · exact Or.inl (mul_ne_zero hs h)
        · exact Or.inr (Or.inl (mul_ne_zero hs h))
        · exact Or.inr (Or.inr (mul_ne_zero hs h))
      refine ⟨s*t.x,s*t.y,s*t.z,hne',by rw[qfPoly_homog,t.hQ,mul_zero],?_,?_⟩
      · exact (congrArg ptPlace (Quotient.sound ⟨s,hs,rfl,rfl,rfl⟩)).trans hPv
      · rw[evalV_homog_ring 1,pow_one,inv_mul_cancel₀ hLv_ne]
  let cx (v:Place L):L:=if h:v∈S then (hex_coord v h).choose else 0
  let cy (v:Place L):L:=if h:v∈S then (hex_coord v h).choose_spec.choose else 0
  let cz (v:Place L):L:=if h:v∈S then (hex_coord v h).choose_spec.choose_spec.choose else 0
  have hcoord:∀ v (hv:v∈S),∃ (hne:cx v≠0\/cy v≠0\/cz v≠0) (hQ:qfPoly (cx v) (cy v) (cz v)=0),ptPlace (mkPt (cx v) (cy v) (cz v) hne hQ)=v/\evalV 1 (mapV 1 ι Lref) (cx v) (cy v) (cz v)=1:=by
    intro v hv;simp only[cx,cy,cz,hv,↓reduceDIte];exact (hex_coord v hv).choose_spec.choose_spec.choose_spec
  have hex_notMem:∀ B:Finset L,∃ t:k,ι t∉B:=fun B=>by
    by_contra hall;push Not at hall
    exact (Set.infinite_range_of_injective ι.injective).not_finite
      (B.finite_toSet.subset (by rintro _ ⟨t,rfl⟩;exact hall t))
  let badPoly (p:Place L × Place L):Polynomial L :=
    Polynomial.C (cx p.1-cx p.2)+Polynomial.C (cy p.1-cy p.2)*Polynomial.X+Polynomial.C (cz p.1-cz p.2)*Polynomial.X^2
  obtain ⟨t0,ht0⟩:=hex_notMem ((S.product S).biUnion fun p =>
    if p.1=p.2 then ∅ else (badPoly p).roots.toFinset)
  let val (v:Place L):L:=cx v+ι t0*cy v+(ι t0)^2*cz v;have hval_inj:∀ u∈S,∀ v∈S,val u=val v->u=v:=by
    intro u hu v hv heq;by_contra huv;have hne_poly:badPoly (u,v)≠0:=fun h0=>by
      have hc:=fun n=>congrArg (fun P:Polynomial L=>P.coeff n) h0
      have h0':=hc 0;have h1':=hc 1;have h2':=hc 2;simp only[badPoly,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C,Polynomial.coeff_X,Polynomial.coeff_X_pow,Polynomial.coeff_zero] at h0' h1' h2';rcases hcoord u hu with ⟨_,_,hpu,_⟩;rcases hcoord v hv with ⟨_,_,hpv,_⟩
      exact huv (hpu.symm.trans ((congrArg ptPlace (Quotient.sound ⟨1,one_ne_zero,by simp[sub_eq_zero.mp (by simpa using h0')],by simp[sub_eq_zero.mp (by simpa using h1')],by simp[sub_eq_zero.mp (by simpa using h2')]⟩)).trans hpv))
    exact ht0 (Finset.mem_biUnion.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,by
      simp only[huv,↓reduceIte,Multiset.mem_toFinset];exact (Polynomial.mem_roots hne_poly).mpr (by
        rw[Polynomial.IsRoot.def];simp only[badPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow];dsimp only[val] at heq;linear_combination heq)⟩)
  let P1:Polynomial L:=∏ v∈S,(Polynomial.X-Polynomial.C (val v))^(E1 v).toNat;let P2:Polynomial L:=∏ v∈S,(Polynomial.X-Polynomial.C (val v))^(E2 v).toNat;let mx:ReducedMon 1:=⟨(1,0,0),⟨rfl,by omega⟩⟩
  let my:ReducedMon 1:=⟨(0,1,0),⟨rfl,by omega⟩⟩
  let mz:ReducedMon 1:=⟨(0,0,1),⟨rfl,by omega⟩⟩
  have hLref_eq:mapV 1 ι Lref=linFormV1 (ι (Lref mx)) (ι (Lref my)) (ι (Lref mz)):=by
    ext ⟨⟨a,b,c⟩,hd,_⟩;dsimp only at hd;have hc:(a=1/\b=0/\c=0)\/(a=0/\b=1/\c=0)\/(a=0/\b=0/\c=1):=by omega
    rcases hc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp[linFormV1,monToV,mapV,mx,my,mz,redMonCoeff]
  have hP_eq:P1=P2:=by
    by_cases hSn:S.Nonempty
    · refine sub_eq_zero.mp (by_contra fun hne0=>?_)
      obtain ⟨T,hT⟩:=hex_notMem ((S.image val) ∪ (P1-P2).roots.toFinset);have hT1:∀ v∈S,ι T≠val v:=fun v hv heq =>
        hT (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,hv,heq.symm⟩))
      let ak:k:=T*Lref mx-1;let bk:k:=T*Lref my-t0;let ck:k:=T*Lref mz-t0^2;have hlin_ev:∀ v∈S,evalV 1 (linFormV1 (ι ak) (ι bk) (ι ck)) (cx v) (cy v) (cz v)=ι T-val v:=by
        intro v hv;rcases hcoord v hv with ⟨_,hQ,_,hL1⟩
        rw[evalV_linFormV1 _ _ _ _ _ _ hQ];have hLr:ι (Lref mx)*cx v+ι (Lref my)*cy v+ι (Lref mz)*cz v=1:=by
          rw[←evalV_linFormV1 _ _ _ _ _ _ hQ,←hLref_eq];exact hL1
        simp only[ak,bk,ck,map_sub,map_mul,map_one,map_pow,val];linear_combination ι T*hLr
      have hlin_ne:linFormV1 (ι ak) (ι bk) (ι ck)≠0:=by
        rcases hSn with ⟨v,hv⟩;intro h0;have:=hlin_ev v hv;rw[h0,evalV_zero] at this
        exact hT1 v hv (sub_eq_zero.mp this.symm)
      have hdisj_lin:∀ {E:Stage2.Div L},E.support⊆S->Disjoint (divHom 1 (linFormV1 (ι ak) (ι bk) (ι ck)) hlin_ne).support E.support:=fun hsub=>by
        rw[Finset.disjoint_right];intro v hvE hmem;rcases hcoord v (hsub hvE) with ⟨hne,hQ,hp,_⟩
        have hpos:0< divHom 1 _ hlin_ne (ptPlace (mkPt (cx v) (cy v) (cz v) hne hQ)):=by
          rw[hp];exact lt_of_le_of_ne (divHom_nonneg 1 _ hlin_ne v) (Ne.symm (Finsupp.mem_support_iff.mp hmem))
        have hev0:=(divHom_ptPlace_pos_iff 1 _ hlin_ne _ _ _ hne hQ).mp hpos;rw[hlin_ev v (hsub hvE)] at hev0;exact hT1 v (hsub hvE) (sub_eq_zero.mp hev0)
      have hev_E:∀ {E:Stage2.Div L},0<= E->E.support⊆S->evalDiv (toFuncFieldUnit 1 (linFormV1 (ι ak) (ι bk) (ι ck)) hlin_ne /
            toFuncFieldUnit 1 (mapV 1 ι Lref) hLref) E=∏ v∈S,(ι T-val v)^(E v).toNat:=by
        intro E hEnn hsub;unfold evalDiv;rw[←Finset.prod_subset hsub (fun v _ hv=>by rw[Finsupp.notMem_support_iff.mp hv];simp)]
        refine Finset.prod_congr rfl fun v hvE=>?_
        rcases hcoord v (hsub hvE) with ⟨hne,hQ,hp,hL1⟩
        have hnr:normRes v (toFuncFieldUnit 1 (linFormV1 (ι ak) (ι bk) (ι ck)) hlin_ne /
            toFuncFieldUnit 1 (mapV 1 ι Lref) hLref).val=ι T-val v:=by
          conv_lhs=>rw[←hp]
          have h1:=normRes_ptPlace_divHomRatio (linFormV1 (ι ak) (ι bk) (ι ck)) (mapV 1 ι Lref) hne hQ
            (by rw[hL1];exact one_ne_zero)
          rwa[hlin_ev v (hsub hvE),hL1,div_one] at h1
        rw[hnr];conv_lhs=>rw[←Int.toNat_of_nonneg (hEnn v)];rw[zpow_natCast]
      have h1:=hchow ak bk ck hlin_ne (hdisj_lin Finset.subset_union_left) (hdisj_lin Finset.subset_union_right);rw[hev_E hE1 Finset.subset_union_left,hev_E hE2 Finset.subset_union_right] at h1;exact hT (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne0).mpr (by
        rw[Polynomial.IsRoot.def,Polynomial.eval_sub,sub_eq_zero];simpa only[P1,P2,Polynomial.eval_prod,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] using h1))))
    · rw[Finset.not_nonempty_iff_eq_empty] at hSn;simp[P1,P2,hSn]
  ext v
  by_cases hvS:v∈S
  · have hcount:∀ E:Stage2.Div L,Multiset.count (val v) (∏ u∈S,(Polynomial.X-Polynomial.C (val u))^(E u).toNat).roots=(E v).toNat:=by
      intro E;rw[Polynomial.roots_prod _ S (Finset.prod_ne_zero_iff.mpr fun u _=>pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
      simp only[Polynomial.roots_pow,Polynomial.roots_X_sub_C,Multiset.count_bind];change ∑ u∈S,Multiset.count (val v) ((E u).toNat•{val u})=(E v).toNat;rw[Finset.sum_eq_single v]
      · simp
      · intro u hu huv;simp[show val v≠val u from fun h=>huv (hval_inj u hu v hvS h.symm)]
      · intro hnot;exact absurd hvS hnot
    have htoNat:(E1 v).toNat=(E2 v).toNat:=by
      rw[←hcount E1,←hcount E2];exact congrArg (fun P=>Multiset.count (val v) P.roots) hP_eq
    have h1:=hE1 v;have h2:=hE2 v;simp only[Finsupp.zero_apply] at h1 h2;omega
  · rw[Finsupp.notMem_support_iff.mp fun h=>hvS (Finset.mem_union_left _ h),Finsupp.notMem_support_iff.mp fun h=>hvS (Finset.mem_union_right _ h)]
theorem coprime_of_mod_p_bezout (p:ℕ) [Fact p.Prime] (f g:Polynomial ℤ) (hf_ne:f≠0)
    (hdeg:(f.map (Int.castRingHom (ZMod p))).natDegree=f.natDegree)
    (u v:Polynomial (ZMod p))
    (hbez:u*f.map (Int.castRingHom (ZMod p))+v*g.map (Int.castRingHom (ZMod p))=1)
    {F:Type*} [Field F] [CharZero F] (y:F) :
    Polynomial.eval₂ (Int.castRingHom F) y f≠0\/Polynomial.eval₂ (Int.castRingHom F) y g≠0:=by
  by_contra h;push Not at h
  let fQ:=f.map (Int.castRingHom ℚ);let gQ:=g.map (Int.castRingHom ℚ);let dQ:=EuclideanDomain.gcd fQ gQ;have hd_root:Polynomial.eval₂ (Rat.castHom F) y dQ=0:=by
    dsimp only[dQ];rw[EuclideanDomain.gcd_eq_gcd_ab fQ gQ,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_mul];have hcomp:(Rat.castHom F).comp (Int.castRingHom ℚ)=Int.castRingHom F:=by ext;simp
    have hf:Polynomial.eval₂ (Rat.castHom F) y fQ=0:=by simpa[fQ,Polynomial.eval₂_map,hcomp] using h.1
    have hg:Polynomial.eval₂ (Rat.castHom F) y gQ=0:=by simpa[gQ,Polynomial.eval₂_map,hcomp] using h.2
    rw[hf,hg,zero_mul,zero_mul,add_zero]
  have hd_ne:dQ≠0:=fun h0=>by
    have hdvd:dQ ∣ fQ:=EuclideanDomain.gcd_dvd_left fQ gQ;rw[h0,zero_dvd_iff] at hdvd;exact hf_ne (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa[fQ] using hdvd))
  have hd_deg:1<= dQ.natDegree:=by
    by_contra hlt;have h0:dQ.natDegree=0:=by omega
    rw[Polynomial.eq_C_of_natDegree_eq_zero h0] at hd_root hd_ne;simp only[Polynomial.eval₂_C] at hd_root;exact hd_ne (by rw[(Rat.castHom F).injective (hd_root.trans (map_zero _).symm),map_zero])
  let dZ:Polynomial ℤ:=IsLocalization.integerNormalization (nonZeroDivisors ℤ) dQ;obtain ⟨c,hc0,hc⟩:=IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) dQ;rw[Algebra.smul_def,Polynomial.algebraMap_apply] at hc;have hc_ne:(c:ℚ)≠0:=Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hc0);have hdZ_ne:dZ≠0:=fun h0=>hd_ne (by
    rw[show dZ.map (algebraMap ℤ ℚ)=0 by rw[h0,Polynomial.map_zero]] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (Polynomial.C_ne_zero.mpr hc_ne))
  let D:Polynomial ℤ:=dZ.primPart;have hD_prim:D.IsPrimitive:=dZ.isPrimitive_primPart;have hcont_ne:(dZ.content:ℚ)≠0:=Int.cast_ne_zero.mpr (mt Polynomial.content_eq_zero_iff.mp hdZ_ne);have hD_map:Polynomial.C (dZ.content:ℚ)*D.map (Int.castRingHom ℚ)=Polynomial.C (c:ℚ)*dQ:=by
    have h1:=congrArg (Polynomial.map (Int.castRingHom ℚ)) dZ.eq_C_content_mul_primPart;rw[Polynomial.map_mul,Polynomial.map_C] at h1;exact h1.symm.trans hc
  have hD_deg:D.natDegree=dQ.natDegree:=by
    have h1:=congrArg Polynomial.natDegree hD_map;rw[Polynomial.natDegree_C_mul hcont_ne,Polynomial.natDegree_C_mul hc_ne,Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at h1;exact h1
  have hD_dvd_dQ:D.map (Int.castRingHom ℚ) ∣ dQ :=
    ⟨Polynomial.C ((c:ℚ)⁻¹*(dZ.content:ℚ)),by
      have h1:=congrArg (Polynomial.C (c:ℚ)⁻¹*·) hD_map;simp only[←mul_assoc,←Polynomial.C_mul,inv_mul_cancel₀ hc_ne,map_one,one_mul] at h1;rw[←h1,Polynomial.C_mul];ring⟩
  have hD_dvd_f:D ∣ f:=(Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast D f hD_prim).mpr
    (hD_dvd_dQ.trans (EuclideanDomain.gcd_dvd_left fQ gQ))
  have hD_dvd_g:D ∣ g:=(Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast D g hD_prim).mpr
    (hD_dvd_dQ.trans (EuclideanDomain.gcd_dvd_right fQ gQ))
  rcases hD_dvd_f with ⟨Qf,hQf⟩;rcases hD_dvd_g with ⟨Qg,hQg⟩
  have hD_ne:D≠0:=fun h0=>by rw[h0] at hD_deg;simp at hD_deg;omega
  have hQf_ne:Qf≠0:=fun h0=>hf_ne (by rw[hQf,h0,mul_zero])
  have hD_bar_deg:1<= (D.map (Int.castRingHom (ZMod p))).natDegree:=by
    have hmul_bar:f.map (Int.castRingHom (ZMod p)) =
        D.map (Int.castRingHom (ZMod p))*Qf.map (Int.castRingHom (ZMod p)):=by rw[hQf,Polynomial.map_mul]
    have hne_bar:f.map (Int.castRingHom (ZMod p))≠0:=by
      intro h0;rw[h0,Polynomial.natDegree_zero] at hdeg;have:=congrArg Polynomial.natDegree hQf;rw[Polynomial.natDegree_mul hD_ne hQf_ne] at this;omega
    have hD_bar_ne:D.map (Int.castRingHom (ZMod p))≠0:=fun h0=>hne_bar (by rw[hmul_bar,h0,zero_mul])
    have hQ_bar_ne:Qf.map (Int.castRingHom (ZMod p))≠0:=fun h0=>hne_bar (by rw[hmul_bar,h0,mul_zero])
    have hd1:=congrArg Polynomial.natDegree hmul_bar;rw[hdeg,Polynomial.natDegree_mul hD_bar_ne hQ_bar_ne,hQf,Polynomial.natDegree_mul hD_ne hQf_ne] at hd1;have hle1:(D.map (Int.castRingHom (ZMod p))).natDegree<= D.natDegree:=Polynomial.natDegree_map_le;have hle2:(Qf.map (Int.castRingHom (ZMod p))).natDegree<= Qf.natDegree:=Polynomial.natDegree_map_le;omega
  have hdvd1:D.map (Int.castRingHom (ZMod p)) ∣ (1:Polynomial (ZMod p)):=by
    rw[←hbez,hQf,hQg,Polynomial.map_mul,Polynomial.map_mul];exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hdeg0:=Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd1);omega
theorem specDiv_mapDiv_comm
    {R S K KS k kS:Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
    [Field K] [Fact ((13:K)≠0)] [Algebra R K] [IsFractionRing R K]
    [Field KS] [Fact ((13:KS)≠0)] [Algebra S KS] [IsFractionRing S KS]
    [Field k] [Fact ((13:k)≠0)] [Field kS] [Fact ((13:kS)≠0)]
    (ιR:R →+* S) (ιK:K →+* KS) (φR:R →+* k) (φS:S →+* kS) (ιk:k →+* kS)
    (hφR_surj:Function.Surjective φR)
    (hcomm_K:(algebraMap S KS).comp ιR=ιK.comp (algebraMap R K))
    (hcomm_k:φS.comp ιR=ιk.comp φR)
    (D:Stage2.Div K) :
    specDiv S φS (mapDiv ιK D)=mapDiv ιk (specDiv R φR D):=by
  have heff:∀ (E:Stage2.Div K) (hE:0<= E),specDiv S φS (mapDiv ιK E)=mapDiv ιk (specDiv R φR E):=by
    intro E hE;have hEKS:=mapDiv_nonneg ιK hE;have hRk:0<= specDiv R φR E:=by rw[specDiv_of_nonneg (R:=R) φR hE];exact specEff_nonneg (R:=R) φR hE
    have hRkS:=mapDiv_nonneg ιk hRk;have hSS:0<= specDiv S φS (mapDiv ιK E):=by
      rw[specDiv_of_nonneg (R:=S) φS hEKS];exact specEff_nonneg (R:=S) φS hEKS
    have hE_nn:=degDiv_nonneg_of_nonneg hE;let d:ℕ:=2*(degDiv E).toNat+3;have hlift:∀ w∈specSubspace R φR d (homSpace d E),∃ v:V d R,mapV d (algebraMap R K) v∈homSpace d E/\mapV d φR v=w:=fun w hw=>by
      refine Submodule.span_induction (p:=fun u _=>∃ v:V d R,mapV d (algebraMap R K) v∈homSpace d E/\mapV d φR v=u) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨v,hv,rfl⟩;exact ⟨v,hv,rfl⟩
      · exact ⟨0,by rw[mapV_zero];exact (homSpace d E).zero_mem,mapV_zero d _⟩
      · rintro _ _ _ _ ⟨v1,hv1,rfl⟩ ⟨v2,hv2,rfl⟩
        exact ⟨v1+v2,by rw[mapV_add];exact (homSpace d E).add_mem hv1 hv2,mapV_add d _ v1 v2⟩
      · rintro c _ _ ⟨v,hv,rfl⟩;obtain ⟨r,rfl⟩:=hφR_surj c
        exact ⟨r•v,by rw[mapV_smul];exact (homSpace d E).smul_mem _ hv,mapV_smul d φR r v⟩
    have hsub_le:specSubspace k ιk d (specSubspace R φR d (homSpace d E)) ≤
        specSubspace S φS d (homSpace d (mapDiv ιK E)):=by
      rw[specSubspace,Submodule.span_le];rintro _ ⟨w,hw,rfl⟩;obtain ⟨v,hv,rfl⟩:=hlift w hw;rw[show mapV d ιk (mapV d φR v)=mapV d φS (mapV d ιR v) by
        ext m;exact (RingHom.congr_fun hcomm_k (v m)).symm]
      refine Submodule.subset_span ⟨mapV d ιR v,?_,rfl⟩;change mapV d (algebraMap S KS) (mapV d ιR v)∈homSpace d (mapDiv ιK E);rw[show mapV d (algebraMap S KS) (mapV d ιR v)=mapV d ιK (mapV d (algebraMap R K) v) by
        ext m;exact RingHom.congr_fun hcomm_K (v m)]
      have hspK:=specSubspace_homSpace_eq (R:=K) (K:=K) ιK hE (by omega:(degDiv E).toNat+3<= d)
      have hmem:mapV d ιK (mapV d (algebraMap R K) v)∈specSubspace K ιK d (homSpace d E) :=
        Submodule.subset_span ⟨mapV d (algebraMap R K) v,hv,rfl⟩
      rwa[hspK,←specDiv_of_nonneg (R:=K) ιK hE] at hmem
    have hdim_eq:Module.finrank kS (specSubspace k ιk d (specSubspace R φR d (homSpace d E))) =
        Module.finrank kS (specSubspace S φS d (homSpace d (mapDiv ιK E))):=by
      rw[finrank_specSubspace (R:=k),finrank_specSubspace (R:=R),finrank_specSubspace (R:=S),finrank_homSpace_eq d hE (by omega),finrank_homSpace_eq d hEKS (by rw[degDiv_mapDiv];omega),degDiv_mapDiv]
    have hsp_eq:homSpace d (mapDiv ιk (specDiv R φR E))=homSpace d (specDiv S φS (mapDiv ιK E)):=by
      have h1:=specSubspace_homSpace_eq (R:=R) (d:=d) φR hE (by omega)
      have h2:=specSubspace_homSpace_eq (R:=k) (d:=d) ιk hRk (by rw[degDiv_specDiv (R:=R)];omega)
      have h3:=specSubspace_homSpace_eq (R:=S) (d:=d) φS hEKS (by rw[degDiv_mapDiv];omega)
      rw[←specDiv_of_nonneg (R:=R) φR hE] at h1;rw[←specDiv_of_nonneg (R:=k) ιk hRk] at h2;rw[←specDiv_of_nonneg (R:=S) φS hEKS] at h3;rw[mapDiv,←h2,←h1,←h3];exact Submodule.eq_of_le_of_finrank_le hsub_le (le_of_eq hdim_eq.symm)
    have hdeg1:degDiv (mapDiv ιk (specDiv R φR E))=degDiv E:=by rw[degDiv_mapDiv,degDiv_specDiv (R:=R)]
    have hdeg2:degDiv (specDiv S φS (mapDiv ιK E))=degDiv E:=by rw[degDiv_specDiv (R:=S),degDiv_mapDiv]
    exact eq_of_le_of_degDiv_eq
      (le_of_homSpace_le hRkS hSS (by rw[hdeg1,hdeg2];omega) (le_of_eq hsp_eq)) (by rw[hdeg1,hdeg2])
  conv_lhs=>rw[←divPosPart_sub_divNegPart D]
  conv_rhs=>rw[←divPosPart_sub_divNegPart D]
  simp only[map_sub,heff _ (divPosPart_nonneg D),heff _ (divNegPart_nonneg D)]
private lemma exists_dvr_over_finite_ext {R K k M0:Type}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field k]
    [Field M0] [Algebra K M0] [Algebra R M0] [IsScalarTower R K M0] [FiniteDimensional K M0]
    (φ:R →+* k) (hφ_surj:Function.Surjective φ)
    (hker:RingHom.ker φ=IsLocalRing.maximalIdeal R) :
    ∃ (S:Type) (_:CommRing S) (_:IsDomain S) (_:IsDiscreteValuationRing S)
      (_:Algebra S M0) (_:IsFractionRing S M0) (ιRS:R →+* S)
      (kS:Type) (_:Field kS)
      (ψ:S →+* kS) (ιk:k →+* kS),Function.Surjective ψ/\RingHom.ker ψ=IsLocalRing.maximalIdeal S/\(algebraMap S M0).comp ιRS=(algebraMap K M0).comp (algebraMap R K)/\ψ.comp ιRS=ιk.comp φ:=by
  have:Algebra.IsSeparable K M0:=inferInstance;let OM:=integralClosure R M0;have:IsDedekindDomain OM:=IsIntegralClosure.isDedekindDomain R K M0 OM;have:IsFractionRing OM M0:=IsIntegralClosure.isFractionRing_of_finite_extension R K M0 OM;have hRK_inj:Function.Injective (algebraMap R M0):=by
    rw[IsScalarTower.algebraMap_eq R K M0];exact (algebraMap K M0).injective.comp (IsFractionRing.injective R K)
  have:FaithfulSMul R OM:=⟨fun {r1 r2} h=>hRK_inj (by
    have h1:=congrArg Subtype.val (h 1);simpa only[Algebra.smul_def,mul_one,Subalgebra.coe_mul,Subalgebra.coe_one,Subalgebra.coe_algebraMap] using h1)⟩
  let mR:Ideal R:=IsLocalRing.maximalIdeal R;obtain ⟨𝔮,_,h𝔮_prime,h𝔮_over⟩:=Ideal.exists_ideal_over_prime_of_isIntegral (R:=R) (S:=OM) mR ⊥
    (fun x hx=>by
      rw[Ideal.mem_under,Ideal.mem_bot] at hx;have hx0:x=0:=hRK_inj (by
        rw[map_zero];simpa only[Subalgebra.coe_algebraMap,ZeroMemClass.coe_zero] using congrArg Subtype.val hx)
      rw[hx0];exact mR.zero_mem)
  have h𝔮_ne_bot:𝔮≠⊥:=fun h0=>by
    obtain ⟨r,hr,hr0⟩:∃ r∈mR,r≠0:=by
      by_contra h;push Not at h
      exact IsDiscreteValuationRing.not_a_field R ((Submodule.eq_bot_iff mR).mpr h)
    rw[←h𝔮_over,h0,Ideal.mem_under,Ideal.mem_bot] at hr;exact hr0 (hRK_inj (by rw[map_zero];simpa only[Subalgebra.coe_algebraMap,ZeroMemClass.coe_zero] using congrArg Subtype.val hr))
  have hS_le:𝔮.primeCompl<= nonZeroDivisors OM:=fun x hx =>
    mem_nonZeroDivisors_of_ne_zero fun h0=>hx (h0▸𝔮.zero_mem)
  let S:=Localization.AtPrime 𝔮;have hSDom:IsDomain S:=IsLocalization.isDomain_of_le_nonZeroDivisors S hS_le;have hSDVR:IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain OM h𝔮_ne_bot S
  let fSM:S →+* M0:=IsLocalization.lift (M:=𝔮.primeCompl) (g:=algebraMap OM M0) (fun y =>
    isUnit_iff_ne_zero.mpr fun h0=>y.2 (by rw[IsFractionRing.injective OM M0 (h0.trans (map_zero _).symm)];exact 𝔮.zero_mem))
  let:Algebra S M0:=fSM.toAlgebra;have hfSM_comp:∀ a:OM,algebraMap S M0 (algebraMap OM S a)=algebraMap OM M0 a :=
    fun a=>IsLocalization.lift_eq _ a
  have hS_inj:Function.Injective (algebraMap S M0):=by
    intro x y hxy;obtain ⟨⟨a,s⟩,hs⟩:=IsLocalization.surj 𝔮.primeCompl x;obtain ⟨⟨b,t⟩,ht⟩:=IsLocalization.surj 𝔮.primeCompl y;have h1:algebraMap OM M0 (a*t.1)=algebraMap OM M0 (b*s.1):=by
      have hx':=congrArg (algebraMap S M0) hs;have hy':=congrArg (algebraMap S M0) ht;simp only[map_mul,hfSM_comp] at hx' hy' ⊢;rw[hxy] at hx'
      calc algebraMap OM M0 a*algebraMap OM M0 t.1
          = algebraMap S M0 y*algebraMap OM M0 s.1*algebraMap OM M0 t.1:=by rw[←hx']
        _=algebraMap S M0 y*algebraMap OM M0 t.1*algebraMap OM M0 s.1:=by ring
        _=algebraMap OM M0 b*algebraMap OM M0 s.1:=by rw[hy']
    have hab:a*t.1=b*s.1:=IsFractionRing.injective OM M0 h1;have hst:x*algebraMap OM S (s*t:𝔮.primeCompl).1=y*algebraMap OM S (s*t:𝔮.primeCompl).1:=by
      simp only[Submonoid.coe_mul,map_mul]
      calc x*(algebraMap OM S s.1*algebraMap OM S t.1)
          = (x*algebraMap OM S s.1)*algebraMap OM S t.1:=by ring
        _=algebraMap OM S a*algebraMap OM S t.1:=by rw[hs]
        _=algebraMap OM S (a*t.1):=(map_mul _ _ _).symm
        _=algebraMap OM S (b*s.1):=by rw[hab]
        _=algebraMap OM S b*algebraMap OM S s.1:=map_mul _ _ _
        _=(y*algebraMap OM S t.1)*algebraMap OM S s.1:=by rw[ht]
        _=y*(algebraMap OM S s.1*algebraMap OM S t.1):=by ring
    exact (IsLocalization.map_units S (s*t)).mul_right_cancel hst
  have hSFrac:IsFractionRing S M0 :=
    { map_units:=fun y=>isUnit_iff_ne_zero.mpr fun h0 =>
        (mem_nonZeroDivisors_iff_ne_zero.mp y.2) (hS_inj (h0.trans (map_zero _).symm))
      surj:=fun z=>by
        obtain ⟨⟨a,b⟩,hb⟩:=IsLocalization.surj (nonZeroDivisors OM) z;refine ⟨⟨algebraMap OM S a,⟨algebraMap OM S b.1,mem_nonZeroDivisors_of_ne_zero fun h0 =>
          (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
            (IsFractionRing.injective OM M0 (by rw[←hfSM_comp,h0,map_zero,map_zero]))⟩⟩,?_⟩
        simpa only[hfSM_comp] using hb
      exists_of_eq:=fun h=>⟨1,by simp[hS_inj h]⟩ }
  let ιRS:R →+* S:=(algebraMap OM S).comp (algebraMap R OM);have hcomm_K:(algebraMap S M0).comp ιRS=(algebraMap K M0).comp (algebraMap R K):=by
    ext r;change algebraMap S M0 (algebraMap OM S (algebraMap R OM r))=_;rw[hfSM_comp,←IsScalarTower.algebraMap_apply R OM M0,IsScalarTower.algebraMap_apply R K M0];rfl
  let kS:=IsLocalRing.ResidueField S;let ψ:S →+* kS:=IsLocalRing.residue S;have hker_le:∀ a∈mR,(ψ.comp ιRS) a=0:=fun r hr=>by
    rw[RingHom.comp_apply];exact Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalization.AtPrime.to_map_mem_maximal_iff S 𝔮 _).mpr
      (by rwa[←h𝔮_over,Ideal.mem_under] at hr))
  let e_k:(R ⧸ mR) ≃+* k:=(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj);let ιk:k →+* kS:=(Ideal.Quotient.lift mR (ψ.comp ιRS) hker_le).comp e_k.symm.toRingHom;have hcomm:ψ.comp ιRS=ιk.comp φ:=by
    ext r;change (ψ.comp ιRS) r=Ideal.Quotient.lift mR (ψ.comp ιRS) hker_le (e_k.symm (φ r));have h1:e_k (Ideal.Quotient.mk mR r)=φ r:=rfl;rw[←h1,e_k.symm_apply_apply];rfl
  exact ⟨S,inferInstance,hSDom,hSDVR,inferInstance,hSFrac,ιRS,kS,inferInstance,ψ,ιk,IsLocalRing.residue_surjective,IsLocalRing.ker_residue,hcomm_K,hcomm⟩
theorem exists_splitting_dvr_over_anyChar {R K k:Type}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field k]
    (φ:R →+* k) (hφ_surj:Function.Surjective φ)
    (hker:RingHom.ker φ=IsLocalRing.maximalIdeal R)
    (E:Stage2.Div K) (_hE:0<= E) :
    ∃ (M:Type) (_:Field M) (_:CharZero M) (ιK:K →+* M)
      (S:Type) (_:CommRing S) (_:IsDomain S) (_:IsDiscreteValuationRing S)
      (_:Algebra S M) (_:IsFractionRing S M) (ιRS:R →+* S)
      (kS:Type) (_:Field kS)
      (ψ:S →+* kS) (ιk:k →+* kS),Function.Surjective ψ/\RingHom.ker ψ=IsLocalRing.maximalIdeal S/\(algebraMap S M).comp ιRS=ιK.comp (algebraMap R K)/\ψ.comp ιRS=ιk.comp φ/\∀ v∈(mapDiv ιK E).support,∃ Q:QfPoint M,ptPlace Q=v:=by
  let L:=AlgebraicClosure K;let EL:=mapDiv (algebraMap K L) E
  choose Pt hPt using fun v:Place L=>Stage3.exists_ptPlace_of_isAlgClosed v
  let rep:Place L->QfTriple L:=fun v=>Quotient.out (Pt v)
  let coords:Finset L:=EL.support.biUnion fun v=>{(rep v).x,(rep v).y,(rep v).z}
  let M:FiniteGaloisIntermediateField K L:=FiniteGaloisIntermediateField.adjoin K (coords:Set L);let ιM:(M:Type) →+* L:=M.toIntermediateField.val.toRingHom;have hptM:∀ v∈EL.support,∃ QM:QfPoint M,mapPt ιM QM=Pt v:=fun v hv=>by
    have hsub:=FiniteGaloisIntermediateField.subset_adjoin K (coords:Set L);let x0:M:=⟨(rep v).x,hsub (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v,hv,by simp⟩))⟩
    let y0:M:=⟨(rep v).y,hsub (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v,hv,by simp⟩))⟩
    let z0:M:=⟨(rep v).z,hsub (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v,hv,by simp⟩))⟩
    have hne0:x0≠0\/y0≠0\/z0≠0:=by
      rcases (rep v).hne with h | h | h
      · exact Or.inl fun h0=>h (congrArg Subtype.val h0)
      · exact Or.inr (Or.inl fun h0=>h (congrArg Subtype.val h0))
      · exact Or.inr (Or.inr fun h0=>h (congrArg Subtype.val h0))
    refine ⟨mkPt x0 y0 z0 hne0 (ιM.injective (by rw[map_zero,map_qfPoly];exact (rep v).hQ)),?_⟩
    rw[←Quotient.out_eq (Pt v)];exact Quotient.sound ⟨1,one_ne_zero,by simp[x0,ιM,rep],by simp[y0,ιM,rep],by simp[z0,ιM,rep]⟩
  let E0:Stage2.Div M:=∑ w∈EL.support,if hw:w∈EL.support then EL w•Finsupp.single (ptPlace (Classical.choose (hptM w hw))) (1:ℤ) else 0
  have hE0_eq:mapDiv (algebraMap K (M:Type)) E=E0:=mapDiv_injective ιM (by
    rw[←mapDiv_comp,show ιM.comp (algebraMap K (M:Type))=algebraMap K L from by ext;rfl]
    change EL=mapDiv ιM E0;dsimp only[E0];rw[map_sum];conv_lhs=>rw[←Finsupp.sum_single EL]
    change ∑ w∈EL.support,Finsupp.single w (EL w)=_;refine Finset.sum_congr rfl fun w hw=>?_
    simp only[hw,↓reduceDIte,map_zsmul,mapDiv_ptPlace,Classical.choose_spec (hptM w hw),hPt w];ext u;by_cases huw:u=w <;> simp[huw])
  have hsplit:∀ v∈(mapDiv (algebraMap K (M:Type)) E).support,∃ Q:QfPoint M,ptPlace Q=v:=fun v hv=>by
    rw[hE0_eq] at hv;have hsub:=finsupp_support_sum_sub EL.support _ hv;rcases Finset.mem_biUnion.mp hsub with ⟨w,hw,hvw⟩
    simp only[hw,↓reduceDIte] at hvw;exact ⟨Classical.choose (hptM w hw),(Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hvw))).symm⟩
  let:Algebra R (M:Type):=Algebra.compHom (M:Type) (algebraMap R K);have:IsScalarTower R K (M:Type):=IsScalarTower.of_algebraMap_eq (fun _=>rfl)
  have:FiniteDimensional K (M:Type):=M.finiteDimensional;have hCharM:CharZero (M:Type) :=
    ⟨fun a b h=>Nat.cast_injective (R:=K) ((algebraMap K (M:Type)).injective (by simpa using h))⟩
  obtain ⟨S,hSR,hSDom,hSDVR,hAlg,hSFrac,ιRS,kS,hkSF,ψ,ιk,hψs,hψk,hcommK,hcommk⟩ :=
    exists_dvr_over_finite_ext (R:=R) (K:=K) (k:=k) (M0:=(M:Type)) φ hφ_surj hker
  exact ⟨(M:Type),inferInstance,hCharM,algebraMap K (M:Type),S,hSR,hSDom,hSDVR,hAlg,hSFrac,ιRS,kS,hkSF,ψ,ιk,hψs,hψk,hcommK,hcommk,hsplit⟩
theorem exists_splitting_dvr_over {R K k:Type}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field k] [CharZero k]
    (φ:R →+* k) (hφ_surj:Function.Surjective φ)
    (hker:RingHom.ker φ=IsLocalRing.maximalIdeal R)
    (E:Stage2.Div K) (hE:0<= E) :
    ∃ (M:Type) (_:Field M) (_:CharZero M) (ιK:K →+* M)
      (S:Type) (_:CommRing S) (_:IsDomain S) (_:IsDiscreteValuationRing S)
      (_:Algebra S M) (_:IsFractionRing S M) (ιRS:R →+* S)
      (kS:Type) (_:Field kS) (_:CharZero kS)
      (ψ:S →+* kS) (ιk:k →+* kS),Function.Surjective ψ/\RingHom.ker ψ=IsLocalRing.maximalIdeal S/\(algebraMap S M).comp ιRS=ιK.comp (algebraMap R K)/\ψ.comp ιRS=ιk.comp φ/\∀ v∈(mapDiv ιK E).support,∃ Q:QfPoint M,ptPlace Q=v:=by
  obtain ⟨M,hMF,hMC,ιK,S,hSR,hSD,hSDVR,hAlg,hSF,ιRS,kS,hkSF,ψ,ιk,hψs,hψk,hK,hk,hsp⟩ :=
    exists_splitting_dvr_over_anyChar φ hφ_surj hker E hE
  exact ⟨M,hMF,hMC,ιK,S,hSR,hSD,hSDVR,hAlg,hSF,ιRS,kS,hkSF,⟨fun a b h=>Nat.cast_injective (R:=k) (ιk.injective (by simpa using h))⟩,ψ,ιk,hψs,hψk,hK,hk,hsp⟩
theorem mvpoly_gauss_chow_spec {S M kS:Type*}
    [CommRing S] [IsDomain S] [Field M] [Algebra S M] [IsFractionRing S M] [Field kS]
    (ψ:S →+* kS) {m:ℕ} (u v w r:Fin m->S)
    (hprim:∀ i,ψ (u i)≠0\/ψ (v i)≠0\/ψ (w i)≠0)
    (D0:S) (hD0:ψ D0≠0) (H:MvPolynomial (Fin 3) S)
    (hpoly:MvPolynomial.C (algebraMap S M D0)*(∏ i:Fin m,(MvPolynomial.X 0*MvPolynomial.C (algebraMap S M (u i))+MvPolynomial.X 1*MvPolynomial.C (algebraMap S M (v i))+MvPolynomial.X 2*MvPolynomial.C (algebraMap S M (w i)))) =
      MvPolynomial.C (algebraMap S M (∏ i:Fin m,r i))*MvPolynomial.map (algebraMap S M) H) :
    (∀ i:Fin m,ψ (r i)≠0)/\∀ a b c:kS,∏ i:Fin m,((a*ψ (u i)+b*ψ (v i)+c*ψ (w i)) / ψ (r i)) =
      MvPolynomial.eval₂ ψ ![a,b,c] H / ψ D0:=by
  have hpolyS:MvPolynomial.C D0*(∏ i:Fin m,(MvPolynomial.X 0*MvPolynomial.C (u i)+MvPolynomial.X 1*MvPolynomial.C (v i)+MvPolynomial.X 2*MvPolynomial.C (w i))) =
      MvPolynomial.C (∏ i:Fin m,r i)*H :=
    MvPolynomial.map_injective (algebraMap S M) (IsFractionRing.injective S M) (by
      simp only[map_mul,map_prod,map_add,MvPolynomial.map_C,MvPolynomial.map_X];simpa only[map_prod] using hpoly)
  have hpoly_k:MvPolynomial.C (ψ D0)*(∏ i:Fin m,(MvPolynomial.X 0*MvPolynomial.C (ψ (u i))+MvPolynomial.X 1*MvPolynomial.C (ψ (v i))+MvPolynomial.X 2*MvPolynomial.C (ψ (w i)))) =
      MvPolynomial.C (∏ i:Fin m,ψ (r i))*MvPolynomial.map ψ H:=by
    have hm:=congrArg (MvPolynomial.map ψ) hpolyS;simp only[map_mul,map_prod,map_add,MvPolynomial.map_C,MvPolynomial.map_X] at hm ⊢;exact hm
  have hlhs_ne:MvPolynomial.C (ψ D0)*(∏ i:Fin m,(MvPolynomial.X 0*MvPolynomial.C (ψ (u i))+MvPolynomial.X 1*MvPolynomial.C (ψ (v i))+MvPolynomial.X 2*MvPolynomial.C (ψ (w i))):MvPolynomial (Fin 3) kS)≠0 :=
    mul_ne_zero (MvPolynomial.C_ne_zero.mpr hD0) (Finset.prod_ne_zero_iff.mpr fun i _ h0=>by
      rcases hprim i with h | h | h
      · exact h (by simpa using congrArg (MvPolynomial.eval ![1,0,0]) h0)
      · exact h (by simpa using congrArg (MvPolynomial.eval ![0,1,0]) h0)
      · exact h (by simpa using congrArg (MvPolynomial.eval ![0,0,1]) h0))
  have hprod_r_ne:∏ i:Fin m,ψ (r i)≠0:=fun h0=>hlhs_ne (by rw[h0,map_zero,zero_mul] at hpoly_k;exact hpoly_k)
  refine ⟨fun i=>Finset.prod_ne_zero_iff.mp hprod_r_ne i (Finset.mem_univ i),fun a b c=>?_⟩
  have hev:=congrArg (MvPolynomial.eval ![a,b,c]) hpoly_k;simp only[map_mul,map_prod,map_add,MvPolynomial.eval_C,MvPolynomial.eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,MvPolynomial.eval_map] at hev;rw[Finset.prod_div_distrib,div_eq_div_iff hprod_r_ne hD0];linear_combination hev
theorem evalDiv_sum_ptPlace {L:Type*} [Field L] [Fact ((13:L)≠0)] {m:ℕ}
    (x y z:Fin m->L) (hne:∀ i,x i≠0\/y i≠0\/z i≠0) (hQ:∀ i,qfPoly (x i) (y i) (z i)=0)
    (A B:V 1 L) (hA:A≠0) (hB:B≠0)
    (hA_ev:∀ i,evalV 1 A (x i) (y i) (z i)≠0) (hB_ev:∀ i,evalV 1 B (x i) (y i) (z i)≠0) :
    evalDiv (toFuncFieldUnit 1 A hA/toFuncFieldUnit 1 B hB)
      (∑ i:Fin m,Finsupp.single (ptPlace (mkPt (x i) (y i) (z i) (hne i) (hQ i))) (1:ℤ)) =
      ∏ i:Fin m,(evalV 1 A (x i) (y i) (z i)/evalV 1 B (x i) (y i) (z i)):=by
  have hord0:∀ i:Fin m,ordAt (ptPlace (mkPt (x i) (y i) (z i) (hne i) (hQ i)))
      (toFuncFieldUnit 1 A hA/toFuncFieldUnit 1 B hB)=0:=fun i=>by
    have hA0:divHom 1 A hA (ptPlace (mkPt (x i) (y i) (z i) (hne i) (hQ i)))=0 :=
      le_antisymm (not_lt.mp fun hp=>hA_ev i ((divHom_ptPlace_pos_iff 1 A hA _ _ _ (hne i) (hQ i)).mp hp))
        (divHom_nonneg 1 A hA _)
    have hB0:divHom 1 B hB (ptPlace (mkPt (x i) (y i) (z i) (hne i) (hQ i)))=0 :=
      le_antisymm (not_lt.mp fun hp=>hB_ev i ((divHom_ptPlace_pos_iff 1 B hB _ _ _ (hne i) (hQ i)).mp hp))
        (divHom_nonneg 1 B hB _)
    rw[ordAt_div];simp only[divHom,Finsupp.add_apply,divFuncRaw_apply] at hA0 hB0;omega
  have hfin:∀ s:Finset (Fin m),evalDiv (toFuncFieldUnit 1 A hA/toFuncFieldUnit 1 B hB)
        (∑ i∈s,Finsupp.single (ptPlace (mkPt (x i) (y i) (z i) (hne i) (hQ i))) (1:ℤ)) =
      ∏ i∈s,(evalV 1 A (x i) (y i) (z i)/evalV 1 B (x i) (y i) (z i)):=fun s=>by
    induction s using Finset.induction_on with
    | empty=>simp[evalDiv]
    | insert i s his ih =>
      rw[Finset.sum_insert his,Finset.prod_insert his,←ih];rw[evalDiv_add _
        (fun u hu=>by
          have:=Finset.mem_singleton.mp (Finsupp.support_single_subset hu);subst this;exact hord0 i)
        (fun u hu=>by
          rcases Finset.mem_biUnion.mp (finsupp_support_sum_sub s _ hu) with ⟨j,_,hj⟩
          have:=Finset.mem_singleton.mp (Finsupp.support_single_subset hj);subst this;exact hord0 j)]
      rw[evalDiv_single,zpow_one];have hnr:=normRes_ptPlace_divHomRatio A B (hne i) (hQ i) (hB_ev i);change normRes (ptPlace (mkPt (x i) (y i) (z i) (hne i) (hQ i)))
        (toFuncField 1 A/toFuncField 1 B)*_=_
      rw[hnr]
  exact hfin Finset.univ
theorem effDiv_eq_sum_fin_of_split {M:Type*} [Field M] [Fact ((13:M)≠0)]
    {E:Stage2.Div M} (hE:0<= E)
    (hsplit:∀ v∈E.support,∃ Q:QfPoint M,ptPlace Q=v) :
    ∃ Qs:Fin (degDiv E).toNat->QfPoint M,E=∑ i:Fin (degDiv E).toNat,Finsupp.single (ptPlace (Qs i)) (1:ℤ):=by
  choose fQ hfQ using hsplit
  let ml:Multiset (QfPoint M):=E.support.attach.sum fun v=>(E v.1).toNat•{fQ v.1 v.2}
  have hcard_sum:∀ (s:Finset {v:Place M // v∈E.support}) (f:{v:Place M // v∈E.support}->Multiset (QfPoint M)),(∑ i∈s,f i).card=∑ i∈s,(f i).card:=fun s f=>by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert a s ha ih=>simp[Finset.sum_insert ha,ih]
  have hmap_sum:∀ (s:Finset {v:Place M // v∈E.support}) (f:{v:Place M // v∈E.support}->Multiset (QfPoint M)),(∑ i∈s,f i).map ptPlace=∑ i∈s,(f i).map ptPlace:=fun s f=>by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert a s ha ih=>simp[Finset.sum_insert ha,ih]
  have hcnt_sum:∀ (s:Finset {v:Place M // v∈E.support}) (f:{v:Place M // v∈E.support}->Multiset (Place M)) (w:Place M),(∑ i∈s,f i).count w=∑ i∈s,(f i).count w:=fun s f w=>by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert a s ha ih=>simp[Finset.sum_insert ha,ih]
  have hcard:Multiset.card ml=(degDiv E).toNat:=by
    have hnn:=degDiv_nonneg_of_nonneg hE;have h1:(Multiset.card ml:ℤ)=degDiv E:=by
      rw[degDiv_apply];dsimp only[ml];rw[hcard_sum];simp only[Multiset.card_nsmul,Multiset.card_singleton,mul_one,Nat.cast_sum];rw[←Finset.sum_attach E.support (fun v=>(placeDeg v:ℤ)*E v)]
      refine Finset.sum_congr rfl fun v _=>?_
      rw[show placeDeg v.1=1 by rw[←hfQ v.1 v.2,placeDeg_ptPlace],Nat.cast_one,one_mul,Int.toNat_of_nonneg (hE v.1)]
    omega
  let l:=ml.toList;have hlen:l.length=(degDiv E).toNat:=by rw[Multiset.length_toList,hcard]
  refine ⟨fun i=>l.get (i.cast hlen.symm),?_⟩
  ext w;rw[finsupp_sum_apply];have hsum_l:∑ i:Fin (degDiv E).toNat,(Finsupp.single (ptPlace (l.get (i.cast hlen.symm))) (1:ℤ)) w =
      (ml.map ptPlace).count w:=by
    rw[←Multiset.coe_toList ml];change _=((Multiset.map ptPlace (l:Multiset (QfPoint M))).count w:ℤ);rw[Fintype.sum_equiv (finCongr hlen.symm) _ (fun i:Fin l.length=>if ptPlace (l.get i)=w then (1:ℤ) else 0)
        (fun i=>by simp[Finsupp.single_apply])]
    have hlist:∀ (l0:List (QfPoint M)),(∑ i:Fin l0.length,if ptPlace (l0.get i)=w then (1:ℤ) else 0) =
          ((Multiset.map ptPlace (l0:Multiset (QfPoint M))).count w:ℤ):=fun l0=>by
      induction l0 with
      | nil=>simp
      | cons hd tl ih =>
        have hstep:(∑ i:Fin (hd :: tl).length,if ptPlace ((hd :: tl).get i)=w then (1:ℤ) else 0) =
            (if ptPlace hd=w then (1:ℤ) else 0)+∑ i:Fin tl.length,if ptPlace (tl.get i)=w then (1:ℤ) else 0 :=
          Fin.sum_univ_succ (fun i:Fin (tl.length+1)=>if ptPlace ((hd :: tl).get i)=w then (1:ℤ) else 0)
        rw[hstep,ih];change _=((Multiset.map ptPlace (hd ::ₘ (tl:Multiset (QfPoint M)))).count w:ℤ);rw[Multiset.map_cons,Multiset.count_cons]
        by_cases hc:ptPlace hd=w
        · simp[hc,add_comm]
        · simp[hc,Ne.symm hc]
    exact hlist l
  rw[hsum_l];dsimp only[ml];rw[hmap_sum,hcnt_sum];simp only[Multiset.map_nsmul,Multiset.map_singleton,Multiset.count_nsmul,Multiset.count_singleton]
  by_cases hw:w∈E.support
  · rw[Finset.sum_eq_single ⟨w,hw⟩]
    · simp[hfQ w hw,Int.toNat_of_nonneg (hE w)]
    · intro u _ hu;simp[hfQ u.1 u.2,show w≠u.1 from fun h=>hu (Subtype.ext h.symm)]
    · intro hnot;exact absurd (Finset.mem_attach _ ⟨w,hw⟩) hnot
  · rw[Finsupp.notMem_support_iff.mp hw];symm;norm_cast
    refine Finset.sum_eq_zero fun u _=>by simp[hfQ u.1 u.2,show w≠u.1 from fun h=>hw (h.symm▸u.2)]
private lemma mvpoly_eq_of_eval_eq {M:Type*} [Field M] [CharZero M]
    (P Q:MvPolynomial (Fin 3) M)
    (heval:∀ a b c:M,MvPolynomial.eval ![a,b,c] P=MvPolynomial.eval ![a,b,c] Q):P=Q :=
  sub_eq_zero.mp (MvPolynomial.funext_iff.mpr fun f=>by
    rw[map_sub,map_zero,sub_eq_zero,show f=![f 0,f 1,f 2] by ext i;fin_cases i <;> rfl]
    exact heval (f 0) (f 1) (f 2))
private lemma disjoint_sum_ptPlace_iff {F':Type*} [Field F'] [Fact ((13:F')≠0)] {m:ℕ}
    (xs ys zs:Fin m->F') (hn:∀ i,xs i≠0\/ys i≠0\/zs i≠0)
    (hq:∀ i,qfPoly (xs i) (ys i) (zs i)=0) (A:V 1 F') (hA:A≠0) :
    (∀ i,evalV 1 A (xs i) (ys i) (zs i)≠0)↔Disjoint (divHom 1 A hA).support
        (∑ i:Fin m,Finsupp.single (ptPlace (mkPt (xs i) (ys i) (zs i) (hn i) (hq i))) (1:ℤ)).support:=by
  constructor
  · intro hev;rw[Finset.disjoint_right];intro w hw hmem
    rcases Finset.mem_biUnion.mp (finsupp_support_sum_sub Finset.univ _ hw) with ⟨i,_,hi⟩
    have:=Finset.mem_singleton.mp (Finsupp.support_single_subset hi);subst this;exact hev i ((divHom_ptPlace_pos_iff 1 A hA _ _ _ (hn i) (hq i)).mp
      (lt_of_le_of_ne (divHom_nonneg 1 A hA _) (Ne.symm (Finsupp.mem_support_iff.mp hmem))))
  · intro hdisj i h0
    have hmem1:=ptPlace_mem_support_divHom_of_evalV_zero hA (hne:=hn i) (hQ:=hq i) h0;have hmem2:ptPlace (mkPt (xs i) (ys i) (zs i) (hn i) (hq i)) ∈
        (∑ j:Fin m,Finsupp.single (ptPlace (mkPt (xs j) (ys j) (zs j) (hn j) (hq j))) (1:ℤ)).support:=by
      rw[Finsupp.mem_support_iff];have hpos:0< (∑ j:Fin m,Finsupp.single (ptPlace (mkPt (xs j) (ys j) (zs j) (hn j) (hq j))) (1:ℤ))
          (ptPlace (mkPt (xs i) (ys i) (zs i) (hn i) (hq i))):=by
        rw[finsupp_sum_apply];exact Finset.sum_pos' (fun j _=>Finsupp.single_nonneg.mpr (by norm_num) _) ⟨i,Finset.mem_univ i,by simp⟩
      omega
    exact Finset.disjoint_left.mp hdisj hmem1 hmem2
theorem specDiv_sum_chow_spec {S M kS LM L:Type*}
    [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
    [Field M] [CharZero M] [Algebra S M] [IsFractionRing S M]
    [Field kS] [CharZero kS] [Field LM] [CharZero LM] [Field L] [CharZero L]
    (ψ:S →+* kS) (ιLM:M →+* LM) (ιL:kS →+* L)
    {m:ℕ} (hm:0< m) (Qs:Fin m->QfPoint M)
    (rx ry rz:ℤ) (hLrefM:linFormV1 (rx:LM) (ry:LM) (rz:LM)≠0)
    (hLrefL:linFormV1 (rx:L) (ry:L) (rz:L)≠0)
    (D0:S) (hD0:ψ D0≠0) (HS:MvPolynomial (Fin 3) S)
    (hdisjM:Disjoint (divHom 1 (linFormV1 (rx:LM) (ry:LM) (rz:LM)) hLrefM).support
      (∑ i:Fin m,Finsupp.single (ptPlace (mapPt ιLM (Qs i))) (1:ℤ)).support)
    (hchowM:∀ (a b c:LM) (hL:linFormV1 a b c≠0),Disjoint (divHom 1 (linFormV1 a b c) hL).support
        (∑ i:Fin m,Finsupp.single (ptPlace (mapPt ιLM (Qs i))) (1:ℤ)).support->evalDiv (toFuncFieldUnit 1 (linFormV1 a b c) hL /
        toFuncFieldUnit 1 (linFormV1 (rx:LM) (ry:LM) (rz:LM)) hLrefM)
        (∑ i:Fin m,Finsupp.single (ptPlace (mapPt ιLM (Qs i))) (1:ℤ)) =
        MvPolynomial.eval₂ (ιLM.comp (algebraMap S M)) ![a,b,c] HS / ιLM (algebraMap S M D0)) :
    Disjoint (divHom 1 (linFormV1 (rx:L) (ry:L) (rz:L)) hLrefL).support
      (∑ i:Fin m,Finsupp.single (ptPlace (mapPt ιL (specPt S ψ (Qs i)))) (1:ℤ)).support/\∀ (a b c:L) (hL:linFormV1 a b c≠0),Disjoint (divHom 1 (linFormV1 a b c) hL).support
        (∑ i:Fin m,Finsupp.single (ptPlace (mapPt ιL (specPt S ψ (Qs i)))) (1:ℤ)).support->evalDiv (toFuncFieldUnit 1 (linFormV1 a b c) hL /
        toFuncFieldUnit 1 (linFormV1 (rx:L) (ry:L) (rz:L)) hLrefL)
        (∑ i:Fin m,Finsupp.single (ptPlace (mapPt ιL (specPt S ψ (Qs i)))) (1:ℤ)) =
        MvPolynomial.eval₂ (ιL.comp ψ) ![a,b,c] HS / ιL (ψ D0):=by
  choose xi yi zi hQi hri hQs_mk using fun i:Fin m=>Stage2.exists_primitive_pt (R:=S) ψ (Qs i)
  have hinjSM:Function.Injective (ιLM.comp (algebraMap S M)):=ιLM.injective.comp (IsFractionRing.injective S M);have hne_LM:∀ i:Fin m,ιLM (algebraMap S M (xi i))≠0\/ιLM (algebraMap S M (yi i))≠0\/ιLM (algebraMap S M (zi i))≠0:=fun i=>by
    rcases hri i with h | h | h
    · exact Or.inl fun h0=>h (by rw[hinjSM (h0.trans (map_zero _).symm),map_zero])
    · exact Or.inr (Or.inl fun h0=>h (by rw[hinjSM (h0.trans (map_zero _).symm),map_zero]))
    · exact Or.inr (Or.inr fun h0=>h (by rw[hinjSM (h0.trans (map_zero _).symm),map_zero]))
  have hQ_LM:∀ i:Fin m,qfPoly (ιLM (algebraMap S M (xi i))) (ιLM (algebraMap S M (yi i)))
      (ιLM (algebraMap S M (zi i)))=0:=fun i=>by
    simpa[qfPoly,map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg (ιLM.comp (algebraMap S M)) (hQi i)
  have hQs_LM:∀ i:Fin m,mapPt ιLM (Qs i)=mkPt _ _ _ (hne_LM i) (hQ_LM i):=fun i=>by
    rw[hQs_mk i];exact Quotient.sound ⟨1,one_ne_zero,by simp,by simp,by simp⟩
  have hne_L:∀ i:Fin m,ιL (ψ (xi i))≠0\/ιL (ψ (yi i))≠0\/ιL (ψ (zi i))≠0:=fun i=>by
    rcases hri i with h | h | h
    · exact Or.inl fun h0=>h (ιL.injective (h0.trans (map_zero _).symm))
    · exact Or.inr (Or.inl fun h0=>h (ιL.injective (h0.trans (map_zero _).symm)))
    · exact Or.inr (Or.inr fun h0=>h (ιL.injective (h0.trans (map_zero _).symm)))
  have hQ_L:∀ i:Fin m,qfPoly (ιL (ψ (xi i))) (ιL (ψ (yi i))) (ιL (ψ (zi i)))=0:=fun i=>by
    simpa[qfPoly,map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg (ιL.comp ψ) (hQi i)
  have hQs_L:∀ i:Fin m,mapPt ιL (specPt S ψ (Qs i))=mkPt _ _ _ (hne_L i) (hQ_L i):=fun i=>by
    rw[hQs_mk i,specPt_mkPt_primitive (R:=S) ψ (hQi i) (hri i)];exact Quotient.sound ⟨1,one_ne_zero,by simp,by simp,by simp⟩
  have hsumM:(∑ i:Fin m,Finsupp.single (ptPlace (mapPt ιLM (Qs i))) (1:ℤ)) =
      ∑ i:Fin m,Finsupp.single (ptPlace (mkPt _ _ _ (hne_LM i) (hQ_LM i))) (1:ℤ) :=
    Finset.sum_congr rfl fun i _=>by rw[hQs_LM i]
  have hsumL:(∑ i:Fin m,Finsupp.single (ptPlace (mapPt ιL (specPt S ψ (Qs i)))) (1:ℤ)) =
      ∑ i:Fin m,Finsupp.single (ptPlace (mkPt _ _ _ (hne_L i) (hQ_L i))) (1:ℤ) :=
    Finset.sum_congr rfl fun i _=>by rw[hQs_L i]
  let rS:Fin m->S:=fun i=>(rx:S)*xi i+(ry:S)*yi i+(rz:S)*zi i
  have hr_LM:=(disjoint_sum_ptPlace_iff _ _ _ hne_LM hQ_LM _ hLrefM).mpr (hsumM▸hdisjM);have hr_M:∀ i:Fin m,algebraMap S M (rS i)≠0:=fun i h0 =>
    hr_LM i (by rw[evalV_linFormV1 _ _ _ _ _ _ (hQ_LM i)];simpa[rS,map_add,map_mul] using congrArg ιLM h0)
  have hD0_M:algebraMap S M D0≠0:=fun h0 =>
    hD0 (by rw[IsFractionRing.injective S M (h0.trans (map_zero _).symm),map_zero])
  let P_S:MvPolynomial (Fin 3) S:=∏ i:Fin m,(MvPolynomial.X 0*MvPolynomial.C (xi i)+MvPolynomial.X 1*MvPolynomial.C (yi i)+MvPolynomial.X 2*MvPolynomial.C (zi i));have hpolyM:MvPolynomial.C (algebraMap S M D0)*(∏ i:Fin m,(MvPolynomial.X 0*MvPolynomial.C (algebraMap S M (xi i))+MvPolynomial.X 1*MvPolynomial.C (algebraMap S M (yi i))+MvPolynomial.X 2*MvPolynomial.C (algebraMap S M (zi i)))) =
      MvPolynomial.C (algebraMap S M (∏ i:Fin m,rS i))*MvPolynomial.map (algebraMap S M) HS:=by
    let PROD:MvPolynomial (Fin 3) M:=∏ i:Fin m,(MvPolynomial.X 0*MvPolynomial.C (algebraMap S M (xi i))+MvPolynomial.X 1*MvPolynomial.C (algebraMap S M (yi i))+MvPolynomial.X 2*MvPolynomial.C (algebraMap S M (zi i)));have hPROD_ne:PROD≠0:=Finset.prod_ne_zero_iff.mpr fun i _ h0=>by
      rcases hri i with h | h | h
      · have hx0:algebraMap S M (xi i)=0:=by simpa using congrArg (MvPolynomial.eval ![1,0,0]) h0
        exact h (by rw[IsFractionRing.injective S M (hx0.trans (map_zero _).symm),map_zero])
      · have hy0:algebraMap S M (yi i)=0:=by simpa using congrArg (MvPolynomial.eval ![0,1,0]) h0
        exact h (by rw[IsFractionRing.injective S M (hy0.trans (map_zero _).symm),map_zero])
      · have hz0:algebraMap S M (zi i)=0:=by simpa using congrArg (MvPolynomial.eval ![0,0,1]) h0
        exact h (by rw[IsFractionRing.injective S M (hz0.trans (map_zero _).symm),map_zero])
    suffices hmul0:(MvPolynomial.C (algebraMap S M D0)*PROD-MvPolynomial.C (algebraMap S M (∏ i:Fin m,rS i))*MvPolynomial.map (algebraMap S M) HS)*PROD=0 from
      sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hPROD_ne)
    apply mvpoly_eq_of_eval_eq _ 0;intro a b c;rw[map_zero,map_mul,map_sub]
    by_cases hP0:MvPolynomial.eval ![a,b,c] PROD=0
    · rw[hP0,mul_zero]
    · have hfac:∀ i,a*algebraMap S M (xi i)+b*algebraMap S M (yi i)+c*algebraMap S M (zi i)≠0:=fun i=>by
        have hp:=hP0;simp only[PROD,map_prod,map_add,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] at hp;exact Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)
      have hL_ne:linFormV1 (ιLM a) (ιLM b) (ιLM c)≠0:=fun h0=>by
        have ha0:a=0:=ιLM.injective (by simpa[linFormV1,monToV,redMonCoeff] using congrFun h0 ⟨(1,0,0),⟨rfl,by omega⟩⟩)
        have hb0:b=0:=ιLM.injective (by simpa[linFormV1,monToV,redMonCoeff] using congrFun h0 ⟨(0,1,0),⟨rfl,by omega⟩⟩)
        have hc0:c=0:=ιLM.injective (by simpa[linFormV1,monToV,redMonCoeff] using congrFun h0 ⟨(0,0,1),⟨rfl,by omega⟩⟩)
        exact hfac ⟨0,hm⟩ (by rw[ha0,hb0,hc0];simp)
      have hA_LM:∀ i:Fin m,evalV 1 (linFormV1 (ιLM a) (ιLM b) (ιLM c))
          (ιLM (algebraMap S M (xi i))) (ιLM (algebraMap S M (yi i))) (ιLM (algebraMap S M (zi i)))≠0:=fun i h0=>by
        rw[evalV_linFormV1 _ _ _ _ _ _ (hQ_LM i)] at h0;exact hfac i (ιLM.injective (by simpa[map_add,map_mul] using h0))
      have hval:=hchowM (ιLM a) (ιLM b) (ιLM c) hL_ne (hsumM.symm▸(disjoint_sum_ptPlace_iff _ _ _ hne_LM hQ_LM _ hL_ne).mp hA_LM);rw[hsumM,evalDiv_sum_ptPlace _ _ _ hne_LM hQ_LM _ _ hL_ne hLrefM hA_LM hr_LM] at hval;have hevM:∏ i:Fin m,((a*algebraMap S M (xi i)+b*algebraMap S M (yi i)+c*algebraMap S M (zi i)) /
          algebraMap S M (rS i))=MvPolynomial.eval ![a,b,c] (MvPolynomial.map (algebraMap S M) HS)/algebraMap S M D0 :=
        ιLM.injective (by
          simp only[map_prod,map_div₀,map_add,map_mul,MvPolynomial.eval_map];have h1:(∏ i:Fin m,((ιLM a*ιLM (algebraMap S M (xi i))+ιLM b*ιLM (algebraMap S M (yi i))+ιLM c*ιLM (algebraMap S M (zi i))) / ιLM (algebraMap S M (rS i)))) =
              ∏ i:Fin m,(evalV 1 (linFormV1 (ιLM a) (ιLM b) (ιLM c)) _ _ _ /
                evalV 1 (linFormV1 (rx:LM) (ry:LM) (rz:LM)) _ _ _) :=
            Finset.prod_congr rfl fun i _=>by
              rw[evalV_linFormV1 _ _ _ _ _ _ (hQ_LM i),evalV_linFormV1 _ _ _ _ _ _ (hQ_LM i)];simp[rS]
          rw[h1,hval];congr 1;have hcomp:∀ p:MvPolynomial (Fin 3) S,ιLM (MvPolynomial.eval₂ (algebraMap S M) ![a,b,c] p) =
              MvPolynomial.eval₂ (ιLM.comp (algebraMap S M)) ![ιLM a,ιLM b,ιLM c] p:=fun p=>by
            rw[MvPolynomial.hom_eval₂];congr 1;ext j;fin_cases j <;> rfl
          exact (hcomp HS).symm)
      rw[Finset.prod_div_distrib,div_eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _=>hr_M i) hD0_M] at hevM
      have heq:MvPolynomial.eval ![a,b,c] (MvPolynomial.C (algebraMap S M D0)*PROD) =
          MvPolynomial.eval ![a,b,c] (MvPolynomial.C (algebraMap S M (∏ i:Fin m,rS i))*MvPolynomial.map (algebraMap S M) HS):=by
        simp only[PROD,map_mul,map_prod,map_add,MvPolynomial.eval_C,MvPolynomial.eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons];linear_combination hevM
      rw[heq,sub_self,zero_mul]
  obtain ⟨hr_ψ,_⟩:=mvpoly_gauss_chow_spec ψ xi yi zi rS hri D0 hD0 HS hpolyM;have hpolyS:MvPolynomial.C D0*P_S=MvPolynomial.C (∏ i:Fin m,rS i)*HS :=
    MvPolynomial.map_injective (algebraMap S M) (IsFractionRing.injective S M) (by
      simp only[P_S,map_mul,map_prod,map_add,MvPolynomial.map_C,MvPolynomial.map_X];simpa only[map_prod] using hpolyM)
  have hB_L:∀ i:Fin m,evalV 1 (linFormV1 (rx:L) (ry:L) (rz:L))
      (ιL (ψ (xi i))) (ιL (ψ (yi i))) (ιL (ψ (zi i)))≠0:=fun i h0=>by
    rw[evalV_linFormV1 _ _ _ _ _ _ (hQ_L i)] at h0;exact hr_ψ i (ιL.injective (by simpa[rS,map_add,map_mul] using h0))
  refine ⟨hsumL.symm▸(disjoint_sum_ptPlace_iff _ _ _ hne_L hQ_L _ hLrefL).mp hB_L,fun a b c hL hdisjL=>?_⟩
  have hA_L:=(disjoint_sum_ptPlace_iff _ _ _ hne_L hQ_L _ hL).mpr (hsumL▸hdisjL);rw[hsumL,evalDiv_sum_ptPlace _ _ _ hne_L hQ_L _ _ hL hLrefL hA_L hB_L];have hevL:=congrArg (MvPolynomial.eval₂ (ιL.comp ψ) ![a,b,c]) hpolyS
  simp only[P_S,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_prod,MvPolynomial.eval₂_add,MvPolynomial.eval₂_C,MvPolynomial.eval₂_X,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,RingHom.comp_apply,map_prod] at hevL;have hprod_r_L:(∏ i:Fin m,ιL (ψ (rS i)))≠0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ h0=>hr_ψ i (ιL.injective (h0.trans (map_zero _).symm))
  have hD0_L:ιL (ψ D0)≠0:=fun h0=>hD0 (ιL.injective (h0.trans (map_zero _).symm))
  rw[show (∏ i:Fin m,(evalV 1 (linFormV1 a b c) _ _ _/evalV 1 (linFormV1 (rx:L) (ry:L) (rz:L)) _ _ _)) =
      (∏ i:Fin m,(a*ιL (ψ (xi i))+b*ιL (ψ (yi i))+c*ιL (ψ (zi i))))/∏ i:Fin m,ιL (ψ (rS i)) by
    rw[←Finset.prod_div_distrib];refine Finset.prod_congr rfl fun i _=>?_
    rw[evalV_linFormV1 _ _ _ _ _ _ (hQ_L i),evalV_linFormV1 _ _ _ _ _ _ (hQ_L i)];simp[rS],div_eq_div_iff hprod_r_L hD0_L]
  linear_combination hevL
def t2M11w {R:Type*} [CommRing R] (x y z:R):R :=
  194*x^2*y^2-1512*x^2*y*z+1828*x^2*z^2+1672*x*y^3
    - 5210*x*y^2*z+6780*x*y*z^2-5256*x*z^3+1462*y^4
    - 3290*y^3*z+4864*y^2*z^2-4844*y*z^3+2960*z^4
def t2M21w {R:Type*} [CommRing R] (x y z:R):R :=
  -208*x^2*y*z+264*x^2*z^2+208*x*y^3-647*x*y^2*z
    + 1062*x*y*z^2-822*x*z^3+272*y^4-671*y^3*z
    + 922*y^2*z^2-940*y*z^3+480*z^4
def t2M12w {R:Type*} [CommRing R] (x y z:R):R :=
  -48*x^2*y*z+188*x^2*z^2+48*x*y^3-314*x*y^2*z
    + 117*x*y*z^2-410*x*z^3+272*y^4-42*y^3*z
    - 319*y^2*z^2+426*y*z^3+66*z^4
def t2ChowW {R:Type*} [CommRing R] (a b c x y z:R):R :=
  a^3*t2DenW x y z+a^2*b*t2E1yw x y z+a^2*c*t2E1w x y z
    + a*b^2*t2E2yw x y z+a*c^2*t2E2w x y z+a*b*c*t2M11w x y z
    + b^3*t2E3yw x y z+b^2*c*t2M12w x y z+b*c^2*t2M21w x y z
    + c^3*t2E3w x y z
theorem t2DenW_homog {R:Type*} [CommRing R] (t x y z:R) :
    t2DenW (t*x) (t*y) (t*z)=t^4*t2DenW x y z:=by simp only[t2DenW];ring
theorem t2DenW_f7_ne_zero:∀ x y z:ZMod 7,(x≠0\/y≠0\/z≠0)->qfPoly x y z=0->t2DenW x y z≠0:=by decide
theorem t2DenW_ne_zero_of_rat (x y z:ℚ) (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0) :
    t2DenW x y z≠0:=by
  obtain ⟨xi,yi,zi,hQi,hred,hpt⟩:=Stage2.exists_primitive_pt (R:=ℤ) (K:=ℚ)
    (Int.castRingHom (ZMod 7)) (mkPt x y z hne hQ)
  rcases mkPt_eq_iff.mp hpt with ⟨c,hc,hx,hy,hz⟩;intro h0
  change x=c*(xi:ℚ) at hx;change y=c*(yi:ℚ) at hy;change z=c*(zi:ℚ) at hz;have h0i:t2DenW (xi:ℚ) (yi:ℚ) (zi:ℚ)=0 :=
    (mul_eq_zero.mp (by rw[←t2DenW_homog,←hx,←hy,←hz,h0])).resolve_left (pow_ne_zero 4 hc)
  have h0z:t2DenW xi yi zi=0:=Int.cast_injective (α:=ℚ) (by simpa[t2DenW] using h0i)
  exact t2DenW_f7_ne_zero _ _ _ hred
    (by simpa[qfPoly,map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg (Int.castRingHom (ZMod 7)) hQi)
    (by simpa[t2DenW,map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg (Int.castRingHom (ZMod 7)) h0z)
def t2M11wQ {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):Q3 S :=
  mkQ3Deg4 ops ctx 0 0 194 (-1512) 1828 1672 (-5210) 6780 (-5256) 1462 (-3290) 4864 (-4844) 2960
def t2M21wQ {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):Q3 S :=
  mkQ3Deg4 ops ctx 0 0 0 (-208) 264 208 (-647) 1062 (-822) 272 (-671) 922 (-940) 480
def t2M12wQ {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):Q3 S :=
  mkQ3Deg4 ops ctx 0 0 0 (-48) 188 48 (-314) 117 (-410) 272 (-42) (-319) 426 66
def t2MCol {R:Type*} [CommRing R] (a b c x y z:R):Matrix (Fin 3) (Fin 3) R :=
  let d:=t2Den x y z;let e1:=t2E1z x y z;let e2:=t2E2z x y z;let e3:=t2E3z x y z;let p0:=t2P0 x y z;let p1:=t2P1 x y z;let p2:=t2P2 x y z;let p3:=t2P3 x y z;let ab:=a+b;let ac:=a+c
  !![a*p3-ab*p0,-ab*e3*p2,ac*d*e3*p3-ab*(d*e3*p1+e1*e3*p2);
     ac*p3-ab*p1,a*d*p3-ab*(d*p0-e2*p2),-ac*d*e2*p3+ab*(d*e2*p1-d*e3*p2+e1*e2*p2);
     -ab*p2,ac*d*p3-ab*(d*p1+e1*p2),a*d^2*p3+ac*d*e1*p3-ab*(d^2*p0+d*e1*p1-d*e2*p2+e1^2*p2)]
def q3Det3 {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S)
    (m00 m01 m02 m10 m11 m12 m20 m21 m22:Q3 S):Q3 S :=
  let mul:=Q3.qMul ops ctx;let sub:=Q3.qSub ops;let add:=Q3.qAdd ops
  add (sub (mul m00 (sub (mul m11 m22) (mul m12 m21))) (mul m01 (sub (mul m10 m22) (mul m12 m20))))
      (mul m02 (sub (mul m10 m21) (mul m11 m20)))
lemma hasPow10_q3Det3 {e0 e1 e2:ℕ} {m00 m01 m02 m10 m11 m12 m20 m21 m22:Q3 (Polynomial ℤ)}
    (h00:Q3.HasPow10 e0 m00) (h10:Q3.HasPow10 e0 m10) (h20:Q3.HasPow10 e0 m20)
    (h01:Q3.HasPow10 e1 m01) (h11:Q3.HasPow10 e1 m11) (h21:Q3.HasPow10 e1 m21)
    (h02:Q3.HasPow10 e2 m02) (h12:Q3.HasPow10 e2 m12) (h22:Q3.HasPow10 e2 m22) :
    Q3.HasPow10 (e0+e1+e2+7) (q3Det3 pOps pCtx m00 m01 m02 m10 m11 m12 m20 m21 m22):=by
  dsimp only[q3Det3];have t0:Q3.HasPow10 (e0+e1+e2+5) _:=(h00.qMul ((h11.qMul h22).qSub (h12.qMul h21))).mono (by omega)
  have t1:Q3.HasPow10 (e0+e1+e2+5) _:=(h01.qMul ((h10.qMul h22).qSub (h12.qMul h20))).mono (by omega)
  have t2:Q3.HasPow10 (e0+e1+e2+5) _:=(h02.qMul ((h10.qMul h21).qSub (h11.qMul h20))).mono (by omega)
  exact ((t0.qSub t1).qAdd t2).mono (by omega)
private def t2MColDetQ {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S) (a b c:ℤ):Q3 S :=
  let add:=Q3.qAdd ops;let sub:=Q3.qSub ops;let mul:=Q3.qMul ops ctx;let sc:=Q3.qScale ops;let d:=t2DenQ ops ctx;let e1:=t2E1zQ ops ctx;let e2:=t2E2zQ ops ctx;let e3:=t2E3zQ ops ctx;let p0:=t2P0Q ops ctx;let p1:=t2P1Q ops ctx;let p2:=t2P2Q ops ctx;let p3:=t2P3Q ops ctx;let ab:=a+b;let ac:=a+c
  q3Det3 ops ctx
    (sub (sc a p3) (sc ab p0)) (sc (-ab) (mul e3 p2))
    (sub (sc ac (mul (mul d e3) p3)) (sc ab (add (mul (mul d e3) p1) (mul (mul e1 e3) p2))))
    (sub (sc ac p3) (sc ab p1)) (sub (sc a (mul d p3)) (sc ab (sub (mul d p0) (mul e2 p2))))
    (add (sc (-ac) (mul (mul d e2) p3)) (sc ab (add (sub (mul (mul d e2) p1) (mul (mul d e3) p2)) (mul (mul e1 e2) p2))))
    (sc (-ab) p2) (sub (sc ac (mul d p3)) (sc ab (add (mul d p1) (mul e1 p2))))
    (sub (add (sc a (mul (mul d d) p3)) (sc ac (mul (mul d e1) p3)))
      (sc ab (add (sub (add (mul (mul d d) p0) (mul (mul d e1) p1)) (mul (mul d e2) p2)) (mul (mul e1 e1) p2))))
private def t2ChowWQ {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S) (a b c:ℤ):Q3 S :=
  let add:=Q3.qAdd ops;let sc:=Q3.qScale ops
  add (add (add (add (sc (a ^ 3) (t2DenWQ ops ctx)) (sc (a ^ 2 * b) (t2E1ywQ ops ctx)))
                (add (sc (a^2*c) (t2E1wQ ops ctx)) (sc (a*b^2) (t2E2ywQ ops ctx))))
           (add (add (sc (a*c^2) (t2E2wQ ops ctx)) (sc (a*b*c) (t2M11wQ ops ctx)))
                (add (sc (b^3) (t2E3ywQ ops ctx)) (sc (b^2*c) (t2M12wQ ops ctx)))))
      (add (sc (b*c^2) (t2M21wQ ops ctx)) (sc (c^3) (t2E3wQ ops ctx)))
private def t2ChowWDiffQ {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S) (a b c:ℤ):Q3 S :=
  Q3.qSub ops (Q3.qMul ops ctx (t2MColDetQ ops ctx a b c) (t2DenWQ ops ctx))
    (Q3.qMul ops ctx (t2MColDetQ ops ctx 1 0 0) (t2ChowWQ ops ctx a b c))
private lemma map_t2ChowWDiffQ {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S) (a b c:ℤ) :
    Q3.map φ (t2ChowWDiffQ ops₁ ctx a b c)=t2ChowWDiffQ ops₂ (Q3.mapCtx φ ctx) a b c:=by
  simp only[t2ChowWDiffQ,t2MColDetQ,q3Det3,t2ChowWQ,t2DenQ,t2E1zQ,t2E2zQ,t2E3zQ,t2P0Q,t2P1Q,t2P2Q,t2P3Q,t2DenWQ,t2E1wQ,t2E2wQ,t2E3wQ,t2E1ywQ,t2E2ywQ,t2E3ywQ,t2M11wQ,t2M21wQ,t2M12wQ,Q3.map_qAdd hφ,Q3.map_qSub hφ,Q3.map_qMul hφ,Q3.map_qScale hφ,map_mkQ3Deg3 hφ,map_mkQ3Deg4 hφ]
private lemma hasPow10_t2W_all :
    Q3.HasPow10 6 (t2DenWQ pOps pCtx)/\Q3.HasPow10 6 (t2E1wQ pOps pCtx)/\Q3.HasPow10 6 (t2E2wQ pOps pCtx)/\Q3.HasPow10 6 (t2E3wQ pOps pCtx)/\Q3.HasPow10 6 (t2E1ywQ pOps pCtx)/\Q3.HasPow10 6 (t2E2ywQ pOps pCtx)/\Q3.HasPow10 6 (t2E3ywQ pOps pCtx)/\Q3.HasPow10 6 (t2M11wQ pOps pCtx)/\Q3.HasPow10 6 (t2M21wQ pOps pCtx)/\Q3.HasPow10 6 (t2M12wQ pOps pCtx):=by
  dsimp only[t2DenWQ,t2E1wQ,t2E2wQ,t2E3wQ,t2E1ywQ,t2E2ywQ,t2E3ywQ,t2M11wQ,t2M21wQ,t2M12wQ]
  refine ⟨(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide),(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide),(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide),(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide),(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide),(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide),(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide),
    (hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide),(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide),(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)⟩
private lemma hasPow10_t2MColDetQ (a b c:ℤ) (ha:a.natAbs<= 1) (hb:b.natAbs<= 1) (hc:c.natAbs<= 1) :
    Q3.HasPow10 53 (t2MColDetQ pOps pCtx a b c):=by
  have hd:=hasPow10_t2DenQ.mono (show 4<= 5 by omega)
  have he1:=hasPow10_t2E1zQ.mono (show 4<= 5 by omega)
  have he2:=hasPow10_t2E2zQ.mono (show 4<= 5 by omega)
  have he3:=hasPow10_t2E3zQ.mono (show 4<= 5 by omega)
  have hp0:Q3.HasPow10 5 (t2P0Q pOps pCtx):=(hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
  have hp1:Q3.HasPow10 5 (t2P1Q pOps pCtx):=(hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
  have hp2:Q3.HasPow10 5 (t2P2Q pOps pCtx):=(hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
  have hp3:=hasPow10_t2P3Q.mono (show 4<= 5 by omega)
  have ha1:a.natAbs<= 10^1:=by omega
  have hab:(a+b).natAbs<= 10^1:=by omega
  have hnab:(-(a+b)).natAbs<= 10^1:=by omega
  have hac:(a+c).natAbs<= 10^1:=by omega
  have hnac:(-(a+c)).natAbs<= 10^1:=by omega
  have hL:∀ {u v:ℕ} {q:Q3 (Polynomial ℤ)},Q3.HasPow10 u q->u<= v->Q3.HasPow10 v q:=fun h huv=>h.mono huv
  have c00:Q3.HasPow10 7 _:=(hp3.qScale a ha1).qSub (hp0.qScale (a+b) hab);have c10:Q3.HasPow10 7 _:=(hp3.qScale (a+c) hac).qSub (hp1.qScale (a+b) hab);have c20:Q3.HasPow10 7 _:=hL (hp2.qScale (-(a+b)) hnab) (by omega)
  have c01:Q3.HasPow10 15 _:=hL ((he3.qMul hp2).qScale (-(a+b)) hnab) (by omega)
  have c11:Q3.HasPow10 15 _:=(hL ((hd.qMul hp3).qScale a ha1) (by omega:13<= 14)).qSub
    (((hd.qMul hp0).qSub (he2.qMul hp2)).qScale (a+b) hab)
  have c21:Q3.HasPow10 15 _:=(hL ((hd.qMul hp3).qScale (a+c) hac) (by omega:13<= 14)).qSub
    (((hd.qMul hp1).qAdd (he1.qMul hp2)).qScale (a+b) hab)
  have c02:Q3.HasPow10 24 _:=(hL (((hd.qMul he3).qMul hp3).qScale (a+c) hac) (by omega:20<= 23)).qSub
    (hL ((((hd.qMul he3).qMul hp1).qAdd ((he1.qMul he3).qMul hp2)).qScale (a+b) hab) (by omega:21<= 23))
  have c12:Q3.HasPow10 24 _:=(hL (((hd.qMul he2).qMul hp3).qScale (-(a+c)) hnac) (by omega:20<= 23)).qAdd
    (hL (((((hd.qMul he2).qMul hp1).qSub ((hd.qMul he3).qMul hp2)).qAdd (hL ((he1.qMul he2).qMul hp2) (by omega:19<= 20))).qScale (a+b) hab) (by omega:22<= 23))
  have c22:Q3.HasPow10 24 _:=(hL ((((hd.qMul hd).qMul hp3).qScale a ha1).qAdd (((hd.qMul he1).qMul hp3).qScale (a+c) hac)) (by omega:21<= 23)).qSub
    (hL ((((((hd.qMul hd).qMul hp0).qAdd ((hd.qMul he1).qMul hp1)).qSub (hL ((hd.qMul he2).qMul hp2) (by omega:19<= 20))).qAdd
      (hL ((he1.qMul he1).qMul hp2) (by omega:19<= 21))).qScale (a+b) hab) (by omega:23<= 23))
  exact hL (hasPow10_q3Det3 c00 c10 c20 c01 c11 c21 c02 c12 c22) (by omega)
private def checkT2ChowW9:Bool :=
  let pts:List (ℤ × ℤ × ℤ) :=
    [(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1),(1,1,1)]
  let ctx:=Q3.mkCtx zOps (Int.ofNat (Nat.pow 10 66))
  pts.all fun (a,b,c)=>t2ChowWDiffQ zOps ctx a b c == Q3.zero zOps
private theorem checkT2ChowW9_true:checkT2ChowW9=true:=by decide +kernel
def IsLin3 {F:Type*} [CommRing F] (f:F->F->F->F):Prop :=
  ∃ α β γ:F,∀ a b c,f a b c=α*a+β*b+γ*c
private def IsCubic3 {F:Type*} [CommRing F] (f:F->F->F->F):Prop :=
  ∃ c300 c210 c201 c120 c111 c102 c030 c021 c012 c003:F,∀ a b c,f a b c=c300*a^3+c210*a^2*b+c201*a^2*c+c120*a*b^2+c111*a*b*c+c102*a*c^2+c030*b^3+c021*b^2*c+c012*b*c^2+c003*c^3
private lemma isCubic3_mul_lin3 {F:Type*} [CommRing F] {f g h:F->F->F->F}
    (hf:IsLin3 f) (hg:IsLin3 g) (hh:IsLin3 h) :
    IsCubic3 (fun a b c=>f a b c*(g a b c*h a b c)):=by
  rcases hf with ⟨a1,b1,c1,hf⟩;rcases hg with ⟨a2,b2,c2,hg⟩;rcases hh with ⟨a3,b3,c3,hh⟩
  refine ⟨a1*a2*a3,a1*a2*b3+a1*b2*a3+b1*a2*a3,a1*a2*c3+a1*c2*a3+c1*a2*a3,a1*b2*b3+b1*a2*b3+b1*b2*a3,a1*b2*c3+a1*c2*b3+b1*a2*c3+b1*c2*a3+c1*a2*b3+c1*b2*a3,a1*c2*c3+c1*a2*c3+c1*c2*a3,b1*b2*b3,b1*b2*c3+b1*c2*b3+c1*b2*b3,b1*c2*c3+c1*b2*c3+c1*c2*b3,c1*c2*c3,fun a b c=>by dsimp only;rw[hf,hg,hh];ring⟩
private lemma isCubic3_add {F:Type*} [CommRing F] {f g:F->F->F->F}
    (hf:IsCubic3 f) (hg:IsCubic3 g):IsCubic3 (fun a b c=>f a b c+g a b c):=by
  rcases hf with ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,hf⟩;rcases hg with ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,hg⟩
  exact ⟨u0+v0,u1+v1,u2+v2,u3+v3,u4+v4,u5+v5,u6+v6,u7+v7,u8+v8,u9+v9,fun a b c=>by dsimp only;rw[hf,hg];ring⟩
private lemma isCubic3_sub {F:Type*} [CommRing F] {f g:F->F->F->F}
    (hf:IsCubic3 f) (hg:IsCubic3 g):IsCubic3 (fun a b c=>f a b c-g a b c):=by
  rcases hf with ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,hf⟩;rcases hg with ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,hg⟩
  exact ⟨u0-v0,u1-v1,u2-v2,u3-v3,u4-v4,u5-v5,u6-v6,u7-v7,u8-v8,u9-v9,fun a b c=>by dsimp only;rw[hf,hg];ring⟩
private lemma isCubic3_mul_const {F:Type*} [CommRing F] {f:F->F->F->F} (k:F)
    (hf:IsCubic3 f):IsCubic3 (fun a b c=>f a b c*k):=by
  rcases hf with ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,hf⟩
  exact ⟨u0*k,u1*k,u2*k,u3*k,u4*k,u5*k,u6*k,u7*k,u8*k,u9*k,fun a b c=>by dsimp only;rw[hf];ring⟩
private lemma isCubic3_eq_zero_of_pts {F:Type*} [Field F] [CharZero F] {f:F->F->F->F}
    (hf:IsCubic3 f) (h100:f 1 0 0=0) (h010:f 0 1 0=0) (h001:f 0 0 1=0)
    (h110:f 1 1 0=0) (h1m0:f 1 (-1) 0=0) (h101:f 1 0 1=0) (h10m:f 1 0 (-1)=0)
    (h011:f 0 1 1=0) (h01m:f 0 1 (-1)=0) (h111:f 1 1 1=0) (a b c:F):f a b c=0:=by
  rcases hf with ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,hf⟩
  have hinterp:2*f a b c =
      (2*a^3-2*a*b^2-2*a*c^2+2*a*b*c)*f 1 0 0+(2*b^3-2*a^2*b-2*b*c^2+2*a*b*c)*f 0 1 0+(2*c^3-2*a^2*c-2*b^2*c+2*a*b*c)*f 0 0 1+(a^2*b+a*b^2-2*a*b*c)*f 1 1 0+(a*b^2-a^2*b)*f 1 (-1) 0+(a^2*c+a*c^2-2*a*b*c)*f 1 0 1+(a*c^2-a^2*c)*f 1 0 (-1)+(b^2*c+b*c^2-2*a*b*c)*f 0 1 1+(b*c^2-b^2*c)*f 0 1 (-1) +
      (2*a*b*c)*f 1 1 1:=by simp only[hf];ring
  rw[h100,h010,h001,h110,h1m0,h101,h10m,h011,h01m,h111] at hinterp;simp only[mul_zero,add_zero] at hinterp;exact (mul_eq_zero.mp hinterp).resolve_left (by norm_num)
private lemma eval_t2M11wQ {R:Type*} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) :
    Q3.eval (t2M11wQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x=t2M11w x y 1:=by
  rw[t2M11wQ,eval_mkQ3Deg4 hQ];simp only[t2M11w];ring
private lemma eval_t2M21wQ {R:Type*} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) :
    Q3.eval (t2M21wQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x=t2M21w x y 1:=by
  rw[t2M21wQ,eval_mkQ3Deg4 hQ];simp only[t2M21w];ring
private lemma eval_t2M12wQ {R:Type*} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) :
    Q3.eval (t2M12wQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x=t2M12w x y 1:=by
  rw[t2M12wQ,eval_mkQ3Deg4 hQ];simp only[t2M12w];ring
private lemma eval_t2MColDetQ_aux {R:Type*} [CommRing R] (a b c d e1 e2 e3 p0 p1 p2 p3:R) :
    let ab:=a+b;let ac:=a+c;let m00:=a*p3-ab*p0;let m01:=-ab*(e3*p2);let m02:=ac*(d*e3*p3)-ab*(d*e3*p1+e1*e3*p2);let m10:=ac*p3-ab*p1;let m11:=a*(d*p3)-ab*(d*p0-e2*p2);let m12:=-ac*(d*e2*p3)+ab*(d*e2*p1-d*e3*p2+e1*e2*p2);let m20:=-ab*p2;let m21:=ac*(d*p3)-ab*(d*p1+e1*p2)
    let m22:=(a*(d*d*p3)+ac*(d*e1*p3))-ab*(d*d*p0+d*e1*p1-d*e2*p2+e1*e1*p2)
    (m00*(m11*m22-m12*m21)-m01*(m10*m22-m12*m20))+m02*(m10*m21-m11*m20) =
    (!![a*p3-ab*p0,-ab*e3*p2,ac*d*e3*p3-ab*(d*e3*p1+e1*e3*p2);
        ac*p3-ab*p1,a*d*p3-ab*(d*p0-e2*p2),-ac*d*e2*p3+ab*(d*e2*p1-d*e3*p2+e1*e2*p2);
        -ab*p2,ac*d*p3-ab*(d*p1+e1*p2),a*d^2*p3+ac*d*e1*p3-ab*(d^2*p0+d*e1*p1-d*e2*p2+e1^2*p2)] :
      Matrix (Fin 3) (Fin 3) R).det:=by
  dsimp only;rw[Matrix.det_fin_three];simp only[Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons];ring
private lemma eval_t2MColDetQ {R:Type*} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) (a b c:ℤ) :
    Q3.eval (t2MColDetQ (ringOps R) (Q3.mkCtx (ringOps R) y) a b c) x =
      (t2MCol (a:R) (b:R) (c:R) x y 1).det:=by
  simp only[t2MColDetQ,q3Det3,Q3.eval_qSub,Q3.eval_qAdd,Q3.eval_qMul hQ,Q3.eval_qScale,eval_t2DenQ hQ,eval_t2E1zQ hQ,eval_t2E2zQ hQ,eval_t2E3zQ hQ,eval_t2P0Q hQ,eval_t2P1Q hQ,eval_t2P2Q hQ,eval_t2P3Q hQ,Int.cast_add,Int.cast_neg];exact eval_t2MColDetQ_aux (a:R) (b:R) (c:R) (t2Den x y 1) (t2E1z x y 1) (t2E2z x y 1)
    (t2E3z x y 1) (t2P0 x y 1) (t2P1 x y 1) (t2P2 x y 1) (t2P3 x y 1)
private lemma eval_t2ChowWQ {R:Type*} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) (a b c:ℤ) :
    Q3.eval (t2ChowWQ (ringOps R) (Q3.mkCtx (ringOps R) y) a b c) x =
      t2ChowW (a:R) (b:R) (c:R) x y 1:=by
  simp only[t2ChowWQ,Q3.eval_qAdd,Q3.eval_qScale,eval_t2DenWQ hQ,eval_t2E1wQ hQ,eval_t2E2wQ hQ,eval_t2E3wQ hQ,eval_t2E1ywQ hQ,eval_t2E2ywQ hQ,eval_t2E3ywQ hQ,eval_t2M11wQ hQ,eval_t2M21wQ hQ,eval_t2M12wQ hQ,Int.cast_pow,Int.cast_mul];dsimp only[t2ChowW];ring
theorem t2_chowW_det_eq_aff {F:Type*} [Field F] [CharZero F] {x y:F} (hQ:qfPoly x y 1=0)
    (a b c:F) :
    (t2MCol a b c x y 1).det*t2DenW x y 1=(t2MCol 1 0 0 x y 1).det*t2ChowW a b c x y 1:=by
  let Δ (u v w:F):F :=
    (t2MCol u v w x y 1).det*t2DenW x y 1-(t2MCol 1 0 0 x y 1).det*t2ChowW u v w x y 1
  suffices hΔ:Δ a b c=0 from sub_eq_zero.mp hΔ
  have hpt_z:∀ (ai bi ci:ℤ),ai.natAbs<= 1->bi.natAbs<= 1->ci.natAbs<= 1->(t2ChowWDiffQ zOps (Q3.mkCtx zOps (Int.ofNat (Nat.pow 10 66))) ai bi ci == Q3.zero zOps)=true->Δ (ai:F) (bi:F) (ci:F)=0:=by
    intro ai bi ci ha hb hc hchk;have hpow:Q3.HasPow10 66 (t2ChowWDiffQ pOps pCtx ai bi ci):=by
      rcases hasPow10_t2W_all with ⟨hW,h1,h2,h3,h1y,h2y,h3y,h11,h21,h12⟩
      have hsc1:∀ k:ℤ,k.natAbs<= 1->∀ {q:Q3 (Polynomial ℤ)},Q3.HasPow10 6 q->Q3.HasPow10 6 (Q3.qScale pOps k q):=fun k hk _ hq=>by
        simpa using hq.qScale k (show k.natAbs<= 10^0 by omega)
      have hp1:∀ {n:ℤ} (k:ℕ),n.natAbs<= 1->(n^k).natAbs<= 1:=fun {n} k hn=>by
        rw[Int.natAbs_pow];simpa using Nat.pow_le_pow_left hn k
      have hm1:∀ {m n:ℤ},m.natAbs<= 1->n.natAbs<= 1->(m*n).natAbs<= 1:=fun hm hn=>by
        rw[Int.natAbs_mul];simpa using Nat.mul_le_mul hm hn
      have hC:Q3.HasPow10 10 (t2ChowWQ pOps pCtx ai bi ci):=by
        dsimp only[t2ChowWQ];have t1:=(hsc1 (ai^3) (hp1 3 ha) hW).qAdd (hsc1 (ai^2*bi) (hm1 (hp1 2 ha) hb) h1y);have t2:=(hsc1 (ai^2*ci) (hm1 (hp1 2 ha) hc) h1).qAdd (hsc1 (ai*bi^2) (hm1 ha (hp1 2 hb)) h2y);have t3:=(hsc1 (ai*ci^2) (hm1 ha (hp1 2 hc)) h2).qAdd (hsc1 (ai*bi*ci) (hm1 (hm1 ha hb) hc) h11);have t4:=(hsc1 (bi^3) (hp1 3 hb) h3y).qAdd (hsc1 (bi^2*ci) (hm1 (hp1 2 hb) hc) h12)
        have t5:=(hsc1 (bi*ci^2) (hm1 hb (hp1 2 hc)) h21).qAdd (hsc1 (ci^3) (hp1 3 hc) h3);exact (((t1.qAdd t2).qAdd (t3.qAdd t4)).qAdd (t5.mono (show 7<= 9 by omega))).mono (show 10<= 10 by omega)
      exact (((hasPow10_t2MColDetQ ai bi ci ha hb hc).qMul hW).mono (show 61<= 65 by omega)).qSub
        ((hasPow10_t2MColDetQ 1 0 0 (by omega) (by omega) (by omega)).qMul hC)
    have hp0:=Q3.poly_eq_zero_of_kronecker _ (fun k=>t2ChowWDiffQ zOps (Q3.mkCtx zOps k) ai bi ci)
      (fun k=>by
        have hm:=map_t2ChowWDiffQ (ringOpsHom_evalZ k) pCtx ai bi ci;have hctx:Q3.mapCtx (Polynomial.evalRingHom k) pCtx=Q3.mkCtx zOps k:=by
          simpa using Q3.mapCtx_mkCtx (ringOpsHom_evalZ k) Polynomial.X
        rwa[hctx] at hm) 66 hpow hchk
    let φ:=Polynomial.eval₂RingHom (Int.castRingHom F) y;have hm:=map_t2ChowWDiffQ (ringOpsHom_of_ringHom φ) pCtx ai bi ci;have hctx:Q3.mapCtx φ pCtx=Q3.mkCtx (ringOps F) y:=by
      simpa[φ] using Q3.mapCtx_mkCtx (ringOpsHom_of_ringHom φ) Polynomial.X
    rw[hp0,hctx,Q3.map_zero (ringOpsHom_of_ringHom φ)] at hm;have hev:Q3.eval (t2ChowWDiffQ (ringOps F) (Q3.mkCtx (ringOps F) y) ai bi ci) x=Δ ai bi ci:=by
      rw[t2ChowWDiffQ,Q3.eval_qSub,Q3.eval_qMul hQ,Q3.eval_qMul hQ,eval_t2MColDetQ hQ ai bi ci,eval_t2DenWQ hQ,eval_t2MColDetQ hQ 1 0 0,eval_t2ChowWQ hQ ai bi ci];simp only[Δ,Int.cast_one,Int.cast_zero]
    rw[←hm,Q3.eval_zero] at hev;exact hev.symm
  have h9:=checkT2ChowW9_true;simp only[checkT2ChowW9,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at h9;have hlin:∀ i j:Fin 3,IsLin3 (fun u v w=>t2MCol u v w x y 1 i j):=by
    intro i j;set d:=t2Den x y 1;set e1:=t2E1z x y 1;set e2:=t2E2z x y 1;set e3:=t2E3z x y 1;set p0:=t2P0 x y 1;set p1:=t2P1 x y 1;set p2:=t2P2 x y 1;set p3:=t2P3 x y 1
    fin_cases i <;> fin_cases j
    · exact ⟨p3-p0,-p0,0,fun u v w=>by dsimp[t2MCol];ring⟩
    · exact ⟨-e3*p2,-e3*p2,0,fun u v w=>by dsimp[t2MCol];ring⟩
    · exact ⟨d*e3*p3-(d*e3*p1+e1*e3*p2),-(d*e3*p1+e1*e3*p2),d*e3*p3,fun u v w=>by dsimp[t2MCol];ring⟩
    · exact ⟨p3-p1,-p1,p3,fun u v w=>by dsimp[t2MCol];ring⟩
    · exact ⟨d*p3-(d*p0-e2*p2),-(d*p0-e2*p2),0,fun u v w=>by dsimp[t2MCol];ring⟩
    · exact ⟨-d*e2*p3+(d*e2*p1-d*e3*p2+e1*e2*p2),d*e2*p1-d*e3*p2+e1*e2*p2,-d*e2*p3,fun u v w=>by dsimp[t2MCol];ring⟩
    · exact ⟨-p2,-p2,0,fun u v w=>by dsimp[t2MCol];ring⟩
    · exact ⟨d*p3-(d*p1+e1*p2),-(d*p1+e1*p2),d*p3,fun u v w=>by dsimp[t2MCol];ring⟩
    · exact ⟨d^2*p3+d*e1*p3-(d^2*p0+d*e1*p1-d*e2*p2+e1^2*p2),-(d^2*p0+d*e1*p1-d*e2*p2+e1^2*p2),d*e1*p3,fun u v w=>by dsimp[t2MCol];ring⟩
  have hdet_cub:IsCubic3 (fun u v w=>(t2MCol u v w x y 1).det):=by
    have hdet_eq:∀ u v w,(t2MCol u v w x y 1).det =
        t2MCol u v w x y 1 0 0*(t2MCol u v w x y 1 1 1*t2MCol u v w x y 1 2 2)-t2MCol u v w x y 1 0 0*(t2MCol u v w x y 1 1 2*t2MCol u v w x y 1 2 1)-t2MCol u v w x y 1 0 1*(t2MCol u v w x y 1 1 0*t2MCol u v w x y 1 2 2)+t2MCol u v w x y 1 0 1*(t2MCol u v w x y 1 1 2*t2MCol u v w x y 1 2 0)+t2MCol u v w x y 1 0 2*(t2MCol u v w x y 1 1 0*t2MCol u v w x y 1 2 1)-t2MCol u v w x y 1 0 2*(t2MCol u v w x y 1 1 1*t2MCol u v w x y 1 2 0):=fun u v w=>by
      rw[Matrix.det_fin_three];ring
    simp_rw[hdet_eq];exact isCubic3_sub (isCubic3_add (isCubic3_add (isCubic3_sub (isCubic3_sub
      (isCubic3_mul_lin3 (hlin 0 0) (hlin 1 1) (hlin 2 2))
      (isCubic3_mul_lin3 (hlin 0 0) (hlin 1 2) (hlin 2 1)))
      (isCubic3_mul_lin3 (hlin 0 1) (hlin 1 0) (hlin 2 2)))
      (isCubic3_mul_lin3 (hlin 0 1) (hlin 1 2) (hlin 2 0)))
      (isCubic3_mul_lin3 (hlin 0 2) (hlin 1 0) (hlin 2 1)))
      (isCubic3_mul_lin3 (hlin 0 2) (hlin 1 1) (hlin 2 0))
  have hchow_cub:IsCubic3 (fun u v w=>t2ChowW u v w x y 1) :=
    ⟨t2DenW x y 1,t2E1yw x y 1,t2E1w x y 1,t2E2yw x y 1,t2M11w x y 1,t2E2w x y 1,t2E3yw x y 1,t2M12w x y 1,t2M21w x y 1,t2E3w x y 1,fun u v w=>by simp only[t2ChowW];ring⟩
  have hΔ_cub:IsCubic3 Δ:=isCubic3_sub (isCubic3_mul_const _ hdet_cub)
    (by simpa only[mul_comm] using isCubic3_mul_const ((t2MCol 1 0 0 x y 1).det) hchow_cub)
  exact isCubic3_eq_zero_of_pts hΔ_cub
    (by dsimp only[Δ,t2ChowW];ring)
    (by have:=hpt_z 0 1 0 (by omega) (by omega) (by omega) h9.1;simpa only[Int.cast_zero,Int.cast_one] using this)
    (by have:=hpt_z 0 0 1 (by omega) (by omega) (by omega) h9.2.1;simpa only[Int.cast_zero,Int.cast_one] using this)
    (by have:=hpt_z 1 1 0 (by omega) (by omega) (by omega) h9.2.2.1;simpa only[Int.cast_zero,Int.cast_one] using this)
    (by have:=hpt_z 1 (-1) 0 (by omega) (by omega) (by omega) h9.2.2.2.1;simpa only[Int.cast_zero,Int.cast_one,Int.cast_neg] using this)
    (by have:=hpt_z 1 0 1 (by omega) (by omega) (by omega) h9.2.2.2.2.1;simpa only[Int.cast_zero,Int.cast_one] using this)
    (by have:=hpt_z 1 0 (-1) (by omega) (by omega) (by omega) h9.2.2.2.2.2.1;simpa only[Int.cast_zero,Int.cast_one,Int.cast_neg] using this)
    (by have:=hpt_z 0 1 1 (by omega) (by omega) (by omega) h9.2.2.2.2.2.2.1;simpa only[Int.cast_zero,Int.cast_one] using this)
    (by have:=hpt_z 0 1 (-1) (by omega) (by omega) (by omega) h9.2.2.2.2.2.2.2.1;simpa only[Int.cast_zero,Int.cast_one,Int.cast_neg] using this)
    (by have:=hpt_z 1 1 1 (by omega) (by omega) (by omega) h9.2.2.2.2.2.2.2.2;simpa only[Int.cast_one] using this) a b c
def q3Norm {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S) (a:Q3 S):S :=
  let a1:=Q3.qMul ops ctx a (Q3.varX ops);let a2:=Q3.qMul ops ctx a (Q3.varX2 ops);let add:=ops.add;let sub:=ops.sub;let mul:=ops.mul
  add (sub (mul a.c0 (sub (mul a1.c1 a2.c2) (mul a2.c1 a1.c2)))
           (mul a1.c0 (sub (mul a.c1 a2.c2) (mul a2.c1 a.c2))))
      (mul a2.c0 (sub (mul a.c1 a1.c2) (mul a1.c1 a.c2)))
theorem map_q3Norm {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S) (a:Q3 S) :
    φ (q3Norm ops₁ ctx a)=q3Norm ops₂ (Q3.mapCtx φ ctx) (Q3.map φ a):=by
  have h1:Q3.map φ (Q3.qMul ops₁ ctx a (Q3.varX ops₁))=Q3.qMul ops₂ (Q3.mapCtx φ ctx) (Q3.map φ a) (Q3.varX ops₂):=by
    rw[Q3.map_qMul hφ,Q3.map_varX hφ]
  have h2:Q3.map φ (Q3.qMul ops₁ ctx a (Q3.varX2 ops₁))=Q3.qMul ops₂ (Q3.mapCtx φ ctx) (Q3.map φ a) (Q3.varX2 ops₂):=by
    rw[Q3.map_qMul hφ,Q3.map_varX2 hφ]
  dsimp only[q3Norm];rw[hφ.map_add,hφ.map_sub,hφ.map_mul,hφ.map_mul,hφ.map_mul,hφ.map_sub,hφ.map_sub,hφ.map_sub,hφ.map_mul,hφ.map_mul,hφ.map_mul,hφ.map_mul,hφ.map_mul,hφ.map_mul];have hc0:∀ u:Q3 S,φ u.c0=(Q3.map φ u).c0:=fun _=>rfl
  have hc1:∀ u:Q3 S,φ u.c1=(Q3.map φ u).c1:=fun _=>rfl
  have hc2:∀ u:Q3 S,φ u.c2=(Q3.map φ u).c2:=fun _=>rfl
  simp only[hc0,hc1,hc2,h1,h2]
theorem q3Norm_eq_zero_of_eval_eq_zero {R:Type u} [CommRing R] {x y:R}
    (hQ:qfPoly x y 1=0) (a:Q3 R) (hev:Q3.eval a x=0) :
    q3Norm (ringOps R) (Q3.mkCtx (ringOps R) y) a=0:=by
  let a1:=Q3.qMul (ringOps R) (Q3.mkCtx (ringOps R) y) a (Q3.varX (ringOps R));let a2:=Q3.qMul (ringOps R) (Q3.mkCtx (ringOps R) y) a (Q3.varX2 (ringOps R));have h0:a.c0+a.c1*x+a.c2*x^2=0:=hev;have h1:a1.c0+a1.c1*x+a1.c2*x^2=0:=by
    change Q3.eval a1 x=0;rw[Q3.eval_qMul hQ,Q3.eval_varX,hev,zero_mul]
  have h2:a2.c0+a2.c1*x+a2.c2*x^2=0:=by
    change Q3.eval a2 x=0;rw[Q3.eval_qMul hQ,Q3.eval_varX2,hev,zero_mul]
  change a.c0*(a1.c1*a2.c2-a2.c1*a1.c2)-a1.c0*(a.c1*a2.c2-a2.c1*a.c2)+a2.c0*(a.c1*a1.c2-a1.c1*a.c2)=0;linear_combination (a1.c1*a2.c2-a2.c1*a1.c2)*h0
    - (a.c1*a2.c2-a2.c1*a.c2)*h1+(a.c1*a1.c2-a1.c1*a.c2)*h2
def evalListZOps {S:Type u} (ops:RingOps S) (cs:List ℤ) (y:S):S :=
  match cs with
  | []=>ops.zero
  | c :: rest=>ops.add (ops.ofInt c) (ops.mul y (evalListZOps ops rest y))
theorem map_evalListZOps {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (cs:List ℤ) (y:S) :
    φ (evalListZOps ops₁ cs y)=evalListZOps ops₂ cs (φ y):=by
  induction cs with
  | nil=>exact hφ.map_zero
  | cons c rest ih=>rw[evalListZOps,evalListZOps,hφ.map_add,hφ.map_ofInt,hφ.map_mul,ih]
private lemma polyL1_q3Norm_le {e:ℕ} {a:Q3 (Polynomial ℤ)} (ha:Q3.HasPow10 e a) :
    Q3.polyL1 (q3Norm pOps pCtx a)<= 10^(3*e+7):=by
  have ha1:Q3.HasPow10 (e+2) (Q3.qMul pOps pCtx a (Q3.varX pOps)):=by simpa using ha.qMul Q3.HasPow10.varX
  have ha2:Q3.HasPow10 (e+2) (Q3.qMul pOps pCtx a (Q3.varX2 pOps)):=by simpa using ha.qMul Q3.HasPow10.varX2
  set a1:=Q3.qMul pOps pCtx a (Q3.varX pOps);set a2:=Q3.qMul pOps pCtx a (Q3.varX2 pOps);have hm:∀ {p q:Polynomial ℤ} {n1 n2:ℕ},Q3.polyL1 p<= 10^n1->Q3.polyL1 q<= 10^n2->Q3.polyL1 (p*q)<= 10^(n1+n2):=fun hp hq=>by rw[pow_add];exact (Q3.polyL1_mul_le _ _).trans (Nat.mul_le_mul hp hq)
  have hsub:∀ {p q:Polynomial ℤ} {n:ℕ},Q3.polyL1 p<= 10^n->Q3.polyL1 q<= 10^n->Q3.polyL1 (p-q)<= 2*10^n:=fun hp hq=>(Q3.polyL1_sub_le _ _).trans (by omega)
  have hpow1:10^e*(2*10^(e+2+(e+2)))=2*10^(3*e+4):=by
    rw[show 3*e+4=e+(e+2+(e+2)) by omega,pow_add];ring
  have hpow2:10^(e+2)*(2*10^(e+(e+2)))=2*10^(3*e+4):=by
    rw[show 3*e+4=(e+2)+(e+(e+2)) by omega,pow_add];ring
  have hcomm:e+2+e=e+(e+2):=by omega
  have t1:Q3.polyL1 (a.c0*(a1.c1*a2.c2-a2.c1*a1.c2))<= 2*10^(3*e+4):=by
    have:=(Q3.polyL1_mul_le _ _).trans (Nat.mul_le_mul ha.1 (hsub (hm ha1.2.1 ha2.2.2) (hm ha2.2.1 ha1.2.2)));omega
  have t2:Q3.polyL1 (a1.c0*(a.c1*a2.c2-a2.c1*a.c2))<= 2*10^(3*e+4):=by
    have:=(Q3.polyL1_mul_le _ _).trans (Nat.mul_le_mul ha1.1 (hsub (hm ha.2.1 ha2.2.2) (hcomm▸hm ha2.2.1 ha.2.2)));omega
  have t3:Q3.polyL1 (a2.c0*(a.c1*a1.c2-a1.c1*a.c2))<= 2*10^(3*e+4):=by
    have:=(Q3.polyL1_mul_le _ _).trans (Nat.mul_le_mul ha2.1 (hsub (hm ha.2.1 ha1.2.2) (hcomm▸hm ha1.2.1 ha.2.2)));omega
  change Q3.polyL1 (a.c0*(a1.c1*a2.c2-a2.c1*a1.c2)-a1.c0*(a.c1*a2.c2-a2.c1*a.c2)+a2.c0*(a.c1*a1.c2-a1.c1*a.c2))<= 10^(3*e+7);have hall:=(Q3.polyL1_add_le _ _).trans (Nat.add_le_add ((Q3.polyL1_sub_le _ _).trans (Nat.add_le_add t1 t2)) t3);have h1000:10^(3*e+7)=1000*10^(3*e+4):=by rw[show 3*e+7=(3*e+4)+3 by omega,pow_add];ring
  omega
private lemma polyL1_evalListZOps (cs:List ℤ) :
    Q3.polyL1 (evalListZOps pOps cs Polynomial.X)<= (cs.map Int.natAbs).sum:=by
  induction cs with
  | nil=>simp[evalListZOps,pOps,ringOps,Q3.polyL1_zero]
  | cons c rest ih =>
    simp only[List.map_cons,List.sum_cons];change Q3.polyL1 ((c:Polynomial ℤ)+Polynomial.X*evalListZOps pOps rest Polynomial.X)<= _;have h1:=Q3.polyL1_add_le (c:Polynomial ℤ) (Polynomial.X*evalListZOps pOps rest Polynomial.X);have h2:=Q3.polyL1_mul_le (Polynomial.X:Polynomial ℤ) (evalListZOps pOps rest Polynomial.X);rw[Q3.polyL1_intCast] at h1;rw[Q3.polyL1_X,one_mul] at h2;omega
theorem q3Norm_eq_evalListZ_of_kronecker (a_poly:Q3 (Polynomial ℤ))
    (a_int:ℤ->Q3 ℤ) (hspec:∀ k:ℤ,Q3.map (Polynomial.evalRingHom k) a_poly=a_int k)
    (cs:List ℤ) (e E:ℕ) (ha:Q3.HasPow10 e a_poly)
    (hE:10^(3*e+7)+(cs.map Int.natAbs).sum<= 10^E)
    (hchk:(q3Norm zOps (Q3.mkCtx zOps (Int.ofNat (Nat.pow 10 E))) (a_int (Int.ofNat (Nat.pow 10 E))) ==
      evalListZOps zOps cs (Int.ofNat (Nat.pow 10 E)))=true) :
    q3Norm pOps pCtx a_poly=evalListZOps pOps cs Polynomial.X:=by
  set diff:=q3Norm pOps pCtx a_poly-evalListZOps pOps cs Polynomial.X;refine sub_eq_zero.mp (Q3.poly_eq_zero_of_eval_L1 diff (10^E) (Nat.one_le_pow _ _ (by omega))
    ((Q3.polyL1_sub_le _ _).trans ((Nat.add_le_add (polyL1_q3Norm_le ha) (polyL1_evalListZOps cs)).trans hE)) ?_)
  set B:ℤ:=Int.ofNat (Nat.pow 10 E);have hm1:=map_q3Norm (ringOpsHom_evalZ B) pCtx a_poly;have hctx:Q3.mapCtx (Polynomial.evalRingHom B) pCtx=Q3.mkCtx zOps B:=by
    simpa using Q3.mapCtx_mkCtx (ringOpsHom_evalZ B) Polynomial.X
  rw[hctx,hspec B] at hm1;have hm2:=map_evalListZOps (ringOpsHom_evalZ B) cs Polynomial.X;rw[Polynomial.coe_evalRingHom,Polynomial.eval_X] at hm2;change Polynomial.evalRingHom B (q3Norm pOps pCtx a_poly-evalListZOps pOps cs Polynomial.X)=0;rw[map_sub,hm1,Polynomial.coe_evalRingHom,hm2,sub_eq_zero];exact beq_iff_eq.mp hchk
private def nT2DenZ:List ℤ :=
  [37485,-296415,1105506,-2743269,5202286,-7974111,9938473,-9818640,7405800,-4074470,1542560,-370020,45360]
private def nT2P3Z:List ℤ :=
  [424717433,-1670263954,1051858491,2935475924,-3207039334,-1625969294,2239867757,415837602,-534855077,-50961958,29569050]
private def nT2DenWZ:List ℤ :=
  [-5341539944,3975983620,111793826090,-347771033503,135985611040,1131007611500,-2534630992597,1987485126804,735126254578,-3140511626706,3351936702764,-2099908763056,892426888342,-275798831596,65065656320,-12147427880,1550323840]
private theorem q3Norm_t2Den_eq:q3Norm pOps pCtx (t2DenQ pOps pCtx)=evalListZOps pOps nT2DenZ Polynomial.X :=
  q3Norm_eq_evalListZ_of_kronecker _ (fun k=>t2DenQ zOps (Q3.mkCtx zOps k))
    (fun k => by have hm := map_mkQ3Deg3 (ringOpsHom_evalZ k) pCtx (-118) 156 (-76) 16 214 (-148) 28 (-128) 34 27
                 have hctx:Q3.mapCtx (Polynomial.evalRingHom k) pCtx=Q3.mkCtx zOps k:=by simpa using Q3.mapCtx_mkCtx (ringOpsHom_evalZ k) Polynomial.X
                 simpa only[t2DenQ,hctx] using hm)
    nT2DenZ 4 20 hasPow10_t2DenQ (by decide) (by decide +kernel)
private theorem q3Norm_t2P3_eq:q3Norm pOps pCtx (t2P3Q pOps pCtx)=evalListZOps pOps nT2P3Z Polynomial.X :=
  q3Norm_eq_evalListZ_of_kronecker _ (fun k=>t2P3Q zOps (Q3.mkCtx zOps k))
    (fun k => by have hm := map_mkQ3Deg3 (ringOpsHom_evalZ k) pCtx (-181) 1120 (-238) (-162) (-790) (-942) 13 1212 0 0
                 have hctx:Q3.mapCtx (Polynomial.evalRingHom k) pCtx=Q3.mkCtx zOps k:=by simpa using Q3.mapCtx_mkCtx (ringOpsHom_evalZ k) Polynomial.X
                 simpa only[t2P3Q,hctx] using hm)
    nT2P3Z 4 20 hasPow10_t2P3Q (by decide) (by decide +kernel)
private theorem q3Norm_t2DenW_eq:q3Norm pOps pCtx (t2DenWQ pOps pCtx)=evalListZOps pOps nT2DenWZ Polynomial.X :=
  q3Norm_eq_evalListZ_of_kronecker _ (fun k=>t2DenWQ zOps (Q3.mkCtx zOps k))
    (fun k => by have hm := map_mkQ3Deg4 (ringOpsHom_evalZ k) pCtx 97 274 635 (-6539) 4510 5393 (-16161) 27004 (-16912) 1921 (-7613) 18380 (-23348) 11863
                 have hctx:Q3.mapCtx (Polynomial.evalRingHom k) pCtx=Q3.mkCtx zOps k:=by simpa using Q3.mapCtx_mkCtx (ringOpsHom_evalZ k) Polynomial.X
                 simpa only[t2DenWQ,hctx] using hm)
    nT2DenWZ 6 26 hasPow10_t2W_all.1 (by decide) (by decide +kernel)
noncomputable def listToPoly {R:Type*} [Semiring R]:List R->Polynomial R
  | []=>0
  | c :: cs=>Polynomial.C c+Polynomial.X*listToPoly cs
lemma eval2_listToPoly_eq {R:Type*} [CommRing R] (cs:List ℤ) (y:R) :
    Polynomial.eval₂ (Int.castRingHom R) y (listToPoly cs) =
      evalListZOps (ringOps R) cs y:=by
  induction cs with
  | nil=>simp[listToPoly,evalListZOps,ringOps]
  | cons c rest ih =>
    simp only[listToPoly,evalListZOps,ringOps,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X,ih]
    rfl
lemma map_listToPoly_int {R:Type*} [CommRing R] (cs:List ℤ) :
    (listToPoly cs).map (Int.castRingHom R)=listToPoly (cs.map (Int.castRingHom R)):=by
  induction cs with
  | nil=>simp[listToPoly]
  | cons c rest ih=>simp[listToPoly,ih]
def mulListMod (p:ℕ):List (ZMod p)->List (ZMod p)->List (ZMod p)
  | [],_=>[]
  | a :: as,bs =>
    let sc:=bs.map (a*·);let sh:=0 :: mulListMod p as bs;let rec addL:List (ZMod p)->List (ZMod p)->List (ZMod p)
      | [],y=>y | x,[]=>x | x :: xs,y :: ys=>(x+y) :: addL xs ys
    addL sc sh
lemma listToPoly_addL (p:ℕ) (xs ys:List (ZMod p)) :
    listToPoly (mulListMod.addL p xs ys)=listToPoly xs+listToPoly ys:=by
  induction xs generalizing ys with
  | nil=>simp[mulListMod.addL,listToPoly]
  | cons a as ih =>
    cases ys with
    | nil=>simp[mulListMod.addL,listToPoly]
    | cons b bs=>simp only[mulListMod.addL,listToPoly,map_add,ih bs];ring
lemma listToPoly_mulListMod (p:ℕ) (xs ys:List (ZMod p)) :
    listToPoly (mulListMod p xs ys)=listToPoly xs*listToPoly ys:=by
  have hsc:∀ (a:ZMod p) (bs:List (ZMod p)),listToPoly (bs.map (a*·))=Polynomial.C a*listToPoly bs:=by
    intro a bs;induction bs with
    | nil=>simp[listToPoly]
    | cons b bs ihb=>simp only[List.map_cons,listToPoly,map_mul,ihb];ring
  induction xs with
  | nil=>simp[mulListMod,listToPoly]
  | cons a as ih =>
    simp only[mulListMod,listToPoly_addL,listToPoly,map_zero,zero_add,ih,hsc];ring
lemma listToPoly_eq_one_of_list (p:ℕ) [Fact p.Prime] (xs:List (ZMod p))
    (h:xs.headD 0=1/\xs.tail.all (· == 0)=true):listToPoly xs=1:=by
  have hall0:∀ l:List (ZMod p),l.all (· == 0)=true->listToPoly l=0:=fun l=>by
    induction l with
    | nil=>intro _;rfl
    | cons b bs ih =>
      intro hl;simp only[List.all_cons,Bool.and_eq_true,beq_iff_eq] at hl;rw[listToPoly,hl.1,map_zero,ih hl.2,mul_zero,add_zero]
  cases xs with
  | nil=>exact absurd h.1 zero_ne_one
  | cons a as =>
    simp only[List.headD_cons,List.tail_cons] at h;rw[listToPoly,h.1,hall0 as h.2,map_one,mul_zero,add_zero]
lemma natDegree_listToPoly_of_last_ne {R:Type*} [Semiring R] [Nontrivial R]
    (cs:List R) (hne:cs≠[]) (hlast:cs.getLast hne≠0) :
    (listToPoly cs).natDegree=cs.length-1:=by
  induction cs with
  | nil=>exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      simp only[List.getLast_singleton] at hlast;simp[listToPoly,Polynomial.natDegree_C]
    | cons b bs =>
      have hne':b :: bs≠[]:=List.cons_ne_nil _ _;have hlast':(b :: bs).getLast hne'≠0:=by simpa using hlast
      have ih':=ih hne' hlast';have hp_ne:listToPoly (b :: bs)≠0:=fun h0=>by
        rw[h0,Polynomial.natDegree_zero] at ih'
        cases bs with
        | nil=>simp only[List.getLast_singleton] at hlast';simp[listToPoly] at h0;exact hlast' h0
        | cons c cs'=>simp at ih'
      rw[listToPoly,add_comm,Polynomial.natDegree_add_C,Polynomial.natDegree_X_mul hp_ne,ih'];simp
private lemma coprime_mod11_check (f g:List ℤ) (u v:List (ZMod 11))
    (hf_ne:f≠[]) (hf_lc:(f.getLast hf_ne:ZMod 11)≠0)
    (hbez : let s := mulListMod.addL 11 (mulListMod 11 u (f.map (Int.castRingHom (ZMod 11))))
              (mulListMod 11 v (g.map (Int.castRingHom (ZMod 11))))
            s.headD 0=1/\s.tail.all (· == 0)=true)
    {F:Type*} [Field F] [CharZero F] (y:F) :
    evalListZOps (ringOps F) f y≠0\/evalListZOps (ringOps F) g y≠0:=by
  have:Fact (Nat.Prime 11):=⟨by decide⟩
  rw[←eval2_listToPoly_eq,←eval2_listToPoly_eq];have hf_lcZ:f.getLast hf_ne≠0:=fun h0=>hf_lc (by rw[h0];simp)
  have hdeg:((listToPoly f).map (Int.castRingHom (ZMod 11))).natDegree=(listToPoly f).natDegree:=by
    rw[map_listToPoly_int,natDegree_listToPoly_of_last_ne f hf_ne hf_lcZ,natDegree_listToPoly_of_last_ne (f.map (Int.castRingHom (ZMod 11)))
        (by simp[hf_ne]) (by simpa[List.getLast_map] using hf_lc),List.length_map]
  have hbez_p:listToPoly u*(listToPoly f).map (Int.castRingHom (ZMod 11))+listToPoly v*(listToPoly g).map (Int.castRingHom (ZMod 11))=1:=by
    rw[map_listToPoly_int,map_listToPoly_int,←listToPoly_mulListMod,←listToPoly_mulListMod,←listToPoly_addL];exact listToPoly_eq_one_of_list 11 _ hbez
  have hf_poly_ne:listToPoly f≠0:=fun h0=>by
    have h1:=congrArg (Polynomial.map (Int.castRingHom (ZMod 11))) h0;rw[Polynomial.map_zero,map_listToPoly_int] at h1;have hnd:=natDegree_listToPoly_of_last_ne (f.map (Int.castRingHom (ZMod 11)))
      (by simp[hf_ne]) (by simpa[List.getLast_map] using hf_lc)
    rw[h1,Polynomial.natDegree_zero,List.length_map] at hnd
    cases f with
    | nil=>exact hf_ne rfl
    | cons a as =>
      cases as with
      | nil =>
        simp only[List.getLast_singleton] at hf_lc;simp only[List.map_cons,List.map_nil,listToPoly,mul_zero,add_zero,Polynomial.C_eq_zero] at h1;exact hf_lc h1
      | cons b bs=>simp at hnd
  exact coprime_of_mod_p_bezout 11 (listToPoly f) (listToPoly g) hf_poly_ne hdeg (listToPoly u) (listToPoly v) hbez_p y
theorem t2Den_and_t2P3_ne_zero_of_t2DenW_eq_zero {F:Type*} [Field F] [CharZero F]
    {x y:F} (hQ:qfPoly x y 1=0) (hW0:t2DenW x y 1=0) :
    t2Den x y 1≠0/\t2P3 x y 1≠0:=by
  let φ:=Polynomial.eval₂RingHom (Int.castRingHom F) y;have hctx:Q3.mapCtx φ pCtx=Q3.mkCtx (ringOps F) y:=by
    simpa[φ] using Q3.mapCtx_mkCtx (ringOpsHom_of_ringHom φ) Polynomial.X
  have hnorm0:∀ (aP:Q3 (Polynomial ℤ)) (aF:Q3 F) (cs:List ℤ),q3Norm pOps pCtx aP=evalListZOps pOps cs Polynomial.X->Q3.map φ aP=aF->Q3.eval aF x=0->evalListZOps (ringOps F) cs y=0:=by
    intro aP aF cs heq hmap hev0;have hm:=congrArg φ heq;rw[map_q3Norm (ringOpsHom_of_ringHom φ),hctx,hmap,map_evalListZOps (ringOpsHom_of_ringHom φ),show φ Polynomial.X=y by simp[φ]] at hm
    rw[←hm];exact q3Norm_eq_zero_of_eval_eq_zero hQ aF hev0
  have hW_norm0:evalListZOps (ringOps F) nT2DenWZ y=0 :=
    hnorm0 (t2DenWQ pOps pCtx) (t2DenWQ (ringOps F) (Q3.mkCtx (ringOps F) y)) nT2DenWZ q3Norm_t2DenW_eq
      (by
        have hm:=map_mkQ3Deg4 (ringOpsHom_of_ringHom φ) pCtx 97 274 635 (-6539) 4510 5393 (-16161) 27004 (-16912) 1921 (-7613) 18380 (-23348) 11863;simpa only[t2DenWQ,hctx] using hm)
      (by rw[eval_t2DenWQ hQ];exact hW0)
  constructor
  · intro hD0
    have hD_norm0:=hnorm0 (t2DenQ pOps pCtx) (t2DenQ (ringOps F) (Q3.mkCtx (ringOps F) y)) nT2DenZ q3Norm_t2Den_eq
      (by
        have hm:=map_mkQ3Deg3 (ringOpsHom_of_ringHom φ) pCtx (-118) 156 (-76) 16 214 (-148) 28 (-128) 34 27;simpa only[t2DenQ,hctx] using hm) (by rw[eval_t2DenQ hQ];exact hD0)
    have hcop:=coprime_mod11_check nT2DenZ nT2DenWZ
      [3,0,3,9,4,7,10,7,8,6,3,9,0,2,3,8]
      [3,10,2,10,10,2,2,9,8,0,0,1] (by decide) (by decide) (by decide) y
    rcases hcop with h1 | h2 <;> [exact h1 hD_norm0;exact h2 hW_norm0]
  · intro hP0
    have hP_norm0:=hnorm0 (t2P3Q pOps pCtx) (t2P3Q (ringOps F) (Q3.mkCtx (ringOps F) y)) nT2P3Z q3Norm_t2P3_eq
      (by
        have hm:=map_mkQ3Deg3 (ringOpsHom_of_ringHom φ) pCtx (-181) 1120 (-238) (-162) (-790) (-942) 13 1212 0 0;simpa only[t2P3Q,hctx] using hm) (by rw[eval_t2P3Q hQ];exact hP0)
    have hcop:=coprime_mod11_check nT2P3Z nT2DenWZ
      [7,5,7,8,4,9,0,2,7,6,0,10,1,8,10,2]
      [0,6,1,10,5,6,6,6,5,10] (by decide) (by decide) (by decide) y
    rcases hcop with h1 | h2 <;> [exact h1 hP_norm0;exact h2 hW_norm0]
private lemma t2MCol_det_eq_norm_generic {K E:Type*} [Field K] [CommRing E] [Algebra K E]
    (b3:Module.Basis (Fin 3) K E) (z y:E)
    (hb0:b3 0=1) (hb1:b3 1=z) (hb2:b3 2=z^2)
    (d e1 e2 e3 p0 p1 p2 p3 a b c:K)
    (hcub:algebraMap K E d*z^3-algebraMap K E e1*z^2+algebraMap K E e2*z-algebraMap K E e3=0)
    (hyrel:algebraMap K E p0+algebraMap K E p1*z+algebraMap K E p2*z^2+algebraMap K E p3*y=0) :
    let ab:=a+b;let ac:=a+c
    (!![a*p3-ab*p0,-ab*e3*p2,ac*d*e3*p3-ab*(d*e3*p1+e1*e3*p2);
        ac*p3-ab*p1,a*d*p3-ab*(d*p0-e2*p2),-ac*d*e2*p3+ab*(d*e2*p1-d*e3*p2+e1*e2*p2);
        -ab*p2,ac*d*p3-ab*(d*p1+e1*p2),a*d^2*p3+ac*d*e1*p3-ab*(d^2*p0+d*e1*p1-d*e2*p2+e1^2*p2)] :
      Matrix (Fin 3) (Fin 3) K).det =
      d^3*p3^3*Algebra.norm K
        (algebraMap K E a+algebraMap K E (a+b)*y+algebraMap K E (a+c)*z):=by
  let ι:=algebraMap K E;have hcub':ι d*z^3 - ι e1*z^2+ι e2*z - ι e3=0:=hcub;have hyrel':ι p0+ι p1*z+ι p2*z^2+ι p3*y=0:=hyrel;let w:E:=ι a+ι (a+b)*y+ι (a+c)*z;have hm0:ι p3*w=ι (a*p3-(a+b)*p0)+ι ((a+c)*p3-(a+b)*p1)*z+ι (-(a+b)*p2)*z^2:=by
    simp only[w,map_add,map_sub,map_mul,map_neg];linear_combination (ι a+ι b)*hyrel'
  have hm1:ι (d*p3)*(w*z)=ι (-(a+b)*e3*p2)+ι (a*d*p3-(a+b)*(d*p0-e2*p2))*z+ι ((a+c)*d*p3-(a+b)*(d*p1+e1*p2))*z^2:=by
    simp only[w,map_add,map_sub,map_mul,map_neg];linear_combination ι d*(ι a+ι b)*z*hyrel'-(ι a+ι b)*ι p2*hcub'
  have hm2:ι (d^2*p3)*(w*z^2)=ι ((a+c)*d*e3*p3-(a+b)*(d*e3*p1+e1*e3*p2))+ι (-(a+c)*d*e2*p3+(a+b)*(d*e2*p1-d*e3*p2+e1*e2*p2))*z+ι (a*d^2*p3+(a+c)*d*e1*p3-(a+b)*(d^2*p0+d*e1*p1-d*e2*p2+e1^2*p2))*z^2:=by
    simp only[w,map_add,map_sub,map_mul,map_neg,map_pow];linear_combination ι d^2*(ι a+ι b)*z^2*hyrel'+((ι a+ι c)*ι d*ι p3-(ι a+ι b)*(ι d*ι p1+ι e1*ι p2+ι d*ι p2*z))*hcub'
  let M:=Algebra.leftMulMatrix b3 w;let Dmat:Matrix (Fin 3) (Fin 3) K:=Matrix.diagonal ![p3,d*p3,d^2*p3];have hmul_col:∀ j:Fin 3,∀ r0 r1 r2:K,ι (Dmat j j)*(w*b3 j)=ι r0+ι r1*z+ι r2*z^2->(M*Dmat) 0 j=r0/\(M*Dmat) 1 j=r1/\(M*Dmat) 2 j=r2:=by
    intro j r0 r1 r2 heq;have hcol:w*b3 j=∑ i:Fin 3,M i j•b3 i:=by
      simpa only[M,Algebra.leftMulMatrix_eq_repr_mul] using (b3.sum_repr (w*b3 j)).symm
    have hsm:(Dmat j j)•(w*b3 j)=r0•b3 0+r1•b3 1+r2•b3 2:=by
      rw[Algebra.smul_def,heq,hb0,hb1,hb2,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,mul_one]
    have hrep:=congrArg b3.repr ((by
      rw[hcol,Fin.sum_univ_three,smul_add,smul_add,smul_smul,smul_smul,smul_smul];simp only[mul_comm]:(Dmat j j)•(w*b3 j) =
        (M 0 j*Dmat j j)•b3 0+(M 1 j*Dmat j j)•b3 1+(M 2 j*Dmat j j)•b3 2).symm.trans hsm)
    have hmd:∀ i:Fin 3,(M*Dmat) i j=M i j*Dmat j j:=fun i=>by simp[Dmat,Matrix.mul_diagonal]
    refine ⟨by rw[hmd 0];simpa[b3.repr_self] using congrArg (fun f=>f 0) hrep,by rw[hmd 1];simpa[b3.repr_self] using congrArg (fun f=>f 1) hrep,by rw[hmd 2];simpa[b3.repr_self] using congrArg (fun f=>f 2) hrep⟩
  have hc0:=hmul_col 0 _ _ _ (by rw[hb0,mul_one];exact hm0)
  have hc1:=hmul_col 1 _ _ _ (by rw[hb1];exact hm1)
  have hc2:=hmul_col 2 _ _ _ (by rw[hb2];exact hm2)
  have hMD:M*Dmat=!![a*p3-(a+b)*p0,-(a+b)*e3*p2,(a+c)*d*e3*p3-(a+b)*(d*e3*p1+e1*e3*p2);
        (a+c)*p3-(a+b)*p1,a*d*p3-(a+b)*(d*p0-e2*p2),-(a+c)*d*e2*p3+(a+b)*(d*e2*p1-d*e3*p2+e1*e2*p2);
        -(a+b)*p2,(a+c)*d*p3-(a+b)*(d*p1+e1*p2),a*d^2*p3+(a+c)*d*e1*p3-(a+b)*(d^2*p0+d*e1*p1-d*e2*p2+e1^2*p2)]:=by
    ext i j;fin_cases j
    · fin_cases i <;> [exact hc0.1;exact hc0.2.1;exact hc0.2.2]
    · fin_cases i <;> [exact hc1.1;exact hc1.2.1;exact hc1.2.2]
    · fin_cases i <;> [exact hc2.1;exact hc2.2.1;exact hc2.2.2]
  have hdet:=congrArg Matrix.det hMD;rw[Matrix.det_mul,Matrix.det_diagonal,Fin.prod_univ_three] at hdet;simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] at hdet;have hnorm:M.det=Algebra.norm K w:=(Algebra.norm_eq_matrix_det b3 w).symm;rw[hnorm] at hdet;dsimp only;rw[←hdet];ring
private lemma t2MCol_det_eq_norm {F:Type*} [Field F] [CharZero F] (a b c:F) :
    (t2MCol (algebraMap F (QFF F) a) (algebraMap F (QFF F) b)
        (algebraMap F (QFF F) c) (affXK F) (affYK F) 1).det =
      (t2Den (affXK F) (affYK F) 1)^3*(t2P3 (affXK F) (affYK F) 1)^3*Algebra.norm (QFF F)
          (algebraMap F (T2FuncField F) a+algebraMap F (T2FuncField F) (a+b)*t2YRoot F+algebraMap F (T2FuncField F) (a+c)*t2ZRoot F):=by
  let pb:=AdjoinRoot.powerBasis (t2PolyK_monic F).ne_zero;let b3:Module.Basis (Fin 3) (QFF F) (T2FuncField F):=pb.basis.reindex (finCongr (t2PolyK_natDegree F));have hb0:b3 0=1:=by simp[b3,pb,finCongr]
  have hb1:b3 1=t2ZRoot F:=by simp[b3,pb,finCongr,t2ZRoot]
  have hb2:b3 2=(t2ZRoot F)^2:=by simp[b3,pb,finCongr,t2ZRoot]
  have hcubE:algebraMap (QFF F) (T2FuncField F) (t2Den (affXK F) (affYK F) 1)*(t2ZRoot F)^3-algebraMap (QFF F) (T2FuncField F) (t2E1z (affXK F) (affYK F) 1)*(t2ZRoot F)^2+algebraMap (QFF F) (T2FuncField F) (t2E2z (affXK F) (affYK F) 1)*t2ZRoot F-algebraMap (QFF F) (T2FuncField F) (t2E3z (affXK F) (affYK F) 1)=0:=by
    have h:=t2Cubic_t2ZRoot F;dsimp only[t2Cubic] at h;have hd:algebraMap (QFF F) (T2FuncField F) (t2Den (affXK F) (affYK F) 1) =
        t2Den (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1:=by simp[t2Den,map_ofNat];rfl
    have h1:algebraMap (QFF F) (T2FuncField F) (t2E1z (affXK F) (affYK F) 1) =
        t2E1z (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1:=by simp[t2E1z,map_ofNat];rfl
    have h2:algebraMap (QFF F) (T2FuncField F) (t2E2z (affXK F) (affYK F) 1) =
        t2E2z (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1:=by simp[t2E2z,map_ofNat];rfl
    have h3:algebraMap (QFF F) (T2FuncField F) (t2E3z (affXK F) (affYK F) 1) =
        t2E3z (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1:=by simp[t2E3z,map_ofNat];rfl
    rw[hd,h1,h2,h3];exact h
  have hyrelE:algebraMap (QFF F) (T2FuncField F) (t2P0 (affXK F) (affYK F) 1)+algebraMap (QFF F) (T2FuncField F) (t2P1 (affXK F) (affYK F) 1)*t2ZRoot F+algebraMap (QFF F) (T2FuncField F) (t2P2 (affXK F) (affYK F) 1)*(t2ZRoot F)^2+algebraMap (QFF F) (T2FuncField F) (t2P3 (affXK F) (affYK F) 1)*t2YRoot F=0:=by
    have h:=t2YRel_t2YRoot F;dsimp only[t2YRel] at h;have h0:algebraMap (QFF F) (T2FuncField F) (t2P0 (affXK F) (affYK F) 1) =
        t2P0 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1:=by simp[t2P0,map_ofNat];rfl
    have h1:algebraMap (QFF F) (T2FuncField F) (t2P1 (affXK F) (affYK F) 1) =
        t2P1 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1:=by simp[t2P1,map_ofNat];rfl
    have h2:algebraMap (QFF F) (T2FuncField F) (t2P2 (affXK F) (affYK F) 1) =
        t2P2 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1:=by simp[t2P2,map_ofNat];rfl
    have h3:algebraMap (QFF F) (T2FuncField F) (t2P3 (affXK F) (affYK F) 1) =
        t2P3 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1:=by simp[t2P3,map_ofNat];rfl
    rw[h0,h1,h2,h3];exact h
  have hgen:=t2MCol_det_eq_norm_generic b3 (t2ZRoot F) (t2YRoot F) hb0 hb1 hb2
    (t2Den (affXK F) (affYK F) 1) (t2E1z (affXK F) (affYK F) 1) (t2E2z (affXK F) (affYK F) 1) (t2E3z (affXK F) (affYK F) 1)
    (t2P0 (affXK F) (affYK F) 1) (t2P1 (affXK F) (affYK F) 1) (t2P2 (affXK F) (affYK F) 1) (t2P3 (affXK F) (affYK F) 1)
    (algebraMap F (QFF F) a) (algebraMap F (QFF F) b) (algebraMap F (QFF F) c) hcubE hyrelE
  dsimp only[t2MCol];exact hgen.trans (by simp only[←map_add,←IsScalarTower.algebraMap_apply F (QFF F) (T2FuncField F)])
private lemma t2Proj2_linForm_ratio {F:Type*} [Field F] [CharZero F] (a b c:F) :
    t2Proj2 F (toFuncField 1 (linFormV1 a b c)/toFuncField 1 (linFormV1 1 0 0)) =
      algebraMap F (T2FuncField F) a+algebraMap F (T2FuncField F) b*t2YRoot F+algebraMap F (T2FuncField F) c*t2ZRoot F:=by
  have hlin:∀ u v w:F,toFuncField 1 (linFormV1 u v w) =
      algebraMap F (QFF F) u*affXK F+algebraMap F (QFF F) v*affYK F+algebraMap F (QFF F) w:=fun u v w=>by
    have hmv:mapV 1 (algebraMap F (QFF F)) (linFormV1 u v w) =
        linFormV1 (algebraMap F (QFF F) u) (algebraMap F (QFF F) v) (algebraMap F (QFF F) w):=by
      ext m;simp[mapV,linFormV1,monToV,Algebra.smul_def]
    rw[toFuncField_eq_evalV,hmv,evalV_linFormV1 _ _ _ _ _ _ (qfPoly_affXK_affYK F),mul_one]
  rw[hlin a b c,hlin 1 0 0,map_one,map_zero,one_mul,zero_mul,add_zero,add_zero,map_div₀,map_add,map_add,map_mul,map_mul,(t2Proj2 F).commutes,(t2Proj2 F).commutes,(t2Proj2 F).commutes,t2Proj2_affXK F,t2Proj2_affYK F];field_simp[t2ZRoot_ne_zero F]
lemma linFormV1_111_ne_zero {F:Type*} [Field F]:(linFormV1 (1:F) 1 1)≠0:=fun h0=>by
  have:=congrFun h0 ⟨(1,0,0),⟨rfl,by omega⟩⟩;simp[linFormV1,monToV,redMonCoeff] at this
lemma linFormV1_100_ne_zero {F:Type*} [Field F]:(linFormV1 (1:F) 0 0)≠0:=fun h0=>by
  have:=congrFun h0 ⟨(1,0,0),⟨rfl,by omega⟩⟩;simp[linFormV1,monToV,redMonCoeff] at this
def mkV4W {R:Type*} [CommRing R]
    (c400 c310 c220 c211 c202 c130 c121 c112 c103 c040 c031 c022 c013 c004:R):V 4 R :=
  fun m=>match m.1 with
    | (4,0,0)=>c400 | (3,1,0)=>c310 | (2,2,0)=>c220 | (2,1,1)=>c211 | (2,0,2)=>c202
    | (1,3,0)=>c130 | (1,2,1)=>c121 | (1,1,2)=>c112 | (1,0,3)=>c103
    | (0,4,0)=>c040 | (0,3,1)=>c031 | (0,2,2)=>c022 | (0,1,3)=>c013 | (0,0,4)=>c004
    | _=>0
lemma evalV_mkV4W {R:Type*} [CommRing R]
    (c400 c310 c220 c211 c202 c130 c121 c112 c103 c040 c031 c022 c013 c004 u v w:R) :
    evalV 4 (mkV4W c400 c310 c220 c211 c202 c130 c121 c112 c103 c040 c031 c022 c013 c004) u v w =
    c400*u^4+c310*u^3*v+c220*u^2*v^2+c211*u^2*v*w+c202*u^2*w^2+c130*u*v^3+c121*u*v^2*w+c112*u*v*w^2+c103*u*w^3+c040*v^4+c031*v^3*w+c022*v^2*w^2+c013*v*w^3+c004*w^4:=by
  simp only[evalV,mkV4W];rw[show (Finset.univ:Finset (ReducedMon 4)) =
      {⟨(4,0,0),by decide⟩,⟨(3,1,0),by decide⟩,⟨(2,2,0),by decide⟩,⟨(2,1,1),by decide⟩,⟨(2,0,2),by decide⟩,⟨(1,3,0),by decide⟩,⟨(1,2,1),by decide⟩,⟨(1,1,2),by decide⟩,⟨(1,0,3),by decide⟩,⟨(0,4,0),by decide⟩,⟨(0,3,1),by decide⟩,⟨(0,2,2),by decide⟩,⟨(0,1,3),by decide⟩,⟨(0,0,4),by decide⟩} by decide]
  simp[Finset.sum_insert,Finset.sum_singleton];ring
def t2DenW_V4 (R:Type*) [CommRing R]:V 4 R :=
  mkV4W 97 274 635 (-6539) 4510 5393 (-16161) 27004 (-16912) 1921 (-7613) 18380 (-23348) 11863
def t2ChowW_V4 {R:Type*} [CommRing R] (a b c:R):V 4 R :=
  a^3•t2DenW_V4 R+(a^2*b)•mkV4W 0 (-194) 1101 (-2162) 2808 2834 (-10531) 11524 (-8440) 1955 (-3653) 7048 (-6814) 4540+(a^2*c)•mkV4W 0 194 548 (-5690) 5033 4438 (-13944) 24072 (-16383) 2244 (-8770) 18505 (-22239) 11272+(a*b^2)•mkV4W 0 (-97) 211 (-54) 566 207 (-1652) 959 (-1420) 799 410 (-1095) 1304 230+(a*c^2)•mkV4W 0 0 97 (-1279) 1397 1165 (-3793) 6670 (-4824) 850 (-3187) 6211 (-7052) 3505 +
  (a*b*c)•mkV4W 0 0 194 (-1512) 1828 1672 (-5210) 6780 (-5256) 1462 (-3290) 4864 (-4844) 2960+b^3•mkV4W 0 0 0 (-26) 52 (-71) 14 (-8) (-104) 119 260 (-482) 410 (-52)+(b^2*c)•mkV4W 0 0 0 (-48) 188 48 (-314) 117 (-410) 272 (-42) (-319) 426 66+(b*c^2)•mkV4W 0 0 0 (-208) 264 208 (-647) 1062 (-822) 272 (-671) 922 (-940) 480+c^3•mkV4W 0 0 0 (-90) 116 90 (-308) 554 (-431) 102 (-360) 668 (-711) 354
lemma evalV_t2DenW_V4 {R:Type*} [CommRing R] (u v w:R) :
    evalV 4 (t2DenW_V4 R) u v w=t2DenW u v w:=by
  rw[t2DenW_V4,evalV_mkV4W];simp only[t2DenW];ring
lemma evalV_t2ChowW_V4 {R:Type*} [CommRing R] (a b c u v w:R) :
    evalV 4 (t2ChowW_V4 a b c) u v w=t2ChowW a b c u v w:=by
  simp only[t2ChowW_V4,evalV_add,evalV_smul,evalV_t2DenW_V4,evalV_mkV4W,t2ChowW,t2DenW,t2E1w,t2E2w,t2E3w,t2E1yw,t2E2yw,t2E3yw,t2M11w,t2M21w,t2M12w];ring
theorem t2Norm_chowW {F:Type*} [Field F] [CharZero F] (a b c:F)
    (hL:linFormV1 a (a+b) (a+c)≠0) :
    (t2Norm F (toFuncFieldUnit 1 (linFormV1 a (a+b) (a+c)) hL /
      toFuncFieldUnit 1 (linFormV1 1 1 1) linFormV1_111_ne_zero)).val =
      toFuncField 4 (t2ChowW_V4 a b c)/toFuncField 4 (t2DenW_V4 F):=by
  have hx:toFuncField 1 (linFormV1 (1:F) 0 0)≠0:=(toFuncFieldUnit 1 _ linFormV1_100_ne_zero).ne_zero;have hval_eq:(toFuncFieldUnit 1 (linFormV1 a (a+b) (a+c)) hL /
      toFuncFieldUnit 1 (linFormV1 1 1 1) linFormV1_111_ne_zero).val =
      (toFuncField 1 (linFormV1 a (a+b) (a+c))/toFuncField 1 (linFormV1 1 0 0)) /
      (toFuncField 1 (linFormV1 1 1 1)/toFuncField 1 (linFormV1 1 0 0)):=by
    change toFuncField 1 _/toFuncField 1 _=_;rw[div_div_div_cancel_right₀ hx]
  have hW_arg_ne:(algebraMap F (T2FuncField F) 1+algebraMap F (T2FuncField F) 1*t2YRoot F+algebraMap F (T2FuncField F) 1*t2ZRoot F)≠0:=by
    rw[←t2Proj2_linForm_ratio 1 1 1];exact fun h0=>div_ne_zero (toFuncFieldUnit 1 _ linFormV1_111_ne_zero).ne_zero hx
      ((t2Proj2 F).injective (h0.trans (map_zero _).symm))
  have hW_ne:Algebra.norm (QFF F) (algebraMap F (T2FuncField F) 1+algebraMap F (T2FuncField F) 1*t2YRoot F+algebraMap F (T2FuncField F) 1*t2ZRoot F)≠0 :=
    fun h0=>hW_arg_ne ((Algebra.norm_eq_zero_iff).mp h0)
  have hnorm_div:Algebra.norm (QFF F)
      ((algebraMap F (T2FuncField F) a+algebraMap F (T2FuncField F) (a+b)*t2YRoot F+algebraMap F (T2FuncField F) (a+c)*t2ZRoot F) /
       (algebraMap F (T2FuncField F) 1+algebraMap F (T2FuncField F) 1*t2YRoot F+algebraMap F (T2FuncField F) 1*t2ZRoot F)) =
      Algebra.norm (QFF F) (algebraMap F (T2FuncField F) a+algebraMap F (T2FuncField F) (a+b)*t2YRoot F+algebraMap F (T2FuncField F) (a+c)*t2ZRoot F) /
      Algebra.norm (QFF F) (algebraMap F (T2FuncField F) 1+algebraMap F (T2FuncField F) 1*t2YRoot F+algebraMap F (T2FuncField F) 1*t2ZRoot F) :=
    (eq_div_iff hW_ne).mpr (by rw[←map_mul,div_mul_cancel₀ _ hW_arg_ne])
  rw[t2Norm_val,hval_eq,map_div₀,t2Proj2_linForm_ratio,t2Proj2_linForm_ratio,hnorm_div];have h1:=t2MCol_det_eq_norm a b c;have h2:=t2MCol_det_eq_norm (1:F) 0 0;have hden_ne:(t2Den (affXK F) (affYK F) 1)^3*(t2P3 (affXK F) (affYK F) 1)^3≠0 :=
    mul_ne_zero (pow_ne_zero 3 (t2DenK_ne_zero F)) (pow_ne_zero 3 (t2P3K_ne_zero F))
  have hW_V4_ne:toFuncField 4 (t2DenW_V4 F)≠0:=fun h0=>by
    have hv:=toFuncField_injective 4 (h0.trans (map_zero _).symm);have:=congrFun hv ⟨(4,0,0),by decide⟩;norm_num [t2DenW_V4,mkV4W] at this
  have hmapW:mapV 4 (algebraMap F (QFF F)) (t2DenW_V4 F)=t2DenW_V4 (QFF F):=by
    ext m;rcases m with ⟨⟨i,j,k⟩,_,_⟩
    simp only[mapV,t2DenW_V4,mkV4W];split <;> simp[map_ofNat]
  have htoW:toFuncField 4 (t2DenW_V4 F)=t2DenW (affXK F) (affYK F) 1:=by
    rw[toFuncField_eq_evalV,hmapW,evalV_t2DenW_V4]
  have htoC:toFuncField 4 (t2ChowW_V4 a b c) =
      t2ChowW (algebraMap F (QFF F) a) (algebraMap F (QFF F) b)
        (algebraMap F (QFF F) c) (affXK F) (affYK F) 1:=by
    rw[toFuncField_eq_evalV];have hmap:mapV 4 (algebraMap F (QFF F)) (t2ChowW_V4 a b c) =
        t2ChowW_V4 (algebraMap F (QFF F) a) (algebraMap F (QFF F) b)
          (algebraMap F (QFF F) c):=by
      ext m;rcases m with ⟨⟨i,j,k⟩,_,_⟩
      simp only[mapV,t2ChowW_V4,t2DenW_V4,mkV4W,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,map_pow]
      split <;> simp[map_ofNat]
    rw[hmap,evalV_t2ChowW_V4]
  rw[htoW,htoC,div_eq_div_iff hW_ne (htoW▸hW_V4_ne)];have hchow:=t2_chowW_det_eq_aff (qfPoly_affXK_affYK F)
    (algebraMap F (QFF F) a) (algebraMap F (QFF F) b) (algebraMap F (QFF F) c)
  have h2':(t2MCol (1:QFF F) 0 0 (affXK F) (affYK F) 1).det =
      (t2Den (affXK F) (affYK F) 1)^3*(t2P3 (affXK F) (affYK F) 1)^3*Algebra.norm (QFF F) (algebraMap F (T2FuncField F) 1+algebraMap F (T2FuncField F) 1*t2YRoot F+algebraMap F (T2FuncField F) 1*t2ZRoot F):=by
    simpa only[map_one,map_zero,add_zero] using h2
  apply mul_left_cancel₀ hden_ne;linear_combination -t2DenW (affXK F) (affYK F) 1*h1+t2ChowW (algebraMap F (QFF F) a) (algebraMap F (QFF F) b)
      (algebraMap F (QFF F) c) (affXK F) (affYK F) 1*h2'+hchow
theorem t2Norm_chowX {F:Type*} [Field F] [CharZero F] (a b c:F) (hL:linFormV1 a b c≠0) :
    (t2Norm F (toFuncFieldUnit 1 (linFormV1 a b c) hL /
      toFuncFieldUnit 1 (linFormV1 1 0 0) linFormV1_100_ne_zero)).val =
      (t2MCol (algebraMap F (QFF F) a) (algebraMap F (QFF F) (b-a))
        (algebraMap F (QFF F) (c-a)) (affXK F) (affYK F) 1).det /
        ((t2Den (affXK F) (affYK F) 1)^3*(t2P3 (affXK F) (affYK F) 1)^3):=by
  have hval_eq:(toFuncFieldUnit 1 (linFormV1 a b c) hL /
      toFuncFieldUnit 1 (linFormV1 1 0 0) linFormV1_100_ne_zero).val =
      toFuncField 1 (linFormV1 a b c)/toFuncField 1 (linFormV1 1 0 0):=rfl
  rw[t2Norm_val,hval_eq,t2Proj2_linForm_ratio];have h:=t2MCol_det_eq_norm a (b-a) (c-a);rw[show a+(b-a)=b by ring,show a+(c-a)=c by ring] at h
  rw[h,mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero 3 (t2DenK_ne_zero F)) (pow_ne_zero 3 (t2P3K_ne_zero F)))]
section DVRVal
variable (R : Type*) {K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable def valR (a:R):ℕ:=(IsDiscreteValuationRing.addVal R a).toNat
lemma addVal_eq_coe_valR {a:R} (ha:a≠0) :
    IsDiscreteValuationRing.addVal R a=(valR R a:ℕ∞) :=
  (ENat.natCast_toNat (mt (IsDiscreteValuationRing.addVal_eq_top_iff (R:=R)).mp ha)).symm
lemma valR_one:valR R 1=0:=by simp[valR]
lemma valR_mul {a b:R} (ha:a≠0) (hb:b≠0):valR R (a*b)=valR R a+valR R b:=by
  have h:=(IsDiscreteValuationRing.addVal R).map_mul a b;rw[addVal_eq_coe_valR R (mul_ne_zero ha hb),addVal_eq_coe_valR R ha,addVal_eq_coe_valR R hb,←Nat.cast_add] at h;exact Nat.cast_injective h
lemma valR_pow {a:R} (ha:a≠0) (n:ℕ):valR R (a^n)=n*valR R a:=by
  induction n with
  | zero=>simp[valR_one]
  | succ k ih=>rw[pow_succ,valR_mul R (pow_ne_zero k ha) ha,ih];ring
lemma valR_neg (a:R):valR R (-a)=valR R a:=by
  by_cases ha:a=0
  · subst ha;simp
  · have h:=valR_mul R (show (-1:R)≠0 by intro h0;exact one_ne_zero (neg_eq_zero.mp h0)) ha
    have hm:valR R (-1:R)=0:=by
      have hm1:(-1:R)≠0:=fun h0=>one_ne_zero (neg_eq_zero.mp h0)
      have h2:=valR_mul R hm1 hm1;rw[show (-1:R)*-1=1 by ring,valR_one] at h2;omega
    simpa[hm] using h
lemma valR_eq_zero_iff_isUnit {a:R} (ha:a≠0):valR R a=0↔IsUnit a:=by
  rw[←IsDiscreteValuationRing.addVal_eq_zero_iff (R:=R),addVal_eq_coe_valR R ha,←Nat.cast_zero (R:=ℕ∞),ENat.natCast_inj]
lemma valR_add_ge_min {a b:R} (ha:a≠0) (hb:b≠0) (hab:a+b≠0) :
    min (valR R a) (valR R b)<= valR R (a+b):=by
  have h:=(IsDiscreteValuationRing.addVal R).map_add a b;rw[addVal_eq_coe_valR R ha,addVal_eq_coe_valR R hb,addVal_eq_coe_valR R hab] at h;rcases le_total (valR R a) (valR R b) with hle | hle
  · rw[min_eq_left hle];rw[min_eq_left (ENat.natCast_le_natCast.mpr hle)] at h;exact ENat.natCast_le_natCast.mp h
  · rw[min_eq_right hle];rw[min_eq_right (ENat.natCast_le_natCast.mpr hle)] at h;exact ENat.natCast_le_natCast.mp h
lemma valR_le_iff_dvd {a b:R} (ha:a≠0) (hb:b≠0):valR R a<= valR R b↔a ∣ b:=by
  rw[←IsDiscreteValuationRing.addVal_le_iff_dvd (R:=R),addVal_eq_coe_valR R ha,addVal_eq_coe_valR R hb,ENat.natCast_le_natCast]
lemma valR_uniformizer {ϖ:R} (hϖ:Irreducible ϖ):valR R ϖ=1:=by
  simp[valR,IsDiscreteValuationRing.addVal_uniformizer hϖ]
private lemma exists_frac_pair (x:K):∃ p:R × R,p.2≠0/\algebraMap R K p.1/algebraMap R K p.2=x:=by
  obtain ⟨a,b,hb,h⟩:=IsFractionRing.div_surjective R x;exact ⟨(a,b),mem_nonZeroDivisors_iff_ne_zero.mp hb,h⟩
noncomputable def valK (x:K):ℤ :=
  if x=0 then 0 else
    let p:=Classical.choose (exists_frac_pair R x)
    (valR R p.1:ℤ)-(valR R p.2:ℤ)
lemma valK_zero:valK R (0:K)=0:=by simp[valK]
lemma valK_eq_of_div {x:K} (hx:x≠0) {a b:R} (hb:b≠0)
    (hdiv:algebraMap R K a/algebraMap R K b=x) :
    valK R x=(valR R a:ℤ)-(valR R b:ℤ):=by
  simp only[valK,hx,↓reduceIte];let p:=Classical.choose (exists_frac_pair R x);have hp2:p.2≠0:=(Classical.choose_spec (exists_frac_pair R x)).1;have hp:algebraMap R K p.1/algebraMap R K p.2=x:=(Classical.choose_spec (exists_frac_pair R x)).2;have ha:a≠0:=fun h0=>hx (by rw[←hdiv,h0,map_zero,zero_div])
  have hp1:p.1≠0:=fun h0=>hx (by rw[←hp,h0,map_zero,zero_div])
  have hbK:algebraMap R K b≠0:=fun h0=>hb (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  have hp2K:algebraMap R K p.2≠0:=fun h0=>hp2 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  have hcr:p.1*b=a*p.2:=IsFractionRing.injective R K (by
    rw[map_mul,map_mul];have h1:=hp.trans hdiv.symm;exact (div_eq_div_iff hp2K hbK).mp h1)
  have hv:=congrArg (valR R) hcr;rw[valR_mul R hp1 hb,valR_mul R ha hp2] at hv;change (valR R p.1:ℤ)-(valR R p.2:ℤ)=_;omega
lemma valK_algebraMap {a:R} (ha:a≠0):valK R (algebraMap R K a)=(valR R a:ℤ):=by
  have haK:algebraMap R K a≠0:=fun h0=>ha (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  rw[valK_eq_of_div R haK (a:=a) (b:=1) one_ne_zero (by simp),valR_one,Nat.cast_zero,sub_zero]
lemma valK_algebraMap_nonneg (a:R):0<= valK R (algebraMap R K a):=by
  by_cases ha:a=0
  · subst ha;simp[valK_zero]
  · rw[valK_algebraMap R ha];positivity
lemma valK_one:valK R (1:K)=0:=by
  rw[show (1:K)=algebraMap R K 1 from (map_one _).symm,valK_algebraMap R one_ne_zero,valR_one,Nat.cast_zero]
lemma valK_mul {x y:K} (hx:x≠0) (hy:y≠0):valK R (x*y)=valK R x+valK R y:=by
  obtain ⟨⟨a,b⟩,hb0,h1⟩:=exists_frac_pair R x;dsimp only at hb0 h1;obtain ⟨⟨c,d⟩,hd0,h2⟩:=exists_frac_pair R y;dsimp only at hd0 h2;have ha0:a≠0:=fun h0=>hx (by rw[←h1,h0,map_zero,zero_div])
  have hc0:c≠0:=fun h0=>hy (by rw[←h2,h0,map_zero,zero_div])
  rw[valK_eq_of_div R hx hb0 h1,valK_eq_of_div R hy hd0 h2,valK_eq_of_div R (mul_ne_zero hx hy) (a:=a*c) (b:=b*d) (mul_ne_zero hb0 hd0)
      (by rw[map_mul,map_mul,←div_mul_div_comm,h1,h2]),valR_mul R ha0 hc0,valR_mul R hb0 hd0];push_cast;ring
lemma valK_inv {x:K} (hx:x≠0):valK R x⁻¹=-valK R x:=by
  have h:=valK_mul R hx (inv_ne_zero hx);rw[mul_inv_cancel₀ hx,valK_one] at h;omega
lemma valK_div {x y:K} (hx:x≠0) (hy:y≠0):valK R (x/y)=valK R x-valK R y:=by
  rw[div_eq_mul_inv,valK_mul R hx (inv_ne_zero hy),valK_inv R hy];ring
lemma valK_neg (x:K):valK R (-x)=valK R x:=by
  by_cases hx:x=0
  · subst hx;simp[valK_zero]
  · have hm1:(-1:K)≠0:=fun h0=>one_ne_zero (neg_eq_zero.mp h0)
    have h:=valK_mul R hm1 hx;have hm:valK R (-1:K)=0:=by
      rw[show (-1:K)=algebraMap R K (-1) by simp,valK_algebraMap R (fun h0=>one_ne_zero (neg_eq_zero.mp h0)),valR_neg,valR_one,Nat.cast_zero]
    simpa[hm] using h
lemma valK_pow {x:K} (hx:x≠0) (n:ℕ):valK R (x^n)=(n:ℤ)*valK R x:=by
  induction n with
  | zero=>simp[valK_one]
  | succ k ih=>rw[pow_succ,valK_mul R (pow_ne_zero k hx) hx,ih];push_cast;ring
lemma valK_zpow {x:K} (hx:x≠0) (n:ℤ):valK R (x^n)=n*valK R x:=by
  cases n with
  | ofNat m=>simpa using valK_pow R hx m
  | negSucc m=>rw[zpow_negSucc,valK_inv R (pow_ne_zero _ hx),valK_pow R hx,Int.negSucc_eq];push_cast;ring
lemma valK_prod {ι:Type*} (s:Finset ι) (f:ι->K) (hf:∀ i∈s,f i≠0) :
    valK R (∏ i∈s,f i)=∑ i∈s,valK R (f i):=by
  induction s using Finset.induction_on with
  | empty=>simp[valK_one]
  | insert a s ha ih =>
    rw[Finset.prod_insert ha,Finset.sum_insert ha,valK_mul R (hf a (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr fun i hi=>hf i (Finset.mem_insert_of_mem hi)),ih fun i hi=>hf i (Finset.mem_insert_of_mem hi)]
lemma valK_add_ge_min {x y:K} (hx:x≠0) (hy:y≠0) (hxy:x+y≠0) :
    min (valK R x) (valK R y)<= valK R (x+y):=by
  obtain ⟨⟨a,b⟩,hb0,h1⟩:=exists_frac_pair R x;dsimp only at hb0 h1;obtain ⟨⟨c,d⟩,hd0,h2⟩:=exists_frac_pair R y;dsimp only at hd0 h2;have ha0:a≠0:=fun h0=>hx (by rw[←h1,h0,map_zero,zero_div])
  have hc0:c≠0:=fun h0=>hy (by rw[←h2,h0,map_zero,zero_div])
  have hbK:algebraMap R K b≠0:=fun h0=>hb0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  have hdK:algebraMap R K d≠0:=fun h0=>hd0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  have hsum:algebraMap R K (a*d+c*b)/algebraMap R K (b*d)=x+y:=by
    rw[map_add,map_mul,map_mul,map_mul,←h1,←h2];field_simp[hbK,hdK]
  have hnum0:a*d+c*b≠0:=fun h0=>hxy (by rw[←hsum,h0,map_zero,zero_div])
  rw[valK_eq_of_div R hx hb0 h1,valK_eq_of_div R hy hd0 h2,valK_eq_of_div R hxy (a:=a*d+c*b) (b:=b*d) (mul_ne_zero hb0 hd0) hsum,valR_mul R hb0 hd0];have hm:=valR_add_ge_min R (mul_ne_zero ha0 hd0) (mul_ne_zero hc0 hb0) hnum0;rw[valR_mul R ha0 hd0,valR_mul R hc0 hb0] at hm;omega
lemma valK_algebraMap_eq_zero_iff_isUnit {a:R} (ha:a≠0) :
    valK R (algebraMap R K a)=0↔IsUnit a:=by
  rw[valK_algebraMap R ha,Nat.cast_eq_zero,valR_eq_zero_iff_isUnit R ha]
lemma exists_mem_R_of_valK_nonneg {x:K} (hx:x≠0) (hnn:0<= valK R x) :
    ∃ a:R,algebraMap R K a=x:=by
  obtain ⟨⟨a,b⟩,hb0,h1⟩:=exists_frac_pair R x;dsimp only at hb0 h1;have ha0:a≠0:=fun h0=>hx (by rw[←h1,h0,map_zero,zero_div])
  rw[valK_eq_of_div R hx hb0 h1] at hnn;obtain ⟨c,hc⟩:=(valR_le_iff_dvd R hb0 ha0).mp (by omega)
  refine ⟨c,?_⟩;have hbK:algebraMap R K b≠0:=fun h0=>hb0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  rw[←h1,hc,map_mul,mul_div_cancel_left₀ _ hbK]
lemma valK_rat_eq_mul_padicValRat [CharZero K] (q:ℕ) [Fact q.Prime]
    (hq_mem:(q:R)∈IsLocalRing.maximalIdeal R) {r:ℚ} (hr:r≠0) :
    valK R (Rat.castHom K r)=valK R ((q:ℕ):K)*padicValRat q r:=by
  have hqK_ne:((q:ℕ):K)≠0:=Nat.cast_ne_zero.mpr (Fact.out:q.Prime).ne_zero;have hp_not_mem:∀ n:ℕ,¬ (q ∣ n)->n≠0->IsUnit (n:R):=fun n hnd _=>by
    have hcop:Nat.gcd q n=1:=(Fact.out:q.Prime).coprime_iff_not_dvd.mpr hnd;have huv:=Nat.gcd_eq_gcd_ab q n;rw[hcop,Nat.cast_one] at huv
    by_contra hnu
    have h1:(1:R)∈IsLocalRing.maximalIdeal R:=by
      have hcast:(((q:ℤ)*Nat.gcdA q n+(n:ℤ)*Nat.gcdB q n:ℤ):R)=1:=by rw[←huv,Int.cast_one]
      rw[←hcast];push_cast;exact (IsLocalRing.maximalIdeal R).add_mem ((IsLocalRing.maximalIdeal R).mul_mem_right _ hq_mem)
        ((IsLocalRing.maximalIdeal R).mul_mem_right _ ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
    exact IsLocalRing.maximalIdeal.isMaximal R |>.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hnat:∀ n:ℕ,n≠0->valK R ((n:ℕ):K)=valK R ((q:ℕ):K)*(n.factorization q:ℤ):=fun n hn=>by
    let k:=n.factorization q;let m:=n/q^k;have hnd:¬ (q ∣ m):=Nat.not_dvd_ordCompl Fact.out hn;have hne_mul:q^k*m=n:=Nat.mul_div_cancel' (Nat.ordProj_dvd n q);have hm0:m≠0:=fun h0=>hn (by rw[←hne_mul,h0,mul_zero])
    have hm_ne:(m:R)≠0:=fun h0=>hm0 (Nat.cast_injective (R:=K) (by
      rw[←show algebraMap R K (m:R)=((m:ℕ):K) by simp,h0,map_zero,Nat.cast_zero]))
    have hvm:valK R ((m:ℕ):K)=0:=by
      rw[show ((m:ℕ):K)=algebraMap R K (m:R) by simp]
      exact (valK_algebraMap_eq_zero_iff_isUnit R hm_ne).mpr (hp_not_mem m hnd hm0)
    conv_lhs=>rw[←hne_mul]
    rw[Nat.cast_mul,Nat.cast_pow,valK_mul R (pow_ne_zero k hqK_ne) (Nat.cast_ne_zero.mpr hm0),valK_pow R hqK_ne k,hvm];ring
  have hr_eq:Rat.castHom K r=((r.num:ℤ):K)/((r.den:ℕ):K):=by
    change (r:K)=_;rw[Rat.cast_def]
  have hnum0:r.num≠0:=Rat.num_ne_zero.mpr hr;have hden0:r.den≠0:=r.den_nz;rw[hr_eq,valK_div R (Int.cast_ne_zero.mpr hnum0) (Nat.cast_ne_zero.mpr hden0)];have hnum_abs:valK R ((r.num:ℤ):K)=valK R ((r.num.natAbs:ℕ):K):=by
    rcases Int.natAbs_eq r.num with h | h
    · conv_lhs=>rw[h]
      simp only[Int.cast_natCast]
    · conv_lhs=>rw[h]
      simp only[Int.cast_neg,Int.cast_natCast,valK_neg]
  rw[hnum_abs,hnat r.num.natAbs (Int.natAbs_ne_zero.mpr hnum0),hnat r.den hden0,padicValRat_def,Nat.factorization_def r.num.natAbs Fact.out,Nat.factorization_def r.den Fact.out];have h1:(padicValInt q r.num:ℤ)=(multiplicity q r.num.natAbs:ℤ):=rfl;rw[h1];ring
lemma valK_prime_pos [CharZero K] (q:ℕ) [Fact q.Prime]
    (hq_mem:(q:R)∈IsLocalRing.maximalIdeal R):0< valK R ((q:ℕ):K):=by
  have hqR:(q:R)≠0:=fun h0 =>
    (Fact.out:q.Prime).ne_zero (Nat.cast_injective (R:=K) (by
      rw[←show algebraMap R K (q:R)=((q:ℕ):K) by simp,h0,map_zero,Nat.cast_zero]))
  have hnn:0<= valK R ((q:ℕ):K):=by
    rw[show ((q:ℕ):K)=algebraMap R K (q:R) by simp];exact valK_algebraMap_nonneg R _
  have hne:valK R ((q:ℕ):K)≠0:=fun h0=>by
    rw[show ((q:ℕ):K)=algebraMap R K (q:R) by simp,valK_algebraMap_eq_zero_iff_isUnit R hqR] at h0
    exact (IsLocalRing.mem_maximalIdeal (q:R)).mp hq_mem h0
  omega
end DVRVal
end Stage4
end BdmtvSplitCartan13

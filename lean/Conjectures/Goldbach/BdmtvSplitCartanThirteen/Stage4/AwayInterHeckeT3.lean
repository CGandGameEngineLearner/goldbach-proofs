import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayInterHecke

-- SPDX-License-Identifier: Apache-2.0

universe u v

namespace BdmtvSplitCartan13
namespace Stage4
open scoped Polynomial Classical
open Stage2
private abbrev QFF:=QfFuncField
private instance fact13_of_charZero (F:Type*) [Field F] [CharZero F]:Fact ((13:F)≠0) :=
  ⟨by norm_num⟩
lemma exists_res_algHom {F S:Type*} [Field F] [CommRing S] [Algebra F S]
    (I:Ideal S) (hmax:I.IsMaximal) (hfin:Module.finrank F (S ⧸ I)=1) :
    ∃ φ:S →ₐ[F] F,RingHom.ker φ.toRingHom=I:=by
  have:Nontrivial (S ⧸ I):=Ideal.Quotient.nontrivial_iff.mpr hmax.ne_top;have:FiniteDimensional F (S ⧸ I):=Module.finite_of_finrank_pos (by omega)
  have hinj:Function.Injective (Algebra.ofId F (S ⧸ I)):=RingHom.injective _
  have hsurj:Function.Surjective (Algebra.ofId F (S ⧸ I)).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=(Algebra.ofId F (S ⧸ I)).toLinearMap) (by rw[Module.finrank_self,hfin])).mp hinj
  let e:F ≃ₐ[F] (S ⧸ I):=AlgEquiv.ofBijective (Algebra.ofId F (S ⧸ I)) ⟨hinj,hsurj⟩;refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ F I),?_⟩;ext x;change e.symm (Ideal.Quotient.mk I x)=0↔x∈I;rw[map_eq_zero_iff e.symm e.symm.injective,Ideal.Quotient.eq_zero_iff_mem]
private lemma map_t2Den_t2P3 {A B:Type*} [CommRing A] [CommRing B] (f:A →+* B) (x y z:A) :
    f ((t2Den x y z)^3*(t2P3 x y z)^3)=(t2Den (f x) (f y) (f z))^3*(t2P3 (f x) (f y) (f z))^3:=by
  simp only[t2Den,t2P3,map_mul,map_pow,map_add,map_sub,map_ofNat]
private lemma map_t2MCol_det {A B:Type*} [CommRing A] [CommRing B] (f:A →+* B) (a b c x y z:A) :
    f (t2MCol a b c x y z).det=(t2MCol (f a) (f b) (f c) (f x) (f y) (f z)).det:=by
  rw[Matrix.det_fin_three,Matrix.det_fin_three];simp only[t2MCol,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,t2Den,t2E1z,t2E2z,t2E3z,t2P0,t2P1,t2P2,t2P3,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
private noncomputable def t2MColMv {S:Type*} [CommRing S] (xa ya:S):MvPolynomial (Fin 3) S :=
  (t2MCol (MvPolynomial.X 0) (MvPolynomial.X 1-MvPolynomial.X 0) (MvPolynomial.X 2-MvPolynomial.X 0)
    (MvPolynomial.C xa) (MvPolynomial.C ya) 1).det
private lemma eval₂_t2MColMv {S A:Type*} [CommRing S] [CommRing A] (f:S →+* A) (xa ya:S) (a b c:A) :
    MvPolynomial.eval₂ f ![a,b,c] (t2MColMv xa ya)=(t2MCol a (b-a) (c-a) (f xa) (f ya) 1).det:=by
  rw[←MvPolynomial.coe_eval₂Hom,t2MColMv,map_t2MCol_det];have hx0:MvPolynomial.eval₂Hom f ![a,b,c] (MvPolynomial.X 0)=a:=MvPolynomial.eval₂Hom_X' f ![a,b,c] 0
  have hx1:MvPolynomial.eval₂Hom f ![a,b,c] (MvPolynomial.X 1-MvPolynomial.X 0)=b-a:=by
    rw[map_sub,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X'];rfl
  have hx2:MvPolynomial.eval₂Hom f ![a,b,c] (MvPolynomial.X 2-MvPolynomial.X 0)=c-a:=by
    rw[map_sub,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X'];rfl
  have hca:MvPolynomial.eval₂Hom f ![a,b,c] (MvPolynomial.C xa)=f xa:=MvPolynomial.eval₂Hom_C f ![a,b,c] xa;have hcb:MvPolynomial.eval₂Hom f ![a,b,c] (MvPolynomial.C ya)=f ya:=MvPolynomial.eval₂Hom_C f ![a,b,c] ya;rw[hx0,hx1,hx2,hca,hcb,map_one]
private lemma linFormV1_ne_zero_of_coords {L:Type*} [CommRing L] {a b c:L}
    (h:a≠0\/b≠0\/c≠0):linFormV1 a b c≠0:=fun h0=>by
  rcases h with ha | hb | hc
  · have:=congrFun h0 ⟨(1,0,0),by decide⟩
    simp only[linFormV1,monToV,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at this;exact ha (by norm_num [redMonCoeff] at this;exact this)
  · have:=congrFun h0 ⟨(0,1,0),by decide⟩
    simp only[linFormV1,monToV,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at this;exact hb (by norm_num [redMonCoeff] at this;exact this)
  · have:=congrFun h0 ⟨(0,0,1),by decide⟩
    simp only[linFormV1,monToV,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at this;exact hc (by norm_num [redMonCoeff] at this;exact this)
private lemma exists_line_avoiding_finset {L:Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (S:Finset (Place L)) :
    ∃ a b c:L,∃ hL:linFormV1 a b c≠0,Disjoint (divHom 1 (linFormV1 a b c) hL).support S:=by
  choose Pt hPt using fun v:Place L=>Stage3.exists_ptPlace_of_isAlgClosed v
  let bad:Finset (L × L × L):=S.image fun v =>
    let t:=Quotient.out (Pt v);(t.x,t.y,t.z)
  have hex:∃ a b c:L,(a≠0\/b≠0\/c≠0)/\∀ p∈bad,a*p.1+b*p.2.1+c*p.2.2≠0:=by
    let P_t:Polynomial L:=∏ p∈bad,(Polynomial.C p.1+Polynomial.C p.2.1*Polynomial.X+Polynomial.C p.2.2*Polynomial.X^2)
    have hP_ne:P_t≠0:=Finset.prod_ne_zero_iff.mpr fun p hp h0=>by
      rcases Finset.mem_image.mp hp with ⟨v,_,rfl⟩
      have hc0:(Quotient.out (Pt v)).x=0:=by simpa using congrArg (fun q=>q.coeff 0) h0
      have hc1:(Quotient.out (Pt v)).y=0:=by simpa using congrArg (fun q=>q.coeff 1) h0
      have hc2:(Quotient.out (Pt v)).z=0:=by simpa using congrArg (fun q=>q.coeff 2) h0
      rcases (Quotient.out (Pt v)).hne with h | h | h <;> [exact h hc0;exact h hc1;exact h hc2]
    obtain ⟨t0,ht0⟩:=Infinite.exists_notMem_finset P_t.roots.toFinset;have hev:P_t.eval t0≠0:=fun h0=>ht0 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr h0))
    refine ⟨1,t0,t0^2,Or.inl one_ne_zero,fun p hp h0=>hev ?_⟩
    rw[Polynomial.eval_prod]
    exact Finset.prod_eq_zero hp (by
      simp only[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow];linear_combination h0)
  rcases hex with ⟨a,b,c,habc,hall⟩
  have hL:linFormV1 a b c≠0:=linFormV1_ne_zero_of_coords habc;refine ⟨a,b,c,hL,Finset.disjoint_right.mpr fun v hv hmem=>?_⟩
  have hv_pos:0< divHom 1 (linFormV1 a b c) hL v :=
    lt_of_le_of_ne (divHom_nonneg 1 _ hL v) (Ne.symm (Finsupp.mem_support_iff.mp hmem))
  have hpt:ptPlace (mkPt (Quotient.out (Pt v)).x (Quotient.out (Pt v)).y (Quotient.out (Pt v)).z
      (Quotient.out (Pt v)).hne (Quotient.out (Pt v)).hQ)=v:=by
    change ptPlace ⟦Quotient.out (Pt v)⟧=v;rw[Quotient.out_eq,hPt v]
  rw[←hpt,divHom_ptPlace_pos_iff,evalV_linFormV1 _ _ _ _ _ _ (Quotient.out (Pt v)).hQ] at hv_pos;exact hall _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩) hv_pos
private lemma mem_support_T2Place_proj2 {F:Type*} [Field F] [CharZero F]
    (v:Place F) (W:IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :
    t2Proj2Place v W∈(T2Place v).support:=by
  rw[Finsupp.mem_support_iff]
  have hpos:0< T2Place v (t2Proj2Place v W):=by
    rw[T2Place,finsupp_sum_apply]
    refine Finset.sum_pos' (fun W' _ =>
      mul_nonneg (Nat.cast_nonneg _) (Finsupp.single_nonneg.mpr (by norm_num) _)) ⟨W,Finset.mem_univ W,?_⟩
    rw[Finsupp.smul_apply,smul_eq_mul];change 0< ((t2InertiaDeg _ _*t2RamIdx v W:ℕ):ℤ)*(Finsupp.single (t2Proj2Place v W) (1:ℤ)) (t2Proj2Place v W);rw[Finsupp.single_eq_same,mul_one]
    exact_mod_cast Nat.mul_pos (t2InertiaDeg_pos _ _) (t2RamIdx_pos v W)
  omega
private lemma disjoint_T2Place_of_ordAt_t2Norm_nonneg {L:Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (v:Place L) (B:V 1 L) (hB:B≠0)
    (hord:∀ (A:V 1 L) (hA:A≠0),Disjoint (divHom 1 A hA).support (T2Place v).support->0<= ordAt v (t2Norm L (toFuncFieldUnit 1 A hA/toFuncFieldUnit 1 B hB))) :
    Disjoint (divHom 1 B hB).support (T2Place v).support:=by
  obtain ⟨a,b,c,hA,hA_disj⟩:=exists_line_avoiding_finset (T2Place v).support;let g:=toFuncFieldUnit 1 (linFormV1 a b c) hA/toFuncFieldUnit 1 B hB
  have hsum:0<= ∑ W:IsDedekindDomain.HeightOneSpectrum (t2IntRing v),((t2InertiaDeg v W*t2Proj2RamIdx v W:ℕ):ℤ)*ordAt (t2Proj2Place v W) g:=by
    have h1:=congrFun (congrArg DFunLike.coe (T2Div_divFuncRaw g)) v;rw[divFuncRaw_apply,T2Div_apply] at h1;simpa[divFuncRaw_apply] using h1.symm▸hord _ hA hA_disj
  have hle:∀ W:IsDedekindDomain.HeightOneSpectrum (t2IntRing v),ordAt (t2Proj2Place v W) g<= 0:=fun W=>by
    have hmem:=mem_support_T2Place_proj2 v W
    have hA0:divHom 1 (linFormV1 a b c) hA (t2Proj2Place v W)=0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hA_disj hmem)
    have hBn:=divHom_nonneg 1 B hB (t2Proj2Place v W)
    have hord_g:ordAt (t2Proj2Place v W) g =
        divHom 1 (linFormV1 a b c) hA (t2Proj2Place v W)-divHom 1 B hB (t2Proj2Place v W):=by
      dsimp only[g];rw[ordAt_div];simp only[divHom,Finsupp.add_apply,divFuncRaw_apply];omega
    simp only[Finsupp.zero_apply] at hBn;omega
  have hall0:∀ W:IsDedekindDomain.HeightOneSpectrum (t2IntRing v),ordAt (t2Proj2Place v W) g=0:=fun W=>by
    have hterm_le:∀ W':IsDedekindDomain.HeightOneSpectrum (t2IntRing v),((t2InertiaDeg v W'*t2Proj2RamIdx v W':ℕ):ℤ)*ordAt (t2Proj2Place v W') g<= 0:=fun W' =>
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hle W')
    have hzero:((t2InertiaDeg v W*t2Proj2RamIdx v W:ℕ):ℤ)*ordAt (t2Proj2Place v W) g=0:=by
      have hrest:∑ W'∈Finset.univ.erase W,((t2InertiaDeg v W'*t2Proj2RamIdx v W':ℕ):ℤ)*ordAt (t2Proj2Place v W') g<= 0 :=
        Finset.sum_nonpos fun W' _=>hterm_le W'
      have hsplit:=Finset.add_sum_erase Finset.univ
        (fun W'=>((t2InertiaDeg v W'*t2Proj2RamIdx v W':ℕ):ℤ)*ordAt (t2Proj2Place v W') g)
        (Finset.mem_univ W)
      have hWle:=hterm_le W;omega
    have hpos:(0:ℤ)< ((t2InertiaDeg v W*t2Proj2RamIdx v W:ℕ):ℤ):=by
      exact_mod_cast Nat.mul_pos (t2InertiaDeg_pos v W) (t2Proj2RamIdx_pos v W)
    exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hpos)
  rw[Finset.disjoint_right];intro u hu hBu
  have hEx:∃ W:IsDedekindDomain.HeightOneSpectrum (t2IntRing v),t2Proj2Place v W=u:=by
    by_contra hnot;push Not at hnot
    have h0:T2Place v u=0:=by
      rw[T2Place,finsupp_sum_apply];refine Finset.sum_eq_zero fun W' _=>?_
      rw[Finsupp.smul_apply,smul_eq_mul];change ((t2InertiaDeg _ _*t2RamIdx v W':ℕ):ℤ)*(Finsupp.single (t2Proj2Place v W') (1:ℤ)) u=0;rw[Finsupp.single_eq_of_ne (Ne.symm (hnot W')),mul_zero]
    exact Finsupp.mem_support_iff.mp hu h0
  rcases hEx with ⟨W,rfl⟩
  have hA0:divHom 1 (linFormV1 a b c) hA (t2Proj2Place v W)=0 :=
    Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hA_disj hu)
  have hord_g:ordAt (t2Proj2Place v W) g =
      divHom 1 (linFormV1 a b c) hA (t2Proj2Place v W)-divHom 1 B hB (t2Proj2Place v W):=by
    dsimp only[g];rw[ordAt_div];simp only[divHom,Finsupp.add_apply,divFuncRaw_apply];omega
  have hg0:=hall0 W;exact Finsupp.mem_support_iff.mp hBu (by omega)
private lemma eq_linFormV1 {L:Type*} [CommRing L] (A:V 1 L) :
    A=linFormV1 (A ⟨(1,0,0),by decide⟩) (A ⟨(0,1,0),by decide⟩) (A ⟨(0,0,1),by decide⟩):=by
  ext m;rcases m with ⟨⟨i,j,k⟩,hdeg,_⟩;dsimp only at hdeg
  have:(i,j,k)=(1,0,0)\/(i,j,k)=(0,1,0)\/(i,j,k)=(0,0,1):=by
    rcases (by omega:(i=1/\j=0/\k=0)\/(i=0/\j=1/\k=0)\/(i=0/\j=0/\k=1)) with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp
  rcases this with h | h | h
  · rcases Prod.mk.inj h with ⟨rfl,h'⟩;rcases Prod.mk.inj h' with ⟨rfl,rfl⟩
    simp only[linFormV1,monToV,Pi.add_apply,Pi.smul_apply,smul_eq_mul];norm_num [redMonCoeff]
  · rcases Prod.mk.inj h with ⟨rfl,h'⟩;rcases Prod.mk.inj h' with ⟨rfl,rfl⟩
    simp only[linFormV1,monToV,Pi.add_apply,Pi.smul_apply,smul_eq_mul];norm_num [redMonCoeff]
  · rcases Prod.mk.inj h with ⟨rfl,h'⟩;rcases Prod.mk.inj h' with ⟨rfl,rfl⟩
    simp only[linFormV1,monToV,Pi.add_apply,Pi.smul_apply,smul_eq_mul];norm_num [redMonCoeff]
theorem evalDiv_T2Place_chowW {L:Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {x y z:L} (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0) (hW:t2DenW x y z≠0) :
    let P:=mkPt x y z hne hQ
    Disjoint (divHom 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero).support (T2Place (ptPlace P)).support/\∀ (a b c:L) (hL:linFormV1 a b c≠0),Disjoint (divHom 1 (linFormV1 a b c) hL).support (T2Place (ptPlace P)).support->evalDiv (toFuncFieldUnit 1 (linFormV1 a b c) hL /
          toFuncFieldUnit 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero) (T2Place (ptPlace P)) =
        t2ChowW a (b-a) (c-a) x y z/t2DenW x y z:=by
  intro P
  have hW_V4_ne:t2DenW_V4 L≠0:=fun h0=>by
    have:=congrFun h0 ⟨(4,0,0),by decide⟩;norm_num [t2DenW_V4,mkV4W] at this
  have hW_ord:divHom 4 (t2DenW_V4 L) hW_V4_ne (ptPlace P)=0 :=
    le_antisymm (not_lt.mp fun hp=>hW (by
      have:=(divHom_ptPlace_pos_iff 4 _ hW_V4_ne x y z hne hQ).mp hp;rwa[evalV_t2DenW_V4] at this)) (divHom_nonneg 4 _ hW_V4_ne _)
  have hdisjW:Disjoint (divHom 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero).support
      (T2Place (ptPlace P)).support:=by
    refine disjoint_T2Place_of_ordAt_t2Norm_nonneg (ptPlace P) _ linFormV1_111_ne_zero fun A hA _=>?_
    have hA_eq:=eq_linFormV1 A;set a:=A ⟨(1,0,0),by decide⟩;set b:=A ⟨(0,1,0),by decide⟩;set c:=A ⟨(0,0,1),by decide⟩
    have hL':linFormV1 a (a+(b-a)) (a+(c-a))≠0:=by
      rw[show a+(b-a)=b by ring,show a+(c-a)=c by ring,←hA_eq];exact hA
    have ht:=t2Norm_chowW a (b-a) (c-a) hL'
    have hu_eq:toFuncFieldUnit 1 A hA=toFuncFieldUnit 1 (linFormV1 a (a+(b-a)) (a+(c-a))) hL' :=
      Units.ext (by change toFuncField 1 A = toFuncField 1 _; congr 1
                    rw[show a+(b-a)=b by ring,show a+(c-a)=c by ring];exact hA_eq)
    rw[hu_eq]
    have hnum_ne:t2ChowW_V4 a (b-a) (c-a)≠0:=fun h0=>by
      have htf0:toFuncField 4 (t2ChowW_V4 a (b-a) (c-a))=0:=by rw[h0,map_zero]
      rw[htf0,zero_div] at ht;exact (t2Norm L _).ne_zero ht
    have hnorm_u:t2Norm L (toFuncFieldUnit 1 (linFormV1 a (a+(b-a)) (a+(c-a))) hL' /
        toFuncFieldUnit 1 (linFormV1 1 1 1) linFormV1_111_ne_zero) =
        toFuncFieldUnit 4 (t2ChowW_V4 a (b-a) (c-a)) hnum_ne/toFuncFieldUnit 4 (t2DenW_V4 L) hW_V4_ne :=
      Units.ext ht
    rw[hnorm_u,ordAt_div];have hnn:=divHom_nonneg 4 (t2ChowW_V4 a (b-a) (c-a)) hnum_ne (ptPlace P);simp only[divHom,Finsupp.add_apply,divFuncRaw_apply,Finsupp.zero_apply] at hW_ord hnn;omega
  refine ⟨hdisjW,fun a b c hL hdisjL=>?_⟩
  have hord0:∀ u∈(T2Place (ptPlace P)).support,ordAt u (toFuncFieldUnit 1 (linFormV1 a b c) hL /
        toFuncFieldUnit 1 (linFormV1 1 1 1) linFormV1_111_ne_zero)=0:=fun u hu=>by
    have h1:divHom 1 (linFormV1 a b c) hL u=0:=Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisjL hu)
    have h2:divHom 1 (linFormV1 (1:L) 1 1) linFormV1_111_ne_zero u=0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisjW hu)
    rw[ordAt_div];simp only[divHom,Finsupp.add_apply,divFuncRaw_apply] at h1 h2;omega
  rw[←Stage3.normRes_t2Norm_eq_evalDiv_T2Place (ptPlace P) _ hord0]
  have hL':linFormV1 a (a+(b-a)) (a+(c-a))≠0:=by
    rw[show a+(b-a)=b by ring,show a+(c-a)=c by ring];exact hL
  have hu_eq:toFuncFieldUnit 1 (linFormV1 a b c) hL =
      toFuncFieldUnit 1 (linFormV1 a (a+(b-a)) (a+(c-a))) hL' :=
    Units.ext (by change toFuncField 1 _ = toFuncField 1 _; congr 1
                  rw[show a+(b-a)=b by ring,show a+(c-a)=c by ring])
  rw[hu_eq,t2Norm_chowW a (b-a) (c-a) hL']
  have hnr:=normRes_ptPlace_divHomRatio (t2ChowW_V4 a (b-a) (c-a)) (t2DenW_V4 L) hne hQ
    (by rw[evalV_t2DenW_V4];exact hW)
  simpa only[evalV_t2ChowW_V4,evalV_t2DenW_V4] using hnr
theorem evalDiv_T2Place_chowX {L:Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {x y:L} (hQ:qfPoly x y 1=0) (hD:t2Den x y 1≠0) (hP3:t2P3 x y 1≠0) :
    let P:=mkPt x y 1 (Or.inr (Or.inr one_ne_zero)) hQ
    Disjoint (divHom 1 (linFormV1 (1:L) 0 0) linFormV1_100_ne_zero).support (T2Place (ptPlace P)).support/\∀ (a b c:L) (hL:linFormV1 a b c≠0),Disjoint (divHom 1 (linFormV1 a b c) hL).support (T2Place (ptPlace P)).support->evalDiv (toFuncFieldUnit 1 (linFormV1 a b c) hL /
          toFuncFieldUnit 1 (linFormV1 (1:L) 0 0) linFormV1_100_ne_zero) (T2Place (ptPlace P)) =
        (t2MCol a (b-a) (c-a) x y 1).det/((t2Den x y 1)^3*(t2P3 x y 1)^3):=by
  intro P;set v:=ptPlace P;have hZ_ne:linFormV1 (0:L) 0 1≠0:=linFormV1_ne_zero_of_coords (Or.inr (Or.inr one_ne_zero));have hY_ne:linFormV1 (0:L) 1 0≠0:=linFormV1_ne_zero_of_coords (Or.inr (Or.inl one_ne_zero))
  have hZ0:divHom 1 (linFormV1 (0:L) 0 1) hZ_ne v=0 :=
    le_antisymm (not_lt.mp fun hp=>one_ne_zero (α:=L) (by
      have:=(divHom_ptPlace_pos_iff 1 (linFormV1 (0:L) 0 1) hZ_ne x y (1:L)
        (Or.inr (Or.inr one_ne_zero)) hQ).mp hp
      rw[evalV_linFormV1 (0:L) 0 1 x y 1 hQ] at this;simp at this)) (divHom_nonneg 1 _ hZ_ne _)
  have hlin:∀ u w t:L,toFuncField 1 (linFormV1 u w t) =
      algebraMap L (QFF L) u*affXK L+algebraMap L (QFF L) w*affYK L+algebraMap L (QFF L) t:=fun u w t=>by
    rw[toFuncField_eq_evalV]
    have hm:mapV 1 (algebraMap L (QFF L)) (linFormV1 u w t) =
        linFormV1 (algebraMap L (QFF L) u) (algebraMap L (QFF L) w) (algebraMap L (QFF L) t):=by
      ext m;simp[mapV,linFormV1,monToV,Algebra.smul_def]
    rw[hm,evalV_linFormV1 _ _ _ _ _ _ (qfPoly_affXK_affYK L),mul_one]
  have hmem_of_lin:∀ (u w t:L) (hL:linFormV1 u w t≠0),algebraMap L (QFF L) u*affXK L+algebraMap L (QFF L) w*affYK L+algebraMap L (QFF L) t∈placeValRing v:=fun u w t hL=>mem_valRing_of_HasOrdGe fun hne=>by
    have hu:Units.mk0 _ hne=toFuncFieldUnit 1 (linFormV1 u w t) hL/toFuncFieldUnit 1 _ hZ_ne :=
      Units.ext (by change _=toFuncField 1 _/toFuncField 1 _;rw[hlin,hlin];simp)
    rw[hu,ordAt_div];have h2:=divHom_nonneg 1 (linFormV1 u w t) hL v;simp only[divHom,Finsupp.add_apply,divFuncRaw_apply,Finsupp.zero_apply] at hZ0 h2;omega
  have hmem_x:affXK L∈placeValRing v:=by simpa using hmem_of_lin 1 0 0 linFormV1_100_ne_zero
  have hmem_y:affYK L∈placeValRing v:=by simpa using hmem_of_lin 0 1 0 hY_ne
  have hord1_lin:∀ (u w t:L) (hL:linFormV1 u w t≠0),u*x+w*y+t=0->HasOrdGe v (algebraMap L (QFF L) u*affXK L+algebraMap L (QFF L) w*affYK L+algebraMap L (QFF L) t) 1:=fun u w t hL h0 hne=>by
    have hu:Units.mk0 _ hne=toFuncFieldUnit 1 (linFormV1 u w t) hL/toFuncFieldUnit 1 _ hZ_ne :=
      Units.ext (by change _=toFuncField 1 _/toFuncField 1 _;rw[hlin,hlin];simp)
    rw[hu,ordAt_div]
    have hpos1:0< divHom 1 (linFormV1 u w t) hL v :=
      (divHom_ptPlace_pos_iff 1 _ hL x y (1:L) (Or.inr (Or.inr one_ne_zero)) hQ).mpr
        (by rw[evalV_linFormV1 _ _ _ _ _ _ hQ,mul_one];exact h0)
    simp only[divHom,Finsupp.add_apply,divFuncRaw_apply] at hZ0 hpos1;omega
  obtain ⟨ψ,hψ_ker⟩:=exists_res_algHom (IsLocalRing.maximalIdeal (placeValRing v)) inferInstance
    (by rw[finrank_placeValRing_quot,Stage3.placeDeg_eq_one_of_isAlgClosed v])
  have hψ_coord:∀ (f:QFF L) (hf:f∈placeValRing v) (c:L),HasOrdGe v (f-algebraMap L (QFF L) c) 1->ψ ⟨f,hf⟩=c:=fun f hf c hsub=>by
    have hm:(⟨f,hf⟩:placeValRing v)-algebraMap L (placeValRing v) c∈IsLocalRing.maximalIdeal (placeValRing v):=by
      by_cases h0:f-algebraMap L (QFF L) c=0
      · rw[show (⟨f,hf⟩:placeValRing v)-algebraMap L (placeValRing v) c=0 from Subtype.ext h0];exact Ideal.zero_mem _
      · exact (mem_maximalIdeal_placeValRing_iff v _).mpr (Or.inr ⟨h0,hsub h0⟩)
    have h0:ψ (⟨f,hf⟩-algebraMap L (placeValRing v) c)=0 :=
      (RingHom.mem_ker (f:=ψ.toRingHom)).mp (by rw[hψ_ker];exact hm)
    rw[map_sub,AlgHom.commutes] at h0;exact sub_eq_zero.mp h0
  have hψ_x:ψ ⟨affXK L,hmem_x⟩=x:=hψ_coord _ hmem_x x (by
    simpa[sub_eq_add_neg] using hord1_lin 1 0 (-x) (linFormV1_ne_zero_of_coords (Or.inl one_ne_zero)) (by ring))
  have hψ_y:ψ ⟨affYK L,hmem_y⟩=y:=hψ_coord _ hmem_y y (by
    simpa[sub_eq_add_neg] using hord1_lin 0 1 (-y) (linFormV1_ne_zero_of_coords (Or.inr (Or.inl one_ne_zero))) (by ring))
  let xR:placeValRing v:=⟨affXK L,hmem_x⟩;let yR:placeValRing v:=⟨affYK L,hmem_y⟩
  have hval_den:((t2Den xR yR 1)^3*(t2P3 xR yR 1)^3).val =
      (t2Den (affXK L) (affYK L) 1)^3*(t2P3 (affXK L) (affYK L) 1)^3 :=
    (map_t2Den_t2P3 (placeValRing v).subtype xR yR 1).trans (by simp only[map_one];rfl)
  have hψ_den:ψ ((t2Den xR yR 1)^3*(t2P3 xR yR 1)^3)=(t2Den x y 1)^3*(t2P3 x y 1)^3:=by
    have h1:ψ xR=x:=hψ_x;have h2:ψ yR=y:=hψ_y;exact (map_t2Den_t2P3 ψ.toRingHom xR yR 1).trans (by rw[AlgHom.toRingHom_eq_coe,RingHom.coe_coe,h1,h2,map_one])
  have hden_ne:(t2Den x y 1)^3*(t2P3 x y 1)^3≠0:=mul_ne_zero (pow_ne_zero 3 hD) (pow_ne_zero 3 hP3)
  have hdenK_ne:(t2Den (affXK L) (affYK L) 1)^3*(t2P3 (affXK L) (affYK L) 1)^3≠0 :=
    mul_ne_zero (pow_ne_zero 3 (t2DenK_ne_zero L)) (pow_ne_zero 3 (t2P3K_ne_zero L))
  have hden_ord:ordAt v (Units.mk0 _ hdenK_ne)=0:=by
    have hnot:(t2Den xR yR 1)^3*(t2P3 xR yR 1)^3∉IsLocalRing.maximalIdeal (placeValRing v):=fun hm =>
      hden_ne (by rw[←hψ_den];exact (RingHom.mem_ker (f:=ψ.toRingHom)).mp (by rw[hψ_ker];exact hm))
    have hge:0<= ordAt v (Units.mk0 _ hdenK_ne) :=
      (mem_placeValRing_iff v hdenK_ne).mp (hval_den▸((t2Den xR yR 1)^3*(t2P3 xR yR 1)^3).2)
    by_contra hne0
    have hpos:0< ordAt v (Units.mk0 ((t2Den xR yR 1)^3*(t2P3 xR yR 1)^3).val (hval_den▸hdenK_ne)):=by
      have hu:Units.mk0 ((t2Den xR yR 1)^3*(t2P3 xR yR 1)^3).val (hval_den▸hdenK_ne) =
          Units.mk0 _ hdenK_ne:=Units.ext hval_den
      rw[hu];omega
    exact hnot ((mem_maximalIdeal_placeValRing_iff v _).mpr (Or.inr ⟨hval_den▸hdenK_ne,hpos⟩))
  have hval_num:∀ a b c:L,((t2MCol (algebraMap L (placeValRing v) a) (algebraMap L (placeValRing v) (b-a))
        (algebraMap L (placeValRing v) (c-a)) xR yR 1).det).val =
      (t2MCol (algebraMap L (QFF L) a) (algebraMap L (QFF L) (b-a))
        (algebraMap L (QFF L) (c-a)) (affXK L) (affYK L) 1).det:=fun a b c =>
    (map_t2MCol_det (placeValRing v).subtype _ _ _ xR yR 1).trans (by simp only[map_one];rfl)
  have hψ_num:∀ a b c:L,ψ (t2MCol (algebraMap L (placeValRing v) a) (algebraMap L (placeValRing v) (b-a))
        (algebraMap L (placeValRing v) (c-a)) xR yR 1).det =
      (t2MCol a (b-a) (c-a) x y 1).det:=fun a b c=>by
    change ψ.toRingHom _=_;rw[map_t2MCol_det ψ.toRingHom];have hc:∀ r:L,ψ.toRingHom (algebraMap L (placeValRing v) r)=r:=fun r=>ψ.commutes r
    have hx':ψ.toRingHom xR=x:=hψ_x;have hy':ψ.toRingHom yR=y:=hψ_y;rw[hc,hc,hc,hx',hy',map_one]
  have hdisjX:Disjoint (divHom 1 (linFormV1 (1:L) 0 0) linFormV1_100_ne_zero).support (T2Place v).support:=by
    refine disjoint_T2Place_of_ordAt_t2Norm_nonneg v _ linFormV1_100_ne_zero fun A hA _=>?_
    have hA_eq:=eq_linFormV1 A;set a:=A ⟨(1,0,0),by decide⟩;set b:=A ⟨(0,1,0),by decide⟩;set c:=A ⟨(0,0,1),by decide⟩
    have hL':linFormV1 a b c≠0:=hA_eq▸hA
    rw[show toFuncFieldUnit 1 A hA=toFuncFieldUnit 1 (linFormV1 a b c) hL' from
      Units.ext (by change toFuncField 1 A=toFuncField 1 _;rw[hA_eq])]
    have ht:=t2Norm_chowX a b c hL'
    have hnum_ne:(t2MCol (algebraMap L (QFF L) a) (algebraMap L (QFF L) (b-a))
        (algebraMap L (QFF L) (c-a)) (affXK L) (affYK L) 1).det≠0:=fun h0=>by
      rw[h0,zero_div] at ht;exact (t2Norm L _).ne_zero ht
    have hnorm_u:t2Norm L (toFuncFieldUnit 1 (linFormV1 a b c) hL' /
        toFuncFieldUnit 1 (linFormV1 1 0 0) linFormV1_100_ne_zero) =
        Units.mk0 _ hnum_ne/Units.mk0 _ hdenK_ne:=Units.ext ht
    rw[hnorm_u,ordAt_div,hden_ord,sub_zero]
    exact (mem_placeValRing_iff v hnum_ne).mp (hval_num a b c ▸
      ((t2MCol (algebraMap L (placeValRing v) a) (algebraMap L (placeValRing v) (b-a))
        (algebraMap L (placeValRing v) (c-a)) xR yR 1).det).2)
  refine ⟨hdisjX,fun a b c hL hdisjL=>?_⟩
  have hord0:∀ u∈(T2Place v).support,ordAt u (toFuncFieldUnit 1 (linFormV1 a b c) hL /
        toFuncFieldUnit 1 (linFormV1 1 0 0) linFormV1_100_ne_zero)=0:=fun u hu=>by
    have h1:divHom 1 (linFormV1 a b c) hL u=0:=Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisjL hu)
    have h2:divHom 1 (linFormV1 (1:L) 0 0) linFormV1_100_ne_zero u=0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisjX hu)
    rw[ordAt_div];simp only[divHom,Finsupp.add_apply,divFuncRaw_apply] at h1 h2;omega
  rw[←Stage3.normRes_t2Norm_eq_evalDiv_T2Place v _ hord0,t2Norm_chowX a b c hL]
  let numR:placeValRing v:=(t2MCol (algebraMap L (placeValRing v) a) (algebraMap L (placeValRing v) (b-a))
    (algebraMap L (placeValRing v) (c-a)) xR yR 1).det
  let denR:placeValRing v:=(t2Den xR yR 1)^3*(t2P3 xR yR 1)^3
  have hdenR_unit:IsUnit denR:=by
    by_contra hnu;exact hden_ne (by
      rw[←hψ_den];exact (RingHom.mem_ker (f:=ψ.toRingHom)).mp (by rw[hψ_ker];exact (IsLocalRing.mem_maximalIdeal denR).mpr hnu))
  rcases hdenR_unit with ⟨uDen,huDen⟩
  let qR:placeValRing v:=numR*(uDen⁻¹:(placeValRing v)ˣ);have hqR_mul:qR*denR=numR:=by dsimp only[qR];rw[←huDen,mul_assoc,Units.inv_mul,mul_one]
  have hqR_val:qR.val=numR.val/denR.val :=
    eq_div_of_mul_eq (hval_den.symm▸hdenK_ne) (congrArg Subtype.val hqR_mul)
  have hψ_qR:ψ qR=(t2MCol a (b-a) (c-a) x y 1).det/((t2Den x y 1)^3*(t2P3 x y 1)^3) :=
    eq_div_of_mul_eq hden_ne (by rw[←hψ_den,←hψ_num,←map_mul,hqR_mul])
  have hqR_eq_norm:qR.val=(t2Norm L (toFuncFieldUnit 1 (linFormV1 a b c) hL /
      toFuncFieldUnit 1 (linFormV1 1 0 0) linFormV1_100_ne_zero)).val:=by
    rw[hqR_val,hval_num,hval_den,←t2Norm_chowX a b c hL]
  have hord_qR:ordAt v (t2Norm L (toFuncFieldUnit 1 (linFormV1 a b c) hL /
      toFuncFieldUnit 1 (linFormV1 1 0 0) linFormV1_100_ne_zero))=0:=by
    have h1:=congrFun (congrArg DFunLike.coe (T2Div_divFuncRaw (toFuncFieldUnit 1 (linFormV1 a b c) hL /
      toFuncFieldUnit 1 (linFormV1 1 0 0) linFormV1_100_ne_zero))) v
    rw[divFuncRaw_apply,T2Div_apply] at h1;rw[←h1];refine Finset.sum_eq_zero fun W _=>?_
    rw[divFuncRaw_apply,hord0 _ (mem_support_T2Place_proj2 v W),mul_zero]
  rw[←hval_num,←hval_den,←hqR_val,←hψ_qR]
  have hdiff_ker:qR-algebraMap L (placeValRing v) (ψ qR)∈IsLocalRing.maximalIdeal (placeValRing v):=by
    rw[←hψ_ker,RingHom.mem_ker];simp[AlgHom.toRingHom_eq_coe]
  rcases (mem_maximalIdeal_placeValRing_iff v _).mp hdiff_ker with h0 | ⟨hd_ne,hd_pos⟩
  · have hqR_eq:qR.val=algebraMap L (QFF L) (ψ qR):=sub_eq_zero.mp h0
    rw[hqR_eq,normRes_const,Stage3.placeDeg_eq_one_of_isAlgClosed,pow_one]
  · by_cases hψ0:ψ qR=0
    · exfalso
      have hu_eq:Units.mk0 (qR-algebraMap L (placeValRing v) (ψ qR)).val hd_ne =
          t2Norm L (toFuncFieldUnit 1 (linFormV1 a b c) hL /
            toFuncFieldUnit 1 (linFormV1 1 0 0) linFormV1_100_ne_zero):=Units.ext (by
        change qR.val-algebraMap L (QFF L) (ψ qR)=_;rw[hψ0,map_zero,sub_zero,hqR_eq_norm])
      rw[hu_eq,hord_qR] at hd_pos;exact lt_irrefl 0 hd_pos
    · obtain ⟨_,_,hres⟩:=normRes_add_of_ord_pos v (ordAt_const v hψ0) hd_pos
      dsimp only[Units.val_mk0] at hres;change normRes v (algebraMap L (QFF L) (ψ qR)+(qR.val-algebraMap L (QFF L) (ψ qR)))=_ at hres;rw[show algebraMap L (QFF L) (ψ qR)+(qR.val-algebraMap L (QFF L) (ψ qR))=qR.val by ring,normRes_const,Stage3.placeDeg_eq_one_of_isAlgClosed,pow_one] at hres
      exact hres
theorem specDiv_T2Place {R K k:Type}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field k] [CharZero k]
    (φ:R →+* k) (hφ_surj:Function.Surjective φ)
    (hker:RingHom.ker φ=IsLocalRing.maximalIdeal R)
    (P:QfPoint K) :
    specDiv R φ (T2Place (ptPlace P))=T2Place (ptPlace (specPt R φ P)):=by
  obtain ⟨xR,yR,zR,hQR,hprim,hP_mk⟩:=Stage2.exists_primitive_pt (R:=R) φ P
  have hP_spec:specPt R φ P=mkPt (φ xR) (φ yR) (φ zR) hprim
      (by simpa[qfPoly,map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg φ hQR):=by
    rw[hP_mk];exact specPt_mkPt_primitive (R:=R) φ hQR hprim
  have hE_nn:0<= T2Place (ptPlace P):=T2Place_nonneg (ptPlace P)
  obtain ⟨M,hMF,hMC,ιK,S,hSR,hSD,hSDVR,hAlgS,hSFrac,ιRS,kS,hkSF,hkSC,ψ,ιk,hψ_surj,hψ_ker,hcommK,hcommk,hsplit⟩ :=
    exists_splitting_dvr_over φ hφ_surj hker (T2Place (ptPlace P)) hE_nn
  let LM:=AlgebraicClosure M;let L:=AlgebraicClosure kS;let ιLM:M →+* LM:=algebraMap M LM;let ιL:kS →+* L:=algebraMap kS L;obtain ⟨Qs,hQs⟩:=effDiv_eq_sum_fin_of_split (mapDiv_nonneg ιK hE_nn) hsplit
  have hdeg_E:(degDiv (mapDiv ιK (T2Place (ptPlace P)))).toNat=3:=by
    rw[degDiv_mapDiv,degDiv_T2Place,placeDeg_ptPlace,Nat.cast_one,mul_one];rfl
  let Qs3:Fin 3->QfPoint M:=fun i=>Qs (i.cast hdeg_E.symm)
  have hQs3:mapDiv ιK (T2Place (ptPlace P))=∑ i:Fin 3,Finsupp.single (ptPlace (Qs3 i)) (1:ℤ):=by
    rw[hQs];exact (Fintype.sum_equiv (finCongr hdeg_E.symm) _ _ (fun _=>rfl)).symm
  apply mapDiv_injective (ιL.comp ιk);rw[mapDiv_comp,←specDiv_mapDiv_comm ιRS ιK φ ψ ιk hφ_surj hcommK hcommk,hQs3,map_sum,map_sum];simp only[specDiv_ptPlace (R:=S) ψ,mapDiv_ptPlace];rw[←T2Div_single_one,mapDiv_T2Div,mapDiv_ptPlace,T2Div_single_one]
  have hE1_nn:0<= ∑ i:Fin 3,Finsupp.single (ptPlace (mapPt ιL (specPt S ψ (Qs3 i)))) (1:ℤ) :=
    Finset.sum_nonneg fun i _=>Finsupp.single_nonneg.mpr (by norm_num)
  have hE2_nn:0<= T2Place (ptPlace (mapPt (ιL.comp ιk) (specPt R φ P))):=T2Place_nonneg _
  have hT2_LM:∑ i:Fin 3,Finsupp.single (ptPlace (mapPt ιLM (Qs3 i))) (1:ℤ) =
      T2Place (ptPlace (mapPt (ιLM.comp ιK) P)):=by
    have h1:=congrArg (mapDiv ιLM) hQs3;rw[map_sum] at h1;simp only[mapDiv_ptPlace] at h1;rw[←h1,←mapDiv_comp,←T2Div_single_one,mapDiv_T2Div,mapDiv_ptPlace,T2Div_single_one]
  set xS:S:=ιRS xR;set yS:S:=ιRS yR;set zS:S:=ιRS zR
  have hQS:qfPoly xS yS zS=0:=by
    simpa[xS,yS,zS,qfPoly,map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg ιRS hQR
  have hψ_xyz:ψ xS=ιk (φ xR)/\ψ yS=ιk (φ yR)/\ψ zS=ιk (φ zR) :=
    ⟨congrArg (fun f:R →+* kS=>f xR) hcommk,congrArg (fun f:R →+* kS=>f yR) hcommk,congrArg (fun f:R →+* kS=>f zR) hcommk⟩
  have hM_xyz:algebraMap S M xS=ιK (algebraMap R K xR)/\algebraMap S M yS=ιK (algebraMap R K yR)/\algebraMap S M zS=ιK (algebraMap R K zR) :=
    ⟨congrArg (fun f:R →+* M=>f xR) hcommK,congrArg (fun f:R →+* M=>f yR) hcommK,congrArg (fun f:R →+* M=>f zR) hcommK⟩
  have hinj_LM:∀ s:S,ιLM (algebraMap S M s)=0->ψ s=0:=fun s h0=>by
    rw[IsFractionRing.injective S M (ιLM.injective (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm),map_zero]
  have hprimS:ψ xS≠0\/ψ yS≠0\/ψ zS≠0:=by
    rw[hψ_xyz.1,hψ_xyz.2.1,hψ_xyz.2.2];rcases hprim with h | h | h
    · exact Or.inl fun h0=>h (ιk.injective (h0.trans (map_zero _).symm))
    · exact Or.inr (Or.inl fun h0=>h (ιk.injective (h0.trans (map_zero _).symm)))
    · exact Or.inr (Or.inr fun h0=>h (ιk.injective (h0.trans (map_zero _).symm)))
  have hne_LM:ιLM (algebraMap S M xS)≠0\/ιLM (algebraMap S M yS)≠0\/ιLM (algebraMap S M zS)≠0:=by
    rcases hprimS with h | h | h
    · exact Or.inl fun h0=>h (hinj_LM _ h0)
    · exact Or.inr (Or.inl fun h0=>h (hinj_LM _ h0))
    · exact Or.inr (Or.inr fun h0=>h (hinj_LM _ h0))
  have hQ_LM:qfPoly (ιLM (algebraMap S M xS)) (ιLM (algebraMap S M yS)) (ιLM (algebraMap S M zS))=0:=by
    simpa[qfPoly,map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg (ιLM.comp (algebraMap S M)) hQS
  have hP_LM:mapPt (ιLM.comp ιK) P=mkPt _ _ _ hne_LM hQ_LM:=by
    rw[hP_mk];exact Quotient.sound ⟨1,one_ne_zero,by simp[hM_xyz.1],by simp[hM_xyz.2.1],by simp[hM_xyz.2.2]⟩
  have hne_L:ιL (ψ xS)≠0\/ιL (ψ yS)≠0\/ιL (ψ zS)≠0:=by
    rcases hprimS with h | h | h
    · exact Or.inl fun h0=>h (ιL.injective (h0.trans (map_zero _).symm))
    · exact Or.inr (Or.inl fun h0=>h (ιL.injective (h0.trans (map_zero _).symm)))
    · exact Or.inr (Or.inr fun h0=>h (ιL.injective (h0.trans (map_zero _).symm)))
  have hQ_L:qfPoly (ιL (ψ xS)) (ιL (ψ yS)) (ιL (ψ zS))=0:=by
    simpa[qfPoly,map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg (ιL.comp ψ) hQS
  have hP_L:mapPt (ιL.comp ιk) (specPt R φ P)=mkPt _ _ _ hne_L hQ_L:=by
    rw[hP_spec];exact Quotient.sound ⟨1,one_ne_zero,by simp[hψ_xyz.1],by simp[hψ_xyz.2.1],by simp[hψ_xyz.2.2]⟩
  have hmap_id:∀ v:V 1 L,mapV 1 (RingHom.id L) v=v:=fun v=>by ext m;rfl
  by_cases hW_k:t2DenW (φ xR) (φ yR) (φ zR)≠0
  · have hD0:ψ (t2DenW xS yS zS)≠0:=by
      rw[show ψ (t2DenW xS yS zS)=ιk (t2DenW (φ xR) (φ yR) (φ zR)) by
        simp only[t2DenW,map_add,map_sub,map_mul,map_pow,map_ofNat,hψ_xyz.1,hψ_xyz.2.1,hψ_xyz.2.2]]
      exact fun h0=>hW_k (ιk.injective (h0.trans (map_zero _).symm))
    have hW_LM:t2DenW (ιLM (algebraMap S M xS)) (ιLM (algebraMap S M yS)) (ιLM (algebraMap S M zS))≠0:=fun h0 =>
      hD0 (hinj_LM _ (by simpa[t2DenW,map_add,map_sub,map_mul,map_pow,map_ofNat] using h0))
    have hW_L:t2DenW (ιL (ψ xS)) (ιL (ψ yS)) (ιL (ψ zS))≠0:=fun h0 =>
      hD0 (ιL.injective (by rw[map_zero];simpa[t2DenW,map_add,map_sub,map_mul,map_pow,map_ofNat] using h0))
    let HS:MvPolynomial (Fin 3) S :=
      t2ChowW (MvPolynomial.X 0) (MvPolynomial.X 1-MvPolynomial.X 0) (MvPolynomial.X 2-MvPolynomial.X 0)
        (MvPolynomial.C xS) (MvPolynomial.C yS) (MvPolynomial.C zS)
    have hevHS:∀ {A:Type} [CommRing A] (f:S →+* A) (a b c:A),MvPolynomial.eval₂ f ![a,b,c] HS=t2ChowW a (b-a) (c-a) (f xS) (f yS) (f zS):=fun f a b c=>by
      change MvPolynomial.eval₂Hom f ![a,b,c] HS=_;simp only[HS,t2ChowW,t2DenW,t2E1w,t2E2w,t2E3w,t2E1yw,t2E2yw,t2E3yw,t2M11w,t2M21w,t2M12w,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_X,MvPolynomial.eval₂_C,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
    have hLM:=evalDiv_T2Place_chowW hne_LM hQ_LM hW_LM;have hL_ev:=evalDiv_T2Place_chowW hne_L hQ_L hW_L;have hL1_LM:linFormV1 ((1:ℤ):LM) ((1:ℤ):LM) ((1:ℤ):LM)≠0:=by simpa using linFormV1_111_ne_zero (F:=LM)
    have hL1_L:linFormV1 ((1:ℤ):L) ((1:ℤ):L) ((1:ℤ):L)≠0:=by simpa using linFormV1_111_ne_zero (F:=L)
    have hspec:=specDiv_sum_chow_spec ψ ιLM ιL (by omega:0< 3) Qs3 1 1 1 hL1_LM hL1_L
      (t2DenW xS yS zS) hD0 HS (by rw[hT2_LM,hP_LM];simpa using hLM.1)
      (fun a b c hLc hdisj=>by
        rw[hT2_LM,hP_LM] at hdisj ⊢;have h1:=hLM.2 a b c hLc hdisj
        have hden_map:ιLM (algebraMap S M (t2DenW xS yS zS)) =
            t2DenW (ιLM (algebraMap S M xS)) (ιLM (algebraMap S M yS)) (ιLM (algebraMap S M zS)):=by
          simp only[t2DenW,map_add,map_sub,map_mul,map_pow,map_ofNat]
        rw[hevHS (ιLM.comp (algebraMap S M)) a b c,hden_map];simpa using h1)
    have hL1_id:mapV 1 (RingHom.id L) (linFormV1 (1:L) 1 1)≠0:=by rw[hmap_id];exact linFormV1_111_ne_zero
    refine effDiv_eq_of_chow_eq_sub (RingHom.id L) hE1_nn hE2_nn (linFormV1 1 1 1) hL1_id
      (by simpa[hmap_id] using hspec.1) (by rw[hP_L];simpa[hmap_id] using hL_ev.1) fun a b c hLc h1 h2=>?_
    have he1:=hspec.2 a b c hLc h1;rw[hP_L] at h2 ⊢;have he2:=hL_ev.2 a b c hLc h2
    have hden_map:ιL (ψ (t2DenW xS yS zS))=t2DenW (ιL (ψ xS)) (ιL (ψ yS)) (ιL (ψ zS)):=by
      simp only[t2DenW,map_add,map_sub,map_mul,map_pow,map_ofNat]
    rw[hevHS (ιL.comp ψ) a b c,hden_map] at he1;simpa[hmap_id] using he1.trans he2.symm
  · push Not at hW_k
    have hQ_k:qfPoly (φ xR) (φ yR) (φ zR)=0:=by
      simpa[qfPoly,map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg φ hQR
    have hz_k:φ zR≠0:=fun hz0=>by
      rw[hz0] at hQ_k hW_k;have hqf0:-(φ xR^2*φ yR^2)+φ xR*φ yR^3=0:=by simpa[qfPoly] using hQ_k
      have hfac:φ xR*(φ yR)^2*(φ yR - φ xR)=0:=by linear_combination hqf0
      rcases mul_eq_zero.mp hfac with hxy | hyx
      · rcases mul_eq_zero.mp hxy with hx0 | hy0
        · have hy_ne:φ yR≠0:=by rcases hprim with h | h | h <;> tauto
          exact (mul_eq_zero.mp (by simpa[t2DenW,hx0] using hW_k:1921*(φ yR)^4=0)).elim (by norm_num) (pow_ne_zero 4 hy_ne)
        · have hy0':φ yR=0:=eq_zero_of_pow_eq_zero hy0
          have hx_ne:φ xR≠0:=by rcases hprim with h | h | h <;> tauto
          exact (mul_eq_zero.mp (by simpa[t2DenW,hy0'] using hW_k:97*(φ xR)^4=0)).elim (by norm_num) (pow_ne_zero 4 hx_ne)
      · have hyx':φ yR=φ xR:=sub_eq_zero.mp hyx
        have hx_ne:φ xR≠0:=fun hx0=>by have hy0:φ yR=0:=hyx'.trans hx0;rcases hprim with h | h | h <;> tauto
        have h8320:t2DenW (φ xR) (φ xR) 0=8320*(φ xR)^4:=by simp only[t2DenW];ring
        rw[hyx',h8320] at hW_k;exact (mul_eq_zero.mp hW_k).elim (by norm_num) (pow_ne_zero 4 hx_ne)
    have hzS_ne:ψ zS≠0:=by rw[hψ_xyz.2.2];exact fun h0=>hz_k (ιk.injective (h0.trans (map_zero _).symm))
    have hzS_unit:IsUnit zS:=by
      by_contra hnu;exact hzS_ne (RingHom.mem_ker.mp (by rw[hψ_ker];exact (IsLocalRing.mem_maximalIdeal zS).mpr hnu))
    rcases hzS_unit with ⟨uz,huz⟩
    let xa:S:=xS*(uz⁻¹:Sˣ);let ya:S:=yS*(uz⁻¹:Sˣ);have hzx:zS*xa=xS:=by dsimp only[xa];rw[←huz,mul_comm,mul_assoc,Units.inv_mul,mul_one]
    have hzy:zS*ya=yS:=by dsimp only[ya];rw[←huz,mul_comm,mul_assoc,Units.inv_mul,mul_one]
    have hQa:qfPoly xa ya 1=0:=by
      have hmul:qfPoly (zS*xa) (zS*ya) (zS*1)=0:=by rw[hzx,hzy,mul_one];exact hQS
      rw[qfPoly_homog] at hmul;exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 (fun h0=>hzS_ne (by rw[h0,map_zero])))
    have hWa_k:t2DenW (ψ xa) (ψ ya) 1=0:=by
      have hmul:t2DenW (ψ zS*ψ xa) (ψ zS*ψ ya) (ψ zS*1)=0:=by
        rw[←map_mul,←map_mul,hzx,hzy,mul_one,hψ_xyz.1,hψ_xyz.2.1,hψ_xyz.2.2]
        rw[show t2DenW (ιk (φ xR)) (ιk (φ yR)) (ιk (φ zR))=ιk (t2DenW (φ xR) (φ yR) (φ zR)) by
          simp only[t2DenW,map_add,map_sub,map_mul,map_pow,map_ofNat],hW_k,map_zero]
      rw[t2DenW_homog] at hmul;exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hzS_ne)
    obtain ⟨hD_k,hP3_k⟩:=t2Den_and_t2P3_ne_zero_of_t2DenW_eq_zero
      (by simpa[qfPoly,map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg ψ hQa) hWa_k
    have hD0:ψ ((t2Den xa ya 1)^3*(t2P3 xa ya 1)^3)≠0:=by
      rw[show ψ ((t2Den xa ya 1)^3*(t2P3 xa ya 1)^3)=(t2Den (ψ xa) (ψ ya) 1)^3*(t2P3 (ψ xa) (ψ ya) 1)^3 by
        simp only[t2Den,t2P3,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat]]
      exact mul_ne_zero (pow_ne_zero 3 hD_k) (pow_ne_zero 3 hP3_k)
    have hQa_LM:qfPoly (ιLM (algebraMap S M xa)) (ιLM (algebraMap S M ya)) 1=0:=by
      simpa[qfPoly,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] using congrArg (ιLM.comp (algebraMap S M)) hQa
    have hQa_L:qfPoly (ιL (ψ xa)) (ιL (ψ ya)) 1=0:=by
      simpa[qfPoly,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] using congrArg (ιL.comp ψ) hQa
    have hD_LM:t2Den (ιLM (algebraMap S M xa)) (ιLM (algebraMap S M ya)) 1≠0:=fun h0=>by
      have h1:ψ (t2Den xa ya 1)=0:=hinj_LM (t2Den xa ya 1) (by
        simpa[t2Den,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] using h0)
      exact hD_k (by simpa[t2Den,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] using h1)
    have hP3_LM:t2P3 (ιLM (algebraMap S M xa)) (ιLM (algebraMap S M ya)) 1≠0:=fun h0=>by
      have h1:ψ (t2P3 xa ya 1)=0:=hinj_LM (t2P3 xa ya 1) (by
        simpa[t2P3,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] using h0)
      exact hP3_k (by simpa[t2P3,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] using h1)
    have hD_L:t2Den (ιL (ψ xa)) (ιL (ψ ya)) 1≠0:=fun h0 =>
      hD_k (ιL.injective (by rw[map_zero];simpa[t2Den,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] using h0))
    have hP3_L:t2P3 (ιL (ψ xa)) (ιL (ψ ya)) 1≠0:=fun h0 =>
      hP3_k (ιL.injective (by rw[map_zero];simpa[t2P3,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] using h0))
    have hPa_LM:mapPt (ιLM.comp ιK) P=mkPt (ιLM (algebraMap S M xa)) (ιLM (algebraMap S M ya)) 1
        (Or.inr (Or.inr one_ne_zero)) hQa_LM:=by
      rw[hP_LM];refine Quotient.sound ⟨ιLM (algebraMap S M zS),fun h0=>hzS_ne (hinj_LM _ h0),?_,?_,?_⟩
      · rw[←map_mul,←map_mul,hzx]
      · rw[←map_mul,←map_mul,hzy]
      · change _=_*1;rw[mul_one]
    have hPa_L:mapPt (ιL.comp ιk) (specPt R φ P)=mkPt (ιL (ψ xa)) (ιL (ψ ya)) 1
        (Or.inr (Or.inr one_ne_zero)) hQa_L:=by
      rw[hP_L];refine Quotient.sound ⟨ιL (ψ zS),fun h0=>hzS_ne (ιL.injective (h0.trans (map_zero _).symm)),?_,?_,?_⟩
      · rw[←map_mul,←map_mul,hzx]
      · rw[←map_mul,←map_mul,hzy]
      · change _=_*1;rw[mul_one]
    have hLM:=evalDiv_T2Place_chowX hQa_LM hD_LM hP3_LM;have hL_ev:=evalDiv_T2Place_chowX hQa_L hD_L hP3_L;have hL1_LM:linFormV1 ((1:ℤ):LM) ((0:ℤ):LM) ((0:ℤ):LM)≠0:=by simpa using linFormV1_100_ne_zero (F:=LM)
    have hL1_L:linFormV1 ((1:ℤ):L) ((0:ℤ):L) ((0:ℤ):L)≠0:=by simpa using linFormV1_100_ne_zero (F:=L)
    have hu1_LM:toFuncFieldUnit 1 (linFormV1 ((1:ℤ):LM) ((0:ℤ):LM) ((0:ℤ):LM)) hL1_LM =
        toFuncFieldUnit 1 (linFormV1 (1:LM) 0 0) linFormV1_100_ne_zero :=
      Units.ext (by change toFuncField 1 _=toFuncField 1 _;simp only[Int.cast_one,Int.cast_zero])
    have hu1_L:toFuncFieldUnit 1 (linFormV1 ((1:ℤ):L) ((0:ℤ):L) ((0:ℤ):L)) hL1_L =
        toFuncFieldUnit 1 (linFormV1 (1:L) 0 0) linFormV1_100_ne_zero :=
      Units.ext (by change toFuncField 1 _=toFuncField 1 _;simp only[Int.cast_one,Int.cast_zero])
    have hspec:=specDiv_sum_chow_spec ψ ιLM ιL (by omega:0< 3) Qs3 1 0 0 hL1_LM hL1_L
      ((t2Den xa ya 1)^3*(t2P3 xa ya 1)^3) hD0 (t2MColMv xa ya)
      (by rw[hT2_LM,hPa_LM];simpa only[Int.cast_one,Int.cast_zero] using hLM.1)
      (fun a b c hLc hdisj=>by
        rw[hT2_LM,hPa_LM] at hdisj ⊢;have h1:=hLM.2 a b c hLc hdisj
        have hden_map:ιLM (algebraMap S M ((t2Den xa ya 1)^3*(t2P3 xa ya 1)^3)) =
            (t2Den (ιLM (algebraMap S M xa)) (ιLM (algebraMap S M ya)) 1)^3*(t2P3 (ιLM (algebraMap S M xa)) (ιLM (algebraMap S M ya)) 1)^3:=by
          have hm:=map_t2Den_t2P3 (ιLM.comp (algebraMap S M)) xa ya 1;simpa only[RingHom.comp_apply,map_one] using hm
        rw[eval₂_t2MColMv (ιLM.comp (algebraMap S M)) xa ya a b c,hden_map,hu1_LM];exact h1)
    have hL1_id:mapV 1 (RingHom.id L) (linFormV1 (1:L) 0 0)≠0:=by rw[hmap_id];exact linFormV1_100_ne_zero
    refine effDiv_eq_of_chow_eq_sub (RingHom.id L) hE1_nn hE2_nn (linFormV1 1 0 0) hL1_id
      (by simpa only[hmap_id,Int.cast_one,Int.cast_zero] using hspec.1)
      (by rw[hPa_L];simpa only[hmap_id] using hL_ev.1) fun a b c hLc h1 h2=>?_
    have he1:=hspec.2 a b c hLc h1;rw[hPa_L] at h2 ⊢;have he2:=hL_ev.2 a b c hLc h2
    have hden_map:ιL (ψ ((t2Den xa ya 1)^3*(t2P3 xa ya 1)^3)) =
        (t2Den (ιL (ψ xa)) (ιL (ψ ya)) 1)^3*(t2P3 (ιL (ψ xa)) (ιL (ψ ya)) 1)^3:=by
      have hm:=map_t2Den_t2P3 (ιL.comp ψ) xa ya 1;simpa only[RingHom.comp_apply,map_one] using hm
    rw[eval₂_t2MColMv (ιL.comp ψ) xa ya a b c,hden_map,hu1_L] at he1
    have hL_id_u:toFuncFieldUnit 1 (mapV 1 (RingHom.id L) (linFormV1 (1:L) 0 0)) hL1_id =
        toFuncFieldUnit 1 (linFormV1 (1:L) 0 0) linFormV1_100_ne_zero :=
      Units.ext (by change toFuncField 1 _=toFuncField 1 _;rw[hmap_id])
    rw[hL_id_u];exact he1.trans he2.symm
theorem specDiv_T2Div {R K k:Type}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field k] [CharZero k]
    (φ:R →+* k) (hφ_surj:Function.Surjective φ)
    (hker:RingHom.ker φ=IsLocalRing.maximalIdeal R)
    (D:Stage2.Div K) :
    specDiv R φ (T2Div D)=T2Div (specDiv R φ D):=by
  have heff:∀ (E:Stage2.Div K),0<= E->specDiv R φ (T2Div E)=T2Div (specDiv R φ E):=by
    intro E hE;obtain ⟨M,hMF,hMC,ιK,S,hSR,hSD,hSDVR,hAlgS,hSFrac,ιRS,kS,hkSF,hkSC,ψ,ιk,hψ_surj,hψ_ker,hcommK,hcommk,hsplit⟩:=exists_splitting_dvr_over φ hφ_surj hker E hE;obtain ⟨Qs,hQs⟩:=effDiv_eq_sum_fin_of_split (mapDiv_nonneg ιK hE) hsplit;apply mapDiv_injective ιk;rw[←specDiv_mapDiv_comm ιRS ιK φ ψ ιk hφ_surj hcommK hcommk,mapDiv_T2Div,mapDiv_T2Div,←specDiv_mapDiv_comm ιRS ιK φ ψ ιk hφ_surj hcommK hcommk,hQs]
    simp only[map_sum,T2Div_single_one,specDiv_ptPlace (R:=S) ψ];refine Finset.sum_congr rfl fun i _=>specDiv_T2Place ψ hψ_surj hψ_ker (Qs i)
  rw[←divPosPart_sub_divNegPart D,map_sub,map_sub,map_sub,map_sub,heff (divPosPart D) (divPosPart_nonneg D),heff (divNegPart D) (divNegPart_nonneg D)]
def mon5Val {R:Type*} [CommRing R] (x y z:R):Fin 18->R :=
  ![x^5,x^4*y,x^3*y^2,x^2*y^3,x^2*y^2*z,x^2*y*z^2,x^2*z^3,x*y^4,x*y^3*z,x*y^2*z^2,x*y*z^3,x*z^4,y^5,y^4*z,y^3*z^2,y^2*z^3,y*z^4,z^5]
def evalDeg5 {R:Type*} [CommRing R] (cs:Fin 18->ℤ) (x y z:R):R :=
  ∑ i:Fin 18,(cs i:R)*mon5Val x y z i
lemma map_evalDeg5 {R S:Type*} [CommRing R] [CommRing S] (φ:R →+* S) (cs:Fin 18->ℤ) (x y z:R) :
    φ (evalDeg5 cs x y z)=evalDeg5 cs (φ x) (φ y) (φ z):=by
  simp only[evalDeg5,map_sum,map_mul,map_intCast];refine Finset.sum_congr rfl fun i _=>?_
  fin_cases i <;> simp[mon5Val]
lemma evalDeg5_homog {R:Type*} [CommRing R] (cs:Fin 18->ℤ) (t x y z:R) :
    evalDeg5 cs (t*x) (t*y) (t*z)=t^5*evalDeg5 cs x y z:=by
  simp only[evalDeg5,mon5Val,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero];ring
def mkV5 {R:Type*} [CommRing R] (cs:Fin 18->R):V 5 R :=
  fun m=>match m.1 with
    | (5,0,0)=>cs 0  | (4,1,0)=>cs 1  | (3,2,0)=>cs 2
    | (2,3,0)=>cs 3  | (2,2,1)=>cs 4  | (2,1,2)=>cs 5  | (2,0,3)=>cs 6
    | (1,4,0)=>cs 7  | (1,3,1)=>cs 8  | (1,2,2)=>cs 9  | (1,1,3)=>cs 10 | (1,0,4)=>cs 11
    | (0,5,0)=>cs 12 | (0,4,1)=>cs 13 | (0,3,2)=>cs 14 | (0,2,3)=>cs 15 | (0,1,4)=>cs 16 | (0,0,5)=>cs 17
    | _=>0
lemma evalV_mkV5 {R:Type*} [CommRing R] (cs:Fin 18->R) (u v w:R) :
    evalV 5 (mkV5 cs) u v w=∑ i:Fin 18,cs i*mon5Val u v w i:=by
  simp only[evalV,mkV5,mon5Val]
  rw[show (Finset.univ:Finset (ReducedMon 5)) =
      {⟨(5,0,0),by decide⟩,⟨(4,1,0),by decide⟩,⟨(3,2,0),by decide⟩,⟨(2,3,0),by decide⟩,⟨(2,2,1),by decide⟩,⟨(2,1,2),by decide⟩,⟨(2,0,3),by decide⟩,⟨(1,4,0),by decide⟩,⟨(1,3,1),by decide⟩,⟨(1,2,2),by decide⟩,⟨(1,1,3),by decide⟩,⟨(1,0,4),by decide⟩,⟨(0,5,0),by decide⟩,⟨(0,4,1),by decide⟩,⟨(0,3,2),by decide⟩,⟨(0,2,3),by decide⟩,⟨(0,1,4),by decide⟩,⟨(0,0,5),by decide⟩} by decide]
  simp[Finset.sum_insert,Finset.sum_singleton,Fin.sum_univ_succ];ring
lemma mapV_mkV5 {R S:Type*} [CommRing R] [CommRing S] (φ:R →+* S) (cs:Fin 18->R) :
    mapV 5 φ (mkV5 cs)=mkV5 (fun i=>φ (cs i)):=by
  ext m;rcases m with ⟨⟨i,j,k⟩,_,_⟩
  simp only[mapV,mkV5];split <;> simp[map_zero]
def mkQ3Deg5 {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S) (cs:Fin 18->ℤ):Q3 S :=
  let y:=ctx.y
  ops.bind (ops.mul y y) fun y2=>ops.bind (ops.mul y2 y) fun y3 =>
  ops.bind (ops.mul y2 y2) fun y4=>ops.bind (ops.mul y4 y) fun y5 =>
  let base:Q3 S :=
    ⟨ops.add (ops.add (ops.add (ops.add (ops.add (ops.ofInt (cs 17)) (ops.mul (ops.ofInt (cs 16)) y))
        (ops.mul (ops.ofInt (cs 15)) y2)) (ops.mul (ops.ofInt (cs 14)) y3))
        (ops.mul (ops.ofInt (cs 13)) y4)) (ops.mul (ops.ofInt (cs 12)) y5),ops.add (ops.add (ops.add (ops.add (ops.ofInt (cs 11)) (ops.mul (ops.ofInt (cs 10)) y))
        (ops.mul (ops.ofInt (cs 9)) y2)) (ops.mul (ops.ofInt (cs 8)) y3))
        (ops.mul (ops.ofInt (cs 7)) y4),ops.add (ops.add (ops.add (ops.ofInt (cs 6)) (ops.mul (ops.ofInt (cs 5)) y))
        (ops.mul (ops.ofInt (cs 4)) y2)) (ops.mul (ops.ofInt (cs 3)) y3)⟩
  let t32:Q3 S:=Q3.qScale ops (cs 2) ⟨ops.mul y2 ctx.c0_3,ops.mul y2 ctx.c1_3,ops.mul y2 ctx.c2_3⟩;let t41:Q3 S:=Q3.qScale ops (cs 1) ⟨ops.mul y ctx.c0_4,ops.mul y ctx.c1_4,ops.mul y ctx.c2_4⟩;let x5:Q3 S:=Q3.qMul ops ctx ⟨ops.zero,ops.one,ops.zero⟩ ⟨ctx.c0_4,ctx.c1_4,ctx.c2_4⟩
  Q3.qAdd ops (Q3.qAdd ops (Q3.qAdd ops base t32) t41) (Q3.qScale ops (cs 0) x5)
lemma map_mkQ3Deg5 {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S) (cs:Fin 18->ℤ) :
    Q3.map φ (mkQ3Deg5 ops₁ ctx cs)=mkQ3Deg5 ops₂ (Q3.mapCtx φ ctx) cs:=by
  dsimp only[mkQ3Deg5];simp only[hφ.bind_eq₁,hφ.bind_eq₂];rw[Q3.map_qAdd hφ,Q3.map_qAdd hφ,Q3.map_qAdd hφ,Q3.map_qScale hφ,Q3.map_qScale hφ,Q3.map_qScale hφ,Q3.map_qMul hφ];simp only[Q3.map_mk,Q3.mapCtx,hφ.map_add,hφ.map_mul,hφ.map_ofInt,hφ.map_zero,hφ.map_one]
lemma eval_mkQ3Deg5 {R:Type u} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) (cs:Fin 18->ℤ) :
    Q3.eval (mkQ3Deg5 (ringOps R) (Q3.mkCtx (ringOps R) y) cs) x=evalDeg5 cs x y 1:=by
  have hx3:x^3-((-y^2+3*y-1)+(-y^3-2*y-1)*x+(y^2+3)*x^2)=0:=by
    unfold qfPoly at hQ;linear_combination hQ
  have hx4:x^4-((y^2+3)*(-y^2+3*y-1)+((-y^2+3*y-1)+(y^2+3)*(-y^3-2*y-1))*x+((-y^3-2*y-1)+(y^2+3)*(y^2+3))*x^2)=0:=by
    linear_combination (x+y^2+3)*hx3
  have hev5:evalDeg5 cs x y 1 =
      (cs 0:R)*x^5+(cs 1:R)*x^4*y+(cs 2:R)*x^3*y^2+(cs 3:R)*x^2*y^3+(cs 4:R)*x^2*y^2+(cs 5:R)*x^2*y+(cs 6:R)*x^2+(cs 7:R)*x*y^4+(cs 8:R)*x*y^3+(cs 9:R)*x*y^2+(cs 10:R)*x*y+(cs 11:R)*x+(cs 12:R)*y^5+(cs 13:R)*y^4+(cs 14:R)*y^3+(cs 15:R)*y^2+(cs 16:R)*y+(cs 17:R):=by
    unfold evalDeg5;rw[show (Finset.univ:Finset (Fin 18))={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17} by decide]
    simp[Finset.sum_insert,Finset.sum_singleton,mon5Val];ring
  have hbind:∀ (a:R) {α:Type u} (f:R->α),(ringOps R).bind a f=f a:=fun _ _ _=>rfl
  dsimp only[mkQ3Deg5];simp only[hbind];rw[Q3.eval_qAdd,Q3.eval_qAdd,Q3.eval_qAdd,Q3.eval_qScale,Q3.eval_qScale,Q3.eval_qScale,Q3.eval_qMul hQ,hev5];simp only[Q3.eval,Q3.mkCtx,ringOps];linear_combination -(cs 2:R)*y^2*hx3-((cs 1:R)*y+(cs 0:R)*x)*hx4
lemma hasPow10_mkQ3Deg5 (cs:Fin 18->ℤ) (e:ℕ) (hb:∀ i:Fin 18,(cs i).natAbs<= 10^e) :
    Q3.HasPow10 (e+3) (mkQ3Deg5 pOps pCtx cs):=by
  have hX2:=polyL1_X2;have hX3:=polyL1_X3;have hX4:=polyL1_X4
  have hX5:Q3.polyL1 ((Polynomial.X*Polynomial.X)*(Polynomial.X*Polynomial.X)*Polynomial.X)<= 1 :=
    (Q3.polyL1_mul_le _ _).trans (by rw[Q3.polyL1_X];omega)
  have hm:∀ (k:ℤ) (p:Polynomial ℤ) (m:ℕ),Q3.polyL1 p<= m->Q3.polyL1 ((k:Polynomial ℤ)*p)<= k.natAbs*m :=
    fun k p m hp=>(Q3.polyL1_mul_le _ _).trans (by rw[Q3.polyL1_intCast];exact Nat.mul_le_mul_left _ hp)
  have hadd:∀ {p q:Polynomial ℤ} {a b:ℕ},Q3.polyL1 p<= a->Q3.polyL1 q<= b->Q3.polyL1 (p+q)<= a+b :=
    fun hp hq=>(Q3.polyL1_add_le _ _).trans (Nat.add_le_add hp hq)
  have hc03:=Q3.ctxX_L1_c03;have hc13:=Q3.ctxX_L1_c13;have hc23:=Q3.ctxX_L1_c23;have hc04:=Q3.ctxX_L1_c04;have hc14:=Q3.ctxX_L1_c14;have hc24:=Q3.ctxX_L1_c24
  have hx5:Q3.HasL1 700 (Q3.qMul pOps pCtx ⟨0,1,0⟩ ⟨pCtx.c0_4,pCtx.c1_4,pCtx.c2_4⟩):=by
    have h1:Q3.HasL1 1 (⟨0,1,0⟩:Q3 (Polynomial ℤ)) :=
      ⟨by rw[Q3.polyL1_zero];omega,by rw[Q3.polyL1_one],by rw[Q3.polyL1_zero];omega⟩
    have h4:Q3.HasL1 22 (⟨pCtx.c0_4,pCtx.c1_4,pCtx.c2_4⟩:Q3 (Polynomial ℤ)) :=
      ⟨hc04.trans (by omega),hc14.trans (by omega),hc24.trans (by omega)⟩
    exact (Q3.HasL1.qMul h1 h4).mono (by decide)
  have hbase:Q3.HasL1 (6*10^e)
      ⟨(cs 17:Polynomial ℤ)+(cs 16:Polynomial ℤ)*Polynomial.X+(cs 15:Polynomial ℤ)*(Polynomial.X*Polynomial.X)+(cs 14:Polynomial ℤ)*(Polynomial.X*Polynomial.X*Polynomial.X)+(cs 13:Polynomial ℤ)*((Polynomial.X*Polynomial.X)*(Polynomial.X*Polynomial.X))+(cs 12:Polynomial ℤ)*((Polynomial.X*Polynomial.X)*(Polynomial.X*Polynomial.X)*Polynomial.X),
       (cs 11:Polynomial ℤ)+(cs 10:Polynomial ℤ)*Polynomial.X+(cs 9:Polynomial ℤ)*(Polynomial.X*Polynomial.X)+(cs 8:Polynomial ℤ)*(Polynomial.X*Polynomial.X*Polynomial.X)+(cs 7:Polynomial ℤ)*((Polynomial.X*Polynomial.X)*(Polynomial.X*Polynomial.X)),(cs 6:Polynomial ℤ)+(cs 5:Polynomial ℤ)*Polynomial.X+(cs 4:Polynomial ℤ)*(Polynomial.X*Polynomial.X)+(cs 3:Polynomial ℤ)*(Polynomial.X*Polynomial.X*Polynomial.X)⟩:=by
    refine ⟨?_,?_,?_⟩
    · have:=hb 17;have:=hb 16;have:=hb 15;have:=hb 14;have:=hb 13;have:=hb 12
      exact (hadd (hadd (hadd (hadd (hadd (le_of_eq (Q3.polyL1_intCast _)) (hm _ _ 1 (by rw[Q3.polyL1_X]))) (hm _ _ 1 hX2)) (hm _ _ 1 hX3)) (hm _ _ 1 hX4)) (hm _ _ 1 hX5)).trans (by omega)
    · have:=hb 11;have:=hb 10;have:=hb 9;have:=hb 8;have:=hb 7
      exact (hadd (hadd (hadd (hadd (le_of_eq (Q3.polyL1_intCast _)) (hm _ _ 1 (by rw[Q3.polyL1_X]))) (hm _ _ 1 hX2)) (hm _ _ 1 hX3)) (hm _ _ 1 hX4)).trans (by omega)
    · have:=hb 6;have:=hb 5;have:=hb 4;have:=hb 3
      exact (hadd (hadd (hadd (le_of_eq (Q3.polyL1_intCast _)) (hm _ _ 1 (by rw[Q3.polyL1_X]))) (hm _ _ 1 hX2)) (hm _ _ 1 hX3)).trans (by omega)
  have ht32:Q3.HasL1 (5*10^e) (Q3.qScale pOps (cs 2) ⟨Polynomial.X*Polynomial.X*pCtx.c0_3,Polynomial.X*Polynomial.X*pCtx.c1_3,Polynomial.X*Polynomial.X*pCtx.c2_3⟩):=by
    have hq:Q3.HasL1 5 ⟨Polynomial.X*Polynomial.X*pCtx.c0_3,Polynomial.X*Polynomial.X*pCtx.c1_3,Polynomial.X*Polynomial.X*pCtx.c2_3⟩ :=
      ⟨(Q3.polyL1_mul_le _ _).trans ((Nat.mul_le_mul hX2 hc03).trans (by decide)),(Q3.polyL1_mul_le _ _).trans ((Nat.mul_le_mul hX2 hc13).trans (by decide)),(Q3.polyL1_mul_le _ _).trans ((Nat.mul_le_mul hX2 hc23).trans (by decide))⟩
    exact (Q3.HasL1.qScale (cs 2) hq).mono (by have:=hb 2;nlinarith)
  have ht41:Q3.HasL1 (22*10^e) (Q3.qScale pOps (cs 1) ⟨Polynomial.X*pCtx.c0_4,Polynomial.X*pCtx.c1_4,Polynomial.X*pCtx.c2_4⟩):=by
    have hq:Q3.HasL1 22 ⟨Polynomial.X*pCtx.c0_4,Polynomial.X*pCtx.c1_4,Polynomial.X*pCtx.c2_4⟩ :=
      ⟨(Q3.polyL1_mul_le _ _).trans (by rw[Q3.polyL1_X,one_mul];exact hc04.trans (by decide)),(Q3.polyL1_mul_le _ _).trans (by rw[Q3.polyL1_X,one_mul];exact hc14.trans (by decide)),(Q3.polyL1_mul_le _ _).trans (by rw[Q3.polyL1_X,one_mul];exact hc24.trans (by decide))⟩
    exact (Q3.HasL1.qScale (cs 1) hq).mono (by have:=hb 1;nlinarith)
  have ht50:Q3.HasL1 (700*10^e) (Q3.qScale pOps (cs 0) (Q3.qMul pOps pCtx ⟨0,1,0⟩ ⟨pCtx.c0_4,pCtx.c1_4,pCtx.c2_4⟩)) :=
    (Q3.HasL1.qScale (cs 0) hx5).mono (by have:=hb 0;nlinarith)
  change Q3.HasL1 (10^(e+3)) _;rw[show 10^(e+3)=1000*10^e by rw[pow_add,mul_comm];rfl]
  exact (Q3.HasL1.qAdd (Q3.HasL1.qAdd (Q3.HasL1.qAdd hbase ht32) ht41) ht50).mono (by omega)
def t3CwVec:Fin 15->Fin 18->ℤ :=
  ![![83,-1831,14481,-47844,66049,266133,68756,-16613,-155110,-547952,-504967,-158119,54240,157426,446904,482432,-66201,-75120],![0,-498,7251,-35616,117189,238272,61328,-45141,-227148,-557355,-470350,-147864,74448,210867,475893,412488,-63002,-68744],![0,0,996,-8526,43158,76998,23304,-17106,-89502,-179529,-160740,-59352,24192,81432,157470,136641,-7884,-28032],
    ![0,0,83,-752,5185,9944,4384,-2721,-11237,-23231,-22358,-11752,3168,11802,16993,23096,1776,-5352],![0,0,0,0,144,408,312,-144,-408,-855,-1110,-880,144,519,375,1467,366,-392],![0,-498,7998,-36076,74907,244233,97464,-25966,-174426,-508215,-535935,-199716,62016,145276,447928,499869,-14685,-98268],![0,-249,3750,-17193,77325,168741,68388,-49662,-147204,-394455,-375843,-144672,66240,137076,326520,358617,-22605,-66276],
    ![0,0,249,-2007,17334,37443,17064,-11700,-38598,-80961,-90891,-36804,13680,35049,73632,77559,4095,-18060],![0,0,0,0,975,2385,1548,-975,-2191,-5280,-6507,-3480,864,2634,3865,6534,1080,-1668],![0,249,-264,-6174,32781,84879,43836,-14223,-87084,-161448,-214167,-85752,27072,51204,172551,179619,20001,-46644],![0,0,249,-1509,19086,38340,21804,-16968,-35265,-92922,-93126,-44868,20448,28482,74196,101358,-2355,-19056],
    ![0,0,0,0,1794,4620,2640,-1794,-4593,-8904,-12273,-5412,2016,3522,8826,10620,1242,-2628],![0,83,-420,37,5637,15042,6948,-2612,-21381,-17501,-41519,-13248,5280,8230,31301,23541,10680,-10260],![0,0,0,0,1716,3018,1944,-1716,-3213,-7515,-7003,-4308,2160,1737,5727,9513,-518,-1596],![0,0,0,0,171,1398,180,-88,-2031,87,-3726,-300,384,520,2310,453,1629,-960]]
def t3DenW {R:Type*} [CommRing R] (x y z:R):R:=evalDeg5 (t3CwVec 0) x y z
def t3ChowW {R:Type*} [CommRing R] (a b c x y z:R):R :=
  a^4*evalDeg5 (t3CwVec 0) x y z+a^3*c*evalDeg5 (t3CwVec 1) x y z+a^2*c^2*evalDeg5 (t3CwVec 2) x y z+a*c^3*evalDeg5 (t3CwVec 3) x y z+c^4*evalDeg5 (t3CwVec 4) x y z+a^3*b*evalDeg5 (t3CwVec 5) x y z+a^2*b*c*evalDeg5 (t3CwVec 6) x y z+a*b*c^2*evalDeg5 (t3CwVec 7) x y z+b*c^3*evalDeg5 (t3CwVec 8) x y z+a^2*b^2*evalDeg5 (t3CwVec 9) x y z +
  a*b^2*c*evalDeg5 (t3CwVec 10) x y z+b^2*c^2*evalDeg5 (t3CwVec 11) x y z+a*b^3*evalDeg5 (t3CwVec 12) x y z+b^3*c*evalDeg5 (t3CwVec 13) x y z+b^4*evalDeg5 (t3CwVec 14) x y z
theorem t3DenW_homog {R:Type*} [CommRing R] (t x y z:R) :
    t3DenW (t*x) (t*y) (t*z)=t^5*t3DenW x y z :=
  evalDeg5_homog (t3CwVec 0) t x y z
theorem t3ChowW_homog {R:Type*} [CommRing R] (a b c t x y z:R) :
    t3ChowW a b c (t*x) (t*y) (t*z)=t^5*t3ChowW a b c x y z:=by
  simp only[t3ChowW,evalDeg5_homog];ring
theorem t3DenW_f7_ne_zero:∀ x y z:ZMod 7,(x≠0\/y≠0\/z≠0)->qfPoly x y z=0->t3DenW x y z≠0:=by decide
theorem t3DenW_ne_zero_of_rat (x y z:ℚ) (hne:x≠0\/y≠0\/z≠0) (hQ:qfPoly x y z=0) :
    t3DenW x y z≠0:=by
  obtain ⟨xi,yi,zi,hQi,hprim,hmk⟩:=Stage2.exists_primitive_pt (R:=ℤ) (Int.castRingHom (ZMod 7))
    (mkPt x y z hne hQ)
  obtain ⟨c,hc,hx,hy,hz⟩:=mkPt_eq_iff.mp hmk
  have hQ7:qfPoly (xi:ZMod 7) (yi:ZMod 7) (zi:ZMod 7)=0:=by
    simpa[qfPoly,map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg (Int.castRingHom (ZMod 7)) hQi
  have h7:=t3DenW_f7_ne_zero (xi:ZMod 7) (yi:ZMod 7) (zi:ZMod 7) hprim hQ7
  have hi_ne:t3DenW xi yi zi≠0:=fun h0=>h7 (by
    have hm:=congrArg (Int.castRingHom (ZMod 7)) h0;rw[t3DenW,map_evalDeg5,map_zero] at hm;exact hm)
  have hq_ne:t3DenW (xi:ℚ) (yi:ℚ) (zi:ℚ)≠0:=fun h0=>hi_ne (Int.cast_eq_zero.mp (by
    have hm:=map_evalDeg5 (Int.castRingHom ℚ) (t3CwVec 0) xi yi zi;simpa only[t3DenW,eq_intCast] using hm.trans h0))
  intro h0;apply hq_ne;have h1:t3DenW (c*(xi:ℚ)) (c*(yi:ℚ)) (c*(zi:ℚ))=0:=by simpa[hx,hy,hz] using h0
  rw[t3DenW_homog] at h1;exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 5 hc)
def t3DenQ {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):Q3 S :=
  mkQ3Deg4 ops ctx (-5) (-348) 2340 (-2982) 1128 (-1914) 27 4575 (-1275) 0 684 (-2400) 1728 (-348)
def t3E1zQ {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):Q3 S :=
  mkQ3Deg4 ops ctx 0 15 1059 (-5046) 2166 (-855) 5766 2190 (-1547) 0 (-3078) (-2544) 5928 (-1194)
def t3E2zQ {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):Q3 S :=
  mkQ3Deg4 ops ctx 0 0 (-30) (-2412) 1902 249 4176 (-303) (-1395) 0 (-2565) (-2631) 6021 (-1032)
def t3E3zQ {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):Q3 S :=
  mkQ3Deg4 ops ctx 0 0 (-5) (-582) 942 224 75 946 (-1186) 0 (-684) (-658) 1509 (-31)
def t3E4zQ {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):Q3 S :=
  mkQ3Deg4 ops ctx 0 0 0 0 162 0 (-162) 219 (-222) 0 (-57) (-45) 150 10
def t3A0Q {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):Q3 S :=
  mkQ3Deg4 ops ctx 0 0 0 13 71 (-13) (-65) (-20) (-271) 7 58 46 265 (-70)
def t3A1Q {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):Q3 S :=
  mkQ3Deg4 ops ctx 0 0 0 (-111) 77 21 252 (-200) 232 (-21) (-153) 60 (-271) 51
def t3A2Q {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):Q3 S :=
  mkQ3Deg4 ops ctx 0 0 (-45) 263 (-648) 59 (-111) 549 964 (-14) (-130) (-182) (-1088) 404
def t3A3Q {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):Q3 S :=
  mkQ3Deg4 ops ctx 0 0 0 25 (-335) 20 97 435 557 (-14) (-144) (-316) (-574) 228
def t3A4Q {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):Q3 S :=
  mkQ3Deg4 ops ctx 0 0 0 0 729 (-45) (-359) (-1037) (-1178) 42 411 768 1342 (-631)
lemma eval_t3DenQ {R:Type u} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) :
    Q3.eval (t3DenQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x=t3Den x y 1:=by
  rw[t3DenQ,eval_mkQ3Deg4 hQ];simp only[t3Den];ring
lemma eval_t3E1zQ {R:Type u} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) :
    Q3.eval (t3E1zQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x=t3E1z x y 1:=by
  rw[t3E1zQ,eval_mkQ3Deg4 hQ];simp only[t3E1z];ring
lemma eval_t3E2zQ {R:Type u} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) :
    Q3.eval (t3E2zQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x=t3E2z x y 1:=by
  rw[t3E2zQ,eval_mkQ3Deg4 hQ];simp only[t3E2z];ring
lemma eval_t3E3zQ {R:Type u} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) :
    Q3.eval (t3E3zQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x=t3E3z x y 1:=by
  rw[t3E3zQ,eval_mkQ3Deg4 hQ];simp only[t3E3z];ring
lemma eval_t3E4zQ {R:Type u} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) :
    Q3.eval (t3E4zQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x=t3E4z x y 1:=by
  rw[t3E4zQ,eval_mkQ3Deg4 hQ];simp only[t3E4z];ring
lemma eval_t3A0Q {R:Type u} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) :
    Q3.eval (t3A0Q (ringOps R) (Q3.mkCtx (ringOps R) y)) x=t3A0 x y 1:=by
  rw[t3A0Q,eval_mkQ3Deg4 hQ];simp only[t3A0];ring
lemma eval_t3A1Q {R:Type u} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) :
    Q3.eval (t3A1Q (ringOps R) (Q3.mkCtx (ringOps R) y)) x=t3A1 x y 1:=by
  rw[t3A1Q,eval_mkQ3Deg4 hQ];simp only[t3A1];ring
lemma eval_t3A2Q {R:Type u} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) :
    Q3.eval (t3A2Q (ringOps R) (Q3.mkCtx (ringOps R) y)) x=t3A2 x y 1:=by
  rw[t3A2Q,eval_mkQ3Deg4 hQ];simp only[t3A2];ring
lemma eval_t3A3Q {R:Type u} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) :
    Q3.eval (t3A3Q (ringOps R) (Q3.mkCtx (ringOps R) y)) x=t3A3 x y 1:=by
  rw[t3A3Q,eval_mkQ3Deg4 hQ];simp only[t3A3];ring
lemma eval_t3A4Q {R:Type u} [CommRing R] {x y:R} (hQ:qfPoly x y 1=0) :
    Q3.eval (t3A4Q (ringOps R) (Q3.mkCtx (ringOps R) y)) x=t3A4 x y 1:=by
  rw[t3A4Q,eval_mkQ3Deg4 hQ];simp only[t3A4];ring
lemma hasL1_t3DenQ:Q3.HasL1 20000 (t3DenQ pOps pCtx):=(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
lemma hasL1_t3E1zQ:Q3.HasL1 30000 (t3E1zQ pOps pCtx):=(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
lemma hasL1_t3E2zQ:Q3.HasL1 25000 (t3E2zQ pOps pCtx):=(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
lemma hasL1_t3E3zQ:Q3.HasL1 8000 (t3E3zQ pOps pCtx):=(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
lemma hasL1_t3E4zQ:Q3.HasL1 2000 (t3E4zQ pOps pCtx):=(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
lemma hasPow10_t3DenQ:Q3.HasPow10 5 (t3DenQ pOps pCtx):=hasL1_t3DenQ.mono (by decide)
lemma hasPow10_t3E1zQ:Q3.HasPow10 5 (t3E1zQ pOps pCtx):=hasL1_t3E1zQ.mono (by decide)
lemma hasPow10_t3E2zQ:Q3.HasPow10 5 (t3E2zQ pOps pCtx):=hasL1_t3E2zQ.mono (by decide)
lemma hasPow10_t3E3zQ:Q3.HasPow10 5 (t3E3zQ pOps pCtx):=hasL1_t3E3zQ.mono (by decide)
lemma hasPow10_t3E4zQ:Q3.HasPow10 5 (t3E4zQ pOps pCtx):=hasL1_t3E4zQ.mono (by decide)
lemma hasPow10_t3A0Q:Q3.HasPow10 4 (t3A0Q pOps pCtx):=(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
lemma hasPow10_t3A1Q:Q3.HasPow10 4 (t3A1Q pOps pCtx):=(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
lemma hasPow10_t3A2Q:Q3.HasPow10 4 (t3A2Q pOps pCtx):=(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
lemma hasPow10_t3A3Q:Q3.HasPow10 4 (t3A3Q pOps pCtx):=(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
lemma hasPow10_t3A4Q:Q3.HasPow10 4 (t3A4Q pOps pCtx):=(hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
def prem4HornerAux {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S)
    (den e1 e2 e3 e4:Q3 S):List (Q3 S)->Q3 S × Q3 S × Q3 S × Q3 S × Q3 S
  | []=>(Q3.zero ops,Q3.zero ops,Q3.zero ops,Q3.zero ops,Q3.one ops)
  | [a0]=>(a0,Q3.zero ops,Q3.zero ops,Q3.zero ops,Q3.one ops)
  | [a0,a1]=>(a0,a1,Q3.zero ops,Q3.zero ops,Q3.one ops)
  | [a0,a1,a2]=>(a0,a1,a2,Q3.zero ops,Q3.one ops)
  | [a0,a1,a2,a3]=>(a0,a1,a2,a3,Q3.one ops)
  | a :: b :: c :: d :: e :: rest =>
    match prem4HornerAux ops ctx den e1 e2 e3 e4 (b :: c :: d :: e :: rest) with
    | (r0,r1,r2,r3,dPow) =>
      Q3.bindQ3 ops (Q3.qMul ops ctx den dPow) fun dPow' =>
      Q3.bindQ3 ops (Q3.qSub ops (Q3.qMul ops ctx dPow' a) (Q3.qMul ops ctx r3 e4)) fun s0 =>
      Q3.bindQ3 ops (Q3.qAdd ops (Q3.qMul ops ctx den r0) (Q3.qMul ops ctx r3 e3)) fun s1 =>
      Q3.bindQ3 ops (Q3.qSub ops (Q3.qMul ops ctx den r1) (Q3.qMul ops ctx r3 e2)) fun s2 =>
      Q3.bindQ3 ops (Q3.qAdd ops (Q3.qMul ops ctx den r2) (Q3.qMul ops ctx r3 e1)) fun s3 =>
        (s0,s1,s2,s3,dPow')
def prem4Horner {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S) (p:List (Q3 S)) :
    Q3 S × Q3 S × Q3 S × Q3 S :=
  Q3.bindQ3 ops (t3DenQ ops ctx) fun den=>Q3.bindQ3 ops (t3E1zQ ops ctx) fun e1 =>
  Q3.bindQ3 ops (t3E2zQ ops ctx) fun e2=>Q3.bindQ3 ops (t3E3zQ ops ctx) fun e3 =>
  Q3.bindQ3 ops (t3E4zQ ops ctx) fun e4 =>
    let r:=prem4HornerAux ops ctx den e1 e2 e3 e4 p;(r.1,r.2.1,r.2.2.1,r.2.2.2.1)
lemma map_prem4HornerAux {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S) (den e1 e2 e3 e4:Q3 S) (p:List (Q3 S)) :
    let r:=prem4HornerAux ops₁ ctx den e1 e2 e3 e4 p
    (Q3.map φ r.1,Q3.map φ r.2.1,Q3.map φ r.2.2.1,Q3.map φ r.2.2.2.1,Q3.map φ r.2.2.2.2) =
      prem4HornerAux ops₂ (Q3.mapCtx φ ctx) (Q3.map φ den) (Q3.map φ e1) (Q3.map φ e2)
        (Q3.map φ e3) (Q3.map φ e4) (ZPoly.mapList φ p):=by
  induction p with
  | nil=>simp[prem4HornerAux,ZPoly.mapList_nil,Q3.map_zero hφ,Q3.map_one hφ]
  | cons a rest ih =>
    rcases rest with _ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,tail⟩⟩⟩⟩
    · simp[prem4HornerAux,ZPoly.mapList_cons,ZPoly.mapList_nil,Q3.map_zero hφ,Q3.map_one hφ]
    · simp[prem4HornerAux,ZPoly.mapList_cons,ZPoly.mapList_nil,Q3.map_zero hφ,Q3.map_one hφ]
    · simp[prem4HornerAux,ZPoly.mapList_cons,ZPoly.mapList_nil,Q3.map_zero hφ,Q3.map_one hφ]
    · simp[prem4HornerAux,ZPoly.mapList_cons,ZPoly.mapList_nil,Q3.map_one hφ]
    · dsimp only
      conv_rhs=>rw[ZPoly.mapList_cons,ZPoly.mapList_cons,ZPoly.mapList_cons,ZPoly.mapList_cons,ZPoly.mapList_cons]
      rw[prem4HornerAux,prem4HornerAux];rcases h1:prem4HornerAux ops₁ ctx den e1 e2 e3 e4 (b :: c :: d :: e :: tail) with ⟨r0,r1,r2,r3,dPow⟩
      simp only[h1,ZPoly.mapList_cons] at ih ⊢;rw[←ih];simp only[Q3.bindQ3_eq ops₁ hφ.bind_eq₁,Q3.bindQ3_eq ops₂ hφ.bind_eq₂,Q3.map_qAdd hφ,Q3.map_qSub hφ,Q3.map_qMul hφ]
lemma map_prem4Horner {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S) (p:List (Q3 S)) :
    let r:=prem4Horner ops₁ ctx p
    (Q3.map φ r.1,Q3.map φ r.2.1,Q3.map φ r.2.2.1,Q3.map φ r.2.2.2) =
      prem4Horner ops₂ (Q3.mapCtx φ ctx) (ZPoly.mapList φ p):=by
  dsimp only[prem4Horner];simp only[Q3.bindQ3_eq ops₁ hφ.bind_eq₁,Q3.bindQ3_eq ops₂ hφ.bind_eq₂]
  have haux:=map_prem4HornerAux hφ ctx (t3DenQ ops₁ ctx) (t3E1zQ ops₁ ctx) (t3E2zQ ops₁ ctx)
    (t3E3zQ ops₁ ctx) (t3E4zQ ops₁ ctx) p
  dsimp only at haux;simp only[t3DenQ,t3E1zQ,t3E2zQ,t3E3zQ,t3E4zQ,map_mkQ3Deg4 hφ] at haux
  rcases hL:prem4HornerAux ops₁ ctx (t3DenQ ops₁ ctx) (t3E1zQ ops₁ ctx) (t3E2zQ ops₁ ctx)
      (t3E3zQ ops₁ ctx) (t3E4zQ ops₁ ctx) p with ⟨a0,a1,a2,a3,ad⟩
  rcases hR:prem4HornerAux ops₂ (Q3.mapCtx φ ctx) (t3DenQ ops₂ (Q3.mapCtx φ ctx))
      (t3E1zQ ops₂ (Q3.mapCtx φ ctx)) (t3E2zQ ops₂ (Q3.mapCtx φ ctx))
      (t3E3zQ ops₂ (Q3.mapCtx φ ctx)) (t3E4zQ ops₂ (Q3.mapCtx φ ctx)) (ZPoly.mapList φ p) with ⟨b0,b1,b2,b3,bd⟩
  simp only[t3DenQ,t3E1zQ,t3E2zQ,t3E3zQ,t3E4zQ] at hL hR;rw[hL,hR] at haux;simp only[Prod.mk.injEq] at haux ⊢;exact ⟨haux.1,haux.2.1,haux.2.2.1,haux.2.2.2.1⟩
lemma eval_prem4HornerAux {R:Type u} [CommRing R] {x y z':R}
    (hQ:qfPoly x y 1=0) (hC:t3QuarticHom x y 1 1 z'=0) (p:List (Q3 R)) :
    let ctx:=Q3.mkCtx (ringOps R) y
    let r:=prem4HornerAux (ringOps R) ctx (t3DenQ (ringOps R) ctx) (t3E1zQ (ringOps R) ctx)
      (t3E2zQ (ringOps R) ctx) (t3E3zQ (ringOps R) ctx) (t3E4zQ (ringOps R) ctx) p
    Q3.eval r.1 x+Q3.eval r.2.1 x*z'+Q3.eval r.2.2.1 x*z'^2+Q3.eval r.2.2.2.1 x*z'^3 =
      Q3.eval r.2.2.2.2 x*ZPoly.evalLo x z' p/\Q3.eval r.2.2.2.2 x=(t3Den x y 1)^(p.length-4):=by
  induction p with
  | nil=>simp[prem4HornerAux,ZPoly.evalLo]
  | cons a rest ih =>
    rcases rest with _ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,tail⟩⟩⟩⟩
    · simp[prem4HornerAux,ZPoly.evalLo]
    · simp[prem4HornerAux,ZPoly.evalLo];ring
    · simp[prem4HornerAux,ZPoly.evalLo];ring
    · simp[prem4HornerAux,ZPoly.evalLo];ring
    · dsimp only[prem4HornerAux]
      rcases h1:prem4HornerAux (ringOps R) (Q3.mkCtx (ringOps R) y)
          (t3DenQ (ringOps R) (Q3.mkCtx (ringOps R) y)) (t3E1zQ (ringOps R) (Q3.mkCtx (ringOps R) y))
          (t3E2zQ (ringOps R) (Q3.mkCtx (ringOps R) y)) (t3E3zQ (ringOps R) (Q3.mkCtx (ringOps R) y))
          (t3E4zQ (ringOps R) (Q3.mkCtx (ringOps R) y)) (b :: c :: d :: e :: tail) with ⟨r0,r1,r2,r3,dPow⟩
      simp only[h1] at ih
      have hbind:∀ (u:Q3 R) {α:Type u} (f:Q3 R->α),Q3.bindQ3 (ringOps R) u f=f u :=
        fun u _ f=>Q3.bindQ3_eq (ringOps R) (fun _ _=>rfl) u f
      simp only[hbind,Q3.eval_qAdd,Q3.eval_qSub,Q3.eval_qMul hQ,eval_t3DenQ hQ,eval_t3E1zQ hQ,eval_t3E2zQ hQ,eval_t3E3zQ hQ,eval_t3E4zQ hQ];constructor
      · have hlo:ZPoly.evalLo x z' (a :: b :: c :: d :: e :: tail) =
            Q3.eval a x+z'*ZPoly.evalLo x z' (b :: c :: d :: e :: tail):=rfl
        rw[hlo];have hC':t3Den x y 1*z'^4-t3E1z x y 1*z'^3+t3E2z x y 1*z'^2-t3E3z x y 1*z'+t3E4z x y 1=0:=by simpa[t3QuarticHom] using hC
        linear_combination t3Den x y 1*z'*ih.1-Q3.eval r3 x*hC'
      · rw[ih.2,show (a :: b :: c :: d :: e :: tail).length-4=(b :: c :: d :: e :: tail).length-4+1 by simp,pow_succ];ring
lemma eval_prem4Horner {R:Type u} [CommRing R] {x y z':R}
    (hQ:qfPoly x y 1=0) (hC:t3QuarticHom x y 1 1 z'=0) (p:List (Q3 R)) :
    let r:=prem4Horner (ringOps R) (Q3.mkCtx (ringOps R) y) p
    Q3.eval r.1 x+Q3.eval r.2.1 x*z'+Q3.eval r.2.2.1 x*z'^2+Q3.eval r.2.2.2 x*z'^3 =
      (t3Den x y 1)^(p.length-4)*ZPoly.evalLo x z' p:=by
  have h:=eval_prem4HornerAux hQ hC p
  have hbind:∀ (a:Q3 R) {α:Type u} (f:Q3 R->α),Q3.bindQ3 (ringOps R) a f=f a :=
    fun a _ f=>Q3.bindQ3_eq (ringOps R) (fun _ _=>rfl) a f
  dsimp only[prem4Horner];simp only[hbind];rw[h.1,h.2]
lemma hasPow10_prem4HornerAux {e:ℕ} {p:List (Q3 (Polynomial ℤ))} (hp:ZPoly.HasPow10List e p) :
    let r:=prem4HornerAux pOps pCtx (t3DenQ pOps pCtx) (t3E1zQ pOps pCtx) (t3E2zQ pOps pCtx)
      (t3E3zQ pOps pCtx) (t3E4zQ pOps pCtx) p
    Q3.HasPow10 (e+8*(p.length-4)) r.1/\Q3.HasPow10 (e+8*(p.length-4)) r.2.1/\Q3.HasPow10 (e+8*(p.length-4)) r.2.2.1/\Q3.HasPow10 (e+8*(p.length-4)) r.2.2.2.1/\Q3.HasPow10 (8*(p.length-4)) r.2.2.2.2:=by
  have hd:=hasL1_t3DenQ;have h1:=hasL1_t3E1zQ;have h2:=hasL1_t3E2zQ;have h3:=hasL1_t3E3zQ;have h4:=hasL1_t3E4zQ
  induction p with
  | nil=>exact ⟨Q3.HasPow10.zero.mono (by omega),Q3.HasPow10.zero.mono (by omega),Q3.HasPow10.zero.mono (by omega),Q3.HasPow10.zero.mono (by omega),Q3.HasPow10.one.mono (by omega)⟩
  | cons a rest ih =>
    rcases rest with _ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e0,tail⟩⟩⟩⟩
    · exact ⟨hp a (by simp),Q3.HasPow10.zero.mono (by omega),Q3.HasPow10.zero.mono (by omega),Q3.HasPow10.zero.mono (by omega),Q3.HasPow10.one.mono (by omega)⟩
    · exact ⟨hp a (by simp),hp b (by simp),Q3.HasPow10.zero.mono (by omega),Q3.HasPow10.zero.mono (by omega),Q3.HasPow10.one.mono (by omega)⟩
    · exact ⟨hp a (by simp),hp b (by simp),hp c (by simp),Q3.HasPow10.zero.mono (by omega),Q3.HasPow10.one.mono (by omega)⟩
    · exact ⟨hp a (by simp),hp b (by simp),hp c (by simp),hp d (by simp),Q3.HasPow10.one.mono (by omega)⟩
    · have ih':=ih (fun x hx=>hp x (by simp[hx]))
      dsimp only[prem4HornerAux]
      rcases hrec:prem4HornerAux pOps pCtx (t3DenQ pOps pCtx) (t3E1zQ pOps pCtx) (t3E2zQ pOps pCtx)
          (t3E3zQ pOps pCtx) (t3E4zQ pOps pCtx) (b :: c :: d :: e0 :: tail) with ⟨r0,r1,r2,r3,dPow⟩
      simp only[hrec] at ih';rcases ih' with ⟨hr0,hr1,hr2,hr3,hdp⟩
      set k:=(b :: c :: d :: e0 :: tail).length-4;have hlen:(a :: b :: c :: d :: e0 :: tail).length-4=k+1:=by simp[k]
      have hdPow_raw:=Q3.HasL1.qMul hd hdp;have h10_8:10^(8*(k+1))=100000000*10^(8*k):=by rw[Nat.mul_add,pow_add,mul_comm];rfl
      have h10_e8:10^(e+8*(k+1))=100000000*10^(e+8*k):=by
        rw[show e+8*(k+1)=(e+8*k)+8 by omega,pow_add,mul_comm];rfl
      have hs0:=Q3.HasL1.qSub (Q3.HasL1.qMul hdPow_raw (hp a (by simp))) (Q3.HasL1.qMul hr3 h4)
      have hs1:=Q3.HasL1.qAdd (Q3.HasL1.qMul hd hr0) (Q3.HasL1.qMul hr3 h3);have hs2:=Q3.HasL1.qSub (Q3.HasL1.qMul hd hr1) (Q3.HasL1.qMul hr3 h2);have hs3:=Q3.HasL1.qAdd (Q3.HasL1.qMul hd hr2) (Q3.HasL1.qMul hr3 h1);have hbind:∀ (u:Q3 (Polynomial ℤ)) {α:Type} (f:Q3 (Polynomial ℤ)->α),Q3.bindQ3 pOps u f=f u:=fun u _ f=>Q3.bindQ3_eq pOps (fun _ _=>rfl) u f
      simp only[hbind];rw[hlen];refine ⟨hs0.mono ?_,hs1.mono ?_,hs2.mono ?_,hs3.mono ?_,hdPow_raw.mono ?_⟩
      · rw[h10_e8,show 10^(e+8*k)=10^(8*k)*10^e by rw[pow_add,mul_comm]]
        set t:=10^(8*k)*10^e;have h1':31*(31*(20000*10^(8*k))*10^e)=19220000*t:=by ring
        rw[h1'];omega
      · rw[h10_e8];set t:=10^(e+8*k);omega
      · rw[h10_e8];set t:=10^(e+8*k);omega
      · rw[h10_e8];set t:=10^(e+8*k);omega
      · rw[h10_8];set t:=10^(8*k);omega
lemma hasPow10_prem4Horner {e:ℕ} {p:List (Q3 (Polynomial ℤ))} (hp:ZPoly.HasPow10List e p) :
    let r:=prem4Horner pOps pCtx p
    Q3.HasPow10 (e+8*(p.length-4)) r.1/\Q3.HasPow10 (e+8*(p.length-4)) r.2.1/\Q3.HasPow10 (e+8*(p.length-4)) r.2.2.1/\Q3.HasPow10 (e+8*(p.length-4)) r.2.2.2:=by
  have h:=hasPow10_prem4HornerAux hp;have hbind:∀ (u:Q3 (Polynomial ℤ)) {α:Type} (f:Q3 (Polynomial ℤ)->α),Q3.bindQ3 pOps u f=f u:=fun u _ f=>Q3.bindQ3_eq pOps (fun _ _=>rfl) u f
  dsimp only[prem4Horner];simp only[hbind];exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
def evalPrem4One {S:Type u} (ops:RingOps S) (F:Q3Ctx S->List (Q3 S)) (y:S) :
    Q3 S × Q3 S × Q3 S × Q3 S :=
  Q3.bindCtx ops (Q3.mkCtx ops y) fun ctx=>Q3.bindList ops (F ctx) fun p=>prem4Horner ops ctx p
def isZeroQuadZ (t:Q3 ℤ × Q3 ℤ × Q3 ℤ × Q3 ℤ):Bool :=
  t.1 == Q3.zero zOps && t.2.1 == Q3.zero zOps && t.2.2.1 == Q3.zero zOps && t.2.2.2 == Q3.zero zOps
lemma prem4One_poly_eq_zero
    (F_poly:List (Q3 (Polynomial ℤ))) (F_int:Q3Ctx ℤ->List (Q3 ℤ))
    (hspec:∀ k:ℤ,ZPoly.mapList (Polynomial.evalRingHom k) F_poly=F_int (Q3.mkCtx zOps k))
    (e:ℕ) (hpow:ZPoly.HasPow10List e F_poly) (E:ℕ) (hE:e+8*(F_poly.length-4)<= E)
    (hcheck:isZeroQuadZ (evalPrem4One zOps F_int (Int.ofNat (Nat.pow 10 E)))=true) :
    prem4Horner pOps pCtx F_poly=(Q3.zero pOps,Q3.zero pOps,Q3.zero pOps,Q3.zero pOps):=by
  have hp:=hasPow10_prem4Horner hpow;simp only[isZeroQuadZ,Bool.and_eq_true] at hcheck
  have hev:∀ k:ℤ,let r:=prem4Horner pOps pCtx F_poly
      (Q3.map (Polynomial.evalRingHom k) r.1,Q3.map (Polynomial.evalRingHom k) r.2.1,Q3.map (Polynomial.evalRingHom k) r.2.2.1,Q3.map (Polynomial.evalRingHom k) r.2.2.2) =
      evalPrem4One zOps F_int k:=fun k=>by
    have hm:=map_prem4Horner (ringOpsHom_evalZ k) pCtx F_poly;dsimp only[evalPrem4One] at hm ⊢;rw[Q3.bindCtx_eq zOps bindZ_eq,Q3.bindList_eq zOps bindZ_eq]
    have hctx:Q3.mapCtx (Polynomial.evalRingHom k) pCtx=Q3.mkCtx zOps k:=by
      simpa using Q3.mapCtx_mkCtx (ringOpsHom_evalZ k) Polynomial.X
    rwa[hctx,hspec k] at hm
  exact Prod.ext
    (Q3.poly_eq_zero_of_kronecker _ (fun k=>(evalPrem4One zOps F_int k).1) (fun k=>congrArg Prod.fst (hev k)) E (hp.1.mono hE) hcheck.1.1.1)
    (Prod.ext
      (Q3.poly_eq_zero_of_kronecker _ (fun k=>(evalPrem4One zOps F_int k).2.1) (fun k=>congrArg (fun t=>t.2.1) (hev k)) E (hp.2.1.mono hE) hcheck.1.1.2)
      (Prod.ext
        (Q3.poly_eq_zero_of_kronecker _ (fun k=>(evalPrem4One zOps F_int k).2.2.1) (fun k=>congrArg (fun t=>t.2.2.1) (hev k)) E (hp.2.2.1.mono hE) hcheck.1.2)
        (Q3.poly_eq_zero_of_kronecker _ (fun k=>(evalPrem4One zOps F_int k).2.2.2) (fun k=>congrArg (fun t=>t.2.2.2) (hev k)) E (hp.2.2.2.mono hE) hcheck.2)))
lemma evalLo_zero_of_prem4_poly_zero
    (F_poly:List (Q3 (Polynomial ℤ)))
    (h0:prem4Horner pOps pCtx F_poly=(Q3.zero pOps,Q3.zero pOps,Q3.zero pOps,Q3.zero pOps))
    {R:Type u} [CommRing R] {x y z':R} (hQ:qfPoly x y 1=0) (hC:t3QuarticHom x y 1 1 z'=0)
    (F_R:List (Q3 R)) (hmap:F_R=ZPoly.mapList (Polynomial.eval₂RingHom (Int.castRingHom R) y) F_poly) :
    (t3Den x y 1)^(F_poly.length-4)*ZPoly.evalLo x z' F_R=0:=by
  let φ:=Polynomial.eval₂RingHom (Int.castRingHom R) y;have hφ:=ringOpsHom_of_ringHom φ;have hpr:=map_prem4Horner hφ pCtx F_poly;dsimp only at hpr;have hctx:Q3.mapCtx φ pCtx=Q3.mkCtx (ringOps R) y:=by simpa[φ] using Q3.mapCtx_mkCtx hφ Polynomial.X
  rw[h0,hctx,←hmap,Q3.map_zero hφ] at hpr;have hev:=eval_prem4Horner hQ hC F_R;dsimp only at hev;rw[←hpr,show F_R.length=F_poly.length by rw[hmap,ZPoly.mapList,List.length_map]] at hev
  simp only[Q3.eval_zero,zero_mul,add_zero] at hev;exact hev.symm
lemma prem4_eval_zero_of_kronecker
    (F_poly:List (Q3 (Polynomial ℤ))) (F_int:Q3Ctx ℤ->List (Q3 ℤ))
    (hmap_eval:∀ k:ℤ,ZPoly.mapList (Polynomial.evalRingHom k) F_poly=F_int (Q3.mkCtx zOps k))
    (e E len:ℕ) (hpow:ZPoly.HasPow10List e F_poly)
    (hlen0:(F_int (Q3.mkCtx zOps 0)).length=len) (hE:e+8*(len-4)<= E)
    (hcheck:isZeroQuadZ (evalPrem4One zOps F_int (Int.ofNat (Nat.pow 10 E)))=true)
    {R:Type u} [CommRing R] {x y z':R} (hQ:qfPoly x y 1=0) (hC:t3QuarticHom x y 1 1 z'=0)
    (F_R:List (Q3 R)) (hmap_R:ZPoly.mapList (Polynomial.eval₂RingHom (Int.castRingHom R) y) F_poly=F_R) :
    (t3Den x y 1)^(len-4)*ZPoly.evalLo x z' F_R=0:=by
  have hlen:F_poly.length=len:=by
    have h0:(ZPoly.mapList (Polynomial.evalRingHom 0) F_poly).length=len:=by rw[hmap_eval 0];exact hlen0
    simpa[ZPoly.mapList] using h0
  have hpr0:=prem4One_poly_eq_zero F_poly F_int hmap_eval e hpow E (by rw[hlen];exact hE) hcheck
  have hev0:=evalLo_zero_of_prem4_poly_zero F_poly hpr0 hQ hC F_R hmap_R.symm;rwa[hlen] at hev0
def t3UList {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):List (Q3 S) :=
  [Q3.qNeg ops (t3A0Q ops ctx),Q3.qNeg ops (t3A1Q ops ctx),Q3.qNeg ops (t3A2Q ops ctx)]
def t3VList {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):List (Q3 S) :=
  [t3A3Q ops ctx,t3A4Q ops ctx]
lemma mapList_t3U {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S) :
    ZPoly.mapList φ (t3UList ops₁ ctx)=t3UList ops₂ (Q3.mapCtx φ ctx):=by
  simp only[t3UList,ZPoly.mapList_cons,ZPoly.mapList_nil,Q3.map_qNeg hφ,t3A0Q,t3A1Q,t3A2Q,map_mkQ3Deg4 hφ]
lemma mapList_t3V {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S) :
    ZPoly.mapList φ (t3VList ops₁ ctx)=t3VList ops₂ (Q3.mapCtx φ ctx):=by
  simp only[t3VList,ZPoly.mapList_cons,ZPoly.mapList_nil,t3A3Q,t3A4Q,map_mkQ3Deg4 hφ]
lemma evalLo_t3U {R:Type u} [CommRing R] {x y z':R} (hQ:qfPoly x y 1=0) :
    ZPoly.evalLo x z' (t3UList (ringOps R) (Q3.mkCtx (ringOps R) y)) =
      -(t3A0 x y 1+t3A1 x y 1*z'+t3A2 x y 1*z'^2):=by
  simp only[t3UList,ZPoly.evalLo,Q3.eval_qNeg,eval_t3A0Q hQ,eval_t3A1Q hQ,eval_t3A2Q hQ];ring
lemma evalLo_t3V {R:Type u} [CommRing R] {x y z':R} (hQ:qfPoly x y 1=0) :
    ZPoly.evalLo x z' (t3VList (ringOps R) (Q3.mkCtx (ringOps R) y)) =
      t3A3 x y 1+t3A4 x y 1*z':=by
  simp only[t3VList,ZPoly.evalLo,eval_t3A3Q hQ,eval_t3A4Q hQ];ring
lemma hasPow10_t3U:ZPoly.HasPow10List 4 (t3UList pOps pCtx) :=
  ZPoly.HasPow10List.cons hasPow10_t3A0Q.qNeg (ZPoly.HasPow10List.cons hasPow10_t3A1Q.qNeg
    (ZPoly.HasPow10List.cons hasPow10_t3A2Q.qNeg (ZPoly.HasPow10List.nil 4)))
lemma hasPow10_t3V:ZPoly.HasPow10List 4 (t3VList pOps pCtx) :=
  ZPoly.HasPow10List.cons hasPow10_t3A3Q (ZPoly.HasPow10List.cons hasPow10_t3A4Q (ZPoly.HasPow10List.nil 4))
private def t3IncPoly {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):List (Q3 S) :=
  let U:=t3UList ops ctx;let V:=t3VList ops ctx;let U2:=ZPoly.loMul ops ctx U U;let U3:=ZPoly.loMul ops ctx U2 U;let V2:=ZPoly.loMul ops ctx V V;let V3:=ZPoly.loMul ops ctx V2 V;let U2V:=ZPoly.loMul ops ctx U2 V;let UV2:=ZPoly.loMul ops ctx U V2
  ZPoly.loAdd ops (ZPoly.loAdd ops (ZPoly.loAdd ops
    (ZPoly.loMulInt ops [0,1,-3,1,1] V3) (ZPoly.loMulInt ops [-1,0,1] U2V)) U3)
    (ZPoly.loMulInt ops [0,0,2,-3] UV2)
private lemma mapList_t3IncPoly {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S) :
    ZPoly.mapList φ (t3IncPoly ops₁ ctx)=t3IncPoly ops₂ (Q3.mapCtx φ ctx):=by
  simp only[t3IncPoly,ZPoly.mapList_loAdd hφ,ZPoly.mapList_loMul hφ,ZPoly.mapList_loMulInt hφ,mapList_t3U hφ,mapList_t3V hφ]
theorem t3_incidence {R:Type u} [CommRing R] {x y y' z':R}
    (hQ:qfPoly x y 1=0) (hC:t3QuarticHom x y 1 1 z'=0) (hY:t3YRelHom x y 1 1 y' z'=0) :
    (t3Den x y 1)^4*(t3A3 x y 1+t3A4 x y 1*z')^3*qfPoly 1 y' z'=0:=by
  have hpow:ZPoly.HasPow10List 32 (t3IncPoly pOps pCtx):=by
    dsimp only[t3IncPoly];have hU:=hasPow10_t3U;have hV:=hasPow10_t3V;have hU2:ZPoly.HasPow10List 13 _:=(hU.loMul hU).mono (by decide)
    have hU3:ZPoly.HasPow10List 24 _:=(hU2.loMul hU).mono (by decide)
    have hV2:ZPoly.HasPow10List 12 _:=(hV.loMul hV).mono (by decide)
    have hV3:ZPoly.HasPow10List 21 _:=(hV2.loMul hV).mono (by decide)
    have hU2V:ZPoly.HasPow10List 24 _:=(hU2.loMul hV).mono (by decide)
    have hUV2:ZPoly.HasPow10List 21 _:=(hU.loMul hV2).mono (by decide)
    have ht1:ZPoly.HasPow10List 28 _:=(hV3.loMulInt [0,1,-3,1,1] (by decide:∀ k∈([0,1,-3,1,1]:List ℤ),k.natAbs<= 10^1)).mono (by decide)
    have ht2:ZPoly.HasPow10List 28 _:=(hU2V.loMulInt [-1,0,1] (by decide:∀ k∈([-1,0,1]:List ℤ),k.natAbs<= 10^1)).mono (by decide)
    have ht3:ZPoly.HasPow10List 28 _:=(hUV2.loMulInt [0,0,2,-3] (by decide:∀ k∈([0,0,2,-3]:List ℤ),k.natAbs<= 10^1)).mono (by decide)
    exact (((ht1.loAdd ht2).loAdd (hU3.mono (by decide:24<= 28))).loAdd ht3).mono (by decide)
  have hev0:=prem4_eval_zero_of_kronecker (t3IncPoly pOps pCtx) (t3IncPoly zOps)
    (fun k=>by rw[mapList_t3IncPoly (ringOpsHom_evalZ k) pCtx];simpa using congrArg (t3IncPoly zOps) (Q3.mapCtx_mkCtx (ringOpsHom_evalZ k) Polynomial.X))
    32 64 8 hpow (by decide) (by decide) (by decide) hQ hC (t3IncPoly (ringOps R) (Q3.mkCtx (ringOps R) y))
    (by rw[mapList_t3IncPoly (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) pCtx]
        simpa using congrArg (t3IncPoly (ringOps R)) (Q3.mapCtx_mkCtx (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) Polynomial.X))
  have huv:-(t3A0 x y 1+t3A1 x y 1*z'+t3A2 x y 1*z'^2)=(t3A3 x y 1+t3A4 x y 1*z')*y':=by
    have hY':t3A0 x y 1+t3A1 x y 1*z'+t3A2 x y 1*z'^2+t3A3 x y 1*y'+t3A4 x y 1*y'*z'=0:=by
      simpa[t3YRelHom] using hY
    linear_combination -hY'
  have hev_inc:ZPoly.evalLo x z' (t3IncPoly (ringOps R) (Q3.mkCtx (ringOps R) y)) =
      (t3A3 x y 1+t3A4 x y 1*z')^3*qfPoly 1 y' z':=by
    simp only[t3IncPoly,ZPoly.evalLo_add,ZPoly.evalLo_mul hQ,ZPoly.evalLo_mulInt,ZPoly.evalIntList,evalLo_t3U hQ,evalLo_t3V hQ,huv,qfPoly];ring
  rw[hev_inc] at hev0;simpa[mul_assoc] using hev0
private def evalDeg4UV {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S)
    (c40 c31 c22 c21 c20 c13 c12 c11 c10 c04 c03 c02 c01 c00:ℤ):List (Q3 S) :=
  let U:=t3UList ops ctx;let V:=t3VList ops ctx;let U2:=ZPoly.loMul ops ctx U U;let U3:=ZPoly.loMul ops ctx U2 U;let U4:=ZPoly.loMul ops ctx U2 U2;let V2:=ZPoly.loMul ops ctx V V;let V3:=ZPoly.loMul ops ctx V2 V;let V4:=ZPoly.loMul ops ctx V2 V2
  ZPoly.loAdd ops
    (ZPoly.loAdd ops
      (ZPoly.loAdd ops
        (ZPoly.loMulInt ops [c40,0,c20,c10,c00] V4)
        (ZPoly.loMulInt ops [c31,c21,c11,c01] (ZPoly.loMul ops ctx U V3)))
      (ZPoly.loAdd ops
        (ZPoly.loMulInt ops [c22,c12,c02] (ZPoly.loMul ops ctx U2 V2))
        (ZPoly.loMulInt ops [c13,c03] (ZPoly.loMul ops ctx U3 V))))
    (ZPoly.loScaleInt ops c04 U4)
private lemma mapList_evalDeg4UV {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S)
    (c40 c31 c22 c21 c20 c13 c12 c11 c10 c04 c03 c02 c01 c00:ℤ) :
    ZPoly.mapList φ (evalDeg4UV ops₁ ctx c40 c31 c22 c21 c20 c13 c12 c11 c10 c04 c03 c02 c01 c00) =
      evalDeg4UV ops₂ (Q3.mapCtx φ ctx) c40 c31 c22 c21 c20 c13 c12 c11 c10 c04 c03 c02 c01 c00:=by
  simp only[evalDeg4UV,ZPoly.mapList_loAdd hφ,ZPoly.mapList_loMul hφ,ZPoly.mapList_loMulInt hφ,ZPoly.mapList_loScaleInt hφ,mapList_t3U hφ,mapList_t3V hφ]
private lemma evalLo_evalDeg4UV {R:Type u} [CommRing R] {x y y' z':R}
    (hQ:qfPoly x y 1=0) (hY:t3YRelHom x y 1 1 y' z'=0)
    (c40 c31 c22 c21 c20 c13 c12 c11 c10 c04 c03 c02 c01 c00:ℤ) :
    ZPoly.evalLo x z' (evalDeg4UV (ringOps R) (Q3.mkCtx (ringOps R) y)
        c40 c31 c22 c21 c20 c13 c12 c11 c10 c04 c03 c02 c01 c00) =
      (t3A3 x y 1+t3A4 x y 1*z')^4*((c40:R)+(c31:R)*y'+(c22:R)*y'^2+(c21:R)*y'*z'+(c20:R)*z'^2+(c13:R)*y'^3+(c12:R)*y'^2*z'+(c11:R)*y'*z'^2+(c10:R)*z'^3+(c04:R)*y'^4+(c03:R)*y'^3*z'+(c02:R)*y'^2*z'^2+(c01:R)*y'*z'^3+(c00:R)*z'^4):=by
  have huv:-(t3A0 x y 1+t3A1 x y 1*z'+t3A2 x y 1*z'^2)=(t3A3 x y 1+t3A4 x y 1*z')*y':=by
    have hY':t3A0 x y 1+t3A1 x y 1*z'+t3A2 x y 1*z'^2+t3A3 x y 1*y'+t3A4 x y 1*y'*z'=0:=by
      simpa[t3YRelHom] using hY
    linear_combination -hY'
  simp only[evalDeg4UV,ZPoly.evalLo_add,ZPoly.evalLo_mul hQ,ZPoly.evalLo_mulInt,ZPoly.evalLo_scaleInt,ZPoly.evalIntList,evalLo_t3U hQ,evalLo_t3V hQ,huv];ring
private lemma hasPow10_evalDeg4UV (c40 c31 c22 c21 c20 c13 c12 c11 c10 c04 c03 c02 c01 c00:ℤ)
    (hb:∀ k∈([c40,c31,c22,c21,c20,c13,c12,c11,c10,c04,c03,c02,c01,c00]:List ℤ),k.natAbs<= 10^4) :
    ZPoly.HasPow10List 46 (evalDeg4UV pOps pCtx c40 c31 c22 c21 c20 c13 c12 c11 c10 c04 c03 c02 c01 c00):=by
  dsimp only[evalDeg4UV];have hU:=hasPow10_t3U;have hV:=hasPow10_t3V;have hU2:ZPoly.HasPow10List 13 _:=(hU.loMul hU).mono (by decide)
  have hU3:ZPoly.HasPow10List 24 _:=(hU2.loMul hU).mono (by decide)
  have hU4:ZPoly.HasPow10List 33 _:=(hU2.loMul hU2).mono (by decide)
  have hV2:ZPoly.HasPow10List 12 _:=(hV.loMul hV).mono (by decide)
  have hV3:ZPoly.HasPow10List 21 _:=(hV2.loMul hV).mono (by decide)
  have hV4:ZPoly.HasPow10List 29 _:=(hV2.loMul hV2).mono (by decide)
  have hUV3:ZPoly.HasPow10List 30 _:=(hU.loMul hV3).mono (by decide)
  have hU2V2:ZPoly.HasPow10List 32 _:=(hU2.loMul hV2).mono (by decide)
  have hU3V:ZPoly.HasPow10List 37 _:=(hU3.loMul hV).mono (by decide)
  have hm0:∀ k∈([c40,0,c20,c10,c00]:List ℤ),k.natAbs<= 10^4:=fun k hk=>by
    simp only[List.mem_cons,List.not_mem_nil,or_false] at hk;rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact hb _ (by simp)
    · norm_num
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · exact hb _ (by simp)
  have hm1:∀ k∈([c31,c21,c11,c01]:List ℤ),k.natAbs<= 10^4:=fun k hk=>by
    simp only[List.mem_cons,List.not_mem_nil,or_false] at hk;rcases hk with rfl | rfl | rfl | rfl <;> exact hb _ (by simp)
  have hm2:∀ k∈([c22,c12,c02]:List ℤ),k.natAbs<= 10^4:=fun k hk=>by
    simp only[List.mem_cons,List.not_mem_nil,or_false] at hk;rcases hk with rfl | rfl | rfl <;> exact hb _ (by simp)
  have hm3:∀ k∈([c13,c03]:List ℤ),k.natAbs<= 10^4:=fun k hk=>by
    simp only[List.mem_cons,List.not_mem_nil,or_false] at hk;rcases hk with rfl | rfl <;> exact hb _ (by simp)
  have hp0:ZPoly.HasPow10List 43 _:=(hV4.loMulInt _ hm0).mono (by simp)
  have hp1:ZPoly.HasPow10List 43 _:=(hUV3.loMulInt _ hm1).mono (by simp)
  have hp2:ZPoly.HasPow10List 43 _:=(hU2V2.loMulInt _ hm2).mono (by simp)
  have hp3:ZPoly.HasPow10List 43 _:=(hU3V.loMulInt _ hm3).mono (by simp)
  have hp4:ZPoly.HasPow10List 43 _:=(hU4.loScaleInt c04 (hb _ (by simp))).mono (by decide)
  exact (((hp0.loAdd hp1).loAdd (hp2.loAdd hp3)).loAdd hp4).mono (by decide)
private def t3SymmQuarticPoly {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):List (Q3 S) :=
  let X:Q3 S:=⟨ops.zero,ops.one,ops.zero⟩;let X2:Q3 S:=⟨ops.zero,ops.zero,ops.one⟩;let X3:Q3 S:=⟨ctx.c0_3,ctx.c1_3,ctx.c2_3⟩;let X4:Q3 S:=⟨ctx.c0_4,ctx.c1_4,ctx.c2_4⟩;let d0:=evalDeg4UV ops ctx (-5) (-348) 2340 (-2982) 1128 (-1914) 27 4575 (-1275) 0 684 (-2400) 1728 (-348);let e1:=evalDeg4UV ops ctx 0 15 1059 (-5046) 2166 (-855) 5766 2190 (-1547) 0 (-3078) (-2544) 5928 (-1194)
  let e2:=evalDeg4UV ops ctx 0 0 (-30) (-2412) 1902 249 4176 (-303) (-1395) 0 (-2565) (-2631) 6021 (-1032);let e3:=evalDeg4UV ops ctx 0 0 (-5) (-582) 942 224 75 946 (-1186) 0 (-684) (-658) 1509 (-31);let e4:=evalDeg4UV ops ctx 0 0 0 0 162 0 (-162) 219 (-222) 0 (-57) (-45) 150 10
  ZPoly.loAdd ops
    (ZPoly.loSub ops (ZPoly.loAdd ops d0 (ZPoly.loScale ops ctx X2 e2)) (ZPoly.loScale ops ctx X e1))
    (ZPoly.loSub ops (ZPoly.loScale ops ctx X4 e4) (ZPoly.loScale ops ctx X3 e3))
private def t3SymmYRelPoly {S:Type u} (ops:RingOps S) (ctx:Q3Ctx S):List (Q3 S) :=
  let X:Q3 S:=⟨ops.zero,ops.one,ops.zero⟩;let X2:Q3 S:=⟨ops.zero,ops.zero,ops.one⟩;let Y:Q3 S:=⟨ctx.y,ops.zero,ops.zero⟩;let XY:Q3 S:=⟨ops.zero,ctx.y,ops.zero⟩;let a0:=evalDeg4UV ops ctx 0 0 0 13 71 (-13) (-65) (-20) (-271) 7 58 46 265 (-70);let a1:=evalDeg4UV ops ctx 0 0 0 (-111) 77 21 252 (-200) 232 (-21) (-153) 60 (-271) 51;let a2:=evalDeg4UV ops ctx 0 0 (-45) 263 (-648) 59 (-111) 549 964 (-14) (-130) (-182) (-1088) 404
  let a3:=evalDeg4UV ops ctx 0 0 0 25 (-335) 20 97 435 557 (-14) (-144) (-316) (-574) 228;let a4:=evalDeg4UV ops ctx 0 0 0 0 729 (-45) (-359) (-1037) (-1178) 42 411 768 1342 (-631)
  ZPoly.loAdd ops
    (ZPoly.loAdd ops (ZPoly.loAdd ops (ZPoly.loScale ops ctx X2 a0) (ZPoly.loScale ops ctx X a1)) a2)
    (ZPoly.loAdd ops (ZPoly.loScale ops ctx XY a3) (ZPoly.loScale ops ctx Y a4))
private lemma mapList_t3SymmQuarticPoly {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S) :
    ZPoly.mapList φ (t3SymmQuarticPoly ops₁ ctx)=t3SymmQuarticPoly ops₂ (Q3.mapCtx φ ctx):=by
  simp only[t3SymmQuarticPoly,ZPoly.mapList_loAdd hφ,ZPoly.mapList_loSub hφ,ZPoly.mapList_loScale hφ,mapList_evalDeg4UV hφ,Q3.map_mk,Q3.mapCtx,hφ.map_zero,hφ.map_one]
private lemma mapList_t3SymmYRelPoly {S:Type u} {T:Type v} {ops₁:RingOps S} {ops₂:RingOps T} {φ:S->T}
    (hφ:RingOpsHom ops₁ ops₂ φ) (ctx:Q3Ctx S) :
    ZPoly.mapList φ (t3SymmYRelPoly ops₁ ctx)=t3SymmYRelPoly ops₂ (Q3.mapCtx φ ctx):=by
  simp only[t3SymmYRelPoly,ZPoly.mapList_loAdd hφ,ZPoly.mapList_loScale hφ,mapList_evalDeg4UV hφ,Q3.map_mk,Q3.mapCtx,hφ.map_zero,hφ.map_one]
theorem t3_symm_quartic {R:Type u} [CommRing R] {x y y' z':R}
    (hQ:qfPoly x y 1=0) (hC:t3QuarticHom x y 1 1 z'=0) (hY:t3YRelHom x y 1 1 y' z'=0) :
    (t3Den x y 1)^5*(t3A3 x y 1+t3A4 x y 1*z')^4*t3QuarticHom 1 y' z' x 1=0:=by
  have hpow:ZPoly.HasPow10List 53 (t3SymmQuarticPoly pOps pCtx):=by
    dsimp only[t3SymmQuarticPoly]
    have hX:Q3.HasPow10 1 (⟨0,1,0⟩:Q3 (Polynomial ℤ)) :=
      ⟨by rw[Q3.polyL1_zero];decide,by rw[Q3.polyL1_one];decide,by rw[Q3.polyL1_zero];decide⟩
    have hX2:Q3.HasPow10 1 (⟨0,0,1⟩:Q3 (Polynomial ℤ)) :=
      ⟨by rw[Q3.polyL1_zero];decide,by rw[Q3.polyL1_zero];decide,by rw[Q3.polyL1_one];decide⟩
    have hX3:Q3.HasPow10 1 ⟨pCtx.c0_3,pCtx.c1_3,pCtx.c2_3⟩ :=
      ⟨Q3.ctxX_L1_c03.trans (by decide),Q3.ctxX_L1_c13.trans (by decide),Q3.ctxX_L1_c23.trans (by decide)⟩
    have hX4:Q3.HasPow10 2 ⟨pCtx.c0_4,pCtx.c1_4,pCtx.c2_4⟩ :=
      ⟨Q3.ctxX_L1_c04.trans (by decide),Q3.ctxX_L1_c14.trans (by decide),Q3.ctxX_L1_c24.trans (by decide)⟩
    have hd0:=hasPow10_evalDeg4UV (-5) (-348) 2340 (-2982) 1128 (-1914) 27 4575 (-1275) 0 684 (-2400) 1728 (-348) (by decide)
    have he1:=hasPow10_evalDeg4UV 0 15 1059 (-5046) 2166 (-855) 5766 2190 (-1547) 0 (-3078) (-2544) 5928 (-1194) (by decide)
    have he2:=hasPow10_evalDeg4UV 0 0 (-30) (-2412) 1902 249 4176 (-303) (-1395) 0 (-2565) (-2631) 6021 (-1032) (by decide)
    have he3:=hasPow10_evalDeg4UV 0 0 (-5) (-582) 942 224 75 946 (-1186) 0 (-684) (-658) 1509 (-31) (by decide)
    have he4:=hasPow10_evalDeg4UV 0 0 0 0 162 0 (-162) 219 (-222) 0 (-57) (-45) 150 10 (by decide)
    exact (((hd0.loAdd (he2.loScale hX2)).loSub (he1.loScale hX)).loAdd
      ((he4.loScale hX4).loSub (he3.loScale hX3))).mono (by decide)
  have hev0:=prem4_eval_zero_of_kronecker (t3SymmQuarticPoly pOps pCtx) (t3SymmQuarticPoly zOps)
    (fun k=>by rw[mapList_t3SymmQuarticPoly (ringOpsHom_evalZ k) pCtx];simpa using congrArg (t3SymmQuarticPoly zOps) (Q3.mapCtx_mkCtx (ringOpsHom_evalZ k) Polynomial.X))
    53 93 9 hpow (by decide) (by decide) (by decide) hQ hC (t3SymmQuarticPoly (ringOps R) (Q3.mkCtx (ringOps R) y))
    (by rw[mapList_t3SymmQuarticPoly (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) pCtx]
        simpa using congrArg (t3SymmQuarticPoly (ringOps R)) (Q3.mapCtx_mkCtx (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) Polynomial.X))
  have hx3:(-y^2+3*y-1)+(-y^3-2*y-1)*x+(y^2+3)*x^2=x^3:=by
    unfold qfPoly at hQ;linear_combination -hQ
  have hx4:(y^2+3)*(-y^2+3*y-1)+((-y^2+3*y-1)+(y^2+3)*(-y^3-2*y-1))*x+((-y^3-2*y-1)+(y^2+3)*(y^2+3))*x^2=x^4:=by
    linear_combination (x+y^2+3)*hx3
  have hsym:ZPoly.evalLo x z' (t3SymmQuarticPoly (ringOps R) (Q3.mkCtx (ringOps R) y)) =
      (t3A3 x y 1+t3A4 x y 1*z')^4*t3QuarticHom 1 y' z' x 1:=by
    dsimp only[t3SymmQuarticPoly];rw[ZPoly.evalLo_add,ZPoly.evalLo_sub,ZPoly.evalLo_add,ZPoly.evalLo_sub,ZPoly.evalLo_scale hQ,ZPoly.evalLo_scale hQ,ZPoly.evalLo_scale hQ,ZPoly.evalLo_scale hQ,evalLo_evalDeg4UV hQ hY,evalLo_evalDeg4UV hQ hY,evalLo_evalDeg4UV hQ hY,evalLo_evalDeg4UV hQ hY,evalLo_evalDeg4UV hQ hY];have hq1:Q3.eval ⟨(ringOps R).zero,(ringOps R).one,(ringOps R).zero⟩ x=x:=by simp[Q3.eval,ringOps]
    have hq2:Q3.eval ⟨(ringOps R).zero,(ringOps R).zero,(ringOps R).one⟩ x=x^2:=by simp[Q3.eval,ringOps]
    have hq3:Q3.eval ⟨(Q3.mkCtx (ringOps R) y).c0_3,(Q3.mkCtx (ringOps R) y).c1_3,(Q3.mkCtx (ringOps R) y).c2_3⟩ x=x^3:=by
      simp only[Q3.eval,Q3.mkCtx,ringOps];linear_combination hx3
    have hq4:Q3.eval ⟨(Q3.mkCtx (ringOps R) y).c0_4,(Q3.mkCtx (ringOps R) y).c1_4,(Q3.mkCtx (ringOps R) y).c2_4⟩ x=x^4:=by
      simp only[Q3.eval,Q3.mkCtx,ringOps];linear_combination hx4
    rw[hq1,hq2,hq3,hq4];simp only[t3QuarticHom,t3Den,t3E1z,t3E2z,t3E3z,t3E4z];ring
  rw[hsym] at hev0;simpa[mul_assoc] using hev0
theorem t3_symm_yrel {R:Type u} [CommRing R] {x y y' z':R}
    (hQ:qfPoly x y 1=0) (hC:t3QuarticHom x y 1 1 z'=0) (hY:t3YRelHom x y 1 1 y' z'=0) :
    (t3Den x y 1)^5*(t3A3 x y 1+t3A4 x y 1*z')^4*t3YRelHom 1 y' z' x y 1=0:=by
  have hpow:ZPoly.HasPow10List 52 (t3SymmYRelPoly pOps pCtx):=by
    dsimp only[t3SymmYRelPoly]
    have hX:Q3.HasPow10 1 (⟨0,1,0⟩:Q3 (Polynomial ℤ)) :=
      ⟨by rw[Q3.polyL1_zero];decide,by rw[Q3.polyL1_one];decide,by rw[Q3.polyL1_zero];decide⟩
    have hX2:Q3.HasPow10 1 (⟨0,0,1⟩:Q3 (Polynomial ℤ)) :=
      ⟨by rw[Q3.polyL1_zero];decide,by rw[Q3.polyL1_zero];decide,by rw[Q3.polyL1_one];decide⟩
    have hY0:Q3.HasPow10 1 ⟨pCtx.y,0,0⟩ :=
      ⟨by change Q3.polyL1 Polynomial.X<= 10;rw[Q3.polyL1_X];decide,by rw[Q3.polyL1_zero];decide,by rw[Q3.polyL1_zero];decide⟩
    have hXY:Q3.HasPow10 1 ⟨0,pCtx.y,0⟩ :=
      ⟨by rw[Q3.polyL1_zero];decide,by change Q3.polyL1 Polynomial.X<= 10;rw[Q3.polyL1_X];decide,by rw[Q3.polyL1_zero];decide⟩
    have ha0:=hasPow10_evalDeg4UV 0 0 0 13 71 (-13) (-65) (-20) (-271) 7 58 46 265 (-70) (by decide)
    have ha1:=hasPow10_evalDeg4UV 0 0 0 (-111) 77 21 252 (-200) 232 (-21) (-153) 60 (-271) 51 (by decide)
    have ha2:=hasPow10_evalDeg4UV 0 0 (-45) 263 (-648) 59 (-111) 549 964 (-14) (-130) (-182) (-1088) 404 (by decide)
    have ha3:=hasPow10_evalDeg4UV 0 0 0 25 (-335) 20 97 435 557 (-14) (-144) (-316) (-574) 228 (by decide)
    have ha4:=hasPow10_evalDeg4UV 0 0 0 0 729 (-45) (-359) (-1037) (-1178) 42 411 768 1342 (-631) (by decide)
    exact ((((ha0.loScale hX2).loAdd (ha1.loScale hX)).loAdd (ha2.mono (by decide:46<= 50))).loAdd
      ((ha3.loScale hXY).loAdd (ha4.loScale hY0))).mono (by decide)
  have hev0:=prem4_eval_zero_of_kronecker (t3SymmYRelPoly pOps pCtx) (t3SymmYRelPoly zOps)
    (fun k=>by rw[mapList_t3SymmYRelPoly (ringOpsHom_evalZ k) pCtx];simpa using congrArg (t3SymmYRelPoly zOps) (Q3.mapCtx_mkCtx (ringOpsHom_evalZ k) Polynomial.X))
    52 92 9 hpow (by decide) (by decide) (by decide) hQ hC (t3SymmYRelPoly (ringOps R) (Q3.mkCtx (ringOps R) y))
    (by rw[mapList_t3SymmYRelPoly (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) pCtx]
        simpa using congrArg (t3SymmYRelPoly (ringOps R)) (Q3.mapCtx_mkCtx (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) Polynomial.X))
  have hsym:ZPoly.evalLo x z' (t3SymmYRelPoly (ringOps R) (Q3.mkCtx (ringOps R) y)) =
      (t3A3 x y 1+t3A4 x y 1*z')^4*t3YRelHom 1 y' z' x y 1:=by
    dsimp only[t3SymmYRelPoly];rw[ZPoly.evalLo_add,ZPoly.evalLo_add,ZPoly.evalLo_add,ZPoly.evalLo_add,ZPoly.evalLo_scale hQ,ZPoly.evalLo_scale hQ,ZPoly.evalLo_scale hQ,ZPoly.evalLo_scale hQ,evalLo_evalDeg4UV hQ hY,evalLo_evalDeg4UV hQ hY,evalLo_evalDeg4UV hQ hY,evalLo_evalDeg4UV hQ hY,evalLo_evalDeg4UV hQ hY];have h1:Q3.eval ⟨(ringOps R).zero,(ringOps R).one,(ringOps R).zero⟩ x=x:=by simp[Q3.eval,ringOps]
    have h2:Q3.eval ⟨(ringOps R).zero,(ringOps R).zero,(ringOps R).one⟩ x=x^2:=by simp[Q3.eval,ringOps]
    have h3:Q3.eval ⟨(Q3.mkCtx (ringOps R) y).y,(ringOps R).zero,(ringOps R).zero⟩ x=y:=by simp[Q3.eval,Q3.mkCtx,ringOps]
    have h4:Q3.eval ⟨(ringOps R).zero,(Q3.mkCtx (ringOps R) y).y,(ringOps R).zero⟩ x=y*x:=by simp[Q3.eval,Q3.mkCtx,ringOps]
    have ha0:(0:R)+0*y'+0*y'^2+13*y'*z'+71*z'^2+-13*y'^3+-65*y'^2*z'+-20*y'*z'^2+-271*z'^3+7*y'^4+58*y'^3*z'+46*y'^2*z'^2+265*y'*z'^3+-70*z'^4=t3A0 1 y' z':=by simp only[t3A0];ring
    have ha1:(0:R)+0*y'+0*y'^2+-111*y'*z'+77*z'^2+21*y'^3+252*y'^2*z'+-200*y'*z'^2+232*z'^3+-21*y'^4+-153*y'^3*z'+60*y'^2*z'^2+-271*y'*z'^3+51*z'^4=t3A1 1 y' z':=by simp only[t3A1];ring
    have ha2:(0:R)+0*y'+-45*y'^2+263*y'*z'+-648*z'^2+59*y'^3+-111*y'^2*z'+549*y'*z'^2+964*z'^3+-14*y'^4+-130*y'^3*z'+-182*y'^2*z'^2+-1088*y'*z'^3+404*z'^4=t3A2 1 y' z':=by simp only[t3A2];ring
    have ha3:(0:R)+0*y'+0*y'^2+25*y'*z'+-335*z'^2+20*y'^3+97*y'^2*z'+435*y'*z'^2+557*z'^3+-14*y'^4+-144*y'^3*z'+-316*y'^2*z'^2+-574*y'*z'^3+228*z'^4=t3A3 1 y' z':=by simp only[t3A3];ring
    have ha4:(0:R)+0*y'+0*y'^2+0*y'*z'+729*z'^2+-45*y'^3+-359*y'^2*z'+-1037*y'*z'^2+-1178*z'^3+42*y'^4+411*y'^3*z'+768*y'^2*z'^2+1342*y'*z'^3+-631*z'^4=t3A4 1 y' z':=by simp only[t3A4];ring
    rw[h1,h2,h3,h4];simp only[Int.cast_zero,Int.cast_neg,Int.cast_ofNat];rw[ha0,ha1,ha2,ha3,ha4];simp only[t3YRelHom];ring
  rw[hsym] at hev0;simpa[mul_assoc] using hev0
noncomputable def listToPolyZ {p:ℕ}:List (ZMod p)->Polynomial (ZMod p)
  | []=>0
  | c :: cs=>Polynomial.C c+Polynomial.X*listToPolyZ cs
private abbrev LZ (p:ℕ):=List (ZMod p)
private noncomputable abbrev lP {p:ℕ} (a:LZ p):Polynomial (ZMod p):=listToPolyZ a
private def zTrim {p:ℕ}:LZ p->LZ p
  | []=>[]
  | a :: as=>match zTrim as with | []=>if a=0 then [] else [a] | bs=>a :: bs
private def zAdd {p:ℕ}:LZ p->LZ p->LZ p
  | [],b=>b | a,[]=>a | a :: as,b :: bs=>(a+b) :: zAdd as bs
private def zSub {p:ℕ}:LZ p->LZ p->LZ p
  | [],b=>b.map (-·) | a,[]=>a | a :: as,b :: bs=>(a-b) :: zSub as bs
private def zScale {p:ℕ} (c:ZMod p) (a:LZ p):LZ p:=a.map (c*·)
private def zMul {p:ℕ}:LZ p->LZ p->LZ p
  | [],_=>[] | a :: as,b=>zAdd (zScale a b) (0 :: zMul as b)
private def zShift {p:ℕ}:ℕ->LZ p->LZ p
  | 0,a=>a | n+1,a=>0 :: zShift n a
private def zModAux {p:ℕ} (f:LZ p):ℕ->LZ p->LZ p
  | 0,a=>a
  | k+1,a =>
    let a':=zTrim a
    if h:a'.length< f.length\/f.length=0 then a'
    else
      let lc:=a'.getLast (by intro h0;rw[h0] at h;simp at h)
      zModAux f k (zTrim (zSub a' (zShift (a'.length-f.length) (zScale lc f))))
private def zMod {p:ℕ} (f a:LZ p):LZ p:=zModAux f (a.length+1) (zTrim a)
private def zPowAux {p:ℕ} (f:LZ p):ℕ->ℕ->LZ p->LZ p->LZ p
  | 0,_,_,acc=>acc
  | fuel+1,e,base,acc =>
    if e=0 then acc
    else zPowAux f fuel (e/2) (zMod f (zMul base base)) (if e % 2=1 then zMod f (zMul acc base) else acc)
private def zPowPolyMod {p:ℕ} (f:LZ p) (e:ℕ) (base:LZ p):LZ p :=
  zPowAux f (Nat.log2 e+2) e (zMod f base) [1]
private def zFrobIter {p:ℕ} (f:LZ p):ℕ->LZ p
  | 0=>zMod f [0,1]
  | k+1=>zPowPolyMod f p (zFrobIter f k)
private def zCheckFrob {p:ℕ} (f:LZ p) (cur:LZ p) :
    List (LZ p × LZ p)->Bool
  | []=>true
  | (u,v) :: rest =>
    let nxt:=zPowPolyMod f p cur
    (zTrim (zAdd (zMul u f) (zMul v (zSub nxt [0,1]))) == [1]) && zCheckFrob f nxt rest
private lemma p_trim {p:ℕ} (a:LZ p):lP (zTrim a)=lP a:=by
  induction a with
  | nil=>rfl
  | cons x xs ih =>
    simp only[zTrim]
    cases h:zTrim xs with
    | nil=>rw[h] at ih;by_cases hx:x=0 <;> simp[hx,lP,listToPolyZ,←ih]
    | cons b bs =>
      rw[h] at ih;change Polynomial.C x+Polynomial.X*lP (b :: bs)=Polynomial.C x+Polynomial.X*lP xs;rw[ih]
private lemma p_add {p:ℕ} (a b:LZ p):lP (zAdd a b)=lP a+lP b:=by
  induction a generalizing b with
  | nil=>simp[zAdd,lP,listToPolyZ,listToPolyZ]
  | cons x xs ih=>cases b with | nil=>simp[zAdd,lP,listToPolyZ] | cons y ys=>simp[zAdd,lP,listToPolyZ,ih];ring
private lemma p_sub {p:ℕ} (a b:LZ p):lP (zSub a b)=lP a-lP b:=by
  induction a generalizing b with
  | nil=>induction b with | nil=>simp[zSub,lP,listToPolyZ] | cons y ys ihb=>simp only[zSub,List.map_cons,lP,listToPolyZ,map_neg,zero_sub] at ihb ⊢;rw[ihb];ring
  | cons x xs ih=>cases b with | nil=>simp[zSub,lP,listToPolyZ] | cons y ys=>simp[zSub,lP,listToPolyZ,ih];ring
private lemma p_scale {p:ℕ} (c:ZMod p) (a:LZ p):lP (zScale c a)=Polynomial.C c*lP a:=by
  induction a with | nil=>simp[zScale,lP,listToPolyZ] | cons x xs ih=>simp only[zScale,List.map_cons,lP,listToPolyZ,map_mul];rw[←zScale];change _+_*lP (zScale c xs)=_;rw[ih];simp only[lP];ring
private lemma p_mul {p:ℕ} (a b:LZ p):lP (zMul a b)=lP a*lP b:=by
  induction a with | nil=>simp[zMul,lP,listToPolyZ] | cons x xs ih=>simp[zMul,lP,listToPolyZ,p_add,p_scale,ih];ring
private lemma p_shift {p:ℕ} (n:ℕ) (a:LZ p):lP (zShift n a)=Polynomial.X^n*lP a:=by
  induction n with | zero=>simp[zShift] | succ k ih=>simp[zShift,lP,listToPolyZ,ih,pow_succ];ring
private lemma p_modAux_dvd {p:ℕ} (f:LZ p) (k:ℕ) (a:LZ p) :
    lP f ∣ lP (zModAux f k a)-lP a:=by
  induction k generalizing a with
  | zero=>simp[zModAux]
  | succ n ih =>
    dsimp only[zModAux];split_ifs with h
    · rw[p_trim,sub_self];exact dvd_zero _
    · set a':=zTrim a;set lc:=a'.getLast _
      have h1:=ih (zTrim (zSub a' (zShift (a'.length-f.length) (zScale lc f))));rw[p_trim,p_sub,p_shift,p_scale,p_trim] at h1
      rw[show lP (zModAux f n (zTrim (zSub a' (zShift (a'.length-f.length) (zScale lc f)))))-lP a =
          (lP (zModAux f n (zTrim (zSub a' (zShift (a'.length-f.length) (zScale lc f)))))-(lP a-Polynomial.X^(a'.length-f.length)*(Polynomial.C lc*lP f)))-Polynomial.X^(a'.length-f.length)*(Polynomial.C lc*lP f) by ring]
      exact dvd_sub h1 (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
private lemma p_mod_dvd {p:ℕ} (f a:LZ p) :
    lP f ∣ lP (zMod f a)-lP a:=by
  have h:=p_modAux_dvd f (a.length+1) (zTrim a);rwa[p_trim] at h
private lemma p_powAux_dvd {p:ℕ} (f:LZ p) (fuel e:ℕ)
    (he:e< 2^fuel) (base acc:LZ p) (hP:Polynomial (ZMod p))
    (hb:lP f ∣ lP base-hP) :
    lP f ∣ lP (zPowAux f fuel e base acc)-lP acc*hP^e:=by
  induction fuel generalizing e base acc hP with
  | zero =>
    have he0:e=0:=by simp at he;omega
    subst he0;simp[zPowAux]
  | succ k ih =>
    dsimp only[zPowAux];split_ifs with he0 hodd
    · subst he0;simp
    · have hdiv:e/2< 2^k:=by rw[pow_succ'] at he;omega
      have hb2:lP f ∣ lP (zMod f (zMul base base))-hP^2:=by
        have hm:=p_mod_dvd f (zMul base base);rw[p_mul] at hm
        rw[show lP (zMod f (zMul base base))-hP^2 =
            (lP (zMod f (zMul base base))-lP base*lP base)+(lP base-hP)*(lP base+hP) by ring]
        exact dvd_add hm (dvd_mul_of_dvd_left hb _)
      have hrec:=ih (e/2) hdiv (zMod f (zMul base base)) (zMod f (zMul acc base)) (hP^2) hb2
      have hstep:lP f ∣ lP (zMod f (zMul acc base))-lP acc*hP:=by
        have hm:=p_mod_dvd f (zMul acc base);rw[p_mul] at hm
        rw[show lP (zMod f (zMul acc base))-lP acc*hP =
            (lP (zMod f (zMul acc base))-lP acc*lP base)+lP acc*(lP base-hP) by ring]
        exact dvd_add hm (dvd_mul_of_dvd_right hb _)
      have hpow:(hP^2)^(e/2)*hP=hP^e:=by rw[←pow_mul,←pow_succ];congr 1;omega
      rw[show lP (zPowAux f k (e/2) (zMod f (zMul base base)) (zMod f (zMul acc base)))-lP acc*hP^e =
          (lP (zPowAux f k (e/2) (zMod f (zMul base base)) (zMod f (zMul acc base)))-lP (zMod f (zMul acc base))*(hP^2)^(e/2))+(lP (zMod f (zMul acc base))-lP acc*hP)*(hP^2)^(e/2) by rw[←hpow];ring]
      exact dvd_add hrec (dvd_mul_of_dvd_left hstep _)
    · have hdiv:e/2< 2^k:=by rw[pow_succ'] at he;omega
      have hb2:lP f ∣ lP (zMod f (zMul base base))-hP^2:=by
        have hm:=p_mod_dvd f (zMul base base);rw[p_mul] at hm
        rw[show lP (zMod f (zMul base base))-hP^2 =
            (lP (zMod f (zMul base base))-lP base*lP base)+(lP base-hP)*(lP base+hP) by ring]
        exact dvd_add hm (dvd_mul_of_dvd_left hb _)
      have hrec:=ih (e/2) hdiv (zMod f (zMul base base)) acc (hP^2) hb2;have hpow:(hP^2)^(e/2)=hP^e:=by rw[←pow_mul];congr 1;omega
      rwa[hpow] at hrec
private lemma p_frobIter_dvd {p:ℕ} (hp:0< p) (f:LZ p) (d:ℕ) :
    lP f ∣ lP (zFrobIter f d)-Polynomial.X^(p^d):=by
  induction d with
  | zero=>simpa[zFrobIter,lP,listToPolyZ,listToPolyZ] using p_mod_dvd f [0,1]
  | succ k ih =>
    have he:p< 2^(Nat.log2 p+2) :=
      lt_of_lt_of_le ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)) (Nat.pow_le_pow_right (by decide) (by omega))
    have hbm:lP f ∣ lP (zMod f (zFrobIter f k))-Polynomial.X^(p^k):=by
      rw[show lP (zMod f (zFrobIter f k))-Polynomial.X^(p^k) =
          (lP (zMod f (zFrobIter f k))-lP (zFrobIter f k))+(lP (zFrobIter f k)-Polynomial.X^(p^k)) by ring]
      exact dvd_add (p_mod_dvd f _) ih
    have hpow:=p_powAux_dvd f (Nat.log2 p+2) p he (zMod f (zFrobIter f k)) [1] (Polynomial.X^(p^k)) hbm;rw[←pow_mul,←pow_succ] at hpow;simpa[zFrobIter,zPowPolyMod,lP,listToPolyZ,listToPolyZ] using hpow
private lemma zCheckFrob_spec {p:ℕ} (f:LZ p) :
    ∀ (certs:List (LZ p × LZ p)) (k:ℕ),zCheckFrob f (zFrobIter f k) certs=true->∀ j:ℕ,j< certs.length->∃ u v,lP u*lP f+lP v*(lP (zFrobIter f (k+j+1))-Polynomial.X)=1
  | [],_,_,j,hj=>by simp at hj
  | (u,v) :: rest,k,hchk,j,hj=>by
    simp only[zCheckFrob,Bool.and_eq_true] at hchk
    cases j with
    | zero =>
      refine ⟨u,v,?_⟩
      have h1:lP (zAdd (zMul u f) (zMul v (zSub (zFrobIter f (k+1)) [0,1])))=1:=by
        rw[←p_trim];dsimp only[zFrobIter];rw[eq_of_beq hchk.1];simp[lP,listToPolyZ]
      rw[p_add,p_mul,p_mul,p_sub] at h1;simpa[lP,listToPolyZ] using h1
    | succ m =>
      rw[show k+(m+1)+1=(k+1)+m+1 by omega]
      exact zCheckFrob_spec f rest (k+1) hchk.2 m (by simpa using hj)
private lemma p_deg_and_monic {p:ℕ} [Fact p.Prime] (f:LZ p) (hf:1<= f.length)
    (hlast:f.getLast (by intro h0;rw[h0] at hf;simp at hf)=1) :
    (lP f).natDegree=f.length-1/\(lP f).Monic:=by
  induction f with
  | nil=>simp at hf
  | cons a as ih =>
    cases as with
    | nil=>simp only[List.getLast_singleton] at hlast;subst hlast;simp[lP,listToPolyZ]
    | cons b bs =>
      obtain ⟨hdeg,hmon⟩:=ih (by simp) (by simpa using hlast)
      have hX:(Polynomial.X*lP (b :: bs)).natDegree=(b :: bs).length:=by
        rw[Polynomial.natDegree_X_mul hmon.ne_zero,hdeg];simp
      have hdeg_all:(lP (a :: b :: bs)).natDegree=(b :: bs).length:=by
        change (Polynomial.C a+Polynomial.X*lP (b :: bs)).natDegree=_;rw[Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw[Polynomial.natDegree_C,hX];simp),hX]
      refine ⟨by simpa using hdeg_all,?_⟩
      change (Polynomial.C a+Polynomial.X*lP (b :: bs)).coeff (lP (a :: b :: bs)).natDegree=1;rw[hdeg_all,Polynomial.coeff_add,Polynomial.coeff_C,ite_eq_right_iff.mpr (by simp),zero_add,show (b :: bs).length=(b :: bs).length-1+1 by simp,Polynomial.coeff_X_mul,←hdeg]
      exact hmon.leadingCoeff
lemma zmod_irreducible_of_frobenius_bezout {p:ℕ} [Fact p.Prime] (f:List (ZMod p))
    (hf_len:3<= f.length) (hlast:f.getLast (by intro h0;rw[h0] at hf_len;simp at hf_len)=1)
    (certs:List (List (ZMod p) × List (ZMod p)))
    (hlen:(f.length-1)/2<= certs.length)
    (hchk:zCheckFrob f (zMod f [0,1]) certs=true) :
    Irreducible (listToPolyZ f):=by
  obtain ⟨hdeg_f,hmon_f⟩:=p_deg_and_monic f (by omega) hlast
  dsimp only[lP] at hdeg_f hmon_f;have hf_ne:listToPolyZ f≠0:=hmon_f.ne_zero
  have hno_fac:∀ q:Polynomial (ZMod p),Irreducible q->q ∣ listToPolyZ f->(f.length-1)/2< q.natDegree:=fun q hq hqf=>by
    by_contra hle;push Not at hle
    have hqpos:0< q.natDegree:=hq.natDegree_pos;obtain ⟨u,v,h1⟩:=zCheckFrob_spec f certs 0 hchk (q.natDegree-1) (by omega)
    rw[show 0+(q.natDegree-1)+1=q.natDegree by omega] at h1
    have hq_frob:q ∣ Polynomial.X^(p^q.natDegree)-Polynomial.X:=by
      have:Fact (Irreducible q):=⟨hq⟩;let K:=AdjoinRoot q;let hpb:=AdjoinRoot.powerBasis hq.ne_zero
      have hfin:Module.finrank (ZMod p) K=q.natDegree:=by
        rw[hpb.finrank,AdjoinRoot.powerBasis_dim]
      have:FiniteDimensional (ZMod p) K:=hpb.finite;have:Finite K:=Module.finite_of_finite (ZMod p);let _:Fintype K:=Fintype.ofFinite K
      have hcard:Fintype.card K=p^q.natDegree:=by
        have hc:=Module.card_eq_pow_finrank (K:=ZMod p) (V:=K);rwa[ZMod.card p,hfin] at hc
      have hmin:minpoly (ZMod p) (AdjoinRoot.root q) ∣ Polynomial.X^(p^q.natDegree)-Polynomial.X :=
        minpoly.dvd (ZMod p) (AdjoinRoot.root q) (by
          simp only[map_sub,map_pow,Polynomial.aeval_X];rw[←hcard,FiniteField.pow_card,sub_self])
      exact dvd_trans (AdjoinRoot.mk_eq_zero.mp (by rw[←AdjoinRoot.aeval_eq];exact minpoly.aeval (ZMod p) (AdjoinRoot.root q))) hmin
    have hpow_dvd:=p_frobIter_dvd (Fact.out:p.Prime).pos f q.natDegree
    have hq_rem:q ∣ listToPolyZ (zFrobIter f q.natDegree)-Polynomial.X:=by
      rw[show listToPolyZ (zFrobIter f q.natDegree)-Polynomial.X =
          (listToPolyZ (zFrobIter f q.natDegree)-Polynomial.X^(p^q.natDegree))+(Polynomial.X^(p^q.natDegree)-Polynomial.X) by ring]
      exact dvd_add (dvd_trans hqf hpow_dvd) hq_frob
    exact hq.not_isUnit (isUnit_of_dvd_one (h1▸dvd_add (dvd_mul_of_dvd_right hqf _) (dvd_mul_of_dvd_right hq_rem _)))
  rw[irreducible_iff];refine ⟨fun hu=>by have:=Polynomial.natDegree_eq_zero_of_isUnit hu;omega,fun a b hab=>?_⟩
  have ha0:a≠0:=fun h0=>hf_ne (by rw[hab,h0,zero_mul])
  have hb0:b≠0:=fun h0=>hf_ne (by rw[hab,h0,mul_zero])
  have hdeg_sum:a.natDegree+b.natDegree=f.length-1:=by rw[←hdeg_f,hab,Polynomial.natDegree_mul ha0 hb0]
  by_contra hnot;push Not at hnot
  obtain ⟨qa,hqa_ir,hqa_dvd⟩:=WfDvdMonoid.exists_irreducible_factor hnot.1 ha0;obtain ⟨qb,hqb_ir,hqb_dvd⟩:=WfDvdMonoid.exists_irreducible_factor hnot.2 hb0;have:=Polynomial.natDegree_le_of_dvd hqa_dvd ha0;have:=Polynomial.natDegree_le_of_dvd hqb_dvd hb0;have:=hno_fac qa hqa_ir (dvd_trans hqa_dvd (hab▸dvd_mul_right a b));have:=hno_fac qb hqb_ir (dvd_trans hqb_dvd (hab▸dvd_mul_left b a));omega
lemma rat_irreducible_of_mod_p {p:ℕ} [Fact p.Prime] (P:Polynomial ℤ)
    (hprim:P.IsPrimitive) (hlc:(P.leadingCoeff:ZMod p)≠0)
    (hirr:Irreducible (P.map (Int.castRingHom (ZMod p)))) :
    Irreducible (P.map (Int.castRingHom ℚ)):=by
  have hdeg_map:∀ g:Polynomial ℤ,(g.leadingCoeff:ZMod p)≠0->(g.map (Int.castRingHom (ZMod p))).natDegree=g.natDegree:=fun g hg =>
    le_antisymm Polynomial.natDegree_map_le
      (Polynomial.le_natDegree_of_ne_zero (by rw[Polynomial.coeff_map];exact hg))
  have hunit:∀ {a b:Polynomial ℤ},P=a*b->IsUnit (a.map (Int.castRingHom (ZMod p)))->IsUnit a:=fun {a b} hab hua=>by
    have hm:(a.leadingCoeff:ZMod p)*(b.leadingCoeff:ZMod p)≠0:=by
      rw[←Int.cast_mul,←Polynomial.leadingCoeff_mul,←hab];exact hlc
    have ha_d0:a.natDegree=0:=by
      rw[←hdeg_map a (left_ne_zero_of_mul hm)];exact Polynomial.natDegree_eq_zero_of_isUnit hua
    set c0:=a.coeff 0;have haC:a=Polynomial.C c0:=Polynomial.eq_C_of_natDegree_eq_zero ha_d0
    have hd:c0 ∣ P.content:=by
      rw[hab,haC,Polynomial.content_C_mul];exact (associated_normalize c0).dvd.trans (dvd_mul_right _ _)
    rw[haC];exact (isUnit_of_dvd_one (hprim.content_eq_one▸hd)).map Polynomial.C
  have hirrZ:Irreducible P:=by
    have hP_pos:0< P.natDegree:=by rw[←hdeg_map P hlc];exact hirr.natDegree_pos
    rw[irreducible_iff];refine ⟨fun hu=>by have:=Polynomial.natDegree_eq_zero_of_isUnit hu;omega,fun a b hab=>?_⟩
    rcases hirr.isUnit_or_isUnit (by rw[hab,Polynomial.map_mul]) with hua | hub
    · exact Or.inl (hunit hab hua)
    · exact Or.inr (hunit (hab.trans (mul_comm a b)) hub)
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp hirrZ
def q4_17L:List (ZMod 17):=[7,15,14,10,1]
def h3_41L:List (ZMod 41):=[33,30,11,1]
def g4_41L:List (ZMod 41):=[18,11,23,20,1]
def h12_41L:List (ZMod 41):=[28,40,39,7,7,31,16,31,11,19,18,17,1]
private instance factPrime17_t3:Fact (Nat.Prime 17):=⟨by decide⟩
private instance factPrime41_t3:Fact (Nat.Prime 41):=⟨by decide⟩
lemma q4_17_irred:Irreducible (listToPolyZ q4_17L) :=
  zmod_irreducible_of_frobenius_bezout q4_17L (by decide) (by decide)
    [([5,12,4],[0,12,1,4]),([16,3,16],[5,16,5,13])] (by decide) (by decide +kernel)
lemma h3_41_irred:Irreducible (listToPolyZ h3_41L) :=
  zmod_irreducible_of_frobenius_bezout h3_41L (by decide) (by decide)
    [([32,19],[21,11,11])] (by decide) (by decide +kernel)
lemma g4_41_irred:Irreducible (listToPolyZ g4_41L) :=
  zmod_irreducible_of_frobenius_bezout g4_41L (by decide) (by decide)
    [([0,8,18],[27,39,29,4]),([16,8,13],[0,20,31,22])] (by decide) (by decide +kernel)
lemma h12_41_irred:Irreducible (listToPolyZ h12_41L) :=
  zmod_irreducible_of_frobenius_bezout h12_41L (by decide) (by decide)
    [([18,30,31,6,33,27,33,22,10,1,7],[22,13,24,18,10,38,3,10,39,8,33,30]),([0,30,14,39,26,32,25,31,28,24,35],[2,33,2,28,10,26,0,13,23,4,21,10]),([31,28,30,39,16,24,3,17,32,0,18],[34,36,25,10,16,9,16,22,1,35,32,6]),([15,35,32,20,30,30,2,31,32,3,34],[39,19,12,30,8,4,34,33,38,15,19,2]),([1,7,15,5,16,33,13,27,12,9,15],[13,33,28,39,22,28,10,37,4,38,36,30]),
     ([29,1,16,17,29,33,25,17,4,13,28],[35,10,15,28,29,18,27,40,40,37,39,33])]
    (by decide) (by decide +kernel)
section DVRVal
variable (R : Type*) {K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
structure PrimPt (P:QfPoint K) where
  x:R
  y:R
  z:R
  hQ:qfPoly x y z=0
  hprim:IsUnit x\/IsUnit y\/IsUnit z
  hmk:P=mkPt (algebraMap R K x) (algebraMap R K y) (algebraMap R K z)
    (by rcases hprim with h | h | h
        · exact Or.inl fun h0=>h.ne_zero (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
        · exact Or.inr (Or.inl fun h0=>h.ne_zero (IsFractionRing.injective R K (h0.trans (map_zero _).symm)))
        · exact Or.inr (Or.inr fun h0=>h.ne_zero (IsFractionRing.injective R K (h0.trans (map_zero _).symm))))
    (by simpa[qfPoly,map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg (algebraMap R K) hQ)
lemma PrimPt.hneK {P:QfPoint K} (p:PrimPt R P) :
    algebraMap R K p.x≠0\/algebraMap R K p.y≠0\/algebraMap R K p.z≠0:=by
  have hi:∀ a:R,IsUnit a->algebraMap R K a≠0:=fun a ha h0 =>
    ha.ne_zero (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  rcases p.hprim with h | h | h
  · exact Or.inl (hi _ h)
  · exact Or.inr (Or.inl (hi _ h))
  · exact Or.inr (Or.inr (hi _ h))
lemma PrimPt.hred {P:QfPoint K} (p:PrimPt R P) :
    IsLocalRing.residue R p.x≠0\/IsLocalRing.residue R p.y≠0\/IsLocalRing.residue R p.z≠0:=by
  have hu:∀ a:R,IsUnit a->IsLocalRing.residue R a≠0:=fun a ha h0 =>
    (IsLocalRing.mem_maximalIdeal a).mp (Ideal.Quotient.eq_zero_iff_mem.mp h0) ha
  rcases p.hprim with h | h | h
  · exact Or.inl (hu _ h)
  · exact Or.inr (Or.inl (hu _ h))
  · exact Or.inr (Or.inr (hu _ h))
lemma exists_primPt (P:QfPoint K):Nonempty (PrimPt R P):=by
  obtain ⟨x,y,z,hQ,hred,hmk⟩:=Stage2.exists_primitive_pt (R:=R) (IsLocalRing.residue R) P
  have hu:∀ a:R,IsLocalRing.residue R a≠0->IsUnit a:=fun a ha=>by
    by_contra hnu;exact ha (Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal a).mpr hnu))
  have hprim:IsUnit x\/IsUnit y\/IsUnit z:=by
    rcases hred with h | h | h
    · exact Or.inl (hu _ h)
    · exact Or.inr (Or.inl (hu _ h))
    · exact Or.inr (Or.inr (hu _ h))
  exact ⟨⟨x,y,z,hQ,hprim,hmk⟩⟩
lemma PrimPt.exists_unit_scale {P:QfPoint K} (p1 p2:PrimPt R P) :
    ∃ u:Rˣ,p1.x=u.1*p2.x/\p1.y=u.1*p2.y/\p1.z=u.1*p2.z:=by
  rcases mkPt_eq_iff.mp (p1.hmk.symm.trans p2.hmk) with ⟨c,hc,hx,hy,hz⟩
  have hinj:∀ {a:R},a≠0->algebraMap R K a≠0:=fun ha h0=>ha (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  have hle:∀ {a b:R},algebraMap R K a=c*algebraMap R K b->IsUnit a->valK R c<= 0:=fun {a b} heq ha=>by
    have h0:=(valK_algebraMap_eq_zero_iff_isUnit R (K:=K) ha.ne_zero).mpr ha;have hb:b≠0:=fun h=>ha.ne_zero (IsFractionRing.injective R K (by rw[heq,h,map_zero,mul_zero]))
    rw[heq,valK_mul R hc (hinj hb)] at h0;linarith [valK_algebraMap_nonneg R (K:=K) b]
  have hge:∀ {a b:R},algebraMap R K a=c*algebraMap R K b->IsUnit b->0<= valK R c:=fun {a b} heq hb=>by
    have h0:=(valK_algebraMap_eq_zero_iff_isUnit R (K:=K) hb.ne_zero).mpr hb;have hnn:=valK_algebraMap_nonneg R (K:=K) a;rw[heq,valK_mul R hc (hinj hb.ne_zero),h0,add_zero] at hnn;exact hnn
  have hval:valK R c=0:=le_antisymm
    (by rcases p1.hprim with h | h | h;exact hle hx h;exact hle hy h;exact hle hz h)
    (by rcases p2.hprim with h | h | h;exact hge hx h;exact hge hy h;exact hge hz h)
  obtain ⟨u,hu⟩:=exists_mem_R_of_valK_nonneg R (K:=K) hc (by omega)
  have hu_ne:u≠0:=fun h0=>hc (by rw[←hu,h0,map_zero])
  obtain ⟨v,hv⟩:=(valK_algebraMap_eq_zero_iff_isUnit R (K:=K) hu_ne).mp (by rw[hu,hval])
  refine ⟨v,IsFractionRing.injective R K (by rw[map_mul,hv,hu];exact hx),IsFractionRing.injective R K (by rw[map_mul,hv,hu];exact hy),IsFractionRing.injective R K (by rw[map_mul,hv,hu];exact hz)⟩
noncomputable def minVal3 (a b c:R):ℤ :=
  if a≠0 then
    if b≠0 then if c≠0 then min (valR R a:ℤ) (min (valR R b:ℤ) (valR R c:ℤ))
      else min (valR R a:ℤ) (valR R b:ℤ)
    else if c≠0 then min (valR R a:ℤ) (valR R c:ℤ) else (valR R a:ℤ)
  else if b≠0 then if c≠0 then min (valR R b:ℤ) (valR R c:ℤ) else (valR R b:ℤ)
  else (valR R c:ℤ)
lemma minVal3_nonneg (a b c:R):0<= minVal3 R a b c:=by
  unfold minVal3;split_ifs <;> positivity
lemma minVal3_le {a b c:R} :
    (a≠0->minVal3 R a b c<= (valR R a:ℤ))/\(b≠0->minVal3 R a b c<= (valR R b:ℤ))/\(c≠0->minVal3 R a b c<= (valR R c:ℤ)):=by
  refine ⟨fun ha=>?_,fun hb=>?_,fun hc=>?_⟩ <;>
    (unfold minVal3;split_ifs <;> first | exact le_rfl | exact min_le_left _ _ | exact min_le_right _ _ |
      exact le_trans (min_le_right _ _) (min_le_left _ _) | exact le_trans (min_le_right _ _) (min_le_right _ _))
lemma minVal3_ge {a b c:R} (hne:a≠0\/b≠0\/c≠0) {n:ℤ}
    (ha:a≠0->n<= (valR R a:ℤ)) (hb:b≠0->n<= (valR R b:ℤ)) (hc:c≠0->n<= (valR R c:ℤ)) :
    n<= minVal3 R a b c:=by
  unfold minVal3;split_ifs
  · exact le_min (ha ‹_›) (le_min (hb ‹_›) (hc ‹_›))
  · exact le_min (ha ‹_›) (hb ‹_›)
  · exact le_min (ha ‹_›) (hc ‹_›)
  · exact ha ‹_›
  · exact le_min (hb ‹_›) (hc ‹_›)
  · exact hb ‹_›
  · exact hc (by rcases hne with h | h | h <;> tauto)
lemma minVal3_unit_mul (u:Rˣ) (a b c:R):minVal3 R (u.1*a) (u.1*b) (u.1*c)=minVal3 R a b c:=by
  have hu0:u.1≠0:=u.ne_zero;have huv:valR R u.1=0:=(valR_eq_zero_iff_isUnit R hu0).mpr u.isUnit;have hm:∀ x:R,(u.1*x≠0↔x≠0):=fun x=>by simp[mul_eq_zero,hu0]
  have hv:∀ {x:R},x≠0->valR R (u.1*x)=valR R x:=fun {x} hx=>by rw[valR_mul R hu0 hx,huv,zero_add]
  unfold minVal3
  by_cases ha:a=0 <;> by_cases hb:b=0 <;> by_cases hc:c=0 <;>
    simp[hm,ha,hb,hc,hv]
lemma minVal3_neg (a b c:R):minVal3 R (-a) (-b) (-c)=minVal3 R a b c:=by
  simpa using minVal3_unit_mul R (-1:Rˣ) a b c
lemma minVal3_eq_zero_iff {a b c:R} (hne:a≠0\/b≠0\/c≠0) :
    minVal3 R a b c=0↔IsUnit a\/IsUnit b\/IsUnit c:=by
  constructor
  · intro h0;by_contra hnu;push Not at hnu
    have h1:∀ {y:R},y≠0->¬IsUnit y->(1:ℤ)<= (valR R y:ℤ):=fun {y} hy hny=>by
      have:valR R y≠0:=mt (valR_eq_zero_iff_isUnit R hy).mp hny;omega
    have hge:=minVal3_ge R hne (fun ha=>h1 ha hnu.1) (fun hb=>h1 hb hnu.2.1) (fun hc=>h1 hc hnu.2.2);omega
  · intro hu;refine le_antisymm ?_ (minVal3_nonneg R a b c)
    rcases hu with h | h | h
    · exact le_trans ((minVal3_le R).1 h.ne_zero) (by rw[(valR_eq_zero_iff_isUnit R h.ne_zero).mpr h];simp)
    · exact le_trans ((minVal3_le R).2.1 h.ne_zero) (by rw[(valR_eq_zero_iff_isUnit R h.ne_zero).mpr h];simp)
    · exact le_trans ((minVal3_le R).2.2 h.ne_zero) (by rw[(valR_eq_zero_iff_isUnit R h.ne_zero).mpr h];simp)
lemma exists_scale_of_cross_zero {F:Type*} [Field F] {x1 y1 z1 x2 y2 z2:F}
    (h1:x1≠0\/y1≠0\/z1≠0) (h2:x2≠0\/y2≠0\/z2≠0)
    (hc1:y1*z2=z1*y2) (hc2:z1*x2=x1*z2) (hc3:x1*y2=y1*x2) :
    ∃ c:F,c≠0/\x1=c*x2/\y1=c*y2/\z1=c*z2:=by
  rcases h2 with hx2 | hy2 | hz2
  · have hx1:x1≠0:=fun h0=>by
      rcases h1 with h | h | h;exact h h0
      · rw[h0,zero_mul] at hc3;exact h ((mul_eq_zero.mp hc3.symm).resolve_right hx2)
      · rw[h0,zero_mul] at hc2;exact h ((mul_eq_zero.mp hc2).resolve_right hx2)
    exact ⟨x1/x2,div_ne_zero hx1 hx2,by field_simp[hx2],by field_simp[hx2];linear_combination -hc3,by field_simp[hx2];linear_combination hc2⟩
  · have hy1:y1≠0:=fun h0=>by
      rcases h1 with h | h | h
      · rw[h0,zero_mul] at hc3;exact h ((mul_eq_zero.mp hc3).resolve_right hy2)
      · exact h h0
      · rw[h0,zero_mul] at hc1;exact h ((mul_eq_zero.mp hc1.symm).resolve_right hy2)
    exact ⟨y1/y2,div_ne_zero hy1 hy2,by field_simp[hy2];linear_combination hc3,by field_simp[hy2],by field_simp[hy2];linear_combination -hc1⟩
  · have hz1:z1≠0:=fun h0=>by
      rcases h1 with h | h | h
      · rw[h0,zero_mul] at hc2;exact h ((mul_eq_zero.mp hc2.symm).resolve_right hz2)
      · rw[h0,zero_mul] at hc1;exact h ((mul_eq_zero.mp hc1).resolve_right hz2)
      · exact h h0
    exact ⟨z1/z2,div_ne_zero hz1 hz2,by field_simp[hz2];linear_combination -hc2,by field_simp[hz2];linear_combination hc1,by field_simp[hz2]⟩
lemma plucker_ne_zero_of_ne {P Q:QfPoint K} (hPQ:P≠Q) (p:PrimPt R P) (q:PrimPt R Q) :
    p.y*q.z-p.z*q.y≠0\/p.z*q.x-p.x*q.z≠0\/p.x*q.y-p.y*q.x≠0:=by
  by_contra h0;push Not at h0;rcases h0 with ⟨h1,h2,h3⟩;apply hPQ
  rw[p.hmk,q.hmk];apply mkPt_eq_iff.mpr
  have hK:∀ {a b c d:R},a*b-c*d=0->algebraMap R K a*algebraMap R K b=algebraMap R K c*algebraMap R K d :=
    fun h=>sub_eq_zero.mp (by rw[←map_mul,←map_mul,←map_sub,h,map_zero])
  exact exists_scale_of_cross_zero p.hneK q.hneK (hK h1) (hK h2) (hK h3)
noncomputable def ptInterS (P Q:QfPoint K):ℤ :=
  if P=Q then 0 else
    let p:=Classical.choice (exists_primPt R P);let q:=Classical.choice (exists_primPt R Q)
    minVal3 R (p.y*q.z-p.z*q.y) (p.z*q.x-p.x*q.z) (p.x*q.y-p.y*q.x)
lemma ptInterS_eq_of_primPt {P Q:QfPoint K} (hPQ:P≠Q) (p:PrimPt R P) (q:PrimPt R Q) :
    ptInterS R P Q=minVal3 R (p.y*q.z-p.z*q.y) (p.z*q.x-p.x*q.z) (p.x*q.y-p.y*q.x):=by
  simp only[ptInterS,hPQ,↓reduceIte];set p0:=Classical.choice (exists_primPt R P);set q0:=Classical.choice (exists_primPt R Q);obtain ⟨u,hux,huy,huz⟩:=p0.exists_unit_scale R p;obtain ⟨v,hvx,hvy,hvz⟩:=q0.exists_unit_scale R q;have h1:p0.y*q0.z-p0.z*q0.y=(u*v).1*(p.y*q.z-p.z*q.y):=by rw[huy,huz,hvy,hvz];simp;ring
  have h2:p0.z*q0.x-p0.x*q0.z=(u*v).1*(p.z*q.x-p.x*q.z):=by rw[huz,hux,hvx,hvz];simp;ring
  have h3:p0.x*q0.y-p0.y*q0.x=(u*v).1*(p.x*q.y-p.y*q.x):=by rw[hux,huy,hvx,hvy];simp;ring
  change minVal3 R (p0.y*q0.z-p0.z*q0.y) (p0.z*q0.x-p0.x*q0.z) (p0.x*q0.y-p0.y*q0.x)=_;rw[h1,h2,h3,minVal3_unit_mul]
lemma ptInterS_nonneg (P Q:QfPoint K):0<= ptInterS R P Q:=by
  unfold ptInterS;split_ifs;exact le_rfl;exact minVal3_nonneg R _ _ _
lemma ptInterS_symm (P Q:QfPoint K):ptInterS R P Q=ptInterS R Q P:=by
  by_cases hPQ:P=Q
  · subst hPQ;rfl
  · obtain ⟨p⟩:=exists_primPt R P;obtain ⟨q⟩:=exists_primPt R Q
    rw[ptInterS_eq_of_primPt R hPQ p q,ptInterS_eq_of_primPt R (Ne.symm hPQ) q p];rw[show q.y*p.z-q.z*p.y=-(p.y*q.z-p.z*q.y) by ring,show q.z*p.x-q.x*p.z=-(p.z*q.x-p.x*q.z) by ring,show q.x*p.y-q.y*p.x=-(p.x*q.y-p.y*q.x) by ring,minVal3_neg]
lemma ptInterS_eq_zero_of_specPt_ne [Fact ((13:K)≠0)] [Fact ((13:IsLocalRing.ResidueField R)≠0)]
    {P Q:QfPoint K}
    (hne:specPt R (IsLocalRing.residue R) P≠specPt R (IsLocalRing.residue R) Q) :
    ptInterS R P Q=0:=by
  have hPQ:P≠Q:=fun h=>hne (congrArg _ h)
  obtain ⟨p⟩:=exists_primPt R P;obtain ⟨q⟩:=exists_primPt R Q;rw[ptInterS_eq_of_primPt R hPQ p q,minVal3_eq_zero_iff R (plucker_ne_zero_of_ne R hPQ p q)];let ψ:=IsLocalRing.residue R
  by_contra hnot;push Not at hnot
  have hres:∀ {a b c d:R},¬IsUnit (a*b-c*d)->ψ a*ψ b=ψ c*ψ d:=fun h =>
    sub_eq_zero.mp (by rw[←map_mul,←map_mul,←map_sub];exact Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr h))
  apply hne;rw[p.hmk,q.hmk,specPt_mkPt_primitive (R:=R) ψ p.hQ p.hred,specPt_mkPt_primitive (R:=R) ψ q.hQ q.hred];exact mkPt_eq_iff.mpr (exists_scale_of_cross_zero p.hred q.hred (hres hnot.1) (hres hnot.2.1) (hres hnot.2.2))
lemma ptInterS_P0_eq {P:QfPoint K} (hP:P≠P0_pt K) (p:PrimPt R P) :
    ptInterS R (P0_pt K) P=minVal3 R 0 (-p.z) p.y:=by
  let p0:PrimPt R (P0_pt K):=⟨1,0,0,by unfold qfPoly;ring,Or.inl isUnit_one,by simp[P0_pt]⟩
  rw[ptInterS_eq_of_primPt R (Ne.symm hP) p0 p];simp[p0]
noncomputable def ptOfPlace (v:Place K):QfPoint K :=
  if h:∃ Q:QfPoint K,ptPlace Q=v then Classical.choose h else P0_pt K
lemma ptOfPlace_ptPlace (Q:QfPoint K):ptOfPlace (K:=K) (ptPlace Q)=Q:=by
  have h:∃ Q':QfPoint K,ptPlace Q'=ptPlace Q:=⟨Q,rfl⟩;simp only[ptOfPlace,h,↓reduceDIte];exact ptPlace_injective K (Classical.choose_spec h)
noncomputable def pairS (P:QfPoint K) (D:Stage2.Div K):ℤ :=
  ∑ v∈D.support,D v*ptInterS R P (ptOfPlace v)
lemma pairS_zero (P:QfPoint K):pairS R P 0=0:=by simp[pairS]
lemma pairS_single (P Q:QfPoint K) (n:ℤ) :
    pairS R P (Finsupp.single (ptPlace Q) n)=n*ptInterS R P Q:=by
  rw[pairS,Finset.sum_subset Finsupp.support_single_subset (fun v _ hv=>by rw[Finsupp.notMem_support_iff.mp hv,zero_mul]),Finset.sum_singleton,Finsupp.single_eq_same,ptOfPlace_ptPlace]
lemma pairS_add (P:QfPoint K) (D1 D2:Stage2.Div K) :
    pairS R P (D1+D2)=pairS R P D1+pairS R P D2:=by
  let S:=D1.support ∪ D2.support
  have hsum:∀ D:Stage2.Div K,D.support⊆S->pairS R P D=∑ v∈S,D v*ptInterS R P (ptOfPlace v):=fun D hD =>
    Finset.sum_subset hD fun v _ hv=>by rw[Finsupp.notMem_support_iff.mp hv,zero_mul]
  rw[hsum (D1+D2) Finsupp.support_add,hsum D1 Finset.subset_union_left,hsum D2 Finset.subset_union_right,←Finset.sum_add_distrib];exact Finset.sum_congr rfl fun v _=>by rw[Finsupp.add_apply,add_mul]
lemma pairS_neg (P:QfPoint K) (D:Stage2.Div K):pairS R P (-D)=-pairS R P D:=by
  have h:=pairS_add R P D (-D);rw[add_neg_cancel,pairS_zero] at h;omega
lemma pairS_sub (P:QfPoint K) (D1 D2:Stage2.Div K) :
    pairS R P (D1-D2)=pairS R P D1-pairS R P D2:=by
  rw[sub_eq_add_neg,pairS_add,pairS_neg];ring
lemma pairS_zsmul (P:QfPoint K) (n:ℤ) (D:Stage2.Div K) :
    pairS R P (n•D)=n*pairS R P D:=by
  by_cases hn:n=0
  · subst hn;simp[pairS_zero]
  · have hsupp:(n•D).support⊆D.support:=Finsupp.support_smul
    rw[pairS,Finset.sum_subset hsupp (fun v _ hv=>by rw[Finsupp.notMem_support_iff.mp hv,zero_mul]),pairS,Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _=>by rw[Finsupp.smul_apply,smul_eq_mul,mul_assoc]
lemma pairS_nonneg (P:QfPoint K) {D:Stage2.Div K} (hD:0<= D):0<= pairS R P D :=
  Finset.sum_nonneg fun v _=>mul_nonneg (hD v) (ptInterS_nonneg R P _)
lemma pairS_mono (P:QfPoint K) {D1 D2:Stage2.Div K} (h:D1<= D2) :
    pairS R P D1<= pairS R P D2:=by
  have:=pairS_nonneg R P (sub_nonneg.mpr h);rw[pairS_sub] at this;omega
lemma pairS_eq_zero_of_disj_specDiv [Fact ((13:K)≠0)] [Fact ((13:IsLocalRing.ResidueField R)≠0)]
    {P:QfPoint K} {D:Stage2.Div K} (hD:0<= D)
    (hsplit:∀ v∈D.support,∃ Q:QfPoint K,ptPlace Q=v)
    (hnot:ptPlace (specPt R (IsLocalRing.residue R) P)∉(specDiv R (IsLocalRing.residue R) D).support) :
    pairS R P D=0:=by
  refine Finset.sum_eq_zero fun v hv=>?_
  obtain ⟨Q,rfl⟩:=hsplit v hv;rw[ptOfPlace_ptPlace,ptInterS_eq_zero_of_specPt_ne R (fun heq=>hnot ?_),mul_zero]
  have h1:Finsupp.single (ptPlace Q) (1:ℤ)<= D:=fun u=>by
    by_cases hu:u=ptPlace Q
    · subst hu;have h0:=hD (ptPlace Q);rw[Finsupp.zero_apply] at h0;have:=Finsupp.mem_support_iff.mp hv;simp at this ⊢;omega
    · simp[Ne.symm hu];exact hD u
  have h2:specDiv R (IsLocalRing.residue R) (Finsupp.single (ptPlace Q) 1)<= specDiv R (IsLocalRing.residue R) D:=by
    have hnn:=sub_nonneg.mpr h1
    have hsp:0<= specDiv R (IsLocalRing.residue R) (D-Finsupp.single (ptPlace Q) 1):=by
      rw[specDiv_of_nonneg (R:=R) _ hnn];exact specEff_nonneg (R:=R) _ hnn
    rw[map_sub] at hsp;exact sub_nonneg.mp hsp
  rw[specDiv_ptPlace (R:=R),←heq] at h2;have h3:=h2 (ptPlace (specPt R (IsLocalRing.residue R) P));simp at h3;exact Finsupp.mem_support_iff.mpr (by omega)
end DVRVal
end Stage4
end BdmtvSplitCartan13

import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveSpinDeficit
import Conjectures.EdgePublic.FerroMicroscopicEndpointEntropy
/- 圈倾斜配分函数：颜色扇区迹的一致上界、扇区单调性与固定粒子数极限。热核与 Liggett 引理来自已验证模块 FerroDiffusiveSpinDeficit、FerroMicroscopicEndpointEntropy。 -/
section
namespace FCT
open Finset (mul_sum sum_nonneg sum_congr sum_le_sum sum_range_succ sum_ite_eq mem_range mem_univ sum_comm sum_sub_distrib card_bij mem_filter sum_filter sum_const sum_le_sum_of_subset_of_nonneg subset_univ mem_insert sum_eq_zero card_le_card sum_add_distrib mem_image mem_Ico mem_coe sum_image prod_le_prod₀ sum_le_card_nsmul sum_mul mem_erase prod_congr prod_const card_univ ne_of_mem_erase card_le_univ filter_congr piAntidiag mem_piAntidiag)
open Real (exp exp_le_exp exp_pos exp_nat_mul dist_eq log)
open Matrix FDD
open Finset (univ)
open Function (update)
open Equiv (Perm swap)
lemma ma {l m n k : Type*} [Fintype m] [Fintype n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (C : Matrix n k ℝ) : A*B*C=A*(B*C) := Matrix.mul_assoc A B C
lemma mp {l m n : Type*} [Fintype m] {M : Matrix l m ℝ} {N : Matrix m n ℝ} {i : l} {k : n} : (M*N) i k=∑ j,M i j*N j k := Matrix.mul_apply
lemma az {M:Type*} [AddZeroClass M] (a:M):a+0=a:=by simp
section ab
variable {n:Type} [Fintype n] [DecidableEq n]
lemma hk_inter {m:Type} [Fintype m] [DecidableEq m] (A:Matrix n n ℝ) (B:Matrix m m ℝ) (T:Matrix n m ℝ)
  (h:A*T=T*B) (t:ℝ):hk A t*T=T*hk B t:=by
 have h1:∀ k:ℕ,((-t)•A)^k*T=T*((-t)•B)^k:=by
  intro k
  induction k with
  | zero=>simp
  | succ k ih=>rw[pow_succ,ma,Matrix.smul_mul,h,<-Matrix.mul_smul,<-ma,ih,ma,<-pow_succ]
 ext i j;rw[mp,mp];have a:=hasSum_sum (s:=(univ:Finset n)) fun k _=>(hk_hasSum A t i k).mul_right (T k j)
 have b:=hasSum_sum (s:=(univ:Finset m)) fun k _=>(hk_hasSum B t k j).mul_left (T i k)
 refine a.unique ?_
 convert b using 2 with k
 have h2:=congrFun (congrFun (h1 k) i) j
 rw[mp,mp]at h2;simp only[mul_assoc,mul_left_comm (T i _)];rw[<-mul_sum,<-mul_sum,h2]
lemma hk_add (A B:Matrix n n ℝ) (h:A*B=B*A) (a b t:ℝ):hk (a•A+b•B) t=hk A (a*t)*hk B (b*t):=by
 have hc:Commute A B:=h
 unfold hk;rw[<-Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _)];congr 1;rw[smul_add,smul_smul,smul_smul];congr 2 <;> ring
lemma fc_comm (U:Matrix n n ℝ) (lam:n->ℝ) (h1:U*Uᵀ=1) (h2:Uᵀ*U=1) (B:Matrix n n ℝ)
  (h:B*(U*diagonal lam*Uᵀ)=(U*diagonal lam*Uᵀ)*B) (φ:ℝ->ℝ) :
  B*(U*diagonal (fun i=>φ (lam i))*Uᵀ)=(U*diagonal (fun i=>φ (lam i))*Uᵀ)*B:=by
 set C:=Uᵀ*B*U with hC
 have hB:B=U*C*Uᵀ:=by
  rw[hC]
  calc B=(U*Uᵀ)*B*(U*Uᵀ):=by rw[h1,one_mul,mul_one]
   _=_:=by simp only[ma]
 have key:∀ d:n->ℝ,B*(U*diagonal d*Uᵀ)=U*(C*diagonal d)*Uᵀ∧(U*diagonal d*Uᵀ)*B=U*(diagonal d*C)*Uᵀ:=by
  intro d
  constructor
  . conv_lhs=>rw[hB]
    calc U*C*Uᵀ*(U*diagonal d*Uᵀ)=U*C*(Uᵀ*U)*diagonal d*Uᵀ:=by simp only[ma]
     _=_:=by rw[h2,mul_one];simp only[ma]
  . conv_lhs=>rw[hB]
    calc U*diagonal d*Uᵀ*(U*C*Uᵀ)=U*diagonal d*(Uᵀ*U)*C*Uᵀ:=by simp only[ma]
     _=_:=by rw[h2,mul_one];simp only[ma]
 have hCl:C*diagonal lam=diagonal lam*C:=by
  have h3:=(key lam).1.symm.trans (h.trans (key lam).2)
  have h4:=congrArg (fun Z=>Uᵀ*Z*U) h3
  have h5:∀ Z,Uᵀ*(U*Z*Uᵀ)*U=Z:=by
   intro Z
   calc Uᵀ*(U*Z*Uᵀ)*U=(Uᵀ*U)*Z*(Uᵀ*U):=by simp only[ma]
    _=Z:=by rw[h2,one_mul,mul_one]
  simpa only [h5]using h4
 rw[(key _).1,(key _).2];congr 2;ext i j;have h3:=congrFun (congrFun hCl i) j
 rw[mul_diagonal,diagonal_mul]at h3 ⊢
 by_cases hl:lam i=lam j
 . rw[hl];ring
 . have:C i j=0:=by
    have:(lam j-lam i)*C i j=0:=by linarith
    exact(mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hl))
   rw[this];ring
lemma fc_mul (U:Matrix n n ℝ) (h2:Uᵀ*U=1) (d e:n->ℝ) :
  (U*diagonal d*Uᵀ)*(U*diagonal e*Uᵀ)=U*diagonal (fun i=>d i*e i)*Uᵀ:=by
 calc _=U*diagonal d*(Uᵀ*U)*diagonal e*Uᵀ:=by simp only[ma]
  _=_:=by rw[h2,mul_one,ma U,diagonal_mul_diagonal]
lemma fc_tr (U:Matrix n n ℝ) (d:n->ℝ):(U*diagonal d*Uᵀ)ᵀ=U*diagonal d*Uᵀ:=by
 rw[transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,ma]
lemma quad_tr (R:Matrix n n ℝ) (x:n->ℝ):x ⬝ᵥ ((R*Rᵀ)*ᵥx)=(Rᵀ*ᵥx) ⬝ᵥ (Rᵀ*ᵥx):=by
 rw[<-mulVec_mulVec,dotProduct_mulVec,<-mulVec_transpose]
lemma tr_nonneg (A:Matrix n n ℝ) (hA:Aᵀ=A) (S:Matrix n n ℝ) (hS:Sᵀ=S) (hS2:S*S=S) (t:ℝ) :
  0<=trace (S*hk A t):=by
 have e:trace (S*hk A t)=trace ((hk A (t/2)*S)ᵀ*(hk A (t/2)*S)):=by
  rw[transpose_mul,hS,hk_transpose A hA]
  calc trace (S*hk A t)=trace (S*S*(hk A (t/2)*hk A (t/2))):=by rw[hS2,<-hk_plus];congr 3;ring
   _=trace (S*(S*(hk A (t/2)*hk A (t/2)))):=by rw[ma]
   _=trace (S*(hk A (t/2)*hk A (t/2))*S):=by rw[trace_mul_comm]
   _=_:=by simp only[ma]
 rw[e];simp only[trace,diag_apply,mp,transpose_apply];exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>mul_self_nonneg _
theorem tr_proj (A T P D:Matrix n n ℝ) (hA:Aᵀ=A) (hT:A*T=T*A) (hP:A*P=P*A) (hD:A*D=D*A)
  (p1:Pᵀ=P) (p2:P*P=P) (d1:Dᵀ=D) (d2:D*D=D)
  (hinj:∀ x,P*ᵥx=x->D*ᵥ(Tᵀ*ᵥx)=0->x=0) (t:ℝ):trace (P*hk A t)<=trace (D*hk A t):=by
 obtain⟨R,hR⟩:∃ R,R=P*T*D:=⟨_,rfl⟩
 have hRt:Rᵀ=D*Tᵀ*P:=by rw[hR,transpose_mul,transpose_mul,p1,d1,ma]
 obtain⟨M,hM⟩:∃ M,M=R*Rᵀ:=⟨_,rfl⟩
 have hMt:Mᵀ=M:=by rw[hM,transpose_mul,transpose_transpose]
 have hAR:A*R=R*A:=by
  rw[hR]
  calc A*(P*T*D)=(A*P)*T*D:=by simp only[ma]
   _=P*(A*T)*D:=by rw[hP];simp only[ma]
   _=P*T*(A*D):=by rw[hT];simp only[ma]
   _=_:=by rw[hD];simp only[ma]
 have hARt:A*Rᵀ=Rᵀ*A:=by
  have:=congrArg transpose hAR
  rw[transpose_mul,transpose_mul,hA]at this;exact this.symm
 have hAM:A*M=M*A:=by rw[hM,<-ma,hAR,ma,hARt,ma]
 obtain⟨U,mu,h1,h2,hl,h3,-⟩:=spec M hMt (fun x=>by
  rw[hM,quad_tr];exact sum_nonneg fun _ _=>mul_self_nonneg _)
 obtain⟨N,hN⟩:∃ N,N=U*diagonal (fun i=>(mu i)⁻¹)*Uᵀ:=⟨_,rfl⟩
 have hNM:N*M=M*N:=by rw[h3];rw[hN,fc_mul U h2,fc_mul U h2];congr 3;funext i;ring
 have hMNM:M*(N*M)=M:=by
  rw[hN];nth_rewrite 2 3 [h3];nth_rewrite 1 [h3];rw[fc_mul U h2,fc_mul U h2];congr 3;funext i
  by_cases hi:mu i=0
  . rw[hi];ring
  . field_simp
 have hNMN:N*M*N=N:=by
  rw[h3,hN,fc_mul U h2,fc_mul U h2];congr 3;funext i
  by_cases hi:mu i=0
  . rw[hi];simp
  . field_simp
 have hAN:A*N=N*A:=by rw[hN];exact fc_comm U mu h1 h2 A (by rw[<-h3];exact hAM) (fun x=>x⁻¹)
 have hPM:P*M=M:=by rw[hM,hR];simp only[<-ma];rw[p2]
 have hMP:M*P=M:=by have:=congrArg transpose hPM;rwa [transpose_mul,hMt,p1]at this
 have hPr:M*N=P:=by
  have hz:∀ x,(P-M*N)*ᵥx=0:=by
   intro x;have hy:P*ᵥ((P-M*N)*ᵥx)=(P-M*N)*ᵥx:=by
    rw[mulVec_mulVec,mul_sub,p2,<-ma,hPM]
   refine hinj _ hy ?_
   have hMy:M*ᵥ((P-M*N)*ᵥx)=0:=by
    rw[mulVec_mulVec,mul_sub,hMP,<-hNM,hMNM,sub_self,zero_mulVec]
   have hq:=quad_tr R ((P-M*N)*ᵥx)
   rw[<-hM,hMy,dotProduct_zero]at hq;have h0:=dotProduct_self_eq_zero.mp hq.symm
   rw[hRt,<-mulVec_mulVec,hy,<-mulVec_mulVec]at h0;exact h0
  have:P-M*N=0:=by
   ext i j;have:=congrFun (hz (Pi.single j 1)) i
   simpa using this
  exact(sub_eq_zero.mp this).symm
 obtain⟨E,hE⟩:∃ E,E=hk A t:=⟨_,rfl⟩
 rw[<-hE];have hER:E*R=R*E:=by rw[hE];exact hk_inter A A R hAR t
 have hEN:E*N=N*E:=by rw[hE];exact hk_inter A A N hAN t
 obtain⟨Q,hQ⟩:∃ Q,Q=Rᵀ*N*R:=⟨_,rfl⟩
 have hNt:Nᵀ=N:=by rw[hN];exact fc_tr U _
 have hQt:Qᵀ=Q:=by rw[hQ,transpose_mul,transpose_mul,transpose_transpose,hNt,ma]
 have hQQ:Q*Q=Q:=by
  calc Q*Q=Rᵀ*(N*(R*Rᵀ)*N)*R:=by rw[hQ];simp only[ma]
   _=Q:=by rw[<-hM,hNMN,hQ]
 have hDR:D*Rᵀ=Rᵀ:=by rw[hRt];simp only[<-ma];rw[d2]
 have hDQ:D*Q=Q:=by rw[hQ];simp only[<-ma];rw[hDR]
 have hQD:Q*D=Q:=by have:=congrArg transpose hDQ;rwa [transpose_mul,hQt,d1]at this
 have e1:trace (P*E)=trace (Q*E):=by
  calc trace (P*E)=trace (R*(Rᵀ*N*E)):=by rw[<-hPr,hM];simp only[ma]
   _=trace (Rᵀ*N*(E*R)):=by rw[trace_mul_comm];simp only[ma]
   _=_:=by rw[hER,hQ];simp only[ma]
 have h:=tr_nonneg A hA (D-Q) (by rw[transpose_sub,d1,hQt]) (by rw[sub_mul,mul_sub,mul_sub,d2,hDQ,hQD,hQQ];abel) t
 rw[sub_mul,trace_sub,<-hE,<-e1]at h;linarith
lemma tr_cmp0 (A B:Matrix n n ℝ) (hA:Aᵀ=A) (hB:Bᵀ=B) (pA:∀ x:n->ℝ,0<=x ⬝ᵥ (A*ᵥx)) (pB:∀ x:n->ℝ,0<=x ⬝ᵥ (B*ᵥx))
  (h:∀ x:n->ℝ,x ⬝ᵥ (B*ᵥx)<=x ⬝ᵥ (A*ᵥx)) {t:ℝ} (ht:0<=t):trace (hk A t)<=trace (hk B t):=by
 obtain⟨U,lam,h1,h2,-,h3,h4⟩:=spec A hA pA
 obtain⟨V,mu,k1,k2,-,k3,k4⟩:=spec B hB pB
 have e1:trace (hk A t)=∑ i,exp (-t*lam i):=by
  rw[h4,trace_mul_comm,<-ma,h2,one_mul,trace_diagonal]
 let u:n->n->ℝ:=fun i=>U*ᵥPi.single i 1
 have e2:trace (hk B t)=∑ i,u i ⬝ᵥ (hk B t*ᵥu i):=by
  calc trace (hk B t)=trace (Uᵀ*hk B t*U):=by rw[trace_mul_comm,<-ma,h1,one_mul]
   _=_:=by
    refine sum_congr rfl fun i _=>?_
    simp only[u,diag_apply];rw[mulVec_mulVec,dotProduct_mulVec,vecMul_mulVec,<-ma];simp
 rw[e1,e2];refine sum_le_sum fun i _=>?_
 have hu:u i ⬝ᵥ (A*ᵥu i)=lam i:=by
  simp only[u];conv_lhs=>rw[h3]
  rw[mulVec_mulVec,show U*diagonal lam*Uᵀ*U=U*diagonal lam by rw[ma,h2,mul_one],
   <-mulVec_mulVec,dotProduct_mulVec,vecMul_mulVec,h2,vecMul_one]
  simp[mulVec_diagonal]
 have hu1:∑ j,((Vᵀ*ᵥu i) j)^2=1:=by
  have a1:=quad_diag V (fun _=>1) (u i)
  rw[diagonal_one,mul_one,k1,one_mulVec]at a1;simp only[one_mul]at a1;rw[<-a1];simp only[u];rw[dotProduct_mulVec,vecMul_mulVec,h2,vecMul_one];simp
 have hb:=h (u i)
 rw[hu]at hb;conv_lhs at hb=>rw[k3]
 rw[quad_diag]at hb;rw[k4,quad_diag];have hj:=convexOn_exp.map_sum_le (t:=univ) (w:=fun j=>((Vᵀ*ᵥu i) j)^2) (p:=fun j=>-t*mu j)
  (fun j _=>sq_nonneg _) hu1 (fun j _=>Set.mem_univ _)
 simp only[smul_eq_mul]at hj;refine le_trans (exp_le_exp.mpr ?_) (hj.trans (le_of_eq (sum_congr rfl fun j _=>mul_comm _ _)))
 have:∑ j,((Vᵀ*ᵥu i) j)^2*(-t*mu j)=-t*∑ j,mu j*((Vᵀ*ᵥu i) j)^2:=by
  rw[mul_sum];exact sum_congr rfl fun j _=>by ring
 rw[this];nlinarith
lemma hk_cut (A S:Matrix n n ℝ) (hS2:S*S=S) (hc:A*S=S*A) (t:ℝ):hk (S*A) t=S*hk A t+(1-S):=by
 refine(hk_unique (S*A) (fun t=>S*hk A t+(1-S)) (by simp[hk_zero]) (fun t i j=>?_) t).symm
 have h1:HasDerivAt (fun s=>(S*hk A s) i j) (∑ k,S i k*(-(A*hk A t) k j)) t:=by
  simp only[mp (M:=S)]
  exact HasDerivAt.fun_sum fun k _=>(hk_deriv A t k j).const_mul _
 have h2:=h1.add_const ((1-S:Matrix n n ℝ) i j)
 refine h2.congr_deriv ?_
 have e:S*A*(S*hk A t+(1-S))=S*(A*hk A t):=by
  rw[ma S A,mul_add,mul_add,<-ma A S,hc,mul_sub,mul_one,hc,mul_sub,<-ma S S,hS2,sub_self,
   az,<-ma S,<-ma S S,hS2,ma]
 rw[e,mp,<-Finset.sum_neg_distrib];exact sum_congr rfl fun k _=>by ring
theorem tr_cmp (A B S:Matrix n n ℝ) (hA:Aᵀ=A) (hB:Bᵀ=B) (hS:Sᵀ=S) (hS2:S*S=S) (hcA:A*S=S*A) (hcB:B*S=S*B)
  (pA:∀ x:n->ℝ,0<=x ⬝ᵥ (A*ᵥx)) (pB:∀ x:n->ℝ,0<=x ⬝ᵥ (B*ᵥx))
  (h:∀ x:n->ℝ,x ⬝ᵥ (B*ᵥx)<=x ⬝ᵥ (A*ᵥx)) {t:ℝ} (ht:0<=t):trace (S*hk A t)<=trace (S*hk B t):=by
 have q:∀ C:Matrix n n ℝ,C*S=S*C->∀ x,x ⬝ᵥ ((S*C)*ᵥx)=(S*ᵥx) ⬝ᵥ (C*ᵥ(S*ᵥx)):=by
  intro C hC x
  calc x ⬝ᵥ ((S*C)*ᵥx)=x ⬝ᵥ ((S*(C*S))*ᵥx):=by rw[hC,<-ma,hS2]
   _=_:=by rw[<-mulVec_mulVec,dotProduct_mulVec,<-mulVec_transpose,hS,mulVec_mulVec]
 have s:∀ C:Matrix n n ℝ,Cᵀ=C->C*S=S*C->(S*C)ᵀ=S*C:=by
  intro C h1 h2;rw[transpose_mul,h1,hS,h2]
 have:=tr_cmp0 (S*A) (S*B) (s A hA hcA) (s B hB hcB) (fun x=>by rw[q A hcA];exact pA _) (fun x=>by rw[q B hcB];exact pB _)
  (fun x=>by rw[q A hcA,q B hcB];exact h _) ht
 rw[hk_cut A S hS2 hcA,hk_cut B S hS2 hcB,trace_add,trace_add]at this;linarith
structure Win (K:Matrix n n ℝ) (w:ℝ) (W:ℕ->Matrix n n ℝ) (N:ℕ):Prop where
 tr:∀ J,(W J)ᵀ=W J
 sq:∀ J,W J*W J=W J
 dj:∀ I J,I≠J->W I*W J=0
 one:∑ J∈Finset.range N,W J=1
 comm:∀ B:Matrix n n ℝ,B*K=K*B->∀ J,B*W J=W J*B
 dec:∀ (B:Matrix n n ℝ),(∀ x:n->ℝ,0<=x ⬝ᵥ (B*ᵥx))->∀ J s,0<=s->trace (B*(W J*hk K s))<=exp (-s*(J*w))*trace (B*W J)
 eig:∀ (Q:Matrix n n ℝ),Q*K=K*Q->∀ J x,W J*ᵥx=x->Q*ᵥx=0->x≠0->∃ (y:n->ℝ) (κ:ℝ),y≠0∧K*ᵥy=κ•y ∧
  κ<(J+1)*w∧Q*ᵥy=0∧∀ B:Matrix n n ℝ,B*K=K*B->B*ᵥx=x->B*ᵥy=y
theorem win (K:Matrix n n ℝ) (hK:Kᵀ=K) (pK:∀ x:n->ℝ,0<=x ⬝ᵥ (K*ᵥx)) {w:ℝ} (hw:0<w) :
  ∃ W N,Win K w W N:=by
 classical
 obtain⟨U,lam,h1,h2,hl,h3,h4⟩:=spec K hK pK
 let χ:ℕ->ℝ->ℝ:=fun J x=>if ⌊x/w⌋₊=J then 1 else 0
 let W:ℕ->Matrix n n ℝ:=fun J=>U*diagonal (fun i=>χ J (lam i))*Uᵀ
 have hcm:∀ B:Matrix n n ℝ,B*K=K*B->∀ φ:ℝ->ℝ,B*(U*diagonal (fun i=>φ (lam i))*Uᵀ)=(U*diagonal (fun i=>φ (lam i))*Uᵀ)*B:=
  fun B hB φ=>fc_comm U lam h1 h2 B (by rw[<-h3];exact hB) φ
 refine⟨W,(univ.sup fun i=>⌊lam i/w⌋₊)+1,?_⟩
 refine⟨fun J=>fc_tr U _,fun J=>?_,fun I J hIJ=>?_,?_,fun B hB J=>hcm B hB _,?_,?_⟩
 . simp only[W];rw[fc_mul U h2];congr 3;funext i;simp only[χ];split_ifs <;> norm_num
 . simp only[W];rw[fc_mul U h2]
   have:(fun i=>χ I (lam i)*χ J (lam i))=fun _=>0:=by
    funext i;simp only[χ]
    by_cases h:⌊lam i/w⌋₊=I
    . rw[ite_eq_right (fun h'=>hIJ (h.symm.trans h')),mul_zero]
    . rw[ite_eq_right h,zero_mul]
   rw[this,diagonal_zero,mul_zero,zero_mul]
 . have:∀ N,∑ J∈Finset.range N,W J=U*diagonal (fun i=>∑ J∈Finset.range N,χ J (lam i))*Uᵀ:=by
    intro N
    induction N with
    | zero=>simp
    | succ N ih =>
     rw[sum_range_succ,ih];simp only[W];rw[<-add_mul,<-mul_add,diagonal_add];congr 3;funext i;rw[sum_range_succ]
   rw[this];have e:(fun i=>∑ J∈Finset.range ((univ.sup fun i=>⌊lam i/w⌋₊)+1),χ J (lam i))=fun _=>(1:ℝ):=by
    funext i
    simp only[χ];rw[sum_ite_eq,ite_eq_left];exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=fun i=>⌊lam i/w⌋₊) (mem_univ i)))
   rw[e,diagonal_one,mul_one,h1]
 . intro B hB J s hs
   have tr:∀ d:n->ℝ,trace (B*(U*diagonal d*Uᵀ))=∑ i,d i*(Uᵀ*B*U) i i:=by
    intro d
    calc trace (B*(U*diagonal d*Uᵀ))=trace (Uᵀ*(B*(U*diagonal d))):=by
          rw[trace_mul_comm Uᵀ];simp only[ma]
     _=trace ((Uᵀ*B*U)*diagonal d):=by simp only[ma]
     _=_:=by simp only[trace,diag_apply,mul_diagonal];exact sum_congr rfl fun i _=>mul_comm _ _
   simp only[W];rw[h4,fc_mul U h2,tr,tr,mul_sum];refine sum_le_sum fun i _=>?_
   have hd:0<=(Uᵀ*B*U) i i:=by
    have:=hB (U*ᵥPi.single i 1)
    rw[mulVec_mulVec,dotProduct_mulVec,vecMul_mulVec,<-ma]at this;simpa using this
   rw[<-mul_assoc];refine mul_le_mul_of_nonneg_right ?_ hd
   simp only[χ];split_ifs with h
   . rw[one_mul,mul_one]
     refine exp_le_exp.mpr ?_
     have h5:=Nat.floor_le (div_nonneg (hl i) hw.le)
     rw[h,le_div_iff₀ hw]at h5;nlinarith
   . simp
 . intro Q hQ J x hx hQx hx0
   have hc:∃ i,(Uᵀ*ᵥx) i≠0:=by
    by_contra hc
    push Not at hc
    apply hx0
    have:U*ᵥ(Uᵀ*ᵥx)=x:=by rw[mulVec_mulVec,h1,one_mulVec]
    rw[<-this,show Uᵀ*ᵥx=0 from funext hc,mulVec_zero]
   obtain⟨i,hi⟩:=hc
   let φ:ℝ->ℝ:=fun z=>if z=lam i then 1 else 0
   let Pφ:=U*diagonal (fun j=>φ (lam j))*Uᵀ
   have hUP:∀ d:n->ℝ,∀ x:n->ℝ,Uᵀ*ᵥ((U*diagonal d*Uᵀ)*ᵥx)=fun j=>d j*(Uᵀ*ᵥx) j:=by
    intro d x;rw[mulVec_mulVec,show Uᵀ*(U*diagonal d*Uᵀ)=diagonal d*Uᵀ by rw[<-ma,<-ma,h2,one_mul],
     <-mulVec_mulVec]
    funext j;rw[mulVec_diagonal]
   refine⟨Pφ*ᵥx,lam i,?_,?_,?_,?_,?_⟩
   . intro h0
     have:=congrFun (hUP (fun j=>φ (lam j)) x) i
     change (Uᵀ*ᵥ(Pφ*ᵥx)) i=_ at this
     rw[h0,mulVec_zero]at this;simp only[φ,Pi.zero_apply,ite_true,one_mul]at this;exact hi this.symm
   . have e:K*Pφ=lam i•Pφ:=by
      simp only[Pφ];nth_rewrite 1 [h3];rw[fc_mul U h2,<-smul_mul_assoc,<-mul_smul_comm,<-diagonal_smul];congr 3;funext j;simp only[φ,Pi.smul_apply,smul_eq_mul]
      split_ifs with hj
      . rw[hj]
      . ring
     rw[mulVec_mulVec,e,smul_mulVec]
   . have:=congrFun (hUP (fun j=>χ J (lam j)) x) i
     change (Uᵀ*ᵥ(W J*ᵥx)) i=_ at this
     rw[hx]at this;have h5:⌊lam i/w⌋₊=J:=by
      by_contra h5
      simp only[χ,ite_eq_right h5,zero_mul]at this;exact hi this
     have h6:=Nat.lt_floor_add_one (lam i/w)
     rw[h5,div_lt_iff₀ hw]at h6;exact h6
   . rw[mulVec_mulVec,hcm Q hQ φ,<-mulVec_mulVec,hQx,mulVec_zero]
   . intro B hB hBx
     rw[mulVec_mulVec,hcm B hB φ,<-mulVec_mulVec,hBx]
end ab
open Matrix FDD
section words
variable {X I ι:Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq ι] {r:ℕ}
abbrev Wd (X:Type) (r:ℕ):=X->Fin (r+1)
noncomputable def GW (r:ℕ) (τ:I->Perm X):Matrix (Wd X r) (Wd X r) ℝ:=gen fun i w=>w∘τ i
variable (τ:I->Perm X) (hτ:∀ i,∃ a b,τ i=swap a b)
include hτ in
lemma wd_inv (i:I):Function.Involutive (fun w:Wd X r=>w∘τ i):=by
 obtain⟨a,b,h⟩:=hτ i
 intro w;funext x;simp[h]
include hτ in
lemma GW_tr:(GW r τ)ᵀ=GW r τ:=gen_transpose _ (wd_inv τ hτ)
include hτ in
lemma GW_psd (x:Wd X r->ℝ):0<=x ⬝ᵥ (GW r τ*ᵥx):=gen_psd _ (wd_inv τ hτ) x
def Inv (σ:Perm X) (M:Matrix (Wd X r) (Wd X r) ℝ):Prop:=∀ w v,M (w∘σ) (v∘σ)=M w v
lemma inv_comm (M:Matrix (Wd X r) (Wd X r) ℝ) (h:∀ i,Inv (τ i) M):GW r τ*M=M*GW r τ:=by
 ext w v;unfold GW;rw[gen_mul,mp];simp only[gen,mul_left_comm (M w _),<-mul_sum];congr 1;simp only[mul_sum];rw[sum_comm];refine sum_congr rfl fun i _=>?_
 simp only[mul_sub,sum_sub_distrib];congr 1
 . simp
 . rw[Finset.sum_eq_single (v∘(τ i).symm)]
   . rw[ite_eq_left (by funext x;simp),mul_one,<-h i w]
     congr 1;funext x;simp
   . intro u _ hu
     rw[ite_eq_right,mul_zero]
     rintro rfl;apply hu;funext x;simp
   . simp
variable (b:X->ι)
def bs (p:X × X):Perm X:=swap p.1 (if b p.1=b p.2 then p.2 else p.1)
lemma bs_sw (p:X × X):∃ x y,bs b p=swap x y:=⟨_,_,rfl⟩
lemma bs_pres (p:X × X) (x:X):b (bs b p x)=b x:=by
 unfold bs;split_ifs with h
 . rw[Equiv.swap_apply_def];split_ifs with h1 h2
   . rw[h1,h]
   . rw[h2,h]
   . rfl
 . simp
noncomputable def KW (r:ℕ) (b:X->ι):Matrix (Wd X r) (Wd X r) ℝ:=GW r (bs b)
lemma KW_inv (σ:Perm X) (hσ:∀ x,b (σ x)=b x):Inv σ (KW r b):=by
 intro w v;unfold KW GW gen;congr 1;refine Eq.trans ?_ (Equiv.sum_comp (Equiv.prodCongr σ σ) _)
 refine sum_congr rfl fun p _=>?_
 have e1:(w∘σ=v∘σ)=(w=v):=propext σ.surjective.injective_comp_right.eq_iff
 have e2:(w∘bs b (σ p.1,σ p.2))∘σ=(w∘σ)∘bs b p:=by
  funext x
  simp only[Function.comp,bs,hσ];congr 1;split_ifs
  . rw[Equiv.swap_apply_def,Equiv.swap_apply_def]
    simp only[σ.injective.eq_iff];split_ifs <;> rfl
  . simp
 have e3:((w∘σ)∘bs b p=v∘σ)=(w∘bs b (σ p.1,σ p.2)=v):=by
  rw[<-e2];exact propext σ.surjective.injective_comp_right.eq_iff
 change _=(if w=v then (1:ℝ) else 0)-if w∘bs b (σ p.1,σ p.2)=v then 1 else 0
 simp only[e1,e3]
def cnt (w:Wd X r) (B:ι) (c:Fin (r+1)):ℕ:=(univ.filter fun x=>b x=B∧w x=c).card
lemma cnt_inv (σ:Perm X) (hσ:∀ x,b (σ x)=b x) (w:Wd X r):cnt b (w∘σ)=cnt b w:=by
 funext B c
 unfold cnt;refine card_bij (fun x _=>σ x) ?_ (fun x _ y _ h=>σ.injective h) ?_
 . intro x hx
   simp only[mem_filter,mem_univ,true_and,Function.comp]at hx ⊢;rw[hσ];exact hx
 . intro y hy
   refine⟨σ.symm y,?_,by simp⟩
   simp only[mem_filter,mem_univ,true_and,Function.comp,Equiv.apply_symm_apply]at hy ⊢;refine⟨?_,hy.2⟩
   rw[<-hy.1,<-hσ (σ.symm y),Equiv.apply_symm_apply]
variable (z:ι->Fin (r+1))
def nz (w:Wd X r):Finset X:=univ.filter fun x=>w x≠z (b x)
lemma nz_inv (σ:Perm X) (hσ:∀ x,b (σ x)=b x) (w:Wd X r):(nz b z (w∘σ)).card=(nz b z w).card:=by
 unfold nz;refine card_bij (fun x _=>σ x) ?_ (fun x _ y _ h=>σ.injective h) ?_
 . intro x hx
   simp only[mem_filter,mem_univ,true_and,Function.comp]at hx ⊢;rw[hσ];exact hx
 . intro y hy
   refine⟨σ.symm y,?_,by simp⟩
   simp only[mem_filter,mem_univ,true_and,Function.comp,Equiv.apply_symm_apply]at hy ⊢;rwa [<-hσ (σ.symm y),Equiv.apply_symm_apply]
noncomputable def Pj (p:Wd X r->Prop) [DecidablePred p]:Matrix (Wd X r) (Wd X r) ℝ:=diagonal fun w=>if p w then 1 else 0
lemma Pj_tr (p:Wd X r->Prop) [DecidablePred p]:(Pj p)ᵀ=Pj p:=diagonal_transpose _
lemma Pj_sq (p:Wd X r->Prop) [DecidablePred p]:Pj p*Pj p=Pj p:=by
 unfold Pj;rw[diagonal_mul_diagonal];congr 1;funext w;split_ifs <;> norm_num
lemma Pj_inv (p:Wd X r->Prop) [DecidablePred p] (σ:Perm X) (h:∀ w,p (w∘σ)↔p w):Inv σ (Pj p):=by
 intro w v;unfold Pj;have e:(w∘σ=v∘σ)=(w=v):=propext σ.surjective.injective_comp_right.eq_iff
 simp only[diagonal_apply,h,e]
lemma Pj_vec (p:Wd X r->Prop) [DecidablePred p] (x:Wd X r->ℝ):Pj p*ᵥx=x↔∀ w,x w≠0->p w:=by
 constructor
 . intro h w hw
   by_contra hp
   have:=congrFun h w
   rw[Pj,mulVec_diagonal,ite_eq_right hp,zero_mul]at this;exact hw this.symm
 . intro h;funext w
   rw[Pj,mulVec_diagonal]
   by_cases hw:x w=0
   . rw[hw,mul_zero]
   . rw[ite_eq_left (h w hw),one_mul]
lemma Pj_trace (p:Wd X r->Prop) [DecidablePred p] (M:Matrix (Wd X r) (Wd X r) ℝ) :
  trace (Pj p*M)=∑ w∈univ.filter p,M w w:=by
 unfold Pj;simp only[trace,diag_apply,diagonal_mul,ite_mul,one_mul,zero_mul];rw[<-sum_filter]
def le1 (v w:Wd X r):Prop:=∀ x,v x≠z (b x)->w x=v x
open Classical in
noncomputable def TT:Matrix (Wd X r) (Wd X r) ℝ:=fun w v=>if le1 b z v w then 1 else 0
lemma TT_inv (σ:Perm X) (hσ:∀ x,b (σ x)=b x):Inv σ (TT b z):=by
 intro w v;have:le1 b z (v∘σ) (w∘σ)↔le1 b z v w:=by
  unfold le1
  constructor
  . intro h x hx
    have:=h (σ.symm x)
    simp only[Function.comp,Equiv.apply_symm_apply]at this;exact this (by rwa [<-hσ (σ.symm x),Equiv.apply_symm_apply])
  . intro h x hx
    exact h (σ x) (by rw[hσ];exact hx)
 unfold TT
 by_cases h:le1 b z v w
 . rw[ite_eq_left h,ite_eq_left (this.mpr h)]
 . rw[ite_eq_right h,ite_eq_right fun h'=>h (this.mp h')]
noncomputable def co (f:Wd X r->ℝ):Wd X r->ℝ:=(TT b z)ᵀ*ᵥf
open Classical in
lemma co_eq (f:Wd X r->ℝ) (v:Wd X r):co b z f v=∑ w,if le1 b z v w then f w else 0:=by
 unfold co;simp only[mulVec,dotProduct,transpose_apply,TT,ite_mul,one_mul,zero_mul]
lemma le1_upd (v w:Wd X r) (y:X) (a:Fin (r+1)) (hy:v y=z (b y)) (ha:a≠z (b y)) :
  le1 b z (update v y a) w↔le1 b z v w∧w y=a:=by
 unfold le1
 constructor
 . intro h
   refine⟨fun x hx=>?_,by simpa using h y (by simpa using ha)⟩
   have hxy:x≠y:=by rintro rfl;exact hx hy
   simpa [hxy]using h x (by simpa [hxy]using hx)
 . rintro⟨h1,h2⟩ x hx
   by_cases hxy:x=y
   . subst hxy;simpa using h2
   . simp only[Function.update_of_ne hxy]at hx ⊢;exact h1 x hx
lemma raise (m:ι->Fin (r+1)->ℕ) (f:Wd X r->ℝ) (hf:∀ w,f w≠0->cnt b w=m) (v:Wd X r) (B:ι) (a:Fin (r+1)) (ha:a≠z B) :
  ∑ y∈univ.filter (fun y=>b y=B∧v y=z B),co b z f (update v y a) =
   ((m B a:ℝ)-cnt b v B a)*co b z f v:=by
 classical
 have h1:∀ y∈univ.filter (fun y=>b y=B∧v y=z B),co b z f (update v y a) =
   ∑ w,if le1 b z v w∧w y=a then f w else 0:=by
  intro y hy;obtain⟨-,h2,h3⟩:=mem_filter.mp hy
  rw[co_eq];refine sum_congr rfl fun w _=>?_
  simp only[le1_upd b z v w y a (by rw[h2];exact h3) (by rw[h2];exact ha)]
 rw[sum_congr rfl h1,sum_comm,co_eq,mul_sum];refine sum_congr rfl fun w _=>?_
 by_cases hw:le1 b z v w
 swap
 . simp[hw]
 by_cases hfw:f w=0
 . simp[hfw]
 simp only[hw,true_and,ite_true];rw[<-sum_filter,sum_const,nsmul_eq_mul];congr 1;have e:(univ.filter fun x=>b x=B∧w x=a) =
   ((univ.filter (fun y=>b y=B∧v y=z B)).filter fun y=>w y=a) ∪ (univ.filter fun x=>b x=B∧v x=a):=by
  ext x;simp only[mem_filter,mem_univ,true_and,Finset.mem_union]
  constructor
  . rintro⟨hx1,hx2⟩
    by_cases hx:v x=z B
    . exact Or.inl ⟨⟨hx1,hx⟩,hx2⟩
    . right;refine⟨hx1,?_⟩
      rw[<-hw x (by rw[hx1];exact hx),hx2]
  . rintro(⟨⟨hx1,-⟩,hx3⟩ | ⟨hx1,hx2⟩)
    . exact⟨hx1,hx3⟩
    . refine⟨hx1,?_⟩
      rw[hw x (by rw[hx1,hx2];exact ha),hx2]
 have hd:Disjoint ((univ.filter (fun y=>b y=B∧v y=z B)).filter fun y=>w y=a) (univ.filter fun x=>b x=B∧v x=a):=by
  rw[Finset.disjoint_left];intro x hx hx';simp only[mem_filter,mem_univ,true_and]at hx hx';exact ha (hx'.2.symm.trans hx.1.2)
 have h2:=congrArg Finset.card e
 rw[Finset.card_union_of_disjoint hd]at h2;have h3:m B a=(univ.filter fun x=>b x=B∧w x=a).card:=by rw[<-hf w hfw];rfl
 rw[h3,h2];unfold cnt;push_cast;ring
lemma le1_eq (v w:Wd X r) (h:le1 b z v w) (hc:cnt b w=cnt b v):w=v:=by
 funext x
 by_cases hx:v x=z (b x)
 . by_contra hw
   have hsub:(univ.filter fun y=>b y=b x∧v y=w x) ⊆ univ.filter fun y=>b y=b x∧w y=w x:=by
    intro y hy;simp only[mem_filter,mem_univ,true_and]at hy ⊢;refine⟨hy.1,?_⟩
    rw[h y (by rw[hy.1,hy.2,<-hx];exact hw),hy.2]
   have he:=Finset.eq_of_subset_of_card_le hsub (le_of_eq (congrFun (congrFun hc (b x)) (w x)))
   have:x∈univ.filter fun y=>b y=b x∧v y=w x:=by rw[he];simp
   simp only[mem_filter,mem_univ,true_and]at this;exact hw this.symm
 . exact h x hx
lemma TK:(TT b z)ᵀ*KW r b=KW r b*(TT (r:=r) b z)ᵀ:=by
 have h:=inv_comm (bs b) (TT b z) fun p=>TT_inv b z _ (bs_pres b p)
 have:=congrArg transpose h
 rw[transpose_mul,transpose_mul,GW_tr _ (bs_sw b)]at this;exact this
theorem level (m:ι->Fin (r+1)->ℕ) (f:Wd X r->ℝ) (hf:∀ w,f w≠0->cnt b w=m) (hf0:f≠0) (κ:ℝ)
  (hκ:KW r b*ᵥf=κ•f) (v0:ℝ) (hv:∀ x:X,v0<=m (b x) (z (b x))) :
  ∃ v,co b z f v≠0∧v0*(nz b z v).card<=κ:=by
 classical
 have hex:∃ v,co b z f v≠0:=by
  obtain⟨w0,hw0⟩:=Function.ne_iff.mp hf0
  refine⟨w0,?_⟩
  rw[co_eq,Finset.sum_eq_single w0]
  . rw[ite_eq_left (show le1 b z w0 w0 from fun x _=>rfl)];exact hw0
  . intro w _ hw
    split_ifs with h
    . by_contra hfw
      exact hw (le1_eq b z w0 w h ((hf w hfw).trans (hf w0 hw0).symm))
    . rfl
  . simp
 obtain⟨v1,hv1,hmin⟩:=Finset.exists_min_image (univ.filter fun v=>co b z f v≠0) (fun v=>(nz b z v).card)
  (by obtain⟨v,hv⟩:=hex;exact⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)
 obtain⟨v,hv2,hmax⟩:=Finset.exists_max_image (univ.filter fun v=>(nz b z v).card=(nz b z v1).card) (fun v=>|co b z f v|)
  ⟨v1,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
 have hk:(nz b z v).card=(nz b z v1).card:=(mem_filter.mp hv2).2
 set c:=co b z f with hc
 have hc0:c v≠0:=by
  have h1:=hmax v1 (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have h2:=abs_pos.mpr (mem_filter.mp hv1).2
  exact abs_pos.mp (lt_of_lt_of_le h2 h1)
 refine⟨v,hc0,?_⟩
 have hlow:∀ v',(nz b z v').card<(nz b z v).card->c v'=0:=by
  intro v' h
  by_contra h'
  have:=hmin v' (mem_filter.mpr ⟨mem_univ _,h'⟩)
  omega
 have hK:κ*c v=(1/2)*∑ p:X × X,(c v-c (v∘bs b p)):=by
  have h1:KW r b*ᵥc=κ•c:=by
   rw[hc];unfold co;rw[mulVec_mulVec,<-TK,<-mulVec_mulVec,hκ,mulVec_smul]
  have h2:=congrFun h1 v
  unfold KW GW at h2;rw[gen_mulVec]at h2;rw[h2];rfl
 let g:X->X->ℝ:=fun x y=>(c v)^2-c v*c (v∘bs b (x,y))
 have hg:∀ x y,0<=g x y:=by
  intro x y;have h1:=hmax (v∘bs b (x,y)) (mem_filter.mpr ⟨mem_univ _,(nz_inv b z _ (bs_pres b _) v).trans hk⟩)
  have h2:=le_abs_self (c v*c (v∘bs b (x,y)))
  rw[abs_mul]at h2;have h3:=mul_le_mul_of_nonneg_left h1 (abs_nonneg (c v))
  have h4:|c v| *|c v| =(c v)^2:=by rw[<-sq,sq_abs]
  simp only[g];linarith
 have hgs:∀ x y,g x y=g y x:=by
  intro x y;simp only[g];congr 4;unfold bs
  by_cases h:b x=b y
  . simp only[h,ite_true,Equiv.swap_comm]
  . rw[ite_eq_right h,ite_eq_right (Ne.symm h)];simp
 have hK2:κ*(c v)^2=(1/2)*∑ x,∑ y,g x y:=by
  have:κ*(c v)^2=c v*(κ*c v):=by ring
  rw[this,hK,Fintype.sum_prod_type,mul_left_comm,mul_sum];congr 1;refine sum_congr rfl fun x _=>?_
  rw[mul_sum];exact sum_congr rfl fun y _=>by simp only[g];ring
 set N:=nz b z v with hN
 have hhalf:2*∑ x∈N,∑ y∈Nᶜ,g x y<=∑ x,∑ y,g x y:=by
  have h1:∑ x,∑ y,g x y=∑ x∈N,∑ y,g x y+∑ x∈Nᶜ,∑ y,g x y:=(Finset.sum_add_sum_compl N _).symm
  have h2:∑ x∈N,∑ y∈Nᶜ,g x y<=∑ x∈N,∑ y,g x y:=sum_le_sum fun x _ =>
   sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _=>hg x y
  have h3:∑ x∈N,∑ y∈Nᶜ,g x y<=∑ x∈Nᶜ,∑ y,g x y:=by
   rw[sum_comm];refine sum_le_sum fun x _=>?_
   rw[sum_congr rfl fun y _=>hgs y x]
   exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _=>hg x y
  linarith
 have hx:∀ x∈N,v0*(c v)^2<=∑ y∈Nᶜ,g x y:=by
  intro x hxN;have hvx:v x≠z (b x):=(mem_filter.mp hxN).2
  let u:=update v x (z (b x))
  have hu0:c u=0:=by
   refine hlow u (Finset.card_lt_card ?_)
   refine Finset.ssubset_iff_of_subset (fun y hy=>?_) |>.mpr ⟨x,hxN,?_⟩
   . have hy:=(mem_filter.mp hy).2
     by_cases hxy:y=x
     . subst hxy;exact absurd (Function.update_self _ _ _) hy
     . refine mem_filter.mpr ⟨mem_univ _,?_⟩
       simpa [u,hxy]using hy
   . intro h;exact(mem_filter.mp h).2 (Function.update_self _ _ _)
  have hr:=raise b z m f hf u (b x) (v x) hvx
  rw[<-hc,hu0,mul_zero]at hr;let Bz:=univ.filter fun y=>b y=b x∧v y=z (b x)
  have hBx:x ∉ Bz:=fun h=>hvx (mem_filter.mp h).2.2
  have eB:(univ.filter fun y=>b y=b x∧u y=z (b x))=insert x Bz:=by
   ext y;simp only[mem_filter,mem_univ,true_and,mem_insert,Bz]
   by_cases hxy:y=x
   . subst hxy;simp[u]
   . simp[u,hxy]
  rw[eB,Finset.sum_insert hBx]at hr;have e1:update u x (v x)=v:=by simp[u]
  have e2:∀ y∈Bz,update u y (v x)=v∘bs b (x,y):=by
   intro y hy;obtain⟨-,hy1,hy2⟩:=mem_filter.mp hy
   have hxy:y≠x:=by rintro rfl;exact hBx hy
   funext a
   simp only[bs,hy1,ite_true,Function.comp,Equiv.swap_apply_def]
   by_cases h1:a=y
   . subst h1;simp[hxy]
   . by_cases h2:a=x
     . subst h2;simp[u,h1,hy2]
     . simp[u,h1,h2]
  rw[e1,sum_congr rfl fun y hy=>by rw[e2 y hy]]at hr
  have hsub:Bz ⊆ Nᶜ:=by
   intro y hy;obtain⟨-,hy1,hy2⟩:=mem_filter.mp hy
   rw[Finset.mem_compl];intro h;exact(mem_filter.mp h).2 (by rw[hy1];exact hy2)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun y _ _=>hg x y)
  simp only[g];rw[sum_sub_distrib,<-mul_sum,sum_const,nsmul_eq_mul];have e3:∑ y∈Bz,c (v∘bs b (x,y))=-c v:=by linarith
  rw[e3];have hBc:v0<=Bz.card:=by
   refine(hv x).trans ?_
   obtain⟨w,hw1,hw2⟩:∃ w,le1 b z v w∧f w≠0:=by
    by_contra h
    push Not at h
    apply hc0
    rw[hc,co_eq];exact sum_eq_zero fun w _=>by
     split_ifs with h1
     . exact h w h1
     . rfl
   rw[<-hf w hw2];unfold cnt;have:(univ.filter fun y=>b y=b x∧w y=z (b x)) ⊆ Bz:=by
    intro y hy;obtain⟨-,hy1,hy2⟩:=mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_univ _,hy1,?_⟩
    by_contra h
    have:=hw1 y (by rw[hy1];exact h)
    exact h (this.symm.trans hy2)
   exact_mod_cast card_le_card this
  have:=mul_le_mul_of_nonneg_right hBc (sq_nonneg (c v))
  nlinarith[sq_nonneg (c v)]
 have h5:=sum_le_sum hx
 rw[sum_const,nsmul_eq_mul]at h5;have h6:0<(c v)^2:=by positivity
 have h7:v0*N.card*(c v)^2<=κ*(c v)^2:=by rw[hK2];linarith
 exact le_of_mul_le_mul_right h7 h6
end words
open Matrix FDD FME
section en
variable {X:Type} [Fintype X] [DecidableEq X] {r:ℕ}
noncomputable def Ee (f:Wd X r->ℝ) (σ:Perm X):ℝ:=∑ w,(f w-f (w∘σ))^2
noncomputable def Ne (f:Wd X r->ℝ) (σ:Perm X):ℝ:=Real.sqrt (Ee f σ)
lemma Ee_nonneg (f:Wd X r->ℝ) (σ:Perm X):0<=Ee f σ:=sum_nonneg fun _ _=>sq_nonneg _
lemma Ne_nonneg (f:Wd X r->ℝ) (σ:Perm X):0<=Ne f σ:=Real.sqrt_nonneg _
lemma Ne_sq (f:Wd X r->ℝ) (σ:Perm X):Ne f σ^2=Ee f σ:=Real.sq_sqrt (Ee_nonneg f σ)
lemma Ee_one (f:Wd X r->ℝ):Ee f 1=0:=sum_eq_zero fun w _=>by simp
lemma Ne_one (f:Wd X r->ℝ):Ne f 1=0:=by unfold Ne;rw[Ee_one,Real.sqrt_zero]
lemma Ne_mul (f:Wd X r->ℝ) (σ ρ:Perm X):Ne f (σ*ρ)<=Ne f σ+Ne f ρ:=by
 have e:∑ w,(f (w∘σ)-f ((w∘σ)∘ρ))^2=Ee f ρ:=
  Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl _)) fun w:Wd X r=>(f w-f (w∘ρ))^2
 have h:=Finset.sum_mul_sq_le_sq_mul_sq univ (fun w:Wd X r=>f w-f (w∘σ)) fun w=>f (w∘σ)-f ((w∘σ)∘ρ)
 rw[e]at h;change _<=Ee f σ*Ee f ρ at h
 have h2:∑ w:Wd X r,(f w-f (w∘σ))*(f (w∘σ)-f ((w∘σ)∘ρ))<=Ne f σ*Ne f ρ:=by
  refine(Real.le_sqrt_of_sq_le ?_:_<=Real.sqrt (Ee f σ*Ee f ρ)).trans (le_of_eq (Real.sqrt_mul (Ee_nonneg f σ) _))
  exact h
 have h3:Ee f (σ*ρ)=Ee f σ+2*∑ w:Wd X r,(f w-f (w∘σ))*(f (w∘σ)-f ((w∘σ)∘ρ))+Ee f ρ:=by
  rw[<-e];unfold Ee;rw[mul_sum,<-sum_add_distrib,<-sum_add_distrib];refine sum_congr rfl fun w _=>?_
  have:w∘(σ*ρ:Perm X)=(w∘σ)∘ρ:=rfl
  rw[this];ring
 refine Real.sqrt_le_iff.mpr ⟨(by have h1:=Ne_nonneg f σ;have h2:=Ne_nonneg f ρ;linarith),?_⟩
 have h4:=Ne_sq f σ;have h5:=Ne_sq f ρ
 nlinarith
lemma Ne_conj (f:Wd X r->ℝ) (x y z:X) (hxy:x≠y) (hyz:y≠z) (hxz:x≠z) :
  Ne f (swap x z)<=2*Ne f (swap y z)+Ne f (swap x y):=by
 have e:swap x z=swap y z*swap x y*swap y z:=by
  exact(Equiv.swap_comm x z).trans (Equiv.swap_mul_swap_mul_swap hxy hxz).symm
 rw[e];have h1:=Ne_mul f (swap y z*swap x y) (swap y z)
 have h2:=Ne_mul f (swap y z) (swap x y)
 linarith
lemma Ne_tri (f:Wd X r->ℝ) (x y z:X):Ne f (swap x z)<=2*Ne f (swap x y)+Ne f (swap y z):=by
 have h1:=Ne_nonneg f (swap x y);have h2:=Ne_nonneg f (swap y z)
 by_cases hxy:x=y
 . subst hxy;linarith
 by_cases hyz:y=z
 . subst hyz;linarith
 by_cases hxz:x=z
 . subst hxz;rw[Equiv.swap_self];have:=Ne_one f;change Ne f 1<=_;linarith
 have:=Ne_conj f z y x (Ne.symm hyz) (Ne.symm hxy) (Ne.symm hxz)
 rwa [Equiv.swap_comm z x,Equiv.swap_comm y x,Equiv.swap_comm z y]at this
lemma GW_quad {I:Type} [Fintype I] (τ:I->Perm X) (hτ:∀ i,∃ a b,τ i=swap a b) (f:Wd X r->ℝ) :
  f ⬝ᵥ (GW r τ*ᵥf)=(1/4)*∑ i,Ee f (τ i):=by
 unfold GW;rw[gen_quad _ (wd_inv τ hτ),sum_comm];rfl
end en
section geo
variable (L M:ℕ) [NeZero L] [NeZero M] {r:ℕ}
def okp (e:Xt L × Fin 3):Prop:=(e.1 e.2).val+1<L∧((e.1 e.2+1:ZMod L)).val*M/L=(e.1 e.2).val*M/L
instance (e:Xt L × Fin 3):Decidable (okp L M e):=by unfold okp;infer_instance
def be (e:Xt L × Fin 3):Perm (Xt L):=swap e.1 (if okp L M e then FSM.tip e else e.1)
lemma be_sw (e:Xt L × Fin 3):∃ a b,be L M e=swap a b:=⟨_,_,rfl⟩
lemma tip_app (e:Xt L × Fin 3) (i:Fin 3):FSM.tip e i=e.1 i+if i=e.2 then 1 else 0:=rfl
lemma bi_eq (x y:Xt L):bi L M x=bi L M y↔∀ i,(x i).val*M/L=(y i).val*M/L:=by
 constructor
 . intro h i;exact congrArg Fin.val (congrFun h i)
 . intro h;funext i;exact Fin.ext (h i)
lemma be_pres (e:Xt L × Fin 3) (x:Xt L):bi L M (be L M e x)=bi L M x:=by
 unfold be;split_ifs with h
 . have h1:bi L M (FSM.tip e)=bi L M e.1:=by
    rw[bi_eq];intro i;rw[tip_app];split_ifs with hi
    . rw[hi];exact h.2
    . rw[show e.1 i+0=e.1 i by ring]
   rw[Equiv.swap_apply_def];split_ifs with h2 h3
   . rw[h1,h2]
   . rw[h3,h1]
   . rfl
 . simp
lemma Ee_be_le (f:Wd (Xt L) r->ℝ) (e:Xt L × Fin 3):Ee f (be L M e)<=Ee f (FSM.tau L e):=by
 unfold be;split_ifs
 . exact le_rfl
 . rw[Equiv.swap_self];exact(Ee_one f).le.trans (Ee_nonneg _ _)
def Up (u:Xt L) (d:Fin 3) (k:ℕ):Xt L:=update u d (k:ZMod L)
lemma mid_block {i j k:ℕ} (h1:i<=k) (h2:k<=j) (h:i*M/L=j*M/L):k*M/L=i*M/L:=
 le_antisymm (h ▸ Nat.div_le_div_right (Nat.mul_le_mul_right _ h2)) (Nat.div_le_div_right (Nat.mul_le_mul_right _ h1))
lemma be_Up (u:Xt L) (d:Fin 3) (k:ℕ) (hk:k+1<L) (h:(k+1)*M/L=k*M/L) :
  be L M (Up L u d k,d)=swap (Up L u d k) (Up L u d (k+1)):=by
 have v1:((k:ℕ):ZMod L).val=k:=ZMod.val_natCast_of_lt (by omega)
 have v2:(((k:ℕ):ZMod L)+1).val=k+1:=by
  have:((k:ℕ):ZMod L)+1=((k+1:ℕ):ZMod L):=by push_cast;ring
  rw[this];exact ZMod.val_natCast_of_lt hk
 have hok:okp L M (Up L u d k,d):=by
  unfold okp Up;simp only[Function.update_self];rw[v1,v2];exact⟨hk,h⟩
 unfold be;rw[ite_eq_left hok];congr 1;funext i
 rw[tip_app];unfold Up
 by_cases hi:i=d
 . subst hi;simp
 . simp[hi]
lemma line (f:Wd (Xt L) r->ℝ) (u:Xt L) (d:Fin 3) (i:ℕ):∀ n,i+n<L->(i+n)*M/L=i*M/L ->
  Ne f (swap (Up L u d i) (Up L u d (i+n)))<=2*∑ k∈Finset.Ico i (i+n),Ne f (be L M (Up L u d k,d)):=by
 intro n
 induction n with
 | zero=>intro _ _;simp only[az,Finset.Ico_self,Finset.sum_empty,mul_zero,Equiv.swap_self];exact(Ne_one f).le
 | succ n ih =>
  intro h1 h2;have h3:(i+n)*M/L=i*M/L:=mid_block L M (Nat.le_add_right _ _) (Nat.le_succ _) h2.symm
  have h4:=ih (by omega) h3
  have h5:(i+n+1)*M/L=(i+n)*M/L:=by rw[h3];exact h2
  have h6:=be_Up L M u d (i+n) (by omega) h5
  rw[show i+(n+1)=i+n+1 by ring,Finset.sum_Ico_succ_top (by omega),h6]
  have h7:=Ne_tri f (Up L u d (i+n+1)) (Up L u d (i+n)) (Up L u d i)
  rw[Equiv.swap_comm _ (Up L u d i),Equiv.swap_comm _ (Up L u d (i+n)),Equiv.swap_comm _ (Up L u d i)]at h7;linarith
def Ln (c:ℕ):Finset (ZMod L):=univ.filter fun a=>a.val*M/L=c
noncomputable def La (f:Wd (Xt L) r->ℝ) (d:Fin 3) (u:Xt L):ℝ:=
 ∑ a∈Ln L M ((u d).val*M/L),Ee f (be L M (update u d a,d))
lemma La_nonneg (f:Wd (Xt L) r->ℝ) (d:Fin 3) (u:Xt L):0<=La L M f d u:=sum_nonneg fun _ _=>Ee_nonneg _ _
lemma leg (f:Wd (Xt L) r->ℝ) (u:Xt L) (d:Fin 3) (s:ZMod L) (hs:s.val*M/L=(u d).val*M/L) {ℓ:ℝ}
  (hℓ:((Ln L M ((u d).val*M/L)).card:ℝ)<=ℓ) :
  Ee f (swap u (update u d s))<=4*ℓ*La L M f d u:=by
 have key:∀ i j:ℕ,i<=j->j<L->i*M/L=(u d).val*M/L->j*M/L=(u d).val*M/L ->
   Ee f (swap (Up L u d i) (Up L u d j))<=4*ℓ*La L M f d u:=by
  intro i j hij hj h1 h2;obtain⟨n,rfl⟩:=Nat.exists_eq_add_of_le hij
  have h3:=line L M f u d i n hj (h2.trans h1.symm)
  have h4:(∑ k∈Finset.Ico i (i+n),Ne f (be L M (Up L u d k,d)))^2<=ℓ*La L M f d u:=by
   have hc:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico i (i+n)) (fun _=>(1:ℝ)) fun k=>Ne f (be L M (Up L u d k,d))
   simp only[one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Ne_sq]at hc;have him:((Finset.Ico i (i+n)).image fun k=>((k:ℕ):ZMod L)) ⊆ Ln L M ((u d).val*M/L):=by
    intro a ha;obtain⟨k,hk,rfl⟩:=mem_image.mp ha
    have hk:=mem_Ico.mp hk
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw[ZMod.val_natCast_of_lt (by omega),<-h1]
    exact mid_block L M hk.1 (by omega) (h1.trans h2.symm)
   have hinj:Set.InjOn (fun k:ℕ=>((k:ℕ):ZMod L)) (Finset.Ico i (i+n)):=by
    intro a ha b hb h;have ha:=mem_Ico.mp (mem_coe.mp ha)
    have hb:=mem_Ico.mp (mem_coe.mp hb)
    have:=congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)]at this
   have hs1:∑ k∈Finset.Ico i (i+n),Ee f (be L M (Up L u d k,d))<=La L M f d u:=by
    unfold La Up;rw[<-sum_image (f:=fun a:ZMod L=>Ee f (be L M (update u d a,d))) hinj]
    exact sum_le_sum_of_subset_of_nonneg him fun _ _ _=>Ee_nonneg _ _
   have hc1:((Finset.Ico i (i+n)).card:ℝ)<=ℓ:=by
    rw[<-Finset.card_image_of_injOn hinj];exact le_trans (by exact_mod_cast card_le_card him) hℓ
   refine hc.trans (mul_le_mul hc1 hs1 (sum_nonneg fun _ _=>Ee_nonneg _ _) ((Nat.cast_nonneg _).trans hc1))
  rw[<-Ne_sq];have h5:=pow_le_pow_left₀ (Ne_nonneg f _) h3 2
  refine h5.trans ?_
  rw[mul_pow];linarith
 have e1:u=Up L u d (u d).val:=by unfold Up;rw[ZMod.natCast_zmod_val,Function.update_eq_self]
 have e2:update u d s=Up L u d s.val:=by unfold Up;rw[ZMod.natCast_zmod_val]
 rw[e2];nth_rewrite 1 [e1];rcases le_total (u d).val s.val with h | h
 . exact key _ _ h (ZMod.val_lt s) rfl hs
 . rw[Equiv.swap_comm];exact key _ _ h (ZMod.val_lt _) hs rfl
lemma Ln_sum (d:Fin 3) (g:Xt L->ℝ) {ℓ:ℝ} (hg:∀ x,0<=g x) (hℓ:∀ c,((Ln L M c).card:ℝ)<=ℓ) :
  ∑ u:Xt L,∑ a∈Ln L M ((u d).val*M/L),g (update u d a)<=ℓ*∑ u,g u:=by
 have h1:∀ u:Xt L,∑ a∈Ln L M ((u d).val*M/L),g (update u d a) =
   ∑ v:Xt L,if (∃ a∈Ln L M ((u d).val*M/L),v=update u d a) then g v else 0:=by
  intro u;rw[<-sum_filter];have:(univ.filter fun v:Xt L=>∃ a∈Ln L M ((u d).val*M/L),v=update u d a) =
    (Ln L M ((u d).val*M/L)).image fun a=>update u d a:=by
   ext v;simp only[mem_filter,mem_univ,true_and,mem_image,eq_comm]
  rw[this,sum_image fun a _ b _ h=>by simpa using congrFun h d]
 rw[sum_congr rfl fun u _=>h1 u,sum_comm,mul_sum]
 refine sum_le_sum fun v _=>?_
 rw[<-sum_filter,sum_const,nsmul_eq_mul];refine mul_le_mul_of_nonneg_right (le_trans ?_ (hℓ ((v d).val*M/L))) (hg v)
 have:(univ.filter fun u:Xt L=>∃ a∈Ln L M ((u d).val*M/L),v=update u d a) ⊆
   (Ln L M ((v d).val*M/L)).image fun a=>update v d a:=by
  intro u hu;obtain⟨-,a,ha,rfl⟩:=mem_filter.mp hu
  refine mem_image.mpr ⟨u d,?_,by simp⟩
  have ha:=(mem_filter.mp ha).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw[Function.update_self];exact ha.symm
 exact_mod_cast (card_le_card this).trans Finset.card_image_le
def mix (S:Fin 3->Bool) (p:Xt L × Xt L):Xt L × Xt L:=
 (fun i=>if S i then p.2 i else p.1 i,fun i=>if S i then p.1 i else p.2 i)
lemma mix_inv (S:Fin 3->Bool):Function.Involutive (mix L S):=by
 rintro⟨x,y⟩
 unfold mix;refine Prod.ext ?_ ?_ <;> funext i <;> by_cases h:S i <;> simp[h]
lemma leg_sum (S:Fin 3->Bool) (d:Fin 3) (f:Wd (Xt L) r->ℝ) {ℓ v:ℝ} (hℓ:∀ c,((Ln L M c).card:ℝ)<=ℓ)
  (hv:∀ B,((Bk L M B).card:ℝ)<=v) :
  ∑ p:Xt L × Xt L,(if bi L M p.1=bi L M p.2 then La L M f d (mix L S p).1 else 0)<=v*(ℓ*∑ u,Ee f (be L M (u,d))):=by
 have h1:∀ p:Xt L × Xt L,(bi L M p.1=bi L M p.2)↔bi L M (mix L S p).1=bi L M (mix L S p).2:=by
  intro p;rw[bi_eq,bi_eq];refine forall_congr' fun i=>?_
  unfold mix
  by_cases h:S i <;> simp[h,eq_comm]
 have h2:∑ p:Xt L × Xt L,(if bi L M p.1=bi L M p.2 then La L M f d (mix L S p).1 else 0) =
   ∑ p:Xt L × Xt L,if bi L M p.1=bi L M p.2 then La L M f d p.1 else 0:=by
  rw[<-Equiv.sum_comp (mix_inv L S).toPerm (fun p:Xt L × Xt L=>if bi L M p.1=bi L M p.2 then La L M f d p.1 else 0)]
  refine sum_congr rfl fun p _=>?_
  simp only[Function.Involutive.coe_toPerm,h1 p];congr
 have hv0:0<=v:=(Nat.cast_nonneg _).trans (hv (bi L M 0))
 rw[h2,Fintype.sum_prod_type];have h3:∀ x:Xt L,∑ y:Xt L,(if bi L M x=bi L M y then La L M f d x else 0)<=v*La L M f d x:=by
  intro x;rw[<-sum_filter,sum_const,nsmul_eq_mul];refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (hv (bi L M x))) (La_nonneg _ _ _ _ _)
  congr 2;ext y;simp[Bk,eq_comm]
 refine(sum_le_sum fun x _=>h3 x).trans ?_
 rw[<-mul_sum];exact mul_le_mul_of_nonneg_left (Ln_sum L M d (fun x=>Ee f (be L M (x,d))) (fun _=>Ee_nonneg _ _) hℓ) hv0
theorem cmpK (f:Wd (Xt L) r->ℝ) {ℓ v:ℝ} (hℓ:∀ c,((Ln L M c).card:ℝ)<=ℓ) (hv:∀ B,((Bk L M B).card:ℝ)<=v) :
  f ⬝ᵥ (KW r (bi L M)*ᵥf)<=36*ℓ^2*v*(f ⬝ᵥ (GW r (be L M)*ᵥf)):=by
 unfold KW;rw[GW_quad _ (bs_sw _),GW_quad _ (be_sw L M)];have hℓ0:0<=ℓ:=(Nat.cast_nonneg _).trans (hℓ 0)
 have hv0:0<=v:=(Nat.cast_nonneg _).trans (hv (bi L M 0))
 let S0:Fin 3->Bool:=fun _=>false
 let S1:Fin 3->Bool:=![true,false,false]
 let S2:Fin 3->Bool:=![true,true,false]
 have h1:∀ p:Xt L × Xt L,Ee f (bs (bi L M) p)<=36*ℓ*((if bi L M p.1=bi L M p.2 then La L M f 0 (mix L S0 p).1 else 0) +
   (if bi L M p.1=bi L M p.2 then La L M f 1 (mix L S1 p).1 else 0)+if bi L M p.1=bi L M p.2 then La L M f 2 (mix L S2 p).1 else 0):=by
  rintro⟨x,y⟩
  by_cases h:bi L M x=bi L M y
  swap
  . simp only[bs,h,ite_false,Equiv.swap_self]
    have:Ee f (Equiv.refl _)=0:=Ee_one f
    rw[this];simp
  simp only[bs,h,ite_true];have hb:=(bi_eq L M x y).mp h
  let p1:Xt L:=(mix L S1 (x,y)).1
  let p2:Xt L:=(mix L S2 (x,y)).1
  have e0:(mix L S0 (x,y)).1=x:=by funext i;simp[mix,S0]
  have e1:p1=update x 0 (y 0):=by funext i;fin_cases i <;> simp[p1,mix,S1]
  have e2:p2=update p1 1 (y 1):=by funext i;fin_cases i <;> simp[p2,p1,mix,S1,S2]
  have e3:y=update p2 2 (y 2):=by funext i;fin_cases i <;> simp[p2,mix,S2]
  have q1:p1 1=x 1:=by simp[p1,mix,S1]
  have q2:p2 2=x 2:=by simp[p2,mix,S2]
  have a1:=leg L M f x 0 (y 0) (hb 0).symm (hℓ _)
  have a2:=leg L M f p1 1 (y 1) (by rw[q1];exact(hb 1).symm) (hℓ _)
  have a3:=leg L M f p2 2 (y 2) (by rw[q2];exact(hb 2).symm) (hℓ _)
  rw[<-e1]at a1;rw[<-e2]at a2;rw[<-e3]at a3;rw[e0];have b1:=Ne_tri f x p1 y
  have b2:=Ne_tri f p1 p2 y
  rw[<-Ne_sq]at a1 a2 a3 ⊢;set n1:=Ne f (swap x p1);set n2:=Ne f (swap p1 p2);set n3:=Ne f (swap p2 y)
  have c:=pow_le_pow_left₀ (Ne_nonneg f _) (show Ne f (swap x y)<=2*n1+2*n2+n3 by linarith) 2
  have c2:(2*n1+2*n2+n3)^2<=9*(n1^2+n2^2+n3^2):=by nlinarith[sq_nonneg (n1-n2),sq_nonneg (n1-2*n3),sq_nonneg (n2-2*n3)]
  change _<=36*ℓ*(La L M f 0 x+La L M f 1 p1+La L M f 2 p2)
  linarith
 have h2:=sum_le_sum fun p (_:p∈(univ:Finset (Xt L × Xt L)))=>h1 p
 rw[<-mul_sum,sum_add_distrib,sum_add_distrib]at h2;have k0:=leg_sum L M S0 0 f hℓ hv
 have k1:=leg_sum L M S1 1 f hℓ hv
 have k2:=leg_sum L M S2 2 f hℓ hv
 have h3:∑ e,Ee f (be L M e)=∑ u,Ee f (be L M (u,0))+∑ u,Ee f (be L M (u,1))+∑ u,Ee f (be L M (u,2)):=by
  rw[Fintype.sum_prod_type,sum_comm,Fin.sum_univ_three]
 have h4:=h2.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add k0 k1) k2) (by positivity:0<=36*ℓ))
 rw[h3]
 calc _<=(1/4)*_:=mul_le_mul_of_nonneg_left h4 (by norm_num)
  _=_:=by ring
end geo
section fold
variable (L M:ℕ) [NeZero L] [NeZero M]
def lo (c:ℕ):ℕ:=(c*L+(M-1))/M
lemma lo_le (c v:ℕ):lo L M c<=v↔c*L<=v*M:=by
 have hM:=Nat.pos_of_ne_zero (NeZero.ne M)
 unfold lo;rw[<-Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hM,Nat.succ_mul];omega
lemma blk_iff (v c:ℕ):v*M/L=c↔lo L M c<=v∧v<lo L M (c+1):=by
 have hL:=Nat.pos_of_ne_zero (NeZero.ne L)
 rw[lo_le,<-not_le,lo_le,not_le,<-Nat.le_div_iff_mul_le hL,<-Nat.div_lt_iff_lt_mul hL];omega
end fold
open Matrix FDD FME
lemma lump {n m J:Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype J] (s:J->n->n) (s':J->m->m) (φ:n->m)
  (h:∀ (f:m->ℝ) j,∑ b,f (φ (s b j))=∑ b,f (s' b (φ j))) (t:ℝ) (j:n) (a:m) :
  ∑ j',(if φ j'=a then hk (gen s) t j j' else 0)=hk (gen s') t (φ j) a:=by
 let T:Matrix n m ℝ:=fun j a=>if φ j=a then 1 else 0
 have e:gen s*T=T*gen s':=by
  ext j a;rw[gen_mul,mp];simp only[T,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,gen];rw[sum_sub_distrib,sum_sub_distrib,h (fun x=>if x=a then (1:ℝ) else 0) j]
 have h1:=congrFun (congrFun (hk_inter (gen s) (gen s') T e t) j) a
 rw[mp,mp]at h1;simp only[T,mul_ite,mul_one,mul_zero,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]at h1;exact h1
section kern
variable (L M:ℕ) [NeZero L] [NeZero M]
def stp (b:Bool) (a:ZMod L):ZMod L:=
 if b then (if a.val+1<L∧(a+1).val*M/L=a.val*M/L then a+1 else a)
 else (if (a-1).val+1<L∧(a-1+1).val*M/L=(a-1).val*M/L then a-1 else a)
lemma G1b_eq (hL:3<=L):G1 (be L M)=gen (fun (q:Fin 3 × Bool) (x:Fin 3->ZMod L) =>
  update x q.1 (stp L M q.2 (x q.1))):=by
 have:Fact (1<L):=⟨by omega⟩
 have key:∀ f:(Fin 3->ZMod L)->ℝ,G1 (be L M)*ᵥf=gen (fun (q:Fin 3 × Bool) (x:Fin 3->ZMod L) =>
  update x q.1 (stp L M q.2 (x q.1)))*ᵥf:=by
  intro f;funext x
  unfold G1;rw[gen_mulVec,gen_mulVec,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm];congr 1;refine sum_congr rfl fun d _=>?_
  let u:Fin 3->ZMod L:=fun i=>if i=d then 1 else 0
  have ht:∀ a,FSM.tip (a,d)=a+u:=fun a=>rfl
  have hu:u≠0:=fun h=>by
   have:=congrFun h d
   simp[u]at this
  have h1:update x d (x d+1)=x+u:=by
   funext i
   by_cases hi:i=d
   . subst hi;simp[u]
   . simp[u,hi]
  have h2:update x d (x d-1)=x-u:=by
   funext i
   by_cases hi:i=d
   . subst hi;simp[u]
   . simp[u,hi]
  have hxd:(x-u) d=x d-1:=by simp[u]
  simp only[Fintype.sum_bool];have hne:x≠x-u:=fun h=>hu (by simpa using h.symm)
  rw[Finset.sum_eq_add x (x-u) hne]
  . have k1:be L M (x,d) x=update x d (stp L M true (x d)):=by
     unfold be stp okp;simp only[ite_true,ht];split_ifs
     . rw[Equiv.swap_apply_left,h1]
     . simp
    have k2:be L M (x-u,d) x=update x d (stp L M false (x d)):=by
     unfold be stp okp;simp only[Bool.false_eq_true,ite_false,ht,hxd];split_ifs
     . rw[sub_add_cancel,Equiv.swap_apply_right,h2]
     . simp
    rw[k1,k2]
  . intro a _ ha
    have h3:x≠a+u:=fun h=>ha.2 (by rw[h];simp)
    have:be L M (a,d) x=x:=by
     unfold be;split_ifs
     . rw[ht];exact Equiv.swap_apply_of_ne_of_ne ha.1.symm h3
     . simp
    rw[this,sub_self]
  . simp
  . simp
 ext x y;have:=congrFun (key (Pi.single y 1)) x
 simpa using this
def fo (l m:ℕ) (j:ZMod (2*m)):ZMod L:=((l+min j.val (2*m-1-j.val):ℕ):ZMod L)
lemma stp_t (c i:ℕ) (hm:lo L M (c+1)<=L) (hi:lo L M c+i<lo L M (c+1)) :
  stp L M true ((lo L M c+i:ℕ):ZMod L)=if lo L M c+i+1<lo L M (c+1) then ((lo L M c+i+1:ℕ):ZMod L) else ((lo L M c+i:ℕ):ZMod L):=by
 have v1:((lo L M c+i:ℕ):ZMod L).val=lo L M c+i:=ZMod.val_natCast_of_lt (by omega)
 have e1:((lo L M c+i:ℕ):ZMod L)+1=((lo L M c+i+1:ℕ):ZMod L):=by push_cast;ring
 have b1:=(blk_iff L M (lo L M c+i) c).mpr ⟨by omega,hi⟩
 unfold stp;simp only[ite_true,v1,e1,b1]
 by_cases h:lo L M c+i+1<lo L M (c+1)
 . have v2:((lo L M c+i+1:ℕ):ZMod L).val=lo L M c+i+1:=ZMod.val_natCast_of_lt (by omega)
   rw[ite_eq_left h,ite_eq_left];rw[v2];exact⟨by omega,(blk_iff L M _ c).mpr ⟨by omega,h⟩⟩
 . rw[ite_eq_right h,ite_eq_right]
   rintro⟨h1,h2⟩
   have v2:((lo L M c+i+1:ℕ):ZMod L).val=lo L M c+i+1:=ZMod.val_natCast_of_lt h1
   rw[v2]at h2;exact h ((blk_iff L M _ c).mp h2).2
lemma stp_f (hL:3<=L) (c i:ℕ) (hm:lo L M (c+1)<=L) (hi:lo L M c+i<lo L M (c+1)) :
  stp L M false ((lo L M c+i:ℕ):ZMod L)=if 1<=i then ((lo L M c+i-1:ℕ):ZMod L) else ((lo L M c+i:ℕ):ZMod L):=by
 have v1:((lo L M c+i:ℕ):ZMod L).val=lo L M c+i:=ZMod.val_natCast_of_lt (by omega)
 have b1:=(blk_iff L M (lo L M c+i) c).mpr ⟨by omega,hi⟩
 unfold stp;simp only[Bool.false_eq_true,ite_false,sub_add_cancel,v1,b1]
 by_cases h:1<=i
 . have e1:((lo L M c+i:ℕ):ZMod L)-1=((lo L M c+i-1:ℕ):ZMod L):=by
    rw[Nat.cast_sub (by omega)];push_cast;ring
   have v2:((lo L M c+i-1:ℕ):ZMod L).val=lo L M c+i-1:=ZMod.val_natCast_of_lt (by omega)
   rw[ite_eq_left h,e1,ite_eq_left];rw[v2];exact⟨by omega,((blk_iff L M _ c).mpr ⟨by omega,by omega⟩).symm⟩
 . rw[ite_eq_right h,ite_eq_right]
   rintro⟨h1,h2⟩
   have hi0:i=0:=by omega
   subst hi0;rcases Nat.eq_zero_or_pos (lo L M c) with h0 | h0
   . rw[h0]at h1
     have e:((0+0:ℕ):ZMod L)-1=((L-1:ℕ):ZMod L):=by
      rw[Nat.cast_sub (by omega)];simp
     rw[e,ZMod.val_natCast_of_lt (by omega)]at h1;omega
   . have e1:((lo L M c+0:ℕ):ZMod L)-1=((lo L M c-1:ℕ):ZMod L):=by
      rw[Nat.cast_sub (by omega)];push_cast;ring
     rw[e1,ZMod.val_natCast_of_lt (by omega)]at h2
     have:=((blk_iff L M _ c).mp h2.symm).1
     omega
lemma fold (hL:3<=L) (c m:ℕ) (hm:lo L M (c+1)<=L) (hc:lo L M (c+1)=lo L M c+m) (hm0:0 < m) [NeZero (2*m)] (f:ZMod L->ℝ) (j:ZMod (2*m)) :
  ∑ b:Bool,f (fo L (lo L M c) m (if b then j+1 else j-1))=∑ b,f (stp L M b (fo L (lo L M c) m j)):=by
 simp only[Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false];obtain⟨v,hv⟩:∃ v,v=j.val:=⟨_,rfl⟩
 have hv2:v<2*m:=hv ▸ ZMod.val_lt j
 have hj:j=(v:ZMod (2*m)):=by rw[hv,ZMod.natCast_zmod_val]
 have w1:(j+1).val=if v+1<2*m then v+1 else 0:=by
  split_ifs with h
  . have:j+1=((v+1:ℕ):ZMod (2*m)):=by rw[hj];push_cast;ring
    rw[this,ZMod.val_natCast_of_lt h]
  . have:j+1=((2*m:ℕ):ZMod (2*m)):=by rw[hj,show 2*m=v+1 by omega];push_cast;ring
    rw[this,ZMod.natCast_self,ZMod.val_zero]
 have w2:(j-1).val=if 1<=v then v-1 else 2*m-1:=by
  split_ifs with h
  . have:j-1=((v-1:ℕ):ZMod (2*m)):=by rw[hj,Nat.cast_sub h];push_cast;ring
    rw[this,ZMod.val_natCast_of_lt (by omega)]
  . have:j-1=((2*m-1:ℕ):ZMod (2*m)):=by
     rw[Nat.cast_sub (by omega),ZMod.natCast_self,hj,show v=0 by omega];push_cast;ring
    rw[this,ZMod.val_natCast_of_lt (by omega)]
 have hi:lo L M c+min v (2*m-1-v)<lo L M (c+1):=by omega
 have s1:=stp_t L M c (min v (2*m-1-v)) hm hi
 have s2:=stp_f L M hL c (min v (2*m-1-v)) hm hi
 have hfo:fo L (lo L M c) m j=((lo L M c+min v (2*m-1-v):ℕ):ZMod L):=by unfold fo;rw[<-hv]
 rw[hfo,s1,s2];unfold fo;rw[w1,w2]
 by_cases hlow:v < m
 . congr 2
   . split_ifs <;> first | (congr 1;omega) | (exfalso;omega)
   . split_ifs <;> first | (congr 1;omega) | (exfalso;omega)
 . rw[add_comm]
   congr 2
   . split_ifs <;> first | (congr 1;omega) | (exfalso;omega)
   . split_ifs <;> first | (congr 1;omega) | (exfalso;omega)
noncomputable def gg (τ:ℝ):ℝ:=∑' m:ℤ,exp (-(8*τ)*(m:ℝ)^2)
lemma gg_pos {τ:ℝ} (hτ:0<τ):0<gg τ:=
 (gauss_summable (by positivity)).tsum_pos (fun _=>(exp_pos _).le) 0 (exp_pos _)
lemma th_le (n:ℕ) [NeZero n] {τ s:ℝ} (hτ:0<τ) (hs:τ*(n:ℝ)^2<=s):th n s<=gg τ:=by
 refine(th_mono n hs).trans ?_
 have h:∀ k:ZMod n,exp (-(τ*(n:ℝ)^2)*(1-ch n k))<=(fun m:ℤ=>exp (-(8*τ)*(m:ℝ)^2)) k.valMinAbs:=fun k=>exp_bd n hτ k
 refine(sum_le_sum fun k _=>h k).trans ?_
 rw[<-sum_image (f:=fun m:ℤ=>exp (-(8*τ)*(m:ℝ)^2)) (fun a _ b _ h=>ZMod.injective_valMinAbs h)]
 exact(gauss_summable (by positivity)).sum_le_tsum _ fun _ _=>(exp_pos _).le
lemma lo_bd (c:ℕ):c*L<=lo L M c*M∧lo L M c*M<c*L+M:=by
 have hM:=Nat.pos_of_ne_zero (NeZero.ne M)
 have h1:=Nat.div_mul_le_self (c*L+(M-1)) M
 have h2:=Nat.lt_div_mul_add (a:=c*L+(M-1)) hM
 unfold lo
 constructor <;> omega
lemma iker (hL:3<=L) (hML:2*M<=L) {T s:ℝ} (hT:0<T) (hs:T*(L:ℝ)^2<=s) (a b:ZMod L) :
  hk (gen (stp L M)) s a b<=2*M*gg (T/16)/L:=by
 have hLp:(0:ℝ)<L:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
 have hMp:(0:ℝ)<M:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
 have hM:=Nat.pos_of_ne_zero (NeZero.ne M)
 have hs0:0<=s:=le_trans (by positivity) hs
 obtain⟨c,hc⟩:∃ c,c=a.val*M/L:=⟨_,rfl⟩
 have hcM:c<M:=hc ▸ blk_lt L M a
 have hab:=(blk_iff L M a.val c).mp hc.symm
 have b1:=lo_bd L M c
 have b2:=lo_bd L M (c+1)
 have ec:(c+1)*L=c*L+L:=by ring
 rw[ec]at b2;have hm:lo L M (c+1)<=L:=by
  rw[lo_le,mul_comm L M];exact Nat.mul_le_mul_right _ hcM
 obtain⟨m,hmd⟩:∃ m,lo L M (c+1)=lo L M c+m:=⟨lo L M (c+1)-lo L M c,by omega⟩
 have hm0:0 < m:=by omega
 have e2:(lo L M c+m)*M=lo L M c*M+m*M:=by ring
 rw[hmd,e2]at b2;have m1:L<=m*M+M:=by omega
 have m2:m*M<=L+M:=by omega
 have m1':(L:ℝ)<=2*(m*M):=by
  have:L<=2*(m*M):=by omega
  exact_mod_cast this
 have m2':(m:ℝ)*M<=2*L:=by
  have:m*M<=2*L:=by omega
  exact_mod_cast this
 haveI:NeZero (2*m):=⟨by omega⟩
 have hmp:(0:ℝ) < m:=by exact_mod_cast hm0
 have hth:th (2*m) s<=gg (T/16):=by
  refine th_le (2*m) (by positivity) (le_trans ?_ hs)
  have hm2:(m:ℝ)<=2*L:=by
   have:(1:ℝ)<=M:=by exact_mod_cast hM
   nlinarith
  push_cast;have:=pow_le_pow_left₀ hmp.le hm2 2
  nlinarith
 let j:ZMod (2*m):=((a.val-lo L M c:ℕ):ZMod (2*m))
 have hj:j.val=a.val-lo L M c:=ZMod.val_natCast_of_lt (by omega)
 have hφ:fo L (lo L M c) m j=a:=by
  unfold fo;rw[hj];have:lo L M c+min (a.val-lo L M c) (2*m-1-(a.val-lo L M c))=a.val:=by omega
  rw[this,ZMod.natCast_zmod_val]
 have hl:=lump (fun (b:Bool) (j:ZMod (2*m))=>if b then j+1 else j-1) (stp L M) (fo L (lo L M c) m) (fold L M hL c m hm hmd hm0) s j b
 rw[hφ]at hl;rw[<-hl,<-sum_filter];have hcard:(univ.filter fun j'=>fo L (lo L M c) m j'=b).card<=2:=by
  refine le_trans (card_le_card (t:={((b.val-lo L M c:ℕ):ZMod (2*m)),((2*m-1-(b.val-lo L M c):ℕ):ZMod (2*m))}) ?_) Finset.card_le_two
  intro j' hj';have h1:=(mem_filter.mp hj').2
  have h2:=ZMod.val_lt j'
  have h3:b.val=lo L M c+min j'.val (2*m-1-j'.val):=by
   rw[<-h1];unfold fo;exact ZMod.val_natCast_of_lt (by omega)
  rw[mem_insert,Finset.mem_singleton];rcases le_total j'.val (2*m-1-j'.val) with h | h
  . left;rw[h3,min_eq_left h,Nat.add_sub_cancel_left,ZMod.natCast_zmod_val]
  . right;rw[h3,min_eq_right h,Nat.add_sub_cancel_left,show 2*m-1-(2*m-1-j'.val)=j'.val by omega,ZMod.natCast_zmod_val]
 calc _<=∑ _j'∈univ.filter (fun j'=>fo L (lo L M c) m j'=b),gg (T/16)/(2*m:ℕ):=by
       refine sum_le_sum fun j' _=>?_
       refine(cg_le (2*m) s j j').trans (div_le_div_of_nonneg_right hth (Nat.cast_nonneg _))
  _<=2*(gg (T/16)/(2*m:ℕ)):=by
   rw[sum_const,nsmul_eq_mul];refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (div_nonneg (gg_pos (by positivity)).le (Nat.cast_nonneg _))
  _=gg (T/16)/m:=by push_cast;field_simp
  _<=_:=by
   rw[div_le_div_iff₀ hmp hLp];have:=mul_le_mul_of_nonneg_left m1' (gg_pos (show 0<T/16 by positivity)).le
   linarith
lemma kap (hL:3<=L) (hML:2*M<=L) {T s:ℝ} (hT:0<T) (hs:T*(L:ℝ)^2<=s) (x y:Xt L) :
  hk (G1 (be L M)) s x y<=(2*M*gg (T/16)/L)^3:=by
 have hs0:0<=s:=le_trans (by positivity) hs
 rw[G1b_eq L M hL,prod_kernel (stp L M) 3 s x y]
 calc _<=∏ _d:Fin 3,2*M*gg (T/16)/L:=prod_le_prod₀ (fun d _=>hk_nonneg _ (gen_off _) hs0 _ _) fun d _=>iker L M hL hML hT hs _ _
  _=_:=by simp[div_pow]
lemma Ln_card (hML:2*M<=L) (c:ℕ):((Ln L M c).card:ℝ)<=2*L/M:=by
 have hMp:(0:ℝ)<M:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
 have b1:=lo_bd L M c
 have b2:=lo_bd L M (c+1)
 have ec:(c+1)*L=c*L+L:=by ring
 rw[ec]at b2;have h1:(Ln L M c).card<=lo L M (c+1)-lo L M c:=by
  rw[<-Nat.card_Ico];refine Finset.card_le_card_of_injOn (fun a=>a.val) (fun a ha=>?_) fun a _ b _ h=>ZMod.val_injective L h
  have:=(blk_iff L M a.val c).mp (mem_filter.mp ha).2
  exact mem_coe.mpr (mem_Ico.mpr this)
 rw[le_div_iff₀ hMp];have h2:=Nat.mul_le_mul_right M h1
 rw[Nat.sub_mul]at h2;have h3:(Ln L M c).card*M<=2*L:=by omega
 exact_mod_cast h3
lemma Bk_up (hML:2*M<=L) (B:Fin 3->Fin M):((Bk L M B).card:ℝ)<=(2*L/M)^3:=by
 have e:Bk L M B=Fintype.piFinset fun i=>Ln L M (B i).val:=by
  ext x;simp only[Bk,Ln,mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
  constructor
  . intro h i;exact congrArg Fin.val (congrFun h i)
  . intro h;funext i;exact Fin.ext (h i)
 rw[e,Fintype.card_piFinset];push_cast
 calc _<=∏ _i:Fin 3,(2*(L:ℝ)/M):=prod_le_prod₀ (fun _ _=>Nat.cast_nonneg _) fun i _=>Ln_card L M hML _
  _=_:=by simp[div_pow]
lemma Bk_lo (hML:2*M<=L) (B:Fin 3->Fin M):((L:ℝ)/(2*M))^3<=(Bk L M B).card:=by
 have hM:=Nat.pos_of_ne_zero (NeZero.ne M)
 have hMp:(0:ℝ)<M:=by exact_mod_cast hM
 have h1:((L/M:ℕ):ℝ)^3<=(Bk L M B).card:=by exact_mod_cast Bk_card L M B
 refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 3) h1
 rw[div_le_iff₀ (by positivity)]
 have h2:=Nat.lt_div_mul_add (a:=L) hM
 have h3:2<=L/M:=(Nat.le_div_iff_mul_le hM).mpr hML
 have h4:L<=(L/M)*(2*M):=by nlinarith
 exact_mod_cast h4
end kern
open Matrix FDD FME
section abs
variable {X ι:Type} [Fintype X] [DecidableEq X] [DecidableEq ι] {r:ℕ}
noncomputable def Pc (p:Wd X r->Prop):Matrix (Wd X r) (Wd X r) ℝ:=@Pj X _ r p (Classical.decPred p)
lemma Pc_tr (p:Wd X r->Prop):(Pc p)ᵀ=Pc p:=diagonal_transpose _
lemma Pc_sq (p:Wd X r->Prop):Pc p*Pc p=Pc p:=@Pj_sq _ _ _ _ p (Classical.decPred p)
lemma Pc_inv (p:Wd X r->Prop) (σ:Perm X) (h:∀ w,p (w∘σ)↔p w):Inv σ (Pc p):=@Pj_inv _ _ _ _ p (Classical.decPred p) σ h
lemma Pc_vec (p:Wd X r->Prop) (x:Wd X r->ℝ):Pc p*ᵥx=x↔∀ w,x w≠0->p w:=@Pj_vec _ _ _ _ p (Classical.decPred p) x
lemma Pc_trace (p:Wd X r->Prop) [DecidablePred p] (M:Matrix (Wd X r) (Wd X r) ℝ):trace (Pc p*M)=∑ w,if p w then M w w else 0:=by
 rw[<-sum_filter,<-Pj_trace];unfold Pc;congr
lemma Pc_app (p:Wd X r->Prop) (x:Wd X r->ℝ) (v:Wd X r) (hv:p v):(Pc p*ᵥx) v=x v:=by
 unfold Pc Pj;rw[mulVec_diagonal,ite_eq_left hv,one_mul]
variable {I:Type} [Fintype I] (τ:I->Perm X) (hτ:∀ i,∃ a b,τ i=swap a b) (b:X->ι) (hb:∀ i x,b (τ i x)=b x)
 (z:ι->Fin (r+1)) (m:ι->Fin (r+1)->ℕ)
noncomputable def Sn:Matrix (Wd X r) (Wd X r) ℝ:=Pc fun w=>cnt b w=m
include hb in
lemma Sn_comm:GW r τ*Sn b m=Sn b m*GW r τ:=
 inv_comm τ _ fun i=>Pc_inv _ _ fun w=>by rw[cnt_inv b _ (hb i)]
include hb in
lemma KW_comm:GW r τ*KW r b=KW r b*GW r τ:=inv_comm τ _ fun i=>KW_inv b _ (hb i)
include hτ hb in
lemma wproj {w:ℝ} {W:ℕ->Matrix (Wd X r) (Wd X r) ℝ} {N:ℕ} (hW:Win (KW r b) w W N) (J:ℕ)
  (p:Wd X r->Prop) (hp:∀ σ:Perm X,(∀ x,b (σ x)=b x)->∀ w,p (w∘σ)↔p w)
  (hl:∀ (f:Wd X r->ℝ) (κ:ℝ),f≠0->(∀ w,f w≠0->cnt b w=m)->KW r b*ᵥf=κ•f->κ<(J+1)*w->∃ v,p v∧co b z f v≠0) (s:ℝ) :
  trace (Sn b m*W J*hk (GW r τ) s)<=trace (Pc p*hk (GW r τ) s):=by
 have hKK:=KW_comm (r:=r) τ b hb
 have hAW:=hW.comm (GW r τ) hKK J
 have hAS:=Sn_comm τ b hb m
 have hKS:KW r b*Sn b m=Sn b m*KW r b:=Sn_comm (bs b) b (bs_pres b) m
 have hSW:Sn b m*W J=W J*Sn b m:=hW.comm _ hKS.symm J
 have hKP:KW r b*Pc p=Pc p*KW r b:=inv_comm (bs b) _ fun q=>Pc_inv _ _ (hp _ (bs_pres b q))
 refine tr_proj (GW r τ) (TT b z) (Sn b m*W J) (Pc p) (GW_tr τ hτ) (inv_comm τ _ fun i=>TT_inv b z _ (hb i)) ?_
  (inv_comm τ _ fun i=>Pc_inv _ _ (hp _ (hb i))) ?_ ?_ (Pc_tr p) (Pc_sq p) ?_ s
 . rw[<-ma,hAS,ma,hAW,<-ma]
 . rw[transpose_mul,hW.tr,show (Sn b m)ᵀ=Sn b m from Pc_tr _,hSW]
 . calc Sn b m*W J*(Sn b m*W J)=Sn b m*(W J*Sn b m)*W J:=by simp only[ma]
    _=(Sn b m*Sn b m)*(W J*W J):=by rw[<-hSW];simp only[ma]
    _=_:=by rw[hW.sq,show Sn b m*Sn b m=Sn b m from Pc_sq _]
 . intro x hx hD
   by_contra hx0
   have h1:W J*ᵥx=x:=by
    conv_lhs=>rw[<-hx]
    rw[mulVec_mulVec,hSW,<-ma,hW.sq,<-hSW,hx]
   have h2:Sn b m*ᵥx=x:=by
    conv_lhs=>rw[<-hx]
    rw[mulVec_mulVec,<-ma,show Sn b m*Sn b m=Sn b m from Pc_sq _,hx]
   obtain⟨y,κ,hy0,hy1,hy2,hy3,hy4⟩:=hW.eig (Pc p*(TT b z)ᵀ)
    (by rw[ma,TK b z,<-ma,<-hKP,ma]) J x h1 (by rw[<-mulVec_mulVec];exact hD) hx0
   have hy5:=hy4 _ hKS.symm h2
   obtain⟨v,hv1,hv2⟩:=hl y κ hy0 ((Pc_vec _ _).mp hy5) hy1 hy2
   apply hv2
   have:=congrFun hy3 v
   rw[<-mulVec_mulVec,Pc_app p _ v hv1]at this;exact this
variable {I':Type} [Fintype I'] (τ':I'->Perm X) (hτ':∀ i,∃ a b,τ' i=swap a b) (hb':∀ i x,b (τ' i x)=b x)
include hτ hb hτ' hb' in
lemma wdec {w η:ℝ} {W:ℕ->Matrix (Wd X r) (Wd X r) ℝ} {N:ℕ} (hW:Win (KW r b) w W N) (hη:0<=η)
  (hc:∀ x,x ⬝ᵥ (((1/2:ℝ)•GW r τ'+η•KW r b)*ᵥx)<=x ⬝ᵥ (GW r τ*ᵥx)) {β:ℝ} (hβ:0<=β) (J:ℕ) :
  trace (Sn b m*W J*hk (GW r τ) β)<=exp (-(η*β)*(J*w))*trace (Sn b m*W J*hk (GW r τ') (β/2)):=by
 have hKS:KW r b*Sn b m=Sn b m*KW r b:=Sn_comm (bs b) b (bs_pres b) m
 have hSW:Sn b m*W J=W J*Sn b m:=hW.comm _ hKS.symm J
 have hKW:KW r b*W J=W J*KW r b:=hW.comm _ rfl J
 have sS:(Sn b m)ᵀ=Sn b m:=Pc_tr _
 have qS:Sn b m*Sn b m=Sn b m:=Pc_sq _
 have cm:∀ B,B*Sn b m=Sn b m*B->B*W J=W J*B->B*(Sn b m*W J)=(Sn b m*W J)*B:=by
  intro B h1 h2;rw[<-ma,h1,ma,h2,<-ma]
 have c1:=cm _ (Sn_comm τ b hb m) (hW.comm _ (KW_comm τ b hb) J)
 have c2:=cm _ (Sn_comm τ' b hb' m) (hW.comm _ (KW_comm τ' b hb') J)
 have c3:=cm _ hKS hKW
 have t1:(KW r b)ᵀ=KW r b:=GW_tr _ (bs_sw b)
 have h1:=tr_cmp (GW r τ) ((1/2:ℝ)•GW r τ'+η•KW r b) (Sn b m*W J) (GW_tr τ hτ)
  (by rw[transpose_add,transpose_smul,transpose_smul,GW_tr τ' hτ',t1])
  (by rw[transpose_mul,hW.tr,sS,hSW])
  (by
   calc Sn b m*W J*(Sn b m*W J)=Sn b m*(W J*Sn b m)*W J:=by simp only[ma]
    _=(Sn b m*Sn b m)*(W J*W J):=by rw[<-hSW];simp only[ma]
    _=_:=by rw[hW.sq,qS])
  c1 (by rw[Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,c2,c3])
  (GW_psd τ hτ) (fun x=>by
   rw[add_mulVec,dotProduct_add,smul_mulVec,smul_mulVec,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul];have a1:=GW_psd τ' hτ' x
   have a2:0<=x ⬝ᵥ (KW r b*ᵥx):=GW_psd _ (bs_sw b) x
   have:=mul_nonneg hη a2
   linarith) hc hβ
 refine h1.trans ?_
 rw[hk_add _ _ (KW_comm τ' b hb')];obtain⟨E,hE⟩:∃ E,E=hk (GW r τ') (1/2*β):=⟨_,rfl⟩
 have hEW:E*W J=W J*E:=by rw[hE];exact hk_inter _ _ _ (hW.comm _ (KW_comm τ' b hb') J) _
 have hES:E*Sn b m=Sn b m*E:=by rw[hE];exact hk_inter _ _ _ (Sn_comm τ' b hb' m) _
 rw[show β/2=1/2*β by ring,<-hE]
 have h2:=hW.dec (Sn b m*E) (fun x=>by
  have e:Sn b m*E=(Sn b m*hk (GW r τ') (1/2*β/2))*(Sn b m*hk (GW r τ') (1/2*β/2))ᵀ:=by
   have h3:hk (GW r τ') (1/2*β/2)*Sn b m=Sn b m*hk (GW r τ') (1/2*β/2):=hk_inter _ _ _ (Sn_comm τ' b hb' m) _
   rw[transpose_mul,sS,hk_transpose _ (GW_tr τ' hτ'),ma,<-ma (hk (GW r τ') (1/2*β/2)),<-hk_plus,
    show 1/2*β/2+1/2*β/2=1/2*β by ring,<-hE,hES,<-ma,qS]
  rw[e,quad_tr];exact sum_nonneg fun _ _=>mul_self_nonneg _) J (η*β) (mul_nonneg hη hβ)
 have e1:Sn b m*W J*(E*hk (KW r b) (η*β))=Sn b m*E*(W J*hk (KW r b) (η*β)):=by
  calc _=Sn b m*(W J*E)*hk (KW r b) (η*β):=by simp only[ma]
   _=_:=by rw[<-hEW];simp only[ma]
 have e2:Sn b m*W J*E=Sn b m*E*W J:=by rw[ma,<-hEW,ma]
 rw[e1,e2];exact h2
lemma cnt_sum (w:Wd X r) (B:ι):∑ c,cnt b w B c=(univ.filter fun x=>b x=B).card:=by
 rw[Finset.card_eq_sum_card_fiberwise (f:=w) (t:=univ) fun _ _=>mem_coe.mpr (mem_univ _)]
 refine sum_congr rfl fun c _=>?_
 unfold cnt;congr 1;ext x;simp
include hτ hb hτ' hb' in
theorem wsum {v0 η:ℝ} (hv0:0<v0) (hη:0<=η)
  (hc:∀ x,x ⬝ᵥ (((1/2:ℝ)•GW r τ'+η•KW r b)*ᵥx)<=x ⬝ᵥ (GW r τ*ᵥx)) {β:ℝ} (hβ:0<=β)
  (hz:∀ B c,m B c<=m B (z B)) (hB:∀ x,v0*(r+1)<=(univ.filter fun y=>b y=b x).card)
  (G:ℕ->ℝ) (hG:∀ J,trace (Pc (fun w:Wd X r=>(nz b z w).card<=J)*hk (GW r τ') (β/2))<=G J) {C:ℝ} (hC0:0<=C)
  (hC:∀ N,∑ J∈Finset.range N,exp (-(η*β*v0)*J)*G J<=C) :
  trace (Sn b m*hk (GW r τ) β)<=C:=by
 classical
 by_cases hex:∃ w:Wd X r,cnt b w=m
 swap
 . push Not at hex
   unfold Sn;rw[Pc_trace,sum_eq_zero fun w _=>by rw[ite_eq_right (hex w)]]
   exact hC0
 obtain⟨w1,hw1⟩:=hex
 have hv:∀ x,v0<=m (b x) (z (b x)):=by
  intro x;have h1:=cnt_sum b w1 (b x)
  rw[hw1]at h1;have h2:∑ c,m (b x) c<=(r+1)*m (b x) (z (b x)):=by
   refine(sum_le_card_nsmul _ _ _ fun c _=>hz (b x) c).trans (le_of_eq (by simp))
  rw[h1]at h2;have h3:=(hB x).trans (by exact_mod_cast h2:_<=((r:ℝ)+1)*m (b x) (z (b x)))
  have h4:(0:ℝ)<r+1:=by positivity
  rw[mul_comm]at h3;exact le_of_mul_le_mul_left h3 h4
 obtain⟨W,N,hW⟩:=win (KW r b) (GW_tr _ (bs_sw b)) (GW_psd _ (bs_sw b)) hv0
 have e:Sn b m*hk (GW r τ) β=∑ J∈Finset.range N,Sn b m*W J*hk (GW r τ) β:=by
  rw[<-sum_mul,<-mul_sum,hW.one,mul_one]
 rw[e,trace_sum];refine(sum_le_sum fun J _=>?_).trans (hC N)
 refine(wdec τ hτ b hb m τ' hτ' hb' hW hη hc hβ J).trans ?_
 rw[show -(η*β)*(J*v0)=-(η*β*v0)*J by ring]
 refine mul_le_mul_of_nonneg_left (le_trans ?_ (hG J)) (exp_pos _).le
 refine wproj τ' hτ' b hb' z m hW J _ (fun σ hσ w=>by rw[nz_inv b z σ hσ]) (fun f κ hf0 hf hκ hlt=>?_) _
 obtain⟨v,hv1,hv2⟩:=level b z m f hf hf0 κ hκ v0 hv
 refine⟨v,?_,hv1⟩
 have h3:v0*(nz b z v).card<v0*(J+1):=by linarith
 have h4:=lt_of_mul_lt_mul_left h3 hv0.le
 exact Nat.lt_succ_iff.mp (by exact_mod_cast h4)
include hb hτ in
lemma nz_im (w:Wd X r) (i:I):nz b z (w∘τ i)=(nz b z w).image (τ i):=by
 obtain⟨a,c,h⟩:=hτ i
 have hi:∀ x,τ i (τ i x)=x:=by intro x;rw[h];simp
 ext x;simp only[nz,mem_filter,mem_univ,true_and,mem_image,Function.comp]
 constructor
 . intro hx;exact⟨τ i x,by rw[hb];exact hx,hi x⟩
 . rintro⟨y,hy,rfl⟩;rw[hi,hb];exact hy
lemma nz_card (S:Finset X):(univ.filter fun w:Wd X r=>nz b z w=S).card=r^S.card:=by
 have e:(univ.filter fun w:Wd X r=>nz b z w=S) =
   Fintype.piFinset fun x=>if x∈S then univ.erase (z (b x)) else {z (b x)}:=by
  ext w;simp only[mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
  constructor
  . rintro rfl x
    by_cases h:w x=z (b x) <;> simp[nz,h]
  . intro h
    ext x;have:=h x
    by_cases hx:x∈S
    . simp only[hx,ite_true,mem_erase,mem_univ,and_true]at this
      simp[nz,hx,this]
    . simp only[hx,ite_false,Finset.mem_singleton]at this
      simp[nz,hx,this]
 rw[e,Fintype.card_piFinset];have:∀ x,(if x∈S then univ.erase (z (b x)) else {z (b x)}).card=if x∈S then r else 1:=by
  intro x;split_ifs <;> simp
 rw[prod_congr rfl fun x _=>this x,Finset.prod_ite]
 simp
include hτ hb in
theorem nztr {s κ:ℝ} (hs:0<=s) (hκ0:0<=κ) (hκ:∀ x y,hk (G1 τ) s x y<=κ) (J:ℕ) :
  trace (Pc (fun w:Wd X r=>(nz b z w).card<=J)*hk (GW r τ) s)<=(1+3*r*(Fintype.card X)*κ)^J:=by
 classical
 have h1:∀ w:Wd X r,hk (GW r τ) s w w<=hk (GF τ) s (nz b z w) (nz b z w):=by
  intro w;have h:=lump (fun i (w:Wd X r)=>w∘τ i) (fun i (A:Finset X)=>A.image (τ i)) (nz b z)
   (fun f w=>sum_congr rfl fun i _=>by rw[nz_im τ hτ b hb z]) s w (nz b z w)
  refine le_trans ?_ (le_of_eq h)
  have:=Finset.single_le_sum (f:=fun j':Wd X r=>if nz b z j'=nz b z w then hk (GW r τ) s w j' else 0)
   (fun j' _=>by
    beta_reduce
    split_ifs
    . exact hk_nonneg _ (gen_off _) hs _ _
    . exact le_rfl) (mem_univ w)
  simp only[ite_true]at this;exact this
 have h2:∀ S:Finset X,hk (GF τ) s S S<=(S.card*κ)^S.card:=by
  intro S;have h:=lig τ hτ hs (fun x=>if x∈S then (1:ℝ) else 0) (fun x=>by split_ifs <;> norm_num) S
  have h3:hk (GF τ) s S S<=∑ C,hk (GF τ) s S C*∏ x∈C,(if x∈S then (1:ℝ) else 0):=by
   have:=Finset.single_le_sum (f:=fun C=>hk (GF τ) s S C*∏ x∈C,(if x∈S then (1:ℝ) else 0))
    (fun C _=>mul_nonneg (PF_nonneg τ hs _ _) (Finset.prod_nonneg fun x _=>by split_ifs <;> norm_num)) (mem_univ S)
   beta_reduce at this
   rwa [prod_congr rfl fun x hx=>ite_eq_left hx,Finset.prod_const_one,mul_one]at this
  refine h3.trans (h.trans ?_)
  rw[<-prod_const];refine prod_le_prod₀ (fun x _=>sum_nonneg fun y _=>mul_nonneg (P1_nonneg τ hs _ _) (by split_ifs <;> norm_num)) fun x _=>?_
  simp only[mul_ite,mul_one,mul_zero];rw[<-sum_filter];refine(sum_le_card_nsmul _ _ κ fun y _=>hκ x y).trans (le_of_eq ?_)
  rw[nsmul_eq_mul];congr 3;ext y;simp
 rw[Pc_trace]
 calc _<=∑ w:Wd X r,(fun S:Finset X=>if S.card<=J then (S.card*κ)^S.card else 0) (nz b z w):=by
       refine sum_le_sum fun w _=>?_
       beta_reduce
       split_ifs
       . exact(h1 w).trans (h2 _)
       . exact le_rfl
  _=∑ S:Finset X,(r:ℝ)^S.card*(if S.card<=J then (S.card*κ)^S.card else 0):=by
   rw[<-Finset.sum_fiberwise (g:=nz b z)]
   refine sum_congr rfl fun S _=>?_
   rw[sum_congr rfl fun w hw=>by rw[(mem_filter.mp hw).2],sum_const,nz_card,nsmul_eq_mul]
   push_cast;rfl
  _=∑ k∈Finset.range (Fintype.card X+1),((Fintype.card X).choose k:ℝ)*((r:ℝ)^k*(if k<=J then (k*κ)^k else 0)):=by
   have:=Finset.sum_powerset_apply_card (x:=(univ:Finset X)) (fun k=>(r:ℝ)^k*(if k<=J then (k*κ)^k else 0))
   rw[Finset.powerset_univ]at this;rw[this];simp only[nsmul_eq_mul,card_univ]
  _<=∑ k∈Finset.range (Fintype.card X+1),if k<=J then (3*r*(Fintype.card X)*κ)^k else 0:=by
   refine sum_le_sum fun k _=>?_
   split_ifs with hk
   swap
   . simp
   have a1:((Fintype.card X).choose k:ℝ)<=(Fintype.card X:ℝ)^k/k.factorial:=Nat.choose_le_pow_div k _
   have a2:(k:ℝ)^k/k.factorial<=3^k:=by
    refine(Real.pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg _) k).trans ?_
    have:=pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_three.le k
    rwa [<-exp_nat_mul,mul_one]at this
   calc _<=(Fintype.card X:ℝ)^k/k.factorial*((r:ℝ)^k*(k*κ)^k):=mul_le_mul_of_nonneg_right a1 (by positivity)
    _=((k:ℝ)^k/k.factorial)*((r:ℝ)*(Fintype.card X)*κ)^k:=by simp only[mul_pow];ring
    _<=3^k*((r:ℝ)*(Fintype.card X)*κ)^k:=mul_le_mul_of_nonneg_right a2 (by positivity)
    _=_:=by rw[<-mul_pow];congr 1;ring
  _<=∑ k∈Finset.range (J+1),(3*r*(Fintype.card X)*κ)^k:=by
   rw[<-sum_filter];refine sum_le_sum_of_subset_of_nonneg (fun k hk=>?_) fun k _ _=>by positivity
   exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2)
  _<=_:=by
   rw[add_comm (1:ℝ),add_pow];refine sum_le_sum fun k hk=>?_
   have h3:(1:ℝ)<=J.choose k:=by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hk))
   rw[one_pow,mul_one];exact le_mul_of_one_le_right (by positivity) h3
lemma tables [Fintype ι] (M:Matrix (Wd X r) (Wd X r) ℝ) (hM:∀ w,0<=M w w) {C:ℝ} (hC:∀ m,trace (Sn b m*M)<=C) (J:ℕ) :
  trace (Pc (fun w:Wd X r=>(nz b z w).card<=J)*M)<=(J+1)^(Fintype.card ι*(r+1))*C:=by
 classical
 rw[Pc_trace];let 𝒯:=(univ.filter fun w:Wd X r=>(nz b z w).card<=J).image (cnt b)
 have hC0:0<=C:=by
  refine le_trans ?_ (hC 0)
  unfold Sn;rw[Pc_trace];refine sum_nonneg fun w _=>?_
  split_ifs
  . exact hM w
  . exact le_rfl
 have h1:∑ w,(if (nz b z w).card<=J then M w w else 0)<=∑ a∈𝒯,trace (Sn b a*M):=by
  rw[<-sum_filter,<-Finset.sum_fiberwise_of_maps_to (t:=𝒯) (g:=cnt b) fun w hw=>Finset.mem_image_of_mem _ hw]
  refine sum_le_sum fun a _=>?_
  unfold Sn;rw[Pc_trace,<-sum_filter (s:=univ) (p:=fun w=>cnt b w=a)]
  refine sum_le_sum_of_subset_of_nonneg (fun w hw=>?_) fun w _ _=>hM w
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩
 refine h1.trans ((sum_le_card_nsmul _ _ C fun a _=>hC a).trans ?_)
 rw[nsmul_eq_mul];refine mul_le_mul_of_nonneg_right ?_ hC0
 let ψ:(ι->Fin (r+1)->ℕ)->(ι × Fin (r+1)->ℕ):=fun a q=>if q.2=z q.1 then 0 else a q.1 q.2
 have h2:𝒯.card<=(Fintype.piFinset fun _:ι × Fin (r+1)=>Finset.range (J+1)).card:=by
  refine Finset.card_le_card_of_injOn ψ ?_ ?_
  . intro a ha
    obtain⟨w,hw,rfl⟩:=mem_image.mp (mem_coe.mp ha)
    have hw:=(mem_filter.mp hw).2
    refine mem_coe.mpr (Fintype.mem_piFinset.mpr fun q=>mem_range.mpr ?_)
    simp only[ψ];split_ifs with hq
    . omega
    . refine Nat.lt_succ_of_le (le_trans (card_le_card fun x hx=>?_) hw)
      obtain⟨-,hx1,hx2⟩:=mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw[hx1,hx2];exact hq
  . intro a ha a' ha' h
    obtain⟨w,-,rfl⟩:=mem_image.mp (mem_coe.mp ha)
    obtain⟨w',-,rfl⟩:=mem_image.mp (mem_coe.mp ha')
    have h3:∀ B c,c≠z B->cnt b w B c=cnt b w' B c:=by
     intro B c hc;have:=congrFun h (B,c)
     simp only[ψ]at this;rwa [ite_eq_right hc,ite_eq_right hc]at this
    funext B c
    by_cases hc:c=z B
    . subst hc
      have e1:=cnt_sum b w B
      have e2:=cnt_sum b w' B
      rw[<-Finset.add_sum_erase _ _ (mem_univ (z B))]at e1 e2;have e3:=sum_congr (rfl:univ.erase (z B)=_) fun c hc=>h3 B c (ne_of_mem_erase hc)
      rw[e3]at e1;exact Nat.add_right_cancel (e1.trans e2.symm)
    . exact h3 B c hc
 rw[Fintype.card_piFinset]at h2;simp only[Finset.card_range,prod_const,card_univ,Fintype.card_prod,Fintype.card_fin]at h2;exact_mod_cast h2
end abs
section unifb
variable (r:ℕ)
theorem stepA {T:ℝ} (hT:0<T):∃ M:ℕ,0<M∧∀ (L:ℕ) [NeZero L] [NeZero M],3<=L->2*M<=L->∀ β,T*(L:ℝ)^2<=β ->
  ∀ m:(Fin 3->Fin M)->Fin (r+1)->ℕ,trace (Sn (bi L M) m*hk (GW r (be L M)) β)<=2:=by
 obtain⟨g,hg⟩:∃ g,g=gg (T/2/16):=⟨_,rfl⟩
 have hg0:0<g:=hg ▸ gg_pos (by positivity)
 obtain⟨a,ha⟩:∃ a:ℝ,a=T/(18432*(r+1)):=⟨_,rfl⟩
 have ha0:0<a:=by rw[ha];positivity
 obtain⟨q,hq⟩:∃ q:ℝ,q=24*r*g^3:=⟨_,rfl⟩
 have hq0:0<=q:=by rw[hq];positivity
 obtain⟨M,hM⟩:=exists_nat_gt (4*(1+q)/a^2+1)
 have hM1:(1:ℝ)<M:=lt_of_le_of_lt (by linarith[show 0<=4*(1+q)/a^2 by positivity]) hM
 have hMp:(0:ℝ)<M:=by linarith
 have hsm:(1+q*(M:ℝ)^3)*exp (-(a*(M:ℝ)^2))<=1/2:=by
  have h1:=Real.quadratic_le_exp_of_nonneg (show 0<=a*(M:ℝ)^2 by positivity)
  have h2:4*(1+q)/a^2<=M:=by linarith
  rw[div_le_iff₀ (by positivity)]at h2
  rw[Real.exp_neg,<-div_eq_mul_inv,div_le_iff₀ (exp_pos _)];have h3:(1:ℝ)<=(M:ℝ)^3:=one_le_pow₀ hM1.le
  have h4:=mul_le_mul_of_nonneg_right h2 (show (0:ℝ)<=(M:ℝ)^3 by positivity)
  have h5:0<=a*(M:ℝ)^2:=by positivity
  nlinarith
 refine⟨M,by exact_mod_cast hMp,?_⟩
 intro L _ _ hL hML β hβ m
 classical
 have hLp:(0:ℝ)<L:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
 have hβ0:0<β:=lt_of_lt_of_le (by positivity) hβ
 choose z hz using fun B:Fin 3->Fin M=>Finite.exists_max (m B)
 obtain⟨η,hη⟩:∃ η:ℝ,η=1/(72*(2*L/M)^2*(2*L/M)^3):=⟨_,rfl⟩
 have hη0:0<η:=by rw[hη];positivity
 obtain⟨v0,hv0⟩:∃ v0:ℝ,v0=((L:ℝ)/(2*M))^3/(r+1):=⟨_,rfl⟩
 have hv0p:0<v0:=by rw[hv0];positivity
 obtain⟨κ,hκ⟩:∃ κ:ℝ,κ=(2*M*g/L)^3:=⟨_,rfl⟩
 have hκ0:0<=κ:=by rw[hκ];positivity
 have hQ:3*(r:ℝ)*(Fintype.card (Xt L))*κ=q*(M:ℝ)^3:=by
  have hV:(Fintype.card (Xt L):ℝ)=(L:ℝ)^3:=by rw[cardT];push_cast;ring
  rw[hV,hκ,hq];field_simp;ring
 have hexp:a*(M:ℝ)^2<=η*β*v0:=by
  have:η*(T*(L:ℝ)^2)*v0=a*(M:ℝ)^2:=by rw[hη,hv0,ha];field_simp;ring
  rw[<-this];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ hη0.le) hv0p.le
 refine wsum (be L M) (be_sw L M) (bi L M) (be_pres L M) z m (be L M) (be_sw L M) (be_pres L M) hv0p hη0.le ?_ hβ0.le hz ?_
  (fun J=>(1+q*(M:ℝ)^3)^J) (fun J=>?_) (by norm_num) (fun N=>?_)
 . intro x
   have h1:=cmpK L M x (Ln_card L M hML) (Bk_up L M hML)
   rw[add_mulVec,dotProduct_add,smul_mulVec,smul_mulVec,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul];have h2:=mul_le_mul_of_nonneg_left h1 hη0.le
   have h3:η*(36*(2*L/M:ℝ)^2*(2*L/M)^3*(x ⬝ᵥ (GW r (be L M)*ᵥx)))=1/2*(x ⬝ᵥ (GW r (be L M)*ᵥx)):=by
    rw[hη];field_simp;ring
   rw[h3]at h2;linarith
 . intro x
   have h1:=Bk_lo L M hML (bi L M x)
   have:v0*(r+1)=((L:ℝ)/(2*M))^3:=by rw[hv0];field_simp
   rw[this];exact h1
 . have:=nztr (r:=r) (be L M) (be_sw L M) (bi L M) (be_pres L M) z (s:=β/2) (κ:=κ) (by positivity) hκ0
    (fun x y=>by rw[hκ,hg];exact kap L M hL hML (by positivity) (by linarith) x y) J
   rwa [hQ]at this
 . have h1:∀ J:ℕ,exp (-(η*β*v0)*J)*(1+q*(M:ℝ)^3)^J<=(1/2:ℝ)^J:=by
    intro J;have h2:exp (-(η*β*v0)*J)=exp (-(η*β*v0))^J:=by rw[<-exp_nat_mul];congr 1;ring
    rw[h2,<-mul_pow];refine pow_le_pow_left₀ (by positivity) (le_trans ?_ hsm) J
    rw[mul_comm];exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
   refine(sum_le_sum fun J _=>h1 J).trans ?_
   have h3:=(summable_geometric_two).sum_le_tsum (Finset.range N) fun _ _=>by positivity
   rwa [tsum_geometric_two]at h3
variable (L:ℕ) [NeZero L]
lemma gl_card (x:Xt L):(univ.filter fun y:Xt L=>bi L 1 y=bi L 1 x).card=L^3:=by
 rw[Finset.filter_true_of_mem fun y _=>Subsingleton.elim _ _,card_univ,cardT]
lemma glcmp (M:ℕ) [NeZero M] (x:Wd (Xt L) r->ℝ) :
  x ⬝ᵥ (((1/2:ℝ)•GW r (be L M)+(1/(72*(L:ℝ)^2*(L:ℝ)^3))•KW r (bi L 1))*ᵥx)<=x ⬝ᵥ (GW r (FSM.tau L)*ᵥx):=by
 have hLp:(0:ℝ)<L:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
 have h0:∀ M:ℕ,[NeZero M]->x ⬝ᵥ (GW r (be L M)*ᵥx)<=x ⬝ᵥ (GW r (FSM.tau L)*ᵥx):=by
  intro M _;rw[GW_quad _ (be_sw L M),GW_quad _ tau_sw];exact mul_le_mul_of_nonneg_left (sum_le_sum fun e _=>Ee_be_le L M x e) (by norm_num)
 have h1:=cmpK L 1 x (ℓ:=L) (v:=(L:ℝ)^3) (fun c=>by
  have:=card_le_univ (Ln L 1 c)
  rw[ZMod.card]at this;exact_mod_cast this) (fun B=>by
  have:=card_le_univ (Bk L 1 B)
  rw[cardT]at this;exact_mod_cast this)
 rw[add_mulVec,dotProduct_add,smul_mulVec,smul_mulVec,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul];have h2:=h1.trans (mul_le_mul_of_nonneg_left (h0 1) (by positivity:0<=36*(L:ℝ)^2*(L:ℝ)^3))
 have h3:=mul_le_mul_of_nonneg_left h2 (by positivity:0<=1/(72*(L:ℝ)^2*(L:ℝ)^3))
 have h4:1/(72*(L:ℝ)^2*(L:ℝ)^3)*(36*(L:ℝ)^2*(L:ℝ)^3*(x ⬝ᵥ (GW r (FSM.tau L)*ᵥx)))=1/2*(x ⬝ᵥ (GW r (FSM.tau L)*ᵥx)):=by
  field_simp;ring
 rw[h4]at h3;have:=h0 M
 linarith
noncomputable def FF (L:ℕ) [NeZero L] (m:(Fin 3->Fin 1)->Fin (r+1)->ℕ) (β:ℝ):ℝ:=trace (Sn (bi L 1) m*hk (GW r (FSM.tau L)) β)
lemma bi1 (σ:Perm (Xt L)) (x:Xt L):bi L 1 (σ x)=bi L 1 x:=Subsingleton.elim _ _
theorem ubound {T:ℝ} (hT:0<T):∃ (C:ℝ) (L0:ℕ),0<=C∧∀ (L:ℕ) [NeZero L],L0<=L->∀ β,T*(L:ℝ)^2<=β ->
  ∀ (m:(Fin 3->Fin 1)->Fin (r+1)->ℕ) (z:(Fin 3->Fin 1)->Fin (r+1)),(∀ B c,m B c<=m B (z B))->FF r L m β<=C:=by
 obtain⟨M,hM0,hM⟩:=stepA r (show 0<T/2 by positivity)
 haveI:NeZero M:=⟨hM0.ne'⟩
 obtain⟨c,hc⟩:∃ c:ℝ,c=T/(72*(r+1)):=⟨_,rfl⟩
 have hc0:0<c:=by rw[hc];positivity
 let p:=Fintype.card (Fin 3->Fin M)*(r+1)
 have hs:Summable fun J:ℕ=>exp (-c*J)*(((J:ℝ)+1)^p*2):=by
  have h1:=(summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul p hc0)
  refine(h1.mul_left (2*exp c)).congr fun J=>?_
  have:exp (-c*J)=exp c*exp (-c*((J+1:ℕ):ℝ)):=by rw[<-Real.exp_add];congr 1;push_cast;ring
  rw[this];push_cast;ring
 refine⟨∑' J:ℕ,exp (-c*J)*(((J:ℝ)+1)^p*2),max 3 (2*M),tsum_nonneg fun J=>by positivity,?_⟩
 intro L _ hL β hβ m z hz;have hLp:(0:ℝ)<L:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
 have hβ0:0<β:=lt_of_lt_of_le (by positivity) hβ
 have hL3:=(le_max_left _ _).trans hL
 have hLM:=(le_max_right _ _).trans hL
 let z0:(Fin 3->Fin M)->Fin (r+1):=fun _=>z default
 unfold FF;refine wsum (FSM.tau L) tau_sw (bi L 1) (fun i=>bi1 L _) z m (be L M) (be_sw L M) (fun i=>bi1 L _) (v0:=(L:ℝ)^3/(r+1))
  (by positivity) (by positivity) (glcmp r L M) hβ0.le hz ?_ (fun J=>((J:ℝ)+1)^p*2) (fun J=>?_) (tsum_nonneg fun J=>by positivity) (fun N=>?_)
 . intro x
   rw[gl_card];push_cast;field_simp;exact le_rfl
 . have h1:=tables (r:=r) (bi L M) z0 (hk (GW r (be L M)) (β/2)) (fun w=>hk_nonneg _ (gen_off _) (by positivity) _ _)
    (hM L hL3 hLM (β/2) (by linarith)) J
   have h2:∀ w:Wd (Xt L) r,nz (bi L 1) z w=nz (bi L M) z0 w:=by
    intro w;unfold nz;simp only[z0];refine filter_congr fun x _=>?_
    rw[Subsingleton.elim (bi L 1 x) default]
   simp only[h2];exact h1
 . refine le_trans (sum_le_sum fun J _=>?_) (hs.sum_le_tsum (Finset.range N) fun J _=>by positivity)
   refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity)
   have h3:c<=1/(72*(L:ℝ)^2*(L:ℝ)^3)*β*((L:ℝ)^3/(r+1)):=by
    have h4:c=1/(72*(L:ℝ)^2*(L:ℝ)^3)*(T*(L:ℝ)^2)*((L:ℝ)^3/(r+1)):=by rw[hc];field_simp
    rw[h4];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ (by positivity)) (by positivity)
   have:=mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) J)
   linarith
end unifb
open Matrix FDD FME
section one
variable {X ι:Type} [Fintype X] [DecidableEq X] [DecidableEq ι] [Subsingleton ι] {r:ℕ} (b:X->ι) (z a:Fin (r+1))
lemma cnt_upd (v:Wd X r) (y:X) (B:ι) (c d:Fin (r+1)) (hc:c≠v y) :
  cnt b (update v y d) B c=cnt b v B c+if c=d then 1 else 0:=by
 have hB:b y=B:=Subsingleton.elim _ _
 unfold cnt;split_ifs with h
 . subst h
   have:(univ.filter fun x=>b x=B∧update v y c x=c)=insert y (univ.filter fun x=>b x=B∧v x=c):=by
    ext x
    by_cases hx:x=y
    . subst hx;simp[hB]
    . simp[hx]
   rw[this,Finset.card_insert_of_notMem];intro h;exact hc (mem_filter.mp h).2.2.symm
 . congr 1
   ext x
   by_cases hx:x=y
   . subst hx
     simp only[mem_filter,mem_univ,true_and,Function.update_self]
     constructor
     . rintro⟨-,h1⟩;exact absurd h1.symm h
     . rintro⟨-,h1⟩;exact absurd h1.symm hc
   . simp[hx]
lemma tot_eq (w:Wd X r) (B:ι):∑ c,cnt b w B c=Fintype.card X:=by
 rw[cnt_sum,Finset.filter_true_of_mem fun x _=>Subsingleton.elim _ _,card_univ]
lemma sh (y:X) (G:Wd X r->ℝ):∑ w:Wd X r,(if w y=a then G w else 0)=∑ v:Wd X r,if v y=z then G (update v y a) else 0:=by
 rw[<-sum_filter,<-sum_filter];refine Finset.sum_bij' (fun w _=>update w y z) (fun v _=>update v y a) ?_ ?_ ?_ ?_ ?_
 . intro w _;simp
 . intro v _;simp
 . intro w hw
   have:=(mem_filter.mp hw).2
   simp[<-this]
 . intro v hv
   have:=(mem_filter.mp hv).2
   simp[<-this]
 . intro w hw
   have:=(mem_filter.mp hw).2
   simp[<-this]
noncomputable def up (x:Wd X r->ℝ) (w:Wd X r):ℝ:=∑ y,if w y=a then x (update w y z) else 0
lemma up_sq (x:Wd X r->ℝ):∑ w,up z a x w^2 =
  ∑ y,∑ y',∑ w:Wd X r,(if w y=a then (if w y'=a then x (update w y z)*x (update w y' z) else 0) else 0):=by
 have h:∀ w:Wd X r,up z a x w^2=∑ y,∑ y',(if w y=a then (if w y'=a then x (update w y z)*x (update w y' z) else 0) else 0):=by
  intro w;unfold up;rw[sq,Finset.sum_mul_sum];refine sum_congr rfl fun y _=>sum_congr rfl fun y' _=>?_
  split_ifs <;> simp
 rw[sum_congr rfl fun w _=>h w,sum_comm]
 refine sum_congr rfl fun y _=>?_
 rw[sum_comm]
lemma up_off (x:Wd X r->ℝ) (y y':X) (hy:y≠y') :
  ∑ w:Wd X r,(if w y=a then (if w y'=a then x (update w y z)*x (update w y' z) else 0) else 0) =
  ∑ w:Wd X r,(if w y=z then (if w y'=z then x (update w y a)*x (update w y' a) else 0) else 0):=by
 rw[sh z a y];have h1:∀ v:Wd X r,(if v y=z then (if (update v y a) y'=a then x (update (update v y a) y z) *
   x (update (update v y a) y' z) else 0) else 0) =
   if v y'=a then (if v y=z then x v*x (update (update v y a) y' z) else 0) else 0:=by
  intro v;rw[Function.update_of_ne hy.symm,Function.update_idem]
  by_cases h:v y=z
  . have:update v y z=v:=by rw[<-h];exact Function.update_eq_self _ _
    rw[this];simp[h]
  . simp[h]
 rw[sum_congr rfl fun v _=>h1 v,sh z a y']
 refine sum_congr rfl fun u _=>?_
 rw[Function.update_of_ne hy]
 by_cases h':u y'=z
 . have e:update (update (update u y' a) y a) y' z=update u y a:=by
    funext t
    by_cases h1:t=y'
    . subst h1;simp[hy.symm,h']
    . by_cases h2:t=y
      . subst h2;simp[hy]
      . simp[h1,h2]
   rw[e];simp only[h',ite_true];split_ifs
   . ring
   . rfl
 . simp[h']
lemma up_dia (x:Wd X r->ℝ) (y:X) :
  ∑ w:Wd X r,(if w y=a then (if w y=a then x (update w y z)*x (update w y z) else 0) else 0) =
  ∑ w:Wd X r,if w y=z then x w^2 else 0:=by
 rw[sh z a y];refine sum_congr rfl fun v _=>?_
 by_cases h:v y=z
 . have:update v y z=v:=by rw[<-h];exact Function.update_eq_self _ _
   simp[h,this,sq]
 . simp[h]
lemma up_comm (x:Wd X r->ℝ):∑ w,up z a x w^2-∑ y,∑ w:Wd X r,(if w y=z then x w^2 else 0) =
  ∑ w,up a z x w^2-∑ y,∑ w:Wd X r,(if w y=a then x w^2 else 0):=by
 rw[up_sq,up_sq,<-sum_sub_distrib,<-sum_sub_distrib];refine sum_congr rfl fun y _=>?_
 rw[<-Finset.add_sum_erase _ _ (mem_univ y),<-Finset.add_sum_erase _ _ (mem_univ y),up_dia,up_dia,add_sub_cancel_left,add_sub_cancel_left];exact sum_congr rfl fun y' hy'=>up_off z a x y y' (ne_of_mem_erase hy').symm
lemma pt_sum (x:Wd X r->ℝ) (n:Fin (r+1)->ℕ) (hx:∀ w,x w≠0->cnt b w=fun _=>n) (B:ι) (c:Fin (r+1)) :
  ∑ y,∑ w:Wd X r,(if w y=c then x w^2 else 0)=n c*∑ w,x w^2:=by
 rw[sum_comm,mul_sum];refine sum_congr rfl fun w _=>?_
 rw[<-sum_filter,sum_const,nsmul_eq_mul]
 by_cases h:x w=0
 . simp[h]
 . congr 2
   have:=congrFun (congrFun (hx w h) B) c
   rw[<-this];unfold cnt;congr 1;ext y;simp only[mem_filter,mem_univ,true_and];exact⟨fun h=>⟨Subsingleton.elim _ _,h⟩,fun h=>h.2⟩
noncomputable def UM:Matrix (Wd X r) (Wd X r) ℝ:=fun w v=>∑ y,if w y=a∧update w y z=v then 1 else 0
lemma UM_vec (x:Wd X r->ℝ):UM z a*ᵥx=up z a x:=by
 funext w
 simp only[mulVec,dotProduct,UM,up,sum_mul,ite_mul,one_mul,zero_mul];rw[sum_comm];refine sum_congr rfl fun y _=>?_
 by_cases h:w y=a <;> simp[h]
lemma UM_inv (σ:Perm X):Inv σ (UM (X:=X) (r:=r) z a):=by
 intro w v;unfold UM;refine Eq.trans ?_ (Equiv.sum_comp σ _)
 refine sum_congr rfl fun y _=>?_
 have e:update (w∘σ) y z=update w (σ y) z∘σ:=by
  funext t
  by_cases h:t=y
  . subst h;simp
  . simp[h,σ.injective.ne h]
 have e2:(update w (σ y) z∘σ=v∘σ)=(update w (σ y) z=v):=propext σ.surjective.injective_comp_right.eq_iff
 simp only[e,e2];rfl
variable {I:Type} [Fintype I] (τ:I->Perm X) (hτ:∀ i,∃ a b,τ i=swap a b)
include hτ in
lemma mono1 (haz:a≠z) (B:ι) (n n':Fin (r+1)->ℕ) (h1:n a<n z) (ha:n' a=n a+1) (hz:n' z+1=n z)
  (ho:∀ c,c≠a->c≠z->n' c=n c) (s:ℝ) :
  trace (Sn b (fun _=>n)*hk (GW r τ) s)<=trace (Sn b (fun _=>n')*hk (GW r τ) s):=by
 have hb:∀ i x,b (τ i x)=b x:=fun i x=>Subsingleton.elim _ _
 refine tr_proj (GW r τ) (UM z a)ᵀ (Sn b fun _=>n) (Sn b fun _=>n') (GW_tr τ hτ) ?_ (Sn_comm τ b hb _) (Sn_comm τ b hb _)
  (Pc_tr _) (Pc_sq _) (Pc_tr _) (Pc_sq _) ?_ s
 . have h:=inv_comm τ (UM z a) fun i=>UM_inv z a (τ i)
   have:=congrArg transpose h
   rw[transpose_mul,transpose_mul,GW_tr τ hτ]at this;exact this.symm
 . intro x hx hD
   rw[transpose_transpose,UM_vec]at hD;have hs:=(Pc_vec _ _).mp hx
   have hs':∀ w,up z a x w≠0->cnt b w=fun _=>n':=by
    intro w hw;obtain⟨y,-,hy⟩:=Finset.exists_ne_zero_of_sum_ne_zero hw
    by_cases hwy:w y=a
    swap
    . rw[ite_eq_right hwy]at hy;exact absurd rfl hy
    rw[ite_eq_left hwy]at hy;have h2:=hs _ hy
    have h3:∀ c,c≠a->cnt b w B c+(if c=z then 1 else 0)=n c:=fun c hc=>by
     rw[<-cnt_upd b w y B c z (by rw[hwy];exact hc),h2]
    have h4:=tot_eq b w B
    have h5:=tot_eq b (update w y z) B
    funext B' c
    rw[Subsingleton.elim B' B]
    by_cases hc:c=a
    . subst hc
      have h6:∑ d,(cnt b w B d+if d=z then 1 else 0)=∑ d,(cnt b (update w y z) B d+if d=c then 1 else 0):=by
       rw[sum_add_distrib,sum_add_distrib,h4,h5];simp
      rw[<-Finset.add_sum_erase _ _ (mem_univ c),<-Finset.add_sum_erase (univ) (fun d=>cnt b (update w y z) B d+if d=c then 1 else 0) (mem_univ c)]at h6
      have h7:∑ d∈univ.erase c,(cnt b w B d+if d=z then 1 else 0)=∑ d∈univ.erase c,(cnt b (update w y z) B d+if d=c then 1 else 0):=by
       refine sum_congr rfl fun d hd=>?_
       have hd:=ne_of_mem_erase hd
       rw[h3 d hd,h2,ite_eq_right hd];rfl
      rw[h7]at h6;have h8:=Nat.add_right_cancel h6
      rw[ite_eq_right haz,h2]at h8;simp only[ite_true]at h8;rw[ha];exact h8
    . have h6:=h3 c hc
      by_cases hcz:c=z
      . subst hcz
        simp only[ite_true]at h6;exact Nat.add_right_cancel (h6.trans hz.symm)
      . rw[ite_eq_right hcz]at h6
        rw[ho c hc hcz];exact h6
   have h0:up z a x=0:=by rw[<-(Pc_vec (fun w=>cnt b w=fun _=>n') (up z a x)).mpr hs'];exact hD
   have hc:=up_comm z a x
   rw[pt_sum b x n hs B,pt_sum b x n hs B,h0]at hc;have h2:0<=∑ w,up a z x w^2:=sum_nonneg fun _ _=>sq_nonneg _
   have h3:0<=∑ w,x w^2:=sum_nonneg fun _ _=>sq_nonneg _
   have h4:(n a:ℝ)+1<=n z:=by exact_mod_cast h1
   simp only[Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero]at hc;have h5:∑ w,x w^2=0:=by nlinarith
   funext w
   have:=(Finset.sum_eq_zero_iff_of_nonneg fun w _=>sq_nonneg (x w)).mp h5 w (mem_univ w)
   exact pow_eq_zero_iff (two_ne_zero) |>.mp this
include hτ in
lemma mono (B:ι) (n:Fin (r+1)->ℕ) (hz:∀ c,n c<=n z) (s:ℝ):∀ (k:ℕ) (n0:Fin (r+1)->ℕ),(∀ c,c≠z->n0 c<=n c) ->
  ∑ c,n0 c=∑ c,n c->n0 z=n z+k->trace (Sn b (fun _=>n0)*hk (GW r τ) s)<=trace (Sn b (fun _=>n)*hk (GW r τ) s):=by
 intro k
 induction k with
 | zero =>
  intro n0 h1 h2 h3;have:n0=n:=by
   funext c
   by_cases hc:c=z
   . rw[hc];exact h3
   . have h4:∀ c∈(univ:Finset (Fin (r+1))),n0 c<=n c:=fun c _=>by
      by_cases h:c=z
      . rw[h,h3];omega
      . exact h1 c h
     exact(Finset.sum_eq_sum_iff_of_le h4).mp h2 c (mem_univ c)
  rw[this]
 | succ k ih =>
  intro n0 h1 h2 h3;obtain⟨a,ha,hlt⟩:∃ a,a≠z∧n0 a<n a:=by
   by_contra h
   push Not at h
   have:∑ c,n c<∑ c,n0 c:=Finset.sum_lt_sum (fun c _=>by
    by_cases hc:c=z
    . rw[hc,h3];omega
    . exact h c hc) ⟨z,mem_univ _,by omega⟩
   omega
  let n1:Fin (r+1)->ℕ:=fun c=>if c=a then n0 a+1 else if c=z then n z+k else n0 c
  have e1:n1 a=n0 a+1:=by simp[n1]
  have e2:n1 z=n z+k:=by simp[n1,ha.symm]
  have e3:∀ c,c≠a->c≠z->n1 c=n0 c:=fun c h h'=>by simp[n1,h,h']
  refine(mono1 b z a τ hτ ha B n0 n1 (by have:=hz a;omega) e1 (by omega) e3 s).trans (ih n1 ?_ ?_ e2)
  . intro c hc
    by_cases hca:c=a
    . rw[hca,e1];exact hlt
    . rw[e3 c hca hc];exact h1 c hc
  . rw[<-h2,<-Finset.add_sum_erase _ n1 (mem_univ a),<-Finset.add_sum_erase _ n0 (mem_univ a),
     <-Finset.add_sum_erase _ n1 (mem_erase.mpr ⟨ha.symm,mem_univ z⟩),<-Finset.add_sum_erase _ n0 (mem_erase.mpr ⟨ha.symm,mem_univ z⟩),
     e1,e2,h3,sum_congr rfl fun c hc=>e3 c (ne_of_mem_erase (Finset.mem_of_mem_erase hc)) (ne_of_mem_erase hc)]
    ring
def nJ (V J:ℕ):Fin (r+1)->ℕ:=fun c=>if c=z then V-r*J else J
lemma nJ_sum (V J:ℕ) (h:r*J<=V):∑ c,nJ z V J c=V:=by
 rw[<-Finset.add_sum_erase _ _ (mem_univ z)];have:∑ c∈univ.erase z,nJ z V J c=r*J:=by
  rw[sum_congr rfl fun c hc=>show nJ z V J c=J by simp[nJ,ne_of_mem_erase hc]]
  simp
 rw[this];simp only[nJ,ite_true];omega
lemma nJ_uni (V J:ℕ) (n:Fin (r+1)->ℕ) (h:∑ c,n c=V) (hc:∀ c,c≠z->n c=J):n=nJ z V J:=by
 funext c
 by_cases h1:c=z
 . subst h1
   rw[<-Finset.add_sum_erase _ _ (mem_univ c)]at h;rw[sum_congr rfl fun d hd=>hc d (ne_of_mem_erase hd)]at h
   simp at h;simp only[nJ,ite_true];omega
 . rw[hc c h1];simp[nJ,h1]
lemma nJ_le (V J:ℕ) (n:Fin (r+1)->ℕ) (h:∑ c,n c=V) (hc:∀ c,c≠z->J<=n c):n z+r*J<=V:=by
 rw[<-Finset.add_sum_erase _ _ (mem_univ z)]at h;have h1:r*J<=(univ.erase z).sum n:=by
  simpa using Finset.card_nsmul_le_sum (univ.erase z) n J fun c hc'=>hc c (ne_of_mem_erase hc')
 have h2:n z+(univ.erase z).sum n=V:=h
 omega
include hτ in
lemma lowb (B:ι) (n:Fin (r+1)->ℕ) (hz:∀ c,n c<=n z) (hn:∑ c,n c=Fintype.card X) (J:ℕ) (hJ:∀ c,c≠z->J<=n c) (s:ℝ) :
  trace (Sn b (fun _=>nJ z (Fintype.card X) J)*hk (GW r τ) s)<=trace (Sn b (fun _=>n)*hk (GW r τ) s):=by
 have h1:=nJ_le z _ J n hn hJ
 refine mono b z τ hτ B n hz s (Fintype.card X-r*J-n z) _ (fun c hc=>?_) ?_ ?_
 . simp only[nJ,hc,ite_false];exact hJ c hc
 . rw[nJ_sum z _ _ (by omega),hn]
 . simp only[nJ,ite_true];omega
lemma climb (B:ι) (n:Fin (r+1)->ℕ) (f:Wd X r->ℝ) (hf:∀ w,f w≠0->cnt b w=fun _=>n) (J:ℕ) (hJ:∀ c,c≠z->J<=n c) :
  ∀ (k:ℕ) (v:Wd X r),co b (fun _=>z) f v≠0->(∀ c,c≠z->cnt b v B c<=J)->∑ c∈univ.erase z,(J-cnt b v B c)=k ->
   ∃ v',cnt b v'=(fun _=>nJ z (Fintype.card X) J)∧co b (fun _=>z) f v'≠0:=by
 intro k
 induction k with
 | zero =>
  intro v hv h1 h2;refine⟨v,?_,hv⟩
  funext B'
  rw[Subsingleton.elim B' B];refine nJ_uni z _ J _ (tot_eq b v B) fun c hc=>?_
  have:=Finset.sum_eq_zero_iff.mp h2 c (mem_erase.mpr ⟨hc,mem_univ c⟩)
  have:=h1 c hc
  omega
 | succ k ih =>
  intro v hv h1 h2;obtain⟨a,ha,hne⟩:=Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c∈univ.erase z,(J-cnt b v B c)≠0 by omega)
  have haz:=ne_of_mem_erase ha
  have hr:=raise b (fun _=>z) (fun _=>n) f hf v B a haz
  have hpos:(n a:ℝ)-cnt b v B a≠0:=by
   have:cnt b v B a<n a:=by have:=hJ a haz;omega
   have:(cnt b v B a:ℝ)<n a:=by exact_mod_cast this
   linarith
  obtain⟨y,hy,hy2⟩:=Finset.exists_ne_zero_of_sum_ne_zero (by rw[hr];exact mul_ne_zero hpos hv :
   ∑ y∈univ.filter (fun y=>b y=B∧v y=z),co b (fun _=>z) f (update v y a)≠0)
  have hvy:=(mem_filter.mp hy).2.2
  have hu:∀ c,c≠z->cnt b (update v y a) B c=cnt b v B c+if c=a then 1 else 0:=fun c hc =>
   cnt_upd b v y B c a (by rw[hvy];exact hc)
  refine ih (update v y a) hy2 (fun c hc=>?_) ?_
  . rw[hu c hc]
    split_ifs with h
    . subst h;omega
    . exact h1 c hc
  . rw[<-Finset.add_sum_erase _ _ ha]at h2 ⊢
    rw[hu a haz];simp only[ite_true];rw[sum_congr rfl fun c hc=>by
     rw[hu c (ne_of_mem_erase (Finset.mem_of_mem_erase hc)),ite_eq_right (ne_of_mem_erase hc)]]
    simp only[az];omega
include hτ in
lemma upb (B:ι) (n:Fin (r+1)->ℕ) (hz:∀ c,n c<=n z) (hn:∑ c,n c=Fintype.card X) (hX:0<Fintype.card X)
  {J:ℕ} (hJ0:0<J) (hJ:∀ c,c≠z->J<=n c) {η:ℝ} (hη:0<=η)
  (hc:∀ x,x ⬝ᵥ (((1/2:ℝ)•GW r τ+η•KW r b)*ᵥx)<=x ⬝ᵥ (GW r τ*ᵥx)) {β:ℝ} (hβ:0<=β) :
  trace (Sn b (fun _=>n)*hk (GW r τ) β)<=trace (Sn b (fun _=>nJ z (Fintype.card X) J)*hk (GW r τ) β) +
   exp (-(η*β*((Fintype.card X:ℝ)/(r+1)))*J)*trace (Sn b (fun _=>n)*hk (GW r τ) (β/2)):=by
 have hb:∀ i x,b (τ i x)=b x:=fun i x=>Subsingleton.elim _ _
 obtain⟨v0,hv0⟩:∃ v0:ℝ,v0=(Fintype.card X:ℝ)/(r+1):=⟨_,rfl⟩
 have hXp:(0:ℝ)<Fintype.card X:=by exact_mod_cast hX
 have hv0p:0<v0:=by rw[hv0];positivity
 have hJp:(0:ℝ)<J:=by exact_mod_cast hJ0
 rw[<-hv0];have hv:∀ x,v0<=(fun _:ι=>n) (b x) z:=by
  intro x;have:∑ c,n c<=(r+1)*n z:=(sum_le_card_nsmul _ _ _ fun c _=>hz c).trans (le_of_eq (by simp))
  rw[hn]at this;rw[hv0,div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast this
 obtain⟨W,N,hW⟩:=win (KW r b) (GW_tr _ (bs_sw b)) (GW_psd _ (bs_sw b)) (show 0<J*v0 by positivity)
 have e:∀ s,trace (Sn b (fun _=>n)*hk (GW r τ) s)=∑ I∈Finset.range N,trace (Sn b (fun _=>n)*W I*hk (GW r τ) s):=by
  intro s;rw[<-trace_sum,<-sum_mul,<-mul_sum,hW.one,mul_one]
 have hKS:KW r b*Sn b (fun _=>n)=Sn b (fun _=>n)*KW r b:=Sn_comm (bs b) b (bs_pres b) _
 have hnn:∀ I s,0<=trace (Sn b (fun _=>n)*W I*hk (GW r τ) s):=by
  intro I s;have hSW:Sn b (fun _=>n)*W I=W I*Sn b (fun _=>n):=hW.comm _ hKS.symm I
  refine tr_nonneg _ (GW_tr τ hτ) _ ?_ ?_ s
  . rw[transpose_mul,hW.tr,show (Sn b fun _=>n)ᵀ=Sn b fun _=>n from Pc_tr _,hSW]
  . calc Sn b (fun _=>n)*W I*(Sn b (fun _=>n)*W I)=Sn b (fun _=>n)*(W I*Sn b (fun _=>n))*W I:=by simp only[ma]
     _=(Sn b (fun _=>n)*Sn b (fun _=>n))*(W I*W I):=by rw[<-hSW];simp only[ma]
     _=_:=by rw[hW.sq,show Sn b (fun _=>n)*Sn b (fun _=>n)=Sn b (fun _=>n) from Pc_sq _]
 have h0:trace (Sn b (fun _=>n)*W 0*hk (GW r τ) β)<=trace (Sn b (fun _=>nJ z (Fintype.card X) J)*hk (GW r τ) β):=by
  refine wproj τ hτ b hb (fun _=>z) (fun _=>n) hW 0 (fun w=>cnt b w=fun _=>nJ z (Fintype.card X) J)
   (fun σ hσ w=>by rw[cnt_inv b σ hσ]) (fun f κ hf0 hf hκ hlt=>?_) β
  obtain⟨v,hv1,hv2⟩:=level b (fun _=>z) (fun _=>n) f hf hf0 κ hκ v0 hv
  have h3:v0*(nz b (fun _=>z) v).card<v0*J:=by
   have:((0:ℕ):ℝ)+1=1:=by norm_num
   rw[this,one_mul]at hlt;linarith
  have h4:(nz b (fun _=>z) v).card<J:=by exact_mod_cast lt_of_mul_lt_mul_left h3 hv0p.le
  refine climb b z B n f hf J hJ _ v hv1 (fun c hc=>?_) rfl
  refine le_trans (card_le_card fun x hx=>?_) h4.le
  obtain⟨-,hx1,hx2⟩:=mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _,by rw[hx2];exact hc⟩
 obtain⟨E,hE⟩:∃ E,E=exp (-(η*β*v0)*J):=⟨_,rfl⟩
 have hE0:0<E:=by rw[hE];exact exp_pos _
 rw[<-hE,e β,e (β/2),mul_sum];have h1:∀ I∈Finset.range N,trace (Sn b (fun _=>n)*W I*hk (GW r τ) β) <=
   (if I=0 then trace (Sn b (fun _=>nJ z (Fintype.card X) J)*hk (GW r τ) β) else 0)+E*trace (Sn b (fun _=>n)*W I*hk (GW r τ) (β/2)):=by
  intro I _;have hn1:=mul_nonneg hE0.le (hnn I (β/2))
  split_ifs with hI
  . subst hI;linarith
  . rw[zero_add]
    refine(wdec τ hτ b hb (fun _=>n) τ hτ hb hW hη hc hβ I).trans (mul_le_mul_of_nonneg_right ?_ (hnn I _))
    rw[hE];refine exp_le_exp.mpr ?_
    have hI1:(1:ℝ)<=I:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hI
    have:0<=η*β*v0*J:=by positivity
    nlinarith
 refine(sum_le_sum h1).trans ?_
 rw[sum_add_distrib];refine add_le_add ?_ le_rfl
 rw[Finset.sum_ite_eq'];split_ifs
 . exact le_rfl
 . have:=e β
   refine tr_nonneg _ (GW_tr τ hτ) _ (Pc_tr _) (Pc_sq _) β
end one
open Matrix FDD FME Filter Topology
section lab
variable {X:Type} [Fintype X] [DecidableEq X] {r p J:ℕ} (z:Fin (r+1)) (e:Fin p ≃ {c:Fin (r+1) // c≠z} × Fin J)
open Classical in
noncomputable def pk (P:Fin p->Prop):Fin (r+1):=if h:∃ k,P k then ((e h.choose).1:Fin (r+1)) else z
noncomputable def wd (y:Fin p->X):Wd X r:=fun x=>pk z e fun k=>y k=x
lemma wd_app (y:Fin p->X) (hy:Function.Injective y) (k:Fin p):wd z e y (y k)=(e k).1:=by
 have h:∃ k',y k'=y k:=⟨k,rfl⟩
 unfold wd pk;rw[dite_eq_left h,hy h.choose_spec]
lemma wd_out (y:Fin p->X) (x:X) (h:¬ ∃ k,y k=x):wd z e y x=z:=by
 unfold wd pk;rw[dite_eq_right h]
lemma wd_swap (y:Fin p->X) (σ:Perm X) (hσ:∀ x,σ (σ x)=x):wd z e (fun k=>σ (y k))=wd z e y∘σ:=by
 funext x
 unfold wd;change pk z e _=pk z e _
 congr 1;funext k
 refine propext ⟨fun h=>?_,fun h=>?_⟩
 . rw[<-h,hσ]
 . change σ (y k)=x
   rw[h,hσ]
def rh (ρ:{c:Fin (r+1) // c≠z}->Perm (Fin J)):Perm (Fin p):=(e.trans ((Equiv.refl _).prodShear ρ)).trans e.symm
lemma rh_app (ρ:{c:Fin (r+1) // c≠z}->Perm (Fin J)) (k:Fin p):e (rh z e ρ k)=((e k).1,ρ (e k).1 (e k).2):=by
 simp[rh,Equiv.prodShear]
lemma fib (y:Fin p->X) (hy:Function.Injective y) (F:(Fin p->X)->ℝ) :
  ∑ y'∈univ.filter (fun y':Fin p->X=>Function.Injective y'∧wd z e y'=wd z e y),F y'=∑ ρ,F (y∘rh z e ρ):=by
 classical
 symm;refine Finset.sum_bij (fun ρ _=>y∘rh z e ρ) ?_ ?_ ?_ fun _ _=>rfl
 . intro ρ _
   have hi:Function.Injective (y∘rh z e ρ):=hy.comp (rh z e ρ).injective
   refine mem_filter.mpr ⟨mem_univ _,hi,?_⟩
   funext x
   by_cases h:∃ k,y k=x
   . obtain⟨k,rfl⟩:=h
     have h1:=wd_app z e _ hi ((rh z e ρ).symm k)
     simp only[Function.comp,Equiv.apply_symm_apply]at h1;have h2:=rh_app z e ρ ((rh z e ρ).symm k)
     rw[Equiv.apply_symm_apply]at h2;rw[wd_app z e y hy k,h2];exact h1
   . rw[wd_out z e y x h,wd_out]
     rintro⟨k,hk⟩;exact h ⟨_,hk⟩
 . intro ρ _ ρ' _ h
   funext c;ext i
   have h1:=hy (congrFun h (e.symm (c,i)))
   have h2:=congrArg e h1
   rw[rh_app,rh_app,Equiv.apply_symm_apply]at h2;exact congrArg Fin.val (Prod.ext_iff.mp h2).2
 . intro y' hy'
   obtain⟨-,hi,hw⟩:=mem_filter.mp hy'
   have hex:∀ k,∃ k',y k'=y' k∧(e k').1=(e k).1:=by
    intro k;have h1:=congrFun hw (y' k)
    rw[wd_app z e y' hi]at h1
    by_cases h:∃ k',y k'=y' k
    . obtain⟨k',hk'⟩:=h
      rw[<-hk',wd_app z e y hy]at h1;exact⟨k',hk',(Subtype.ext h1).symm⟩
    . rw[wd_out z e y _ h]at h1
      exact absurd h1 (e k).1.2
   choose g hg1 hg2 using hex
   have hgi:Function.Injective g:=fun a b h=>hi (by rw[<-hg1,<-hg1,h])
   have hρ:∀ c,Function.Injective fun i=>(e (g (e.symm (c,i)))).2:=by
    intro c i j h;have h1:e (g (e.symm (c,i)))=e (g (e.symm (c,j))):=Prod.ext (by rw[hg2,hg2];simp) h
    have:=e.symm.injective (hgi (e.injective h1))
    exact(Prod.ext_iff.mp this).2
   refine⟨fun c=>Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hρ c)),mem_univ _,?_⟩
   funext k
   rw[<-hg1 k];refine congrArg y (e.injective ?_)
   rw[rh_app];refine Prod.ext (hg2 k).symm ?_
   simp
variable {ι:Type} [DecidableEq ι] [Subsingleton ι] (b:X->ι) (B:ι)
lemma wd_cnt (y:Fin p->X) (hy:Function.Injective y):cnt b (wd z e y)=fun _=>nJ z (Fintype.card X) J:=by
 funext B'
 refine nJ_uni z _ J _ (tot_eq b _ B') fun c hc=>?_
 unfold cnt;have:(univ.filter fun x=>b x=B'∧wd z e y x=c)=univ.image fun i:Fin J=>y (e.symm (⟨c,hc⟩,i)):=by
  ext x;simp only[mem_filter,mem_univ,true_and,mem_image]
  constructor
  . rintro⟨-,h⟩
    by_cases hx:∃ k,y k=x
    . obtain⟨k,rfl⟩:=hx
      rw[wd_app z e y hy]at h;refine⟨(e k).2,congrArg y (e.injective ?_)⟩
      rw[Equiv.apply_symm_apply];exact Prod.ext (Subtype.ext h.symm) rfl
    . rw[wd_out z e y x hx]at h;exact absurd h.symm hc
  . rintro⟨i,rfl⟩
    refine⟨Subsingleton.elim _ _,?_⟩
    rw[wd_app z e y hy,Equiv.apply_symm_apply]
 rw[this,Finset.card_image_of_injective,card_univ,Fintype.card_fin];intro i j h;exact(Prod.ext_iff.mp (e.symm.injective (hy h))).2
include B in
lemma wd_ex (w:Wd X r) (hw:cnt b w=fun _=>nJ z (Fintype.card X) J):∃ y:Fin p->X,Function.Injective y∧wd z e y=w:=by
 classical
 have hc:∀ c:{c:Fin (r+1) // c≠z},Nonempty (Fin J ≃ {x // w x=c.1}):=by
  intro c;refine Fintype.card_eq.mp ?_
  have h:=congrFun (congrFun hw B) c.1
  simp only[nJ,c.2,ite_false]at h;rw[Fintype.card_fin,Fintype.card_subtype,<-h];unfold cnt;congr 1;ext x;simp only[mem_filter,mem_univ,true_and];exact⟨fun h=>h.2,fun h=>⟨Subsingleton.elim _ _,h⟩⟩
 let E:=fun c=>Classical.choice (hc c)
 have hy:Function.Injective fun k=>(E (e k).1 (e k).2:X):=by
  intro k k' h;change (E (e k).1 (e k).2:X)=E (e k').1 (e k').2 at h
  have h1:=(E (e k).1 (e k).2).2
  have h2:=(E (e k').1 (e k').2).2
  rw[h,h2]at h1;have h3:(e k).1=(e k').1:=Subtype.ext h1.symm
  apply e.injective
  clear h1 h2
  generalize e k=q at h h3 ⊢
  generalize e k'=q' at h h3 ⊢
  obtain⟨c,i⟩:=q
  obtain⟨c',i'⟩:=q'
  change c=c' at h3
  subst h3;exact congrArg (Prod.mk c) ((E c).injective (Subtype.ext h))
 refine⟨_,hy,?_⟩
 funext x
 by_cases h:∃ k,(E (e k).1 (e k).2:X)=x
 . obtain⟨k,rfl⟩:=h
   rw[wd_app z e _ hy k];exact(E (e k).1 (e k).2).2.symm
 . rw[wd_out z e _ x h]
   by_contra hx
   refine h ⟨e.symm (⟨w x,Ne.symm hx⟩,(E ⟨w x,Ne.symm hx⟩).symm ⟨x,rfl⟩),?_⟩
   have h1:∀ q,(E (e (e.symm q)).1 (e (e.symm q)).2:X)=E q.1 q.2:=fun q=>by rw[Equiv.apply_symm_apply]
   exact(h1 _).trans (by simp)
variable {I:Type} [Fintype I] (τ:I->Perm X) (hτ:∀ i,∃ a b,τ i=swap a b)
include B hτ in
theorem label (t:ℝ):((J.factorial:ℝ))^r*trace (Sn b (fun _=>nJ z (Fintype.card X) J)*hk (GW r τ) t) =
  ∑ ρ,∑ y∈univ.filter (fun y:Fin p->X=>Function.Injective y),hk (GA p τ) t y (y∘rh z e ρ):=by
 classical
 have h1:∀ y∈univ.filter (fun y:Fin p->X=>Function.Injective y),
   ∑ ρ,hk (GA p τ) t y (y∘rh z e ρ)=hk (GW r τ) t (wd z e y) (wd z e y):=by
  intro y hy;have hy:=(mem_filter.mp hy).2
  rw[<-fib z e y hy fun y'=>hk (GA p τ) t y y']
  have h:=lump (st (p:=p) τ) (fun i (w:Wd X r)=>w∘τ i) (wd z e) (fun f y=>sum_congr rfl fun i _=>by
   obtain⟨a,c,hac⟩:=hτ i
   exact congrArg f (wd_swap z e y (τ i) (by intro x;rw[hac];simp))) t y (wd z e y)
  refine Eq.trans ?_ h
  rw[sum_filter];refine sum_congr rfl fun y' _=>?_
  by_cases hi:Function.Injective y'
  . simp only[hi,true_and];rfl
  . rw[ite_eq_right fun h=>hi h.1]
    have:hk (gen (st (p:=p) τ)) t y y'=0:=hk_block (GA p τ) Function.Injective (GA_block τ) t y y' hy hi
    rw[this];simp
 rw[sum_comm,sum_congr rfl h1];unfold Sn;rw[Pc_trace,<-sum_filter,
  <-Finset.sum_fiberwise_of_maps_to (t:=univ.filter fun w:Wd X r=>cnt b w=fun _=>nJ z (Fintype.card X) J) (g:=wd z e)
   (fun y hy=>mem_filter.mpr ⟨mem_univ _,wd_cnt z e b y (mem_filter.mp hy).2⟩),mul_sum]
 refine sum_congr rfl fun w hw=>?_
 obtain⟨y0,hy0,hyw⟩:=wd_ex z e b B w (mem_filter.mp hw).2
 rw[sum_congr rfl fun y hy=>by rw[(mem_filter.mp hy).2],Finset.filter_filter]
 have h2:=fib z e y0 hy0 fun _=>hk (GW r τ) t w w
 rw[hyw]at h2;rw[h2,sum_const,nsmul_eq_mul];congr 1;rw[card_univ,Fintype.card_pi];simp[Fintype.card_perm]
lemma facB (t:ℝ):∑ ρ,∑ y:Fin p->X,hk (GB p τ) t y (y∘rh z e ρ) =
  (∑ ρ:Perm (Fin J),∑ y:Fin J->X,hk (GB J τ) t y (y∘ρ))^r:=by
 classical
 let Λ:={c:Fin (r+1) // c≠z}
 let E:(Λ->Fin J->X) ≃ (Fin p->X):=(Equiv.curry Λ (Fin J) X).symm.trans (Equiv.arrowCongr e.symm (Equiv.refl X))
 have hE:∀ Y k,E Y k=Y (e k).1 (e k).2:=fun Y k=>rfl
 have h1:∀ ρ,∑ y:Fin p->X,hk (GB p τ) t y (y∘rh z e ρ)=∑ Y:Λ->Fin J->X,∏ c,hk (GB J τ) t (Y c) (Y c∘ρ c):=by
  intro ρ;rw[<-Equiv.sum_comp E];refine sum_congr rfl fun Y _=>?_
  simp only[PB_eq,Function.comp,hE,rh_app];rw[<-Fintype.prod_prod_type' fun c i=>hk (G1 τ) t (Y c i) (Y c (ρ c i))]
  exact Equiv.prod_comp e fun q=>hk (G1 τ) t (Y q.1 q.2) (Y q.1 (ρ q.1 q.2))
 rw[sum_congr rfl fun ρ _=>h1 ρ]
 have h2:∀ ρ:Λ->Perm (Fin J),∑ Y:Λ->Fin J->X,∏ c,hk (GB J τ) t (Y c) (Y c∘ρ c)=∏ c,∑ y:Fin J->X,hk (GB J τ) t y (y∘ρ c):=by
  intro ρ;rw[Finset.prod_univ_sum,Fintype.piFinset_univ]
 rw[sum_congr rfl fun ρ _=>h2 ρ]
 have h3:Fintype.card Λ=r:=by simp[Λ]
 calc _=∏ _c:Λ,∑ ρ:Perm (Fin J),∑ y:Fin J->X,hk (GB J τ) t y (y∘ρ):=by
       rw[Finset.prod_univ_sum,Fintype.piFinset_univ]
  _=_:=by rw[prod_const,card_univ,h3]
end lab
section lim
noncomputable def Er (L:ℕ) [NeZero L] (β:ℝ) (p:ℕ):ℝ:=
 (th L (β/2)^3)^p*((β*((p:ℝ)^p*(6*p^2*(2*p+2)))+p^2)/(L:ℝ)^3)
lemma rhob (L:ℕ) [NeZero L] (hL:3<=L) {β:ℝ} (hβ:0<=β) {p:ℕ} (hp:1<=p) (ρ:Perm (Fin p)) :
  |∑ y∈univ.filter (fun y:Fin p->FSM.Tor L=>Function.Injective y),hk (GA p (FSM.tau L)) β y (y∘ρ) -
   ∑ y:Fin p->FSM.Tor L,hk (GB p (FSM.tau L)) β y (y∘ρ)|<=Er L β p:=by
 have hL0:(0:ℝ)<L:=by exact_mod_cast (by omega:0<L)
 have hV:(Fintype.card (FSM.Tor L):ℝ)=(L:ℝ)^3:=by rw[cardT];push_cast;ring
 have hc:0<Fintype.card (FSM.Tor L):=by rw[cardT];positivity
 let κ:=(th L (β/2)/L)^3
 have hκ:∀ s,β/2<=s->∀ a b,hk (G1 (FSM.tau L)) s a b<=κ:=fun s hs a b =>
  (G1_le L hL (by linarith) a b).trans (pow_le_pow_left₀
   (div_nonneg (sum_nonneg fun _ _=>(exp_pos _).le) hL0.le) (div_le_div_of_nonneg_right (th_mono L hs) hL0.le) _)
 have hκp:κ^p*((L:ℝ)^3)^p=(th L (β/2)^3)^p:=by
  rw[<-mul_pow];congr 1;simp only[κ];rw[div_pow];field_simp
 have a1:=cmp_inj (FSM.tau L) (tau_swap L) hc hp hβ (fun s hs=>hκ s hs.1) ρ
 have a2:=noninj_B (FSM.tau L) hc hβ (hκ β (by linarith)) ρ
 rw[<-Finset.sum_filter_add_sum_filter_not univ (fun y:Fin p->FSM.Tor L=>Function.Injective y)
  (fun y=>hk (GB p (FSM.tau L)) β y (y∘ρ)),<-sub_sub,<-sum_sub_distrib]
 refine(abs_sub _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
 have hI:(Fintype.card (FSM.Tor L × Fin 3):ℝ)=(L:ℝ)^3*3:=by
  rw[Fintype.card_prod,Nat.cast_mul,hV];simp
 unfold Er;rw[hI,hV,<-hκp];unfold Dt;rw[mul_pow];field_simp;ring
lemma Er_lim (β:ℕ->ℝ) (t:ℝ) (ht:0<t) (hlim:Tendsto (fun l:ℕ=>β l/((l:ℝ)+3)^2) atTop (𝓝 t)) (k:ℕ) :
  Tendsto (fun l=>Er (l+3) (β l) k) atTop (𝓝 0):=by
 have hR:Tendsto (fun l:ℕ=>(l:ℝ)+3) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
 have hinv:Tendsto (fun l:ℕ=>((l:ℝ)+3)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hR
 have hT:Tendsto (fun l:ℕ=>th (l+3) (β l/2)) atTop (𝓝 (Th (t/2))):=by
  refine th_lim _ _ (by positivity) ((hlim.div_const 2).congr fun l=>?_)
  ring
 let K:=(k:ℝ)^k*(6*k^2*(2*k+2))
 have hlim2:Tendsto (fun l:ℕ=>(th (l+3) (β l/2)^3)^k*((β l/((l:ℝ)+3)^2*K)*((l:ℝ)+3)⁻¹+k^2*(((l:ℝ)+3)⁻¹)^3))
   atTop (𝓝 ((Th (t/2)^3)^k*((t*K)*0+k^2*0^3))):=
  ((hT.pow 3).pow k).mul (((hlim.mul_const K).mul hinv).add ((hinv.pow 3).const_mul _))
 have e0:(Th (t/2)^3)^k*((t*K)*0+(k:ℝ)^2*0^3)=0:=by ring
 rw[e0]at hlim2;refine hlim2.congr fun l=>?_
 have hp:(0:ℝ)<(l:ℝ)+3:=by positivity
 unfold Er;simp only[K];push_cast;field_simp
theorem trunc_lim (β:ℕ->ℝ) (t:ℝ) (hβ:∀ l,0<β l) (ht:0<t)
  (hlim:Tendsto (fun l:ℕ=>β l/((l:ℝ)+3)^2) atTop (𝓝 t)) (c:ℕ->ℝ)
  (hc:∀ k,Tendsto (fun l=>Fb (l+3) (β l) k) atTop (𝓝 (c k))) (r J:ℕ) (hr:1<=r) (hJ:1<=J) (z:ℕ->Fin (r+1)) :
  Tendsto (fun l=>FF r (l+3) (fun _=>nJ (z l) ((l+3)^3) J) (β l)) atTop (𝓝 (c J^r)):=by
 let D:ℕ->ℝ:=fun l=>(1/(J.factorial:ℝ))*∑ ρ:Perm (Fin J),∑ y:Fin J->FSM.Tor (l+3),hk (GB J (FSM.tau (l+3))) (β l) y (y∘ρ)
 have hD:Tendsto D atTop (𝓝 (c J)):=by
  have h1:Tendsto (fun l=>Fb (l+3) (β l) J-D l) atTop (𝓝 0):=by
   refine squeeze_zero_norm (fun l=>?_) (Er_lim β t ht hlim J)
   obtain⟨x,-,-,-,hx⟩:=factors (l+3) (by omega) (β l) (hβ l).le
   have:=diff_le (l+3) (by omega) (hβ l).le hJ x (hx J)
   rw[<-hx J]at this;exact this
  have h2:=(hc J).sub h1
  rw[sub_zero]at h2;exact h2.congr fun l=>by ring
 have hE:=Er_lim β t ht hlim (r*J)
 have hF:(0:ℝ)<J.factorial:=by positivity
 have h3:Tendsto (fun l=>FF r (l+3) (fun _=>nJ (z l) ((l+3)^3) J) (β l)-D l^r) atTop (𝓝 0):=by
  refine squeeze_zero_norm (fun l=>?_) hE
  let e:Fin (r*J) ≃ {c:Fin (r+1) // c≠z l} × Fin J:=Fintype.equivOfCardEq (by simp)
  have h4:=label (X:=FSM.Tor (l+3)) (z l) e (bi (l+3) 1) default (FSM.tau (l+3)) (tau_swap _) (β l)
  have h5:=facB (X:=FSM.Tor (l+3)) (z l) e (FSM.tau (l+3)) (β l)
  rw[cardT]at h4;have h6:(J.factorial:ℝ)^r*(FF r (l+3) (fun _=>nJ (z l) ((l+3)^3) J) (β l)-D l^r) =
    ∑ ρ,(∑ y∈univ.filter (fun y:Fin (r*J)->FSM.Tor (l+3)=>Function.Injective y),hk (GA (r*J) (FSM.tau (l+3))) (β l) y (y∘rh (z l) e ρ) -
     ∑ y:Fin (r*J)->FSM.Tor (l+3),hk (GB (r*J) (FSM.tau (l+3))) (β l) y (y∘rh (z l) e ρ)):=by
   rw[sum_sub_distrib,<-h4,h5,mul_sub];unfold FF;congr 1;simp only[D];rw[mul_pow,<-mul_assoc,<-mul_pow,mul_one_div_cancel hF.ne',one_pow,one_mul]
  have h7:|(J.factorial:ℝ)^r*(FF r (l+3) (fun _=>nJ (z l) ((l+3)^3) J) (β l)-D l^r)|<=(J.factorial:ℝ)^r*Er (l+3) (β l) (r*J):=by
   rw[h6];refine(Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul univ _ _ fun ρ _ =>
    rhob (l+3) (by omega) (hβ l).le (Nat.mul_pos hr hJ) (rh (z l) e ρ)).trans (le_of_eq ?_))
   rw[nsmul_eq_mul,card_univ,Fintype.card_pi];simp[Fintype.card_perm]
  rw[abs_mul,abs_of_pos (by positivity:0<(J.factorial:ℝ)^r)]at h7
  exact le_of_mul_le_mul_left h7 (by positivity)
 have h8:=h3.add (hD.pow r)
 rw[zero_add]at h8;exact h8.congr fun l=>by ring
end lim
open Matrix FDD FME Filter Topology
section count
variable (r:ℕ)
lemma cardA (V:ℕ):(piAntidiag (univ:Finset (Fin (r+1))) V).card=(V+r).choose r:=by
 have h:=Finset.card_finsuppAntidiag_nat_eq_choose (s:=(univ:Finset (Fin (r+1)))) V
 rw[card_univ,Fintype.card_fin,show r+1+V-1=V+r by omega]at h
 rw[<-Nat.choose_symm_add,<-h];symm;refine card_bij (fun f _=>(f:Fin (r+1)->ℕ)) ?_ ?_ ?_
 . intro f hf
   simp only[Finset.mem_finsuppAntidiag]at hf;simp only[mem_piAntidiag];exact⟨hf.1,fun i _=>mem_univ i⟩
 . intro f _ g _ h;exact DFunLike.coe_injective h
 . intro n hn
   refine⟨Finsupp.equivFunOnFinite.symm n,?_,rfl⟩
   simp only[Finset.mem_finsuppAntidiag];exact⟨(mem_piAntidiag.mp hn).1,subset_univ _⟩
lemma good_card (V J:ℕ) (h:(r+1)*J<=V) :
  (V-(r+1)*J+r).choose r<=((piAntidiag (univ:Finset (Fin (r+1))) V).filter fun n=>∀ c,J<=n c).card:=by
 rw[<-cardA];refine Finset.card_le_card_of_injOn (fun n c=>n c+J) ?_ ?_
 . intro n hn
   have hn:=(mem_piAntidiag.mp (mem_coe.mp hn)).1
   refine mem_coe.mpr (mem_filter.mpr ⟨mem_piAntidiag.mpr ⟨?_,fun i _=>mem_univ i⟩,fun c=>Nat.le_add_left _ _⟩)
   have:∑ c,(n c+J)=V:=by
    rw[sum_add_distrib];have h1:∑ c,n c=V-(r+1)*J:=hn
    rw[h1];simp;omega
   exact this
 . intro n _ n' _ h
   funext c
   exact Nat.add_right_cancel (congrFun h c)
lemma choose_ratio (s:ℕ):Tendsto (fun m:ℕ=>((m-s).choose r:ℝ)/(m.choose r:ℝ)) atTop (𝓝 1):=by
 have h1:Tendsto (fun m:ℕ=>(m.choose r:ℝ)/((m:ℝ)^r/(r.factorial:ℝ))) atTop (𝓝 1):=by
  refine(Asymptotics.isEquivalent_iff_tendsto_one ?_).mp (isEquivalent_choose r)
  filter_upwards [eventually_gt_atTop 0]with m hm
  have:(0:ℝ) < m:=by exact_mod_cast hm
  have h:(0:ℝ)<(m:ℝ)^r/(r.factorial:ℝ):=by positivity
  exact h.ne'
 have h2:=h1.comp (tendsto_sub_atTop_nat s)
 have h3:Tendsto (fun m:ℕ=>(((m-s:ℕ):ℝ)/m)^r) atTop (𝓝 (1^r)):=by
  refine Tendsto.pow ?_ r
  have h4:Tendsto (fun m:ℕ=>1-(s:ℝ)/m) atTop (𝓝 (1-0)):=tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (s:ℝ))
  rw[sub_zero]at h4;refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop (s+1)]with m hm
  have:(0:ℝ) < m:=by exact_mod_cast (by omega:0 < m)
  rw[Nat.cast_sub (by omega)];field_simp
 have h5:=(h2.div h1 one_ne_zero).mul h3
 rw[one_pow,div_one,mul_one]at h5;refine h5.congr' ?_
 filter_upwards [eventually_ge_atTop (s+r+1)]with m hm
 have a1:(0:ℝ) < m:=by exact_mod_cast (by omega:0 < m)
 have a2:(0:ℝ)<((m-s:ℕ):ℝ):=by exact_mod_cast (by omega:0 < m-s)
 have a3:(0:ℝ)<(m.choose r:ℝ):=by exact_mod_cast Nat.choose_pos (by omega)
 simp only[Function.comp,Pi.div_apply];rw[div_pow];field_simp
end count
lemma abel (c:ℕ->ℝ) {t k:ℝ} (ht:0<t) (hs:∀ z,0<z->z<1->HasSum (fun k=>c k*z^k) (exp (SS t z)))
  (hk:Tendsto c atTop (𝓝 k)):k=exp (S0 t 1):=by
 let f:ℕ->ℝ:=fun n=>c n-if n=0 then 0 else c (n-1)
 have h1:∀ n,∑ i∈Finset.range (n+1),f i=c n:=by
  intro n
  induction n with
  | zero=>simp[f]
  | succ n ih=>rw[sum_range_succ,ih];simp[f]
 have h2:Tendsto (fun n=>∑ i∈Finset.range n,f i) atTop (𝓝 k):=by
  refine(tendsto_add_atTop_iff_nat 1).mp ?_
  simp only[h1];exact hk
 have h3:=Real.tendsto_tsum_powerSeries_nhdsWithin_lt h2
 have h4:Tendsto (fun z=>exp (S0 t z)) (𝓝[<] 1) (𝓝 (exp (S0 t 1))):=(Real.continuous_exp.tendsto _).comp (S0_lim ht)
 refine tendsto_nhds_unique h3 (h4.congr' ?_)
 filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)]with z hz
 have a1:=hs z hz.1 hz.2
 have a2:HasSum (fun n=>(if n=0 then 0 else c (n-1))*z^n) (z*exp (SS t z)):=by
  refine(hasSum_nat_add_iff' 1).mp ?_
  simp only[Finset.sum_range_one,ite_true,zero_mul,sub_zero];refine(a1.mul_left z).congr_fun fun n=>?_
  simp;ring
 rw[<-SS_split ht hz.1 hz.2];have a3:=a1.sub a2
 have a4:HasSum (fun n=>f n*z^n) ((1-z)*exp (SS t z)):=by
  convert a3 using 1
  . funext n;simp only[f];ring
  . ring
 exact a4.tsum_eq.symm
section core
variable (r:ℕ)
theorem core (hr:1<=r) (β:ℕ->ℝ) (t:ℝ) (hβ:∀ l,0<β l) (ht:0<t)
  (hlim:Tendsto (fun l:ℕ=>β l/((l:ℝ)+3)^2) atTop (𝓝 t)) :
  Tendsto (fun l=>(∑ n∈piAntidiag (univ:Finset (Fin (r+1))) ((l+3)^3),FF r (l+3) (fun _=>n) (β l))/(((l+3)^3+r).choose r:ℝ))
   atTop (𝓝 (exp (S0 t 1)^r)):=by
 obtain⟨c,hc0,hc1,hc2⟩:=fixed_lim β t hβ ht hlim
 obtain⟨C,L0,hC0,hC⟩:=ubound r (show 0<t/4 by positivity)
 have hev:∀ᶠ l:ℕ in atTop,L0<=l+3∧t/2*((l+3:ℕ):ℝ)^2<=β l:=by
  filter_upwards [hlim.eventually (lt_mem_nhds (show t/2<t by linarith)),eventually_ge_atTop L0]with l h1 h2
  refine⟨by omega,?_⟩
  rw[lt_div_iff₀ (by positivity)]at h1
  push_cast;exact h1.le
 obtain⟨g,hg⟩:∃ g:ℝ,g=(t/2)/(72*(r+1)):=⟨_,rfl⟩
 have hg0:0<g:=by rw[hg];positivity
 have hmx:∀ n:Fin (r+1)->ℕ,∃ z,∀ d,n d<=n z:=fun n=>Finite.exists_max n
 have hub:∀ᶠ l:ℕ in atTop,∀ n:Fin (r+1)->ℕ,FF r (l+3) (fun _=>n) (β l)<=C∧FF r (l+3) (fun _=>n) (β l/2)<=C:=by
  filter_upwards [hev]with l hl n
  obtain⟨z,hz⟩:=hmx n
  have:0<=t*((l+3:ℕ):ℝ)^2:=by positivity
  exact⟨hC (l+3) hl.1 (β l) (by linarith[hl.2]) _ (fun _=>z) fun _ d=>hz d,hC (l+3) hl.1 (β l/2) (by linarith[hl.2]) _ (fun _=>z) fun _ d=>hz d⟩
 have hnn:∀ l n,0<=FF r (l+3) (fun _=>n) (β l):=fun l n =>
  tr_nonneg _ (GW_tr _ tau_sw) _ (Pc_tr _) (Pc_sq _) _
 have key:∀ J,1<=J->∀ ε > 0,∀ᶠ l in atTop,∀ n∈piAntidiag (univ:Finset (Fin (r+1))) ((l+3)^3),(∀ d,J<=n d) ->
   |FF r (l+3) (fun _=>n) (β l)-c J^r|<=C*exp (-g*J)+ε:=by
  intro J hJ ε hε;have h1:∀ᶠ l in atTop,∀ z:Fin (r+1),|FF r (l+3) (fun _=>nJ z ((l+3)^3) J) (β l)-c J^r|<ε:=
   eventually_all.mpr fun z=>(Metric.tendsto_nhds.mp (trunc_lim β t hβ ht hlim c hc1 r J hr hJ fun _=>z)) ε hε
  filter_upwards [h1,hub,hev]with l a1 a2 a3 n hn hnJ
  have hn:∑ d,n d=Fintype.card (Xt (l+3)):=by rw[cardT];exact(mem_piAntidiag.mp hn).1
  obtain⟨z,hz⟩:=hmx n
  have b1:=lowb (r:=r) (bi (l+3) 1) z (FSM.tau (l+3)) tau_sw default n hz hn J (fun d _=>hnJ d) (β l)
  have hLp:(0:ℝ)<((l+3:ℕ):ℝ):=by positivity
  have hcmp:∀ x:Wd (Xt (l+3)) r->ℝ,x ⬝ᵥ (((1/2:ℝ)•GW r (FSM.tau (l+3))+(1/(72*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3))•KW r (bi (l+3) 1))*ᵥx) <=
    x ⬝ᵥ (GW r (FSM.tau (l+3))*ᵥx):=by
   intro x;have h1:=cmpK (l+3) 1 x (ℓ:=((l+3:ℕ):ℝ)) (v:=((l+3:ℕ):ℝ)^3) (fun c=>by
    have:=card_le_univ (Ln (l+3) 1 c)
    rw[ZMod.card]at this;exact_mod_cast this) (fun B=>by
    have:=card_le_univ (Bk (l+3) 1 B)
    rw[cardT]at this;exact_mod_cast this)
   have h0:x ⬝ᵥ (GW r (be (l+3) 1)*ᵥx)<=x ⬝ᵥ (GW r (FSM.tau (l+3))*ᵥx):=by
    rw[GW_quad _ (be_sw (l+3) 1),GW_quad _ tau_sw];exact mul_le_mul_of_nonneg_left (sum_le_sum fun e _=>Ee_be_le (l+3) 1 x e) (by norm_num)
   rw[add_mulVec,dotProduct_add,smul_mulVec,smul_mulVec,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul];have h2:=h1.trans (mul_le_mul_of_nonneg_left h0 (by positivity:0<=36*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3))
   have h3:=mul_le_mul_of_nonneg_left h2 (by positivity:0<=1/(72*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3))
   have h4:1/(72*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3)*(36*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3*(x ⬝ᵥ (GW r (FSM.tau (l+3))*ᵥx))) =
     1/2*(x ⬝ᵥ (GW r (FSM.tau (l+3))*ᵥx)):=by
    field_simp;ring
   rw[h4]at h3;linarith
  have b2:=upb (r:=r) (bi (l+3) 1) z (FSM.tau (l+3)) tau_sw default n hz hn (by rw[cardT];positivity) (Nat.lt_of_lt_of_le Nat.zero_lt_one hJ)
   (fun d _=>hnJ d) (η:=1/(72*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3)) (by positivity) hcmp (hβ l).le
  rw[cardT]at b1 b2;have a4:=abs_lt.mp (a1 z)
  have b3:exp (-(1/(72*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3)*β l*((((l+3)^3:ℕ):ℝ)/(r+1)))*J)<=exp (-g*J):=by
   refine exp_le_exp.mpr ?_
   have h3:g<=1/(72*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3)*β l*((((l+3)^3:ℕ):ℝ)/(r+1)):=by
    have h4:g=1/(72*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3)*(t/2*((l+3:ℕ):ℝ)^2)*((((l+3)^3:ℕ):ℝ)/(r+1)):=by
     rw[hg];push_cast;field_simp
    rw[h4];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a3.2 (by positivity)) (by positivity)
   have:=mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) J)
   linarith
  have b4:=mul_le_mul b3 (a2 n).2 (tr_nonneg _ (GW_tr _ tau_sw) _ (Pc_tr _) (Pc_sq _) _) (exp_pos _).le
  have b5:0<=C*exp (-g*J):=mul_nonneg hC0 (exp_pos _).le
  unfold FF at a4 b4 ⊢;rw[abs_le]
  constructor <;> linarith[a4.1,a4.2]
 have hV:Tendsto (fun l:ℕ=>(l+3)^3) atTop atTop:=
  tendsto_atTop_mono (fun l=>(by nlinarith[Nat.zero_le l,sq_nonneg (l:ℤ),Nat.zero_le (l^2),Nat.zero_le (l^3)]:l<=(l+3)^3)) tendsto_id
 have hex:∀ J,∀ᶠ l:ℕ in atTop,∃ n∈piAntidiag (univ:Finset (Fin (r+1))) ((l+3)^3),∀ d,J<=n d:=by
  intro J
  filter_upwards [hV.eventually_ge_atTop ((r+1)*J)]with l hl
  have h1:=good_card r _ J hl
  have h2:0<(((l+3)^3)-(r+1)*J+r).choose r:=Nat.choose_pos (Nat.le_add_left _ _)
  obtain⟨n,hn⟩:=Finset.card_pos.mp (h2.trans_le h1)
  exact⟨n,(mem_filter.mp hn).1,(mem_filter.mp hn).2⟩
 have hgl:Tendsto (fun J:ℕ=>C*exp (-g*J)) atTop (𝓝 0):=by
  have h1:Tendsto (fun J:ℕ=>exp (-g*J)) atTop (𝓝 0):=by
   refine Real.tendsto_exp_atBot.comp ?_
   exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hg0)
  simpa using h1.const_mul C
 have hcau:CauchySeq fun J=>c (J+1)^r:=by
  refine cauchySeq_of_le_tendsto_0 (fun J:ℕ=>2*(C*exp (-g*((J+1:ℕ):ℝ)))) ?_ ?_
  . intro I J N hI hJ
    refine le_of_forall_pos_le_add fun ε hε=>?_
    obtain⟨l,⟨n,hn,hn1⟩,a1,a2⟩:=((hex (max (I+1) (J+1))).and ((key (I+1) (by omega) (ε/2) (by positivity)).and (key (J+1) (by omega) (ε/2) (by positivity)))).exists
    have b1:=a1 n hn fun d=>(le_max_left _ _).trans (hn1 d)
    have b2:=a2 n hn fun d=>(le_max_right _ _).trans (hn1 d)
    have m:∀ K:ℕ,N<=K->C*exp (-g*((K+1:ℕ):ℝ))<=C*exp (-g*((N+1:ℕ):ℝ)):=by
     intro K hK;refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC0
     have:((N+1:ℕ):ℝ)<=((K+1:ℕ):ℝ):=by exact_mod_cast Nat.succ_le_succ hK
     nlinarith
    have m1:=m I hI
    have m2:=m J hJ
    rw[dist_eq];have h1:=abs_sub_le (c (I+1)^r) (FF r (l+3) (fun _=>n) (β l)) (c (J+1)^r)
    rw[abs_sub_comm (c (I+1)^r) (FF r (l+3) (fun _=>n) (β l))]at h1
    change _<=2*(C*exp (-g*((N+1:ℕ):ℝ)))+ε
    linarith
  . have:=((tendsto_add_atTop_iff_nat 1).mpr hgl).const_mul 2
    rwa [mul_zero]at this
 obtain⟨K,hK⟩:=cauchySeq_tendsto_of_complete hcau
 have hr0:r≠0:=by omega
 have hc':Tendsto c atTop (𝓝 (K^((r:ℝ)⁻¹))):=by
  refine(tendsto_add_atTop_iff_nat 1).mp ?_
  refine(((Real.continuousAt_rpow_const K _ (Or.inr (by positivity))).tendsto).comp hK).congr fun J=>?_
  exact Real.pow_rpow_inv_natCast (hc0 _) hr0
 have hk:=abel c ht hc2 hc'
 rw[hk]at hc';have hKe:K=exp (S0 t 1)^r:=tendsto_nhds_unique hK (((tendsto_add_atTop_iff_nat 1).mpr hc').pow r)
 rw[<-hKe];have hK1:=(tendsto_add_atTop_iff_nat (f:=fun J=>c J^r) 1).mp hK
 refine Metric.tendsto_nhds.mpr fun ε hε=>?_
 obtain⟨J,⟨b1,b2⟩,hJ1⟩:=(((hgl.eventually (gt_mem_nhds (show 0<ε/4 by positivity))).and ((Metric.tendsto_nhds.mp hK1) (ε/4) (by positivity))).and (eventually_ge_atTop 1)).exists
 have hrat:Tendsto (fun l:ℕ=>(C+|K|)*(1-((((l+3)^3+r)-(r+1)*J).choose r:ℝ)/(((l+3)^3+r).choose r:ℝ))) atTop (𝓝 0):=by
  have h1:=(choose_ratio r ((r+1)*J)).comp (tendsto_atTop_mono (fun l=>Nat.le_add_right ((l+3)^3) r) hV)
  have h2:=(h1.const_sub 1).const_mul (C+|K|)
  rw[sub_self,mul_zero]at h2;exact h2
 filter_upwards [key J hJ1 (ε/4) (by positivity),hub,hrat.eventually (gt_mem_nhds (show 0<ε/4 by positivity)),hV.eventually_ge_atTop ((r+1)*J)]with l d1 d2 d3 d4
 obtain⟨S,hS⟩:∃ S,S=piAntidiag (univ:Finset (Fin (r+1))) ((l+3)^3):=⟨_,rfl⟩
 have hNc:S.card=((l+3)^3+r).choose r:=by rw[hS];exact cardA r _
 have hNp:(0:ℝ)<(((l+3)^3+r).choose r:ℝ):=by exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)
 have hgc:=good_card r _ J d4
 rw[<-hS]at hgc d1 ⊢;rw[show (l+3)^3-(r+1)*J+r=(l+3)^3+r-(r+1)*J by omega]at hgc
 obtain⟨N,hN⟩:∃ N:ℝ,N=(((l+3)^3+r).choose r:ℝ):=⟨_,rfl⟩
 obtain⟨N',hN'⟩:∃ N':ℝ,N'=(((l+3)^3+r-(r+1)*J).choose r:ℝ):=⟨_,rfl⟩
 have hgc':N'<=((S.filter fun n=>∀ c,J<=n c).card:ℝ):=by rw[hN'];exact_mod_cast hgc
 have hNc':(S.card:ℝ)=N:=by rw[hN,hNc]
 rw[<-hN]at hNp d3 ⊢;rw[<-hN']at d3;rw[dist_eq]at b2 ⊢;have hCK:0<=C+|K|:=by positivity
 have hterm:∀ n∈S,|FF r (l+3) (fun _=>n) (β l)-K|<=3*(ε/4)+((C+|K|)-if (∀ d,J<=n d) then (C+|K|) else 0):=by
  intro n hn;split_ifs with h
  . have:=abs_sub_le (FF r (l+3) (fun _=>n) (β l)) (c J^r) K
    have:=d1 n hn h
    linarith
  . have e1:=abs_sub (FF r (l+3) (fun _=>n) (β l)) K
    rw[abs_of_nonneg (hnn l n)]at e1;have:=(d2 n).1
    linarith
 have hsum:=sum_le_sum hterm
 rw[sum_add_distrib,sum_sub_distrib,sum_const,sum_const,<-sum_filter,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,hNc']at hsum;have e1:(∑ n∈S,FF r (l+3) (fun _=>n) (β l))/N-K=(∑ n∈S,(FF r (l+3) (fun _=>n) (β l)-K))/N:=by
  rw[sum_sub_distrib,sum_const,nsmul_eq_mul,hNc'];field_simp
 rw[e1,abs_div,abs_of_pos hNp,div_lt_iff₀ hNp];refine(Finset.abs_sum_le_sum_abs _ _).trans_lt (hsum.trans_lt ?_)
 have e2:=mul_lt_mul_of_pos_right d3 hNp
 have e3:(C+|K|)*(1-N'/N)*N=(C+|K|)*(N-N'):=by field_simp
 rw[e3]at e2;have e4:=mul_le_mul_of_nonneg_right hgc' hCK
 linarith
end core
open Matrix FDD FME Filter Topology
lemma sumFF (r L:ℕ) [NeZero L] (β:ℝ):∑ w,hk (GW r (FSM.tau L)) β w w =
  ∑ n∈piAntidiag (univ:Finset (Fin (r+1))) (L^3),FF r L (fun _=>n) β:=by
 classical
 rw[<-Finset.sum_fiberwise_of_maps_to (t:=piAntidiag (univ:Finset (Fin (r+1))) (L^3)) (g:=fun w:Wd (Xt L) r=>cnt (bi L 1) w default)
  fun w _=>mem_piAntidiag.mpr ⟨(tot_eq (bi L 1) w default).trans (cardT L),fun i _=>mem_univ i⟩]
 refine sum_congr rfl fun n _=>?_
 unfold FF Sn;rw[Pc_trace,<-sum_filter];refine sum_congr (filter_congr fun w _=>?_) fun _ _=>rfl
 constructor
 . intro h;funext B;rw[Subsingleton.elim B default];exact h
 . intro h;exact congrFun h default
lemma wt_rep (r L:ℕ) [NeZero L] (σ:Perm (FSM.Tor L))
  (dec:∀ (x:FSM.Tor L) (j:ℕ),Decidable (0<j∧(σ^j) x=x)) :
  (∏ x:FSM.Tor L,((r+1:ℕ):ℝ)^((1:ℝ)/(((List.range (L^3+1)).filter
   (fun j=>@decide _ (dec x j))).headD 0:ℕ)))=∑ w:Wd (FSM.Tor L) r,if w∘σ=w then (1:ℝ) else 0:=by
 have h:=FSM.colorCount (C:=Fin (r+1)) σ
 rw[<-h];refine prod_congr rfl fun x _=>?_
 have hp:=FSM.period σ x
 rw[cardT]at hp;have hd:((List.range (L^3+1)).filter (fun j=>@decide _ (dec x j))).headD 0 =
   Function.minimalPeriod σ x:=by
  rw[<-hp];congr!
 rw[hd,Fintype.card_fin]
lemma tr_rep (r L:ℕ) [NeZero L] (t:ℝ):exp (-3*((L^3:ℕ):ℝ)*t/2)*FSM.totf (FSM.tau L) (t/2)
  (fun σ=>∑ w:Wd (FSM.Tor L) r,if w∘σ=w then (1:ℝ) else 0)=∑ w,hk (GW r (FSM.tau L)) t w w:=by
 have e:GW r (FSM.tau L)=gen fun i (w:Wd (FSM.Tor L) r)=>w∘(FSM.tau L i).symm:=by
  unfold GW;congr 1
 rw[FSM.tot_sum,mul_sum];refine sum_congr rfl fun w _=>?_
 rw[e,act_rep (fun σ (w:Wd (FSM.Tor L) r)=>w∘σ.symm) (fun _=>rfl) (fun _ _ _=>rfl)]
 have h1:(Fintype.card (FSM.Tor L × Fin 3):ℝ)=3*((L^3:ℕ):ℝ):=by
  rw[Fintype.card_prod,cardT,Fintype.card_fin];push_cast;ring
 rw[h1];congr 2
 . ring_nf
 . funext σ
   have:(w∘σ=w)=(w∘σ.symm=w):=propext ⟨fun h=>by
    conv_lhs=>rw[<-h]
    funext x;simp,fun h=>by
    conv_lhs=>rw[<-h]
    funext x;simp⟩
   simp only[this]
lemma A_eq {t:ℝ} (ht:0<t):∑' j:ℕ,((∑' k:Md,exp (-t*((j+1:ℕ):ℝ)*En k))-1)/((j:ℝ)+1)=S0 t 1:=by
 let F:Md->ℕ->ℝ:=fun x j=>if x=0 then 0 else exp (-t*En x)^(j+1)/((j:ℝ)+1)
 have hF0:∀ x j,0<=F x j:=fun x j=>by simp only[F];split_ifs <;> positivity
 have h1:∀ x,HasSum (F x) (if x=0 then 0 else -log (1-1*exp (-t*En x))):=by
  intro x
  by_cases hx:x=0
  . simp only[F,hx,ite_true];exact hasSum_zero
  . simp only[F,hx,ite_false,one_mul]
    refine Real.hasSum_pow_div_log_of_abs_lt_one ?_
    rw[abs_of_pos (exp_pos _)];exact elt1 (by nlinarith[En_ge x hx])
 have h2:Summable (Function.uncurry F):=by
  refine(summable_prod_of_nonneg fun q=>hF0 q.1 q.2).mpr ⟨fun x=>(h1 x).summable,?_⟩
  refine(S0_summable ht zero_le_one le_rfl).congr fun x=>?_
  exact(h1 x).tsum_eq.symm
 have h3:=h2.tsum_comm
 unfold S0;rw[tsum_congr fun x=>(h1 x).tsum_eq.symm,<-h3]
 refine tsum_congr fun j=>?_
 have hs:Summable fun k:Md=>exp (-t*((j+1:ℕ):ℝ)*En k):=by
  refine(En_sum (show 0<t*((j+1:ℕ):ℝ) by positivity)).summable.congr fun k=>?_
  congr 1;ring
 rw[hs.tsum_eq_add_tsum_ite 0,En_zero,mul_zero,Real.exp_zero,add_sub_cancel_left,<-tsum_div_const];refine tsum_congr fun x=>?_
 simp only[F];split_ifs
 . simp
 . rw[<-exp_nat_mul];congr 2;ring
end FCT
end

theorem Conjectures.EdgePublic.FerroCycleTiltPartition : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let R := fun l : ℕ => (l:ℝ)+3
let gap := fun l => 1-Real.cos (2*Real.pi/R l)
let bg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-3*(V l:ℝ)*t/2)*tot l t f
let Z := fun l t => bg l t (wt 0)

let weight := fun {l : ℕ} (q : ℕ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (q:ℝ)^((1:ℝ)/len σ x)

let modes := Fin 3 → ℤ
let energy := fun x : modes => 2*Real.pi^2*(∑ i, (x i:ℝ)^2)
let ht := fun (t : ℝ) (j : ℕ) => ∑' k : modes, Real.exp (-t*j*energy k)
∀ (β : ℕ → ℝ) (t : ℝ), (∀ l, 0 < β l) → 0 < t →
 Filter.Tendsto (fun l => β l/R l^2) Filter.atTop (nhds t) →

∀ q : ℕ, 1 ≤ q →
 let A := ∑' j : ℕ, (ht t (j+1)-1)/((j:ℝ)+1)
 Filter.Tendsto (fun l => bg l (β l) (weight q)/((V l+q-1).choose (q-1):ℝ))
 Filter.atTop (nhds (Real.exp (((q:ℝ)-1)*A))))) := by
  classical
  intro X E V tip net len wt tot av R gap bg Z weight modes energy ht β t hβ ht0 hlim q hq A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hA : A = FDD.S0 t 1 := FCT.A_eq ht0
  have hb : ∀ l, bg l (β l) (weight (r+1)) = ∑ w, FDD.hk (FCT.GW r (FSM.tau (l+3))) (β l) w w := by
    intro l
    rw [← FCT.tr_rep]
    have hw : ∀ σ : Equiv.Perm (X l), weight (r+1) σ = ∑ w : FCT.Wd (FSM.Tor (l+3)) r, if w ∘ σ = w then (1:ℝ) else 0 := fun σ => FCT.wt_rep r (l+3) σ _
    simp only [bg, tot, FSM.totf, hw]
    rfl
  have he : Real.exp ((((r+1:ℕ):ℝ)-1)*A) = Real.exp (FDD.S0 t 1)^r := by
    rw [hA, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [he]
  rcases Nat.eq_zero_or_pos r with h0 | hr
  · subst h0
    rw [pow_zero]
    refine tendsto_const_nhds.congr fun l => ?_
    rw [hb]
    have h1 : ∀ w : FCT.Wd (FSM.Tor (l+3)) 0, FDD.hk (FCT.GW 0 (FSM.tau (l+3))) (β l) w w = 1 := by
      intro w
      have h := FDD.hk_row (FCT.GW 0 (FSM.tau (l+3))) (FDD.gen_row _) (β l) w
      rw [Fintype.sum_eq_single w fun v hv => absurd (funext fun x => Subsingleton.elim (α := Fin 1) _ _) hv] at h
      exact h
    simp [h1]
  · refine (FCT.core r hr β t hβ ht0 hlim).congr fun l => ?_
    rw [hb, FCT.sumFF]
    rfl

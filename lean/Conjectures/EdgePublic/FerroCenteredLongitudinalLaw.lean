import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveSpinDeficit
import Conjectures.EdgePublic.FerroMicroscopicEndpointEntropy

/- 总缺额的中心化极限：哈特利基双向比较扇区权重与玻色齐次和，再对逐模乘积取极限。其余来自导入的已验证模块。 -/

namespace FCL
noncomputable section
open ZMod (stdAddChar)
open Complex (conj_im conj_re norm_I)
open Real (sq_sqrt exp exp_sum cos pi_pos sqrt exp_add exp_zero exp_le_exp add_one_le_exp rpow_natCast rpow_mul rpow_neg)
open Equiv (sum_comp Perm mulRight funSplitAt swap_apply_left swap_apply_right)
open Finset (prod_univ_sum univ prod_eq_zero sum_const card_univ sum_mul_sum sum_div sum_eq_zero prod_congr prod_nonneg sum_filter mem_insert mem_image mem_filter range mem_range mem_piAntidiag piAntidiag)
open FSM (Tor tau)
open Fintype (piFinset_univ card_perm card_fin piFinset)
open Matrix (mul_diagonal transpose_apply of_apply)
open Function (ne_iff update Injective update_self)
open Nat (cast_sub)
open FerroSpinGap (E₀ gap)
open Complex renaming I → cI
open Nat renaming factorial → fac
open Finset renaming mul_sum → msum
open Finset renaming sum_mul → summ
open Complex renaming exp → cxp
open Matrix renaming mul_apply → mapp
open Real renaming pi → rpi
open FSM renaming tip → ftip
open FerroSpinGap renaming R → gR,W → gW
alias ssl := Finset.sum_le_sum
alias pmd := Finset.prod_mul_distrib
alias nea := Real.norm_eq_abs
alias ier := ite_eq_right
alias iel := ite_eq_left
alias ddi := div_le_div_iff₀
alias dli := div_le_iff₀
alias aon := abs_of_nonneg
alias aop := abs_of_pos
alias sem := smul_eq_mul
alias nsm := nsmul_eq_mul
alias sqn := sq_nonneg
alias snn := Finset.sum_nonneg
alias uon := Function.update_of_ne
alias sls := Finset.single_le_sum
alias sad := Finset.sum_add_distrib
alias scm := Finset.sum_comm
alias plp := Finset.prod_le_prod₀
alias abn := abs_nonneg
alias pnn := pow_nonneg
alias mmm := mul_le_mul
alias cnn := Nat.cast_nonneg
alias nre := Complex.norm_real
alias scg := Finset.sum_congr
alias epo := Real.exp_pos
alias muv := Finset.mem_univ
alias ltr := le_trans
alias mll := mul_le_mul_of_nonneg_left
alias mlr := mul_le_mul_of_nonneg_right
alias mnn := mul_nonneg
lemma eleg {a b:ℝ} (h:a≤ b):exp a≤ exp b:=Real.exp_le_exp.mpr h
alias lltle := lt_of_lt_of_le
alias npnz := Nat.pos_of_ne_zero
alias ddr := div_le_div_of_nonneg_right
alias ppl := pow_le_pow_left₀
alias hsf := hasSum_sum_of_ne_finset_zero
alias swne := Equiv.swap_apply_of_ne_of_ne
section
open Matrix FDD
section one
variable (L:ℕ) [NeZero L]
def sh (u:ZMod L):ℝ:=(stdAddChar u:ℂ).im
def H1 (x k:ZMod L):ℝ:=(ch L (k*x)+sh L (k*x))/√(L:ℝ)
lemma sh_neg (u:ZMod L):sh L (-u)=- sh L u:=by
 unfold sh;rw[AddChar.map_neg_eq_conj,conj_im]
lemma ch_neg (u:ZMod L):ch L (-u)=ch L u:=by
 unfold ch;rw[AddChar.map_neg_eq_conj,conj_re]
lemma cs_sq (u:ZMod L):ch L u ^2+sh L u ^2=1:=by
 have h:‖(stdAddChar u:ℂ)‖=1:=AddChar.norm_apply _ _
 have:=Complex.sq_norm (stdAddChar u:ℂ)
 rw[h,Complex.normSq_apply]at this;unfold ch sh;linarith
lemma cas_mul (u v:ZMod L):(ch L u+sh L u)*(ch L v+sh L v)=ch L (u-v)+sh L (u+v):=by
 have h1:(stdAddChar (u-v):ℂ)=stdAddChar u*(starRingEnd ℂ) (stdAddChar v):=by
  rw[sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
 have h2:(stdAddChar (u+v):ℂ)=stdAddChar u*stdAddChar v:=AddChar.map_add_eq_mul _ _ _
 unfold ch sh;rw[h1,h2];simp only[Complex.mul_re,Complex.mul_im,conj_re,conj_im];ring
lemma H1_sq (x k:ZMod L):H1 L x k ^2≤2/L:=by
 have hL:(0:ℝ)<L:=by exact_mod_cast npnz (NeZero.ne L)
 unfold H1;rw[div_pow,sq_sqrt hL.le];refine ddr ?_ hL.le
 have:=cs_sq L (k*x)
 nlinarith[sqn (ch L (k*x)-sh L (k*x))]
lemma H1_zero (x:ZMod L):H1 L x 0=1/√(L:ℝ):=by
 unfold H1;rw[zero_mul];simp[ch,sh]
lemma cg_H (t:ℝ) (x y:ZMod L):hk (cg L) t x y=∑ k,exp (-t*(1-ch L k))*(H1 L x k*H1 L y k):=by
 have hL:(0:ℝ)<L:=by exact_mod_cast npnz (NeZero.ne L)
 rw[cg_kernel];have h0:∑ k,exp (-t*(1-ch L k))*sh L (k*(x+y))=0:=by
  have h:=sum_comp (Equiv.neg (ZMod L)) (fun k=>exp (-t*(1-ch L k))*sh L (k*(x+y)))
  simp only[Equiv.neg_apply,ch_neg,neg_mul,sh_neg,mul_neg,Finset.sum_neg_distrib]at h;simp only[neg_mul];linarith
 have h1:∀ k,exp (-t*(1-ch L k))*(H1 L x k*H1 L y k) =
   (1/(L:ℝ))*(exp (-t*(1-ch L k))*ch L (k*(x-y)))+(1/(L:ℝ))*(exp (-t*(1-ch L k))*sh L (k*(x+y))):=by
  intro k;unfold H1;rw[div_mul_div_comm,cas_mul,Real.mul_self_sqrt hL.le,← mul_sub,← mul_add];ring
 simp only[h1];rw[sad,← msum,← msum,h0];ring
end one
section three
variable (L:ℕ) [NeZero L]
def UU:Matrix (Tor L) (Tor L) ℝ:=Matrix.of fun x k=>∏ d,H1 L (x d) (k d)
def lam (k:Tor L):ℝ:=∑ d,(1-ch L (k d))
lemma lam_nonneg (k:Tor L):0≤lam L k:=snn fun d _=>by have:=ch_le L (k d);linarith
lemma G1_U (hL:3≤L) (t:ℝ):hk (G1 (tau L)) t=UU L*diagonal (fun k=>exp (-t*lam L k))*(UU L)ᵀ:=by
 ext x y;rw[G1_kernel L hL];simp only[cg_H];rw[prod_univ_sum,piFinset_univ,mapp];refine scg rfl fun k _=>?_
 rw[mul_diagonal,transpose_apply];simp only[UU,of_apply,lam];rw[pmd,pmd,← exp_sum,msum];ring
lemma UU1 (hL:3≤L):UU L*(UU L)ᵀ=1:=by
 have h:=G1_U L hL 0
 rw[hk_zero]at h;simpa using h.symm
lemma UU2 (hL:3≤L):(UU L)ᵀ*UU L=1:=mul_eq_one_comm.mp (UU1 L hL)
lemma G1_eig (hL:3≤L):G1 (tau L)=UU L*diagonal (lam L)*(UU L)ᵀ:=by
 ext x y;have h1:=hk_deriv (G1 (tau L)) 0 x y
 rw[hk_zero,mul_one]at h1;have h2:HasDerivAt (fun s=>hk (G1 (tau L)) s x y) (-(UU L*diagonal (lam L)*(UU L)ᵀ) x y) 0:=by
  have e:(fun s=>hk (G1 (tau L)) s x y)=fun s=>∑ k,UU L x k*exp (-s*lam L k)*UU L y k:=by
   funext s
   rw[G1_U L hL,mapp];exact scg rfl fun k _=>by rw[mul_diagonal,transpose_apply]
  rw[e,mapp,← Finset.sum_neg_distrib];refine HasDerivAt.fun_sum fun k _=>?_
  rw[mul_diagonal,transpose_apply];have h3:HasDerivAt (fun s:ℝ=>exp (-s*lam L k)) (-lam L k) 0:=by
   have:=((hasDerivAt_neg (0:ℝ)).mul_const (lam L k)).exp
   simpa using this
  exact((h3.const_mul (UU L x k)).mul_const (UU L y k)).congr_deriv (by ring)
 have:=h1.unique h2
 linarith
lemma UU_sq (x k:Tor L):UU L x k ^2≤8/(L:ℝ)^3:=by
 simp only[UU,of_apply];rw[← Finset.prod_pow]
 calc
  _≤∏ _d:Fin 3,(2/(L:ℝ)):=plp (fun _ _=>sqn _) fun d _=>H1_sq L _ _
  _=_:=by simp[div_pow];norm_num
lemma UU_zero (x y:Tor L):UU L x 0=UU L y 0:=by
 simp only[UU,of_apply,Pi.zero_apply,H1_zero]
lemma lam_ge (k:Tor L) (hk:k≠0):8/(L:ℝ)^2≤lam L k:=by
 have hL:(0:ℝ)<L:=by exact_mod_cast npnz (NeZero.ne L)
 obtain⟨d,hd⟩:=ne_iff.mp hk
 have h1:1-ch L (k d)≤lam L k:=sls (f:=fun d=>1-ch L (k d)) (fun d _=>by have:=ch_le L (k d);linarith) (muv d)
 refine ltr ?_ h1
 set m:=(k d).valMinAbs with hm
 have hm0:m≠0:=fun h=>hd (by simpa using(ZMod.valMinAbs_eq_zero _).mp h)
 have e:ch L (k d)=cos (2*rpi*m/L):=by rw[← ch_int,hm,ZMod.coe_valMinAbs]
 have hb:|2*rpi*m/L|≤rpi:=by
  have h2:=ZMod.valMinAbs_mem_Ioc (k d)
  have h3:|(m:ℝ)| *2≤L:=by
   have:|m| *2≤(L:ℤ):=by rw[← hm]at h2;rcases abs_cases m with⟨h,_⟩ | ⟨h,_⟩ <;> rw[h] <;> have:=h2.1 <;> have:=h2.2 <;> omega
   exact_mod_cast this
  rw[abs_div,abs_mul,aop (by positivity:0<2*rpi),aop hL,dli hL]
  nlinarith[pi_pos]
 have h2:=Real.cos_le_one_sub_mul_cos_sq hb
 have h4:(1:ℝ)≤(m:ℝ)^2:=by
  have:(1:ℤ)≤ m^2:=by have:0 < m^2:=(by positivity);omega
  exact_mod_cast this
 rw[e];have h5:2/rpi^2*(2*rpi*m/L)^2=8*(m:ℝ)^2/(L:ℝ)^2:=by
  have:=pi_pos.ne';field_simp;ring
 rw[h5]at h2;have:8/(L:ℝ)^2≤8*(m:ℝ)^2/(L:ℝ)^2:=ddr (by linarith) (by positivity)
 linarith
end three
section pl
variable {L:ℕ} [NeZero L] {p:ℕ}
abbrev YY (L p:ℕ):=Fin p→Tor L
def ph (k y:YY L p):ℝ:=∏ i,UU L (y i) (k i)
lemma ph_orth (hL:3≤L) (k k':YY L p):∑ y,ph k y*ph k' y=if k=k' then 1 else 0:=by
 simp only[ph,← pmd];rw[← piFinset_univ,← prod_univ_sum (fun _=>univ) (fun i (x:Tor L)=>UU L x (k i)*UU L x (k' i))]
 have h:∀ a b,∑ x,UU L x a*UU L x b=if a=b then (1:ℝ) else 0:=by
  intro a b;have:=congrFun (congrFun (UU2 L hL) a) b
  simpa [mapp,Matrix.one_apply]using this
 simp only[h];split_ifs with hk
 ·subst hk;simp
 ·obtain⟨i,hi⟩:=ne_iff.mp hk
  exact prod_eq_zero (muv i) (ier hi)
lemma ph_comp (hL:3≤L) (y y':YY L p):∑ k,ph k y*ph k y'=if y=y' then 1 else 0:=by
 simp only[ph,← pmd];rw[← piFinset_univ,← prod_univ_sum (fun _=>univ) (fun i (k:Tor L)=>UU L (y i) k*UU L (y' i) k)]
 have h:∀ a b,∑ k,UU L a k*UU L b k=if a=b then (1:ℝ) else 0:=by
  intro a b;have:=congrFun (congrFun (UU1 L hL) a) b
  simpa [mapp,Matrix.one_apply]using this
 simp only[h];split_ifs with hk
 ·subst hk;simp
 ·obtain⟨i,hi⟩:=ne_iff.mp hk
  exact prod_eq_zero (muv i) (ier hi)
lemma ph_perm (k y:YY L p) (ρ:Perm (Fin p)):ph (k∘ρ) (y∘ρ)=ph k y :=
 Equiv.prod_comp ρ (fun i=>UU L (y i) (k i))
def Sy (k y:YY L p):ℝ:=(1/(fac p:ℝ))*∑ ρ:Perm (Fin p),ph (k∘ρ) y
lemma Sy_perm (k y:YY L p) (σ:Perm (Fin p)):Sy k (y∘σ)=Sy k y:=by
 unfold Sy;have h:=sum_comp (mulRight σ) (fun ρ:Perm (Fin p)=>ph (k∘ρ) (y∘σ))
 refine congrArg (fun z=>(1/(fac p:ℝ))*z) (h.symm.trans (scg rfl fun ρ _=>?_))
 exact ph_perm (k∘ρ) y σ
def ww (k:YY L p):ℝ:=(1/(fac p:ℝ))*∑ ρ:Perm (Fin p),if k∘ρ=k then 1 else 0
lemma ww_dbl (k:YY L p) (s:Perm (Fin p)):(1/(fac p:ℝ))*((1/(fac p:ℝ)) *
  ∑ ρ:Perm (Fin p),∑ ρ':Perm (Fin p),if k∘ρ=k∘ρ'∘s then (1:ℝ) else 0)=ww k:=by
 have h:∀ ρ:Perm (Fin p),∑ ρ':Perm (Fin p),(if k∘ρ=k∘ρ'∘s then (1:ℝ) else 0)=∑ ρ':Perm (Fin p),if k∘ρ'=k then 1 else 0:=by
  intro ρ;rw[← sum_comp (mulRight (s*ρ⁻¹)) (fun ρ':Perm (Fin p)=>if k∘ρ'=k then (1:ℝ) else 0)]
  refine scg rfl fun ρ' _=>?_
  have e:((k∘ρ:Fin p→Tor L)=k∘ρ'∘s)=(k∘((mulRight (s*ρ⁻¹)) ρ':Perm (Fin p))=k):=by
   refine propext ⟨fun h=>?_,fun h=>?_⟩
   ·funext a
    have:=congrFun h (ρ⁻¹ a)
    have q:ρ (ρ⁻¹ a)=a:=ρ.apply_symm_apply a
    simp only[Function.comp]at this;rw[q]at this;exact this.symm
   ·funext a
    have:=congrFun h (ρ a)
    have q:ρ⁻¹ (ρ a)=a:=ρ.symm_apply_apply a
    have this:k (ρ' (s (ρ⁻¹ (ρ a))))=k (ρ a):=this
    rw[q]at this;exact this.symm
  simp only[e]
 simp only[h,sum_const,card_univ,card_perm,card_fin,nsm];unfold ww;have:(fac p:ℝ)≠0:=by positivity
 field_simp
lemma Sy_sq (hL:3≤L) (k:YY L p):∑ y,Sy k y*Sy k y=ww k:=by
 rw[← ww_dbl k 1];unfold Sy;have:∀ y:YY L p,(1/(fac p:ℝ))*(∑ ρ:Perm (Fin p),ph (k∘ρ) y)*((1/(fac p:ℝ))*∑ ρ:Perm (Fin p),ph (k∘ρ) y) =
   (1/(fac p:ℝ))*((1/(fac p:ℝ))*∑ ρ:Perm (Fin p),∑ ρ':Perm (Fin p),ph (k∘ρ) y*ph (k∘ρ') y):=by
  intro y;rw[← sum_mul_sum];ring
 rw[scg rfl fun y _=>this y,← msum,← msum]
 congr 2;rw[scm];refine scg rfl fun ρ _=>?_
 rw[scm];refine scg rfl fun ρ' _=>?_
 rw[ph_orth hL];rfl
lemma Sy_comp (hL:3≤L) (y y':YY L p):∑ k,Sy k y*Sy k y'=(1/(fac p:ℝ))*∑ ρ:Perm (Fin p),if y∘ρ=y' then 1 else 0:=by
 have a1:∀ k,Sy k y*Sy k y'=(1/(fac p:ℝ))*((1/(fac p:ℝ))*∑ ρ:Perm (Fin p),∑ ρ':Perm (Fin p),ph (k∘ρ) y*ph (k∘ρ') y'):=by
  intro k;unfold Sy;rw[← sum_mul_sum];ring
 rw[scg rfl fun k _=>a1 k,← msum,← msum]
 congr 1;have a2:∀ ρ ρ':Perm (Fin p),∑ k:YY L p,ph (k∘ρ) y*ph (k∘ρ') y'=if y∘(ρ⁻¹*ρ':Perm (Fin p))=y' then 1 else 0:=by
  intro ρ ρ';have h:∀ k:YY L p,ph (k∘ρ) y*ph (k∘ρ') y'=ph k (y∘(ρ⁻¹:Perm (Fin p)))*ph k (y'∘(ρ'⁻¹:Perm (Fin p))):=by
   intro k;have e1:=ph_perm k (y∘(ρ⁻¹:Perm (Fin p))) ρ
   have e2:=ph_perm k (y'∘(ρ'⁻¹:Perm (Fin p))) ρ'
   have e3:(y∘(ρ⁻¹:Perm (Fin p)))∘ρ=y:=by funext a;simp
   have e4:(y'∘(ρ'⁻¹:Perm (Fin p)))∘ρ'=y':=by funext a;simp
   rw[e3]at e1;rw[e4]at e2;rw[e1,e2]
  simp only[h];rw[ph_comp hL];congr 1;refine propext ⟨fun h=>?_,fun h=>?_⟩
  ·funext a;have:=congrFun h (ρ' a);simpa using this
  ·rw[← h];funext a;simp
 rw[scm];have a3:∀ ρ:Perm (Fin p),∑ k:YY L p,∑ ρ':Perm (Fin p),ph (k∘ρ) y*ph (k∘ρ') y'=∑ ρ':Perm (Fin p),if y∘ρ'=y' then 1 else 0:=by
  intro ρ;rw[scm];simp only[a2];exact sum_comp (Equiv.mulLeft ρ⁻¹) (fun ρ':Perm (Fin p)=>if y∘ρ'=y' then (1:ℝ) else 0)
 simp only[a3,sum_const,card_univ,card_perm,card_fin,nsm];have:(fac p:ℝ)≠0:=by positivity
 field_simp
lemma ww_hh (x:Tor L→ℝ):∑ k:YY L p,ww k*∏ i,x (k i)=hh x p:=by
 have h:=occ_sum (p:=p) x
 rw[scm]at h;have:(fac p:ℝ)≠0:=by positivity
 unfold hh;rw[← mul_right_inj' this,← h,msum];refine scg rfl fun k _=>?_
 unfold ww;rw[← mul_assoc,← mul_assoc,mul_one_div_cancel this,one_mul,summ];exact scg rfl fun ρ _=>by split_ifs <;> simp
end pl
end
section
open Matrix FDD
section jen
variable {n:Type} [Fintype n] [DecidableEq n]
lemma jen (A:Matrix n n ℝ) (hA:Aᵀ=A) (hp:∀ x:n→ℝ,0≤x ⬝ᵥ (A*ᵥx)) (t:ℝ) (v:n→ℝ) (hv:0<v ⬝ᵥ v) :
  (v ⬝ᵥ v)*exp (-t*((v ⬝ᵥ (A*ᵥv))/(v ⬝ᵥ v)))≤v ⬝ᵥ (hk A t*ᵥv):=by
 obtain⟨U,d,h1,h2,-,h3,h4⟩:=spec A hA hp
 have q:∀ g:n→ℝ,v ⬝ᵥ ((U*diagonal g*Uᵀ)*ᵥv)=∑ i,g i*((Uᵀ*ᵥv) i)^2:=by
  intro g;rw[← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose];simp only[dotProduct,mulVec_diagonal];exact scg rfl fun i _=>by ring
 have e1:v ⬝ᵥ v=∑ i,((Uᵀ*ᵥv) i)^2:=by
  have:=q (fun _=>1)
  rw[diagonal_one,mul_one,h1,one_mulVec]at this;simpa using this
 have e2:v ⬝ᵥ (A*ᵥv)=∑ i,d i*((Uᵀ*ᵥv) i)^2:=by
  have:=q d
  rwa [← h3]at this
 have e3:=q (fun i=>exp (-t*d i))
 rw[← h4]at e3;have hj:=convexOn_exp.map_sum_le (t:=univ) (w:=fun j=>((Uᵀ*ᵥv) j)^2/(v ⬝ᵥ v)) (p:=fun j=>-t*d j)
  (fun j _=>div_nonneg (sqn _) hv.le) (by rw[← sum_div,← e1,div_self hv.ne']) (fun j _=>Set.mem_univ _)
 simp only[sem]at hj;have e4:∑ j,((Uᵀ*ᵥv) j)^2/(v ⬝ᵥ v)*(-t*d j)=-t*((v ⬝ᵥ (A*ᵥv))/(v ⬝ᵥ v)):=by
  rw[e2,sum_div,msum];exact scg rfl fun j _=>by ring
 rw[e4]at hj;rw[e3]
 calc
  _≤(v ⬝ᵥ v)*∑ j,((Uᵀ*ᵥv) j)^2/(v ⬝ᵥ v)*exp (-t*d j):=mll hj hv.le
  _=_:=by rw[msum];exact scg rfl fun j _=>by field_simp
lemma bes2 {κ:Type} [Fintype κ] [DecidableEq κ] (v:κ→n→ℝ) (ho:∀ a b,v a ⬝ᵥ v b=if a=b then 1 else 0) (f:n→ℝ) :
  ∑ a,(v a ⬝ᵥ f)^2≤f ⬝ᵥ f:=by
 obtain⟨g,hg⟩:∃ g:n→ℝ,g=∑ a,(v a ⬝ᵥ f)•v a:=⟨_,rfl⟩
 have h2:f ⬝ᵥ g=∑ a,(v a ⬝ᵥ f)^2:=by
  rw[hg,dotProduct_sum];refine scg rfl fun a _=>?_
  rw[dotProduct_smul,dotProduct_comm f (v a),sem];ring
 have h3:g ⬝ᵥ g=∑ a,(v a ⬝ᵥ f)^2:=by
  have h0:g ⬝ᵥ g=∑ a,(v a ⬝ᵥ f)*(v a ⬝ᵥ g):=by
   nth_rewrite 1 [hg];rw[sum_dotProduct];exact scg rfl fun a _=>by rw[smul_dotProduct,sem]
  rw[h0];refine scg rfl fun a _=>?_
  have:v a ⬝ᵥ g=v a ⬝ᵥ f:=by
   rw[hg,dotProduct_sum];simp only[dotProduct_smul,ho,sem,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,muv,ite_true]
  rw[this];ring
 have h4:0≤(f-g) ⬝ᵥ (f-g):=snn fun _ _=>mul_self_nonneg _
 rw[sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm g f,h2,h3]at h4;linarith
end jen
variable {L:ℕ} [NeZero L] {p:ℕ}
lemma GB_ph (hL:3≤L) (t:ℝ) (y z:YY L p) :
  hk (GB p (tau L)) t y z=∑ k:YY L p,(∏ i,exp (-t*lam L (k i)))*(ph k y*ph k z):=by
 rw[PB_eq];have:∀ i,hk (G1 (tau L)) t (y i) (z i)=∑ k,exp (-t*lam L k)*(UU L (y i) k*UU L (z i) k):=by
  intro i;rw[G1_U L hL,mapp];exact scg rfl fun k _=>by rw[mul_diagonal,transpose_apply];ring
 simp only[this];rw[prod_univ_sum,piFinset_univ];refine scg rfl fun k _=>?_
 simp only[ph,pmd]
def xz (L:ℕ) [NeZero L] (t:ℝ) (k:Tor L):ℝ:=if k=0 then 0 else exp (-t*lam L k)
lemma co_sym (f:YY L p→ℝ) (hs:∀ (ρ:Perm (Fin p)) y,f (y∘ρ)=f y) (k:YY L p) :
  ∑ y,f y*ph k y=∑ y,f y*Sy k y:=by
 have h:∀ ρ:Perm (Fin p),∑ y,f y*ph (k∘ρ) y=∑ y,f y*ph k y:=by
  intro ρ;let e:YY L p ≃ YY L p:=⟨fun y=>y∘ρ,fun y=>y∘ρ.symm,fun y=>by funext a;simp,fun y=>by funext a;simp⟩
  rw[← sum_comp e];refine scg rfl fun y _=>?_
  change f (y∘ρ)*ph (k∘ρ) (y∘ρ)=_
  rw[hs,ph_perm]
 unfold Sy;have:∀ y,f y*((1/(fac p:ℝ))*∑ ρ:Perm (Fin p),ph (k∘ρ) y)=(1/(fac p:ℝ))*∑ ρ:Perm (Fin p),f y*ph (k∘ρ) y:=by
  intro y;rw[msum,msum,msum];exact scg rfl fun _ _=>by ring
 rw[scg rfl fun y _=>this y,← msum,scm,scg rfl fun ρ _=>h ρ]
 simp only[sum_const,card_univ,card_perm,card_fin,nsm];have:(fac p:ℝ)≠0:=by positivity
 field_simp
lemma co_zero (f:YY L p→ℝ) (hz:∀ (j:Fin p) y,∑ x,f (update y j x)=0) (k:YY L p) (j:Fin p) (hj:k j=0) :
  ∑ y,f y*ph k y=0:=by
 rw[← sum_comp (funSplitAt j (Tor L)).symm,Fintype.sum_prod_type_right]
 refine sum_eq_zero fun g _=>?_
 have e:∀ a,(funSplitAt j (Tor L)).symm (a,g)=update ((funSplitAt j (Tor L)).symm (0,g)) j a:=by
  intro a;funext i
  by_cases h:i=j
  ·subst h;simp[funSplitAt,Equiv.piSplitAt]
  ·simp[funSplitAt,Equiv.piSplitAt,h]
 have e2:∀ a,ph k ((funSplitAt j (Tor L)).symm (a,g))=ph k ((funSplitAt j (Tor L)).symm (0,g)):=by
  intro a;unfold ph;refine prod_congr rfl fun i _=>?_
  by_cases h:i=j
  ·subst h;rw[hj];exact UU_zero L _ _
  ·rw[e a,uon h]
 simp only[e2,← summ];rw[scg rfl fun a _=>by rw[e a],hz,zero_mul]
theorem up_tr (hL:3≤L) (t:ℝ) {ι:Type} [Fintype ι] [DecidableEq ι] (f:ι→YY L p→ℝ)
  (ho:∀ a b,f a ⬝ᵥ f b=if a=b then 1 else 0) (hs:∀ a (ρ:Perm (Fin p)) y,f a (y∘ρ)=f a y)
  (hz:∀ a (j:Fin p) y,∑ x,f a (update y j x)=0) :
  ∑ a,f a ⬝ᵥ (hk (GB p (tau L)) t*ᵥf a)≤hh (xz L t) p:=by
 have h1:∀ a,f a ⬝ᵥ (hk (GB p (tau L)) t*ᵥf a)=∑ k:YY L p,(∏ i,xz L t (k i))*(∑ y,f a y*Sy k y)^2:=by
  intro a;have q1:f a ⬝ᵥ (hk (GB p (tau L)) t*ᵥf a)=∑ k:YY L p,(∏ i,exp (-t*lam L (k i)))*(∑ y,f a y*ph k y)^2:=by
   simp only[dotProduct,mulVec,GB_ph hL,summ,msum];rw[scg rfl fun y _=>scm,scm]
   refine scg rfl fun k _=>?_
   rw[sq,sum_mul_sum,msum];refine scg rfl fun y _=>?_
   rw[msum];exact scg rfl fun z _=>by ring
  rw[q1];refine scg rfl fun k _=>?_
  by_cases hk0:∃ j,k j=0
  ·obtain⟨j,hj⟩:=hk0
   rw[← co_sym _ (hs a),co_zero _ (hz a) k j hj];ring
  ·push Not at hk0
   rw[co_sym _ (hs a)];congr 1;exact prod_congr rfl fun i _=>by unfold xz;rw[ier (hk0 i)]
 simp only[h1];rw[scm,← ww_hh];refine ssl fun k _=>?_
 rw[← msum,mul_comm (ww k)];refine mll ?_ (prod_nonneg fun i _=>by unfold xz;split_ifs <;> positivity)
 rw[← Sy_sq hL k];exact bes2 f ho (Sy k)
lemma ww_nonneg (k:YY L p):0≤ww k:=by
 unfold ww;exact mnn (by positivity) (snn fun _ _=>by split_ifs <;> norm_num)
lemma ww_pos (k:YY L p):0<ww k:=by
 unfold ww;refine mul_pos (by positivity) (lltle zero_lt_one ?_)
 have:=sls (f:=fun ρ:Perm (Fin p)=>if k∘ρ=k then (1:ℝ) else 0) (fun _ _=>by split_ifs <;> norm_num) (muv 1)
 refine ltr (le_of_eq ?_) this
 rw[iel];rfl
lemma pair_cases (k:YY L p) (ρ ρ':Perm (Fin p)) {i j:Fin p} (hij:i≠j)
  (h:∀ m,m≠i→m≠j→k (ρ m)=k (ρ' m)):k∘ρ=k∘ρ'∘(1:Perm (Fin p))∨k∘ρ=k∘ρ'∘(Equiv.swap i j):=by
 have hg:∀ g:Tor L→ℝ,g (k (ρ i))+g (k (ρ j))=g (k (ρ' i))+g (k (ρ' j)):=by
  intro g;have h1:=(sum_comp ρ (fun m=>g (k m))).trans (sum_comp ρ' (fun m=>g (k m))).symm
  have h2:∑ m,(g (k (ρ m))-g (k (ρ' m)))=0:=by rw[Finset.sum_sub_distrib,h1,sub_self]
  rw[Finset.sum_eq_add i j hij (fun m _ hm=>by rw[h m hm.1 hm.2,sub_self]) (fun h=>absurd (muv _) h) (fun h=>absurd (muv _) h)]at h2
  linarith
 have fin:∀ a b:Tor L,(∀ g:Tor L→ℝ,g a=g b)→a=b:=by
  intro a b h;have:=h (fun x=>if x=b then 1 else 0)
  by_contra hne
  simp[hne]at this
 have h0:=hg (fun x=>if x=k (ρ i) then 1 else 0)
 by_cases c1:k (ρ' i)=k (ρ i)
 ·left
  have c2:k (ρ j)=k (ρ' j):=fin _ _ fun g=>by have:=hg g;rw[c1]at this;linarith
  funext m
  change k (ρ m)=k (ρ' m)
  by_cases m1:m=i
  ·rw[m1,c1]
  ·by_cases m2:m=j
   ·rw[m2,c2]
   ·exact h m m1 m2
 ·have c3:k (ρ' j)=k (ρ i):=by
   by_contra hne
   simp only[ite_true,c1,hne,ite_false]at h0;split_ifs at h0 <;> norm_num at h0
  right
  have c2:k (ρ j)=k (ρ' i):=fin _ _ fun g=>by have:=hg g;rw[c3]at this;linarith
  funext m
  change k (ρ m)=k (ρ' (Equiv.swap i j m))
  by_cases m1:m=i
  ·rw[m1,swap_apply_left,c3]
  ·by_cases m2:m=j
   ·rw[m2,swap_apply_right,c2]
   ·rw[swne m1 m2];exact h m m1 m2
lemma coin (hL:3≤L) (k:YY L p) {i j:Fin p} (hij:i≠j) :
  ∑ y:YY L p,(if y i=y j then Sy k y*Sy k y else 0)≤128/(L:ℝ)^3*ww k:=by
 have hL0:(0:ℝ)<L:=by exact_mod_cast (by omega:0<L)
 have hM:∀ x a b:Tor L,|UU L x a*UU L x b|≤8/(L:ℝ)^3:=by
  intro x a b;have h1:=UU_sq L x a;have h2:=UU_sq L x b
  rw[abs_le];constructor <;> nlinarith[sqn (UU L x a+UU L x b),sqn (UU L x a-UU L x b)]
 have I:∀ k1 k2:YY L p,|∑ y:YY L p,(if y i=y j then ph k1 y*ph k2 y else 0)| ≤
   if ∀ m,m≠i→m≠j→k1 m=k2 m then 64/(L:ℝ)^3 else 0:=by
  intro k1 k2;have e1:∀ y:YY L p,(if y i=y j then ph k1 y*ph k2 y else 0) =
    ∑ x,∏ m,(UU L (y m) (k1 m)*UU L (y m) (k2 m)*(if m=i∨m=j then (if y m=x then 1 else 0) else 1)):=by
   intro y;have:∀ x,∏ m,(UU L (y m) (k1 m)*UU L (y m) (k2 m)*(if m=i∨m=j then (if y m=x then 1 else 0) else 1)) =
     ph k1 y*ph k2 y*(if y i=x∧y j=x then 1 else 0):=by
    intro x;rw[pmd,pmd];congr 1;split_ifs with hx
    ·refine Finset.prod_eq_one fun m _=>?_
     split_ifs with h1 h2
     ·rfl
     ·exfalso;rcases h1 with rfl | rfl
      ·exact h2 hx.1
      ·exact h2 hx.2
     ·rfl
    ·rw[not_and_or]at hx
     rcases hx with hx | hx
     ·exact prod_eq_zero (muv i) (by simp[hx])
     ·exact prod_eq_zero (muv j) (by simp[hx])
   simp only[this];rw[← msum];split_ifs with h
   ·rw[← h];simp
   ·have:∀ x,¬ (y i=x∧y j=x):=fun x hx=>h (hx.1.trans hx.2.symm)
    simp[this]
  simp only[e1];rw[scm];have e2:∀ x,∑ y:YY L p,∏ m,(UU L (y m) (k1 m)*UU L (y m) (k2 m)*(if m=i∨m=j then (if y m=x then 1 else 0) else 1)) =
    ∏ m,(if m=i∨m=j then UU L x (k1 m)*UU L x (k2 m) else if k1 m=k2 m then 1 else 0):=by
   intro x;rw[← piFinset_univ,← prod_univ_sum (fun _=>univ)
    (fun m (z:Tor L)=>UU L z (k1 m)*UU L z (k2 m)*(if m=i∨m=j then (if z=x then 1 else 0) else 1))]
   refine prod_congr rfl fun m _=>?_
   split_ifs with h h2
   ·simp
   ·have:=congrFun (congrFun (UU2 L hL) (k1 m)) (k2 m)
    simpa [mapp,Matrix.one_apply,h2]using this
   ·have:=congrFun (congrFun (UU2 L hL) (k1 m)) (k2 m)
    simpa [mapp,Matrix.one_apply,h2]using this
  simp only[e2];split_ifs with hall
  ·have e3:∀ x,|∏ m,(if m=i∨m=j then UU L x (k1 m)*UU L x (k2 m) else if k1 m=k2 m then 1 else 0)|≤(8/(L:ℝ)^3)^2:=by
    intro x;rw[Finset.prod_eq_mul i j hij (fun m _ hm=>by
     have:¬ (m=i∨m=j):=not_or.mpr hm
     rw[ier this,iel (hall m hm.1 hm.2)]) (fun h=>absurd (muv _) h) (fun h=>absurd (muv _) h),
     iel (Or.inl rfl),iel (Or.inr rfl),abs_mul,sq]
    exact mmm (hM _ _ _) (hM _ _ _) (abn _) (by positivity)
   refine(Finset.abs_sum_le_sum_abs _ _).trans ((ssl fun x _=>e3 x).trans (le_of_eq ?_))
   rw[sum_const,card_univ,cardT,nsm];push_cast;field_simp;ring
  ·push Not at hall
   obtain⟨m,m1,m2,m3⟩:=hall
   rw[sum_eq_zero,abs_zero];intro x _;refine prod_eq_zero (muv m) ?_
   rw[ier (not_or.mpr ⟨m1,m2⟩),ier m3]
 have e4:∑ y:YY L p,(if y i=y j then Sy k y*Sy k y else 0) =
   (1/(fac p:ℝ))*((1/(fac p:ℝ))*∑ ρ:Perm (Fin p),∑ ρ':Perm (Fin p),∑ y:YY L p,(if y i=y j then ph (k∘ρ) y*ph (k∘ρ') y else 0)):=by
  have:∀ y:YY L p,(if y i=y j then Sy k y*Sy k y else 0) =
    (1/(fac p:ℝ))*((1/(fac p:ℝ))*∑ ρ:Perm (Fin p),∑ ρ':Perm (Fin p),(if y i=y j then ph (k∘ρ) y*ph (k∘ρ') y else 0)):=by
   intro y;split_ifs
   ·unfold Sy;rw[← sum_mul_sum];ring
   ·simp
  rw[scg rfl fun y _=>this y,← msum,← msum]
  congr 2;rw[scm];refine scg rfl fun ρ _=>?_
  rw[scm]
 rw[e4];have e5:∀ ρ ρ':Perm (Fin p),∑ y:YY L p,(if y i=y j then ph (k∘ρ) y*ph (k∘ρ') y else 0) ≤
   64/(L:ℝ)^3*((if k∘ρ=k∘ρ'∘(1:Perm (Fin p)) then 1 else 0)+if k∘ρ=k∘ρ'∘(Equiv.swap i j) then 1 else 0):=by
  intro ρ ρ';refine(le_abs_self _).trans ((I _ _).trans ?_)
  have hp:(0:ℝ)≤64/(L:ℝ)^3:=by positivity
  split_ifs with h h1 h2 h2 h1 h2 h2
  ·linarith
  ·linarith
  ·linarith
  ·exact absurd (pair_cases k ρ ρ' hij h) (not_or.mpr ⟨h1,h2⟩)
  all_goals linarith
 have h1:=ww_dbl k 1
 have h2:=ww_dbl k (Equiv.swap i j)
 calc
  _≤(1/(fac p:ℝ))*((1/(fac p:ℝ))*∑ ρ:Perm (Fin p),∑ ρ':Perm (Fin p),
    64/(L:ℝ)^3*((if k∘ρ=k∘ρ'∘(1:Perm (Fin p)) then 1 else 0)+if k∘ρ=k∘ρ'∘(Equiv.swap i j) then 1 else 0)):=by
    refine mll (mll (ssl fun ρ _=>ssl fun ρ' _=>e5 ρ ρ') (by positivity)) (by positivity)
  _=64/(L:ℝ)^3*(ww k+ww k):=by
    simp only[← msum,sad];have:∀ A B c:ℝ,(1/(fac p:ℝ))*((1/(fac p:ℝ))*(c*(A+B)))=c*((1/(fac p:ℝ))*((1/(fac p:ℝ))*A)+(1/(fac p:ℝ))*((1/(fac p:ℝ))*B)):=by intro A B c;ring
    rw[this,h1,h2]
  _=_:=by ring
lemma nm (hL:3≤L) (k:YY L p) :
  ∑ y∈univ.filter (fun y:YY L p=>¬ Injective y),Sy k y*Sy k y≤128*(p:ℝ)^2/(L:ℝ)^3*ww k:=by
 classical
 rw[sum_filter]
 calc
  _≤∑ y:YY L p,∑ q:Fin p × Fin p,(if q.1≠q.2 then (if y q.1=y q.2 then Sy k y*Sy k y else 0) else 0):=by
    refine ssl fun y _=>?_
    have hn:∀ q:Fin p × Fin p,0≤(if q.1≠q.2 then (if y q.1=y q.2 then Sy k y*Sy k y else 0) else 0):=fun q=>by
     split_ifs <;> first | exact mul_self_nonneg _ | exact le_rfl
    split_ifs with h
    ·exact snn fun q _=>hn q
    ·unfold Injective at h
     push Not at h
     obtain⟨a,b,h1,h2⟩:=h
     refine ltr (le_of_eq ?_) (sls (fun q _=>hn q) (muv (a,b)))
     simp only;rw[iel h2,iel h1]
  _=∑ q:Fin p × Fin p,(if q.1≠q.2 then ∑ y:YY L p,(if y q.1=y q.2 then Sy k y*Sy k y else 0) else 0):=by
    rw[scm];refine scg rfl fun q _=>?_
    split_ifs <;> simp
  _≤∑ _q:Fin p × Fin p,128/(L:ℝ)^3*ww k:=by
    refine ssl fun q _=>?_
    split_ifs with h
    ·exact coin hL k h
    ·exact mnn (by positivity) (ww_nonneg k)
  _=_:=by
    rw[sum_const,card_univ,Fintype.card_prod,card_fin,nsm];push_cast;ring
end
section
open Matrix FDD
lemma hk_eig {n:Type} [Fintype n] [DecidableEq n] (A:Matrix n n ℝ) (hA:Aᵀ=A) (hp:∀ x:n→ℝ,0≤x ⬝ᵥ (A*ᵥx)) (t lam:ℝ) (v:n→ℝ) (hv:A*ᵥv=lam•v) :
  hk A t*ᵥv=exp (-t*lam)•v:=by
 obtain⟨U,d,h1,h2,-,h3,h4⟩:=spec A hA hp
 have e:diagonal d*ᵥ(Uᵀ*ᵥv)=lam•(Uᵀ*ᵥv):=by
  have:Uᵀ*ᵥ(A*ᵥv)=Uᵀ*ᵥ(lam•v):=by rw[hv]
  rw[h3,mulVec_mulVec,← mul_assoc,← mul_assoc,h2,one_mul,← mulVec_mulVec,mulVec_smul]at this;exact this
 have e2:diagonal (fun i=>exp (-t*d i))*ᵥ(Uᵀ*ᵥv)=exp (-t*lam)•(Uᵀ*ᵥv):=by
  funext i
  have h:=congrFun e i
  simp only[mulVec_diagonal,Pi.smul_apply,sem]at h ⊢
  by_cases h0:(Uᵀ*ᵥv) i=0
  ·rw[h0];simp
  ·rw[mul_right_cancel₀ h0 h]
 rw[h4,← mulVec_mulVec,← mulVec_mulVec,e2,mulVec_smul,mulVec_mulVec,h1,one_mulVec]
variable {L:ℕ} [NeZero L]
def ct (C:Finset (Tor L)):ℝ :=
 ∑ e:Tor L × Fin 3,if e.1∈C∧ftip e∈C then (1:ℝ) else 0
lemma tip_ne' (hL:3≤L) (e:Tor L × Fin 3):ftip e≠e.1:=by
 intro h;have:=congr_fun h e.2
 simp only[ftip,ite_true]at this;have h1:(1:ZMod L)≠0:=by
  have:Fact (1<L):=⟨by omega⟩
  exact one_ne_zero
 exact h1 (by simpa using this)
lemma tip_sum (g:Tor L→ℝ):∑ e:Tor L × Fin 3,g (ftip e)=3*∑ x,g x:=by
 rw[Fintype.sum_prod_type_right];have:∀ d:Fin 3,∑ x:Tor L,g (ftip (x,d))=∑ x,g x:=by
  intro d;exact sum_comp (Equiv.addRight (fun i:Fin 3=>if i=d then (1:ZMod L) else 0)) g
 simp only[this,sum_const,card_univ,card_fin,nsm];push_cast;ring
lemma G1_nn {t:ℝ} (ht:0≤t) (x y:Tor L):0≤hk (G1 (tau L)) t x y:=hk_nonneg _ (gen_off _) ht _ _
lemma G1_row1 (t:ℝ) (x:Tor L):∑ y,hk (G1 (tau L)) t x y=1:=hk_row _ (gen_row _) t x
lemma two (hL:3≤L) {t κ:ℝ} (ht:0≤t) (hκ:∀ x y:Tor L,hk (G1 (tau L)) t x y≤κ)
  (A:Finset (Tor L)) (hA:A.card=2) :
  ∑ e:Tor L × Fin 3,∑ C,hk (FME.GF (tau L)) t A C*(if e.1∈C∧ftip e∈C then (1:ℝ) else 0)≤12*κ:=by
 classical
 obtain⟨x,y,hxy,rfl⟩:=Finset.card_eq_two.mp hA
 have hκ0:0≤κ:=(G1_nn ht x x).trans (hκ x x)
 have h:∀ e:Tor L × Fin 3,∑ C,hk (FME.GF (tau L)) t {x,y} C*(if e.1∈C∧ftip e∈C then (1:ℝ) else 0) ≤
   2*κ*(hk (G1 (tau L)) t x e.1+hk (G1 (tau L)) t x (ftip e)):=by
  intro e;have hne:=tip_ne' hL e
  let φ:Tor L→ℝ:=fun z=>(if z=e.1 then 1 else 0)+(if z=ftip e then 1 else 0)
  have h0:∀ z,0≤φ z:=fun z=>by dsimp only[φ];split_ifs <;> norm_num
  have hl:=FME.lig (tau L) (tau_swap L) ht φ h0 {x,y}
  have hs:∀ z,∑ w,hk (G1 (tau L)) t z w*φ w=hk (G1 (tau L)) t z e.1+hk (G1 (tau L)) t z (ftip e):=by
   intro z;simp only[φ,mul_add,sad,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',muv,ite_true]
  rw[Finset.prod_pair hxy,hs,hs]at hl;refine(ssl fun C _=>?_).trans (hl.trans ?_)
  ·have hn:=FME.PF_nonneg (tau L) ht {x,y} C
   by_cases hC:C.card=({x,y}:Finset (Tor L)).card
   ·refine mll ?_ hn
    split_ifs with hh
    ·have:({e.1,ftip e}:Finset (Tor L))=C:=by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      ·intro z hz
       rcases mem_insert.mp hz with rfl | hz
       ·exact hh.1
       ·rw[Finset.mem_singleton.mp hz];exact hh.2
      ·rw[hC,hA,Finset.card_pair hne.symm]
     rw[← this,Finset.prod_pair hne.symm];simp only[φ,ite_true,hne,hne.symm,ite_false];norm_num
    ·exact prod_nonneg fun z _=>h0 z
   ·rw[FME.PF_card (tau L) t _ _ hC,zero_mul,zero_mul]
  ·rw[mul_comm]
   refine mlr ?_ (by linarith[G1_nn ht x e.1,G1_nn ht x (ftip e)])
   linarith[hκ y e.1,hκ y (ftip e)]
 refine(ssl fun e _=>h e).trans (le_of_eq ?_)
 rw[← msum,sad,tip_sum (fun z=>hk (G1 (tau L)) t x z),Fintype.sum_prod_type]
 simp only[sum_const,card_univ,card_fin,nsm];rw[← msum,G1_row1];push_cast;ring
lemma tot_mono {X I:Type} [Fintype X] [DecidableEq X] [Fintype I] (τ:I→Perm X) {g:ℝ} (hg:0≤g)
  (f f':Perm X→ℝ) (h:∀ σ,f σ≤f' σ):FSM.totf τ g f≤FSM.totf τ g f' :=
 (FSM.tot_summable τ g f).tsum_le_tsum (fun n=>mll (ssl fun _ _=>h _) (by positivity)) (FSM.tot_summable τ g f')
lemma many (hL:3≤L) {t κ:ℝ} (ht:0≤t) (hκ:∀ x y:Tor L,hk (G1 (tau L)) t x y≤κ)
  (B:Finset (Tor L)):∑ C,hk (FME.GF (tau L)) t B C*ct C≤6*(B.card:ℝ)^2*κ:=by
 classical
 have hκ0:0≤κ:=(G1_nn ht 0 0).trans (hκ 0 0)
 have h:∀ e:Tor L × Fin 3,∑ C,hk (FME.GF (tau L)) t B C*(if e.1∈C∧ftip e∈C then (1:ℝ) else 0) ≤
   ∑ A∈B.powersetCard 2,∑ C,hk (FME.GF (tau L)) t A C*(if e.1∈C∧ftip e∈C then (1:ℝ) else 0):=by
  intro e;have hne:=tip_ne' hL e
  simp only[FME.PF_avg];rw[← msum,← FSM.tot_sum];refine mll (tot_mono _ (by linarith) _ _ fun σ=>?_) (epo _).le
  have hn:∀ A∈B.powersetCard 2,(0:ℝ)≤(if e.1∈A.image σ∧ftip e∈A.image σ then (1:ℝ) else 0):=fun _ _=>by split_ifs <;> norm_num
  split_ifs with hh
  ·obtain⟨a,ha,ha'⟩:=mem_image.mp hh.1
   obtain⟨b,hb,hb'⟩:=mem_image.mp hh.2
   have hab:a≠b:=by rintro rfl;exact hne (hb'.symm.trans ha')
   have hm:({a,b}:Finset (Tor L))∈B.powersetCard 2:=by
    refine Finset.mem_powersetCard.mpr ⟨?_,Finset.card_pair hab⟩
    intro z hz;rcases mem_insert.mp hz with rfl | hz
    ·exact ha
    ·rw[Finset.mem_singleton.mp hz];exact hb
   refine ltr (le_of_eq ?_) (sls hn hm)
   rw[iel];exact⟨mem_image.mpr ⟨a,by simp,ha'⟩,mem_image.mpr ⟨b,by simp,hb'⟩⟩
  ·exact snn hn
 unfold ct;simp only[msum];rw[scm];refine(ssl fun e _=>h e).trans ?_
 rw[scm];refine(ssl fun A hA=>two hL ht hκ A (Finset.mem_powersetCard.mp hA).2).trans ?_
 rw[sum_const,Finset.card_powersetCard,nsm,Nat.cast_choose_two];nlinarith[mnn (cnn (α:=ℝ) B.card) hκ0]
lemma GF_psd (x:Finset (Tor L)→ℝ):0≤x ⬝ᵥ (FME.GF (tau L)*ᵥx):=by
 unfold FME.GF;rw[gen_quad _ (FME.im_inv (tau L) (tau_swap L))];positivity
theorem contact (hL:3≤L) {t κ:ℝ} (ht:0≤t) (hκ:∀ x y:Tor L,hk (G1 (tau L)) t x y≤κ)
  (Φ:Finset (Tor L)→ℝ) (lam:ℝ) (hΦ:FME.GF (tau L)*ᵥΦ=lam•Φ) (p:ℕ) (hp:∀ A,A.card≠p→Φ A=0) :
  ∑ A,Φ A^2*ct A≤exp (2*t*lam)*(6*(p:ℝ)^2*κ)*∑ A,Φ A^2:=by
 have hs:=FME.PF_symm (tau L) (tau_swap L) t
 have hn:=FME.PF_nonneg (tau L) ht
 have c0:∀ A:Finset (Tor L),0≤ct A:=fun A=>snn fun _ _=>by split_ifs <;> norm_num
 have h1:=hk_eig (FME.GF (tau L)) (FME.GF_tr _ (tau_swap L)) GF_psd t lam Φ hΦ
 have h2:∀ A,Φ A^2≤exp (2*t*lam)*∑ B,hk (FME.GF (tau L)) t A B*Φ B^2:=by
  intro A;have e:=congrFun h1 A
  simp only[mulVec,dotProduct,Pi.smul_apply,sem]at e;have cs:=Finset.sum_mul_sq_le_sq_mul_sq univ (fun B=>sqrt (hk (FME.GF (tau L)) t A B)) (fun B=>sqrt (hk (FME.GF (tau L)) t A B)*Φ B)
  simp only[← mul_assoc,Real.mul_self_sqrt (hn A _),mul_pow,sq_sqrt (hn A _),FME.PF_row,one_mul,e]at cs;have:exp (2*t*lam)*exp (-t*lam)^2=1:=by
   rw[sq,← exp_add,← exp_add];ring_nf;exact exp_zero
  calc
   Φ A^2=exp (2*t*lam)*(exp (-t*lam)^2*Φ A^2):=by rw[← mul_assoc,this,one_mul]
   _≤_:=mll cs (epo _).le
 calc
  _≤∑ A,exp (2*t*lam)*(∑ B,hk (FME.GF (tau L)) t A B*Φ B^2)*ct A :=
    ssl fun A _=>mlr (h2 A) (c0 A)
  _=exp (2*t*lam)*∑ B,Φ B^2*∑ A,hk (FME.GF (tau L)) t B A*ct A:=by
    simp only[mul_assoc,← msum,summ];rw[scm];congr 1;refine scg rfl fun B _=>?_
    rw[msum];exact scg rfl fun A _=>by rw[hs A B];ring
  _≤exp (2*t*lam)*∑ B,Φ B^2*(6*(p:ℝ)^2*κ):=by
    refine mll (ssl fun B _=>?_) (epo _).le
    by_cases hB:B.card=p
    ·rw[← hB];exact mll (many hL ht hκ B) (sqn _)
    ·rw[hp B hB];simp
  _=_:=by rw[← summ];ring
end
section
open Matrix FDD
section lift
variable {X:Type} [Fintype X] [DecidableEq X] {p:ℕ}
lemma cnt_ord (A:Finset X) (hA:A.card=p) :
  (univ.filter fun y:Fin p→X=>Injective y∧univ.image y=A).card=p.factorial:=by
 classical
 let y0:Fin p→X:=fun k=>((A.equivFinOfCardEq hA).symm k:X)
 have i0:Injective y0:=fun a b h=>(A.equivFinOfCardEq hA).symm.injective (Subtype.ext h)
 have r0:∀ x,x∈A↔∃ k,y0 k=x:=fun x=>⟨fun h=>⟨A.equivFinOfCardEq hA ⟨x,h⟩,by simp[y0]⟩,by rintro⟨k,rfl⟩;exact((A.equivFinOfCardEq hA).symm k).2⟩
 have hc:p.factorial=(univ:Finset (Perm (Fin p))).card:=by rw[card_univ,card_perm,card_fin]
 rw[hc];symm;refine Finset.card_bij (fun ρ _=>y0∘ρ) ?_ ?_ ?_
 ·intro ρ _
  refine mem_filter.mpr ⟨muv _,i0.comp ρ.injective,?_⟩
  ext x;rw[r0,mem_image];exact⟨fun ⟨k,_,h⟩=>⟨ρ k,h⟩,fun ⟨k,h⟩=>⟨ρ.symm k,muv _,by simp[h]⟩⟩
 ·intro ρ _ ρ' _ h
  exact Equiv.ext fun k=>i0 (congrFun h k)
 ·intro y hy
  obtain⟨-,h1,h2⟩:=mem_filter.mp hy
  have hex:∀ k,∃ k',y0 k'=y k:=fun k=>(r0 _).mp (h2 ▸ Finset.mem_image_of_mem _ (muv k))
  choose r hr using hex
  have hri:Injective r:=fun a b hab=>h1 (by rw[← hr,← hr,hab])
  exact⟨Equiv.ofBijective r (Finite.injective_iff_bijective.mp hri),muv _,funext hr⟩
def lf (p:ℕ) (Φ:Finset X→ℝ) (y:Fin p→X):ℝ :=
 if Injective y then Φ (univ.image y)/sqrt p.factorial else 0
lemma ord_sum (G:Finset X→ℝ) (hG:∀ A,A.card≠p→G A=0) :
  ∑ y:Fin p→X,(if Injective y then G (univ.image y)/p.factorial else 0)=∑ A,G A:=by
 classical
 have h:∀ y:Fin p→X,(if Injective y then G (univ.image y)/p.factorial else 0) =
   ∑ A,if Injective y∧univ.image y=A then G A/p.factorial else 0:=by
  intro y;split_ifs with h
  ·simp[h]
  ·simp[h]
 simp only[h];rw[scm];refine scg rfl fun A _=>?_
 rw[← sum_filter,sum_const,nsm]
 by_cases hA:A.card=p
 ·rw[cnt_ord A hA]
  have:(fac p:ℝ)≠0:=by positivity
  field_simp
 ·rw[hG A hA];simp
lemma sf (p:ℕ):sqrt (fac p:ℝ)*sqrt (fac p:ℝ)=p.factorial:=Real.mul_self_sqrt (by positivity)
lemma lf_dot (Φ Ψ:Finset X→ℝ) (hΦ:∀ A,A.card≠p→Φ A=0):lf p Φ ⬝ᵥ lf p Ψ=∑ A,Φ A*Ψ A:=by
 rw[← ord_sum (p:=p) (fun A=>Φ A*Ψ A) (fun A h=>by simp only[hΦ A h,zero_mul])]
 unfold dotProduct lf;refine scg rfl fun y _=>?_
 split_ifs
 ·rw[div_mul_div_comm,sf]
 ·ring
lemma lf_perm (Φ:Finset X→ℝ) (y:Fin p→X) (ρ:Perm (Fin p)):lf p Φ (y∘ρ)=lf p Φ y:=by
 unfold lf;have h1:Injective (y∘ρ)↔Injective y:=Equiv.injective_comp ρ y
 have h2:univ.image (y∘ρ)=univ.image y:=by
  ext x;simp only[mem_image,muv,true_and,Function.comp];exact⟨fun ⟨k,h⟩=>⟨ρ k,h⟩,fun ⟨k,h⟩=>⟨ρ.symm k,by simp[h]⟩⟩
 rw[h2]
 by_cases h:Injective y
 ·rw[iel h,iel (h1.mpr h)]
 ·rw[ier h,ier (mt h1.mp h)]
lemma lf_zero (Φ:Finset X→ℝ) (hz:∀ B:Finset X,B.card+1=p→∑ x,(if x∈B then 0 else Φ (insert x B))=0)
  (j:Fin p) (y:Fin p→X):∑ x,lf p Φ (update y j x)=0:=by
 classical
 let O:=(univ.erase j).image y
 have him:∀ x,univ.image (update y j x)=insert x O:=by
  intro x;ext z;simp only[O,mem_image,muv,true_and,mem_insert,Finset.mem_erase,and_true]
  constructor
  ·rintro⟨k,hk⟩
   by_cases h:k=j
   ·subst h;rw[update_self]at hk;exact Or.inl hk.symm
   ·rw[uon h]at hk;exact Or.inr ⟨k,h,hk⟩
  ·rintro(h | ⟨k,h,hk⟩)
   ·exact⟨j,by rw[update_self,h]⟩
   ·exact⟨k,by rw[uon h,hk]⟩
 by_cases hi:Set.InjOn y (univ.erase j:Finset (Fin p))
 ·have hO:O.card+1=p:=by
   rw[Finset.card_image_of_injOn hi,Finset.card_erase_of_mem (muv _),card_univ,card_fin];have:=j.pos;omega
  have hii:∀ x,Injective (update y j x)↔x ∉ O:=by
   intro x;have hq:Injective (update y j x)↔(univ.image (update y j x)).card=(univ:Finset (Fin p)).card:=by
    rw[Finset.card_image_iff,Finset.coe_univ,Set.injOn_univ]
   rw[hq,him,card_univ,card_fin]
   constructor
   ·intro h hx;rw[Finset.insert_eq_of_mem hx]at h;omega
   ·intro h;rw[Finset.card_insert_of_notMem h,hO]
  have:∀ x,lf p Φ (update y j x)=(if x∈O then 0 else Φ (insert x O))/sqrt p.factorial:=by
   intro x;unfold lf;rw[him]
   by_cases h:x∈O
   ·rw[ier (mt (hii x).mp (not_not.mpr h)),iel h,zero_div]
   ·rw[iel ((hii x).mpr h),ier h]
  simp only[this];rw[← sum_div,hz O hO,zero_div]
 ·refine sum_eq_zero fun x _=>?_
  unfold lf;rw[ier];intro h;refine hi fun a ha b hb hab=>h ?_
  have ha':a≠j:=by simpa using ha
  have hb':b≠j:=by simpa using hb
  rw[uon ha',uon hb',hab]
end lift
variable {L:ℕ} [NeZero L] {p:ℕ}
lemma lf_GA (Φ:Finset (Tor L)→ℝ) (lam:ℝ) (hΦ:FME.GF (tau L)*ᵥΦ=lam•Φ) :
  GA p (tau L)*ᵥlf p Φ=lam•lf p Φ:=by
 funext y
 have h:=congrFun hΦ (univ.image y)
 unfold GA;unfold FME.GF at h;rw[gen_mulVec]at h ⊢;rw[Pi.smul_apply,sem]at h ⊢;have e1:∀ i,univ.image (st (tau L) i y)=(univ.image y).image (tau L i):=by
  intro i;rw[Finset.image_image];rfl
 have e2:∀ i,Injective (st (tau L) i y)↔Injective y:=fun i=>(tau L i).injective.of_comp_iff y
 unfold lf;simp only[e1,e2];split_ifs with hy
 ·simp only[← sub_div,← sum_div]
  rw[← mul_div_assoc,h,mul_div_assoc]
 ·simp
lemma lf_me (hL:3≤L) (Φ:Finset (Tor L)→ℝ) (y:Fin p→Tor L) (e:Tor L × Fin 3) :
  lf p Φ y*me (tau L e) (lf p Φ) y=2*(lf p Φ y^2*if e.1∈univ.image y∧ftip e∈univ.image y then 1 else 0):=by
 classical
 by_cases hy:Injective y
 swap
 ·have:lf p Φ y=0:=by unfold lf;rw[ier hy]
  rw[this];ring
 have hne:=tip_ne' hL e
 by_cases hc:e.1∈univ.image y∧ftip e∈univ.image y
 ·rw[iel hc]
  obtain⟨i,-,hi⟩:=mem_image.mp hc.1
  obtain⟨j,-,hj⟩:=mem_image.mp hc.2
  have hij:i≠j:=by rintro rfl;exact hne (hj.symm.trans hi)
  have si:tau L e (y i)=y j:=by rw[hi,hj];exact swap_apply_left _ _
  have sj:tau L e (y j)=y i:=by rw[hi,hj];exact swap_apply_right _ _
  have so:∀ k,k≠i∧k≠j→tau L e (y k)=y k:=fun k hk =>
   swne (fun h=>hk.1 (hy (h.trans hi.symm))) (fun h=>hk.2 (hy (h.trans hj.symm)))
  have z1:lf p Φ (update y i (y j))=0:=by
   unfold lf;rw[ier];intro h;exact hij (h (by rw[update_self,uon hij.symm]))
  have z2:lf p Φ (update y j (y i))=0:=by
   unfold lf;rw[ier];intro h;exact hij (h (by rw[update_self,uon hij]))
  have z3:lf p Φ (fun k=>tau L e (y k))=lf p Φ y:=by
   rw[← lf_perm Φ y (Equiv.swap i j)];congr 1;funext k
   simp only[Function.comp]
   by_cases h1:k=i
   ·rw[h1,swap_apply_left,si]
   ·by_cases h2:k=j
    ·rw[h2,swap_apply_right,sj]
    ·rw[swne h1 h2,so k ⟨h1,h2⟩]
  unfold me;rw[z3,Finset.sum_eq_add i j hij (fun k _ hk=>by rw[so k hk,Function.update_eq_self,sub_self])
   (fun h=>absurd (muv _) h) (fun h=>absurd (muv _) h),si,sj,z1,z2]
  ring
 ·rw[ier hc,me_zero]
  ·ring
  ·intro i j hij
   by_contra hn
   push Not at hn
   have hm:∀ k,tau L e (y k)≠y k→y k=e.1∨y k=ftip e:=by
    intro k hk;by_contra h;push Not at h;exact hk (swne h.1 h.2)
   have mi:∀ k,y k∈univ.image y:=fun k=>Finset.mem_image_of_mem _ (muv k)
   rcases hm i hn.1 with a | a <;> rcases hm j hn.2 with b | b
   ·exact hij (hy (a.trans b.symm))
   ·exact hc ⟨a ▸ mi i,b ▸ mi j⟩
   ·exact hc ⟨b ▸ mi j,a ▸ mi i⟩
   ·exact hij (hy (a.trans b.symm))
lemma lf_en (hL:3≤L) (Φ:Finset (Tor L)→ℝ) (lam:ℝ) (hΦ:FME.GF (tau L)*ᵥΦ=lam•Φ) (hp:∀ A,A.card≠p→Φ A=0) :
  lf p Φ ⬝ᵥ (GB p (tau L)*ᵥlf p Φ)=lam*∑ A,Φ A^2+∑ A,Φ A^2*ct A:=by
 have h1:GB p (tau L)=GA p (tau L)+(GB p (tau L)-GA p (tau L)):=by abel
 rw[h1,add_mulVec,dotProduct_add,lf_GA Φ lam hΦ,dotProduct_smul,lf_dot Φ Φ hp,sem];congr 1
 ·congr 1;exact scg rfl fun A _=>(sq _).symm
 ·rw[← ord_sum (p:=p) (fun A=>Φ A^2*ct A) (fun A h=>by simp only[hp A h];ring)]
  unfold dotProduct;refine scg rfl fun y _=>?_
  rw[M_eq];have:lf p Φ y*(1/2*∑ e,me (tau L e) (lf p Φ) y)=1/2*∑ e,lf p Φ y*me (tau L e) (lf p Φ) y:=by
   rw[← msum];ring
  rw[this];simp only[lf_me hL,← msum];unfold ct lf;split_ifs with hy
  ·rw[div_pow,sq_sqrt (by positivity)];ring
  ·simp
section exs
open FerroSpinGap
variable {l p:ℕ}
def ex (φ:HSec l p→ℝ) (A:Finset (Tor (l+3))):ℝ:=if h:A.card=p then φ ⟨A,h⟩ else 0
lemma ex_out (φ:HSec l p→ℝ) (A:Finset (Tor (l+3))) (h:A.card≠p):ex φ A=0:=dif_neg h
lemma ex_in (φ:HSec l p→ℝ) (A:Finset (Tor (l+3))) (h:A.card=p):ex φ A=φ ⟨A,h⟩:=dif_pos h
lemma ex_sum (G:Finset (Tor (l+3))→ℝ) (hG:∀ A,A.card≠p→G A=0):∑ A,G A=∑ A:HSec l p,G A.1:=by
 classical
 have h1:∑ A,G A=∑ A∈univ.filter (fun A:Finset (Tor (l+3))=>A.card=p),G A :=
  (Finset.sum_filter_of_ne (fun A _ h=>by by_contra hc;exact h (hG A hc))).symm
 rw[h1];exact Finset.sum_subtype _ (fun A=>by simp) G
lemma ex_eig (φ:HSec l p→ℝ) (lam:ℝ) (h:HMat l p*ᵥφ=lam•φ) :
  FME.GF (tau (l+3))*ᵥex φ=lam•ex φ:=by
 funext A
 have hc:∀ e,(A.image (tau (l+3) e)).card=A.card:=fun e=>Finset.card_image_of_injective _ (tau (l+3) e).injective
 unfold FME.GF;rw[gen_mulVec,Pi.smul_apply,sem]
 by_cases hA:A.card=p
 ·have h:=congrFun h ⟨A,hA⟩
  rw[HMat_eq_sum,smul_mulVec,Pi.smul_apply,sum_mulVec,Finset.sum_apply,sem,Pi.smul_apply,sem]at h;rw[ex_in φ A hA,← h];refine congrArg (fun z=>(1/2:ℝ)*z) (scg rfl fun e _=>?_)
  rw[sub_mulVec,one_mulVec,Pi.sub_apply,permMat_swap_mulVec,ex_in φ _ ((hc e).trans hA)]
  rfl
 ·rw[ex_out φ A hA,sum_eq_zero (fun e _=>by rw[ex_out φ _ (by rw[hc];exact hA),sub_zero])];ring
lemma ex_zero (φ:HSec l p→ℝ) (h:φ∈KSub l p) (B:Finset (Tor (l+3))) (hB:B.card+1=p) :
  ∑ x,(if x∈B then 0 else ex φ (insert x B))=0:=by
 classical
 subst hB;have h4:Sp l B.card φ=0:=h
 have h5:=congrFun h4 ⟨B,rfl⟩
 simp only[Sp,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply]at h5;have h1:∑ x,(if x∈B then 0 else ex φ (insert x B))=∑ x∈univ.filter (fun x=>x ∉ B),(if x∈B then 0 else ex φ (insert x B)) :=
  (Finset.sum_filter_of_ne (fun x _ h=>by intro hc;exact h (by simp[hc]))).symm
 rw[h1,← h5];refine(Finset.sum_subtype _ (fun x=>by simp) _).trans (scg rfl fun x _=>?_)
 rw[ier x.2,ex_in φ _ (Finset.card_insert_of_notMem x.2)]
lemma kb_in (i j:Fin (kDim l p)):∑ A,ex (kBasis l p i).1.ofLp A*ex (kBasis l p j).1.ofLp A=if i=j then 1 else 0:=by
 rw[ex_sum (p:=p) _ (fun A h=>by rw[ex_out _ A h,zero_mul])]
 have h1:inner ℝ (kBasis l p j) (kBasis l p i)=if j=i then (1:ℝ) else 0:=orthonormal_iff_ite.mp (kBasis l p).orthonormal j i
 change inner ℝ (kBasis l p j).1 (kBasis l p i).1=_ at h1
 rw[EuclideanSpace.inner_eq_star_dotProduct]at h1;simp only[star_trivial,dotProduct]at h1;rw[show (if i=j then (1:ℝ) else 0)=if j=i then 1 else 0 by simp only[eq_comm],← h1]
 exact scg rfl fun A _=>by rw[ex_in _ A.1 A.2,ex_in _ A.1 A.2]
lemma kb_ker (i:Fin (kDim l p)):(kBasis l p i).1.ofLp∈KSub l p:=by
 obtain⟨ψ,h1,h2⟩:=(kBasis l p i).2
 rw[← h2];exact h1
end exs
open FerroSpinGap in
theorem W_up (l p:ℕ) (hp:2*p≤V l) {t t0 κ M:ℝ} (ht:0<t) (ht0:0≤t0) (hκ:∀ x y:Tor (l+3),hk (G1 (tau (l+3))) t0 x y≤κ) :
  W l t p≤exp (t*(exp (2*t0*M)*(6*(p:ℝ)^2*κ)))*hh (xz (l+3) t) p+exp (-t*M/2)*W l (t/2) p:=by
 classical
 have hL:3≤l+3:=by omega
 have hκ0:0≤κ:=(G1_nn ht0 0 0).trans (hκ 0 0)
 let Φ:Fin (kDim l p)→Finset (Tor (l+3))→ℝ:=fun i=>ex (kBasis l p i).1.ofLp
 have hΦ0:∀ i A,A.card≠p→Φ i A=0:=fun i A h=>ex_out _ A h
 have hin:∀ i j,∑ A,Φ i A*Φ j A=if i=j then 1 else 0:=kb_in
 have heig:∀ i,FME.GF (tau (l+3))*ᵥΦ i=kEval l p i•Φ i:=fun i=>ex_eig _ _ (HK_kBasis l p i)
 have hz:∀ i (B:Finset (Tor (l+3))),B.card+1=p→∑ x,(if x∈B then 0 else Φ i (insert x B))=0 :=
  fun i B hB=>ex_zero _ (kb_ker i) B hB
 have hun:∀ i,∑ A,Φ i A^2=1:=fun i=>by have:=hin i i;simpa [sq]using this
 let f:=fun i=>lf p (Φ i)
 have fo:∀ a b,f a ⬝ᵥ f b=if a=b then 1 else 0:=fun a b=>(lf_dot _ _ (hΦ0 a)).trans (hin a b)
 have hup:=up_tr hL t f fo (fun a ρ y=>lf_perm _ y ρ) (fun a j y=>lf_zero _ (hz a) j y)
 have hGBt:(GB p (tau (l+3)))ᵀ=GB p (tau (l+3)):=gen_transpose _ (fr_inv _ (tau_swap _))
 have hGBp:∀ x:(Fin p→Tor (l+3))→ℝ,0≤x ⬝ᵥ (GB p (tau (l+3))*ᵥx):=gen_psd _ (fr_inv _ (tau_swap _))
 have hj:∀ i,exp (-t*(kEval l p i+∑ A,Φ i A^2*ct A))≤f i ⬝ᵥ (hk (GB p (tau (l+3))) t*ᵥf i):=by
  intro i;have:=jen (GB p (tau (l+3))) hGBt hGBp t (f i) (by rw[fo,iel rfl];norm_num)
  rw[fo,iel rfl,one_mul,div_one,lf_en hL (Φ i) _ (heig i) (hΦ0 i),hun,mul_one]at this;exact this
 rw[W_eq_sum_kEval l p hp t,W_eq_sum_kEval l p hp (t/2)];set D:=exp (2*t0*M)*(6*(p:ℝ)^2*κ) with hD
 have key:∀ i,exp (-t*kEval l p i)≤exp (t*D)*(f i ⬝ᵥ (hk (GB p (tau (l+3))) t*ᵥf i))+exp (-t*M/2)*exp (-(t/2)*kEval l p i):=by
  intro i;have hq:=(epo _).le.trans (hj i)
  rcases le_total (kEval l p i) M with h | h
  ·have hc:=contact hL ht0 hκ (Φ i) _ (heig i) p (hΦ0 i)
   rw[hun,mul_one]at hc;have hc2:∑ A,Φ i A^2*ct A≤D:=hc.trans (mlr (eleg (mll h (by linarith))) (by positivity))
   have:exp (-t*kEval l p i)≤exp (t*D)*exp (-t*(kEval l p i+∑ A,Φ i A^2*ct A)):=by
    rw[← exp_add,exp_le_exp];nlinarith
   refine this.trans ((mll (hj i) (epo _).le).trans (le_add_of_nonneg_right (by positivity)))
  ·refine ltr ?_ (le_add_of_nonneg_left (mnn (epo _).le hq))
   rw[← exp_add,exp_le_exp];nlinarith
 refine(ssl fun i _=>key i).trans ?_
 rw[sad,← msum,← msum]
 gcongr
end
section
open Matrix FDD
variable {L:ℕ} [NeZero L] {p:ℕ}
lemma G1_UU (hL:3≤L) (k x:Tor L):(1/2:ℝ)*∑ e,(UU L x k-UU L (tau L e x) k)=lam L k*UU L x k:=by
 have h0:G1 (tau L)*UU L=UU L*diagonal (lam L):=by
  rw[G1_eig L hL,mul_assoc,UU2 L hL,mul_one]
 have h:=congrFun (congrFun h0 x) k
 rw[mul_diagonal]at h;have h2:(G1 (tau L)*UU L) x k=(G1 (tau L)*ᵥfun z=>UU L z k) x:=rfl
 rw[h2]at h;unfold G1 at h;rw[gen_mulVec]at h;rw[h];ring
def en (k:YY L p):ℝ:=∑ i,lam L (k i)
lemma GB_ph1 (hL:3≤L) (k:YY L p):GB p (tau L)*ᵥph k=en k•ph k:=by
 funext y
 unfold GB;rw[gen_mulVec,Pi.smul_apply,sem,Fintype.sum_prod_type,msum];unfold en;rw[summ];refine scg rfl fun i _=>?_
 have s1:∀ x,ph k (update y i x)=UU L x (k i)*∏ j∈univ.erase i,UU L (y j) (k j):=by
  intro x;refine(Finset.mul_prod_erase univ (fun j=>UU L (update y i x j) (k j)) (muv i)).symm.trans ?_
  refine congrArg₂ (fun a b=>a*b) (by rw[update_self]) ?_
  exact prod_congr rfl fun j hj=>by rw[uon (Finset.ne_of_mem_erase hj)]
 have s2:ph k y=UU L (y i) (k i)*∏ j∈univ.erase i,UU L (y j) (k j):=by
  have:=s1 (y i);rwa [Function.update_eq_self]at this
 have s3:∀ e,ph k y-ph k (fr (tau L) (i,e) y)=(UU L (y i) (k i)-UU L (tau L e (y i)) (k i))*∏ j∈univ.erase i,UU L (y j) (k j):=by
  intro e;unfold fr;rw[s1,s2];ring
 simp only[s3];rw[← summ,← mul_assoc,G1_UU hL,s2];ring
lemma GB_Sy (hL:3≤L) (k:YY L p):GB p (tau L)*ᵥSy k=en k•Sy k:=by
 have e:Sy k=(1/(fac p:ℝ))•∑ ρ:Perm (Fin p),ph (k∘ρ):=by
  funext y;simp[Sy,Finset.sum_apply]
 have h:∀ ρ:Perm (Fin p),en (k∘ρ)=en k:=fun ρ=>sum_comp ρ (fun i=>lam L (k i))
 rw[e,mulVec_smul,mulVec_sum];simp only[GB_ph1 hL,h];rw[← Finset.smul_sum,smul_comm]
def vk (k y:YY L p):ℝ:=if Injective y then Sy k y else 0
lemma vk_en (hL:3≤L) (k:YY L p):vk k ⬝ᵥ (GA p (tau L)*ᵥvk k)≤en k*ww k:=by
 classical
 have h1:Sy k ⬝ᵥ (GB p (tau L)*ᵥSy k)=en k*ww k:=by
  rw[GB_Sy hL,dotProduct_smul,sem,← Sy_sq hL k];rfl
 rw[← h1];unfold GA GB;rw[gen_quad _ (st_inv _ (tau_swap L)),gen_quad _ (fr_inv _ (tau_swap L))];apply mll _ (by norm_num:(0:ℝ)≤1/4)
 apply ssl
 intro y _;rw[Fintype.sum_prod_type_right (fun j:Fin p × (Tor L × Fin 3)=>(Sy k y-Sy k (fr (tau L) j y))^2)]
 apply ssl
 intro e _;have hn:∀ i∈(univ:Finset (Fin p)),0≤(Sy k y-Sy k (fr (tau L) (i,e) y))^2:=fun _ _=>sqn _
 have e2:Injective (st (tau L) e y)↔Injective y:=(tau L e).injective.of_comp_iff y
 unfold vk
 by_cases hy:Injective y
 swap
 ·rw[ier hy,ier (mt e2.mp hy)]
  refine ltr (by norm_num) (snn hn)
 rw[iel hy,iel (e2.mpr hy)];have hm:∀ m,tau L e (y m)≠y m→y m=e.1∨y m=ftip e:=by
  intro m hk;by_contra h;push Not at h;exact hk (swne h.1 h.2)
 by_cases hc:∃ i j,i≠j∧y i=e.1∧y j=ftip e
 ·obtain⟨i,j,hij,hi,hj⟩:=hc
  have:st (tau L) e y=y∘Equiv.swap i j:=by
   funext m
   simp only[st,Function.comp]
   by_cases h1:m=i
   ·rw[h1,swap_apply_left,hi,hj];exact swap_apply_left _ _
   ·by_cases h2:m=j
    ·rw[h2,swap_apply_right,hi,hj];exact swap_apply_right _ _
    ·rw[swne h1 h2]
     exact swne (fun h=>h1 (hy (h.trans hi.symm))) (fun h=>h2 (hy (h.trans hj.symm)))
  rw[this,Sy_perm,sub_self];refine ltr (by norm_num) (snn hn)
 ·by_cases h0:∀ m,tau L e (y m)=y m
  ·have:st (tau L) e y=y:=funext h0
   rw[this,sub_self];refine ltr (by norm_num) (snn hn)
  ·push Not at h0
   obtain⟨i,hi⟩:=h0
   have:st (tau L) e y=fr (tau L) (i,e) y:=by
    funext m
    unfold st fr
    by_cases h1:m=i
    ·rw[h1,update_self]
    ·rw[uon h1]
     by_contra h2
     rcases hm m h2 with a | a <;> rcases hm i hi with b | b
     ·exact h1 (hy (a.trans b.symm))
     ·exact hc ⟨m,i,h1,a,b⟩
     ·exact hc ⟨i,m,Ne.symm h1,b,a⟩
     ·exact h1 (hy (a.trans b.symm))
   rw[this];exact sls hn (muv i)
def xf (L:ℕ) [NeZero L] (t:ℝ) (k:Tor L):ℝ:=exp (-t*lam L k)
theorem T_low (hL:3≤L) {t c:ℝ} (ht:0≤t) (hc:128*(p:ℝ)^2/(L:ℝ)^3≤c) (hc1:c<1) :
  (1-c)*hh (xf L (t/(1-c))) p≤Fb L t p:=by
 classical
 have h1c:0<1-c:=by linarith
 have hn:∀ k:YY L p,(1-c)*ww k≤vk k ⬝ᵥ vk k:=by
  intro k;have h1:=Finset.sum_filter_add_sum_filter_not univ (fun y:YY L p=>Injective y) (fun y=>Sy k y*Sy k y)
  rw[Sy_sq hL]at h1;have h2:=nm hL k
  have h3:vk k ⬝ᵥ vk k=∑ y∈univ.filter (fun y:YY L p=>Injective y),Sy k y*Sy k y:=by
   rw[sum_filter];exact scg rfl fun y _=>by unfold vk;split_ifs <;> ring
  have h4:=mlr hc (ww_nonneg k)
  rw[h3];linarith
 have hj:∀ k:YY L p,(1-c)*(ww k*∏ i,xf L (t/(1-c)) (k i))≤vk k ⬝ᵥ (hk (GA p (tau L)) t*ᵥvk k):=by
  intro k;have w0:=ww_pos k
  have n0:0<vk k ⬝ᵥ vk k:=lltle (mul_pos h1c w0) (hn k)
  refine ltr ?_ (jen (GA p (tau L)) (gen_transpose _ (st_inv _ (tau_swap L))) (gen_psd _ (st_inv _ (tau_swap L))) t (vk k) n0)
  rw[← mul_assoc];have ep:∏ i,xf L (t/(1-c)) (k i)=exp (-(t/(1-c))*en k):=by
   unfold xf en;rw[← exp_sum,msum]
  rw[ep];refine mmm (hn k) (eleg ?_) (epo _).le n0.le
  have e0:0≤en k:=snn fun i _=>lam_nonneg L _
  have:vk k ⬝ᵥ (GA p (tau L)*ᵥvk k)/(vk k ⬝ᵥ vk k)≤en k/(1-c):=by
   rw[ddi n0 h1c]
   calc
    _≤en k*ww k*(1-c):=mlr (vk_en hL k) h1c.le
    _=en k*((1-c)*ww k):=by ring
    _≤_:=mll (hn k) e0
  have h2:=mll this ht
  have h3:t*(en k/(1-c))=t/(1-c)*en k:=by ring
  rw[h3]at h2;linarith
 rw[← ww_hh,msum];refine(ssl fun k _=>hj k).trans (le_of_eq ?_)
 have e1:∀ k:YY L p,vk k ⬝ᵥ (hk (GA p (tau L)) t*ᵥvk k)=∑ y,∑ z,(if Injective y∧Injective z then hk (GA p (tau L)) t y z else 0)*(Sy k y*Sy k z):=by
  intro k;simp only[dotProduct,mulVec,msum];refine scg rfl fun y _=>scg rfl fun z _=>?_
  unfold vk
  by_cases h1:Injective y <;> by_cases h2:Injective z <;> simp[h1,h2] <;> ring
 simp only[e1];rw[scm,Fb_eq,Finset.sum_comm' (s:=univ) (t:=fun _=>univ.filter fun y:YY L p=>Injective y) (t':=univ.filter fun y:YY L p=>Injective y) (s':=fun _=>univ) (by simp),msum,sum_filter]
 refine scg rfl fun y _=>?_
 rw[scm];simp only[← msum,Sy_comp hL];split_ifs with hy
 ·rw[scg rfl fun z _=>mul_left_comm _ (1/(fac p:ℝ)) _,← msum]
  congr 1;simp only[msum];rw[scm];refine scg rfl fun ρ _=>?_
  simp only[mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,muv,ite_true];rw[iel ⟨hy,hy.comp ρ.injective⟩]
 ·simp[hy]
end
section
open Matrix FDD MeasureTheory Filter Topology
lemma th_range (L:ℕ) [NeZero L] (t:ℝ):th L t=∑ j∈range L,exp (-t*(1-cos (2*rpi*j/L))):=by
 unfold th;refine(Finset.sum_bij (fun (j:ℕ) _=>(j:ZMod L)) (fun _ _=>muv _) ?_ ?_ ?_).symm
 ·intro a ha b hb h
  have:=congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (mem_range.mp ha),ZMod.val_natCast_of_lt (mem_range.mp hb)]at this
 ·intro b _
  exact⟨b.val,mem_range.mpr (ZMod.val_lt b),by simp⟩
 ·intro j _
  have:=ch_int L (j:ℤ)
  push_cast at this;rw[this]
lemma el1 {x:ℝ} (h:x<0):exp x<1:=by
 rw[← exp_zero];exact Real.exp_lt_exp.mpr h
lemma gs_up {c:ℝ} (hc:0<c) (M:ℕ):∑ j∈range M,exp (-c*((j+1:ℕ):ℝ)^2)≤√(rpi/c)/2:=by
 have hanti:AntitoneOn (fun x:ℝ=>exp (-c*x^2)) (Set.Icc (0:ℝ) ((0:ℝ)+(M:ℝ))):=by
  intro x hx y hy hxy;refine eleg ?_
  have:=ppl hx.1 hxy 2
  nlinarith
 have h:=hanti.sum_le_integral
 simp only[zero_add]at h;refine h.trans ?_
 rw[← integral_gaussian_Ioi c,intervalIntegral.integral_of_le (cnn M)];exact setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn (Filter.Eventually.of_forall fun _=>(epo _).le)
  (Filter.Eventually.of_forall fun x hx=>hx.1)
lemma th_le (L:ℕ) [NeZero L] {t:ℝ} (ht:0<t):th L t≤1+L/√t:=by
 have hL:(0:ℝ)<L:=by exact_mod_cast npnz (NeZero.ne L)
 set c:=8*t/(L:ℝ)^2 with hcd
 have hc:0<c:=by positivity
 have q:∀ j:ℕ,2*(j:ℝ)≤L→exp (-t*(1-cos (2*rpi*j/L)))≤exp (-c*(j:ℝ)^2):=by
  intro j hj;have hb:|2*rpi*j/L|≤rpi:=by
   rw[aon (by positivity),dli hL]
   nlinarith[pi_pos]
  have h2:=Real.cos_le_one_sub_mul_cos_sq hb
  have h5:2/rpi^2*(2*rpi*j/L)^2=8*(j:ℝ)^2/(L:ℝ)^2:=by
   have:=pi_pos.ne';field_simp;ring
  rw[h5]at h2;refine eleg ?_
  have h6:c*(j:ℝ)^2=t*(8*(j:ℝ)^2/(L:ℝ)^2):=by rw[hcd];ring
  have:=mll (by linarith:8*(j:ℝ)^2/(L:ℝ)^2≤1-cos (2*rpi*j/L)) ht.le
  linarith
 rw[th_range];have h1:∀ j∈range L,exp (-t*(1-cos (2*rpi*j/L)))≤exp (-c*(j:ℝ)^2)+exp (-c*((L-1-j+1:ℕ):ℝ)^2):=by
  intro j hj;have hj:=mem_range.mp hj
  have e:((L-1-j+1:ℕ):ℝ)=L-j:=by
   have:L-1-j+1=L-j:=by omega
   rw[this,cast_sub hj.le]
  rcases le_total (2*(j:ℝ)) L with h | h
  ·linarith[q j h,epo (-c*((L-1-j+1:ℕ):ℝ)^2)]
  ·have h3:=q (L-j) (by rw[cast_sub hj.le];linarith)
   have h4:cos (2*rpi*((L-j:ℕ):ℝ)/L)=cos (2*rpi*j/L):=by
    rw[cast_sub hj.le,← Real.cos_two_pi_sub];congr 1;field_simp;ring
   rw[h4]at h3;rw[e];rw[cast_sub hj.le]at h3;linarith[epo (-c*(j:ℝ)^2)]
 have h2:∑ j∈range L,exp (-c*((L-1-j+1:ℕ):ℝ)^2)=∑ j∈range L,exp (-c*((j+1:ℕ):ℝ)^2) :=
  Finset.sum_range_reflect (fun j=>exp (-c*((j+1:ℕ):ℝ)^2)) L
 have h3:∑ j∈range L,exp (-c*(j:ℝ)^2)≤1+∑ j∈range L,exp (-c*((j+1:ℕ):ℝ)^2):=by
  have:=Finset.sum_range_succ' (fun j:ℕ=>exp (-c*(j:ℝ)^2)) L
  rw[Finset.sum_range_succ]at this;have e0:exp (-c*((0:ℕ):ℝ)^2)=1:=by simp
  rw[e0]at this;linarith[epo (-c*(L:ℝ)^2)]
 have h4:=gs_up hc L
 have h5:√(rpi/c)≤L/√t:=by
  rw[show (L:ℝ)/√t=√((L:ℝ)^2/t) by rw[Real.sqrt_div (by positivity),Real.sqrt_sq hL.le]]
  refine Real.sqrt_le_sqrt ?_
  rw[hcd,div_div_eq_mul_div,ddi (by positivity) ht]
  nlinarith[Real.pi_lt_four,mul_pos ht (pow_pos hL 2)]
 have:=(ssl h1).trans (le_of_eq sad)
 rw[h2]at this;linarith
lemma sum_xf (L:ℕ) [NeZero L] (hL:3≤L) (t:ℝ):∑ k,exp (-t*lam L k)=th L t^3:=by
 rw[← G1_trace L hL,G1_U L hL,trace_mul_comm,← mul_assoc,UU2 L hL,one_mul,trace_diagonal]
def ZS (L:ℕ) [NeZero L] (t:ℝ):ℝ:=∏ k,(1-xz L t k)⁻¹
variable (L:ℕ) [NeZero L]
lemma xz_nn (t:ℝ) (k:Tor L):0≤xz L t k:=by unfold xz;split_ifs <;> positivity
lemma xz_lt {t:ℝ} (ht:0<t) (k:Tor L):xz L t k<1:=by
 have hL:(0:ℝ)<L:=by exact_mod_cast npnz (NeZero.ne L)
 unfold xz;split_ifs with h
 ·norm_num
 ·have:=lam_ge L k h
  have h2:0<8/(L:ℝ)^2:=by positivity
  exact el1 (by nlinarith)
lemma hh_sum {t:ℝ} (ht:0<t):HasSum (fun q=>hh (xz L t) q) (ZS L t):=by
 have:=hh_gen (xz L t) (xz_nn L t) 1 zero_le_one (fun i=>by rw[one_mul];exact xz_lt L ht i)
 simpa [ZS]using this
lemma ZS_ge {t:ℝ} (ht:0<t):1≤ZS L t:=by
 unfold ZS;refine Finset.one_le_prod₀ fun k _=>?_
 rw[one_le_inv₀ (by linarith[xz_lt L ht k])]
 linarith[xz_nn L t k]
lemma hh_mono {I:Type} [Fintype I] [DecidableEq I] {x y:I→ℝ} (hx:∀ i,0≤x i) (h:∀ i,x i≤y i) (q:ℕ):hh x q≤hh y q :=
 ssl fun _ _=>plp (fun i _=>pnn (hx i) _) fun i _=>ppl (hx i) (h i) _
lemma hh_scale {I:Type} [Fintype I] [DecidableEq I] (x:I→ℝ) (r:ℝ) (q:ℕ):hh (fun i=>r*x i) q=r^q*hh x q:=by
 unfold hh;rw[msum];refine scg rfl fun n hn=>?_
 simp only[mul_pow,pmd,Finset.prod_pow_eq_pow_sum,(mem_piAntidiag.mp hn).1]
lemma ZS_mono {s t:ℝ} (hs:0<s) (h:s≤t):ZS L t≤ZS L s:=by
 refine hasSum_le (fun q=>hh_mono (xz_nn L t) (fun k=>?_) q) (hh_sum L (hs.trans_le h)) (hh_sum L hs)
 unfold xz;split_ifs
 ·exact le_rfl
 ·exact eleg (by nlinarith[lam_nonneg L k])
lemma hh_dec {t:ℝ} (ht:0<t) (q:ℕ):hh (xz L t) q≤exp (-(4*t/(L:ℝ)^2)*q)*hh (xz L (t/2)) q:=by
 have:exp (-(4*t/(L:ℝ)^2)*q)=exp (-(4*t/(L:ℝ)^2))^q:=by rw[← Real.exp_nat_mul];ring_nf
 rw[this,← hh_scale];refine hh_mono (xz_nn L t) (fun k=>?_) q
 unfold xz;split_ifs with h
 ·simp
 ·rw[← exp_add]
  refine eleg ?_
  have:=mll (lam_ge L k h) (by linarith:0≤t/2)
  have e:t/2*(8/(L:ℝ)^2)=4*t/(L:ℝ)^2:=by ring
  rw[e]at this;linarith
lemma hh_part {t:ℝ} (ht:0<t) (p:ℕ) :
  ZS L t-exp (-(4*t/(L:ℝ)^2)*p)*ZS L (t/2)≤∑ q∈range (p+1),hh (xz L t) q:=by
 have h1:=hh_sum L ht
 have h2:=hh_sum L (half_pos ht)
 have h3:∑' q,hh (xz L t) (q+(p+1))≤∑' q,exp (-(4*t/(L:ℝ)^2)*p)*hh (xz L (t/2)) (q+(p+1)):=by
  refine((summable_nat_add_iff (p+1)).mpr h1.summable).tsum_le_tsum (fun q=>(hh_dec L ht _).trans ?_) (((summable_nat_add_iff (p+1)).mpr h2.summable).mul_left _)
  refine mlr (eleg ?_) (hh_nonneg _ (xz_nn L _) _)
  have:0≤4*t/(L:ℝ)^2:=by positivity
  push_cast;nlinarith[cnn (α:=ℝ) q]
 rw[tsum_mul_left]at h3;have h4:=h1.summable.sum_add_tsum_nat_add (p+1)
 have h5:=h2.summable.sum_add_tsum_nat_add (p+1)
 rw[h1.tsum_eq]at h4;rw[h2.tsum_eq]at h5;have h6:∑' q,hh (xz L (t/2)) (q+(p+1))≤ZS L (t/2):=by
  have:0≤∑ q∈range (p+1),hh (xz L (t/2)) q:=snn fun q _=>hh_nonneg _ (xz_nn L _) _
  linarith
 have h7:=mll h6 (epo (-(4*t/(L:ℝ)^2)*p)).le
 linarith
lemma hh_zero_mode (t:ℝ) (p:ℕ):∑ q∈range (p+1),hh (xz L t) q≤hh (xf L t) p:=by
 classical
 unfold hh;rw[Finset.sum_sigma'];have h0:∀ s:(Σ _:ℕ,Tor L→ℕ),(∏ i,xz L t i ^ s.2 i)≠0→s.2 0=0:=by
  intro s h;by_contra hc;exact h (prod_eq_zero (muv 0) (by simp[xz,hc]))
 rw[← Finset.sum_filter_of_ne (p:=fun s=>s.2 0=0) (fun s _ h=>h0 s h)]
 let e:(Σ _:ℕ,Tor L→ℕ)→(Tor L→ℕ):=fun s=>update s.2 0 (p-s.1)
 let S:=((range (p+1)).sigma fun q=>piAntidiag (univ:Finset (Tor L)) q).filter fun s=>s.2 0=0
 have m1:∀ s∈S,s.1<p+1∧∑ i,s.2 i=s.1∧s.2 0=0:=by
  intro s hs;have h1:=mem_filter.mp hs
  have h2:=Finset.mem_sigma.mp h1.1
  exact⟨mem_range.mp h2.1,(mem_piAntidiag.mp h2.2).1,h1.2⟩
 have m2:∀ s∈S,e s∈piAntidiag (univ:Finset (Tor L)) p:=by
  intro s hs;obtain⟨h2,h1,h3⟩:=m1 s hs
  refine mem_piAntidiag.mpr ⟨?_,fun _ _=>muv _⟩
  change ∑ i,update s.2 0 (p-s.1) i=p
  rw[← Finset.add_sum_erase _ _ (muv (0:Tor L)),h3]at h1;rw[← Finset.add_sum_erase _ _ (muv (0:Tor L)),update_self,scg rfl (fun i hi=>uon (Finset.ne_of_mem_erase hi) _ _)]
  omega
 have m3:∀ s∈S,∀ s'∈S,e s=e s'→s=s':=by
  intro s hs s' hs' h;obtain⟨-,a1,a2⟩:=m1 s hs
  obtain⟨-,b1,b2⟩:=m1 s' hs'
  have h1:s.2=s'.2:=by
   funext i
   by_cases hi:i=0
   ·rw[hi,a2,b2]
   ·have:=congrFun h i
    simpa only [e,uon hi]using this
  have h2:s.1=s'.1:=by rw[← a1,← b1,h1]
  exact Sigma.ext h2 (heq_of_eq h1)
 have m4:∀ s∈S,∏ i,xz L t i ^ s.2 i≤∏ i,xf L t i ^ e s i:=by
  intro s hs;obtain⟨-,-,hs⟩:=m1 s hs
  refine plp (fun i _=>pnn (xz_nn L t i) _) fun i _=>?_
  by_cases hi:i=0
  ·subst hi
   have q1:e s 0=p-s.1:=update_self _ _ _
   have:xf L t 0=1:=by simp[xf,lam,ch]
   rw[hs,pow_zero,q1,this,one_pow]
  ·have q1:e s i=s.2 i:=uon hi _ _
   have q2:xz L t i=xf L t i:=by unfold xz xf;rw[ier hi]
   rw[q1,q2]
 refine(ssl m4).trans ?_
 rw[← Finset.sum_image (f:=fun n=>∏ i,xf L t i ^ n i) (g:=e) (fun s hs s' hs' h=>m3 s hs s' hs' h)]
 refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn=>?_) fun n _ _=>prod_nonneg fun i _=>pnn (epo _).le _
 obtain⟨s,hs,rfl⟩:=mem_image.mp hn
 exact m2 s hs
lemma mu_le {s:ℝ} (hs:0<s):exp (-s)/(1-exp (-s))≤exp (-s/2)/s:=by
 have h1:exp (-s)<1:=el1 (by linarith)
 have h2:s/2≤Real.sinh (s/2):=Real.self_le_sinh_iff.mpr (by linarith)
 rw[Real.sinh_eq]at h2;rw[ddi (by linarith) hs]
 have e1:exp (-s)=exp (-s/2)*exp (-s/2):=by rw[← exp_add];ring_nf
 have e2:exp (s/2)*exp (-s/2)=1:=by rw[← exp_add];ring_nf;exact exp_zero
 have e3:exp (-(s/2))=exp (-s/2):=by ring_nf
 rw[e3]at h2;have h3:=mlr (by linarith:s≤exp (s/2)-exp (-s/2)) (epo (-s/2)).le
 have h4:s*exp (-s/2)≤1-exp (-s):=by rw[e1];linarith
 have h5:=mll h4 (epo (-s/2)).le
 calc
  _=exp (-s/2)*(s*exp (-s/2)):=by rw[e1];ring
  _≤_:=h5
def mu (t:ℝ) (k:Tor L):ℝ:=xz L t k/(1-xz L t k)
lemma mu_nn {t:ℝ} (ht:0<t) (k:Tor L):0≤ mu L t k:=div_nonneg (xz_nn L t k) (by linarith[xz_lt L ht k])
lemma mu_bd {t:ℝ} (ht:0<t) (k:Tor L):mu L t k≤(L:ℝ)^2/(8*t)*exp (-(t/2)*lam L k):=by
 have hL:(0:ℝ)<L:=by exact_mod_cast npnz (NeZero.ne L)
 unfold mu xz;split_ifs with h
 ·simp;positivity
 ·have h1:=lam_ge L k h
  have h2:8*t/(L:ℝ)^2≤t*lam L k:=by
   have:=mll h1 ht.le
   calc
    _=t*(8/(L:ℝ)^2):=by ring
    _≤_:=this
  have h3:0<8*t/(L:ℝ)^2:=by positivity
  have h4:=mu_le (h3.trans_le h2)
  rw[neg_mul];refine h4.trans ?_
  have e:-(t*lam L k)/2=-(t/2)*lam L k:=by ring
  rw[e,div_eq_inv_mul];refine mlr ?_ (epo _).le
  rw[show (L:ℝ)^2/(8*t)=(8*t/(L:ℝ)^2)⁻¹ by rw[inv_div]]
  exact inv_anti₀ h3 h2
lemma mu_sum (hL:3≤L) {t:ℝ} (ht:0<t):∑ k,mu L t k≤(L:ℝ)^2/(8*t)*th L (t/2)^3:=by
 rw[← sum_xf L hL,msum];exact ssl fun k _=>mu_bd L ht k
lemma ZS_le (hL:3≤L) {t:ℝ} (ht:0<t):ZS L t≤exp ((L:ℝ)^2/(8*t)*th L (t/2)^3):=by
 refine ltr ?_ (eleg (mu_sum L hL ht))
 rw[exp_sum];refine plp (fun k _=>inv_nonneg.mpr (by linarith[xz_lt L ht k])) fun k _=>?_
 have h:=xz_lt L ht k
 have:(1-xz L t k)⁻¹=mu L t k+1:=by
  unfold mu;have:1-xz L t k≠0:=by linarith
  field_simp;ring
 rw[this];exact add_one_le_exp _
lemma prod_ge {I:Type} (s:Finset I) (a:I→ℝ) (h0:∀ i,0≤a i) (h1:∀ i,a i≤1) :
  1-∑ i∈s,a i≤∏ i∈s,(1-a i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | insert i s hi ih =>
  rw[Finset.sum_insert hi,Finset.prod_insert hi];have h2:∏ j∈s,(1-a j)≤1:=Finset.prod_le_one₀ (fun j _=>by linarith[h1 j]) (fun j _=>by linarith[h0 j])
  nlinarith[h0 i,h1 i]
lemma ZS_pert (hL:3≤L) {t c:ℝ} (ht:0<t) (hc0:0≤c) (hc:c≤1/2) :
  (1-2*c*th L (t/2)^3)*ZS L t≤ZS L (t/(1-c)):=by
 have h1c:0<1-c:=by linarith
 have ht':t≤t/(1-c):=by rw[le_div_iff₀ h1c];nlinarith
 have hx:=fun k=>xz_lt L ht k
 have hx':=fun k=>xz_lt L (ht.trans_le ht') k
 have key:∀ k,1-2*c*exp (-(t/2)*lam L k)≤(1-xz L t k)*(1-xz L (t/(1-c)) k)⁻¹:=by
  intro k;rw[← div_eq_mul_inv,le_div_iff₀ (by linarith[hx' k])]
  by_cases hk:k=0
  ·simp only[xz,hk,ite_true,sub_zero,mul_one]
   nlinarith[epo (-(t/2)*lam L 0)]
  ·have hLp:(0:ℝ)<L:=by exact_mod_cast npnz (NeZero.ne L)
   have hs:0<t*lam L k:=mul_pos ht (lltle (by positivity) (lam_ge L k hk))
   have e0:xz L t k=exp (-(t*lam L k)):=by simp only[xz,hk,ite_false,neg_mul]
   have h3:=mu_le hs
   set s:=t*lam L k with hsd
   have hlt:exp (-s)<1:=el1 (by linarith)
   have e1:xz L (t/(1-c)) k=exp (-s)*exp (-(c/(1-c)*s)):=by
    simp only[xz,hk,ite_false];rw[← exp_add];congr 1;rw[hsd];field_simp;ring
   have h4:1-c/(1-c)*s≤exp (-(c/(1-c)*s)):=by linarith[add_one_le_exp (-(c/(1-c)*s))]
   have h5:c/(1-c)≤2*c:=by rw[dli h1c];nlinarith
   have h6:xz L t k-xz L (t/(1-c)) k≤2*c*(s*exp (-s)):=by
    rw[e0,e1];have:=mll h4 (epo (-s)).le
    have h7:=mlr h5 (mnn hs.le (epo (-s)).le)
    nlinarith
   rw[ddi (by linarith) hs]at h3
   have e2:-(t/2)*lam L k=-s/2:=by rw[hsd];ring
   rw[e2];have h8:xz L (t/(1-c)) k≤xz L t k:=by
    rw[e0,e1];have p0:0≤c/(1-c)*s:=by positivity
    have:exp (-(c/(1-c)*s))≤1:=Real.exp_le_one_iff.mpr (by linarith)
    nlinarith[epo (-s)]
   rw[← e0]at h3 h6;have h9:2*c*(s*xz L t k)≤2*c*(exp (-s/2)*(1-xz L (t/(1-c)) k)):=by
    refine mll ?_ (by linarith)
    nlinarith[epo (-s/2)]
   nlinarith
 have hp:=prod_ge univ (fun k=>2*c*exp (-(t/2)*lam L k)) (fun k=>by positivity) (fun k=>by
  have:exp (-(t/2)*lam L k)≤1:=Real.exp_le_one_iff.mpr (by nlinarith[lam_nonneg L k])
  nlinarith[epo (-(t/2)*lam L k)])
 rw[← msum,sum_xf L hL]at hp;have h2:∏ k,(1-2*c*exp (-(t/2)*lam L k))≤∏ k,((1-xz L t k)*(1-xz L (t/(1-c)) k)⁻¹) :=
  plp (fun k _=>by
   have:exp (-(t/2)*lam L k)≤1:=Real.exp_le_one_iff.mpr (by nlinarith[lam_nonneg L k])
   nlinarith[epo (-(t/2)*lam L k)]) fun k _=>key k
 rw[pmd]at h2;have h3:(∏ k,(1-xz L t k))*ZS L t=1:=by
  unfold ZS;rw[← pmd];exact Finset.prod_eq_one fun k _=>mul_inv_cancel₀ (by linarith[hx k])
 have hz:=ZS_ge L ht
 calc
  _≤((∏ k,(1-xz L t k))*ZS L (t/(1-c)))*ZS L t:=mlr (hp.trans h2) (by linarith)
  _=((∏ k,(1-xz L t k))*ZS L t)*ZS L (t/(1-c)):=by ring
  _=_:=by rw[h3,one_mul]
end
section
open Matrix FDD Filter Topology
lemma pi_hasSumC {I κ:Type} [Fintype I] [DecidableEq I] (f:I→κ→ℂ) (a:I→ℂ) (hs:∀ i,Summable fun k=>‖f i k‖)
  (h:∀ i,HasSum (f i) (a i)):HasSum (fun n:I→κ=>∏ i,f i (n i)) (∏ i,a i):=by
 classical
 have hsn:=(pi_hasSum (fun i k=>‖f i k‖) (fun i=>∑' k,‖f i k‖) (fun _ _=>norm_nonneg _) fun i=>(hs i).hasSum).summable
 have hs:Summable (fun n:I→κ=>∏ i,f i (n i)):=Summable.of_norm (hsn.congr fun n=>(norm_prod _ _).symm)
 have ht:Tendsto (fun s:Finset κ=>piFinset fun _:I=>s) atTop atTop:=by
  refine tendsto_atTop_finset_of_monotone (fun s t hst=>Fintype.piFinset_subset _ _ fun _=>hst) fun n=>?_
  exact⟨univ.image n,Fintype.mem_piFinset.mpr fun i=>Finset.mem_image_of_mem _ (muv _)⟩
 have h1:=hs.hasSum.comp ht
 have h2:Tendsto (fun s:Finset κ=>∏ i,∑ k∈s,f i k) atTop (𝓝 (∏ i,a i)) :=
  tendsto_finsetProd _ fun i _=>h i
 have h3:((fun u:Finset (I→κ)=>∑ n∈u,∏ i,f i (n i))∘fun s:Finset κ=>piFinset fun _:I=>s) =
   fun s:Finset κ=>∏ i,∑ k∈s,f i k:=by
  funext s;exact(prod_univ_sum _ _).symm
 rw[h3]at h1;rw[← tendsto_nhds_unique h1 h2];exact hs.hasSum
lemma hh_genC {I:Type} [Fintype I] [DecidableEq I] (x:I→ℝ) (hx:∀ i,0≤x i) (z:ℂ) (h:∀ i,‖z‖*x i<1) :
  HasSum (fun p=>(hh x p:ℂ)*z^p) (∏ i,(1-z*x i)⁻¹):=by
 have hn:∀ i,‖z*x i‖<1:=fun i=>by rw[norm_mul,nre,nea,aon (hx i)];exact h i
 have h1:=pi_hasSumC (fun i (n:ℕ)=>(z*x i)^n) (fun i=>(1-z*x i)⁻¹)
  (fun i=>by simpa only [norm_pow]using summable_geometric_of_lt_one (norm_nonneg _) (hn i))
  (fun i=>hasSum_geometric_of_norm_lt_one (hn i))
 have h2:=(Equiv.sigmaFiberEquiv (fun n:I→ℕ=>∑ i,n i)).hasSum_iff.mpr h1
 have h6:∀ p,HasSum (fun c:{n:I→ℕ // ∑ i,n i=p}=>∏ i,(z*x i)^(c.1 i)) ((hh x p:ℂ)*z^p):=by
  intro p;have h3:HasSum (Set.indicator {n:I→ℕ | ∑ i,n i=p} fun n=>∏ i,(z*x i)^n i) ((hh x p:ℂ)*z^p):=by
   have h4:HasSum (Set.indicator {n:I→ℕ | ∑ i,n i=p} fun n=>∏ i,(z*x i)^n i)
    (∑ n∈piAntidiag univ p,Set.indicator {n:I→ℕ | ∑ i,n i=p} (fun n=>∏ i,(z*x i)^n i) n):=hsf
    (s:=piAntidiag univ p) (fun n hn=>by
     refine Set.indicator_of_notMem (fun hc=>hn ?_) _
     simpa [mem_piAntidiag]using hc)
   convert h4 using 1
   unfold hh;push_cast;rw[summ];refine scg rfl fun n hn=>?_
   have hn:=(mem_piAntidiag.mp hn).1
   rw[Set.indicator_of_mem (show n∈{n:I→ℕ | ∑ i,n i=p} from hn)];simp only[mul_pow,pmd,Finset.prod_pow_eq_pow_sum,hn];ring
  exact hasSum_subtype_iff_indicator.mpr h3
 exact h2.sigma h6
def FF (m:ℝ) (w:ℂ):ℂ:=cxp (-(w*m))/(1-m*(cxp w-1))
lemma FF_zero (w:ℂ):FF 0 w=1:=by simp[FF]
variable (L:ℕ) [NeZero L]
def m0 (t:ℝ):ℝ:=∑ k,mu L t k
def P0 (t:ℝ) (q:ℕ):ℝ:=hh (xz L t) q/ZS L t
lemma P0_nn {t:ℝ} (ht:0<t) (q:ℕ):0≤P0 L t q:=div_nonneg (hh_nonneg _ (xz_nn L t) q) (by linarith[ZS_ge L ht])
lemma P0_sum {t:ℝ} (ht:0<t):HasSum (P0 L t) 1:=by
 have h:=(hh_sum L ht).div_const (ZS L t)
 rwa [div_self (by linarith[ZS_ge L ht])]at h
lemma P0_ch {t:ℝ} (ht:0<t) (w:ℂ) (hw:∀ k,‖cxp w‖*xz L t k<1) :
  HasSum (fun q=>(P0 L t q:ℂ)*cxp (w*((q:ℝ)-m0 L t:ℝ))) (∏ k,FF (mu L t k) w):=by
 have h:=(hh_genC (xz L t) (xz_nn L t) (cxp w) hw).mul_left (cxp (-(w*m0 L t))/ZS L t)
 have hz:(ZS L t:ℂ)≠0:=by have:=ZS_ge L ht;exact_mod_cast (by linarith:ZS L t≠0)
 convert h using 1
 ·funext q
  unfold P0;rw[← Complex.exp_nat_mul];have:cxp (w*((q:ℝ)-m0 L t:ℝ))=cxp (-(w*m0 L t))*cxp (q*w):=by
   rw[← Complex.exp_add];congr 1;push_cast;ring
  rw[this];push_cast;field_simp
 ·have e1:cxp (-(w*m0 L t))=∏ k,cxp (-(w*mu L t k)):=by
   rw[← Complex.exp_sum];congr 1;unfold m0;push_cast;rw[msum,Finset.sum_neg_distrib]
  have e2:(ZS L t:ℂ)=∏ k,(1-(xz L t k:ℂ))⁻¹:=by unfold ZS;push_cast;rfl
  rw[e1,e2,← Finset.prod_div_distrib,← pmd];refine prod_congr rfl fun k _=>?_
  have h1:(1-(xz L t k:ℂ))≠0:=by
   have:=xz_lt L ht k;exact_mod_cast (by linarith:1-xz L t k≠0)
  have h2:(1-cxp w*(xz L t k:ℂ))≠0:=by
   intro hc;have h3:‖cxp w*(xz L t k:ℂ)‖=1:=by rw[← sub_eq_zero.mp hc];simp
   rw[norm_mul,nre,nea,aon (xz_nn L t k)]at h3;linarith[hw k]
  have h3:(1-(mu L t k:ℂ)*(cxp w-1))=(1-cxp w*(xz L t k:ℂ))/(1-(xz L t k:ℂ)):=by
   unfold mu;push_cast;field_simp;ring
  unfold FF;rw[h3];field_simp
lemma ex2 (z:ℂ):‖cxp z-1-z‖≤‖z‖^2*exp ‖z‖:=by
 have:=Complex.norm_exp_sub_sum_le_norm_mul_exp z 2
 simpa [Finset.sum_range_succ,sub_sub]using this
lemma FF_bd {m s:ℝ} (hs:0<s) (hm0:0≤ m) (hm1:m≤1/s) (hm2:m≤2/s^2) (w:ℂ)
  (hD:1/2≤‖1-m*(cxp w-1)‖):‖FF m w-1‖≤2*(‖w‖^2/s^2)*(exp (‖w‖/s)+2*exp ‖w‖):=by
 have hne:(1-m*(cxp w-1))≠0:=by intro h;rw[h,norm_zero]at hD;norm_num at hD
 have e:FF m w-1=((cxp (-(w*m))-1-(-(w*m)))+m*(cxp w-1-w))/(1-m*(cxp w-1)):=by
  unfold FF;field_simp;ring
 rw[e,norm_div,dli (by linarith)]
 have h1:=ex2 (-(w*m))
 have h2:=ex2 w
 have n1:‖-(w*m)‖=‖w‖*m:=by rw[norm_neg,norm_mul,nre,nea,aon hm0]
 rw[n1]at h1;have h3:‖w‖*m≤‖w‖/s:=by
  have:=mll hm1 (norm_nonneg w);rwa [mul_one_div]at this
 have h4:(‖w‖*m)^2*exp (‖w‖*m)≤‖w‖^2/s^2*exp (‖w‖/s):=by
  rw[← div_pow];exact mmm (ppl (by positivity) h3 2) (eleg h3) (epo _).le (by positivity)
 have h5:‖(m:ℂ)*(cxp w-1-w)‖≤‖w‖^2/s^2*(2*exp ‖w‖):=by
  rw[norm_mul,nre,nea,aon hm0]
  calc
   _≤2/s^2*(‖w‖^2*exp ‖w‖):=mmm hm2 h2 (norm_nonneg _) (by positivity)
   _=_:=by ring
 have h6:=(norm_add_le (cxp (-(w*m))-1-(-(w*m))) ((m:ℂ)*(cxp w-1-w))).trans (add_le_add (h1.trans h4) h5)
 refine h6.trans ?_
 have hp:0≤2*(‖w‖^2/s^2)*(exp (‖w‖/s)+2*exp ‖w‖):=by positivity
 calc
  _=2*(‖w‖^2/s^2)*(exp (‖w‖/s)+2*exp ‖w‖)*(1/2):=by ring
  _≤_:=mll hD hp
lemma mu_two {s:ℝ} (hs:0<s):exp (-s)/(1-exp (-s))≤1/s∧exp (-s)/(1-exp (-s))≤2/s^2∧(1-s)/s≤exp (-s)/(1-exp (-s)):=by
 have h1:exp (-s)<1:=el1 (by linarith)
 have h2:=Real.quadratic_le_exp_of_nonneg hs.le
 have h3:exp (-s)*exp s=1:=by rw[← exp_add];simp
 have h4:=epo (-s)
 have h5:=mll h2 h4.le
 rw[h3]at h5;have h6:1-s≤exp (-s):=by linarith[add_one_le_exp (-s)]
 refine⟨?_,?_,?_⟩
 ·rw[ddi (by linarith) hs];nlinarith[mul_pos h4 (pow_pos hs 2)]
 ·rw[ddi (by linarith) (by positivity)];nlinarith[mul_pos h4 hs]
 ·rw[ddi hs (by linarith)];nlinarith
def vm (k:Tor L):Md:=fun d=>(k d).valMinAbs
def S2 (x:Md):ℝ:=∑ i,(x i:ℝ)^2
lemma S2_ge (x:Md) (hx:x≠0):1≤S2 x:=by
 obtain⟨d,hd⟩:=ne_iff.mp hx
 have h1:(1:ℝ)≤(x d:ℝ)^2:=by
  have h0:0<(x d)^2:=by have:x d≠0:=hd;positivity
  have:(1:ℤ)≤(x d)^2:=h0
  exact_mod_cast this
 exact h1.trans (sls (f:=fun i=>(x i:ℝ)^2) (fun _ _=>sqn _) (muv d))
lemma lam_vm (k:Tor L):lam L k=∑ d,(1-cos (2*rpi*(vm L k d)/L)):=by
 unfold lam;refine scg rfl fun d _=>?_
 rw[← ch_int];unfold vm;rw[ZMod.coe_valMinAbs]
lemma lam_S2 (k:Tor L):8/(L:ℝ)^2*S2 (vm L k)≤lam L k:=by
 have hL:(0:ℝ)<L:=by exact_mod_cast npnz (NeZero.ne L)
 rw[lam_vm];unfold S2;rw[msum];refine ssl fun d _=>?_
 set m:=vm L k d with hm
 have hb:|2*rpi*m/L|≤rpi:=by
  have h2:=ZMod.valMinAbs_mem_Ioc (k d)
  have h3:|(m:ℝ)| *2≤L:=by
   have:|m| *2≤(L:ℤ):=by
    change m*2∈_ at h2
    rcases abs_cases m with⟨h,_⟩ | ⟨h,_⟩ <;> rw[h] <;> have:=h2.1 <;> have:=h2.2 <;> omega
   exact_mod_cast this
  rw[abs_div,abs_mul,aop (by positivity:0<2*rpi),aop hL,dli hL]
  nlinarith[pi_pos]
 have h2:=Real.cos_le_one_sub_mul_cos_sq hb
 have h5:2/rpi^2*(2*rpi*m/L)^2=8/(L:ℝ)^2*(m:ℝ)^2:=by
  have:=pi_pos.ne';field_simp;ring
 rw[h5]at h2;linarith
lemma vm_inj:Injective (vm L):=fun a b h=>funext fun d=>ZMod.injective_valMinAbs (congrFun h d)
lemma vm_ne {k:Tor L} (hk:k≠0):vm L k≠0:=by
 intro h;apply hk;funext d
 exact(ZMod.valMinAbs_eq_zero _).mp (congrFun h d)
def bd (x:Md):ℝ:=∏ i,(1+(x i:ℝ)^2)^(-(2:ℝ)/3)
lemma bd_nn (x:Md):0≤bd x:=prod_nonneg fun _ _=>by positivity
lemma bd_sum:Summable bd:=by
 have h1:Summable fun m:ℤ=>(1+(m:ℝ)^2)^(-(2:ℝ)/3):=by
  have h2:Summable fun m:ℤ=>|(m:ℝ)|^(-(4/3:ℝ))+(if m=0 then 1 else 0) :=
   (Real.summable_abs_int_rpow (by norm_num)).add (summable_of_ne_finset_zero (s:={0}) fun m hm=>by simpa using hm)
  refine Summable.of_nonneg_of_le (fun m=>by positivity) (fun m=>?_) h2
  by_cases hm:m=0
  ·subst hm;simp
  ·rw[ier hm]
   have hp:0 < |(m:ℝ)|:=abs_pos.mpr (by exact_mod_cast hm)
   have e:|(m:ℝ)|^(-(4/3:ℝ))=((m:ℝ)^2)^(-(2:ℝ)/3):=by
    rw[← sq_abs,← rpow_natCast,← rpow_mul hp.le];norm_num
   rw[e];have:(1+(m:ℝ)^2)^(-(2:ℝ)/3)≤((m:ℝ)^2)^(-(2:ℝ)/3) :=
    Real.rpow_le_rpow_of_nonpos (by rw[← sq_abs];positivity) (by linarith) (by norm_num)
   linarith
 exact(pi_hasSum (I:=Fin 3) (fun _ m=>(1+((m:ℤ):ℝ)^2)^(-(2:ℝ)/3)) _ (fun _ _=>by positivity) fun _=>h1.hasSum).summable
lemma S2_bd (x:Md) (hx:x≠0):1/S2 x^2≤4*bd x:=by
 have h1:=S2_ge x hx
 have h2:((1+S2 x)^(-(2:ℝ)/3))^3≤bd x:=by
  have e:((1+S2 x)^(-(2:ℝ)/3))^3=∏ _i:Fin 3,(1+S2 x)^(-(2:ℝ)/3):=by simp
  rw[e];refine plp (fun _ _=>by positivity) fun i _=>?_
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
  have:=sls (f:=fun i=>(x i:ℝ)^2) (fun _ _=>sqn _) (muv i)
  unfold S2;linarith
 have h3:((1+S2 x)^(-(2:ℝ)/3))^3=1/(1+S2 x)^2:=by
  rw[← rpow_natCast,← rpow_mul (by linarith),show (-(2:ℝ)/3*((3:ℕ):ℝ))=-((2:ℕ):ℝ) by norm_num,rpow_neg (by linarith),rpow_natCast,one_div]
 rw[h3]at h2;have h4:1/S2 x^2≤4*(1/(1+S2 x)^2):=by
  rw[mul_one_div,ddi (by positivity) (by positivity)]
  nlinarith
 linarith
lemma FF_dom {t v:ℝ} (ht:0<t) (hu:t/(L:ℝ)^2≤1) (hv:0≤v) (w:ℂ) (hw:‖w‖≤v*(t/(L:ℝ)^2)) (k:Tor L) (hk:k≠0)
  (hD:1/2≤‖1-(mu L t k:ℂ)*(cxp w-1)‖) :
  ‖FF (mu L t k) w-1‖≤v^2*exp v*bd (vm L k):=by
 have hL:(0:ℝ)<L:=by exact_mod_cast npnz (NeZero.ne L)
 set u:=t/(L:ℝ)^2 with hud
 have hu0:0<u:=by positivity
 have hS:=S2_ge _ (vm_ne L hk)
 have hs1:8*u*S2 (vm L k)≤t*lam L k:=by
  have:=mll (lam_S2 L k) ht.le
  calc
   _=t*(8/(L:ℝ)^2*S2 (vm L k)):=by rw[hud];ring
   _≤_:=this
 have hs0:0<8*u*S2 (vm L k):=by positivity
 have hs:0<t*lam L k:=hs0.trans_le hs1
 have em:mu L t k=exp (-(t*lam L k))/(1-exp (-(t*lam L k))):=by
  unfold mu xz;rw[ier hk,neg_mul]
 obtain⟨a1,a2,-⟩:=mu_two hs
 rw[← em]at a1 a2;refine(FF_bd hs (mu_nn L ht k) a1 a2 w hD).trans ?_
 have h1:‖w‖/(t*lam L k)≤v/(8*S2 (vm L k)):=by
  calc
   _≤v*u/(8*u*S2 (vm L k)):=div_le_div₀ (by positivity) hw hs0 hs1
   _=_:=by field_simp
 have h2:‖w‖/(t*lam L k)≤v:=h1.trans (div_le_self hv (by linarith))
 have h3:‖w‖≤v:=hw.trans (by nlinarith)
 have h4:‖w‖^2/(t*lam L k)^2≤v^2/64*(4*bd (vm L k)):=by
  rw[← div_pow]
  calc
   _≤(v/(8*S2 (vm L k)))^2:=ppl (by positivity) h1 2
   _=v^2/64*(1/S2 (vm L k)^2):=by field_simp;norm_num
   _≤_:=mll (S2_bd _ (vm_ne L hk)) (by positivity)
 have h5:exp (‖w‖/(t*lam L k))+2*exp ‖w‖≤3*exp v:=by
  linarith[eleg h2,eleg h3]
 have hb:=bd_nn (vm L k)
 calc
  _≤2*(v^2/64*(4*bd (vm L k)))*(3*exp v):=mmm (mll h4 (by norm_num)) h5 (by positivity) (by positivity)
  _=24/64*(v^2*exp v*bd (vm L k)):=by ring
  _≤_:=by nlinarith[mnn (mnn (sqn v) (epo v).le) hb]
lemma D_im (m θ:ℝ) (hm:0≤ m):1/2≤‖1-(m:ℂ)*(cxp (cI*θ)-1)‖:=by
 refine ltr ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
 have:(1-(m:ℂ)*(cxp (cI*θ)-1)).re=1+m*(1-cos θ):=by
  rw[mul_comm cI];simp[Complex.exp_ofReal_mul_I_re];ring
 rw[this];nlinarith[Real.cos_le_one θ]
lemma mu_u {t:ℝ} (ht:0<t) (k:Tor L):mu L t k≤1/(8*(t/(L:ℝ)^2)):=by
 have hL:(0:ℝ)<L:=by exact_mod_cast npnz (NeZero.ne L)
 refine(mu_bd L ht k).trans ?_
 have:exp (-(t/2)*lam L k)≤1:=Real.exp_le_one_iff.mpr (by nlinarith[lam_nonneg L k])
 calc
  _≤(L:ℝ)^2/(8*t)*1:=mll this (by positivity)
  _=_:=by field_simp
lemma D_re {t:ℝ} (ht:0<t) (hu:t/(L:ℝ)^2≤1) (w:ℝ) (hw:|w|≤t/(L:ℝ)^2) (k:Tor L) :
  1/2≤‖1-(mu L t k:ℂ)*(cxp w-1)‖:=by
 have hL:(0:ℝ)<L:=by exact_mod_cast npnz (NeZero.ne L)
 have hu0:0<t/(L:ℝ)^2:=by positivity
 have h1:=Complex.norm_exp_sub_one_le (x:=(w:ℂ)) (by rw[nre];exact hw.trans hu)
 rw[nre,nea]at h1;have h2:‖(mu L t k:ℂ)*(cxp w-1)‖≤1/4:=by
  rw[norm_mul,nre,nea,aon (mu_nn L ht k)]
  calc
   _≤1/(8*(t/(L:ℝ)^2))*(2*(t/(L:ℝ)^2)):=mmm (mu_u L ht k) (h1.trans (by linarith)) (norm_nonneg _) (by positivity)
   _=_:=by field_simp;norm_num
 have h3:=norm_sub_norm_le (1:ℂ) ((mu L t k:ℂ)*(cxp w-1))
 rw[norm_one]at h3;linarith
lemma P0_exp {t:ℝ} (ht:0<t) (hu:t/(L:ℝ)^2≤1) {r:ℝ} (hr:|r|≤1) :
  ∃ G:ℝ,HasSum (fun q=>P0 L t q*exp (r*(t/(L:ℝ)^2)*((q:ℝ)-m0 L t))) G∧G≤exp (r^2*(exp 1*∑' x,bd x)):=by
 have hL:(0:ℝ)<L:=by exact_mod_cast npnz (NeZero.ne L)
 set u:=t/(L:ℝ)^2 with hud
 have hu0:0<u:=by positivity
 have hw:|r*u|≤u:=by rw[abs_mul,aop hu0];nlinarith
 have h1:=P0_ch L ht ((r*u:ℝ):ℂ) (fun k=>by
  rw[← Complex.ofReal_exp,nre,nea,aop (epo _)];unfold xz;split_ifs with hk
  ·simp
  ·rw[← exp_add]
   refine el1 ?_
   have:=mll (lam_ge L k hk) ht.le
   have e:t*(8/(L:ℝ)^2)=8*u:=by rw[hud];ring
   have:=(abs_le.mp hw).2
   linarith)
 have h2:HasSum (fun q=>P0 L t q*exp (r*u*((q:ℝ)-m0 L t))) (∏ k,FF (mu L t k) ((r*u:ℝ):ℂ)).re:=by
  have:=Complex.hasSum_re h1
  refine this.congr_fun fun q=>?_
  rw[← Complex.ofReal_mul,← Complex.ofReal_exp,← Complex.ofReal_mul,Complex.ofReal_re]
 refine⟨_,h2,?_⟩
 refine(Complex.re_le_norm _).trans ?_
 rw[norm_prod];have h3:∀ k,‖FF (mu L t k) ((r*u:ℝ):ℂ)‖≤exp (r^2*exp 1*bd (vm L k)):=by
  intro k
  by_cases hk:k=0
  ·have:mu L t k=0:=by simp[mu,xz,hk]
   rw[this,FF_zero,norm_one];exact Real.one_le_exp (by have:=bd_nn (vm L k);positivity)
  ·have h4:=FF_dom L ht hu (abn r) ((r*u:ℝ):ℂ) (by rw[nre,nea,abs_mul,aop hu0]) k hk (D_re L ht hu _ hw k)
   rw[sq_abs]at h4;have h5:‖FF (mu L t k) ((r*u:ℝ):ℂ)‖≤‖FF (mu L t k) ((r*u:ℝ):ℂ)-1‖+1:=by
    have:=norm_add_le (FF (mu L t k) ((r*u:ℝ):ℂ)-1) 1
    simpa using this
   have h6:r^2*exp |r| *bd (vm L k)≤r^2*exp 1*bd (vm L k) :=
    mlr (mll (eleg hr) (sqn r)) (bd_nn _)
   linarith[add_one_le_exp (r^2*exp 1*bd (vm L k))]
 refine(plp (fun _ _=>norm_nonneg _) fun k _=>h3 k).trans ?_
 rw[← exp_sum,exp_le_exp,← msum,mul_assoc];refine mll (mll ?_ (epo _).le) (sqn r)
 rw[← Finset.sum_image (f:=bd) (g:=vm L) (fun a _ b _ h=>vm_inj L h)]
 exact bd_sum.sum_le_tsum _ (fun x _=>bd_nn x)
end
section
open Matrix FDD Filter Topology
lemma cos_lim (c:ℝ) {R:ℕ→ℝ} (hR:Tendsto R atTop atTop):Tendsto (fun l=>R l^2*(1-cos (c/R l))) atTop (𝓝 (c^2/2)):=by
 have h1:Tendsto (fun l=>c^4*(5/96)/R l^2) atTop (𝓝 0):=tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hR)
 have h2:Tendsto (fun l=>R l^2*(1-cos (c/R l))-c^2/2) atTop (𝓝 0):=by
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hR.eventually_ge_atTop (|c| +1)]with l hl
  have hp:0<R l:=by linarith[abn c]
  have hb:|c/R l|≤1:=by rw[abs_div,aop hp,div_le_one hp];linarith
  have h3:=Real.cos_bound hb
  have e:R l^2*(1-cos (c/R l))-c^2/2=-(R l^2*(cos (c/R l)-(1-(c/R l)^2/2))):=by field_simp;ring
  rw[e,norm_neg,norm_mul,nea,nea,aop (by positivity:0<R l^2)]
  refine(mll h3 (by positivity)).trans (le_of_eq ?_)
  rw[abs_div,aop hp,div_pow,show |c|^4=c^4 by rw[show (4:ℕ)=2*2 by norm_num,pow_mul,sq_abs,← pow_mul]]
  field_simp
 have h3:=h2.add_const (c^2/2)
 simp only[sub_add_cancel,zero_add]at h3;exact h3
lemma FF_lim {m s A:ℕ→ℝ} {θ:ℕ→ℝ} {E v:ℝ} (hE:0<E) (hs:∀ l,0<s l) (hs0:Tendsto s atTop (𝓝 0))
  (hm:∀ᶠ l in atTop,m l=exp (-(s l))/(1-exp (-(s l)))) (u:ℕ→ℝ) (hu:∀ l,0<u l) (hu0:Tendsto u atTop (𝓝 0))
  (hsA:∀ᶠ l in atTop,s l=u l*A l) (hA:Tendsto A atTop (𝓝 E)) (hθ:∀ l,θ l=-(v*u l)) :
  Tendsto (fun l=>FF (m l) (cI*(θ l:ℝ))) atTop (𝓝 (cxp (cI*((v/E:ℝ):ℂ))/(1+cI*((v/E:ℝ):ℂ)))):=by
 have h1:Tendsto (fun l=>s l*m l) atTop (𝓝 1):=by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun l=>1-s l) (h:=fun _=>1) (by simpa using hs0.const_sub 1) tendsto_const_nhds ?_ ?_
  ·filter_upwards [hm]with l hl
   have:=(mu_two (hs l)).2.2
   rw[← hl,dli (hs l)]at this;linarith
  ·filter_upwards [hm]with l hl
   have:=(mu_two (hs l)).1
   rw[← hl,le_div_iff₀ (hs l)]at this;linarith
 have h2:Tendsto (fun l=>θ l*m l) atTop (𝓝 (-(v/E))):=by
  have h3:Tendsto (fun l=>-(v*(s l*m l)/A l)) atTop (𝓝 (-(v*1/E))):=((h1.const_mul v).div hA hE.ne').neg
  rw[mul_one]at h3;refine h3.congr' ?_
  filter_upwards [hsA,hA.eventually (lt_mem_nhds hE)]with l h4 h5
  rw[hθ,h4];have:=(hu l).ne';field_simp
 have hθ0:Tendsto θ atTop (𝓝 0):=by
  have:=(hu0.const_mul v).neg
  rw[mul_zero,neg_zero]at this;exact this.congr fun l=>(hθ l).symm
 have h2c:Tendsto (fun l=>cI*((θ l*m l:ℝ):ℂ)) atTop (𝓝 (cI*((-(v/E):ℝ):ℂ))) :=
  ((Complex.continuous_ofReal.tendsto _).comp h2).const_mul _
 have h4:Tendsto (fun l=>(m l:ℂ)*(cxp (cI*(θ l:ℝ))-1-cI*(θ l:ℝ))) atTop (𝓝 0):=by
  have h5:Tendsto (fun l=>|θ l*m l| *|θ l| *exp |θ l|) atTop (𝓝 0):=by
   have:=(h2.abs.mul hθ0.abs).mul ((Real.continuous_exp.tendsto _).comp hθ0.abs)
   simpa using this
  refine squeeze_zero_norm (fun l=>?_) h5
  have h6:=ex2 (cI*(θ l:ℝ))
  have h7:‖cI*((θ l:ℝ):ℂ)‖=|θ l|:=by rw[norm_mul,norm_I,one_mul,nre,nea]
  rw[h7]at h6;rw[norm_mul,nre,nea,abs_mul]
  calc
   _≤|m l| *(|θ l|^2*exp |θ l|):=mll h6 (abn _)
   _=_:=by ring
 have hne:(1+cI*((v/E:ℝ):ℂ))≠0:=by
  intro h;have:=congrArg Complex.re h
  simp at this
 have h8:Tendsto (fun l=>cxp (-(cI*((θ l*m l:ℝ):ℂ)))/(1-((m l:ℂ)*(cxp (cI*(θ l:ℝ))-1-cI*(θ l:ℝ))+cI*((θ l*m l:ℝ):ℂ)))) atTop
   (𝓝 (cxp (-(cI*((-(v/E):ℝ):ℂ)))/(1-(0+cI*((-(v/E):ℝ):ℂ))))):=by
  refine((Complex.continuous_exp.tendsto _).comp h2c.neg).div ((h4.add h2c).const_sub 1) ?_
  convert hne using 1;push_cast;ring
 convert h8 using 1
 ·funext l
  unfold FF;congr 1
  ·congr 1;push_cast;ring
  ·push_cast;ring
 ·congr 2
  ·congr 1;push_cast;ring
  ·push_cast;ring
theorem prod_lim (β:ℕ→ℝ) (hβ:∀ l,0<β l) (hu0:Tendsto (fun l:ℕ=>β l/((l:ℝ)+3)^2) atTop (𝓝 0)) (v:ℝ) :
  ∃ a:ℂ,Tendsto (fun l:ℕ=>∏ k,FF (mu (l+3) (β l) k) (cI*((-(v*(β l/((l:ℝ)+3)^2)):ℝ):ℂ))) atTop (𝓝 a) ∧
   HasProd (fun x:Md=>if x=0 then (1:ℂ) else cxp (cI*((v/En x:ℝ):ℂ))/(1+cI*((v/En x:ℝ):ℂ))) a:=by
 classical
 let u:ℕ→ℝ:=fun l=>β l/((l:ℝ)+3)^2
 have hu:∀ l,0<u l:=fun l=>div_pos (hβ l) (by positivity)
 have hcast:∀ l:ℕ,((l+3:ℕ):ℝ)=(l:ℝ)+3:=fun l=>by push_cast;ring
 let box:ℕ→Md→Prop:=fun l x=>x≠0∧∀ d,x d*2∈Set.Ioc (-((l+3:ℕ):ℤ)) ((l+3:ℕ):ℤ)
 let cs:(l:ℕ)→Md→Tor (l+3):=fun l x d=>((x d:ℤ):ZMod (l+3))
 let w:ℕ→ℂ:=fun l=>cI*((-(v*u l):ℝ):ℂ)
 let f:ℕ→Md→ℂ:=fun l x=>if box l x then FF (mu (l+3) (β l) (cs l x)) (w l)-1 else 0
 let g:Md→ℂ:=fun x=>(if x=0 then (1:ℂ) else cxp (cI*((v/En x:ℝ):ℂ))/(1+cI*((v/En x:ℝ):ℂ)))-1
 have hvm:∀ l x,box l x→vm (l+3) (cs l x)=x:=fun l x h=>funext fun d=>(ZMod.valMinAbs_spec _ _).mpr ⟨rfl,h.2 d⟩
 have hcv:∀ l (k:Tor (l+3)),cs l (vm (l+3) k)=k:=fun l k=>funext fun d=>ZMod.coe_valMinAbs (k d)
 have hbv:∀ l (k:Tor (l+3)),k≠0→box l (vm (l+3) k):=fun l k hk=>⟨vm_ne (l+3) hk,fun d=>ZMod.valMinAbs_mem_Ioc (k d)⟩
 have hprod:∀ l,∏ k,FF (mu (l+3) (β l) k) (w l)=∏' x,(1+f l x):=by
  intro l;rw[tprod_eq_prod (s:=univ.image (vm (l+3)))]
  ·rw[Finset.prod_image (fun a _ b _ h=>vm_inj (l+3) h)]
   refine prod_congr rfl fun k _=>?_
   by_cases hk:k=0
   ·have h1:¬ box l (vm (l+3) k):=fun h=>h.1 (by rw[hk];funext d;simp[vm])
    have h2:mu (l+3) (β l) k=0:=by simp[mu,xz,hk]
    simp only[f,h1,ite_false];rw[h2,FF_zero];ring
   ·simp only[f,hbv l k hk,ite_true,hcv];ring
  ·intro x hx
   have:¬ box l x:=fun h=>hx (mem_image.mpr ⟨cs l x,muv _,hvm l x h⟩)
   simp only[f,this,ite_false];ring
 have hsum:Summable fun x=>|v|^2*exp |v| *bd x:=bd_sum.mul_left _
 have hbd:∀ᶠ l in atTop,∀ x,‖f l x‖≤|v|^2*exp |v| *bd x:=by
  filter_upwards [hu0.eventually (gt_mem_nhds zero_lt_one)]with l hl x
  have h0:0≤|v|^2*exp |v| *bd x:=by have:=bd_nn x;positivity
  by_cases hb:box l x
  ·simp only[f,hb,ite_true]
   have hk:cs l x≠0:=by
    intro h;have h1:=hvm l x hb;rw[h]at h1
    exact hb.1 (by rw[← h1];funext d;simp[vm])
   have:=FF_dom (l+3) (hβ l) (v:=|v|) (by rw[hcast];exact hl.le) (abn v) (w l) (by
    dsimp only[w]
    rw[norm_mul,norm_I,one_mul,nre,nea,abs_neg,abs_mul,aop (hu l),hcast]) (cs l x) hk (D_im _ _ (mu_nn _ (hβ l) _))
   rwa [hvm l x hb]at this
  ·simp only[f,hb,ite_false,norm_zero];exact h0
 have hR:Tendsto (fun l:ℕ=>(l:ℝ)+3) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
 have hpt:∀ x,Tendsto (fun l=>f l x) atTop (𝓝 (g x)):=by
  intro x
  by_cases hx:x=0
  ·have h1:∀ l,f l x=0:=fun l=>by simp only[f,box,hx,ne_eq,not_true,false_and,ite_false]
   have h2:g x=0:=by simp only[g,hx,ite_true,sub_self]
   rw[h2];exact tendsto_const_nhds.congr fun l=>(h1 l).symm
  have hb:∀ᶠ l in atTop,box l x:=by
   filter_upwards [eventually_ge_atTop (∑ d,2*(x d).natAbs)]with l hl
   refine⟨hx,fun d=>?_⟩
   have:=sls (f:=fun d=>2*(x d).natAbs) (fun _ _=>Nat.zero_le _) (muv d)
   constructor <;> push_cast <;> omega
  have hE:0<En x:=by have:=En_ge x hx;linarith
  let A:ℕ→ℝ:=fun l=>∑ d,((l:ℝ)+3)^2*(1-cos (2*rpi*(x d)/((l:ℝ)+3)))
  have hA:Tendsto A atTop (𝓝 (En x)):=by
   have:En x=∑ d,(2*rpi*(x d:ℝ))^2/2:=by
    unfold En;rw[msum];exact scg rfl fun d _=>by ring
   rw[this];exact tendsto_finsetSum _ fun d _=>cos_lim _ hR
  have hlam:∀ᶠ l in atTop,β l*lam (l+3) (cs l x)=u l*A l:=by
   filter_upwards [hb]with l hl
   rw[lam_vm,hvm l x hl,hcast]
   dsimp only[u,A]
   rw[← msum];field_simp
  let s:ℕ→ℝ:=fun l=>if box l x then β l*lam (l+3) (cs l x) else 1
  have hkn:∀ l,box l x→cs l x≠0:=by
   intro l hl h;have h1:=hvm l x hl;rw[h]at h1
   exact hx (by rw[← h1];funext d;simp[vm])
  have hs:∀ l,0<s l:=by
   intro l;dsimp only[s];split_ifs with h
   ·exact mul_pos (hβ l) (lltle (by positivity) (lam_ge (l+3) _ (hkn l h)))
   ·norm_num
  have hsA:∀ᶠ l in atTop,s l=u l*A l:=by
   filter_upwards [hb,hlam]with l h1 h2
   simp only[s,h1,ite_true];exact h2
  have hs0:Tendsto s atTop (𝓝 0):=by
   have:=hu0.mul hA
   rw[zero_mul]at this;exact this.congr' (hsA.mono fun l h=>h.symm)
  have hm:∀ᶠ l in atTop,mu (l+3) (β l) (cs l x)=exp (-(s l))/(1-exp (-(s l))):=by
   filter_upwards [hb]with l hl
   simp only[s,hl,ite_true];unfold mu xz;rw[ier (hkn l hl),neg_mul]
  have h:=(FF_lim (v:=v) hE hs hs0 hm u hu hu0 hsA hA (θ:=fun l=>-(v*u l)) (fun l=>rfl)).sub_const 1
  have h2:g x=cxp (cI*((v/En x:ℝ):ℂ))/(1+cI*((v/En x:ℝ):ℂ))-1:=by simp only[g,hx,ite_false]
  rw[h2];refine h.congr' ?_
  filter_upwards [hb]with l hl
  simp only[f,hl,ite_true];rfl
 have hlim:=tendsto_tprod_one_add_of_dominated_convergence hsum hpt hbd
 have hgb:∀ x,‖g x‖≤|v|^2*exp |v| *bd x:=fun x=>le_of_tendsto (hpt x).norm (hbd.mono fun l h=>h x)
 have hgs:Summable g:=Summable.of_norm_bounded hsum hgb
 have hmul:=(Complex.multipliable_one_add_of_summable hgs).hasProd
 refine⟨_,hlim.congr fun l=>(hprod l).symm,?_⟩
 refine hmul.congr_fun fun x=>?_
 simp only[g];ring
end
section
open Matrix FDD Filter Topology
lemma absB (A:Finset ℕ) (q P a:ℕ→ℝ) {D B θ:ℝ} (hP0:∀ k,0≤P k) (hq0:∀ k∈A,0≤q k) (hq:∑ k∈A,q k=1)
  (hP:HasSum P 1) (hPa:HasSum (fun k=>P k*a k) 0) (hs:Summable fun k=>P k*a k^2) (hB:∑' k,P k*a k^2≤B)
  (hD:∑ k∈A,max (q k-P k) 0*(1+a k^2)≤D) (hθ:0<θ) :
  |∑ k∈A,q k*a k|≤D+θ*B+D/θ∧∀ e:ℕ→ℂ,(∀ k,‖e k‖≤1)→‖∑ k∈A,(q k:ℂ)*e k-∑' k,(P k:ℂ)*e k‖≤2*D:=by
 classical
 let Q:ℕ→ℝ:=fun k=>if k∈A then q k else 0
 let h:ℕ→ℝ:=fun k=>Q k-P k
 have hfin:∀ f:ℕ→ℝ,HasSum (fun k=>if k∈A then f k else 0) (∑ k∈A,f k):=by
  intro f;have:HasSum (fun k=>if k∈A then f k else 0) (∑ k∈A,if k∈A then f k else 0):=hsf (fun k hk=>ier hk)
  rwa [scg rfl fun k hk=>iel hk]at this
 have hQ:HasSum Q 1:=by have:=hfin q;rwa [hq]at this
 have hh:HasSum h 0:=by have:=hQ.sub hP;rwa [sub_self]at this
 have hpos:∀ k,max (h k) 0=if k∈A then max (q k-P k) 0 else 0:=by
  intro k;dsimp only[h,Q];split_ifs
  ·rfl
  ·rw[zero_sub];exact max_eq_right (by linarith[hP0 k])
 have hp1:HasSum (fun k=>max (h k) 0) (∑ k∈A,max (q k-P k) 0):=by
  simp only[hpos];exact hfin _
 have hp2:HasSum (fun k=>max (h k) 0*(1+a k^2)) (∑ k∈A,max (q k-P k) 0*(1+a k^2)):=by
  have:=hfin fun k=>max (q k-P k) 0*(1+a k^2)
  refine this.congr_fun fun k=>?_
  rw[hpos];split_ifs <;> simp
 have hle:∑ k∈A,max (q k-P k) 0≤D:=by
  refine(ssl fun k _=>?_).trans hD
  nlinarith[le_max_right (q k-P k) 0,mnn (le_max_right (q k-P k) 0) (sqn (a k))]
 have hneg:∀ k,max (-(h k)) 0=max (h k) 0-h k:=by
  intro k;rcases le_total (h k) 0 with h1 | h1
  ·rw[max_eq_left (by linarith),max_eq_right h1];ring
  ·rw[max_eq_right (by linarith),max_eq_left h1];ring
 have hn1:HasSum (fun k=>max (-(h k)) 0) (∑ k∈A,max (q k-P k) 0):=by
  simp only[hneg];have:=hp1.sub hh;rwa [sub_zero]at this
 have hnP:∀ k,max (-(h k)) 0≤P k:=by
  intro k;refine max_le ?_ (hP0 k)
  dsimp only[h,Q];split_ifs with hk
  ·linarith[hq0 k hk]
  ·linarith
 have habs:∀ k,|h k| =max (h k) 0+max (-(h k)) 0:=by
  intro k;rcases le_total (h k) 0 with h1 | h1
  ·rw[abs_of_nonpos h1,max_eq_right h1,max_eq_left (by linarith)];ring
  ·rw[aon h1,max_eq_left h1,max_eq_right (by linarith)];ring
 constructor
 ·have hQa:HasSum (fun k=>h k*a k) (∑ k∈A,q k*a k):=by
   have:=(hfin fun k=>q k*a k).sub hPa
   rw[sub_zero]at this;refine this.congr_fun fun k=>?_
   dsimp only[h,Q];split_ifs <;> ring
  have hb:HasSum (fun k=>max (h k) 0*(1+a k^2)+(θ*(P k*a k^2)+max (-(h k)) 0/θ))
    (∑ k∈A,max (q k-P k) 0*(1+a k^2)+(θ*∑' k,P k*a k^2+(∑ k∈A,max (q k-P k) 0)/θ)) :=
   hp2.add ((hs.hasSum.mul_left θ).add (hn1.div_const θ))
  have hbd:∀ k,‖h k*a k‖≤ max (h k) 0*(1+a k^2)+(θ*(P k*a k^2)+max (-(h k)) 0/θ):=by
   intro k;rw[nea,abs_mul,habs,add_mul];have h1:|a k|≤1+a k^2:=by rw[← sq_abs];nlinarith[sqn (|a k| -1),abn (a k)]
   have h2:|a k|≤θ*a k^2+1/θ:=by
    rw[← sq_abs];have:θ*|a k|^2+1/θ-|a k| =((θ*|a k| -1)^2+θ*|a k|)/θ:=by field_simp;ring
    have h3:0≤((θ*|a k| -1)^2+θ*|a k|)/θ:=by positivity
    linarith
   have h3:=mll h1 (le_max_right (h k) 0)
   have h4:=mll h2 (le_max_right (-(h k)) 0)
   have h5:=mlr (hnP k) (by positivity:0≤θ*a k^2)
   have h6:max (-(h k)) 0*(θ*a k^2+1/θ)=max (-(h k)) 0*(θ*a k^2)+max (-(h k)) 0/θ:=by ring
   rw[h6]at h4;linarith
  have:=hQa.norm_le_of_bounded hb hbd
  rw[nea]at this;refine this.trans ?_
  have h7:=mll hB hθ.le
  have h8:=ddr hle hθ.le
  linarith
 ·intro e he
  have hPe:Summable fun k=>(P k:ℂ)*e k:=Summable.of_norm_bounded hP.summable fun k=>by
   rw[norm_mul,nre,nea,aon (hP0 k)];exact mul_le_of_le_one_right (hP0 k) (he k)
  have hQe:HasSum (fun k=>(Q k:ℂ)*e k) (∑ k∈A,(q k:ℂ)*e k):=by
   have:HasSum (fun k=>(Q k:ℂ)*e k) (∑ k∈A,(Q k:ℂ)*e k):=hsf (fun k hk=>by simp only[Q,hk,ite_false];simp)
   have e2:∑ k∈A,(Q k:ℂ)*e k=∑ k∈A,(q k:ℂ)*e k:=scg rfl fun k hk=>by simp only[Q,hk,ite_true]
   rwa [e2]at this
  have h1:=hQe.sub hPe.hasSum
  have h2:=hp1.add hn1
  refine(h1.norm_le_of_bounded h2 fun k=>?_).trans (by linarith)
  rw[← sub_mul,norm_mul,← Complex.ofReal_sub,nre,nea,← habs];exact mul_le_of_le_one_right (abn _) (he k)
variable (L:ℕ) [NeZero L]
def cB:ℝ:=exp 1*∑' x,bd x
lemma cB_nn:0≤cB:=mnn (epo _).le (tsum_nonneg bd_nn)
lemma sq_le_ee (x:ℝ):x^2≤2*exp x+2*exp (-x):=by
 have h:=fun y:ℝ=>fun hy:0≤y=>Real.quadratic_le_exp_of_nonneg hy
 rcases le_total 0 x with h1 | h1
 ·have a:=h x h1;have b:=epo (-x);linarith
 ·have a:=h (-x) (by linarith);have b:=epo x;rw[neg_sq]at a;linarith
lemma P0_mom {t:ℝ} (ht:0<t) (hu:t/(L:ℝ)^2≤1) :
  (Summable fun q=>P0 L t q*(t/(L:ℝ)^2*((q:ℝ)-m0 L t))^2)∧∑' q,P0 L t q*(t/(L:ℝ)^2*((q:ℝ)-m0 L t))^2≤4*exp cB ∧
   HasSum (fun q=>P0 L t q*(t/(L:ℝ)^2*((q:ℝ)-m0 L t))) 0:=by
 let a:ℕ→ℝ:=fun q=>t/(L:ℝ)^2*((q:ℝ)-m0 L t)
 have h0:=P0_nn L ht
 have hE:∀ r:ℝ,|r|≤1→∃ G,HasSum (fun q=>P0 L t q*exp (r*a q)) G∧G≤exp (r^2*cB):=by
  intro r hr;obtain⟨G,h1,h2⟩:=P0_exp L ht hu hr
  refine⟨G,h1.congr_fun fun q=>?_,h2⟩
  dsimp only[a];rw[mul_assoc]
 obtain⟨G1,a1,a2⟩:=hE 1 (by norm_num)
 obtain⟨G2,b1,b2⟩:=hE (-1) (by norm_num)
 have hsum:=(a1.mul_left 2).add (b1.mul_left 2)
 have hle:∀ q,P0 L t q*a q^2≤2*(P0 L t q*exp (1*a q))+2*(P0 L t q*exp (-1*a q)):=by
  intro q;rw[one_mul,neg_one_mul];have:=mll (sq_le_ee (a q)) (h0 q)
  linarith
 have s2:Summable fun q=>P0 L t q*a q^2:=Summable.of_nonneg_of_le (fun q=>mnn (h0 q) (sqn _)) hle hsum.summable
 have s1:Summable fun q=>P0 L t q*a q:=by
  refine Summable.of_norm_bounded ((P0_sum L ht).summable.add s2) fun q=>?_
  rw[norm_mul,nea,nea,aon (h0 q),← mul_one_add];refine mll ?_ (h0 q)
  rw[← sq_abs];nlinarith[sqn (|a q| -1),abn (a q)]
 refine⟨s2,?_,?_⟩
 ·refine(s2.tsum_le_tsum hle hsum.summable).trans ?_
  rw[hsum.tsum_eq];have e1:(1:ℝ)^2*cB=cB:=by ring
  have e2:(-1:ℝ)^2*cB=cB:=by ring
  rw[e1]at a2;rw[e2]at b2;linarith
 ·set M:=∑' q,P0 L t q*a q with hM
  have hr:∀ r:ℝ,|r|≤1→1+r*M≤exp (r^2*cB):=by
   intro r hr;obtain⟨G,g1,g2⟩:=hE r hr
   refine ltr ?_ g2
   refine hasSum_le (fun q=>?_) ((P0_sum L ht).add (s1.hasSum.mul_left r)) g1
   have:=mll (add_one_le_exp (r*a q)) (h0 q)
   linarith
  have hc:=cB_nn
  have hz:∀ s:ℝ,s=1∨s=-1→s*M≤0:=by
   intro s hs;have hs2:s^2=1:=by rcases hs with rfl | rfl <;> norm_num
   have hs3:|s| =1:=by rcases hs with rfl | rfl <;> norm_num
   have hlim:Tendsto (fun r:ℝ=>2*cB*r) (𝓝[>] 0) (𝓝 0):=by
    have:Tendsto (fun r:ℝ=>2*cB*r) (𝓝 0) (𝓝 (2*cB*0)):=tendsto_id.const_mul _
    rw[mul_zero]at this;exact this.mono_left nhdsWithin_le_nhds
   refine ge_of_tendsto hlim ?_
   have e1:∀ᶠ r:ℝ in 𝓝[>] 0,r<1/(cB+1):=nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
   filter_upwards [e1,self_mem_nhdsWithin]with r h1 h2
   have h2:0<r:=h2
   have h3:r*(cB+1)<1:=by rwa [lt_div_iff₀ (by linarith)]at h1
   have h4:r≤1:=by nlinarith
   have h5:=hr (r*s) (by rw[abs_mul,hs3,aop h2];linarith)
   have e2:(r*s)^2*cB=r^2*cB:=by rw[mul_pow,hs2];ring
   rw[e2]at h5;have h6:r^2*cB≤1:=by nlinarith[mnn h2.le hc]
   have h7:=Real.abs_exp_sub_one_le (x:=r^2*cB) (by rw[aon (by positivity)];exact h6)
   rw[aon (by positivity:0≤r^2*cB)]at h7
   have h8:=(abs_le.mp h7).2
   have h9:r*(s*M)≤r*(2*cB*r):=by nlinarith
   exact le_of_mul_le_mul_left h9 h2
  have:M=0:=by linarith[hz 1 (Or.inl rfl),hz (-1) (Or.inr rfl)]
  rw[← this,hM];exact s1.hasSum
end
section
open Matrix FDD Filter Topology Conjectures.EdgePublic.FerroThermalTraceUniformBound
section fixl
variable {l:ℕ} {t y:ℝ}
lemma Rc (l:ℕ):((l+3:ℕ):ℝ)=(l:ℝ)+3:=by push_cast;ring
lemma Vc (l:ℕ):(((l+3)^3:ℕ):ℝ)=((l:ℝ)+3)^3:=by push_cast;ring
lemma sq_low (hy:1≤y) (n:ℕ) {s:ℝ} (hs:((l:ℝ)+3)^2/(2*y^n)^2≤ s):th (l+3) s≤3*y^n:=by
 have hR:(0:ℝ)<(l:ℝ)+3:=by positivity
 have hyn:1≤y^n:=one_le_pow₀ hy
 have h0:0<((l:ℝ)+3)^2/(2*y^n)^2:=by positivity
 have h1:((l:ℝ)+3)/(2*y^n)≤√s:=by
  refine Real.le_sqrt_of_sq_le ?_
  rw[div_pow];exact hs
 refine(th_le (l+3) (h0.trans_le hs)).trans ?_
 rw[Rc];have h2:((l:ℝ)+3)/√s≤2*y^n:=by
  rw[dli (lltle (by positivity) h1)]
  rw[dli (by positivity)]at h1
  linarith
 linarith
lemma Zbound (hy:1≤y) (ht:2≤t) (e:t*y^8=((l:ℝ)+3)^2) :
  Zf (l+3) (t/2)≤((((l+3)^3:ℕ):ℝ)+1)*exp (8*ferroC*y^12):=by
 have hR:(0:ℝ)<(l:ℝ)+3:=by positivity
 have hy0:0<y:=by linarith
 rw[← Z_bridge];refine(ferroZ_le_uniform_bound l (by linarith)).trans ?_
 refine mll (eleg ?_) (by positivity)
 have h0:(((l:ℝ)+3)/(2*y^4))^2≤t/2:=by
  rw[div_pow,← e,mul_pow,← pow_mul];rw[dli (by positivity)]
  nlinarith[mul_pos (by linarith:0<t) (pow_pos hy0 8)]
 have h1:(t/2)^(-(3:ℝ)/2)≤(((l:ℝ)+3)/(2*y^4))^(-(3:ℝ)):=by
  have:=Real.rpow_le_rpow_of_nonpos (by positivity) h0 (by norm_num:-(3:ℝ)/2≤0)
  refine this.trans (le_of_eq ?_)
  rw[← rpow_natCast,← rpow_mul (by positivity)]
  congr 1;norm_num
 have h2:(((l:ℝ)+3)/(2*y^4))^(-(3:ℝ))=8*y^12/((l:ℝ)+3)^3:=by
  rw[rpow_neg (by positivity),show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast,div_pow,inv_div]
  push_cast;ring
 rw[h2]at h1;have h7:(ferroV l:ℝ)=((l:ℝ)+3)^3:=by unfold ferroV;push_cast;ring
 rw[h7]
 calc
  _≤ferroC*((l:ℝ)+3)^3*(8*y^12/((l:ℝ)+3)^3):=mll h1 (mnn ferroC_pos.le (by positivity))
  _=_:=by field_simp
lemma sumW (l:ℕ) (t:ℝ) (p:ℕ):∑ q∈range (p+1),gW l t q=Fb (l+3) t p:=by
 rw[← bg_bridge]
 induction p with
 | zero=>simp[gW]
 | succ p ih =>
  rw[Finset.sum_range_succ,ih];unfold gW;rw[ier (Nat.succ_ne_zero p),Nat.add_sub_cancel];ring
lemma Z_ge_Fb (l:ℕ) (t:ℝ) (p:ℕ) (hp:2*p≤(l+3)^3) :
  ((((l+3)^3:ℕ):ℝ)-2*p+1)*Fb (l+3) t p≤Zf (l+3) t:=by
 rw[Z_sector,← sumW,msum];have hsub:range (p+1) ⊆ range ((l+3)^3/2+1):=Finset.range_subset_range.mpr (by omega)
 refine ltr (ssl fun q hq=>?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _=>?_)
 ·have hq:=mem_range.mp hq
  refine mlr ?_ (W_nonneg l q (by omega) t)
  have:(q:ℝ)≤p:=by exact_mod_cast (by omega:q≤p)
  linarith
 ·have hq:=mem_range.mp hq
  exact mnn (mult_pos _ _ (by omega)).le (W_nonneg l q (by omega) t)
lemma rho_ex:∃ f:ℝ→ℝ→ℝ,∀ y R,∃ N:ℕ,N=70∧f y R=y^N/R:=⟨fun y R=>y^70/R,fun _ _=>⟨70,rfl,rfl⟩⟩
def rho:ℝ→ℝ→ℝ:=rho_ex.choose
lemma rho_def (y R:ℝ):∃ N:ℕ,N=70∧rho y R=y^N/R:=rho_ex.choose_spec y R
lemma rho_eq (y R:ℝ):rho y R=y^70/R:=by
 obtain⟨N,h,e⟩:=rho_def y R
 rw[e,h]
lemma W1aux (t y R:ℝ):t*(8*(6*y^42*(3*y^12/R)^3))=1296*((t*y^8)*y^70/R^3):=by ring
lemma W1 (hy:1≤y) (ht:0<t) (e:t*y^8=((l:ℝ)+3)^2) (k:ℕ) (hkk:(k:ℝ)≤y^21) (h2:2*k≤(l+3)^3) :
  gW l t k≤exp (1296*rho y ((l:ℝ)+3))*hh (xz (l+3) t) k+exp (-y^16)*gW l (t/2) k:=by
 have hR:(0:ℝ)<(l:ℝ)+3:=by positivity
 have hy0:0<y:=by linarith
 have ht0:0<t/(2*y^16):=by positivity
 have hth:th (l+3) (t/(2*y^16))≤3*y^12:=by
  refine sq_low hy 12 ?_
  rw[← e,ddi (by positivity) (by positivity)]
  have:t*(2*y^12)^2=4*(t*y^24):=by ring
  rw[this];have:t*y^8*(2*y^16)=2*(t*y^24):=by ring
  rw[this];linarith[mul_pos ht (pow_pos hy0 24)]
 have hκ:∀ x x':Tor (l+3),hk (G1 (tau (l+3))) (t/(2*y^16)) x x'≤(3*y^12/((l:ℝ)+3))^3:=by
  intro x x';refine(G1_le (l+3) (by omega) ht0.le x x').trans ?_
  rw[Rc];refine ppl (div_nonneg ?_ hR.le) (ddr hth hR.le) 3
  exact snn fun _ _=>(epo _).le
 have h:=W_up l k h2 (M:=2*y^16/t) ht ht0.le hκ
 have e1:2*(t/(2*y^16))*(2*y^16/t)=2:=by field_simp
 have e2:-t*(2*y^16/t)/2=-y^16:=by field_simp
 rw[e1,e2]at h;refine h.trans (add_le_add (mlr (eleg ?_) (hh_nonneg _ (xz_nn _ _) _)) le_rfl)
 have h8:exp 2≤8:=by
  have:=Real.exp_one_lt_d9
  have h3:exp 2=exp 1*exp 1:=by rw[← exp_add];norm_num
  rw[h3];nlinarith[epo 1]
 have hk2:(k:ℝ)^2≤y^42:=by
  calc
   (k:ℝ)^2≤(y^21)^2:=ppl (cnn k) hkk 2
   _=_:=by ring
 calc
  _≤t*(8*(6*y^42*(3*y^12/((l:ℝ)+3))^3)):=by gcongr
  _=1296*((t*y^8)*y^70/((l:ℝ)+3)^3):=W1aux _ _ _
  _=_:=by rw[e];rw[rho_eq];field_simp
lemma m0_le (hy:1≤y) (ht:0<t) (e:t*y^8=((l:ℝ)+3)^2):m0 (l+3) t≤4*y^20:=by
 have hy0:0<y:=by linarith
 have h:=mu_sum (l+3) (by omega) ht
 have hth:th (l+3) (t/2)≤3*y^4:=by
  refine sq_low hy 4 ?_
  rw[← e,ddi (by positivity) (by positivity)]
  nlinarith[mul_pos ht (pow_pos hy0 8)]
 have hn:0≤th (l+3) (t/2):=snn fun _ _=>(epo _).le
 refine h.trans ?_
 rw[Rc,← e]
 calc
  _≤t*y^8/(8*t)*(3*y^4)^3:=by gcongr
  _=27/8*y^20:=by field_simp;ring
  _≤_:=by nlinarith[pow_pos hy0 20]
lemma Zlow0 {R ρ c:ℝ} (hRd:(l:ℝ)+3=R) (hρ0:0<ρ) (hc0:0≤c) (hc1:c≤512*ρ) (hcp:∀ p:ℝ,0≤p→p≤2*y^32→128*p^2/R^3≤c)
  (hc12:c*y^12≤512*ρ) (hs2:y^32≤ρ*R^3) (hy:2≤y) (ht:0<t) (e:t*y^8=R^2) (hρ:ρ≤1/1024) :
  (1-60000*ρ-exp (-y))*(((((l+3)^3:ℕ):ℝ)+1)*ZS (l+3) t)≤Zf (l+3) t:=by
 have hR1:(1:ℝ)≤R:=by linarith[cnn (α:=ℝ) l]
 have hR:(0:ℝ)<R:=by linarith
 have hy1:1≤y:=by linarith
 have hy0:0<y:=by linarith
 obtain⟨p0,hp0d⟩:∃ p0,p0=⌈y^32⌉₊:=⟨_,rfl⟩
 have hp1:y^32≤p0:=by rw[hp0d];exact Nat.le_ceil _
 have hp2:(p0:ℝ)≤2*y^32:=by
  have:=Nat.ceil_lt_add_one (by positivity:0≤y^32)
  rw[← hp0d]at this;have h1:1≤y^32:=one_le_pow₀ hy1
  linarith
 have hc2:c≤1/2:=by linarith
 have h1c:0<1-c:=by linarith
 have hc3:128*(p0:ℝ)^2/(((l+3:ℕ):ℝ))^3≤c:=by
  rw[Rc,hRd];exact hcp _ (cnn _) hp2
 have hT:=T_low (L:=l+3) (p:=p0) (by omega) ht.le hc3 (by linarith)
 obtain⟨t',ht'd⟩:∃ t',t'=t/(1-c):=⟨_,rfl⟩
 rw[← ht'd]at hT;have ht':t≤t':=by rw[ht'd,le_div_iff₀ h1c];nlinarith
 have ht'0:0<t':=ht.trans_le ht'
 have a1:=(hh_part (l+3) ht'0 p0).trans (hh_zero_mode (l+3) t' p0)
 have a2:=ZS_pert (l+3) (by omega) ht hc0 hc2
 rw[← ht'd]at a2;have hth:th (l+3) (t/2)≤3*y^4:=by
  refine sq_low hy1 4 ?_
  rw[hRd,← e,ddi (by positivity) (by positivity)]
  nlinarith[mul_pos ht (pow_pos hy0 8)]
 have hth2:th (l+3) (t/2/2)≤3*y^4:=by
  refine sq_low hy1 4 (le_of_eq ?_)
  rw[hRd,← e];field_simp
 have hn:∀ s,0≤th (l+3) s:=fun s=>snn fun _ _=>(epo _).le
 have hz:=ZS_ge (l+3) ht
 have a3:(1-27648*ρ)*ZS (l+3) t≤ZS (l+3) t':=by
  refine ltr (mlr ?_ (by linarith)) a2
  have h1:th (l+3) (t/2)^3≤(3*y^4)^3:=ppl (hn _) hth 3
  have h2:2*c*th (l+3) (t/2)^3≤54*(c*y^12):=by
   calc
    _≤2*c*(3*y^4)^3:=by gcongr
    _=_:=by ring
  linarith
 have a4:exp (-(4*t'/(((l+3:ℕ):ℝ))^2)*p0)*ZS (l+3) (t'/2)≤exp (-y):=by
  have h1:ZS (l+3) (t'/2)≤exp (7*y^20):=by
   refine(ZS_mono (l+3) (half_pos ht) (by linarith)).trans ((ZS_le (l+3) (by omega) (half_pos ht)).trans (eleg ?_))
   rw[Rc,hRd,← e];have h1:th (l+3) (t/2/2)^3≤(3*y^4)^3:=ppl (hn _) hth2 3
   calc
    _≤t*y^8/(8*(t/2))*(3*y^4)^3:=by gcongr
    _=27/4*y^20:=by field_simp;ring
    _≤_:=by nlinarith[pow_pos hy0 20]
  have h2:-(4*t'/(((l+3:ℕ):ℝ))^2)*p0≤-(4*y^24):=by
   rw[Rc,hRd,← e];have h3:4/y^8≤4*t'/(t*y^8):=by
    rw[ddi (by positivity) (by positivity)]
    nlinarith[mlr ht' (pow_pos hy0 8).le]
   have h4:=mmm h3 hp1 (by positivity) (by positivity)
   have h5:4/y^8*y^32=4*y^24:=by field_simp
   rw[h5]at h4;linarith
  calc
   _≤exp (-(4*y^24))*exp (7*y^20):=mmm (eleg h2) h1 (by linarith[ZS_ge (l+3) (half_pos ht'0)]) (epo _).le
   _≤_:=by
    rw[← exp_add,exp_le_exp];have h6:y^24=y^4*y^20:=by ring
    have h7:(16:ℝ)≤y^4:=by calc (16:ℝ)=2^4:=by norm_num
                    _≤_:=ppl (by norm_num) hy 4
    have h8:y≤y^20:=le_self_pow₀ hy1 (by norm_num)
    rw[h6];nlinarith[pow_pos hy0 20]
 have a5:ZS (l+3) t*(1-c-27648*ρ-exp (-y))≤Fb (l+3) t p0:=by
  refine ltr ?_ hT
  have h1:=mll (a1.trans' (sub_le_sub a3 a4)) h1c.le
  refine ltr ?_ h1
  have h2:=epo (-y)
  have q1:=mnn hc0 h2.le
  have q2:=mnn hc0 (mnn hρ0.le (by linarith:0≤ZS (l+3) t))
  have q3:=mnn h2.le (by linarith:0≤ZS (l+3) t-1)
  have q4:(1-c)*((1-27648*ρ)*ZS (l+3) t-exp (-y))-ZS (l+3) t*(1-c-27648*ρ-exp (-y)) =
   27648*(c*(ρ*ZS (l+3) t))+c*exp (-y)+exp (-y)*(ZS (l+3) t-1):=by ring
  linarith
 have hF0:0≤Fb (l+3) t p0:=ltr (mnn h1c.le (hh_nonneg _ (fun _=>(epo _).le) _)) hT
 have hV:(((l+3)^3:ℕ):ℝ)=R^3:=by rw[Vc,hRd]
 have h2p:2*p0≤(l+3)^3:=by
  have:(2:ℝ)*p0≤(((l+3)^3:ℕ):ℝ):=by
   rw[hV];have q:=mlr hρ (pnn hR.le 3)
   have q0:=pnn hR.le 3
   linarith
  exact_mod_cast this
 refine ltr ?_ (Z_ge_Fb l t p0 h2p)
 rw[hV];have b1:(R^3+1)*(1-4*ρ)≤R^3-2*p0+1:=by
  have q:(R^3+1)*(1-4*ρ)=R^3+1-4*(ρ*R^3)-4*ρ:=by ring
  rw[q];linarith
 refine ltr ?_ (mlr b1 hF0)
 refine ltr ?_ (mll a5 (mnn (by positivity) (by linarith)))
 have b2:1-60000*ρ-exp (-y)≤(1-4*ρ)*(1-c-27648*ρ-exp (-y)):=by
  have q1:=mnn hρ0.le hc0
  have q2:=mnn hρ0.le (epo (-y)).le
  have q3:=mnn hρ0.le hρ0.le
  have q4:(1-4*ρ)*(1-c-27648*ρ-exp (-y))=1-c-27652*ρ-exp (-y)+4*(ρ*c)+110592*(ρ*ρ)+4*(ρ*exp (-y)):=by ring
  rw[q4];linarith
 calc
  _≤((1-4*ρ)*(1-c-27648*ρ-exp (-y)))*((R^3+1)*ZS (l+3) t):=mlr b2 (mnn (by positivity) (by linarith))
  _=_:=by ring
lemma Zlow (hy:2≤y) (ht:0<t) (e:t*y^8=((l:ℝ)+3)^2) (hρ:rho y ((l:ℝ)+3)≤1/1024) :
  (1-60000*rho y ((l:ℝ)+3)-exp (-y))*(((((l+3)^3:ℕ):ℝ)+1)*ZS (l+3) t)≤Zf (l+3) t:=by
 have hR1:(1:ℝ)≤(l:ℝ)+3:=ltr (by norm_num) (le_add_of_nonneg_left (cnn l))
 have hy1:1≤y:=one_le_two.trans hy
 generalize hRd:(l:ℝ)+3=R at *
 have hR:(0:ℝ)<R:=lltle one_pos hR1
 have hy0:0<y:=lltle one_pos hy1
 obtain⟨N,hN,hNr⟩:=rho_def y R
 rw[hNr]at hρ ⊢;have hyR:y^N≤R:=((dli hR).mp hρ).trans (mul_le_of_le_one_left hR.le (by norm_num))
 have small:∀ n:ℕ,n≤N+N→y^n/R^3≤y^N/R:=by
  intro n hn;rw[ddi (pow_pos hR 3) hR];have h1:y^n≤y^(N+N):=pow_le_pow_right₀ hy1 hn
  have h2:y^(N+N)=y^N*y^N:=pow_add y N N
  have pN:=pnn hy0.le N
  calc
   _≤y^N*y^N*R:=by rw[← h2];exact mlr h1 hR.le
   _≤y^N*R*R:=mlr (mll hyR pN) hR.le
   _≤y^N*R*R*R:=le_mul_of_one_le_right (mnn (mnn pN hR.le) hR.le) hR1
   _=_:=by generalize y^N=g;ring
 have hg:∀ n:ℕ,0<y^n/R:=fun n=>div_pos (pow_pos hy0 n) hR
 have hg3:∀ n:ℕ,0≤y^n/R^3:=fun n=>div_nonneg (pnn hy0.le n) (pnn hR.le 3)
 have h70:=hg N
 have h64:=hg3 64
 have s64:=small 64 (by omega)
 have s76:=small 76 (by omega)
 have s32:=small 32 (by omega)
 clear hg hg3 small hyR hNr
 generalize y^N/R=ρ at *
 refine Zlow0 (c:=512*(y^64/R^3)) hRd h70 (mnn (by norm_num) h64)
  (mll s64 (by norm_num)) ?_ ?_ ?_ hy ht e hρ
 ·intro p hp hp2
  rw[← mul_div_assoc];refine ddr ?_ (pow_pos hR 3).le
  have h1:=mll (ppl hp hp2 2) (by norm_num:(0:ℝ)≤128)
  refine h1.trans (le_of_eq ?_)
  rw[mul_pow,← pow_mul];norm_num [← mul_assoc]
 ·have h1:512*(y^64/R^3)*y^12=512*(y^76/R^3):=by rw[show 76=64+12 by norm_num,pow_add];ring
  rw[h1];exact mll s76 (by norm_num)
 ·exact(dli (pow_pos hR 3)).mp s32
end fixl
lemma Edec:∀ᶠ l:ℕ in atTop,∀ p:ℕ,2*p≤(l+3)^3→2*(p:ℝ)/((l:ℝ)+3)^2≤E₀ l p:=by
 obtain⟨C,hC,hE⟩:=FerroSpinGap.exists_lower_bound_const
 have hR:Tendsto (fun l:ℕ=>(l:ℝ)+3) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
 have e2:∀ᶠ l:ℕ in atTop,C*((l:ℝ)+3)^(-(4:ℝ)/13)<1/2:=by
  have h:=((tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<4/13)).comp hR).const_mul C
  rw[mul_zero]at h;have h2:=h.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/2))
  filter_upwards [h2]with l hl
  rw[neg_div];exact hl
 filter_upwards [e2]with l h2 p hp
 have hR0:(0:ℝ)<(l:ℝ)+3:=by positivity
 have hR3:(3:ℝ)≤(l:ℝ)+3:=by linarith[cnn (α:=ℝ) l]
 rcases Nat.eq_zero_or_pos p with rfl | hp1
 ·obtain⟨i,hi⟩:=FerroSpinGap.exists_kEval_eq_E₀ (FerroSpinGap.kDim_pos hp)
  have:=FerroSpinGap.kEval_nonneg l 0 i
  rw[hi]at this;simpa using this
 ·refine ltr ?_ (hE l p hp1 hp)
  have hV:(0:ℝ)<(((l+3)^3:ℕ):ℝ):=by positivity
  have hpV:(p:ℝ)/(((l+3)^3:ℕ):ℝ)≤1/2:=by
   rw[dli hV];have:(2:ℝ)*p≤(((l+3)^3:ℕ):ℝ):=by exact_mod_cast hp
   linarith
  have hg:8/((l:ℝ)+3)^2≤gap l:=by
   unfold gap;have hb:|2*rpi/gR l|≤rpi:=by
    have:gR l=(l:ℝ)+3:=rfl
    rw[this,aon (by positivity),dli hR0];nlinarith[pi_pos]
   have h2:=Real.cos_le_one_sub_mul_cos_sq hb
   have h5:2/rpi^2*(2*rpi/gR l)^2=8/((l:ℝ)+3)^2:=by
    have:gR l=(l:ℝ)+3:=rfl
    rw[this];have:=pi_pos.ne';field_simp;norm_num
   linarith
  have a1:(1:ℝ)/2≤1-C*gR l^(-(4:ℝ)/13):=by
   have:gR l=(l:ℝ)+3:=rfl
   rw[this];linarith
  have a2:(1:ℝ)/2≤1-(p:ℝ)/FerroSpinGap.V l:=by
   have:(FerroSpinGap.V l:ℝ)=(((l+3)^3:ℕ):ℝ):=rfl
   rw[this];linarith
  have hg0:=(FerroSpinGap.gap_pos l).le
  have a3:1/2*(8/((l:ℝ)+3)^2)*p≤(1-C*gR l^(-(4:ℝ)/13))*gap l*p :=
   mlr (mmm a1 hg (by positivity) (by linarith)) (cnn p)
  calc
   2*(p:ℝ)/((l:ℝ)+3)^2=1/2*(8/((l:ℝ)+3)^2)*p*(1/2):=by ring
   _≤_:=mmm a3 a2 (by norm_num) (ltr (by positivity) a3)
lemma geo_le {b:ℝ} (hb:0<b) (A:Finset ℕ):∑ k∈A,exp (-(b*k))≤1+1/b:=by
 have h1:exp (-b)<1:=el1 (by linarith)
 have hg:=hasSum_geometric_of_lt_one (epo (-b)).le h1
 have e:∀ k:ℕ,exp (-(b*k))=exp (-b)^k:=fun k=>by rw[← Real.exp_nat_mul];ring_nf
 simp only[e];refine(sum_le_hasSum A (fun k _=>pnn (epo _).le k) hg).trans ?_
 have h2:exp (-b)*(1+b)≤1:=by
  have h3:=mll (add_one_le_exp b) (epo (-b)).le
  rw[← exp_add,neg_add_cancel,exp_zero]at h3;linarith
 rw[inv_le_iff_one_le_mul₀ (by linarith)]
 have:(1+1/b)*(1-exp (-b))=1+(1-exp (-b)*(1+b))/b:=by field_simp;ring
 have h4:0≤(1-exp (-b)*(1+b))/b:=div_nonneg (by linarith) hb.le
 linarith
lemma Dsum {y C ε B m:ℝ} (hy:1≤y) (P q:ℕ→ℝ) (hm0:0≤ m) (hm:m≤4*y^20) (A:Finset ℕ) (hε:0≤ε) (hP:∀ k,0≤P k)
  (hB:∑ k∈A,P k*(1+(1/y^8*((k:ℝ)-m))^2)≤B)
  (h1:∀ k∈A,(k:ℝ)≤y^21→q k≤(1+ε)*P k+2*exp (C*y^12-y^16)) (h2:∀ k∈A,q k≤2*exp (C*y^12-k/y^8)) :
  ∑ k∈A,max (q k-P k) 0*(1+(1/y^8*((k:ℝ)-m))^2)≤ε*B+1440*y^34*exp (C*y^12-y^13/4):=by
 have hy0:0<y:=by linarith
 have h8:0<y^8:=pow_pos hy0 8
 have h26:1≤y^26:=one_le_pow₀ hy
 have h13:1≤y^13:=one_le_pow₀ hy
 have h12:y^12≤y^13:=pow_le_pow_right₀ hy (by norm_num)
 have h16:y^13≤y^16:=pow_le_pow_right₀ hy (by norm_num)
 have hmy:m/y^8≤4*y^12:=by rw[dli h8];calc m≤4*y^20:=hm
                            _=_:=by ring
 have hmy0:0≤ m/y^8:=by positivity
 have key:∀ k∈A,max (q k-P k) 0*(1+(1/y^8*((k:ℝ)-m))^2) ≤
   ε*(P k*(1+(1/y^8*((k:ℝ)-m))^2))+288*y^26*exp (C*y^12-y^13/4)*exp (-(1/(4*y^8)*k)):=by
  intro k hk;obtain⟨x,hx⟩:∃ x,x=(k:ℝ)/y^8:=⟨_,rfl⟩
  have hx0:0≤x:=by rw[hx];positivity
  have ea:1/y^8*((k:ℝ)-m)=x-m/y^8:=by rw[hx];ring
  have ex:1/(4*y^8)*k=x/4:=by rw[hx];field_simp
  rw[ea,ex,mul_assoc (288*y^26),← exp_add];obtain⟨n,hn⟩:∃ n,n=m/y^8:=⟨_,rfl⟩
  rw[← hn]at hmy hmy0 ⊢;have hw:0≤1+(x-n)^2:=by positivity
  by_cases hc:(k:ℝ)≤y^21
  ·have hx1:x≤y^13:=by
    rw[hx,dli h8];calc _≤y^21:=hc
                   _=_:=by ring
   have h3:max (q k-P k) 0≤ε*P k+2*exp (C*y^12-y^16) :=
    max_le (by linarith[h1 k hk hc]) (by have:=mnn hε (hP k);positivity)
   have h4:1+(x-n)^2≤17*y^26:=by
    have:(x-n)^2≤(4*y^13)^2:=by
     rw[← sq_abs];refine ppl (abn _) (abs_le.mpr ⟨by linarith,by linarith⟩) 2
    have e:(4*y^13)^2=16*y^26:=by ring
    rw[e]at this;linarith
   have h5:exp (C*y^12-y^16)≤exp (C*y^12-y^13/4+-(x/4)):=eleg (by linarith)
   have h6:=mlr h3 hw
   have h7:2*exp (C*y^12-y^16)*(1+(x-n)^2)≤2*exp (C*y^12-y^13/4+-(x/4))*(17*y^26):=by gcongr
   have h9:0≤y^26*exp (C*y^12-y^13/4+-(x/4)):=by positivity
   refine h6.trans ?_
   rw[add_mul,mul_assoc ε];refine add_le_add le_rfl (h7.trans ?_)
   calc
    _=34*(y^26*exp (C*y^12-y^13/4+-(x/4))):=by ring
    _≤288*(y^26*exp (C*y^12-y^13/4+-(x/4))):=by linarith
    _=_:=by ring
  ·push Not at hc
   have hx1:y^13≤x:=by
    rw[hx,le_div_iff₀ h8];calc _=y^21:=by ring
                   _≤_:=hc.le
   have h3:max (q k-P k) 0≤2*exp (C*y^12-x):=by
    have:=h2 k hk;rw[← hx]at this
    exact max_le (by linarith[hP k]) (by positivity)
   have h4:1+(x-n)^2≤17*x^2:=by
    have:(x-n)^2≤(4*x)^2:=by
     rw[← sq_abs (x-n)];refine ppl (abn _) (abs_le.mpr ⟨by linarith,by linarith⟩) 2
    nlinarith
   have h5:x^2≤8*exp (x/2):=by
    have:=Real.quadratic_le_exp_of_nonneg (by linarith:0≤x/2);nlinarith
   have h6:exp (C*y^12-x)*exp (x/2)≤exp (C*y^12-y^13/4+-(x/4)):=by
    rw[← exp_add];exact eleg (by linarith)
   have h7:0≤ε*(P k*(1+(x-n)^2)):=mnn hε (mnn (hP k) hw)
   have hE:=epo (C*y^12-y^13/4+-(x/4))
   calc
    _≤2*exp (C*y^12-x)*(17*(8*exp (x/2))):=mmm h3 (h4.trans (by linarith)) hw (by positivity)
    _=272*(exp (C*y^12-x)*exp (x/2)):=by ring
    _≤272*exp (C*y^12-y^13/4+-(x/4)):=by linarith
    _≤288*y^26*exp (C*y^12-y^13/4+-(x/4)):=mlr (by linarith) hE.le
    _≤_:=by linarith
 refine(ssl key).trans ?_
 rw[sad,← msum,← msum];refine add_le_add (mll hB hε) ?_
 have hg:=geo_le (by positivity:0<1/(4*y^8)) A
 have h9:1+1/(1/(4*y^8))≤5*y^8:=by
  rw[one_div_one_div];have:1≤y^8:=one_le_pow₀ hy
  linarith
 calc
  _≤288*y^26*exp (C*y^12-y^13/4)*(5*y^8):=mll (hg.trans h9) (by positivity)
  _=_:=by ring
def qq (l:ℕ) (t:ℝ) (k:ℕ):ℝ:=((((l+3)^3:ℕ):ℝ)-2*k+1)*gW l t k/Zf (l+3) t
section pb
variable {l:ℕ} {t y ζ:ℝ}
lemma qbd (hy:1≤y) (ht:2≤t) (e:t*y^8=((l:ℝ)+3)^2) (hζ:ζ≤1/2)
  (hZ:(1-ζ)*(((((l+3)^3:ℕ):ℝ)+1)*ZS (l+3) t)≤Zf (l+3) t) (hE:∀ p:ℕ,2*p≤(l+3)^3→2*(p:ℝ)/((l:ℝ)+3)^2≤E₀ l p)
  (k:ℕ) (hk:2*k≤(l+3)^3) :
  0≤qq l t k∧((k:ℝ)≤y^21→qq l t k≤exp (1296*rho y ((l:ℝ)+3))/(1-ζ)*P0 (l+3) t k+2*exp (8*ferroC*y^12-y^16)) ∧
   qq l t k≤2*exp (8*ferroC*y^12-k/y^8):=by
 have ht0:0<t:=by linarith
 have hy0:0<y:=by linarith
 have hz:=ZS_ge (l+3) ht0
 have hV0:(0:ℝ)<(((l+3)^3:ℕ):ℝ)+1:=by positivity
 have h1ζ:0<1-ζ:=by linarith
 have hZ0:0<Zf (l+3) t:=lltle (mul_pos h1ζ (mul_pos hV0 (by linarith))) hZ
 have hm:=mult_pos _ _ hk
 have hm2:(((l+3)^3:ℕ):ℝ)-2*k+1≤(((l+3)^3:ℕ):ℝ)+1:=by linarith[cnn (α:=ℝ) k]
 have hhalf:=(W_le_Z l k hk (t/2)).trans (Zbound hy ht e)
 have hr:∀ s:ℝ,0≤ s→s*((((l+3)^3:ℕ):ℝ)+1)/Zf (l+3) t≤2*s:=by
  intro s hs;rw[dli hZ0];have h1:1/2*((((l+3)^3:ℕ):ℝ)+1)≤Zf (l+3) t:=by
   refine ltr ?_ hZ
   exact mmm (by linarith) (le_mul_of_one_le_right hV0.le hz) hV0.le h1ζ.le
  have:=mll h1 hs
  linarith
 refine⟨div_nonneg (mnn hm.le (W_nonneg l k hk t)) hZ0.le,fun hk21=>?_,?_⟩
 ·have h1:=mll (W1 hy ht0 e k hk21 hk) hm.le
  have hh0:=hh_nonneg _ (xz_nn (l+3) t) k
  set E:=exp (1296*rho y ((l:ℝ)+3)) with hEd
  have hE0:0<E:=epo _
  have h2:((((l+3)^3:ℕ):ℝ)-2*k+1)*gW l t k≤E*((((l+3)^3:ℕ):ℝ)+1)*hh (xz (l+3) t) k+exp (8*ferroC*y^12-y^16)*((((l+3)^3:ℕ):ℝ)+1):=by
   refine h1.trans ?_
   have a1:=mlr hm2 (mnn hE0.le hh0)
   have a2:=mll hhalf (epo (-y^16)).le
   have a3:exp (8*ferroC*y^12-y^16)=exp (-y^16)*exp (8*ferroC*y^12):=by rw[← exp_add];ring_nf
   rw[a3];linarith
  unfold qq;refine(ddr h2 hZ0.le).trans ?_
  rw[add_div];refine add_le_add ?_ (hr _ (epo _).le)
  unfold P0;have h3:E/(1-ζ)*(hh (xz (l+3) t) k/ZS (l+3) t)=E*((((l+3)^3:ℕ):ℝ)+1)*hh (xz (l+3) t) k/((1-ζ)*(((((l+3)^3:ℕ):ℝ)+1)*ZS (l+3) t)):=by
   have:ZS (l+3) t≠0:=by linarith
   field_simp
  rw[h3];exact div_le_div_of_nonneg_left (mnn (mnn hE0.le hV0.le) hh0) (mul_pos h1ζ (mul_pos hV0 (by linarith))) hZ
 ·have h1:=W_decay l k hk ht0.le
  have h2:exp (-(t/2)*E₀ l k)≤exp (-(k/y^8)):=by
   refine eleg ?_
   have:=mll (hE k hk) (by linarith:0≤t/2)
   have e2:t/2*(2*(k:ℝ)/((l:ℝ)+3)^2)=k/y^8:=by rw[← e];field_simp
   rw[e2]at this;linarith
  have h3:((((l+3)^3:ℕ):ℝ)-2*k+1)*gW l t k≤exp (8*ferroC*y^12-k/y^8)*((((l+3)^3:ℕ):ℝ)+1):=by
   have h4:=mll (h1.trans (mlr h2 (W_nonneg l k hk (t/2)))) hm.le
   have a2:=mll hhalf (epo (-((k:ℝ)/y^8))).le
   have a3:exp (8*ferroC*y^12-k/y^8)=exp (-((k:ℝ)/y^8))*exp (8*ferroC*y^12):=by rw[← exp_add];ring_nf
   rw[a3];linarith
  unfold qq;exact(ddr h3 hZ0.le).trans (hr _ (epo _).le)
lemma qsum (hZ0:0<Zf (l+3) t):∑ k∈range ((l+3)^3/2+1),qq l t k=1:=by
 unfold qq;rw[← sum_div,← Z_sector,div_self hZ0.ne']
end pb
def DD (r y:ℝ):ℝ :=
 (exp (1296*r)/(1-(60000*r+exp (-y)))-1)*(1+4*exp cB)+1440*y^34*exp (8*ferroC*y^12-y^13/4)
lemma DD_lim {r y:ℕ→ℝ} (hr:Tendsto r atTop (𝓝 0)) (hy:Tendsto y atTop atTop):Tendsto (fun l=>DD (r l) (y l)) atTop (𝓝 0):=by
 have h1:Tendsto (fun l=>exp (-y l)) atTop (𝓝 0):=Real.tendsto_exp_neg_atTop_nhds_zero.comp hy
 have h2:Tendsto (fun l=>exp (1296*r l)) atTop (𝓝 1):=by
  have:=(Real.continuous_exp.tendsto _).comp (hr.const_mul 1296)
  simpa [Function.comp_def]using this
 have h3:Tendsto (fun l=>1-(60000*r l+exp (-y l))) atTop (𝓝 1):=by
  have:=((hr.const_mul 60000).add h1).const_sub 1
  simpa using this
 have h4:Tendsto (fun l=>(exp (1296*r l)/(1-(60000*r l+exp (-y l)))-1)*(1+4*exp cB)) atTop (𝓝 0):=by
  have:=((h2.div h3 one_ne_zero).sub_const 1).mul_const (1+4*exp cB)
  simpa using this
 have h5:Tendsto (fun l=>1440*(y l)^34*exp (8*ferroC*(y l)^12-(y l)^13/4)) atTop (𝓝 0):=by
  have h6:Tendsto (fun l=>1440*((y l)^34*exp (-y l))) atTop (𝓝 0):=by
   have:=((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 34).comp hy).const_mul 1440
   simpa using this
  refine squeeze_zero' ?_ ?_ h6
  ·filter_upwards [hy.eventually_ge_atTop 1]with l hl
   have:0<y l:=by linarith
   positivity
  ·filter_upwards [hy.eventually_ge_atTop 1,hy.eventually_ge_atTop (32*ferroC+4)]with l hl hl2
   have h0:0<y l:=by linarith
   rw[mul_assoc];refine mll (mll (eleg ?_) (pnn h0.le 34)) (by norm_num)
   have e:(y l)^13=(y l)^12*y l:=pow_succ _ _
   have h7:=mll hl2 (pnn h0.le 12)
   have h8:y l≤(y l)^12:=by simpa using pow_le_pow_right₀ hl (by norm_num:1≤12)
   rw[e];linarith
 have:=h4.add h5
 simpa [DD]using this
lemma step0 (l:ℕ) {t y r:ℝ} (hy:2≤y) (ht:2≤t) (e:t*y^8=((l:ℝ)+3)^2) (hr0:0<r)
  (hζ:60000*r+exp (-y)≤1/2) (hm:m0 (l+3) t≤4*y^20) (hZ0:0<Zf (l+3) t)
  (hW1:∀ k,2*k≤(l+3)^3→0≤qq l t k∧((k:ℝ)≤y^21→qq l t k≤exp (1296*r)/(1-(60000*r+exp (-y)))*P0 (l+3) t k+2*exp (8*ferroC*y^12-y^16)) ∧
   qq l t k≤2*exp (8*ferroC*y^12-k/y^8)) (v:ℝ) :
  ‖∑ k∈range ((l+3)^3/2+1),(qq l t k:ℂ)*cxp (cI*((v*(t/((l:ℝ)+3)^2)*((∑ j∈range ((l+3)^3/2+1),(j:ℝ)*qq l t j)-(k:ℝ)):ℝ):ℂ)) -
   ∏ k,FF (mu (l+3) t k) (cI*((-(v*(t/((l:ℝ)+3)^2)):ℝ):ℂ))‖ ≤
   2*DD (r) y+(abs v)*(DD (r) y+√(DD (r) y)*(4*exp cB)+√(DD (r) y)):=by
 have hy1:1≤y:=by linarith
 have hy0:0<y:=by linarith
 have ht0:0<t:=by linarith
 have hR:(0:ℝ)<(l:ℝ)+3:=by positivity
 have hcast:(((l+3:ℕ)):ℝ)=(l:ℝ)+3:=by push_cast;ring
 have hu:t/((l:ℝ)+3)^2=1/y^8:=by rw[← e];field_simp
 have hu1:t/((l+3:ℕ):ℝ)^2≤1:=by
  rw[hcast,hu,div_le_one (pow_pos hy0 8)];exact one_le_pow₀ hy1
 have hmom:=P0_mom (l+3) ht0 hu1
 rw[hcast,hu]at hmom;obtain⟨hs,hB,hPa⟩:=hmom
 have hP:=P0_sum (l+3) ht0
 have hP0:=P0_nn (l+3) ht0
 have hmem:∀ k∈range ((l+3)^3/2+1),2*k≤(l+3)^3:=by intro k hk;have:=mem_range.mp hk;omega
 have hm00:0≤ m0 (l+3) t:=snn fun k _=>mu_nn (l+3) ht0 k
 set A:=range ((l+3)^3/2+1) with hA
 set M:=m0 (l+3) t with hM
 have hBA:∑ k∈A,P0 (l+3) t k*(1+(1/y^8*((k:ℝ)-M))^2)≤1+4*exp cB:=by
  have h1:HasSum (fun k=>P0 (l+3) t k*(1+(1/y^8*((k:ℝ)-M))^2)) (1+∑' k,P0 (l+3) t k*(1/y^8*((k:ℝ)-M))^2):=by
   refine(hP.add hs.hasSum).congr_fun fun k=>?_
   ring
  exact(sum_le_hasSum A (fun k _=>mnn (hP0 k) (by positivity)) h1).trans (by linarith)
 have hζ0:0<60000*r+exp (-y):=by positivity
 have hε:0≤exp (1296*r)/(1-(60000*r+exp (-y)))-1:=by
  rw[sub_nonneg,le_div_iff₀ (by linarith)]
  have:1≤exp (1296*r):=Real.one_le_exp (by positivity)
  linarith
 have hD:∑ k∈A,max (qq l t k-P0 (l+3) t k) 0*(1+(1/y^8*((k:ℝ)-M))^2)≤DD (r) y:=by
  refine Dsum hy1 _ _ hm00 hm A hε hP0 hBA (fun k hk h=>?_) (fun k hk=>(hW1 k (hmem k hk)).2.2)
  have:=(hW1 k (hmem k hk)).2.1 h
  rw[add_sub_cancel];exact this
 have hDp:0<DD (r) y:=by
  have h1:0<1440*y^34*exp (8*ferroC*y^12-y^13/4):=by positivity
  have h2:0≤1+4*exp cB:=by positivity
  have:=mnn hε h2
  unfold DD;linarith
 generalize DD (r) y=D at *
 have hsq:=Real.sqrt_pos.mpr hDp
 have hq1:=qsum (l:=l) hZ0
 rw[← hA]at hq1;obtain⟨b1,b2⟩:=absB A (qq l t) (P0 (l+3) t) (fun k=>1/y^8*((k:ℝ)-M)) hP0 (fun k hk=>(hW1 k (hmem k hk)).1) hq1 hP hPa hs hB hD hsq
 rw[Real.div_sqrt]at b1;rw[hu];set m:=∑ j∈A,(j:ℝ)*qq l t j with hmd
 have hmm:∑ k∈A,qq l t k*(1/y^8*((k:ℝ)-M))=1/y^8*(m-M):=by
  calc
   _=1/y^8*(∑ k∈A,(k:ℝ)*qq l t k-M*∑ k∈A,qq l t k):=by
     rw[msum,← Finset.sum_sub_distrib,msum];exact scg rfl fun k _=>by ring
   _=_:=by rw[hq1,mul_one]
 rw[hmm]at b1;let w:ℂ:=cI*((-(v*(1/y^8)):ℝ):ℂ)
 have hnw:‖cxp w‖=1:=by
  change ‖cxp (cI*((-(v*(1/y^8)):ℝ):ℂ))‖=1
  rw[mul_comm cI,Complex.norm_exp_ofReal_mul_I] 
 have hch:=P0_ch (l+3) ht0 w (fun k=>by rw[hnw,one_mul];exact xz_lt (l+3) ht0 k)
 have hee:∀ r:ℝ,w*(r:ℂ)=cI*((-(v*(1/y^8))*r:ℝ):ℂ):=fun r=>by simp only[w];push_cast;ring
 have hn1:∀ r:ℝ,‖cxp (cI*(r:ℂ))‖=1:=fun r=>by rw[mul_comm cI,Complex.norm_exp_ofReal_mul_I]
 have b3:=b2 (fun k=>cxp (w*(((k:ℝ)-M:ℝ):ℂ))) (fun k=>by rw[hee,hn1])
 rw[hch.tsum_eq]at b3;set S:=∑ k∈A,(qq l t k:ℂ)*cxp (w*(((k:ℝ)-M:ℝ):ℂ)) with hS
 have hSn:‖S‖≤1:=by
  refine(norm_sum_le _ _).trans (le_of_eq ?_)
  rw[← hq1];refine scg rfl fun k hk=>?_
  rw[norm_mul,hee,hn1,mul_one,nre,Real.norm_of_nonneg (hW1 k (hmem k hk)).1]
 have hfac:∑ k∈A,(qq l t k:ℂ)*cxp (cI*((v*(1/y^8)*(m-(k:ℝ)):ℝ):ℂ)) =
   cxp (cI*((v*(1/y^8*(m-M)):ℝ):ℂ))*S:=by
  rw[hS,msum];refine scg rfl fun k _=>?_
  rw[mul_left_comm,← Complex.exp_add,hee];congr 2;push_cast;ring
 rw[hfac];have hph:‖cxp (cI*((v*(1/y^8*(m-M)):ℝ):ℂ))-1‖≤(abs v)*(D+√D*(4*exp cB)+√D):=by
  refine(Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw[nea,abs_mul];exact mll b1 (abn v)
 set z:=cxp (cI*((v*(1/y^8*(m-M)):ℝ):ℂ))
 calc
  _=‖(z-1)*S+(S-∏ k,FF (mu (l+3) t k) w)‖:=by congr 1;ring
  _≤‖z-1‖*‖S‖+‖S-∏ k,FF (mu (l+3) t k) w‖:=(norm_add_le _ _).trans (by rw[norm_mul])
  _≤_:=by
   have:=mmm hph hSn (norm_nonneg _) ((norm_nonneg _).trans hph)
   linarith
lemma rho_pos {y R:ℝ} (hy:0<y) (hR:0<R):0<rho y R:=by
 obtain⟨N,_,h⟩:=rho_def y R
 rw[h];exact div_pos (pow_pos hy N) hR
lemma step (l:ℕ) {t y:ℝ} (hy:2≤y) (ht:2≤t) (e:t*y^8=((l:ℝ)+3)^2) (hρ:rho y ((l:ℝ)+3)≤1/1024)
  (hζ:60000*rho y ((l:ℝ)+3)+exp (-y)≤1/2) (hE:∀ p:ℕ,2*p≤(l+3)^3→2*(p:ℝ)/((l:ℝ)+3)^2≤E₀ l p) (v:ℝ) :
  ‖∑ k∈range ((l+3)^3/2+1),(qq l t k:ℂ)*cxp (cI*((v*(t/((l:ℝ)+3)^2)*((∑ j∈range ((l+3)^3/2+1),(j:ℝ)*qq l t j)-(k:ℝ)):ℝ):ℂ)) -
   ∏ k,FF (mu (l+3) t k) (cI*((-(v*(t/((l:ℝ)+3)^2)):ℝ):ℂ))‖ ≤
   2*DD (rho y ((l:ℝ)+3)) y+(abs v)*(DD (rho y ((l:ℝ)+3)) y+√(DD (rho y ((l:ℝ)+3)) y)*(4*exp cB)+√(DD (rho y ((l:ℝ)+3)) y)):=by
 have hy1:1≤y:=one_le_two.trans hy
 have ht0:0<t:=lltle two_pos ht
 have hZl:=Zlow hy ht0 e hρ
 have hr0:0<rho y ((l:ℝ)+3):=rho_pos (lltle one_pos hy1) (by positivity)
 have hz:=ZS_ge (l+3) ht0
 have hq:=fun k hk=>qbd hy1 ht e hζ (by rw[← sub_sub];exact hZl) hE k hk
 generalize rho y ((l:ℝ)+3)=r at *
 have hZ0:0<Zf (l+3) t:=lltle (mul_pos (by linarith) (mul_pos (by positivity) (by linarith))) hZl
 exact step0 l hy ht e hr0 hζ (m0_le hy1 ht0 e) hZ0 hq v
lemma main (β:ℕ→ℝ) (hβ:∀ l,0<β l) (hb:Tendsto β atTop atTop) (hu0:Tendsto (fun l:ℕ=>β l/((l:ℝ)+3)^2) atTop (𝓝 0))
  (hw:Tendsto (fun l:ℕ=>((l:ℝ)+3)*(β l/((l:ℝ)+3)^2)^((35:ℝ)/4)) atTop atTop) (v:ℝ) :
  ∃ a:ℂ,Tendsto (fun l=>∑ k∈range ((l+3)^3/2+1),(qq l (β l) k:ℂ) *
   cxp (cI*((v*(β l/((l:ℝ)+3)^2)*((∑ j∈range ((l+3)^3/2+1),(j:ℝ)*qq l (β l) j)-(k:ℝ)):ℝ):ℂ))) atTop (𝓝 a) ∧
   HasProd (fun x:Md=>if x=0 then 1 else cxp (cI*((v/En x:ℝ):ℂ))/(1+cI*((v/En x:ℝ):ℂ))) a:=by
 obtain⟨a,h1,h2⟩:=prod_lim β hβ hu0 v
 refine⟨a,?_,h2⟩
 let u:ℕ→ℝ:=fun l=>β l/((l:ℝ)+3)^2
 have hup:∀ l,0<u l:=fun l=>div_pos (hβ l) (by positivity)
 let y:ℕ→ℝ:=fun l=>(u l)^(-(1/8:ℝ))
 have hyt:Tendsto y atTop atTop:=by
  have h3:Tendsto (fun l=>(u l)⁻¹) atTop atTop:=(tendsto_nhdsWithin_iff.mpr ⟨hu0,Eventually.of_forall hup⟩).inv_tendsto_nhdsGT_zero
  refine((tendsto_rpow_atTop (by norm_num:(0:ℝ)<1/8)).comp h3).congr fun l=>?_
  simp only[y,Function.comp,rpow_neg (hup l).le,Real.inv_rpow (hup l).le]
 have hpw:∀ l (n:ℕ),(y l)^n=(u l)^(-(n/8:ℝ)):=by
  intro l n;simp only[y];rw[← rpow_natCast,← rpow_mul (hup l).le];congr 1;ring
 have he:∀ l,β l*(y l)^8=((l:ℝ)+3)^2:=by
  intro l;have h3:(y l)^8=(u l)⁻¹:=by
   rw[hpw,← Real.rpow_neg_one];norm_num
  rw[h3];simp only[u];have:=(hβ l).ne'
  field_simp
 have hr:Tendsto (fun l=>rho (y l) ((l:ℝ)+3)) atTop (𝓝 0):=by
  refine hw.inv_tendsto_atTop.congr fun l=>?_
  rw[rho_eq];rw[hpw,rpow_neg (hup l).le,Pi.inv_apply,mul_inv];change ((l:ℝ)+3)⁻¹*((u l)^((35:ℝ)/4))⁻¹=_
  have:((70:ℕ):ℝ)/8=35/4:=by norm_num
  rw[this];exact(div_eq_inv_mul _ _).symm
 have hDl:=DD_lim hr hyt
 have hsq:Tendsto (fun l=>√(DD (rho (y l) ((l:ℝ)+3)) (y l))) atTop (𝓝 0):=by
  have:=(Real.continuous_sqrt.tendsto 0).comp hDl
  rwa [Real.sqrt_zero]at this
 have hbd:Tendsto (fun l=>2*DD (rho (y l) ((l:ℝ)+3)) (y l)+(abs v)*(DD (rho (y l) ((l:ℝ)+3)) (y l) +
   √(DD (rho (y l) ((l:ℝ)+3)) (y l))*(4*exp cB)+√(DD (rho (y l) ((l:ℝ)+3)) (y l)))) atTop (𝓝 0):=by
  have:=(hDl.const_mul 2).add (((hDl.add (hsq.mul_const (4*exp cB))).add hsq).const_mul (abs v))
  simpa using this
 have hζ:Tendsto (fun l=>60000*rho (y l) ((l:ℝ)+3)+exp (-y l)) atTop (𝓝 0):=by
  have:=(hr.const_mul 60000).add (Real.tendsto_exp_neg_atTop_nhds_zero.comp hyt)
  simpa using this
 have hdiff:=squeeze_zero_norm' (by
  filter_upwards [hyt.eventually_ge_atTop 2,hb.eventually_ge_atTop 2,hr.eventually (ge_mem_nhds (by norm_num:(0:ℝ)<1/1024)),
   hζ.eventually (ge_mem_nhds (by norm_num:(0:ℝ)<1/2)),Edec]with l g1 g2 g3 g4 g5
  exact step l g1 g2 (he l) g3 g4 g5 v) hbd
 have:=hdiff.add h1
 rw[zero_add]at this;exact this.congr fun l=>sub_add_cancel _ _
end
end
end FCL

theorem Conjectures.EdgePublic.FerroCenteredLongitudinalLaw : (by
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

let fix := fun {l : ℕ} (p : ℕ) (σ : Equiv.Perm (X l)) =>
 (((Finset.univ.powersetCard p).filter (fun A : Finset (X l) => A.image σ = A)).card:ℝ)
let W := fun l t p => bg l t (fix p)-(if p = 0 then 0 else bg l t (fix (p-1)))
let pr := fun l t p => ((V l:ℝ)-2*p+1)*W l t p/Z l t

∀ β : ℕ → ℝ, (∀ l, 0 < β l) → Filter.Tendsto β Filter.atTop Filter.atTop →
 Filter.Tendsto (fun l => β l/R l^2) Filter.atTop (nhds 0) →

let u := fun l => β l/R l^2
Filter.Tendsto (fun l => R l*u l^((35:ℝ)/4)) Filter.atTop Filter.atTop →
let A := fun l => Finset.range (V l/2+1)
let p := fun l k => pr l (β l) k
let m := fun l => ∑ j ∈ A l, (j:ℝ)*p l j
∀ v : ℝ, ∃ a : ℂ,
 Filter.Tendsto (fun l => ∑ k ∈ A l, (p l k:ℂ)*
  Complex.exp (Complex.I*((v*u l*(m l-(k:ℝ)):ℝ):ℂ))) Filter.atTop (nhds a) ∧
 HasProd (fun x : Fin 3 → ℤ => if x = 0 then (1:ℂ) else
  let t : ℝ := v/(2*Real.pi^2*(∑ i, (x i:ℝ)^2))
  Complex.exp (Complex.I*t)/(1+Complex.I*t)) a)) := by
 classical
 intro X E V tip net len wt tot av R gap bg Z fix W pr β hβ hb hu u hw A p m v
 have hZ:∀ l,Z l (β l)=FDD.Zf (l+3) (β l):=by
  intro l
  have hw:∀ σ:Equiv.Perm (X l),wt 0 σ=FSM.f0 (l+3) σ:=fun σ=>FSM.f0_wt (l+3) σ _
  simp only[Z,bg,tot,FDD.Zf,FSM.totf,hw]
  rfl
 have hbg:∀ l q,bg l (β l) (fix q)=FerroSpinGap.bg l (β l) (FerroSpinGap.fix q):=by
  intro l q
  simp only[bg,tot,FerroSpinGap.bg,FerroSpinGap.tot]; congr!
 have hW:∀ l q,W l (β l) q=FerroSpinGap.W l (β l) q:=by
  intro l q
  simp only[W,FerroSpinGap.W,hbg]
 have hp:∀ l k,p l k=FCL.qq l (β l) k:=by
  intro l k
  simp only[p,pr,hZ,hW]
  rfl
 obtain ⟨a,h1,h2⟩:=FCL.main β hβ hb hu hw v
 refine ⟨a,h1.congr fun l=>?_,h2⟩
 simp only[m,hp]
 rfl

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Conjectures.Goldbach.DswBreachCut.Moment.Ramanujan
import Conjectures.Goldbach.DswBreachCut.Moment.Weak
import Conjectures.Goldbach.DswBreachCut.Moment.Diagonal
import Conjectures.Goldbach.DswBreachCut.Moment.Primitive

-- SPDX-License-Identifier: Apache-2.0
-- Source by jj0826, revision fd8f59286b. Adapted below with renamed namespaces
-- and consolidated modules for the polynomial fourth moment.
-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.ActualChildren
namespace BreachPort
section
-- ActualChildren
open Polynomial Finset DSWWeak Score5Actual Score5Shell
namespace Score5Branch
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def child (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r j i h:ℕ) (ds:Multiset ℕ) :=
    ∑x∈rows K a H,wt f b H ds x*infinityIndicator x a H j*
       Score5DSW.summed ψ (prodD x) (num4 x) r*Score5DSW.renorm (prodD x) i*
       Score5DSW.undo (prodD x) h
theorem active_type (f:K[X]→ℂ) (b:K→ℂ) (H:ℕ) (ds:Multiset ℕ) (x:Rows K)
    (hw:wt f b H ds x≠0) (k:Fin 4) : Seat6PrimitiveRow.dt (x k).1=ds := by
  by_contra h
  apply hw;unfold wt wt4;apply prod_eq_zero (mem_univ k)
  have hz:rowweight f b H ds (x k)=0:=by unfold rowweight;exact if_neg (fun hh=>h hh.2.2)
  simp [pick4,hz]
theorem bad_type (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r j i h:ℕ) (ds:Multiset ℕ)
     (hd:ds.sum≠a):child ψ f b a H r j i h ds=0 := by
  apply sum_eq_zero;intro x hx
  have ha: (x (0:Fin 4)).1∈Mi.M K a:=(mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 0)).1
  have hz:wt f b H ds x=0:=by
    by_contra hw;apply hd
    rw [← active_type f b H ds x hw 0,Seat6PrimitiveRow.dt,sum_natDegree_normalizedFactors]
    exact (Mi.miff.mp ha).2
  simp [hz]
theorem small_i (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r j i h n:ℕ) (ds:Multiset ℕ)
    (κ : ℝ) (hd : ∀ d ∈ ds, κ * (n : ℝ) < (d : ℝ)) (hi : 1 ≤ i) (hi' : (i : ℝ) ≤ κ * n) :
    child ψ f b a H r j i h ds=0 := by
  apply sum_eq_zero;intro x hx
  by_cases hw:wt f b H ds x=0
  · simp [hw]
  have hm (k:Fin 4) := Mi.miff.mp (mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 k)).1
  have hsm : Score5DSW.smooth (prodD x) i=0 := by
    unfold Score5DSW.smooth
    apply card_eq_zero.mpr;apply eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨hmA,hpA⟩:=mem_filter.mp hA
    obtain ⟨hmo,hdeg⟩:=Mi.miff.mp hmA
    obtain ⟨p,hmP,hir,hp⟩:=Polynomial.exists_monic_irreducible_factor A
      (Polynomial.not_isUnit_of_natDegree_pos A (by omega))
    have hpd:=hpA p hir hp
    obtain ⟨k,_,hpk⟩:=(hir.prime.dvd_finsetProd_iff (fun k:Fin 4=>(x k).1)).1 hpd
    have hpS : p∈Score5Weighted.supp (x k).1 := Multiset.mem_toFinset.mpr
      ((Polynomial.mem_normalizedFactors_iff (hm k).1.ne_zero).mpr ⟨hir,hmP,hpk⟩)
    have hbig:=hd _ (active_degrees f b H ds x hw k p hpS)
    have hsmall:p.natDegree ≤ i:=hdeg ▸ Polynomial.natDegree_le_of_dvd hp hmo.ne_zero
    exact (not_lt_of_ge (le_trans (by exact_mod_cast hsmall) hi')) hbig
  simp [Score5DSW.renorm,hsm]

theorem child_bound (ψ:K→ℂ) (ha:∀s t,ψ (s+t)=ψ s*ψ t) (hn:∀s,‖ψ s‖=1)
    (hne:∃s,ψ s≠1) (f:K[X]→ℂ) (b:K→ℂ) (a H B r j i h n m:ℕ) (ds:Multiset ℕ) (κ:ℝ)
    (hn0:0<n) (hB:B≤4*n) (hκ:0<κ) (hm:4≤κ*(m:ℝ)) (hi:i≤B)
    (hd:∀d∈ds,κ*(n:ℝ)<(d:ℝ)) (hf:∀p,‖f p‖≤1) (M:ℝ)
    (hK:∀F:K[X]→ℂ,(∀p,‖F p‖≤1)→DSWMain.K4 ψ F b a H ds r j≤M) :
    ‖child ψ f b a H r j i h ds‖/(Fintype.card K:ℝ)^(4*(a+H)) ≤
      ((5*(2*(m+1):ℕ):ℝ)^(4*ds.card)*M)/(Fintype.card K:ℝ)^(i+h) := by
  apply GridKernel3.weighted_coprime_grid_bound ψ f b a H j r B i h ds hi
  intro z z' hz hz'
  apply single_frequency ψ ha hn hne f b a H B r j ds z z' _ M (by positivity) hf _ hK
  intro p hp
  exact Score5Grid.uniform_prime_mark p z z' hn0 hB (hd _ hp) hκ hm hz hz'
end
end Score5Branch
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.ShellChildren
namespace BreachPort
section
-- ShellChildren
open Finset Polynomial DSWWeak Score5Actual Score5Shell Score5Branch
namespace Score5Branch
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem shell_eq (ψ:K→ℂ) (ha:∀s t,ψ (s+t)=ψ s*ψ t) (hn:∀s,‖ψ s‖=1)
    (hne:∃s,ψ s≠1) (f:K[X]→ℂ) (b:K→ℂ) (a H j L B:ℕ) (ds:Multiset ℕ)
    (hH:1≤H) (hHa:H≤a) (hL:1≤L) (hLB:L≤B) (hBL:B+L+j=3*a+H) :
    DSWSharedReal.shell DSWSharedReal.pairwise ψ f b a H ds (Icc L B) j =
     (∑i∈Icc 1 B, ∑l∈Ico (L-i) (L+i),∑h∈range (l+1),
       (child ψ f b a H (l-h) j i h ds-child ψ f b a H (l-h) (j+1) i h ds)).re /
       (Fintype.card K:ℝ)^(4*(a+H)) := by
  rw [original_coprime_inverse ψ ha hn hne f b a H j L B ds hH hHa hL hLB hBL]
  congr 2
  let S:=rows K a H
  let u:=fun (x:Rows K) (i:ℕ)=>Score5DSW.renorm (prodD x) i
  let v:=fun (x:Rows K) (h:ℕ)=>Score5DSW.undo (prodD x) h
  let z:=fun (x:Rows K) (r:ℕ)=>Score5DSW.summed ψ (prodD x) (num4 x) r
  let I:=fun (x:Rows K) (j:ℕ)=>infinityIndicator x a H j
  let W:=wt f b H ds
  let T:=fun x i l h=>W x*(I x j-I x (j+1))*u x i*v x h*z x (l-h)
  calc
   _ = ∑x∈S,∑i∈Icc 1 B,∑l∈Ico (L-i) (L+i),∑h∈range (l+1),T x i l h := by
     apply sum_congr rfl;intro x _
     simp only [mul_sum]
     apply sum_congr rfl;intro i _
     apply sum_congr rfl;intro l _
     apply sum_congr rfl;intro h _
     dsimp [T,u,v,z,W,I];ring
   _ = ∑i∈Icc 1 B,∑l∈Ico (L-i) (L+i),∑h∈range (l+1),∑x∈S,T x i l h := by
     rw [sum_comm];apply sum_congr rfl;intro i _
     rw [sum_comm];apply sum_congr rfl;intro l _
     rw [sum_comm]
   _ = _ := by
     apply sum_congr rfl;intro i _
     apply sum_congr rfl;intro l _
     apply sum_congr rfl;intro h _
     unfold child
     rw [←sum_sub_distrib]
     apply sum_congr rfl;intro x _
     dsimp [T,u,v,z,W,I];ring

theorem finite_bound (ψ:K→ℂ) (ha:∀s t,ψ (s+t)=ψ s*ψ t) (hn:∀s,‖ψ s‖=1)
    (hne:∃s,ψ s≠1) (f:K[X]→ℂ) (b:K→ℂ) (a H j L B n:ℕ) (ds:Multiset ℕ)
    (hH:1≤H) (hHa:H≤a) (hL:1≤L) (hLB:L≤B) (hBL:B+L+j=3*a+H) (han:a≤n)
    (scale cost:ℝ) (hs:0≤scale) (hc:0≤cost)
    (bound:∀i∈Icc 1 B,∀l∈Ico (L-i) (L+i),∀h∈range (l+1),∀e≤1,
        scale*(‖child ψ f b a H (l-h) (j+e) i h ds‖/(Fintype.card K:ℝ)^(4*(a+H)))≤cost) :
    scale * DSWSharedReal.shell DSWSharedReal.pairwise ψ f b a H ds (Icc L B) j ≤
          2*(4*(n:ℝ)+1)^3 *cost := by
  let A:=Icc 1 B
  let E:=fun i=>Ico (L-i) (L+i)
  let V:=fun l=>range (l+1)
  let F:=fun i l h j=>child ψ f b a H (l-h) j i h ds
  let Q:ℝ:=(Fintype.card K:ℝ)^(4*(a+H))
  have hQ:0<Q:=pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hB : B ≤ 4*n :=by omega
  let c:ℝ:=4*n+1
  have cpos:0≤c:=by dsimp[c];positivity
  have h1:(A.card:ℝ)≤c :=by
    dsimp [A,c];rw [Nat.card_Icc];exact_mod_cast (show B+1-1≤4*n+1 by omega)
  have h2 (i) (hi:i∈A):((E i).card:ℝ)≤c :=by
    have hi':i≤B:=(mem_Icc.mp hi).2
    dsimp [E,c];rw [Nat.card_Ico];exact_mod_cast (show L+i-(L-i)≤4*n+1 by omega)
  have h3 (i) (hi:i∈A) (l) (hl:l∈E i):((V l).card:ℝ)≤c :=by
    have hi':i≤B:=(mem_Icc.mp hi).2
    have hl':l<L+i:=(mem_Ico.mp hl).2
    dsimp [V,c];rw [card_range];exact_mod_cast (show l+1≤4*n+1 by omega)
  have H0 (i) (hi:i∈A) (l) (hl:l∈E i) (h) (hh:h∈V l):
      scale*((F i l h j-F i l h (j+1)).re/Q) ≤ 2*cost := by
    have a0:=bound i hi l hl h hh 0 (by decide)
    have a1:=bound i hi l hl h hh 1 (by decide)
    change scale*(‖F i l h j‖/Q)≤cost at a0
    change scale*(‖F i l h (j+1)‖/Q)≤cost at a1
    have h0:= (Complex.re_le_norm _).trans (norm_sub_le (F i l h j) (F i l h (j+1)))
    have hh0:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h0 hQ.le) hs
    rw [add_div,mul_add] at hh0;linarith
  rw [shell_eq ψ ha hn hne f b a H j L B ds hH hHa hL hLB hBL]
  change scale*((∑i∈A,∑l∈E i,∑h∈V l,(F i l h j-F i l h (j+1))).re/Q)≤_
  simp only [Complex.re_sum,sum_div,mul_sum]
  calc
    _ ≤ ∑i∈A,∑l∈E i,∑h∈V l,(2*cost) := by
      apply sum_le_sum;intro i hi;apply sum_le_sum;intro l hl;apply sum_le_sum;intro h hh
      exact H0 i hi l hl h hh
    _ ≤ ∑i∈A,∑l∈E i,c*(2*cost) := by
      apply sum_le_sum;intro i hi;apply sum_le_sum;intro l hl
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (h3 i hi l hl) (by positivity)
    _ ≤ ∑i∈A,c*(c*(2*cost)) := by
      apply sum_le_sum;intro i hi
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (h2 i hi) (by positivity)
    _ ≤ c*(c*(c*(2*cost))) := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by dsimp [c];ring
end
end Score5Branch
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.TotalCoprimeRows
namespace BreachPort
section
-- TotalCoprimeRows
open Finset Polynomial DSWWeak Score5Actual Score5Shell Score5Branch DSWStrong
namespace Score5Final
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]


theorem coprime_explicit (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
   (hne:∃x,ψ x≠1) (κ η δ:ℝ) (hκ:0<κ) (hη:0<η) (hη':η<1) (hδ:0<δ)
   (m:ℕ) (hm:4≤κ*(m:ℝ)) :
   ∃ N:ℕ,∀n≥N,∀D:Datum K κ n,
    let t:=tauN D.a D.H D.r D.j
    let q:ℝ:=Fintype.card K
    D.j<t→∀j,D.j≤j→j<t→
     q^((1-η)*(t:ℝ))*DSWSharedReal.shell DSWSharedReal.pairwise ψ D.f D.b D.a D.H D.ds (win D.a D.H t j) j ≤
      if D.ds.sum=D.a then (2*(4*(n:ℝ)+1)^3*((5*(2*(m+1):ℕ):ℝ)^(4*D.ds.card)))*
       (q^(δ*(n:ℝ))+q^(-η*κ*(n:ℝ))*Mstar ψ κ η n) else 0 := by
  obtain ⟨N1,hN⟩:=child_budget ψ ha hn hne hκ hη hη' hδ
  obtain ⟨N2,hN'⟩:=values_bdd ψ ha hn hne κ η hκ hη hη'
  refine ⟨max N1 N2+1,?_⟩
  intro n hnN D t q hJ j hj hj'
  let L:=D.a-D.H+t-j
  let B:=2*(D.a+D.H)-t
  let sc:=q^((1-η)*(t:ℝ))
  let Y:=q^(δ*(n:ℝ))+q^(-η*κ*(n:ℝ))*Mstar ψ κ η n
  let C:=((5*(2*(m+1):ℕ):ℝ)^(4*D.ds.card))
  have C0:0≤C:=by dsimp [C];positivity
  have q0:0<q:=Nat.cast_pos.mpr Fintype.card_pos
  have sc0:0<sc:=Real.rpow_pos_of_pos q0 _
  have hr := D.hr'
  have hHa := D.hHa
  have han := D.han
  have hM:=one_le_M (hN' n (by omega))
  have hy:0≤Y:=by dsimp [Y];exact add_nonneg (Real.rpow_nonneg q0.le _) (mul_nonneg (Real.rpow_nonneg q0.le _) (zero_le_one.trans hM))
  have ht4 : t≤4*D.H := min_le_left _ _
  have htr : t≤2*(D.a+D.H)-D.r := (min_le_right ..).trans (min_le_left ..)
  have htj : t≤D.r+D.H+D.j-D.a := (min_le_right ..).trans (min_le_right ..)
  have hL:1≤L:=by dsimp[L];omega
  have hLB:L≤B:=by dsimp[L,B];omega
  have hrel:B+L+j=3*D.a+D.H:=by dsimp[L,B];omega
  have hB:B≤4*n:=by dsimp[B];omega
  change sc*DSWSharedReal.shell _ ψ D.f D.b D.a D.H D.ds (Icc L B) j≤_
  split_ifs with hs
  · calc
     _ ≤ 2*(4*(n:ℝ)+1)^3*(C*Y) := by
       apply finite_bound ψ ha hn hne D.f D.b D.a D.H j L B n D.ds D.hH D.hHa hL hLB hrel D.han sc (C*Y) sc0.le (mul_nonneg C0 hy)
       intro i hi l hl h hh e he
       by_cases hi0:(i:ℝ)≤κ*n
       · rw [small_i ψ D.f D.b D.a D.H (l-h) (j+e) i h n D.ds κ D.hd (mem_Icc.mp hi).1 hi0]
         simpa using mul_nonneg C0 hy
       · let P:ℝ:=q^(i+h)
         have p0:0<P:=pow_pos q0 _
         have Hk (F:K[X]→ℂ) (hF:∀p,‖F p‖≤1) :
             DSWMain.K4 ψ F D.b D.a D.H D.ds (l-h) (j+e) ≤ Y*P/sc := by
           apply (le_div_iff₀ sc0).mpr
           have Hk':sc*(DSWMain.K4 ψ F D.b D.a D.H D.ds (l-h) (j+e)/P)≤Y :=
             hN n (by omega) D j i h l e hj hj' (le_of_not_ge hi0) hl (by simpa using mem_range.mp hh) F hF
           rw [←mul_div_assoc] at Hk'
           simpa [mul_comm] using (div_le_iff₀ p0).mp Hk'
         have hz:=child_bound ψ ha hn hne D.f D.b D.a D.H B (l-h) (j+e) i h n m D.ds κ (by omega) hB hκ hm (mem_Icc.mp hi).2 D.hd D.hf _ Hk
         apply (mul_le_mul_of_nonneg_left hz sc0.le).trans
         change sc*(C*(Y*P/sc)/P) ≤ C*Y
         exact le_of_eq (by field_simp <;> ring)
     _ = _ := by dsimp [C,Y];ring
  · have hz:=finite_bound ψ ha hn hne D.f D.b D.a D.H j L B n D.ds D.hH D.hHa hL hLB hrel D.han sc 0 sc0.le le_rfl (by
      intro i hi l hl h hh e he
      rw [bad_type ψ D.f D.b D.a D.H (l-h) (j+e) i h D.ds hs];simp)
    simpa using hz
end
end Score5Final
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.CoprimeDone
namespace BreachPort
section
-- CoprimeDone
open Finset Polynomial DSWWeak Score5Actual Score5Shell Score5Branch DSWStrong
namespace Score5Final
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]


theorem coprime (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
   (hne:∃x,ψ x≠1) (κ:ℝ) (hκ:0<κ) : ShellBound DSWSharedReal.pairwise ψ κ := by
  intro η hη hη' δ hδ
  let q:ℝ:=Fintype.card K
  have hq:1<q:=by dsimp [q];exact_mod_cast Fintype.one_lt_card (α:=K)
  have q0 : 0<q:=zero_lt_one.trans hq
  obtain ⟨m,hm⟩:=exists_nat_ge (4/κ)
  have hm':4≤κ*(m:ℝ):=by simpa [mul_comm] using (div_le_iff₀ hκ).mp hm
  obtain ⟨N,hN⟩:=coprime_explicit ψ ha hn hne κ η (δ/2) hκ hη hη' (by positivity) m hm'
  obtain ⟨N',hN'⟩:=coprime_cost hq hκ (by positivity:0<δ/2) m hm'
  obtain ⟨N2,hN2⟩:=values_bdd ψ ha hn hne κ η hκ hη hη'
  refine ⟨max N (max N' N2),?_⟩
  intro n hnn D t hJ j hj hj'
  have h:=hN n (by omega) D hJ j hj hj'
  let M:=Mstar ψ κ η n
  have hM:0≤M:=zero_le_one.trans (one_le_M (hN2 n (by omega)))
  have E0 : (0:ℝ)≤q^(-η*κ*(n:ℝ)):=Real.rpow_nonneg q0.le _
  have half0:(0:ℝ)≤q^((δ/2)*(n:ℝ)):=Real.rpow_nonneg q0.le _
  have hh:(0:ℝ)≤q^(δ*(n:ℝ)):=Real.rpow_nonneg q0.le _
  have hterm:(0:ℝ)≤q^((δ/2)*(n:ℝ))+q^(-η*κ*(n:ℝ))*M:=by positivity
  change _ ≤ q^(δ*(n:ℝ))*(1+Real.sqrt M+q^(-(η*κ/2)*(n:ℝ))*M)
  apply h.trans
  by_cases hs:D.ds.sum=D.a
  · rw [if_pos hs]
    apply (mul_le_mul_of_nonneg_right (hN' n (by omega) D.ds (hs ▸ D.han) D.hd) hterm).trans
    change q^((δ/2)*(n:ℝ))*(q^((δ/2)*(n:ℝ))+q^(-η*κ*(n:ℝ))*M) ≤ _
    have hh2:q^((δ/2)*(n:ℝ))*q^((δ/2)*(n:ℝ))=q^(δ*(n:ℝ)):=by rw [←Real.rpow_add q0];congr 1;ring
    have hc:q^((δ/2)*(n:ℝ))*q^(-η*κ*(n:ℝ)) ≤ q^(δ*(n:ℝ))*q^(-(η*κ/2)*(n:ℝ)):=by
      rw [←Real.rpow_add q0,←Real.rpow_add q0]
      apply Real.rpow_le_rpow_of_exponent_le hq.le
      have :=mul_nonneg (mul_nonneg hη.le hκ.le) (Nat.cast_nonneg (α:=ℝ) n)
      have :=mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) n)
      linarith
    rw [mul_add,hh2,←mul_assoc]
    have hmul:=mul_le_mul_of_nonneg_right hc hM
    nlinarith only [hmul,mul_nonneg hh (Real.sqrt_nonneg M)]
  · rw [if_neg hs]
    positivity
end
end Score5Final
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.CoprimeCertified
namespace BreachPort
section
-- CoprimeCertified
open DSWStrong
namespace Score5Final


theorem coprime_all : AllShell false := by
  intro K field finite dec ψ hadd hnorm hne hodd κ hκ hκ'
  exact coprime ψ hadd hnorm hne κ hκ
theorem original_of_shared (shared:AllShell true) : Seat6DSW.ExactOriginal :=
  frozen_from_two_shell_bounds shared coprime_all
end Score5Final
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.Seat6MarkedDivisors
namespace BreachPort
section
-- Seat6MarkedDivisors
open Finset Polynomial UniqueFactorizationMonoid
noncomputable section
namespace Seat6MarkedDivisors
open scoped Classical
variable {K : Type} [Field K] [DecidableEq K]
def chosen (S : Finset K[X]) := ∏ P∈S, P
lemma monic_chosen (A : K[X]) (ha : A≠0) (S : Finset K[X]) (hS : S⊆(normalizedFactors A).toFinset) :
    (chosen S).Monic :=
  monic_prod_of_monic S _ fun P hP => ((Polynomial.mem_normalizedFactors_iff ha).mp
    (Multiset.mem_toFinset.mp (hS hP))).2.1
lemma recovered (A : K[X]) (S : Finset K[X]) (hS : S⊆(normalizedFactors A).toFinset) :
    normalizedFactors (chosen S) = S.val := by
  classical
  have hh {P} (hP : P ∈ S.val) : P ∈ normalizedFactors A := Multiset.mem_toFinset.mp (hS hP)
  rw [show chosen S = S.val.prod from (Finset.prod_val S).symm, normalizedFactors_prod_eq S.val
      (fun P hp => irreducible_of_normalized_factor P (hh hp))]
  conv_rhs => rw [← Multiset.map_id S.val]
  exact Multiset.map_congr rfl (fun P hp => normalize_normalized_factor P (hh hp))
lemma chosen_injective (A : K[X]) {S T : Finset K[X]} (hS : S⊆(normalizedFactors A).toFinset)
    (hT : T⊆(normalizedFactors A).toFinset) (h : chosen S=chosen T) : S=T :=
  Finset.val_inj.mp ((recovered _ _ hS).symm.trans ((congrArg normalizedFactors h).trans (recovered _ _ hT)))
theorem chosen_dvd_iff (A t : K[X]) (S : Finset K[X]) (hS : S⊆(normalizedFactors A).toFinset) :
    chosen S ∣ t ↔ ∀ P∈S, P∣t := by
  classical
  constructor
  · intro h P hp;exact (Finset.dvd_prod_of_mem (fun P : K[X] => P) hp).trans h
  · intro hall
    refine Finset.prod_dvd_of_coprime ?_ hall
    intro P hP Q hQ hne
    have hP' := Multiset.mem_toFinset.mp (hS hP)
    have hQ' := Multiset.mem_toFinset.mp (hS hQ)
    apply ((irreducible_of_normalized_factor P hP').isCoprime_or_dvd Q).resolve_right
    exact fun h => hne (normalizedFactors_eq_of_dvd A P hP' Q hQ' h)

variable [Fintype K]
theorem window_reindex {β : Type*} [AddCommMonoid β] (V : K[X]) (hV : V≠0) (H : ℕ) (F : K[X] → β) :
    ∑ s ∈ (Mi.V K (H-V.natDegree)).erase 0, F (V*s) =
      ∑ t ∈ ((Mi.V K H).erase 0).filter (fun t => V∣t), F t := by
  classical
  apply Finset.sum_bij (fun s _=>V*s)
  · intro s hs
    obtain ⟨hne,hlow⟩ := mem_erase.mp hs
    have hd := (natDegree_lt_iff_degree_lt hne).mpr (Mi.memV.mp hlow)
    have hn := mul_ne_zero hV hne
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hn,Mi.memV.mpr ((natDegree_lt_iff_degree_lt hn).mp ?_)⟩,
      ⟨s,rfl⟩⟩
    rw [natDegree_mul hV hne];omega
  · intro s _ s' _ h;exact mul_left_cancel₀ hV h
  · intro t ht
    obtain ⟨ht, s, rfl⟩ := mem_filter.mp ht
    obtain ⟨hne,hlow⟩ := mem_erase.mp ht
    have hs : s≠0 := by intro he;apply hne;rw [he,mul_zero]
    have hd := (natDegree_lt_iff_degree_lt hne).mpr (Mi.memV.mp hlow)
    rw [natDegree_mul hV hs] at hd
    exact ⟨s,mem_erase.mpr ⟨hs,Mi.memV.mpr ((natDegree_lt_iff_degree_lt hs).mp (by omega))⟩,rfl⟩
  · intros;rfl
theorem window_empty (V : K[X]) (hV : V≠0) (H : ℕ) (hd : H ≤ V.natDegree) :
    ((Mi.V K H).erase 0).filter (fun t => V∣t) = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht,s,rfl⟩ := mem_filter.mp ht
  obtain ⟨hne,hlow⟩ := mem_erase.mp ht
  have hs : s≠0 := by intro he;apply hne;rw [he,mul_zero]
  have h := (natDegree_lt_iff_degree_lt hne).mpr (Mi.memV.mp hlow)
  rw [natDegree_mul hV hs] at h;omega
end Seat6MarkedDivisors
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedCounts6
namespace BreachPort
section
-- LongMarkedCounts6
open Polynomial Finset
open scoped Classical
namespace Seat6Long
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem monic_multiples (P:K[X]) (hp:P.Monic) (v d:ℕ) (hd:P.natDegree=d) (hdv:d≤v) :
    ((Mi.M K v).filter (fun V=>P∣V)).card = Fintype.card K^(v-d) := by
  classical
  rw [←Mi.cardM K (v-d)]
  symm
  apply card_bij (fun u _ => P*u)
  · intro u hu;obtain ⟨hm,hdeg⟩ := Mi.miff.mp hu
    refine mem_filter.mpr ⟨Mi.miff.mpr ⟨hp.mul hm,?_⟩,⟨u,rfl⟩⟩
    rw [natDegree_mul hp.ne_zero hm.ne_zero,hd,hdeg];omega
  · intro i _ j _ h;exact mul_left_cancel₀ hp.ne_zero h
  · intro V hV;obtain ⟨hv,u,rfl⟩:=mem_filter.mp hV
    obtain ⟨hm,hdeg⟩:=Mi.miff.mp hv
    have hmu:=hp.of_mul_monic_left hm
    refine ⟨u,Mi.miff.mpr ⟨hmu,?_⟩,rfl⟩
    rw [natDegree_mul hp.ne_zero hmu.ne_zero,hd] at hdeg;omega
lemma long_budgets (H a v d:ℕ) (hv:v<H) (hHa:H≤a) (hd:a-H<d) :
    (v+(H-v)+(a-v+1-(H-v))=a+1 ∧ v+(a-v)=a) ∧
    (d≤v → v-d+(H-v)+(a-v+1-(H-v))≤H ∧ v-d+(a-v)≤H) ∧
    (v+d≤a → v+(H-v)+(a-v-d+1-(H-v))=H ∧ v+(a-v-d)≤H) := by omega
end Seat6Long
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.MarkedDenCount4
namespace BreachPort
section
-- MarkedDenCount4
open Polynomial Finset
namespace Score4DSW
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem window_residue_ne (M W U : K[X]) (hw : W≠0) (hm : W.natDegree<M.natDegree) : W+M*U≠0 := by
  intro h
  by_cases hz : U=0
  · exact hw (by simpa [hz] using h)
  have hn : M≠0 := by rintro rfl; simp at hm
  have he : W=-(M*U) := eq_neg_of_add_eq_zero_left h
  have hg := congrArg natDegree he
  rw [natDegree_neg,natDegree_mul hn hz] at hg; omega



theorem marked_count (M W U : K[X]) (T As : Finset K[X]) (c k L : ℕ) (hk : 0<k)
    (hw : W≠0) (hm : W.natDegree<M.natDegree)
    (hd : ∀ S ∈ T, (W+M*(S-U)).natDegree ≤ L)
    (hs : ∀ C ∈ As, C ∈ Mi.M K c ∧ ∃ S∈T,C ∣ W+M*(S-U)) :
    As.card ≤ T.card*((L+1)^((Fintype.card K)^k)*2^(L/k)) := by
  classical
  let A := fun S : K[X] => (Mi.M K c).filter fun C => C ∣ W+M*(S-U)
  have hsub : As ⊆ T.biUnion A := by
    intro C hc; obtain ⟨hC,S,hS,hdiv⟩ := hs C hc
    exact mem_biUnion.mpr ⟨S,hS,mem_filter.mpr ⟨hC,hdiv⟩⟩
  calc As.card ≤ (T.biUnion A).card := card_le_card hsub
       _ ≤ ∑ S ∈ T, (A S).card := card_biUnion_le
       _ ≤ ∑ _S ∈ T, ((L+1)^((Fintype.card K)^k)*2^(L/k)) := by
         apply sum_le_sum
         intro S hS
         have v := DSWWeak.monic_divisor_count (W+M*(S-U)) (window_residue_ne M W (S-U) hw hm) c k hk
         exact v.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ (hd S hS)) _)
           (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (hd S hS))))
       _ = _ := by simp
end
end Score4DSW
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.CompleteSharedCount4
namespace BreachPort
section
-- CompleteSharedCount4
open Polynomial Finset
namespace Score4DSW
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem bounded_remainders_of_sum_ne (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hnt : ∃ x, ψ x ≠ 1)
    (M C P W U R L y b : K[X]) (h : ℕ) (hM : M.Monic) (hC : C.Monic) (hP : P.Monic)
    (hw : W.natDegree<M.natDegree) (hr : R=0 ∨ R.natDegree<P.natDegree)
    (hp : 0<h) (hb : b.natDegree=0) (hy : C*y=W+M*L) :
    let D := X^h*(M*C*P)
    let F := X^h*(C*y*P+M*(P*U+R))+b*(M*C*P)
    (∑ t ∈ Mi.V K h, Mi.E ψ D (t*F)) ≠ 0 → ∃ S : K[X], (S=0 ∨ h+S.natDegree≤C.natDegree) ∧ C∣W+M*(S-U) := by
  intro D F hs
  have hg : D.natDegree = h + M.natDegree + C.natDegree + P.natDegree := by
    dsimp [D]; rw [natDegree_X_pow_mul h (mul_ne_zero (mul_ne_zero hM.ne_zero hC.ne_zero) hP.ne_zero),natDegree_mul (mul_ne_zero hM.ne_zero hC.ne_zero) hP.ne_zero,natDegree_mul hM.ne_zero hC.ne_zero]; omega
  have hd : 0 < D.natDegree := by omega
  have hD : D.Monic := (monic_X_pow h).mul ((hM.mul hC).mul hP)
  have cut := support_of_sum_ne ψ ha hn hnt D F h hD (by omega) (by omega) hs
  have hh : (F % D).natDegree < M.natDegree+C.natDegree+P.natDegree := by
    rcases cut with hz|hu
    · rw [hz,natDegree_zero]; omega
    · omega
  have hrem : X^h*(W*P+M*R+(M*P)*(L+U-(F/D)*C))+b*(M*C*P)=F % D := by
    set k := F/D
    calc _ = F-D*k := by dsimp only [F,D]; rw [hy]; ring
         _ = _ := by have hz : D*k+F % D=F := EuclideanDomain.div_add_mod F D; linear_combination -hz
  exact ⟨_,residue_support M C P W U R L (F/D) y b hM.ne_zero hP.ne_zero hw hr hb hy (by rwa [hrem])⟩
theorem bounded_remainders_three_phases (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hnt : ∃ x, ψ x ≠ 1)
    (M C P W U R L y b : K[X]) (h : ℕ) (hM : M.Monic) (hC : C.Monic) (hP : P.Monic)
    (hw : W.natDegree<M.natDegree) (hr : R=0 ∨ R.natDegree<P.natDegree)
    (hp : 0<h) (hb : b.natDegree=0) (hy : C*y=W+M*L)
    (nonzero : (∑ t ∈ Mi.V K h, Mi.E ψ M (y*t)*Mi.E ψ (C*P) ((P*U+R)*t)*Mi.E ψ (X^h) (b*t)) ≠ 0) :
    ∃ S : K[X], (S=0 ∨ h+S.natDegree≤C.natDegree) ∧ C∣W+M*(S-U) := by
  apply bounded_remainders_of_sum_ne ψ ha hn hnt M C P W U R L y b h hM hC hP hw hr hp hb hy
  convert nonzero using 2
  rename_i t ht
  rw [combine3 ψ ha M (C*P) (X^h) (y*t) ((P*U+R)*t) (b*t) hM (hC.mul hP) (monic_X_pow h)]
  congr 1 <;> ring


theorem complete_count (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hnt : ∃x,ψ x≠1) (M P W U R b : K[X]) (h c k L : ℕ)
    (hM : M.Monic) (hP : P.Monic) (hw : W.natDegree<M.natDegree) (hw0 : W≠0)
    (hr : R=0 ∨ R.natDegree<P.natDegree) (hp : 0<h) (hk : 0<k) (hb : b.natDegree=0)
    (As : Finset K[X]) (hm : ∀ C ∈ As, C ∈ Mi.M K c)
    (hs : ∀ C ∈ As, ∃ y l : K[X], C*y=W+M*l ∧
       (∑ t ∈ Mi.V K h, Mi.E ψ M (y*t)*Mi.E ψ (C*P) ((P*U+R)*t)*Mi.E ψ (X^h) (b*t)) ≠ 0)
    (hL : ∀ S∈Mi.V K (c+1-h), (W+M*(S-U)).natDegree ≤ L) :
    As.card ≤ (Fintype.card K)^(c+1-h)*((L+1)^((Fintype.card K)^k)*2^(L/k)) := by
  rw [← Mi.cardV K (c+1-h)]
  apply marked_count M W U _ As c k L hk hw0 hw hL
  intro C hmem
  obtain ⟨hC, hd⟩ := Mi.miff.mp (hm C hmem)
  obtain ⟨y,l,hy,ht⟩ := hs C hmem
  obtain ⟨S, hS, hv⟩ := bounded_remainders_three_phases ψ ha hn hnt M C P W U R l y b h hM hC hP hw hr hp hb hy ht
  refine ⟨hm C hmem, S, Mi.memV.mpr ?_, hv⟩
  rcases hS with rfl|hdeg
  · simp
  · exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (show S.natDegree<c+1-h by omega))
end
end Score4DSW
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.GenuineCount4
namespace BreachPort
section
-- GenuineCount4
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Score4DSW
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]


theorem marked_residue (M P V C w z i : K[X]) (hP : M ∣ P*i-1)
    (hA : M ∣ (V*(C*P))*z-1) :
    ∃ l : K[X], C*(w*V*z)=(w*i) % M+M*l := by
  obtain ⟨p,hp⟩ := hP
  obtain ⟨a,ha⟩ := hA
  obtain ⟨k,hk⟩ := Seat6ReducedResidue.remainder_diff (w*i) M
  refine ⟨k+w*(a*i-p*(C*V*z)),?_⟩
  linear_combination hk+w*i*ha-w*(C*V*z)*hp

theorem marked_residue_ne (M P w i : K[X]) (hP : M∣P*i-1) (hw₀:w≠0)
    (hd:w.natDegree<M.natDegree) : (w*i) % M≠0 := by
  intro hz
  obtain ⟨p,hp⟩:=hP
  obtain ⟨k,hk⟩:=Seat6ReducedResidue.remainder_diff (w*i) M
  have ht : M∣w := ⟨P*k-w*p,by rw [hz,sub_zero] at hk;linear_combination P*hk-w*hp⟩
  exact (not_le_of_gt hd) (natDegree_le_of_dvd ht hw₀)

def genuineComplete (ψ:K→ℂ) (M P V C Q b w:K[X]) (r h:ℕ) : ℂ :=
  ∑ t∈Mi.V K h, (Mi.E ψ (X^h) (b*t)*Mi.E ψ (V*(C*P)) (Q*(V*t)))*
    ∑ z∈(Mi.V K r).filter (fun z=>M∣(V*(C*P))*z-1),Mi.E ψ M (w*(V*t)*z)





theorem genuine_complete_count (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y)
    (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1) (M P V Q b w i:K[X]) (r h c k L:ℕ)
    (hM:M.Monic) (hP:P.Monic) (hV:V.Monic) (hPi:M∣P*i-1)
    (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hp:0<h) (hk:0<k) (hb:b.natDegree=0)
    (As:Finset K[X]) (hc:∀ C∈As,C∈Mi.M K c)
    (hs:∀ C∈As, genuineComplete ψ M P V C Q b w r h ≠ 0)
    (hL:∀ S∈Mi.V K (c+1-h),(((w*i) % M)+M*(S-Q/P)).natDegree ≤ L) :
    As.card ≤ (Fintype.card K)^(c+1-h)*((L+1)^((Fintype.card K)^k)*2^(L/k)) := by
  have hwR := marked_residue_ne M P w i hPi hw0 hw
  have hmR : ((w*i) % M).natDegree<M.natDegree := by
    apply (natDegree_lt_iff_degree_lt hwR).mpr
    exact (degree_mod_lt _ hM.ne_zero).trans_eq (degree_eq_natDegree hM.ne_zero)
  have hr : Q % P=0 ∨ (Q % P).natDegree<P.natDegree := by
    by_cases hz : Q % P=0
    · exact Or.inl hz
    · exact Or.inr ((natDegree_lt_iff_degree_lt hz).mpr
         ((degree_mod_lt _ hP.ne_zero).trans_eq (degree_eq_natDegree hP.ne_zero)))
  apply complete_count ψ ha hn hnt M P ((w*i) % M) (Q/P) (Q % P) b h c k L hM hP hmR hwR hr hp hk hb As hc _ hL
  intro C hC
  have hCm := (Mi.miff.mp (hc C hC)).1
  classical
  by_contra! hf
  apply hs C hC
  unfold genuineComplete
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨l,hl⟩ := marked_residue M P V C w z i hPi (mem_filter.mp hz).2
  have hz0 := hf (w*V*z) l hl
  convert hz0 using 2
  rename_i t ht
  have hden : Mi.E ψ (V*(C*P)) (Q*(V*t))=Mi.E ψ (C*P) (Q*t) := by
    rw [show Q*(V*t)=V*(Q*t) by ring]
    exact Mi.liftE ψ V (C*P) _ hV (hCm.mul hP)
  rw [hden, EuclideanDomain.div_add_mod]
  rw [show w*(V*t)*z=(w*V*z)*t by ring]
  ring
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.GenuineMass4
namespace BreachPort
section
-- GenuineMass4
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Score4DSW
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem genuine_complete_abs (ψ:K→ℂ) (hn:∀x,‖ψ x‖=1) (M P V C Q b w:K[X])
    (r h:ℕ) (hM:M.Monic) (hr:M.natDegree=r) :
    ‖genuineComplete ψ M P V C Q b w r h‖ ≤ (Fintype.card K:ℝ)^h := by
  unfold genuineComplete
  calc _ ≤ ∑ t∈Mi.V K h, ‖(Mi.E ψ (X^h) (b*t)*Mi.E ψ (V*(C*P)) (Q*(V*t))) *
            ∑ z∈(Mi.V K r).filter (fun z=>M∣(V*(C*P))*z-1),Mi.E ψ M (w*(V*t)*z)‖ := norm_sum_le _ _
       _ ≤ ∑ _t∈Mi.V K h,(1:ℝ) := by
           apply sum_le_sum; intro t _
           rw [DSWWeak.inverse_selection (V*(C*P)) M r hM hr]
           split_ifs <;> simp only [Mi.E, norm_mul, hn, one_mul, mul_zero, norm_zero, zero_le_one, le_refl]
       _ = _ := by simp [Mi.cardV]




theorem genuine_mass (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y)
    (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1) (M P V Q b w i:K[X]) (r h c k:ℕ)
    (hM:M.Monic) (hr:M.natDegree=r) (hP:P.Monic) (hV:V.Monic) (hPi:M∣P*i-1)
    (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hp:0<h) (hk:0<k) (hb:b.natDegree=0)
    (weight:K[X]→ℂ) (hwt:∀ A∈Mi.M K c, ‖weight A‖≤1) :
    let L := r + max (c+1-h) (Q/P).natDegree
    ∑ C∈Mi.M K c, ‖weight C*genuineComplete ψ M P V C Q b w r h‖ ≤
      (Fintype.card K:ℝ)^h * ((Fintype.card K)^(c+1-h)*((L+1)^((Fintype.card K)^k)*2^(L/k)):ℕ) := by
  intro L
  let g := fun C:K[X]=>genuineComplete ψ M P V C Q b w r h
  let A := (Mi.M K c).filter (fun C=>g C≠0)
  have hA : ∀ C∈A,C∈Mi.M K c := fun _ hh=>(mem_filter.mp hh).1
  have hsmall : ((w*i) % M).natDegree<r := by
    rw [←hr]; apply (natDegree_lt_iff_degree_lt (marked_residue_ne M P w i hPi hw0 hw)).mpr
    exact (degree_mod_lt _ hM.ne_zero).trans_eq (degree_eq_natDegree hM.ne_zero)
  have hi : A.card ≤ (Fintype.card K)^(c+1-h)*((L+1)^((Fintype.card K)^k)*2^(L/k)) := by
    apply genuine_complete_count ψ ha hn hnt M P V Q b w i r h c k L hM hP hV hPi hw0 hw hp hk hb A hA (fun _ hh=>(mem_filter.mp hh).2)
    intro S hS
    have hd : S.natDegree≤c+1-h := by
      by_cases h0 : S=0
      · simp [h0]
      · exact ((natDegree_lt_iff_degree_lt h0).mpr (Mi.memV.mp hS)).le
    have hs : (S-Q/P).natDegree≤ max (c+1-h) (Q/P).natDegree :=
      (natDegree_sub_le _ _).trans (max_le_max_right _ hd)
    have hprod : (M*(S-Q/P)).natDegree≤L :=
      natDegree_mul_le.trans (by dsimp [L]; rw [hr]; omega)
    apply (natDegree_add_le _ _).trans
    exact max_le (by dsimp [L];omega) hprod
  calc
    _ = ∑ C∈A, ‖weight C*g C‖ := by
        symm;apply sum_subset (filter_subset ..);intro C hC hnC
        have hz : g C=0 := by
          by_contra hh; exact hnC (mem_filter.mpr ⟨hC,hh⟩)
        simp [hz]
    _ ≤ ∑ _C∈A,(Fintype.card K:ℝ)^h := by
        apply sum_le_sum;intro C hC
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hwt C (hA C hC)) (norm_nonneg _)).trans
          (by rw [one_mul]; exact genuine_complete_abs ψ hn M P V C Q b w r h hM hr)
    _ = (Fintype.card K:ℝ)^h * (A.card:ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by positivity)
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedFourier4
namespace BreachPort
section
-- SharedFourier4
open Finset Polynomial
open scoped Classical
noncomputable section
namespace DSWSharedFourier
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
lemma add_orth (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1) (s:K) :
    (∑ v:K, ψ (v*s))=if s=0 then (Fintype.card K:ℂ) else 0 := by
  have hz : ψ 0=1 := by
    have hn0 : ψ 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hn];norm_num)
    apply mul_left_cancel₀ hn0
    rw [←ha,add_zero,mul_one]
  split_ifs with h
  · simp [h,hz]
  · obtain ⟨c,hc⟩ := hnt
    let u:=c/s
    have hu : u*s=c := div_mul_cancel₀ c h
    let T:=∑v:K,ψ (v*s)
    have he : T*ψ c=T := by
      dsimp only [T];rw [Finset.sum_mul]
      apply Finset.sum_nbij' (fun v=>v+u) (fun v=>v-u)
      · simp
      · simp
      · intro v _;exact add_sub_cancel_right _ _
      · intro v _;exact sub_add_cancel _ _
      · intro v hv;rw [add_mul,hu,ha]
    exact (mul_eq_zero.mp (show T*(ψ c-1)=0 by rw [mul_sub,he,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hc)

def weight (ψ b:K→ℂ) (v:K) := (∑ y:K, b y*ψ (-(v*y)))/(Fintype.card K:ℂ)

theorem fourier (ψ b:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1) (x:K) :
    b x = ∑v:K, weight ψ b v*ψ (v*x) := by
  let q : ℂ:=Fintype.card K
  have hq : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  symm
  calc _ = (∑ v:K, ∑ y:K, b y*ψ (v*(x-y)))/q := by
         rw [div_eq_mul_inv,Finset.sum_mul]
         apply sum_congr rfl; intro v hv
         unfold weight; change _/q*_=_*q⁻¹
         rw [div_mul_eq_mul_div,div_eq_mul_inv,Finset.sum_mul]
         congr 1;apply sum_congr rfl;intro y _
         rw [mul_assoc,←ha,show -(v*y)+v*x=v*(x-y) by ring]
       _ = (∑ y:K, b y*(if x-y=0 then q else 0))/q := by
         rw [sum_comm];congr 1;apply sum_congr rfl;intro y hy
         rw [←mul_sum,add_orth ψ ha hn hnt]
       _ = b x := by
         simp only [sub_eq_zero,ite_mul,mul_ite,mul_zero]
         simp [hq]

theorem weight_le (ψ b:K→ℂ) (hψ:∀x,‖ψ x‖=1) (hb:∀x,‖b x‖≤1) (v:K) : ‖weight ψ b v‖≤1 := by
  have hq : 0 < ‖(Fintype.card K:ℂ)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  unfold weight;rw [norm_div,div_le_one hq]
  calc _ ≤ ∑ y : K, ‖b y*ψ (-(v*y))‖ := norm_sum_le _ _
       _ ≤ ∑ _y:K,(1:ℝ) := by apply sum_le_sum;intro y _;rw [norm_mul,hψ,mul_one];exact hb y
       _ = _ := by simp


theorem digit_phase (ψ:K→ℂ) (v:K) (x:K[X]) (h:ℕ) (hh:0<h) (hx:x∈Mi.V K h) :
    ψ (v*x.coeff (h-1))=Mi.E ψ (X^h) (C v*x) := by
  unfold Mi.E
  rw [natDegree_X_pow,(Polynomial.mod_eq_self_iff (pow_ne_zero _ X_ne_zero)).mpr ?_,coeff_C_mul]
  by_cases hv : v=0
  · simp [hv]
  · rw [degree_C_mul hv,degree_X_pow];exact Mi.memV.mp hx
end DSWSharedFourier
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedMobius4
namespace BreachPort
section
-- SharedMobius4
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace DSWSharedMobius
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def marks (A : K[X]) := (normalizedFactors A).toFinset
lemma coprime_iff_empty (A t : K[X]) (ha : A≠0) :
    IsCoprime t A ↔ (marks A).filter (fun P=>P∣t) =∅ := by
  rw [isCoprime_comm,←isRelPrime_iff_isCoprime]
  constructor
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hm,ht⟩ := mem_filter.mp hp
    have hP := Multiset.mem_toFinset.mp hm
    exact (prime_of_normalized_factor p hP).not_isUnit (h (dvd_of_mem_normalizedFactors hP) ht)
  · intro he
    rw [isRelPrime_iff_no_prime_factors ha]
    intro p hpa hpt hp
    obtain ⟨P,hP,assoc⟩ := exists_mem_normalizedFactors_of_dvd ha hp.irreducible hpa
    have hm : P∈(marks A).filter (fun Q=>Q∣t) := mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hP,assoc.dvd_iff_dvd_left.mp hpt⟩
    simpa [he] using hm


theorem coeff (A t : K[X]) (ha : A≠0) :
    (if IsCoprime t A then (1:ℂ) else 0) = ∑ S ∈ (marks A).powerset,
       if ∀ P∈S,P∣t then (-1:ℂ)^S.card else 0 := by
  let B := (marks A).filter (fun P=>P∣t)
  have he : ((marks A).powerset).filter (fun S=>∀ P∈S,P∣t) = B.powerset := by
    ext S
    simp only [mem_filter,mem_powerset]
    constructor
    · rintro ⟨h1,h2⟩ p hp;exact mem_filter.mpr ⟨h1 hp,h2 p hp⟩
    · intro h; exact ⟨fun p hp=>(mem_filter.mp (h hp)).1,fun p hp=>(mem_filter.mp (h hp)).2⟩
  rw [←sum_filter,he,coprime_iff_empty A t ha]
  rw [show (marks A).filter (fun P=>P∣t)=B from rfl]
  have hsign := Finset.sum_powerset_neg_one_pow_card (x:=B)
  split_ifs with h
  · simp [h]
  · rw [if_neg h] at hsign
    exact_mod_cast hsign.symm


theorem row_mobius (A : K[X]) (ha : A≠0) (H : ℕ) (f : K[X]→ℂ) :
    (∑ t∈(Mi.V K H).erase 0, if IsCoprime t A then f t else 0) =
    ∑ S ∈ (marks A).powerset, (-1:ℂ)^S.card *
       ∑ t∈((Mi.V K H).erase 0).filter (fun t=>∀ P∈S,P∣t), f t := by
  calc _=∑ t∈(Mi.V K H).erase 0, (if IsCoprime t A then (1:ℂ) else 0)*f t := by
         apply sum_congr rfl; intro t _;split_ifs <;> simp
       _=_ := by
         simp_rw [coeff A _ ha,Finset.sum_mul]
         rw [Finset.sum_comm]
         apply sum_congr rfl;intro S _
         rw [Finset.sum_filter,Finset.mul_sum]
         apply sum_congr rfl; intro t _;split_ifs <;>simp
end DSWSharedMobius
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedTrueExpansion4
namespace BreachPort
section
-- SharedTrueExpansion4
open Finset Polynomial
open scoped Classical
noncomputable section
namespace DSWSharedMobius
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
lemma genuine_weight (ψ : K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ)
    (u c w A t:K[X]) :
  Seat6PrimitiveRow.term ψ f b a H r ds u c w A t =
    b (t.coeff (H-1)) * Seat6PrimitiveRow.term ψ f (fun _=>1) a H r ds u c w A t := by
  unfold Seat6PrimitiveRow.term
  split_ifs <;> ring


theorem true_expansion (ψ : K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ)
    (u c w A:K[X]) (hA:A≠0) (hH:0<H) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (hnt:∃x,ψ x≠1) :
    (∑ t∈(Mi.V K H).erase 0, if IsCoprime t A then Seat6PrimitiveRow.term ψ f b a H r ds u c w A t else 0) =
    ∑ S ∈ (marks A).powerset, (-1:ℂ)^S.card * ∑ v:K, DSWSharedFourier.weight ψ b v *
      ∑ t∈((Mi.V K H).erase 0).filter (fun t=>∀ P∈S,P∣t),
      Mi.E ψ (X^H) (C v*t) * Seat6PrimitiveRow.term ψ f (fun _=>1) a H r ds u c w A t := by
  rw [row_mobius A hA H]
  apply sum_congr rfl;intro S hS
  congr 1
  calc _ = ∑ t∈((Mi.V K H).erase 0).filter (fun t=>∀ P∈S,P∣t),
             ∑ v:K, DSWSharedFourier.weight ψ b v *
               (Mi.E ψ (X^H) (C v*t) * Seat6PrimitiveRow.term ψ f (fun _=>1) a H r ds u c w A t) := by
           apply sum_congr rfl;intro t ht
           rw [genuine_weight ψ f b, DSWSharedFourier.fourier ψ b ha hn hnt (t.coeff (H-1)), Finset.sum_mul]
           apply sum_congr rfl;intro v hv
           rw [DSWSharedFourier.digit_phase ψ v t H hH (mem_erase.mp (mem_filter.mp ht).1).2,mul_assoc]
       _ = _ := by rw [sum_comm];apply sum_congr rfl;intro v hv;rw [Finset.mul_sum]



theorem puncture (S : Finset K[X]) (H:ℕ) (g:K[X]→ℂ) :
  (∑ t∈((Mi.V K H).erase 0).filter (fun t=>∀ P∈S,P∣t), g t) =
  (∑ t∈(Mi.V K H).filter (fun t=>∀ P∈S,P∣t), g t)-g 0 := by
  classical
  let T := (Mi.V K H).filter (fun t=>∀P∈S,P∣t)
  have h0 : 0∈T := mem_filter.mpr ⟨Mi.memV.mpr (by simp),by simp⟩
  have he : ((Mi.V K H).erase 0).filter (fun t=>∀P∈S,P∣t)=T.erase 0 := by ext t;simp [T,and_assoc,and_left_comm,and_comm]
  rw [he]; exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ h0)
end DSWSharedMobius
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedPuncture6
namespace BreachPort
section
-- LongMarkedPuncture6
open Finset Polynomial Score4DSW
noncomputable section
namespace Seat6Long
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def entry (ψ:K→ℂ) (M P V C Q b w:K[X]) (r h:ℕ) (t:K[X]) : ℂ :=
  (Mi.E ψ (X^h) (b*t)*Mi.E ψ (V*(C*P)) (Q*(V*t)))*
    ∑ z∈(Mi.V K r).filter (fun z=>M∣(V*(C*P))*z-1),Mi.E ψ M (w*(V*t)*z)
def punctured (ψ:K→ℂ) (M P V C Q b w:K[X]) (r h:ℕ) : ℂ :=
    ∑ t∈(Mi.V K h).erase 0, entry ψ M P V C Q b w r h t
lemma remove_zero (ψ:K→ℂ) (M P V C Q b w:K[X]) (r h:ℕ) :
    punctured ψ M P V C Q b w r h = genuineComplete ψ M P V C Q b w r h -
      entry ψ M P V C Q b w r h 0 := by
  classical
  have hz : (0:K[X]) ∈ Mi.V K h := Mi.memV.mpr (by simp)
  exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ hz)
lemma entry_bound (ψ:K→ℂ) (hn:∀x,‖ψ x‖=1) (M P V C Q b w:K[X]) (r h:ℕ) (hM:M.Monic) (hr:M.natDegree=r) (t:K[X]) :
    ‖entry ψ M P V C Q b w r h t‖≤1 := by
  unfold entry
  rw [DSWWeak.inverse_selection (V*(C*P)) M r hM hr]
  split_ifs <;> simp only [Mi.E,norm_mul,hn,one_mul,mul_zero,norm_zero,zero_le_one,le_refl]
theorem punctured_mass (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y)
    (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1) (M P V Q b w i:K[X]) (r h c k:ℕ)
    (hM:M.Monic) (hr:M.natDegree=r) (hP:P.Monic) (hV:V.Monic) (hPi:M∣P*i-1)
    (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hp:0<h) (hk:0<k) (hb:b.natDegree=0)
    (weight:K[X]→ℂ) (hwt:∀ A∈Mi.M K c, ‖weight A‖≤1) :
    let q := Fintype.card K
    let L := r + max (c+1-h) (Q/P).natDegree
    ∑ C∈Mi.M K c, ‖weight C*punctured ψ M P V C Q b w r h‖ ≤
      (q:ℝ)^h * (q^(c+1-h)*((L+1)^(q^k)*2^(L/k)):ℕ)+(q:ℝ)^c := by
  intro q L
  have hm := genuine_mass ψ ha hn hnt M P V Q b w i r h c k hM hr hP hV hPi hw0 hw hp hk hb weight hwt
  calc
    _ ≤ ∑ C∈Mi.M K c, (‖weight C*genuineComplete ψ M P V C Q b w r h‖+1) := by
      apply sum_le_sum;intro C hC
      rw [remove_zero,mul_sub]
      apply (norm_sub_le _ _).trans
      apply add_le_add (le_refl _)
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul (hwt C hC) (entry_bound ψ hn M P V C Q b w r h hM hr 0) (norm_nonneg _) zero_le_one
    _ ≤ _ := by rw [sum_add_distrib];simpa [q,L,Mi.cardM] using add_le_add_right hm ((q:ℝ)^c)

lemma top_reduce (ψ:K→ℂ) (b:K) (V t:K[X]) (H v:ℕ) (hV:V.Monic) (hvd:V.natDegree=v)
    (hv:v<H) (ht:t∈(Mi.V K (H-v)).erase 0) :
    Mi.E ψ (X^H) (Polynomial.C b*(V*t)) = Mi.E ψ (X^(H-v)) (Polynomial.C b*t) := by
  obtain ⟨hne,hs⟩ := mem_erase.mp ht
  have hd := (natDegree_lt_iff_degree_lt hne).mpr (Mi.memV.mp hs)
  have hz := mul_ne_zero hV.ne_zero hne
  have hvt : V*t∈Mi.V K H := by
    apply Mi.memV.mpr ((natDegree_lt_iff_degree_lt hz).mp ?_)
    rw [natDegree_mul hV.ne_zero hne,hvd];omega
  rw [← DSWSharedFourier.digit_phase ψ b (V*t) H (by omega) hvt,
      ← DSWSharedFourier.digit_phase ψ b t (H-v) (by omega) hs,
      Seat6GcdRow.reduced_top_digit V t H v hv hV hvd hd]
theorem reindex_puncture (ψ:K→ℂ) (M P V C Q w:K[X]) (b:K) (H v r:ℕ) (hV:V.Monic)
    (hvd:V.natDegree=v) (hv:v<H) :
    (∑ t∈((Mi.V K H).erase 0).filter (fun t=>V∣t),
      (Mi.E ψ (X^H) (Polynomial.C b*t)*Mi.E ψ (V*(C*P)) (Q*t))*
        ∑ z∈(Mi.V K r).filter (fun z=>M∣(V*(C*P))*z-1),Mi.E ψ M (w*t*z)) =
    punctured ψ M P V C Q (Polynomial.C b) w r (H-v) := by
  rw [← Seat6MarkedDivisors.window_reindex V hV.ne_zero,hvd]
  apply sum_congr rfl;intro t ht
  rw [top_reduce ψ b V t H v hV hvd hv ht];rfl
end Seat6Long
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedBudget6
namespace BreachPort
section
-- LongMarkedBudget6
open Finset Polynomial
noncomputable section
namespace Seat6Long
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def env (q k L : ℕ) : ℝ := ((L+1)^(q^k)*2^(L/k):ℕ)
def vMass (ψ:K→ℂ) (M P Q b w:K[X]) (r h c:ℕ) (S:Finset K[X]) (weight:K[X]→K[X]→ℂ) : ℝ :=
  ∑ V∈S,∑ C∈Mi.M K c, ‖weight V C*punctured ψ M P V C Q b w r h‖
theorem vMass_le (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y)
    (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1) (M P Q b w i:K[X]) (r h c k s B:ℕ) (S:Finset K[X])
    (hM:M.Monic) (hr:M.natDegree=r) (hP:P.Monic) (hVs:∀V∈S,V.Monic) (hPi:M∣P*i-1)
    (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hp:0<h) (hk:0<k) (hb:b.natDegree=0)
    (hcard:S.card≤(Fintype.card K)^s) (hfull:s+h+(c+1-h)≤B) (hzero:s+c≤B)
    (weight:K[X]→K[X]→ℂ) (hwt:∀V∈S,∀ C∈Mi.M K c, ‖weight V C‖≤1) :
    vMass ψ M P Q b w r h c S weight ≤
      (Fintype.card K:ℝ)^B * (env (Fintype.card K) k (r+max (c+1-h) (Q/P).natDegree)+1) := by
  let q:ℝ := Fintype.card K
  let D:=env (Fintype.card K) k (r+max (c+1-h) (Q/P).natDegree)
  have hq : 1≤q := by dsimp [q];exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α:=K)))
  have hD : 0≤D := by dsimp [D,env];positivity
  have hbound (V) (hV:V∈S) :
     ∑ C∈Mi.M K c, ‖weight V C*punctured ψ M P V C Q b w r h‖ ≤ q^h*(q^(c+1-h)*D)+q^c := by
    have HH := punctured_mass ψ ha hn hnt M P V Q b w i r h c k hM hr hP (hVs V hV) hPi
      hw0 hw hp hk hb (weight V) (hwt V hV)
    simpa only [env,D,q,Nat.cast_mul,Nat.cast_pow] using HH
  calc
    _ ≤ ∑ _V∈S, (q^h*(q^(c+1-h)*D)+q^c) := sum_le_sum hbound
    _ = (S.card:ℝ)*(q^h*(q^(c+1-h)*D)+q^c) := by simp;ring
    _ ≤ q^s*(q^h*(q^(c+1-h)*D)+q^c) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [q];exact_mod_cast hcard
    _ = q^(s+h+(c+1-h))*D+q^(s+c) := by simp only [pow_add];ring
    _ ≤ q^B*D+q^B := add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hfull) hD)
      (pow_le_pow_right₀ hq hzero)
    _ = _ := by dsimp [D,q];ring
end Seat6Long
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedTrue6
namespace BreachPort
section
-- LongMarkedTrue6
open Finset Polynomial UniqueFactorizationMonoid
noncomputable section
namespace Seat6Long
open Seat6PrimitiveRow Seat6MarkedDivisors
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def kept (f:K[X]→ℂ) (ds:Multiset ℕ) (A:K[X]) : ℂ := if Squarefree A ∧ dt A=ds then W f A else 0
lemma kept_bound (f:K[X]→ℂ) (ds:Multiset ℕ) (hf:∀P,‖f P‖≤1) (A:K[X]) : ‖kept f ds A‖≤1 := by
  unfold kept;split_ifs
  · exact Seat6Terminal.coef_bound f hf A
  · simp
lemma selected_dvd (A:K[X]) (S:Finset K[X]) (hS:S⊆(normalizedFactors A).toFinset) : chosen S ∣ A :=
  (chosen_dvd_iff A A S hS).mpr (fun _ hp => dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (hS hp)))
theorem actual_fourier_slice (ψ:K→ℂ) (f:K[X]→ℂ) (ds:Multiset ℕ) (u M w A C P:K[X]) (a H r:ℕ) (γ:K)
    (S : Finset K[X]) (hA:A≠0) (hS:S⊆(normalizedFactors A).toFinset) (hfct:chosen S*(C*P)=A) :
    (∑ t∈((Mi.V K H).erase 0).filter (fun t=>∀P∈S,P∣t),
      Mi.E ψ (X^H) (Polynomial.C γ*t)*term ψ f (fun _=>1) a H r ds u M w A t) =
    if (chosen S).natDegree < H then kept f ds A *
      punctured ψ M P (chosen S) C (X^(a-H)*u) (Polynomial.C γ) w r (H-(chosen S).natDegree) else 0 := by
  classical
  have hV := monic_chosen A hA S hS
  have hfilt : ((Mi.V K H).erase 0).filter (fun t=>∀P∈S,P∣t) =
      ((Mi.V K H).erase 0).filter (fun t=>chosen S∣t) := by
    apply filter_congr;intro t _;exact (chosen_dvd_iff A t S hS).symm
  rw [hfilt]
  split_ifs with hv
  · rw [← reindex_puncture ψ M P (chosen S) C (X^(a-H)*u) w γ H _ r hV rfl hv, mul_sum]
    apply sum_congr rfl; intro t ht
    by_cases hd : Squarefree A ∧ dt A=ds
    · rw [hfct];simp only [term,if_pos hd,kept,mul_one];ring
    · simp [term,kept,hd]
  · rw [window_empty _ hV.ne_zero H (by omega),sum_empty]
theorem true_denominator (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (b:K→ℂ) (ds:Multiset ℕ) (u M w A:K[X]) (a H r:ℕ) (hA:A≠0) (hH:0<H) :
    (∑ t∈(Mi.V K H).erase 0, if IsCoprime t A then term ψ f b a H r ds u M w A t else 0) =
    ∑ S∈(DSWSharedMobius.marks A).powerset, (-1:ℂ)^S.card * ∑ γ:K, DSWSharedFourier.weight ψ b γ *
      (if (chosen S).natDegree < H then kept f ds A *
      punctured ψ M 1 (chosen S) (A/chosen S) (X^(a-H)*u) (Polynomial.C γ) w r (H-(chosen S).natDegree) else 0) := by
  rw [DSWSharedMobius.true_expansion ψ f b a H r ds u M w A hA hH ha hn hnt]
  apply sum_congr rfl;intro S hS;congr 1
  apply sum_congr rfl;intro γ _;congr 1
  have hsub := mem_powerset.mp hS
  have hm := monic_chosen A hA S hsub
  apply actual_fourier_slice ψ f ds u M w A _ 1 a H r γ S hA hsub
  rw [mul_one]; exact EuclideanDomain.mul_div_cancel' hm.ne_zero (selected_dvd A S hsub)
end Seat6Long
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedReindex6
namespace BreachPort
section
-- LongMarkedReindex6
open Finset Polynomial
noncomputable section
namespace Seat6Long
open Seat6MarkedDivisors
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
abbrev Item (K:Type) [Field K] := K[X] × Finset K[X]
def allItems (K:Type) [Field K] [Fintype K] [DecidableEq K] (a:ℕ) : Finset (Item K) :=
  (Mi.M K a).biUnion fun A=>{A} ×ˢ (DSWSharedMobius.marks A).powerset
lemma mem_items (a:ℕ) (x:Item K) : x∈allItems K a ↔ x.1∈Mi.M K a ∧ x.2⊆DSWSharedMobius.marks x.1 := by
  classical
  obtain ⟨A,S⟩:=x
  simp [allItems]
def idx (P:K[X]) (x:Item K) : K[X] × K[X] := (chosen x.2,(x.1/chosen x.2)/P)
def markItems (a:ℕ) (T:Finset K[X]) (P:K[X]) : Finset (Item K) :=
  (allItems K a).filter fun x=>chosen x.2∈T ∧ P∣x.1/chosen x.2
lemma reconstruction (a:ℕ) (T:Finset K[X]) (P:K[X]) (hp:P.Monic) (x:Item K) (hx:x∈markItems a T P) :
    (idx P x).1*((idx P x).2*P)=x.1 ∧ (idx P x).2.Monic := by
  obtain ⟨hx,_,hP⟩:=mem_filter.mp hx
  obtain ⟨hA,hS⟩:=(mem_items a x).mp hx
  have hA':= (Mi.miff.mp hA).1
  have hV:=monic_chosen _ hA'.ne_zero _ hS
  have hAeq:=EuclideanDomain.mul_div_cancel' hV.ne_zero (selected_dvd x.1 x.2 hS)
  have hB:=(hV.of_mul_monic_left (hAeq.symm ▸ hA'))
  have hBeq:=EuclideanDomain.mul_div_cancel' hp.ne_zero hP
  exact ⟨by change chosen x.2*((x.1/chosen x.2/P)*P)=x.1;rw [mul_comm _ P,hBeq,hAeq],
     hp.of_mul_monic_left (hBeq.symm ▸ hB)⟩
lemma target_membership (a v:ℕ) (T:Finset K[X]) (hT:T⊆Mi.M K v) (P:K[X]) (hp:P.Monic) (x:Item K) (hx:x∈markItems a T P) :
    idx P x∈T ×ˢ Mi.M K (a-v-P.natDegree) := by
  have hV := (mem_filter.mp hx).2.1
  have hVM := Mi.miff.mp (hT hV)
  change (idx P x).1.Monic ∧ (idx P x).1.natDegree=v at hVM
  have hA := (Mi.miff.mp ((mem_items a x).mp (mem_filter.mp hx).1).1).2
  obtain ⟨hf,hC⟩:=reconstruction a T P hp x hx
  have he:=congrArg natDegree hf
  rw [natDegree_mul hVM.1.ne_zero (hC.mul hp).ne_zero,natDegree_mul hC.ne_zero hp.ne_zero,hA,hVM.2] at he
  exact mem_product.mpr ⟨hV,Mi.miff.mpr ⟨hC,(by omega)⟩⟩
lemma idx_inj (a:ℕ) (T:Finset K[X]) (P:K[X]) (hp:P.Monic) : Set.InjOn (idx P) (markItems a T P : Finset _) := by
  intro x hx y hy he
  have hA:x.1=y.1 := by
    rw [← (reconstruction a T P hp x hx).1,← (reconstruction a T P hp y hy).1,he]
  have hS := ((mem_items a x).mp (mem_filter.mp hx).1).2
  have hU := ((mem_items a y).mp (mem_filter.mp hy).1).2
  rw [←hA] at hU
  exact Prod.ext hA (chosen_injective x.1 hS hU (congrArg Prod.fst he))
theorem cost_reindex (a v:ℕ) (T:Finset K[X]) (hT:T⊆Mi.M K v) (P:K[X]) (hp:P.Monic)
    (cost:K[X]×K[X]→ℝ) (hn:∀ y,0≤cost y) :
    ∑ x∈markItems a T P,cost (idx P x) ≤ ∑ V∈T,∑ C∈Mi.M K (a-v-P.natDegree),cost (V,C) := by
  classical
  have hs:(markItems a T P).image (idx P) ⊆ T ×ˢ Mi.M K (a-v-P.natDegree) := by
    intro y hy;obtain ⟨x,hx,rfl⟩:=mem_image.mp hy;exact target_membership a v T hT P hp x hx
  calc _ = ∑ y∈(markItems a T P).image (idx P),cost y :=
         (Finset.sum_image (idx_inj a T P hp)).symm
       _ ≤ ∑ y∈T ×ˢ Mi.M K (a-v-P.natDegree),cost y :=
         sum_le_sum_of_subset_of_nonneg hs (fun y _ _=>hn y)
       _ = _ := by rw [sum_product]
end Seat6Long
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedLayer6
namespace BreachPort
section
-- LongMarkedLayer6
open Finset Polynomial
noncomputable section
namespace Seat6Long
open Seat6PrimitiveRow Seat6MarkedDivisors
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def exactSlice (ψ:K→ℂ) (f:K[X]→ℂ) (ds:Multiset ℕ) (u M w:K[X]) (a H r:ℕ) (γ:K) (x:Item K) : ℂ :=
  ∑ t∈((Mi.V K H).erase 0).filter (fun t=>∀P∈x.2,P∣t),
    Mi.E ψ (X^H) (Polynomial.C γ*t)*term ψ f (fun _=>1) a H r ds u M w x.1 t
lemma env_mono (q k:ℕ) : Monotone (env q k) := by
  intro L L' hh;unfold env;exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right hh))
set_option maxHeartbeats 600000 in
theorem genuine_layer (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (hf:∀P,‖f P‖≤1) (ds:Multiset ℕ) (u M w P:K[X]) (a H r v k s B:ℕ) (γ:K)
    (T:Finset K[X]) (hT:T⊆Mi.M K v) (hM:M.Monic) (hr:M.natDegree=r) (hP:P.Monic)
    (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hv:v<H) (hk:0<k)
    (hcard:T.card≤(Fintype.card K)^s) (hfull:s+(H-v)+(a-v-P.natDegree+1-(H-v))≤B)
    (hzero:s+(a-v-P.natDegree)≤B) :
    ∑ x∈markItems a T P,‖exactSlice ψ f ds u M w a H r γ x‖ ≤
      (Fintype.card K:ℝ)^B*(env (Fintype.card K) k (r+max (a+1) (X^(a-H)*u).natDegree)+1) := by
  let Q:=X^(a-H)*u
  let wt:=fun (V C:K[X])=>kept f ds (V*(C*P))
  let F:=fun (y:K[X]×K[X])=>‖wt y.1 y.2 * punctured ψ M P y.1 y.2 Q (Polynomial.C γ) w r (H-v)‖
  have eqf (x:Item K) (hx:x∈markItems a T P) : ‖exactSlice ψ f ds u M w a H r γ x‖=F (idx P x) := by
    obtain ⟨hi,ht,_⟩:=mem_filter.mp hx
    obtain ⟨hA,hS⟩:=(mem_items a x).mp hi
    obtain ⟨hh,_⟩:=reconstruction a T P hP x hx
    have hd := (Mi.miff.mp (hT ht)).2
    change (chosen x.2).natDegree=v at hd
    dsimp only [F,wt,idx,Q];unfold exactSlice
    rw [actual_fourier_slice ψ f ds u M w x.1 (idx P x).2 P a H r γ x.2 (Mi.miff.mp hA).1.ne_zero hS hh,hd,if_pos hv]
    change ‖kept f ds x.1 * _‖ = ‖kept f ds ((idx P x).1*((idx P x).2*P))*_‖
    rw [hh];rfl
  rw [sum_congr rfl eqf]
  refine (cost_reindex a v T hT P hP F (fun _=>norm_nonneg _)).trans ?_
  by_cases hex:∃i,M∣P*i-1
  · obtain ⟨i,hi⟩:=hex
    have hL : r+max (a-v-P.natDegree+1-(H-v)) (Q/P).natDegree ≤ r+max (a+1) Q.natDegree :=
      Nat.add_le_add_left (max_le_max (by omega) (natDegree_le_natDegree (degree_div_le Q P))) r
    change vMass ψ M P Q (Polynomial.C γ) w r (H-v) (a-v-P.natDegree) T wt ≤ _
    exact (vMass_le ψ ha hn hnt M P Q (Polynomial.C γ) w i r (H-v) (a-v-P.natDegree) k s B T hM hr hP
      (fun V hV=>(Mi.miff.mp (hT hV)).1) hi hw0 hw (by omega) hk (by simp) hcard hfull hzero wt
      (fun V _ C _=>kept_bound f ds hf _)).trans (mul_le_mul_of_nonneg_left (add_le_add_left (env_mono (Fintype.card K) k hL) 1) (by positivity))
  · have hz (V C:K[X]) : punctured ψ M P V C Q (Polynomial.C γ) w r (H-v)=0 := by
      unfold punctured;apply sum_eq_zero;intro t ht
      have hflt : (Mi.V K r).filter (fun z=>M∣(V*(C*P))*z-1)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr;intro z h
        apply hex;exact ⟨V*C*z,(by simpa only [mul_assoc,mul_left_comm,mul_comm] using (mem_filter.mp h).2)⟩
      simp [entry,hflt]
    have hnon : 0≤env (Fintype.card K) k (r+max (a+1) Q.natDegree) := by unfold env;positivity
    change (∑ V ∈ T, ∑ C ∈ Mi.M K (a-v-P.natDegree), ‖wt V C*punctured ψ M P V C Q (Polynomial.C γ) w r (H-v)‖) ≤ _
    simpa only [hz,mul_zero,norm_zero,sum_const_zero] using (show 0≤(Fintype.card K:ℝ)^B*(env (Fintype.card K) k (r+max (a+1) Q.natDegree)+1) by positivity)
end Seat6Long
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedPrim6
namespace BreachPort
section
-- LongMarkedPrim6
open Finset Polynomial
noncomputable section
namespace Seat6Long
open Seat6PrimitiveRow Seat6MarkedDivisors
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def den (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (ds:Multiset ℕ) (u M w A:K[X]) (a H r:ℕ) : ℂ :=
 (∑ t∈(Mi.V K H).erase 0, if IsCoprime t A then term ψ f b a H r ds u M w A t else 0)
def layerItems (a v:ℕ) (L:K[X]→Prop) : Finset (Item K) :=
  (allItems K a).filter fun x=> L x.1 ∧ (chosen x.2).natDegree=v
lemma local_to_ranges (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (b:K→ℂ) (hb:∀x,‖b x‖≤1) (ds:Multiset ℕ) (u M w A:K[X]) (a H r:ℕ) (hA:A≠0) (hH:0<H) :
    ‖den ψ f b ds u M w A a H r‖ ≤
    ∑ S∈(DSWSharedMobius.marks A).powerset, ∑ γ:K, ∑ v∈range H,
     if (chosen S).natDegree=v then ‖exactSlice ψ f ds u M w a H r γ (A,S)‖ else 0 := by
  unfold den
  rw [DSWSharedMobius.true_expansion ψ f b a H r ds u M w A hA hH ha hn hnt]
  refine (norm_sum_le _ _).trans (sum_le_sum fun S hS=>?_)
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun γ _=>?_)
  change ‖DSWSharedFourier.weight ψ b γ * exactSlice ψ f ds u M w a H r γ (A,S)‖ ≤ _
  rw [norm_mul];refine (mul_le_of_le_one_left (norm_nonneg _) (DSWSharedFourier.weight_le ψ b hn hb γ)).trans ?_
  by_cases hv:(chosen S).natDegree<H
  · simp [hv]
  · have ht:=window_empty (chosen S) (monic_chosen A hA S (mem_powerset.mp hS)).ne_zero H (by omega)
    have hh:((Mi.V K H).erase 0).filter (fun t=>∀P∈S,P∣t)=∅ := by
      convert ht using 1
      apply filter_congr;intro t _;exact (chosen_dvd_iff A t S (mem_powerset.mp hS)).symm
    simp [exactSlice,hh,hv]
theorem sum_local_to_layers (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (b:K→ℂ) (hb:∀x,‖b x‖≤1) (ds:Multiset ℕ) (u M w:K[X]) (a H r:ℕ) (hH:0<H)
    (L:K[X]→Prop) :
    ∑ A∈(Mi.M K a).filter L, ‖den ψ f b ds u M w A a H r‖ ≤
    ∑ γ:K,∑ v∈range H,∑ x∈layerItems a v L,‖exactSlice ψ f ds u M w a H r γ x‖ := by
  let T:=(Mi.M K a).filter L
  let F:=fun (x:Item K) γ=>‖exactSlice ψ f ds u M w a H r γ x‖
  refine (sum_le_sum fun A hA=>local_to_ranges ψ ha hn hnt f b hb ds u M w A a H r
     (Mi.miff.mp (mem_filter.mp hA).1).1.ne_zero hH).trans (le_of_eq ?_)
  have hjoin (v:ℕ) (γ:K) :
      ∑ A∈T, ∑ S∈(DSWSharedMobius.marks A).powerset,(if (chosen S).natDegree=v then F (A,S) γ else 0)
      = ∑ x∈layerItems a v L,F x γ := by
    unfold layerItems allItems
    unfold T
    simp only [sum_filter]
    rw [sum_biUnion]
    · simp only [sum_product,sum_singleton]
      apply sum_congr rfl;intro A hA
      by_cases hl:L A <;> simp [hl]
    · intro A hA B hB hne;apply disjoint_left.mpr;intro x hx hy
      exact hne ((mem_singleton.mp (mem_product.mp hx).1).symm.trans (mem_singleton.mp (mem_product.mp hy).1))
  change (∑ A∈T, ∑ S∈(DSWSharedMobius.marks A).powerset,∑ γ:K,∑ v∈range H,
     if (chosen S).natDegree=v then F (A,S) γ else 0) = ∑ γ:K,∑ v∈range H,∑ x∈layerItems a v L,F x γ
  conv_lhs => enter [2,A];rw [sum_comm];enter [2,γ];rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl;intro γ _
  rw [sum_comm];apply sum_congr rfl;intro v _;exact hjoin v γ
end Seat6Long
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedEnd6
namespace BreachPort
section
-- LongMarkedEnd6
open Finset Polynomial
noncomputable section
namespace Seat6Long
open Seat6MarkedDivisors
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def cap (u:K[X]) (a H r k:ℕ) : ℝ := env (Fintype.card K) k (r+max (a+1) (X^(a-H)*u).natDegree)+1
lemma cap_nonneg (u:K[X]) (a H r k:ℕ):0≤cap u a H r k:=by unfold cap env;positivity
theorem all_layer (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (hf:∀P,‖f P‖≤1) (ds:Multiset ℕ) (u M w:K[X]) (a H r v k:ℕ) (γ:K)
    (hM:M.Monic) (hr:M.natDegree=r) (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hv:v<H) (hHa:H≤a) (hk:0<k) :
    ∑ x∈layerItems a v (fun _=>True),‖exactSlice ψ f ds u M w a H r γ x‖ ≤
       (Fintype.card K:ℝ)^(a+1)*cap u a H r k := by
  have hs:layerItems a v (fun _ : K[X]=>True) ⊆ markItems a (Mi.M K v) 1 := by
    intro x hx;simp only [layerItems,mem_filter] at hx;obtain ⟨hi,_,hv'⟩:=hx
    obtain ⟨hA,hS⟩:=(mem_items a x).mp hi
    exact mem_filter.mpr ⟨hi,Mi.miff.mpr ⟨monic_chosen _ (Mi.miff.mp hA).1.ne_zero _ hS,hv'⟩,one_dvd _⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (fun x _ _=>norm_nonneg _)).trans
    (genuine_layer ψ ha hn hnt f hf ds u M w 1 a H r v k v (a+1) γ _ (fun _ h=>h)
      hM hr monic_one hw0 hw hv hk (Mi.cardM K v).le (by simp;omega) (by simp;omega))
theorem prime_layer (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (hf:∀P,‖f P‖≤1) (ds:Multiset ℕ) (u M w P:K[X]) (a H r v k:ℕ) (γ:K)
    (hM:M.Monic) (hr:M.natDegree=r) (hP:P.Monic) (hP':Prime P) (hl:a-H<P.natDegree)
    (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hv:v<H) (hHa:H≤a) (hk:0<k) :
    ∑ x∈layerItems a v (fun A=>P∣A),‖exactSlice ψ f ds u M w a H r γ x‖ ≤
       2*((Fintype.card K:ℝ)^H*cap u a H r k) := by
  let L:=layerItems a v (fun A=>P∣A)
  let T:=(Mi.M K v).filter fun V=>P∣V
  let F:=fun x=>‖exactSlice ψ f ds u M w a H r γ x‖
  let B:=(Fintype.card K:ℝ)^H*cap u a H r k
  have hB:0≤B:=mul_nonneg (by positivity) (cap_nonneg ..)
  have hmem {x:Item K} (hx:x∈L) : chosen x.2∈Mi.M K v := by
    obtain ⟨hi,_,hv'⟩:=mem_filter.mp hx
    obtain ⟨hA,hS⟩:=(mem_items a x).mp hi
    exact Mi.miff.mpr ⟨monic_chosen _ (Mi.miff.mp hA).1.ne_zero _ hS,hv'⟩
  have hleft:∑ x∈L.filter (fun x=>P∣chosen x.2),F x ≤ B := by
    by_cases hd:P.natDegree≤v
    · have hs:L.filter (fun x=>P∣chosen x.2) ⊆ markItems a T 1 := by
        intro x hx;obtain ⟨hi,hdv⟩:=mem_filter.mp hx
        exact mem_filter.mpr ⟨(mem_filter.mp hi).1,mem_filter.mpr ⟨hmem hi,hdv⟩,one_dvd _⟩
      refine (sum_le_sum_of_subset_of_nonneg hs (fun x _ _=>norm_nonneg _)).trans ?_
      exact genuine_layer ψ ha hn hnt f hf ds u M w 1 a H r v k (v-P.natDegree) H γ T (filter_subset _ _) hM hr
        monic_one hw0 hw hv hk (monic_multiples P hP v _ rfl hd).le (by simp;omega) (by simp;omega)
    · have he:L.filter (fun x=>P∣chosen x.2)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr;intro x hx;obtain ⟨hi,hdiv⟩:=mem_filter.mp hx
        obtain ⟨hm,hdeg⟩:=Mi.miff.mp (hmem hi)
        exact hd (hdeg ▸ natDegree_le_of_dvd hdiv hm.ne_zero)
      simpa [he] using hB
  have hright:∑ x∈L.filter (fun x=>¬P∣chosen x.2),F x ≤ B := by
    have hs:L.filter (fun x=>¬P∣chosen x.2) ⊆ markItems a (Mi.M K v) P := by
      intro x hx;obtain ⟨hx,hnv⟩:=mem_filter.mp hx
      obtain ⟨hi,hdiv,_⟩:=mem_filter.mp hx
      obtain ⟨hA,hS⟩:=(mem_items a x).mp hi
      have hV:=(Mi.miff.mp (hmem hx)).1
      have he:=EuclideanDomain.mul_div_cancel' hV.ne_zero (selected_dvd x.1 x.2 hS)
      exact mem_filter.mpr ⟨hi,hmem hx,(hP'.dvd_or_dvd (he.symm ▸ hdiv)).resolve_left hnv⟩
    exact (sum_le_sum_of_subset_of_nonneg hs (fun x _ _=>norm_nonneg _)).trans
      (genuine_layer ψ ha hn hnt f hf ds u M w P a H r v k v H γ _ (fun _ h=>h) hM hr
        hP hw0 hw hv hk (Mi.cardM K v).le (by omega) (by omega))
  change ∑ x∈L,F x ≤ 2*B
  rw [←sum_filter_add_sum_filter_not L (fun x=>P∣chosen x.2) F];linarith
end Seat6Long
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedFibers4
namespace BreachPort
section
-- SharedFibers4
open Polynomial
namespace Score4DSW


theorem reduced_diag {K : Type*} [Field K] (A B t u : K[X]) (hA : A.Monic) (hB : B.Monic)
   (he : A.natDegree = B.natDegree) (ht : IsCoprime A t) (hc : t*B = u*A) : A=B ∧ t=u := by
  have hv : A ∣ t*B := hc ▸ dvd_mul_left A u
  have hab := Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff (ht.dvd_of_dvd_mul_left hv) he.ge (hA.leadingCoeff.trans hB.leadingCoeff.symm)
  subst B
  exact ⟨rfl, mul_right_cancel₀ hA.ne_zero hc⟩


theorem fiber_cap (q b H j : ℕ) (hb : b < H) :
  q^(H-b)*(q^(H+b-j)-1) ≤ q^(2*H-j) := by
  by_cases hj : H+b ≤ j
  · rw [Nat.sub_eq_zero_of_le hj]; simp
  · calc q^(H-b)*(q^(H+b-j)-1) ≤ q^(H-b)*q^(H+b-j) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
         _ = q^(2*H-j) := by rw [← pow_add]; congr 1; omega


theorem nonzero_fiber_bound (K : Type) [Field K] [Fintype K] (b H j : ℕ) (U V : K[X])
  (hb : b < H) (hU : U.Monic) (hV : V.Monic) (du : U.natDegree=b) (dv : V.natDegree=b)
  (hc : IsCoprime U V) :
  let W := fun (k : ℕ) (P : K[X]) => P=0 ∨ P.natDegree < k
  let S := {p : K[X] × K[X] | W H p.1 ∧ W H p.2 ∧ p.1*V-p.2*U≠0 ∧ W (H+b-j) (p.1*V-p.2*U)}
  S.Finite ∧ S.ncard ≤ (Fintype.card K)^(2*H-j) := by
  intro W S
  obtain ⟨hf, he⟩ := Score4Replay.shared_fiber_count K b H j U V hb hU hV du dv hc
  exact ⟨hf, he.le.trans (fiber_cap _ _ _ _ hb)⟩
end Score4DSW
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.PairIntegral4
namespace BreachPort
section
-- PairIntegral4
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Score4DSW
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
open DSWWeak

theorem common_pair (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (G U V θ t s : K[X]) (hG:G.Monic) (hU:U.Monic) (hV:V.Monic) :
    Mi.E ψ (G*U) (θ*t)*conj (Mi.E ψ (G*V) (θ*s)) =
    Mi.E ψ (G*U*V) (θ*(t*V-s*U)) := by
  rw [←E_neg ψ ha hn, ←Mi.liftE ψ V (G*U) (θ*t) hV (hG.mul hU),
    ←Mi.liftE ψ U (G*V) (-(θ*s)) hU (hG.mul hV),
    show V*(G*U)=G*U*V by ring, show U*(G*V)=G*U*V by ring, ←Mi.eadd ψ ha]
  congr 1;ring

theorem pair_congr (G U V t s c:K[X]) (h1:IsCoprime (G*U) c) (h2:IsCoprime (G*V) c) :
    c∣(G*U*V)*(t*invC (G*U) c - s*invC (G*V) c)-(t*V-s*U) := by
  obtain ⟨k,hk⟩:=invC_ok h1
  obtain ⟨l,hl⟩:=invC_ok h2
  exact ⟨t*V*k-s*U*l,by linear_combination t*V*hk-s*U*hl⟩

theorem pair_phase (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (G U V θ t s u c w:K[X]) (hG:G.Monic) (hU:U.Monic) (hV:V.Monic) :
    rowphase ψ θ u c w (G*U,t) * conj (rowphase ψ θ u c w (G*V,s)) =
    if IsCoprime c (G*U*V) then
        Mi.E ψ (G*U*V) (u*(θ*(t*V-s*U))) *
        Mi.E ψ c (w*(t*invC (G*U) c - s*invC (G*V) c)) else 0 := by
  have hiff : IsCoprime c (G*U*V) ↔ IsCoprime (G*U) c ∧ IsCoprime (G*V) c := by
    constructor
    · intro h; exact ⟨h.symm.of_isCoprime_of_dvd_left (dvd_mul_right _ _),
        h.symm.of_isCoprime_of_dvd_left ⟨U,by ring⟩⟩
    · rintro ⟨h1,h2⟩; exact (h1.mul_left (IsCoprime.mul_left_iff.mp h2).2).symm
  unfold rowphase
  change (if IsCoprime (G*U) c then _ else 0) * conj (if IsCoprime (G*V) c then _ else 0)=_
  by_cases h1:IsCoprime (G*U) c
  · by_cases h2:IsCoprime (G*V) c
    · rw [if_pos h1,if_pos h2,if_pos (hiff.mpr ⟨h1,h2⟩),map_mul,mul_mul_mul_comm,
          common_pair ψ ha hn G U V (θ*u) t s hG hU hV,←E_neg ψ ha hn,←Mi.eadd ψ ha]
      congr 2 <;> ring
    · simp [h2,not_congr hiff |>.mpr (by tauto : ¬(IsCoprime (G*U) c∧IsCoprime (G*V) c))]
  · simp [h1,not_congr hiff |>.mpr (by tauto : ¬(IsCoprime (G*U) c∧IsCoprime (G*V) c))]

def pairIntegral (ψ:K→ℂ) (A B t s θ:K[X]) (r j:ℕ) :=
    ∑ u∈Mi.V K j, ∑ c∈Mi.M K r, ∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),
     rowphase ψ θ u c w (A,t)*conj (rowphase ψ θ u c w (B,s))




theorem pair_integral (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (hne:∃x,ψ x≠1) (G U V θ t s:K[X]) (hG:G.Monic) (hU:U.Monic) (hV:V.Monic) (r j:ℕ) :
    pairIntegral ψ (G*U) (G*V) t s θ r j =
    (if window (G*U*V) (θ*(t*V-s*U)) j then (Fintype.card K:ℂ)^j*cfreq ψ r (G*U*V) (t*V-s*U) else 0) := by
  let D := G*U*V
  let Z := t*V-s*U
  have hD : D.Monic := (hG.mul hU).mul hV
  have one (u:K[X]) :
    (∑ c∈Mi.M K r, ∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),
     rowphase ψ θ u c w (G*U,t)*conj (rowphase ψ θ u c w (G*V,s))) =
    Mi.E ψ D (u*(θ*Z)) * cfreq ψ r D Z := by
    rw [cfreq,mul_sum,sum_filter]
    apply sum_congr rfl;intro c hc
    by_cases g:IsCoprime c D
    · rw [if_pos g]
      simp_rw [pair_phase ψ ha hn G U V θ t s u c _ hG hU hV,
        if_pos (show IsCoprime c (G*U*V) from g)]
      rw [←mul_sum]
      congr 1
      have h1 : IsCoprime (G*U) c := g.symm.of_isCoprime_of_dvd_left (dvd_mul_right _ _)
      have h2 : IsCoprime (G*V) c := g.symm.of_isCoprime_of_dvd_left ⟨U,by dsimp [D]; ring⟩
      have he := residue_numerator ψ c D _ Z (Mi.miff.mp hc).1.ne_zero g.symm (pair_congr G U V t s c h1 h2)
      simpa only [(Mi.miff.mp hc).2] using he
    · simp only [pair_phase ψ ha hn G U V θ t s u c _ hG hU hV, if_neg g,if_neg (show ¬IsCoprime c (G*U*V) from g), sum_const_zero]
  unfold pairIntegral
  simp_rw [one]
  rw [←sum_mul,avg_window ψ ha hn hne D (θ*Z) hD j]
  split <;> simp [D,Z, *]
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.PairDiagonal4
namespace BreachPort
section
-- PairDiagonal4
open Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace Score4DSW
open DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
lemma wt_le (f:K[X]→ℂ) (b:K→ℂ) (H:ℕ) (ds:Multiset ℕ)
    (hf:∀z,‖f z‖≤1) (hb:∀z,‖b z‖≤1) (A t:K[X]) : ‖wtA f b H ds (A,t)‖≤1 := by
  have hw (m:Multiset K[X]) : ‖(m.map f).prod‖≤1 := by
    induction m using Multiset.induction_on with
    | empty=>simp
    | cons p m ih=>simpa only [Multiset.map_cons,Multiset.prod_cons,norm_mul] using mul_le_one₀ (hf p) (norm_nonneg _) ih
  unfold wtA rowweight
  split_ifs <;> simp only [norm_zero, zero_le_one, norm_mul, Seat6PrimitiveRow.W] <;> exact mul_le_one₀ (hw _) (norm_nonneg _) (hb _)
lemma wt_coprime (f:K[X]→ℂ) (b:K→ℂ) (H:ℕ) (ds:Multiset ℕ) (A t:K[X])
    (hn:wtA f b H ds (A,t)≠0) : IsCoprime t A ∧ Seat6PrimitiveRow.dt A=ds := by
  unfold wtA rowweight at hn
  split_ifs at hn with h hh <;> first | exact ⟨hh.1,hh.2.2⟩ | contradiction

lemma rowphase_one (ψ:K→ℂ) (hn:∀x,‖ψ x‖=1) (θ u c w:K[X]) (x:K[X]×K[X]) :
    ‖rowphase ψ θ u c w x‖≤1 := by
  unfold rowphase
  split_ifs <;> simp [norm_mul,Mi.E,hn]

lemma pair_abs (ψ:K→ℂ) (hn:∀x,‖ψ x‖=1) (A B t s θ:K[X]) (r j:ℕ) :
    ‖pairIntegral ψ A B t s θ r j‖≤(Fintype.card K:ℝ)^j*(Fintype.card K:ℝ)^r*(Fintype.card K:ℝ)^r := by
  let q:ℝ:=Fintype.card K
  have H (u c:K[X]) :
     ‖∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),rowphase ψ θ u c w (A,t)*conj (rowphase ψ θ u c w (B,s))‖ ≤q^r := by
    calc _ ≤ ∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),‖rowphase ψ θ u c w (A,t)*conj (rowphase ψ θ u c w (B,s))‖ := norm_sum_le _ _
         _ ≤ ∑ _w∈(Mi.V K r).filter (fun w=>IsCoprime w c),(1:ℝ) := by
           apply sum_le_sum;intro w _
           rw [norm_mul,Complex.norm_conj];exact mul_le_one₀ (rowphase_one ψ hn _ _ _ _ _) (norm_nonneg _) (rowphase_one ψ hn _ _ _ _ _)
         _ ≤ ∑ _w∈Mi.V K r,(1:ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;norm_num)
         _ = _ := by simp [Mi.cardV,q]
  unfold pairIntegral
  calc _ ≤ ∑ u∈Mi.V K j,‖∑ c∈Mi.M K r,∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),rowphase ψ θ u c w (A,t)*conj (rowphase ψ θ u c w (B,s))‖ := norm_sum_le _ _
       _ ≤ ∑ _u∈Mi.V K j,∑ _c∈Mi.M K r,q^r := by
          apply sum_le_sum;intro u _
          exact (norm_sum_le _ _).trans (sum_le_sum (fun c _=>H u c))
       _ = _ := by simp [q,Mi.cardV,Mi.cardM,mul_assoc]

def wtPair (f:K[X]→ℂ) (β:K→ℂ) (H:ℕ) (ds:Multiset ℕ) (A B:K[X]) (p:K[X]×K[X]) :=
  wtA f β H ds (A,p.1)*conj (wtA f β H ds (B,p.2))

lemma wtPair_le (f:K[X]→ℂ) (β:K→ℂ) (H:ℕ) (ds:Multiset ℕ) (hf:∀z,‖f z‖≤1)
    (hb:∀z,‖β z‖≤1) (A B:K[X]) (p:K[X]×K[X]) : ‖wtPair f β H ds A B p‖≤1 := by
  unfold wtPair;rw [norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (wt_le f β H ds hf hb ..) (norm_nonneg _) (wt_le f β H ds hf hb ..)

theorem marked_pair_diag (ψ:K→ℂ) (hn:∀x,‖ψ x‖=1)
    (f:K[X]→ℂ) (β:K→ℂ) (hf:∀z,‖f z‖≤1) (hb:∀z,‖β z‖≤1) (ds:Multiset ℕ)
    (P B B' θ:K[X]) (H r j:ℕ) (hP:P.Monic) (hB:B.Monic) (hB':B'.Monic) (hd:B.natDegree=B'.natDegree) :
    let q:ℝ:=Fintype.card K
    ∑ p ∈ (Mi.V K H ×ˢ Mi.V K H).filter (fun p=>p.1*B'=p.2*B),
      ‖wtPair f β H ds (P*B) (P*B') p * pairIntegral ψ (P*B) (P*B') p.1 p.2 θ r j‖ ≤
      if B=B' then q^H*(q^j*q^r*q^r) else 0 := by
  intro q
  let T := q^j*q^r*q^r
  let W:=wtPair f β H ds (P*B) (P*B')
  have hT:0≤T:=by dsimp [T,q];positivity
  rw [sum_filter,sum_product]
  have hi (t s:K[X]) :
    (if t*B'=s*B then ‖W (t,s) * pairIntegral ψ (P*B) (P*B') t s θ r j‖ else 0) ≤
    (if B=B' ∧ t=s then T else 0) := by
    by_cases e:t*B'=s*B
    · rw [if_pos e];by_cases z:W (t,s)=0
      · rw [z,zero_mul,norm_zero];split_ifs <;> positivity
      · have hA : wtA f β H ds (P*B,t)≠0 := (mul_ne_zero_iff.mp z).1
        have hred := (wt_coprime _ _ _ _ _ _ hA).1.symm
        have cr : t*(P*B')=s*(P*B) := by linear_combination P*e
        have hh:=reduced_diag (P*B) (P*B') t s (hP.mul hB) (hP.mul hB')
           (by rw [natDegree_mul hP.ne_zero hB.ne_zero,natDegree_mul hP.ne_zero hB'.ne_zero,hd]) hred cr
        rw [if_pos ⟨mul_left_cancel₀ hP.ne_zero hh.1,hh.2⟩,norm_mul]
        exact (mul_le_mul_of_nonneg_right (wtPair_le f β H ds hf hb _ _ _) (norm_nonneg _)).trans (by rw [one_mul];exact pair_abs ψ hn ..)
    · rw [if_neg e];split_ifs <;> positivity
  calc _ ≤ ∑ t∈Mi.V K H,∑ s∈Mi.V K H,(if B=B'∧t=s then T else 0) :=
          sum_le_sum (fun t _=>sum_le_sum (fun s _=>hi t s))
       _ = _ := by
          by_cases h:B=B'
          · simp [h,Mi.cardV,T,q]
          · simp [h]
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.MarkedIntegral4
namespace BreachPort
section
-- MarkedIntegral4
open Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace Score4DSW
open DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]


def markedRow (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d:ℕ) (ds:Multiset ℕ) (P u c w:K[X]) :=
  ∑ x∈Mi.M K (a-d) ×ˢ Mi.V K H, wtA f β H ds (P*x.1,x.2) *
    rowphase ψ (X^(a-H)) u c w (P*x.1,x.2)

theorem expand_sq {ι:Type*} (s:Finset ι) (x:ι→ℂ) :
    ((‖∑ i∈s,x i‖^2:ℝ):ℂ)=∑ i∈s,∑ k∈s,x i*conj (x k) := by
  have h:=Complex.mul_conj' (∑ i∈s,x i)
  push_cast at h ⊢
  rw [←h,map_sum,Finset.sum_mul]
  apply sum_congr rfl;intro i _;rw [Finset.mul_sum]

def markedIntegral (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d r j:ℕ) (ds:Multiset ℕ) (P:K[X]) : ℝ :=
  ∑ u∈Mi.V K j, ∑ c∈Mi.M K r, ∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),
    ‖markedRow ψ f β a H d ds P u c w‖^2

theorem marked_integral_expand (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d r j:ℕ) (ds:Multiset ℕ) (P:K[X]) :
  (markedIntegral ψ f β a H d r j ds P:ℂ) =
  ∑ B∈Mi.M K (a-d),∑ C∈Mi.M K (a-d),∑ p∈Mi.V K H ×ˢ Mi.V K H,
    wtPair f β H ds (P*B) (P*C) p * pairIntegral ψ (P*B) (P*C) p.1 p.2 (X^(a-H)) r j := by
  classical
  let V:=Mi.V K H
  let M:=Mi.M K (a-d)
  let T:=M ×ˢ V
  let UV:=Mi.V K j
  let CM:=Mi.M K r
  let W:=fun c:K[X]=>(Mi.V K r).filter (fun w=>IsCoprime w c)
  let A:=fun x:K[X]×K[X]=>(P*x.1,x.2)
  let F:=fun (x y:K[X]×K[X]) (u c w:K[X])=>
    wtPair f β H ds (A x).1 (A y).1 (x.2,y.2) *
      (rowphase ψ (X^(a-H)) u c w (A x) * conj (rowphase ψ (X^(a-H)) u c w (A y)))
  have h (u c w:K[X]) :
    ((‖markedRow ψ f β a H d ds P u c w‖^2:ℝ):ℂ) = ∑ x∈T,∑ y∈T,F x y u c w := by
    unfold markedRow
    rw [expand_sq]
    apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
    dsimp [F,A,wtPair];rw [map_mul];ring
  have z (x y:K[X]×K[X]) : (∑ u∈UV,∑ c∈CM,∑ w∈W c,F x y u c w)=
    wtPair f β H ds (A x).1 (A y).1 (x.2,y.2) * pairIntegral ψ (A x).1 (A y).1 x.2 y.2 (X^(a-H)) r j := by
    dsimp [F,A,pairIntegral,UV,CM,W];simp_rw [mul_sum]
  unfold markedIntegral
  simp only [Complex.ofReal_sum]
  simp_rw [h]
  change (∑ u∈UV,∑ c∈CM,∑ w∈W c,∑ x∈T,∑ y∈T,F x y u c w)=_
  simp_rw [sum_comm (s:=W _) (t:=T)]
  simp_rw [sum_comm (s:=CM) (t:=T)]
  simp_rw [sum_comm (s:=UV) (t:=T)]
  simp_rw [z]
  dsimp only [T,A]
  simp_rw [sum_product]
  apply sum_congr rfl;intro B _
  rw [sum_comm]
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedRows6
namespace BreachPort
section
-- LongMarkedRows6
open Finset Polynomial UniqueFactorizationMonoid
noncomputable section
namespace Seat6Long
open Seat6PrimitiveRow DSWWeak
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
lemma den_real (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (ds:Multiset ℕ) (u M w A:K[X]) (a H r:ℕ) (hm:M.Monic) (hd:M.natDegree=r) :
    den ψ f b ds u M w A a H r =
      ∑ t∈Mi.V K H, wtA f b H ds (A,t)*rowphase ψ (X^(a-H)) u M w (A,t) := by
  let G:=fun t:K[X]=>wtA f b H ds (A,t)*rowphase ψ (X^(a-H)) u M w (A,t)
  have he := add_sum_erase (Mi.V K H) G (Mi.memV.mpr (show (0:K[X]).degree<H by simp))
  calc
    _ = ∑ t∈(Mi.V K H).erase 0,G t := by
      apply sum_congr rfl; intro t ht
      simp only [G,wtA,(mem_erase.mp ht).1,ite_false,term,rowweight,rowphase,inverse_selection A M r hm hd]
      by_cases h:IsCoprime t A <;> by_cases h':Squarefree A ∧ dt A=ds <;> by_cases h'':IsCoprime A M <;>simp [h,h',h'',mul_assoc]
    _ = _ := by simpa [G,wtA] using he
theorem markedRow_as_den (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (ds:Multiset ℕ) (u M w P:K[X]) (a H r d:ℕ)
    (hm:M.Monic) (hr:M.natDegree=r) (hp:P.Monic) (hd:P.natDegree=d) (hda:d≤a) :
    Score4DSW.markedRow ψ f b a H d ds P u M w =
    ∑ A∈(Mi.M K a).filter (fun A=>P∣A),den ψ f b ds u M w A a H r := by
  unfold Score4DSW.markedRow;rw [sum_product]
  apply sum_bij (fun B h=>P*B)
  · intro B hB; obtain ⟨hBm,hBd⟩:=Mi.miff.mp hB
    exact mem_filter.mpr ⟨Mi.miff.mpr ⟨hp.mul hBm,by rw [natDegree_mul hp.ne_zero hBm.ne_zero,hd,hBd];omega⟩,dvd_mul_right ..⟩
  · intro B _ C _ he;exact mul_left_cancel₀ hp.ne_zero he
  · intro A hA;obtain ⟨hA,B,rfl⟩:=mem_filter.mp hA
    obtain ⟨hm,hdeg⟩:=Mi.miff.mp hA;have hb:=hp.of_mul_monic_left hm
    refine ⟨B,Mi.miff.mpr ⟨hb,?_⟩,rfl⟩; rw [natDegree_mul hp.ne_zero hb.ne_zero,hd] at hdeg;omega
  · intro B _;exact (den_real ψ f b ds u M w (P*B) a H r hm hr).symm
lemma sum_norm_den (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (hf:∀P,‖f P‖≤1) (b:K→ℂ) (hb:∀x,‖b x‖≤1) (ds:Multiset ℕ) (u M w:K[X]) (a H r k:ℕ)
    (hm:M.Monic) (hr:M.natDegree=r) (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hH:0<H) (hHa:H≤a) (hk:0<k) :
    ∑ A∈Mi.M K a,‖den ψ f b ds u M w A a H r‖ ≤
      (Fintype.card K:ℝ)*H*((Fintype.card K:ℝ)^(a+1)*cap u a H r k) := by
  have h:=sum_local_to_layers ψ ha hn hnt f b hb ds u M w a H r hH (fun _=>True)
  simp only [sum_filter,ite_true] at h
  refine h.trans ((sum_le_sum fun γ _=>sum_le_sum fun v hv=>all_layer ψ ha hn hnt f hf ds u M w a H r v k γ hm hr hw0 hw
    (mem_range.mp hv) hHa hk).trans (le_of_eq ?_))
  simp;ring
theorem marked_sup (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (hf:∀P,‖f P‖≤1) (b:K→ℂ) (hb:∀x,‖b x‖≤1) (ds:Multiset ℕ) (u M w P:K[X]) (a H r d k:ℕ)
    (hm:M.Monic) (hr:M.natDegree=r) (hp:P.Monic) (hd:P.natDegree=d) (hp':Prime P) (hl:a-H<d) (hda:d≤a)
    (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hH:0<H) (hHa:H≤a) (hk:0<k) :
    ‖Score4DSW.markedRow ψ f b a H d ds P u M w‖ ≤
      (Fintype.card K:ℝ)*H*(2*((Fintype.card K:ℝ)^H*cap u a H r k)) := by
  rw [markedRow_as_den ψ f b ds u M w P a H r d hm hr hp hd hda]
  refine (norm_sum_le _ _).trans ((sum_local_to_layers ψ ha hn hnt f b hb ds u M w a H r hH (fun A=>P∣A)).trans ?_)
  refine (sum_le_sum fun γ _=>sum_le_sum fun v hv=>prime_layer ψ ha hn hnt f hf ds u M w P a H r v k γ hm hr hp hp'
    (hd.symm ▸ hl) hw0 hw (mem_range.mp hv) hHa hk).trans (le_of_eq ?_)
  simp;ring
end Seat6Long
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedTotal6
namespace BreachPort
section
-- LongMarkedTotal6
open Finset Polynomial UniqueFactorizationMonoid
noncomputable section
namespace Seat6Long
open Seat6PrimitiveRow
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem long_total (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (hf:∀P,‖f P‖≤1) (b:K→ℂ) (hb:∀x,‖b x‖≤1) (ds:Multiset ℕ) (u M w:K[X]) (a H r k:ℕ)
    (hm:M.Monic) (hr:M.natDegree=r) (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hH:0<H) (hHa:H≤a) (hk:0<k)
    (T:Finset K[X]) (hT:∀P∈T,P.Monic ∧ Prime P ∧ P.natDegree≤a) :
    ∑ P∈T,‖Score4DSW.markedRow ψ f b a H P.natDegree ds P u M w‖ ≤
      ds.card*((Fintype.card K:ℝ)*H*((Fintype.card K:ℝ)^(a+1)*cap u a H r k)) := by
  let D:=fun A=>‖den ψ f b ds u M w A a H r‖
  have hrow (P) (hp:P∈T) : ‖Score4DSW.markedRow ψ f b a H P.natDegree ds P u M w‖ ≤
      ∑ A∈Mi.M K a, if P∣A then D A else 0 := by
    rw [←sum_filter,markedRow_as_den ψ f b ds u M w P a H r _ hm hr (hT P hp).1 rfl (hT P hp).2.2]
    exact norm_sum_le _ _
  refine (sum_le_sum hrow).trans ?_
  rw [sum_comm]
  calc _ ≤ ∑ A∈Mi.M K a, (ds.card:ℝ)*D A := by
         apply sum_le_sum;intro A hA
         by_cases hd:dt A=ds
         · have hsub:(T.filter fun P=>P∣A) ⊆ (normalizedFactors A).toFinset := by
             intro P hp;obtain ⟨hmem,hdiv⟩:=mem_filter.mp hp
             exact Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff (Mi.miff.mp hA).1.ne_zero).mpr
               ⟨(hT P hmem).2.1.irreducible,(hT P hmem).1,hdiv⟩)
           have hfac:(normalizedFactors A).toFinset.card≤ds.card := by
             rw [←hd,dt,Multiset.card_map,Multiset.card_toFinset]
             exact Multiset.card_le_card (Multiset.dedup_le _)
           rw [←sum_filter,Finset.sum_const,nsmul_eq_mul]
           apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
           exact_mod_cast (card_le_card hsub).trans hfac
         · have hv:D A=0 := by simp [D,den,term,hd]
           simp [hv]
       _ = (ds.card:ℝ)*∑ A∈Mi.M K a,D A := (Finset.mul_sum ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_left (sum_norm_den ψ ha hn hnt f hf b hb ds u M w a H r k hm hr hw0 hw hH hHa hk) (by positivity)
end Seat6Long
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.PairVisible4
namespace BreachPort
section
-- PairVisible4
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma window_nonzero (G U V t s:K[X]) (a H b j:ℕ)
    (hG:G.Monic) (hU:U.Monic) (hV:V.Monic) (hgd:G.natDegree+b=a)
    (hu:U.natDegree=b) (hv:V.natDegree=b) (hHa:H≤a) (hp:0<H)
    (ht:t∈Mi.V K H) (hs:s∈Mi.V K H) (hZ:t*V-s*U≠0) :
    window (G*U*V) (X^(a-H)*(t*V-s*U)) j ↔ (t*V-s*U).natDegree+j < H+b := by
  let Z := t*V-s*U
  let D := G*U*V
  have hD : D.Monic := (hG.mul hU).mul hV
  have hm : ∀p∈Mi.V K H,p.natDegree<H := by
    intro p hx;by_cases h:p=0
    · simpa [h] using hp
    · exact (natDegree_lt_iff_degree_lt h).mpr (Mi.memV.mp hx)
  have hz : Z.natDegree<H+b := by
    apply (natDegree_sub_le _ _).trans_lt
    apply max_lt
    · exact natDegree_mul_le.trans_lt (by have := hm t ht; omega)
    · exact natDegree_mul_le.trans_lt (by have := hm s hs; omega)
  have hdn : D.natDegree=a+b := by dsimp [D]; rw [natDegree_mul (mul_ne_zero hG.ne_zero hU.ne_zero) hV.ne_zero,natDegree_mul hG.ne_zero hU.ne_zero];omega
  have hNZ : X^(a-H)*Z≠0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hZ
  have hsc : (X^(a-H)*Z).natDegree=a-H+Z.natDegree := by simpa only [Z,add_comm] using natDegree_X_pow_mul (a-H) hZ
  have hlt : (X^(a-H)*Z).degree<D.degree := by
    rw [degree_eq_natDegree hD.ne_zero]
    exact (natDegree_lt_iff_degree_lt hNZ).mp (by omega)
  change window D (X^(a-H)*Z) j ↔ Z.natDegree+j<H+b
  rw [window,(Polynomial.mod_eq_self_iff hD.ne_zero).mpr hlt,or_iff_right hNZ,hsc,hdn]
  omega

def visPairs (G U V : K[X]) (a H j:ℕ) :=
   (Mi.V K H ×ˢ Mi.V K H).filter (fun p=>p.1*V-p.2*U ≠0 ∧
      window (G*U*V) (X^(a-H)*(p.1*V-p.2*U)) j)



theorem vis_card_mul (G U V:K[X]) (a H b j:ℕ)
    (hG:G.Monic) (hU:U.Monic) (hV:V.Monic) (hgd:G.natDegree+b=a)
    (hu:U.natDegree=b) (hv:V.natDegree=b) (hHa:H≤a) (hb:b<H) (hcop:IsCoprime U V) :
    (visPairs G U V a H j).card*(Fintype.card K)^j ≤ (Fintype.card K)^(2*H) := by
  let W := fun (k : ℕ) (P:K[X])=>P=0 ∨ P.natDegree<k
  let S := {p:K[X]×K[X]| W H p.1 ∧ W H p.2 ∧ p.1*V-p.2*U≠0 ∧ W (H+b-j) (p.1*V-p.2*U)}
  have hF := nonzero_fiber_bound K b H j U V hb hU hV hu hv hcop
  have hf : S.Finite ∧ S.ncard ≤ (Fintype.card K)^(2*H-j) := hF
  have mm (x:K[X]) (hx:x∈Mi.V K H) : W H x := by
    by_cases he:x=0
    · exact Or.inl he
    · exact Or.inr ((natDegree_lt_iff_degree_lt he).mpr (Mi.memV.mp hx))
  have h1 (p:K[X]×K[X]) (h:p∈visPairs G U V a H j) : (p.1*V-p.2*U).natDegree+j<H+b := by
    obtain ⟨hf,hz,hw⟩:=mem_filter.mp h
    obtain ⟨hx,hy⟩:=mem_product.mp hf
    exact (window_nonzero G U V p.1 p.2 a H b j hG hU hV hgd hu hv hHa (by omega) hx hy hz).mp hw
  by_cases hj:H+b≤j
  · have he : visPairs G U V a H j=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp; have := h1 p hp;omega
    simp [he]
  · have hsub : (visPairs G U V a H j : Set (K[X]×K[X])) ⊆ S := by
      intro p hp
      obtain ⟨hm,hz,hw⟩:=mem_filter.mp hp
      obtain ⟨hx,hy⟩:=mem_product.mp hm
      exact ⟨mm _ hx,mm _ hy,hz,Or.inr (by have := h1 p hp;omega)⟩
    have hle := (Set.ncard_le_ncard hsub hf.1).trans hf.2
    rw [Set.ncard_coe_finset] at hle
    calc _ ≤ (Fintype.card K)^(2*H-j)*(Fintype.card K)^j := Nat.mul_le_mul_right _ hle
         _ = (Fintype.card K)^(2*H) := by rw [←pow_add];congr 1;omega
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.PairMass4
namespace BreachPort
section
-- PairMass4
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma factor_two_budget (G U V:K[X]) (hG:G.Monic) (hU:U.Monic) (hV:V.Monic) :
    (normalizedFactors (G*U*V)).toFinset.card ≤
      (normalizedFactors (G*U)).card+(normalizedFactors (G*V)).card := by
  have h0 : (normalizedFactors (G*U*V)).toFinset.card ≤ (normalizedFactors (G*U*V)).card := by
    simpa only [Multiset.card_toFinset] using Multiset.card_le_card (Multiset.dedup_le (normalizedFactors (G*U*V)))
  apply h0.trans
  rw [normalizedFactors_mul (mul_ne_zero hG.ne_zero hU.ne_zero) hV.ne_zero,normalizedFactors_mul hG.ne_zero hV.ne_zero]
  simp only [Multiset.card_add]
  omega




theorem pair_off_mass (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (hne:∃ x,ψ x≠1) (G U V:K[X]) (a H b r j k m:ℕ)
    (hG:G.Monic) (hU:U.Monic) (hV:V.Monic) (hgd:G.natDegree+b=a)
    (hu:U.natDegree=b) (hv:V.natDegree=b) (hHa:H≤a) (hb:b<H) (hcop:IsCoprime U V)
    (hk:0<k) (hm:(normalizedFactors (G*U*V)).toFinset.card≤ m)
    (weight:K[X]×K[X]→ℂ) (hwt:∀t s,‖weight (t,s)‖≤1) :
    let q:ℝ:=Fintype.card K
    let τ:ℕ:=(H+b+1)^((Fintype.card K)^k)*2^((H+b)/k)
    ∑ p ∈ (Mi.V K H ×ˢ Mi.V K H).filter (fun p=>p.1*V-p.2*U≠0),
      ‖weight p * pairIntegral ψ (G*U) (G*V) p.1 p.2 (X^(a-H)) r j‖ ≤
       q^(2*H)*q^r*(2*τ)*primeConstant m := by
  intro q τ
  let D:=G*U*V
  let wt:=fun p:K[X]×K[X]=> ‖weight p * pairIntegral ψ (G*U) (G*V) p.1 p.2 (X^(a-H)) r j‖
  let B:=(Mi.V K H ×ˢ Mi.V K H).filter (fun p=>p.1*V-p.2*U≠0)
  let S:=visPairs G U V a H j
  have sub : S⊆B := by intro p hp;exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  have e : ∑ p∈B, wt p = ∑ p∈S,wt p := by
    symm;apply sum_subset sub;intro p hp hnp
    have hwin : ¬window D ((X^(a-H))*(p.1*V-p.2*U)) j :=
      fun h=>hnp (mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2,h⟩)
    dsimp only [wt]
    rw [pair_integral ψ ha hn hne G U V _ _ _ hG hU hV, if_neg hwin,mul_zero,norm_zero]
  have hD:D≠0 := ((hG.mul hU).mul hV).ne_zero
  have hq : 0≤q:=by dsimp [q]; positivity
  have hprime : 0≤primeConstant m:=tsum_nonneg (fun _=>by positivity)
  have hPt (p:K[X]×K[X]) (hp:p∈S) : wt p ≤ q^j*(q^r*(2*(τ:ℝ))*primeConstant m) := by
    obtain ⟨hpS,hZ,hwin⟩:=mem_filter.mp hp
    let Z:=p.1*V-p.2*U
    have hd : Z.natDegree ≤ H+b := by
      have hh:=(window_nonzero G U V p.1 p.2 a H b j hG hU hV hgd hu hv hHa (by omega) (mem_product.mp hpS).1 (mem_product.mp hpS).2 hZ).mp hwin
      dsimp [Z]; omega
    have hg : (Z.natDegree+1)^((Fintype.card K)^k)*2^(Z.natDegree/k) ≤ τ := by
      dsimp [τ]; apply Nat.mul_le_mul
      · exact Nat.pow_le_pow_left (by omega) _
      · exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right hd)
    have hh' := ramanujan_bound ψ ha hn hne D Z hD hZ r k m hk hm
    change ‖cfreq ψ r D Z‖≤q^r*(2*((Z.natDegree+1)^((Fintype.card K)^k)*2^(Z.natDegree/k):ℕ))*primeConstant m at hh'
    dsimp only [wt]
    rw [pair_integral ψ ha hn hne G U V _ _ _ hG hU hV,if_pos hwin,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_right (hwt p.1 p.2) (by positivity)).trans
    rw [one_mul]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
    refine hh'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq _)) hprime)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hg) (by norm_num)
  change (∑ p∈B,wt p) ≤ _
  rw [e]
  calc _ ≤ ∑ _p∈S, q^j*(q^r*(2*(τ:ℝ))*primeConstant m) := sum_le_sum hPt
       _ = ((S.card:ℝ)*q^j)*(q^r*(2*(τ:ℝ))*primeConstant m) := by simp [mul_assoc]
       _ ≤ q^(2*H)*(q^r*(2*(τ:ℝ))*primeConstant m) := by
         apply mul_le_mul_of_nonneg_right _ (by positivity)
         dsimp only [S,q]
         exact_mod_cast vis_card_mul G U V a H b j hG hU hV hgd hu hv hHa hb hcop
       _ = _ := by ring
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.PairCofactor4
namespace BreachPort
section
-- PairCofactor4
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]



theorem marked_pair_off (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (hne:∃ x,ψ x≠1) (P B B':K[X]) (a H d r j k m:ℕ) (hd:d≤a) (hHa:H≤a) (hlong:a-H<d)
    (hP:P∈Mi.M K d) (hB:B∈Mi.M K (a-d)) (hB':B'∈Mi.M K (a-d)) (hk:0<k)
    (hm:(normalizedFactors (P*B)).card+(normalizedFactors (P*B')).card≤ m)
    (weight:K[X]×K[X]→ℂ) (hwt:∀t s,‖weight (t,s)‖≤1) :
    let q:ℝ:=Fintype.card K
    let τ:ℕ:=(H+(a-d)+1)^((Fintype.card K)^k)*2^((H+(a-d))/k)
    ∑ p ∈ (Mi.V K H ×ˢ Mi.V K H).filter (fun p=>p.1*B'-p.2*B≠0),
      ‖weight p * pairIntegral ψ (P*B) (P*B') p.1 p.2 (X^(a-H)) r j‖ ≤
       q^(2*H)*q^r*(2*τ)*primeConstant m := by
  intro q τ
  obtain ⟨hPm,hpd⟩:=Mi.miff.mp hP
  obtain ⟨hBm,hbd⟩:=Mi.miff.mp hB
  obtain ⟨hB'm,hb'd⟩:=Mi.miff.mp hB'
  obtain ⟨F,U,V,hF,hU,hFU,hFV,hcop⟩ := Mi.factor B B' hBm
  have hV : V.Monic := hF.of_mul_monic_left (hFV ▸ hB'm)
  let b := U.natDegree
  have hdeg : F.natDegree+b=a-d := by dsimp [b];rw [←natDegree_mul hF.ne_zero hU.ne_zero,hFU,hbd]
  have hVd : V.natDegree=b := by
    have h:=natDegree_mul hF.ne_zero hV.ne_zero;rw [hFV,hb'd] at h;omega
  have eqA : P*F*U=P*B := by rw [mul_assoc,hFU]
  have eqB : P*F*V=P*B' := by rw [mul_assoc,hFV]
  have cap := factor_two_budget (P*F) U V (hPm.mul hF) hU hV
  rw [eqA,eqB] at cap
  have hFlt : b<H := by omega
  have hGd : (P*F).natDegree+b=a := by rw [natDegree_mul hPm.ne_zero hF.ne_zero,hpd];omega
  have he (p:K[X]×K[X]) : p.1*B'-p.2*B≠0 ↔ p.1*V-p.2*U≠0 := by
    rw [←hFU,←hFV,show p.1*(F*V)-p.2*(F*U)=F*(p.1*V-p.2*U) by ring,mul_ne_zero_iff]
    simp [hF.ne_zero]
  have hh:=pair_off_mass ψ ha hn hne (P*F) U V a H b r j k m (hPm.mul hF) hU hV hGd rfl hVd hHa hFlt hcop.symm hk (by rw [eqA];exact cap.trans hm) weight hwt
  rw [eqA,eqB] at hh
  simp only [he]
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (tsum_nonneg (fun _=>by positivity))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change ((H+b+1)^((Fintype.card K)^k)*2^((H+b)/k):ℕ) ≤ (τ:ℝ)
  exact_mod_cast (show (H+b+1)^((Fintype.card K)^k)*2^((H+b)/k)≤τ from
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (by omega))))
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.PairTotal4
namespace BreachPort
section
-- PairTotal4
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem pair_total (ψ : K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (hne:∃x,ψ x≠1) (f:K[X]→ℂ) (β:K→ℂ) (hf:∀x,‖f x‖≤1) (hb:∀x,‖β x‖≤1) (ds:Multiset ℕ)
    (P B B':K[X]) (a H d r j k:ℕ) (hd:d≤a) (hHa:H≤a) (hlong:a-H<d)
    (hP:P∈Mi.M K d) (hB:B∈Mi.M K (a-d)) (hB':B'∈Mi.M K (a-d)) (hk:0<k) :
    let q:ℝ:=Fintype.card K
    let τ:ℕ:=(H+(a-d)+1)^((Fintype.card K)^k)*2^((H+(a-d))/k)
    ∑ p∈Mi.V K H ×ˢ Mi.V K H, ‖wtPair f β H ds (P*B) (P*B') p *
       pairIntegral ψ (P*B) (P*B') p.1 p.2 (X^(a-H)) r j‖ ≤
    q^(2*H)*q^r*(2*τ)*primeConstant (2*ds.card) +
      (if B=B' then q^H*(q^j*q^r*q^r) else 0) := by
  intro q τ
  let U:=Mi.V K H ×ˢ Mi.V K H
  let W:=wtPair f β H ds (P*B) (P*B')
  let F:=fun p:K[X]×K[X]=>‖W p * pairIntegral ψ (P*B) (P*B') p.1 p.2 (X^(a-H)) r j‖
  let g:=fun p:K[X]×K[X]=>p.1*B'=p.2*B
  have diag:=marked_pair_diag ψ hn f β hf hb ds P B B' (X^(a-H)) H r j (Mi.miff.mp hP).1
    (Mi.miff.mp hB).1 (Mi.miff.mp hB').1 ((Mi.miff.mp hB).2.trans (Mi.miff.mp hB').2.symm)
  have hpnon : 0≤primeConstant (2*ds.card):=tsum_nonneg (fun _=>by positivity)
  change (∑p∈U,F p) ≤ _
  rw [←Finset.sum_filter_add_sum_filter_not U g F,add_comm]
  apply add_le_add _ diag
  have he : U.filter (fun p=>¬g p) = U.filter (fun p=>p.1*B'-p.2*B≠0) := by
    ext p;simp [g,sub_eq_zero]
  rw [he]
  by_cases htype : Seat6PrimitiveRow.dt (P*B)=ds ∧ Seat6PrimitiveRow.dt (P*B')=ds
  · have h1 := congrArg Multiset.card htype.1
    have h2 := congrArg Multiset.card htype.2
    simp only [Seat6PrimitiveRow.dt,Multiset.card_map] at h1 h2
    exact marked_pair_off ψ ha hn hne P B B' a H d r j k (2*ds.card) hd hHa hlong hP hB hB' hk (by omega)
      W (fun _ _=>wtPair_le f β H ds hf hb _ _ _)
  · have hz (p:K[X]×K[X]) : W p=0 := by
      by_contra hne
      have h0 := mul_ne_zero_iff.mp hne
      have h1 := (wt_coprime f β H ds (P*B) p.1 h0.1).2
      have h2 : wtA f β H ds (P*B',p.2) ≠ 0 := by
        intro hh;apply h0.2; simp [hh]
      exact htype ⟨h1,(wt_coprime _ _ _ _ _ _ h2).2⟩
    have hF (p:K[X]×K[X]) : F p=0 := by simp [F,hz]
    simp only [hF,sum_const_zero]
    positivity
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.LongMean4
namespace BreachPort
section
-- LongMean4
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem fixed_mark_bound (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (hne:∃x,ψ x≠1) (f:K[X]→ℂ) (β:K→ℂ) (hf:∀x,‖f x‖≤1) (hb:∀x,‖β x‖≤1) (ds:Multiset ℕ)
    (P:K[X]) (a H d r j k:ℕ) (hd:d≤a) (hHa:H≤a) (hlong:a-H<d) (hP:P∈Mi.M K d) (hk:0<k) :
    let q:ℝ:=Fintype.card K
    let τ:ℕ:=(H+(a-d)+1)^((Fintype.card K)^k)*2^((H+(a-d))/k)
    markedIntegral ψ f β a H d r j ds P ≤
      q^(a-d)*(q^(a-d)*(q^(2*H)*q^r*(2*τ)*primeConstant (2*ds.card)) + q^H*(q^j*q^r*q^r)) := by
  intro q τ
  let E:=markedIntegral ψ f β a H d r j ds P
  let L:=q^(2*H)*q^r*(2*(τ:ℝ))*primeConstant (2*ds.card)
  let I:=q^H*(q^j*q^r*q^r)
  let M:=Mi.M K (a-d)
  let V:=Mi.V K H ×ˢ Mi.V K H
  let F:=fun (B C:K[X]) (p:K[X]×K[X])=>wtPair f β H ds (P*B) (P*C) p *
    pairIntegral ψ (P*B) (P*C) p.1 p.2 (X^(a-H)) r j
  have hh : (E:ℂ)=∑ B∈M,∑ C∈M,∑ p∈V,F B C p := marked_integral_expand ψ f β a H d r j ds P
  have nonneg:E≥0 := by exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>sq_nonneg _)))
  have e : ‖(E:ℂ)‖=E := by simp [Complex.norm_real, abs_of_nonneg nonneg,Real.norm_of_nonneg nonneg]
  calc
    E = ‖∑ B∈M,∑ C∈M,∑ p∈V,F B C p‖ := by rw [←hh,e]
    _ ≤ ∑ B∈M,∑ C∈M,∑ p∈V, ‖F B C p‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro B _;exact (norm_sum_le _ _).trans (sum_le_sum (fun C _=>norm_sum_le _ _))
    _ ≤ ∑ B∈M,∑ C∈M, (L+if B=C then I else 0) :=
       sum_le_sum (fun B hB=>sum_le_sum (fun C hC=>pair_total ψ ha hn hne f β hf hb ds P B C a H d r j k hd hHa hlong hP hB hC hk))
    _ = q^(a-d)*(q^(a-d)*L+I) := by
      have ee (B:K[X]) (hB:B∈M) : (∑ C∈M,(L+if B=C then I else 0))=q^(a-d)*L+I := by
        rw [sum_add_distrib];simp [M,Mi.cardM,q,hB]
      rw [sum_congr rfl ee]
      simp [M,q,Mi.cardM];ring




theorem long_mean (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (hne:∃x,ψ x≠1) (f:K[X]→ℂ) (β:K→ℂ) (hf:∀x,‖f x‖≤1) (hb:∀x,‖β x‖≤1) (ds:Multiset ℕ)
    (Ps: Finset K[X]) (a H d r j k:ℕ) (hd:d≤a) (hHa:H≤a) (hlong:a-H<d) (hp:Ps⊆Mi.M K d) (hk:0<k) :
    let q:ℝ:=Fintype.card K
    let τ:ℕ:=(H+(a-d)+1)^((Fintype.card K)^k)*2^((H+(a-d))/k)
    (∑ P∈Ps, markedIntegral ψ f β a H d r j ds P)/q^(2*(a+H)+r+j) ≤
      (2*τ)*primeConstant (2*ds.card)/q^(d+j) + q^r/q^(a+H) := by
  intro q τ
  have hq:q>0 := by dsimp [q];exact_mod_cast Fintype.card_pos (α:=K)
  let C:ℝ:=(2*τ)*primeConstant (2*ds.card)
  let F:=q^(a-d)*(q^(a-d)*(q^(2*H)*q^r*C)+q^H*(q^j*q^r*q^r))
  have hc:0≤C:=mul_nonneg (by positivity) (tsum_nonneg (fun _=>by positivity))
  have hF:0≤F:=by dsimp only [F]; positivity
  have e : (∑ P∈Ps,markedIntegral ψ f β a H d r j ds P)≤q^d*F := by
    calc _ ≤ ∑ _P∈Ps,F := by
            apply sum_le_sum;intro P hP
            simpa only [F,C,mul_assoc] using fixed_mark_bound ψ ha hn hne f β hf hb ds P a H d r j k hd hHa hlong (hp hP) hk
         _ ≤ ∑ _P∈Mi.M K d,F := sum_le_sum_of_subset_of_nonneg hp (by intros;exact hF)
         _ = _ := by simp [Mi.cardM,q]
  apply (div_le_iff₀ (pow_pos hq _)).mpr
  apply e.trans
  change q^d*F ≤ (C/q^(d+j)+q^r/q^(a+H))*q^(2*(a+H)+r+j)
  have a1 : (q^(d+j))*q^(d+2*(a-d)+2*H+r) = q^(2*(a+H)+r+j) := by
    rw [←pow_add];congr 1;omega
  have a2 : q^(a+H)*q^(d+(a-d)+H+j+r)=q^(2*(a+H)+r+j) := by
    rw [←pow_add];congr 1;omega
  have main : C/q^(d+j)*q^(2*(a+H)+r+j)=C*q^(d+2*(a-d)+2*H+r) := by rw [←a1];field_simp
  have diag : q^r/q^(a+H)*q^(2*(a+H)+r+j)=q^r*q^(d+(a-d)+H+j+r) := by rw [←a2];field_simp
  dsimp only [F]
  rw [add_mul,main,diag]
  simp only [pow_add,pow_mul]
  exact le_of_eq (by ring)
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedFinalData
namespace BreachPort
section
-- SharedFinalData
open Finset Polynomial DSWWeak DSWStrong
namespace DSWSharedEnd
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def primes (K:Type) [Field K] [Fintype K] [DecidableEq K] (d:ℕ) :=
  (Mi.M K d).filter Irreducible
def degreeMoment (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d r j:ℕ) (ds:Multiset ℕ) : ℝ :=
    (∑ x∈Seat6Conclude.sample K r j,
     (∑ P∈primes K d, ‖Score4DSW.markedRow ψ f β a H d ds P x.1 x.2.1 x.2.2‖^2)^2) /
      (Fintype.card K:ℝ)^(4*(a+H)+r+j)
def degreeBound (long : Bool) (ψ:K→ℂ) (κ:ℝ) : Prop :=
  ∀ η:ℝ,0<η→η<1→∀ δ:ℝ,0<δ→∃ N:ℕ,∀ n≥N,∀ D:Datum K κ n,
   let t:=tauN D.a D.H D.r D.j
   let q:ℝ:=Fintype.card K
   D.ds.sum=D.a→D.j<t→∀j,D.j≤j→j<t→∀r∈win D.a D.H t j,∀e≤1,∀d∈D.ds,
    (if long then D.a-D.H<d else d≤D.a-D.H) →
    ∀F:K[X]→ℂ,(∀P,‖F P‖≤1) →
      q^((1-η)*(t:ℝ))*degreeMoment ψ F D.b D.a D.H d r (j+e) D.ds ≤
       q^(δ*(n:ℝ))*(1+q^(-(2*η*κ)*(n:ℝ))*Mstar ψ κ η n)
end
end DSWSharedEnd
end
end BreachPort

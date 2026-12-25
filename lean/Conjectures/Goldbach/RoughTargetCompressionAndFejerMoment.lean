import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

namespace ClackyTarget
open Finset Matrix
noncomputable section
def Y {n:ℕ} (z:Fin n→ℝ) : ℝ := ∑ i,z i^2
def Td {n:ℕ} (X:ℝ) (z:Fin n→ℝ) : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  fromBlocks 0 (Matrix.of fun i _=>z i) (Matrix.of fun _ j=>z j) (Matrix.of fun _ _=>X)
theorem det_nonzero (n:ℕ) (hn:1≤n) (X:ℝ) (z:Fin n→ℝ) (l:ℝ) (hl:l≠0) :
    (l • (1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ) - Td X z).det =
      l^(n-1)*(l^2-X*l-Y z) := by
  let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.of (fun i _=> -z i/l)
  let C : Matrix (Fin 1) (Fin n) ℝ := Matrix.of (fun _ j=> -z j/l)
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _=> (l-X)/l)
  have hblock : l • (1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ) - Td X z =
      l • fromBlocks 1 B C D := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp [Td,Matrix.one_apply]
    · simp [Td,B]; field_simp
    · simp [Td,C]; field_simp
    · have h : i=j := Subsingleton.elim _ _
      simp [Td,D,h]
      field_simp
  rw [hblock,det_smul,det_fromBlocks_one₁₁,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have hdet : (D-C*B).det = (l-X)/l-Y z/l^2 := by
    rw [Matrix.det_fin_one]
    simp [D,C,B,Matrix.mul_apply,Y,pow_two]

    rw [sum_div]
    apply sum_congr rfl
    intro i _
    field_simp
  rw [hdet,show n+1=(n-1)+2 by omega,pow_add]
  field_simp
theorem det_all (n:ℕ) (hn:1≤n) (X:ℝ) (z:Fin n→ℝ) (l:ℝ) :
    (l • (1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ) - Td X z).det =
      l^(n-1)*(l^2-X*l-Y z) := by
  let f : ℝ→ℝ := fun l=>(l • (1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ)-Td X z).det
  let g : ℝ→ℝ := fun l=>l^(n-1)*(l^2-X*l-Y z)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have he : IsClosed {x | f x=g x} := isClosed_eq hf hg
  have hsub : {0}ᶜ ⊆ {x | f x=g x} := by intro x hx; exact det_nonzero n hn X z x (by simpa using hx)
  have Hd : closure ({0}ᶜ : Set ℝ)=Set.univ := (dense_compl_singleton (0:ℝ)).closure_eq
  have H := closure_minimal hsub he
  rw [Hd] at H
  exact H (Set.mem_univ l)
theorem trace_td (n:ℕ) (X:ℝ) (z:Fin n→ℝ) : (Td X z).trace=X := by
  simp [Td,Matrix.trace,Fintype.sum_sum_type]
theorem trace_td_sq (n:ℕ) (X:ℝ) (z:Fin n→ℝ) :
    (Td X z*Td X z).trace=X^2+2*Y z := by
  simp [Td,fromBlocks_multiply,Matrix.trace,Fintype.sum_sum_type,Matrix.mul_apply,Y,pow_two]
  ring
theorem trace_td_four (n:ℕ) (X:ℝ) (z:Fin n→ℝ) :
    ((Td X z)^4).trace=X^4+4*X^2*Y z+2*(Y z)^2 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_two,pow_two]
  simp [Td,fromBlocks_multiply,Matrix.trace,Fintype.sum_sum_type,Matrix.mul_apply,Y,pow_two]
  rw [sum_add_distrib]
  ring_nf
  have h1 : (∑ i, z i^2*X^2)=(∑ i,z i^2)*X^2 := by rw [sum_mul]
  have h2 : (∑ i,X^2*z i^2)=X^2*(∑ i,z i^2) := by rw [mul_sum]
  have h3 : (∑ i,∑ j,z i^2*z j^2)=(∑ i,z i^2)^2 := by
    rw [pow_two,sum_mul_sum]
  rw [h1,h2,h3]
  ring
end
end ClackyTarget





namespace ClackyTarget
open Finset Matrix
noncomputable section
def L {n:ℕ} (X:ℝ) (z:Fin n→ℝ) := (|X|+Real.sqrt (X^2+4*Y z))/2
theorem Y_nonneg {n:ℕ} (z:Fin n→ℝ) : 0≤Y z := sum_nonneg (fun _ _=>sq_nonneg _)
theorem L_nonneg {n:ℕ} (X:ℝ) (z:Fin n→ℝ) : 0≤L X z := by unfold L; positivity
theorem L_eq {n:ℕ} (X:ℝ) (z:Fin n→ℝ) : (L X z)^2=|X| * L X z+Y z := by
  have H:=Real.sq_sqrt (show 0≤X^2+4*Y z by linarith [sq_nonneg X,Y_nonneg z])
  unfold L
  nlinarith [sq_abs X]
theorem quad_eq {n:ℕ} (X:ℝ) (z:Fin n→ℝ) (v:Fin n⊕Fin 1→ℝ) :
    (∑ i,v i*(Td X z).mulVec v i)=
      2*(v (Sum.inr 0))*(∑ i:Fin n,z i*v (Sum.inl i))+X*(v (Sum.inr 0))^2 := by
  simp [Td,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,pow_two]
  have H : (∑ i:Fin n, v (Sum.inl i)*(z i*v (Sum.inr 0))) = (∑ i:Fin n,z i*v (Sum.inl i))*v (Sum.inr 0) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  rw [H]
  ring
theorem norm_eq {n:ℕ} (v:Fin n⊕Fin 1→ℝ) :
    (∑ i,(v i)^2)=(∑ i:Fin n,(v (Sum.inl i))^2)+(v (Sum.inr 0))^2 := by
  simp [Fintype.sum_sum_type]
theorem bound_core {n:ℕ} (X:ℝ) (z u:Fin n→ℝ) (t:ℝ) :
    |2*t*(∑ i,z i*u i)+X*t^2|≤L X z*((∑ i,u i^2)+t^2) := by
  let l := L X z
  have hL : 0≤l := L_nonneg X z
  have hR : l^2=|X| * l+Y z := L_eq X z
  have hY:=Y_nonneg z
  by_cases h0:l=0
  · have hy0:Y z=0 := by rw [h0] at hR; nlinarith
    have hx0:X=0 := by
      have hh := congrArg (fun x:ℝ=>2*x) h0
      change 2*((|X|+Real.sqrt (X^2+4*Y z))/2)=2*0 at hh
      have hA:=abs_nonneg X
      have hS:=Real.sqrt_nonneg (X^2+4*Y z)
      have H: |X|=0 := by linarith
      exact abs_eq_zero.mp H
    have hz (i:Fin n):z i=0 := by
      have hle : z i^2≤Y z := single_le_sum (fun j (_:j∈univ)=>sq_nonneg (z j)) (mem_univ i)
      rw [hy0] at hle
      nlinarith [sq_nonneg (z i)]
    simp [hz,hx0]
    exact mul_nonneg (L_nonneg 0 z) (add_nonneg (sum_nonneg fun _ _=>sq_nonneg _) (sq_nonneg _))
  · have hl:0<l := lt_of_le_of_ne hL (Ne.symm h0)
    have H (s:ℝ) (hs:s^2=1) :
        0≤l^2*(∑ i,u i^2)+Y z*t^2-2*l*t*s*(∑ i,z i*u i) := by
      have H0 : 0≤∑ i,(l*u i-s*t*z i)^2 := sum_nonneg (fun _ _=>sq_nonneg _)
      convert H0 using 1
      unfold Y
      rw [mul_sum,sum_mul,mul_sum,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      nlinarith only [congrArg (fun x:ℝ=>x*t^2*z i^2) hs]
    have H1:=H 1 (by norm_num)
    have H2:=H (-1) (by norm_num)
    have hA1 : X≤|X| := le_abs_self X
    have hA2 : -X≤|X| := neg_le_abs X
    have ht : 0≤t^2 := sq_nonneg t
    have hM1:=mul_nonneg (sub_nonneg.mpr hA1) (mul_nonneg hl.le ht)
    have hM2:=mul_nonneg (sub_nonneg.mpr hA2) (mul_nonneg hl.le ht)
    have hR' := congrArg (fun x:ℝ=>x*t^2) hR
    apply abs_le.mpr
    constructor
    · apply (mul_le_mul_iff_right₀ hl).mp
      change l * -(l*((∑ i,u i^2)+t^2))≤l*(2*t*(∑ i,z i*u i)+X*t^2)
      nlinarith only [H2,hM2,hR']
    · apply (mul_le_mul_iff_right₀ hl).mp
      change l*(2*t*(∑ i,z i*u i)+X*t^2)≤l*(l*((∑ i,u i^2)+t^2))
      nlinarith only [H1,hM1,hR']
theorem rayleigh_bound {n:ℕ} (X:ℝ) (z:Fin n→ℝ) (v:Fin n⊕Fin 1→ℝ) :
    |∑ i,v i*(Td X z).mulVec v i|≤L X z*∑ i,(v i)^2 := by
  rw [quad_eq,norm_eq]
  exact bound_core X z (fun i=>v (Sum.inl i)) (v (Sum.inr 0))
end
end ClackyTarget



namespace ClackyTarget
open Finset Matrix
noncomputable section
theorem rayleigh_sharp (n:ℕ) (X:ℝ) (z:Fin n→ℝ) :
    ∃ v:Fin n⊕Fin 1→ℝ, (∑ i,(v i)^2)=1 ∧
      |∑ i,v i*(Td X z).mulVec v i|=L X z := by
  let l := L X z
  have hl0:0≤l:=L_nonneg X z
  have hEq:l^2=|X| * l+Y z := L_eq X z
  have hy:=Y_nonneg z
  by_cases h0:l=0
  · have hx : X=0 := by
      have H := congrArg (fun x:ℝ=>2*x) h0
      change 2*((|X|+Real.sqrt (X^2+4*Y z))/2)=2*0 at H
      exact abs_eq_zero.mp (show |X|=0 by linarith [abs_nonneg X,Real.sqrt_nonneg (X^2+4*Y z)])
    let v : Fin n⊕Fin 1→ℝ := Sum.elim (fun _=>0) (fun _=>1)
    refine ⟨v,?_,?_⟩
    · simp [v]
    · rw [quad_eq]
      simp [v,hx]
      have hz : L X z=0 := h0
      simpa [hx] using hz.symm
  · have hl:0<l := lt_of_le_of_ne hl0 (Ne.symm h0)
    let s := Real.sqrt (Y z+l^2)
    have hS : s^2=Y z+l^2 := Real.sq_sqrt (by positivity)
    have hs : 0<s := Real.sqrt_pos.mpr (by positivity)
    have hs0:s≠0:=hs.ne'
    let e:ℝ := if X<0 then -1 else 1
    have he2:e^2=1 := by dsimp [e]; split_ifs <;> norm_num
    have heAbs:|e|=1 := by dsimp [e]; split_ifs <;> norm_num
    have heX:X=e*|X| := by
      dsimp [e]
      split_ifs with h
      · rw [abs_of_neg h]; ring
      · rw [abs_of_nonneg (le_of_not_gt h)]; ring
    let v : Fin n⊕Fin 1→ℝ := Sum.elim (fun i=>z i/s) (fun _=>e*l/s)
    have hNorm : (∑ i:Fin n,(z i/s)^2)=Y z/s^2 := by simp [div_pow,Y,sum_div]
    have hDot : (∑ i:Fin n,z i*(z i/s))=Y z/s := by
      rw [Y,sum_div]
      apply sum_congr rfl
      intro i _
      ring
    refine ⟨v,?_,?_⟩
    · rw [norm_eq]
      change (∑ i:Fin n,(z i/s)^2)+(e*l/s)^2=1
      rw [hNorm,div_pow,mul_pow,he2,one_mul,←add_div,←hS,div_self (pow_ne_zero _ hs0)]
    · rw [quad_eq]
      change |2*(e*l/s)*(∑ i:Fin n,z i*(z i/s))+X*(e*l/s)^2|=l
      rw [hDot]
      have H : 2*(e*l/s)*(Y z/s)+X*(e*l/s)^2=e*l := by
        rw [heX,div_pow,mul_pow,he2,one_mul]
        field_simp
        nlinarith only [congrArg (fun x:ℝ=>e*x) hS,congrArg (fun x:ℝ=>e*x) hEq]
      rw [H,abs_mul,heAbs,abs_of_nonneg hl0,one_mul]
end
end ClackyTarget


open scoped BigOperators
open Finset
namespace TargetFejer

theorem symmetric_int_sum {R : Type*} [AddCommMonoid R] (f : ℤ→R) (t : ℕ) :
    ∑ k ∈ Ioo (-((t+1:ℕ):ℤ)) ((t+1:ℕ):ℤ), f k =
      f 0 + ∑ k ∈ range t, (f ((k:ℤ)+1)+f (-((k:ℤ)+1))) := by
  induction t with
  | zero =>
    have h : Ioo (-((1:ℕ):ℤ)) ((1:ℕ):ℤ) = {0} := by
      ext k
      simp only [mem_Ioo,mem_singleton,Nat.cast_one]
      omega
    rw [show (0+1:ℕ)=1 by rfl,h]
    simp
  | succ n ih =>
    have h : Ioo (-((n+1+1:ℕ):ℤ)) ((n+1+1:ℕ):ℤ) =
        insert ((n:ℤ)+1) (insert (-((n:ℤ)+1)) (Ioo (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ))) := by
      ext k
      simp only [mem_Ioo,mem_insert,Nat.cast_add,Nat.cast_one]
      omega
    have h1 : -((n:ℤ)+1) ∉ Ioo (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ) := by
      simp only [mem_Ioo,Nat.cast_add,Nat.cast_one]
      omega
    have h2 : (n:ℤ)+1 ∉ insert (-((n:ℤ)+1)) (Ioo (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ)) := by
      simp only [mem_insert,mem_Ioo,Nat.cast_add,Nat.cast_one]
      omega
    rw [h,sum_insert h2,sum_insert h1,ih,sum_range_succ]
    ac_rfl

theorem unit_conj_pow (z : ℂ) (hz : ‖z‖=1) (a b : ℕ) (hab : b≤a) :
    z^a * starRingEnd ℂ (z^b) = z^(a-b) := by
  have hunit : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    norm_num
  rw [show a=a-b+b by omega,pow_add,map_pow,mul_assoc,←mul_pow,hunit,one_pow,mul_one]
  simp

theorem unit_pair_re (z : ℂ) (hz : ‖z‖=1) (N k : ℕ) (hk:k≤N) :
    (z^(N+k)).re+(z^(N-k)).re = 2*(z^N).re*(z^k).re := by
  rw [pow_add,←unit_conj_pow z hz N k hk]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem fejer_normSq (z : ℂ) (hz:‖z‖=1) (d : ℕ) :
    Complex.normSq (∑ j ∈ range d, z^j) =
      (d:ℝ)+2*∑ k ∈ range d, ((d:ℝ)-1-(k:ℝ))*(z^(k+1)).re := by
  induction d with
  | zero=>simp
  | succ d ih=>
    have hpow : Complex.normSq (z^d)=1 := by
      rw [Complex.normSq_eq_norm_sq,norm_pow,hz,one_pow]
      norm_num
    have hcross : (z^d * starRingEnd ℂ (∑ j ∈ range d,z^j)).re =
        ∑ k ∈ range d,(z^(k+1)).re := by
      rw [map_sum,Finset.mul_sum,Complex.re_sum]
      calc
        _ = ∑ j ∈ range d,(z^(d-j)).re := by
          apply sum_congr rfl
          intro j hj
          rw [unit_conj_pow z hz d j (Nat.le_of_lt (mem_range.mp hj))]
        _ = ∑ j ∈ range d,(z^(d-1-j+1)).re := by
          apply sum_congr rfl
          intro j hj
          congr 2
          have :=mem_range.mp hj
          omega
        _ = _ := sum_range_reflect (fun j=>(z^(j+1)).re) d
    rw [sum_range_succ,add_comm (∑ j ∈ range d,z^j),Complex.normSq_add,hpow,hcross,ih]
    rw [sum_range_succ]
    push_cast
    have hsum : ∑ x ∈ range d, ((d:ℝ)+1-1-(x:ℝ))*(z^(x+1)).re =
      (∑ x ∈ range d, ((d:ℝ)-1-(x:ℝ))*(z^(x+1)).re)+∑ x ∈ range d,(z^(x+1)).re := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      ring
    rw [hsum]
    ring

theorem fejer_nonneg (z : ℂ) (hz:‖z‖=1) (d : ℕ) (hd:0<d) :
    0≤1+2*∑ k ∈ range (d-1), (1-((k:ℝ)+1)/(d:ℝ))*(z^(k+1)).re := by
  have hh:=Complex.normSq_nonneg (∑ j ∈ range d,z^j)
  rw [fejer_normSq z hz d] at hh
  have hds : d=(d-1)+1:=by omega
  have hcast : ((d-1:ℕ):ℝ)=(d:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
  have hsum : (∑ k ∈ range d, ((d:ℝ)-1-(k:ℝ))*(z^(k+1)).re) =
      ∑ k ∈ range (d-1), ((d:ℝ)-1-(k:ℝ))*(z^(k+1)).re := by
    conv_lhs => rw [hds]
    -- Only the range should be changed; normalize the cast back.
    rw [sum_range_succ]
    rw [←hds,hcast]
    ring
  rw [hsum] at hh
  have hdR : 0<(d:ℝ):=by exact_mod_cast hd
  have hsum' : (d:ℝ)*(∑ k ∈ range (d-1),(1-((k:ℝ)+1)/(d:ℝ))*(z^(k+1)).re) =
      ∑ k ∈ range (d-1),((d:ℝ)-1-(k:ℝ))*(z^(k+1)).re := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    field_simp; ring
  rw [←hsum'] at hh
  have hmul : 0≤(d:ℝ)*(1+2*∑ k ∈ range (d-1),(1-((k:ℝ)+1)/(d:ℝ))*(z^(k+1)).re) := by linarith
  exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using hmul) hdR

theorem sum_succ_real (d : ℕ) :
    ∑ k ∈ range d, ((k:ℝ)+1) = (d:ℝ)*((d:ℝ)+1)/2 := by
  induction d with
  | zero=>simp
  | succ d ih=>rw [sum_range_succ,ih]; push_cast; ring

theorem sum_tri_real (d : ℕ) :
    ∑ k ∈ range d, ((d:ℝ)-((k:ℝ)+1))*((k:ℝ)+1) =
      (d:ℝ)*((d:ℝ)^2-1)/6 := by
  induction d with
  | zero=>simp
  | succ d ih=>
    rw [sum_range_succ]
    push_cast
    have hh : ∑ k ∈ range d, ((d:ℝ)+1-((k:ℝ)+1))*((k:ℝ)+1) =
        (∑ k ∈ range d, ((d:ℝ)-((k:ℝ)+1))*((k:ℝ)+1))+
          ∑ k ∈ range d,((k:ℝ)+1) := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      ring
    rw [hh,ih,sum_succ_real]
    ring

end TargetFejer


open scoped BigOperators
open Finset
namespace TargetFejer
noncomputable section

def weight (d : ℕ) (k : ℤ) : ℝ := 1-((|k|:ℤ):ℝ)/(d:ℝ)
def positiveWeight (d k : ℕ) : ℝ := 1-((k:ℝ)+1)/(d:ℝ)

theorem weight_pospart (d k : ℕ) :
    weight d ((k:ℤ)+1)=positiveWeight d k := by
  unfold weight positiveWeight
  rw [abs_of_nonneg (by omega : 0≤(k:ℤ)+1)]
  push_cast
  rfl

theorem weight_negpart (d k : ℕ) :
    weight d (-((k:ℤ)+1))=positiveWeight d k := by
  unfold weight
  rw [abs_neg,abs_of_nonneg (by omega : 0≤(k:ℤ)+1)]
  unfold positiveWeight
  push_cast
  rfl

theorem shifted_single (d N : ℕ) (hd:0<d) (hN:d≤N) (z : ℂ) (hz:‖z‖=1) :
    ∑ k ∈ Ioo (-(d:ℤ)) (d:ℤ),weight d k*(z^((N:ℤ)+k).toNat).re =
      (z^N).re*(1+2*∑ k ∈ range (d-1),positiveWeight d k*(z^(k+1)).re) := by
  let f : ℤ→ℝ := fun k=>weight d k*(z^((N:ℤ)+k).toNat).re
  have hh:=symmetric_int_sum f (d-1)
  rw [show d-1+1=d by omega] at hh
  change (∑ k ∈ Ioo (-(d:ℤ)) (d:ℤ),f k)=_ 
  rw [hh]
  have h0 : f 0=(z^N).re := by simp [f,weight]
  rw [h0]
  have hsum : ∑ k ∈ range (d-1), (f ((k:ℤ)+1)+f (-((k:ℤ)+1))) =
      2*(z^N).re*(∑ k ∈ range (d-1),positiveWeight d k*(z^(k+1)).re) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkk:k+1≤N := by have :=mem_range.mp hk; omega
    have hplus : ((N:ℤ)+((k:ℤ)+1)).toNat=N+(k+1):=by omega
    have hminus : ((N:ℤ)+(-((k:ℤ)+1))).toNat=N-(k+1):=by omega
    change weight d ((k:ℤ)+1)*(z^((N:ℤ)+((k:ℤ)+1)).toNat).re+
      weight d (-((k:ℤ)+1))*(z^((N:ℤ)+(-((k:ℤ)+1))).toNat).re = _
    rw [weight_pospart,weight_negpart,hplus,hminus,←mul_add,unit_pair_re z hz N (k+1) hkk]
    ring
  rw [hsum]
  ring

theorem positiveWeight_nonneg {d k : ℕ} (hd:0<d) (hk:k<d-1) :
    0≤positiveWeight d k := by
  have hR:0<(d:ℝ):=by exact_mod_cast hd
  have hK:((k:ℝ)+1)≤(d:ℝ):=by exact_mod_cast (show k+1≤d by omega)
  unfold positiveWeight
  rw [sub_nonneg]
  exact (div_le_iff₀ hR).mpr (by simpa using hK)

theorem sum_range_drop_zero (d : ℕ) (hd:0<d) (f:ℕ→ℝ) (hf:f (d-1)=0) :
    ∑ k ∈ range (d-1), f k = ∑ k ∈ range d, f k := by
  have he:d=d-1+1:=by omega
  conv_rhs => rw [he]
  rw [sum_range_succ,hf,add_zero]

theorem sum_weighted_positive (d : ℕ) (hd:0<d) :
    2*(∑ k ∈ range (d-1),positiveWeight d k*((k:ℝ)+1))=((d:ℝ)^2-1)/3 := by
  have hR:0<(d:ℝ):=by exact_mod_cast hd
  have hcast : ((d-1:ℕ):ℝ)=(d:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
  let f:ℕ→ℝ:=fun k=>((d:ℝ)-((k:ℝ)+1))*((k:ℝ)+1)
  have hz:f (d-1)=0 := by dsimp [f]; rw [hcast]; ring
  have hsum : ∑ k ∈ range (d-1),positiveWeight d k*((k:ℝ)+1) =
      (1/(d:ℝ))*(∑ k ∈ range (d-1), f k) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    unfold positiveWeight f
    field_simp
  rw [hsum,sum_range_drop_zero d hd f hz]
  change 2*(1/(d:ℝ)*(∑ k ∈ range d, ((d:ℝ)-((k:ℝ)+1))*((k:ℝ)+1)))=_
  rw [sum_tri_real]
  field_simp; ring

theorem weight_sum (d : ℕ) (hd:0<d) :
    ∑ k ∈ Ioo (-(d:ℤ)) (d:ℤ),weight d k=(d:ℝ) := by
  have hh:=symmetric_int_sum (weight d) (d-1)
  rw [show d-1+1=d by omega] at hh
  rw [hh,show weight d 0=1 by simp [weight]]
  have hsum : ∑ k ∈ range (d-1),(weight d ((k:ℤ)+1)+weight d (-((k:ℤ)+1))) =
      2*∑ k ∈ range (d-1), positiveWeight d k := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [weight_pospart,weight_negpart]
    ring
  rw [hsum]
  have hcast : ((d-1:ℕ):ℝ)=(d:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
  unfold positiveWeight
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,←sum_div,sum_succ_real,hcast]
  have hR : 0<(d:ℝ):=by exact_mod_cast hd
  field_simp; ring

theorem weight_nonneg (d : ℕ) (hd:0<d) (k : ℤ)
    (hk:k∈Ioo (-(d:ℤ)) (d:ℤ)) : 0≤weight d k := by
  have hR:0<(d:ℝ):=by exact_mod_cast hd
  have hk' : |k|≤(d:ℤ) := by
    have h:=mem_Ioo.mp hk
    rw [abs_le]
    exact ⟨h.1.le,h.2.le⟩
  unfold weight
  rw [sub_nonneg]
  apply (div_le_iff₀ hR).mpr
  simp only [one_mul]
  exact_mod_cast hk'

theorem exact_second :
    ∀ (d m : ℕ) (c : Fin m → ℝ) (lam : Fin m → ℂ),
      2 ≤ d → (∀ i : Fin m, 0 ≤ c i) → (∀ i : Fin m, ‖lam i‖ = 1) →
      let p : ℕ → ℝ := fun j => ∑ i : Fin m, c i * ((lam i) ^ j).re
      p 0 = (((d - 1 : ℕ) : ℝ)) ^ 2 →
      (∀ k ∈ Finset.Ioo 0 d, p k ≤ (k : ℝ)) →
      ∀ N : ℕ, d ≤ N →
        (∑ k ∈ Finset.Ioo (-(d : ℤ)) (d : ℤ),
          (1 - ((|k| : ℤ) : ℝ) / (d : ℝ)) * p ((N : ℤ) + k).toNat <
          (4 / 3 : ℝ) * (d : ℝ) ^ 2) ∧
        (∃ n : ℕ, |((n : ℤ) - (N : ℤ))| < (d : ℤ) ∧ p n < (4 / 3 : ℝ) * (d : ℝ)) := by
  classical
  intro d m c lam hd hc hlam p hp0 hp N hN
  have hd' : 0<d:=by omega
  let F (i:Fin m):ℝ:=1+2*∑ k ∈ range (d-1),positiveWeight d k*((lam i)^(k+1)).re
  have hF (i:Fin m):0≤F i:=fejer_nonneg (lam i) (hlam i) d hd'
  have hR (i:Fin m):((lam i)^N).re≤1 := by
    calc
      _ ≤ ‖(lam i)^N‖ := Complex.re_le_norm _
      _ = 1 := by rw [norm_pow,hlam i,one_pow]
  let A : ℝ := ∑ k ∈ Ioo (-(d:ℤ)) (d:ℤ), weight d k*p ((N:ℤ)+k).toNat
  have hA : A=∑ i, c i*((lam i)^N).re*F i := by
    dsimp [A,p]
    simp only [Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    calc
      _ = c i*(∑ k ∈ Ioo (-(d:ℤ)) (d:ℤ),weight d k*((lam i)^((N:ℤ)+k).toNat).re) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro k hk
        ring
      _ = _ := by rw [shifted_single d N hd' hN (lam i) (hlam i)]; dsimp [F]; ring
  have hupper : A≤∑ i,c i*F i := by
    rw [hA]
    apply sum_le_sum
    intro i hi
    have hp := mul_le_mul_of_nonneg_left (hR i) (hc i)
    have hh:=mul_le_mul_of_nonneg_right hp (hF i)
    simpa using hh
  have hFsum : (∑ i,c i*F i)=p 0+2*∑ k ∈ range (d-1),positiveWeight d k*p (k+1) := by
    dsimp [p,F]
    simp only [pow_zero,Complex.one_re,mul_one,mul_add,Finset.sum_add_distrib]
    congr 1
    calc
      _ = ∑ i, (2*∑ k ∈ range (d-1),positiveWeight d k*(c i*((lam i)^(k+1)).re)) := by
        apply sum_congr rfl
        intro i hi
        rw [←mul_assoc,mul_comm (c i) 2,mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro k hk
        ring
      _ = _ := by
        rw [←Finset.mul_sum,sum_comm]
        congr 1
        apply sum_congr rfl
        intro k hk
        rw [Finset.mul_sum]
  have hsmall : ∑ k ∈ range (d-1),positiveWeight d k*p (k+1) ≤
      ∑ k ∈ range (d-1),positiveWeight d k*((k:ℝ)+1) := by
    apply sum_le_sum
    intro k hk
    have hk':k<d-1:=mem_range.mp hk
    have hpk:=hp (k+1) (mem_Ioo.mpr ⟨by omega,by omega⟩)
    push_cast at hpk
    exact mul_le_mul_of_nonneg_left hpk (positiveWeight_nonneg hd' hk')
  rw [hFsum,hp0] at hupper
  have htri:=sum_weighted_positive d hd'
  have hcast : ((d-1:ℕ):ℝ)=(d:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
  rw [hcast] at hupper
  have hdR : 2≤(d:ℝ):=by exact_mod_cast hd
  have hstrict : A<(4/3:ℝ)*(d:ℝ)^2 := by nlinarith
  refine ⟨hstrict,?_⟩
  by_contra! hn
  have hlow : (∑ k ∈ Ioo (-(d:ℤ)) (d:ℤ),weight d k*((4/3:ℝ)*(d:ℝ)))≤A := by
    apply sum_le_sum
    intro k hk
    have hk' :=mem_Ioo.mp hk
    have hNnon : 0≤(N:ℤ)+k := by omega
    have hncast : (((N:ℤ)+k).toNat:ℤ)=(N:ℤ)+k:=Int.toNat_of_nonneg hNnon
    have habs : |((((N:ℤ)+k).toNat:ℤ)-(N:ℤ))|<(d:ℤ) := by
      rw [hncast,add_sub_cancel_left,abs_lt]
      exact hk'
    exact mul_le_mul_of_nonneg_left (hn _ habs) (weight_nonneg d hd' k hk)
  rw [←Finset.sum_mul,weight_sum d hd'] at hlow
  nlinarith

end
end TargetFejer


open Finset Matrix
theorem Conjectures.Goldbach.RoughTargetCompressionAndFejerMoment : (by
  classical
  exact
    (∀ (n : ℕ) (X : ℝ) (z : Fin n → ℝ), 1 ≤ n →
      let Y : ℝ := ∑ i : Fin n, (z i) ^ 2
      let Td : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
        Matrix.fromBlocks 0 (Matrix.of fun i _ => z i) (Matrix.of fun _ j => z j)
          (Matrix.of fun _ _ => X)
      (∀ lam : ℝ,
        (lam • (1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ) - Td).det =
          lam ^ (n - 1) * (lam ^ 2 - X * lam - Y)) ∧
      Td.trace = X ∧
      (Td * Td).trace = X ^ 2 + 2 * Y ∧
      (Td ^ 4).trace = X ^ 4 + 4 * X ^ 2 * Y + 2 * Y ^ 2 ∧
      (∀ v : Fin n ⊕ Fin 1 → ℝ,
        |∑ i, v i * (Td.mulVec v i)| ≤
          ((|X| + Real.sqrt (X ^ 2 + 4 * Y)) / 2) * ∑ i, (v i) ^ 2) ∧
      (∃ v : Fin n ⊕ Fin 1 → ℝ,
        (∑ i, (v i) ^ 2) = 1 ∧
        |∑ i, v i * (Td.mulVec v i)| = (|X| + Real.sqrt (X ^ 2 + 4 * Y)) / 2)) ∧
    (∀ (d m : ℕ) (c : Fin m → ℝ) (lam : Fin m → ℂ),
      2 ≤ d → (∀ i : Fin m, 0 ≤ c i) → (∀ i : Fin m, ‖lam i‖ = 1) →
      let p : ℕ → ℝ := fun j => ∑ i : Fin m, c i * ((lam i) ^ j).re
      p 0 = (((d - 1 : ℕ) : ℝ)) ^ 2 →
      (∀ k ∈ Finset.Ioo 0 d, p k ≤ (k : ℝ)) →
      ∀ N : ℕ, d ≤ N →
        (∑ k ∈ Finset.Ioo (-(d : ℤ)) (d : ℤ),
          (1 - ((|k| : ℤ) : ℝ) / (d : ℝ)) * p ((N : ℤ) + k).toNat <
          (4 / 3 : ℝ) * (d : ℝ) ^ 2) ∧
        (∃ n : ℕ, |((n : ℤ) - (N : ℤ))| < (d : ℤ) ∧ p n < (4 / 3 : ℝ) * (d : ℝ)))) := by
  classical
  dsimp only
  refine ⟨?_, TargetFejer.exact_second⟩
  intro n X z hn
  exact ⟨ClackyTarget.det_all n hn X z, ClackyTarget.trace_td n X z,
    ClackyTarget.trace_td_sq n X z, ClackyTarget.trace_td_four n X z,
    ClackyTarget.rayleigh_bound X z, ClackyTarget.rayleigh_sharp n X z⟩

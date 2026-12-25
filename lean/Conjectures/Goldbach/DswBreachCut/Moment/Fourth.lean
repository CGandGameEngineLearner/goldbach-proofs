import Mathlib
import Conjectures.Goldbach.DswBreachCut.Moment.Diagonal
import Conjectures.Goldbach.DswBreachCut.Moment.Primitive
import Conjectures.Goldbach.DswBreachCut.Moment.Shared
import Conjectures.Goldbach.DswBreachCut.Moment.Recursion
import Conjectures.Goldbach.DswBreachCut.Moment.Marker

-- SPDX-License-Identifier: Apache-2.0
-- Source by jj0826, revision fd8f59286b. Adapted below with renamed namespaces
-- and consolidated modules for the polynomial fourth moment.
-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedRecipFast3
namespace BreachPort
section
-- SharedRecipFast3
open Finset Polynomial
open scoped Classical
noncomputable section
namespace SharedRecip3
variable {α:Type} [Fintype α] [DecidableEq α]
set_option maxHeartbeats 1000000 in
def mult (S:Fin 4→Finset α) (p:α):ℕ := (univ.filter (fun i:Fin 4=>p∈S i)).card
set_option maxHeartbeats 1000000 in
def hits (S:Fin 4→Finset α):ℕ := ∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),(S i∩S l).card
set_option maxHeartbeats 1000000 in
def wave (S:Fin 4→Finset α) (z:ℂ) (j:ℕ):ℂ := ∏p:α,z^(j*Nat.choose (mult S p) 2)
set_option maxHeartbeats 1000000 in
def coeff (N:ℕ) (z:ℂ) (j:ℕ) : ℂ :=
  (∑ r∈Ico 1 N,(z^(j*r))⁻¹/(r:ℂ))/(N:ℂ)

set_option maxHeartbeats 1000000 in
private lemma fin4_pair_count (P : Fin 4 → Prop) [DecidablePred P] :
    (∑ i : Fin 4, ∑ l ∈ Finset.univ.filter (fun l : Fin 4 => i < l),
      if P i ∧ P l then 1 else 0) =
    Nat.choose (Finset.univ.filter P).card 2 := by
  have hcard : (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
      (if P 2 then 1 else 0) + (if P 3 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_four]
  rw [hcard]
  simp_rw [Finset.sum_filter, Fin.sum_univ_four]
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;> by_cases h3 : P 3 <;>
    simp only [h0, h1, h2, h3, and_self, and_false, false_and, ↓reduceIte] <;>
    decide

set_option maxHeartbeats 1000000 in
theorem hits_eq (S:Fin 4→Finset α): hits S = ∑ p:α,Nat.choose (mult S p) 2 := by
    have hcard_inter : ∀ i l : Fin 4,
        (S i ∩ S l).card = ∑ p : α, if p ∈ S i ∧ p ∈ S l then 1 else 0 := by
      intro i l
      rw [← Finset.card_filter]
      congr 1
      ext p
      simp [Finset.mem_inter]
    calc
      hits S = ∑ i : Fin 4, ∑ l ∈ Finset.univ.filter (fun l : Fin 4 => i < l),
            ∑ p : α, if p ∈ S i ∧ p ∈ S l then 1 else 0 := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro l _
          exact hcard_inter i l
      _ = ∑ i : Fin 4, ∑ p : α, ∑ l ∈ Finset.univ.filter (fun l : Fin 4 => i < l),
            if p ∈ S i ∧ p ∈ S l then 1 else 0 := by
          apply Finset.sum_congr rfl; intro i _
          exact Finset.sum_comm
      _ = ∑ p : α, ∑ i : Fin 4, ∑ l ∈ Finset.univ.filter (fun l : Fin 4 => i < l),
            if p ∈ S i ∧ p ∈ S l then 1 else 0 := Finset.sum_comm
      _ = ∑ p : α, Nat.choose (mult S p) 2 := by
          apply Finset.sum_congr rfl; intro p _
          exact fin4_pair_count (fun i => p ∈ S i)
set_option maxHeartbeats 1000000 in
theorem reduced (S:Fin 4→Finset α) (m N:ℕ) (hs:∀i,(S i).card≤ m) (hN:24*m<N)
    (z:ℂ) (hz:IsPrimitiveRoot z N):
    (∑j∈range N,coeff N z j * wave S z j)=if hits S=0 then 0 else (hits S:ℂ)⁻¹ := by
  classical
  let M:=hits S
  have hbound: M≤16*m:=calc
    _ ≤ ∑ i:Fin 4, ∑_l∈univ.filter (fun l:Fin 4=>i<l),m := by
      unfold M hits;apply sum_le_sum;intro i _;apply sum_le_sum;intro l _
      exact (card_le_card inter_subset_left).trans (hs i)
    _ ≤ ∑_i:Fin 4, ∑_l:Fin 4,m := by
      apply sum_le_sum;intro i _
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
    _ = _ := by simp;omega
  have hM:M<N:=by omega
  have hNc:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  have wave_eq (j:ℕ):wave S z j=z^(j*M):=by
    unfold wave M
    rw [prod_pow_eq_pow_sum,←Finset.mul_sum,hits_eq]
  simp_rw [wave_eq]
  have sw (j:ℕ) :
      coeff N z j*z^(j*M) = (∑r∈Ico 1 N,(r:ℂ)⁻¹*(z^M*(z^r)⁻¹)^j)/(N:ℂ) :=by
    unfold coeff
    rw [div_mul_eq_mul_div,sum_mul]
    congr 1;apply sum_congr rfl;intro r _
    rw [mul_pow,←pow_mul,inv_pow,←pow_mul,mul_comm M j,mul_comm r j]
    ring
  simp_rw [sw]
  rw [←sum_div,sum_comm]
  have e (r:ℕ) (hr:r∈Ico 1 N):(∑j∈range N,(r:ℂ)⁻¹*(z^M*(z^r)⁻¹)^j) =
      if r=M then (r:ℂ)⁻¹*(N:ℂ) else 0 :=by
    rw [←mul_sum,Score5Filter.orth z hz (mem_Ico.mp hr).2 hM]
    by_cases h:r=M <;> simp [h,eq_comm]
  rw [sum_congr rfl e, sum_ite_eq']
  by_cases h:M=0
  · simp [h,←show M = hits S from rfl]
  · simp [show M∈Ico 1 N from mem_Ico.mpr ⟨by omega,hM⟩,←show M=hits S from rfl,h,hNc]

set_option maxHeartbeats 1000000 in
theorem coeff_l1 (N:ℕ) (hN:0<N) (z:ℂ) (hz:‖z‖=1) :
    (∑j∈range N,‖coeff N z j‖) ≤ N := by
  have h (j:ℕ) : ‖coeff N z j‖≤1 := by
    unfold coeff;rw [norm_div,Complex.norm_natCast,div_le_one (by exact_mod_cast hN)]
    calc
      _ ≤ ∑r∈Ico 1 N,‖(z^(j*r))⁻¹/(r:ℂ)‖:=norm_sum_le _ _
      _ ≤ ∑_r∈Ico 1 N,(1:ℝ):=by
        apply sum_le_sum;intro r hr
        have h1:(1:ℝ)≤r:=by exact_mod_cast (mem_Ico.mp hr).1
        rw [norm_div,norm_inv,norm_pow,hz,one_pow,inv_one,Complex.norm_natCast,
          div_le_one (lt_of_lt_of_le zero_lt_one h1)];exact h1
      _ ≤ _ := by simp
  calc _≤∑_j∈range N,(1:ℝ):=sum_le_sum fun j _=>h j
       _=_:=by simp



set_option maxHeartbeats 1000000 in
theorem phase_law (z:ℂ) (hz:‖z‖=1) (j:ℕ) :
   ∃ (prob:(α→Fin 9)→ℝ) (mark:(α→Fin 9)→α→ℂ),
    (∀ y,0≤prob y) ∧ (∑y,prob y)=1 ∧ (∀y p,‖mark y p‖=5) ∧
    ∀ S:Fin 4→Finset α, (∑y,(prob y:ℂ)*Score5Pool.rowProd S (mark y)) =wave S z j := by
  classical
  let ω:=Complex.exp (2*Real.pi*Complex.I /9)
  have hω:IsPrimitiveRoot ω 9:=Complex.isPrimitiveRoot_exp 9 (by decide)
  let u (k:ℕ):ℂ:=z^(j*Nat.choose k 2)
  obtain ⟨d,hs,hpos,he⟩:=Score5Ref.DswRowMomentSeparation 4 u ω (by decide) hω
     (fun k _=>by simp [u,norm_pow,hz])
  let μ (y:α→Fin 9):ℝ:=∏p:α,d (y p).val
  let G (y:α→Fin 9) (p:α):ℂ:=5*ω^(y p).val
  have hsum:(∑k:Fin 9,d k.val)=1:=by simpa only [Fin.sum_univ_eq_sum_range] using hs
  have hprob (k:Fin 9):0≤d k.val := le_trans (by norm_num) (hpos k.val (mem_range.mpr k.isLt))
  refine ⟨μ,G,fun y=>Finset.prod_nonneg (fun p _=>hprob (y p)),?_,?_,?_⟩
  · unfold μ;rw [←Fintype.prod_sum (κ:=fun _:α=>Fin 9) (fun _ k=>d k.val)];simp [hsum]
  · intro y p;simp [G,norm_mul,norm_pow,hω.norm'_eq_one (by decide)]
  · intro S
    have hmt (p:α) : Score5Markers.multiplicity S p=mult S p:=by rw [mult,card_filter];rfl
    have small (p:α):mult S p ≤ 4:= (card_filter_le ..).trans (by simp)
    have eq0(p:α): (∑t:Fin 9,(d t.val:ℂ)*(5*ω^t.val)^(mult S p))=u (mult S p) := by
      by_cases h:mult S p=0
      · simp [h,←Complex.ofReal_sum,hsum,u]
      · rw [Fin.sum_univ_eq_sum_range (fun t:ℕ=>(d t:ℂ)*(5*ω^t)^(mult S p)) 9]
        exact he _ (mem_Icc.mpr ⟨by omega,small p⟩)
    simp only [Score5Pool.rowProd,μ,G,Complex.ofReal_prod,Score5Markers.defactor,hmt,
      ←prod_mul_distrib]
    rw [←Fintype.prod_sum (κ:=fun _:α=>Fin 9) (fun p (k:Fin 9)=>(d k.val:ℂ)*(5*ω^k.val)^(mult S p))]
    simp_rw [eq0];rfl
end SharedRecip3
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedSelector3
namespace BreachPort
section
-- SharedSelector3
open Finset Polynomial Score5Markers Score5Pool
open scoped Classical
noncomputable section
namespace SharedRecip3
variable {α:Type} [Fintype α] [DecidableEq α]

theorem hits_zero (S:Fin 4→Finset α): hits S=0 ↔ distinctRows S := by
  classical
  constructor
  · intro h
    have aux (i l:Fin 4) (hil:i<l) : Disjoint (S i) (S l) := by
      have hle : (S i∩S l).card≤hits S :=
        (single_le_sum (f:=fun k:Fin 4=>(S i∩S k).card) (fun _ _=>Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,hil⟩)).trans
           (single_le_sum (fun k _=>Nat.zero_le (∑ l∈univ.filter (fun l:Fin 4=>k<l),(S k∩S l).card)) (mem_univ i))
      rw [h] at hle
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero hle))
    intro i l hil
    rcases lt_or_gt_of_ne hil with h|h
    · exact aux i l h
    · exact (aux l i h).symm
  · intro h;unfold hits
    apply sum_eq_zero;intro i _
    apply sum_eq_zero;intro l hl
    simpa [disjoint_iff_inter_eq_empty.mp (h i l (mem_filter.mp hl).2.ne)]

theorem mark_count (S:Fin 4→Finset α) (v:ℂ) :
    (∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p:α,
      if p∈S i ∧ p∈S l then v else 0)=(hits S:ℂ)*v := by
  unfold hits;push_cast
  rw [sum_mul];apply sum_congr rfl;intro i _
  rw [sum_mul];apply sum_congr rfl;intro l _
  rw [←Finset.sum_filter]
  have he : univ.filter (fun p=>p∈S i ∧ p∈S l)=S i∩S l := by ext;simp
  simp [he]

theorem selector (m:ℕ) :
    let N:=24*m+1
    ∃ (c:ℕ→ℂ) (μ:ℕ→(α→Fin 9)→ℝ) (g:ℕ→(α→Fin 9)→α→ℂ),
      (∑j∈range N,‖c j‖)≤N ∧ (∀j y,0≤μ j y) ∧ (∀j,∑y,μ j y=1) ∧
      (∀j y p,‖g j y p‖=5) ∧ ∀S:Fin 4→Finset α, (∀i,(S i).card≤ m) →
      (if distinctRows S then (0:ℂ) else 1) =
      ∑j∈range N,c j*∑y,(μ j y:ℂ)*(∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p:α,
        if p∈S i ∧ p∈S l then rowProd S (g j y) else 0) := by
  classical
  intro N
  have hn:0<N:=by dsimp[N];omega
  let z:=Complex.exp (2*Real.pi*Complex.I/N)
  have hz:IsPrimitiveRoot z N:=Complex.isPrimitiveRoot_exp N hn.ne'
  have hzn:=hz.norm'_eq_one hn.ne'
  choose μ g hp hs hg he using (fun j:ℕ=>phase_law (α:=α) z hzn j)
  refine ⟨coeff N z,μ,g,coeff_l1 N hn z hzn,hp,hs,hg,?_⟩
  intro S hS
  simp_rw [mark_count]
  have h1 (j:ℕ): (∑y,(μ j y:ℂ)*((hits S:ℂ)*rowProd S (g j y)))=(hits S:ℂ)*wave S z j:=by
    rw [←he j S,mul_sum];apply sum_congr rfl;intro y _;ring
  simp_rw [h1]
  have h2:(∑j∈range N,coeff N z j*((hits S:ℂ)*wave S z j)) =
      (hits S:ℂ)*∑j∈range N,coeff N z j*wave S z j :=by
    rw [mul_sum];apply sum_congr rfl;intro j _;ring
  rw [h2,reduced S m N hS (by dsimp[N];omega) z hz]
  by_cases hd:distinctRows S
  · simp [hd,(hits_zero S).mpr hd]
  · have hpos:hits S≠0:=mt (hits_zero S).mp hd
    simp [hd,hpos]
end SharedRecip3
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedExpansion3
namespace BreachPort
section
-- SharedExpansion3
open Finset Polynomial DSWWeak Score5Markers Score5Pool
open scoped Classical
noncomputable section
namespace SharedRecip3
variable {α V:Type} [DecidableEq V] [Fintype α] [DecidableEq α]
def pairRow (s:Finset V) (S:V→Finset α) (A:Fin 4→V→ℂ) (i l:Fin 4) (p:α) (g:α→ℂ) : ℂ :=
  ∏ k:Fin 4,∑v∈s,if (k=i ∨ k=l) ∧ p∉S v then 0 else A k v*∏q∈S v,g q

theorem rows_expand (s:Finset V) (S:V→Finset α) (A:Fin 4→V→ℂ) (m:ℕ) :
  let N:=24*m+1
  ∀ c:ℕ→ℂ,∀ μ:ℕ→(α→Fin 9)→ℝ,∀ g:ℕ→(α→Fin 9)→α→ℂ,
  (∀T:Fin 4→Finset α,(∀i,(T i).card≤ m) →
    (if distinctRows T then (0:ℂ) else 1) =
      ∑j∈range N,c j*∑y,(μ j y:ℂ)*(∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p:α,
        if p∈T i ∧ p∈T l then rowProd T (g j y) else 0)) →
  (∀x∈Fintype.piFinset (fun _:Fin 4=>s), (∏k:Fin 4,A k (x k))≠0 → ∀i,(S (x i)).card≤ m) →
  (∑x∈(Fintype.piFinset (fun _:Fin 4=>s)).filter (fun x=>¬distinctRows (fun i=>S (x i))),∏ k:Fin 4,A k (x k)) =
     ∑j∈range N,c j*∑y,(μ j y:ℂ)*(∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p:α,
       pairRow s S A i l p (g j y)) := by
  classical
  intro N c μ g hsel hslots
  let X:=Fintype.piFinset (fun _:Fin 4=>s)
  let B:=fun x:Fin 4→V=>∏k,A k (x k)
  let Sx:=fun (x:Fin 4→V) k=>S (x k)
  let Z:=fun (x:Fin 4→V) j y i l p=> if p∈Sx x i ∧ p∈Sx x l then B x *rowProd (Sx x) (g j y) else 0
  have point (x:Fin 4→V) (hx:x∈X):
      (if ¬distinctRows (Sx x) then B x else 0)=
      ∑j∈range N,c j*∑y,(μ j y:ℂ)*(∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p:α,Z x j y i l p) := by
    by_cases hb : B x=0
    · simp [hb,Z]
    have he := congrArg (fun v:ℂ=>B x*v) (hsel (Sx x) (hslots x hx hb))
    calc
      _=B x*(if distinctRows (Sx x) then 0 else 1):=by split_ifs <;> simp_all
      _=_:=by
        refine he.trans ?_
        simp only [mul_sum]
        apply sum_congr rfl;intro j _
        apply sum_congr rfl;intro y _
        apply sum_congr rfl;intro i _
        apply sum_congr rfl;intro l _
        apply sum_congr rfl;intro p _
        dsimp only [Z];split <;> ring
  have combine (j:ℕ) (y:α→Fin 9) (i l:Fin 4) (p:α):
      (∑x∈X,Z x j y i l p) = pairRow s S A i l p (g j y) := by
    unfold pairRow;rw [Finset.prod_univ_sum]
    apply sum_congr rfl;intro x hx
    by_cases h:p∈Sx x i ∧ p∈Sx x l
    · dsimp only [Z];rw [if_pos h]
      unfold B rowProd;rw [←prod_mul_distrib]
      apply prod_congr rfl;intro k _
      have hk:¬((k=i ∨ k=l) ∧ p∉S (x k)) :=by
        rintro ⟨rfl|rfl,hp⟩
        · exact hp h.1
        · exact hp h.2
      rw [if_neg hk]
    · dsimp only [Z];rw [if_neg h];symm
      by_cases hi:p∈Sx x i
      · have hl:p∉S (x l):=fun hl=>h ⟨hi,hl⟩
        apply prod_eq_zero (mem_univ l);simp [hl]
      · apply prod_eq_zero (mem_univ i);simp [show p∉S (x i) from hi]
  rw [sum_filter]
  change (∑x∈X,if ¬distinctRows (Sx x) then B x else 0)=_
  rw [sum_congr rfl point]
  simp only [mul_sum]
  rw [sum_comm (s:=X) (t:=range N)]
  apply sum_congr rfl;intro j _
  rw [sum_comm (s:=X) (t:=univ)]
  apply sum_congr rfl;intro y _
  rw [sum_comm (s:=X) (t:=univ)]
  apply sum_congr rfl;intro i _
  rw [sum_comm (s:=X) (t:=univ.filter _)]
  apply sum_congr rfl;intro l _
  rw [sum_comm (s:=X) (t:=univ)]
  apply sum_congr rfl;intro p _
  simp only [←mul_sum,combine]
end SharedRecip3
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedAtoms3
namespace BreachPort
section
-- SharedAtoms3
open Finset Polynomial UniqueFactorizationMonoid DSWWeak
open scoped Classical ComplexConjugate
noncomputable section
namespace SharedRecip3
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 650000 in
def labels (a:ℕ) (v:K[X]×K[X]):Finset (Score5Pool.pool (K:=K) a) :=
  (Score5Weighted.supp v.1).subtype (·∈Score5Pool.pool (K:=K) a)
set_option maxHeartbeats 650000 in
def Aobs (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (o:Seat6Mixed.Obs K)
    (k:Fin 4) (v:K[X]×K[X]):ℂ :=
  pick4 k (DSWSharedReal.atom ψ f b a H r ds o.1 o.2.1 o.2.2 v)
set_option maxHeartbeats 650000 in
def pairValue (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (o:Seat6Mixed.Obs K)
    (i l:Fin 4) (p:Score5Pool.pool (K:=K) a) (g:Score5Pool.pool (K:=K) a→ℂ) : ℂ :=
  pairRow (Seat6Partition.rows K a H) (labels a) (Aobs ψ f b a H r ds o) i l p g
set_option maxHeartbeats 650000 in
theorem active_card (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (o:Seat6Mixed.Obs K)
    (x:Rows K) (ha:(∏k:Fin 4,Aobs ψ f b a H r ds o k (x k))≠0) (i:Fin 4):
    (labels a (x i)).card≤ds.card := by
  have hi:Aobs ψ f b a H r ds o i (x i)≠0:=fun h=>ha (prod_eq_zero (mem_univ _) h)
  have ht:Seat6PrimitiveRow.dt (x i).1=ds:=by
    by_contra hn
    apply hi
    simp [Aobs,pick4,DSWSharedReal.atom,Seat6PrimitiveRow.term,hn]
  rw [←ht,Seat6PrimitiveRow.dt,Multiset.card_map]
  unfold labels Score5Weighted.supp
  rw [card_subtype];exact (card_filter_le ..).trans (Multiset.toFinset_card_le _)
set_option maxHeartbeats 650000 in
theorem true_class (a H:ℕ) (x:Rows K) (hx:x∈Score5Mark.allRows K a H) :
    Score5Markers.distinctRows (fun i=>labels a (x i)) ↔ DSWSharedReal.pairwise x := by
  let S:=fun i:Fin 4=>Score5Weighted.supp (x i).1
  have hm(i:Fin 4): (x i).1∈Mi.M K a := (mem_product.mp (Fintype.mem_piFinset.mp hx i)).1
  exact (Score5Pool.restrict_iff (Score5Pool.pool (K:=K) a) S (fun i=>Score5Pool.in_pool (hm i))).trans
      (Score5Pool.dis_eq (fun i=>(x i).1) (fun i=>(Mi.miff.mp (hm i)).1.ne_zero))

end SharedRecip3
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedActual3
namespace BreachPort
section
-- SharedActual3
open Finset Polynomial UniqueFactorizationMonoid DSWWeak
open scoped Classical ComplexConjugate
noncomputable section
namespace SharedRecip3
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 650000 in
theorem sample_via_pairs (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ)
   (cost:ℝ) (hcost:0≤cost)
   (pairBound:∀g:Score5Pool.pool (K:=K) a→ℂ,(∀p,‖g p‖=5) →
     (∑ o∈Seat6Conclude.sample K r j, ∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p,‖pairValue ψ f b a H r ds o i l p g‖) ≤
      cost*(Fintype.card K:ℝ)^(4*(a+H)+r+j)):
   |DSWSharedReal.sample (fun x=>¬DSWSharedReal.pairwise x) ψ f b a H ds r j| ≤
       (24*ds.card+1:ℕ)*cost := by
  classical
  let N:=24*ds.card+1
  let Q:ℝ:=(Fintype.card K:ℝ)^(4*(a+H)+r+j)
  have hQ:0<Q:=by dsimp[Q];positivity
  let Ω:=Seat6Conclude.sample K r j
  let X:=Score5Mark.allRows K a H
  let U:=Score5Pool.pool (K:=K) a
  let A:=Aobs ψ f b a H r ds
  obtain ⟨c,μ,g,hc,hp,hs,hg,he⟩:=selector (α:=U) ds.card
  let E:=(fun (y:U→Fin 9) (k:ℕ) (o:Seat6Mixed.Obs K)=>∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),
      ∑p:U,pairValue ψ f b a H r ds o i l p (g k y))
  let V(o:Seat6Mixed.Obs K):ℂ:=∑x∈X.filter (fun x=>¬DSWSharedReal.pairwise x), ∏k:Fin 4,A o k (x k)
  have eq (o:Seat6Mixed.Obs K) : V o=∑k∈range N,c k*∑y,(μ k y:ℂ)*E y k o :=by
    have het : X.filter (fun x=>¬DSWSharedReal.pairwise x) =
      X.filter (fun x=>¬Score5Markers.distinctRows (fun i=>labels a (x i))) := by
      apply filter_congr;intro x hx;rw [true_class a H x hx]
    unfold V;rw [het]
    exact rows_expand (Seat6Partition.rows K a H) (labels a) (A o) ds.card c μ g he
       (fun x _ hx =>active_card ψ f b a H r ds o x hx)
  have z1 (y:U→Fin 9) (k:ℕ): ‖∑o∈Ω,E y k o‖ ≤ cost*Q :=by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (pairBound (g k y) (hg k y))
    apply sum_le_sum;intro o _
    apply (norm_sum_le _ _).trans
    apply sum_le_sum;intro i _
    apply (norm_sum_le _ _).trans
    apply sum_le_sum;intro l _
    apply norm_sum_le
  have z2(k:ℕ): ‖∑y,(μ k y:ℂ)*(∑o∈Ω,E y k o)‖≤cost*Q:=by
    calc
      _≤∑y,‖(μ k y:ℂ)*(∑o∈Ω,E y k o)‖:=norm_sum_le _ _
      _≤∑y,μ k y*(cost*Q):=by
        apply sum_le_sum;intro y _
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp k y)]
        exact mul_le_mul_of_nonneg_left (z1 y k) (hp k y)
      _=_:=by rw [←sum_mul,hs,one_mul]
  have z3:‖∑o∈Ω,V o‖ ≤ N*(cost*Q):=by
    simp_rw [eq]
    rw [sum_comm];simp_rw [mul_sum];simp_rw [sum_comm (s:=Ω) (t:=univ)]
    simp_rw [←mul_assoc,←mul_sum,mul_assoc]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑k∈range N,‖c k‖*(cost*Q):=by
        apply sum_le_sum;intro k _
        rw [←mul_sum,norm_mul]
        exact mul_le_mul_of_nonneg_left (z2 k) (norm_nonneg _)
      _ ≤ _ :=by rw [←sum_mul];exact mul_le_mul_of_nonneg_right hc (mul_nonneg hcost hQ.le)
  have heq:DSWSharedReal.sample (fun x=>¬DSWSharedReal.pairwise x) ψ f b a H ds r j=
      (∑o∈Ω,V o).re /Q:=by
    have ep (o:Seat6Mixed.Obs K) : (V o).re=DSWSharedReal.piece (fun x=>¬DSWSharedReal.pairwise x)
        (DSWSharedReal.atom ψ f b a H r ds o.1 o.2.1 o.2.2) a H := by
      simp only [V,X,A,Aobs,Score5Mark.allRows,DSWSharedReal.piece,DSWSharedReal.quadTerm,pick4]
      congr 1
      apply Finset.sum_congr
      · ext x; simp only [Finset.mem_filter]
      · intro x hx; apply Finset.prod_congr rfl; intro k hk; split_ifs <;> rfl
    rw [Complex.re_sum]
    simp only [ep,Ω,Seat6Conclude.sample,sum_product,sum_filter,DSWSharedReal.sample,Q]
  rw [heq,abs_div,abs_of_pos hQ,div_le_iff₀ hQ]
  exact (Complex.abs_re_le_norm _).trans (z3.trans_eq (by ring))
end SharedRecip3
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkSelector6
namespace BreachPort
section
-- LongMarkSelector6
open Finset Polynomial UniqueFactorizationMonoid Seat6PrimitiveRow DSWSharedReal
open scoped Classical ComplexConjugate
noncomputable section
namespace Seat6Gate
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
lemma atom_sum (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w:K[X]) :
    (∑v∈Seat6Partition.rows K a H,atom ψ f b a H r ds u c w v)=Seat6Mixed.valR ψ b a H r ds f (u,c,w) := by
  simp only [Seat6Mixed.valR,Seat6ExactRow.prim,Seat6Partition.rows,sum_product,atom]
lemma filtered_as_den (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w P:K[X]) (hp:P.Monic) (hp':Irreducible P) :
   (∑v∈(Seat6Partition.rows K a H).filter (fun v=>P∈Score5Weighted.supp v.1),atom ψ f b a H r ds u c w v) =
    ∑ A∈(Mi.M K a).filter (fun A=>P∣A),Seat6Long.den ψ f b ds u c w A a H r := by
  simp only [sum_filter,Seat6Partition.rows,sum_product]
  apply sum_congr rfl;intro A hA
  have iff : P∈Score5Weighted.supp A ↔ P∣A := by
    rw [Score5Weighted.supp,Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff (Mi.miff.mp hA).1.ne_zero]
    simp [hp',hp]
  by_cases h:P∣A <;>simp [iff,h,Seat6Long.den,atom]
theorem marked_atom_sum (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w P:K[X])
   (hc:c∈Mi.M K r) (hp:P.Monic) (hp':Irreducible P) (hd:P.natDegree≤a) :
   (∑v∈(Seat6Partition.rows K a H).filter (fun v=>P∈Score5Weighted.supp v.1),atom ψ f b a H r ds u c w v) =
    Score4DSW.markedRow ψ f b a H P.natDegree ds P u c w := by
  rw [filtered_as_den ψ f b a H r ds u c w P hp hp']
  exact (Seat6Long.markedRow_as_den ψ f b ds u c w P a H r _ (Mi.miff.mp hc).1 (Mi.miff.mp hc).2 hp rfl hd).symm
lemma filtered_absent (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w P:K[X]) (hd:P.natDegree∉ds) :
   (∑v∈(Seat6Partition.rows K a H).filter (fun v=>P∈Score5Weighted.supp v.1),atom ψ f b a H r ds u c w v)=0 := by
  apply sum_eq_zero;intro v hv
  have hP: P∈normalizedFactors v.1 := Multiset.mem_toFinset.mp (mem_filter.mp hv).2
  have he:dt v.1≠ds:=by intro eq;apply hd;rw [←eq];exact Multiset.mem_map.mpr ⟨P,hP,rfl⟩
  simp [atom,term,he]
lemma marked_absent (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (u c w P:K[X])
    (hp:P.Monic) (hi:Irreducible P) (hd:P.natDegree∉ds) :
    Score4DSW.markedRow ψ f b a H P.natDegree ds P u c w=0 := by
  unfold Score4DSW.markedRow;apply sum_eq_zero;intro v hv
  obtain ⟨hB,_⟩:=mem_product.mp hv;have hmo:=(Mi.miff.mp hB).1
  have he:dt (P*v.1)≠ds := by
    intro eq;apply hd;rw [←eq]
    exact Multiset.mem_map.mpr ⟨P,(Polynomial.mem_normalizedFactors_iff (hp.mul hmo).ne_zero).mpr ⟨hi,hp,dvd_mul_right ..⟩,rfl⟩
  simp [DSWWeak.wtA,DSWWeak.rowweight,he]
lemma marked_greater (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (u c w P:K[X])
    (hds:ds.sum=a) (hp:P.Monic) (hi:Irreducible P) (hd:a<P.natDegree) :
    Score4DSW.markedRow ψ f b a H P.natDegree ds P u c w=0 := by
  apply marked_absent ψ f b a H ds u c w P hp hi
  intro hm;obtain ⟨m,he⟩:=Multiset.exists_cons_of_mem hm;rw [he,Multiset.sum_cons] at hds;omega
theorem marked_atom_exact (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w P:K[X])
   (hc:c∈Mi.M K r) (hp:P.Monic) (hp':Irreducible P) (hds:ds.sum=a) :
   (∑v∈(Seat6Partition.rows K a H).filter (fun v=>P∈Score5Weighted.supp v.1),atom ψ f b a H r ds u c w v) =
    Score4DSW.markedRow ψ f b a H P.natDegree ds P u c w := by
  by_cases hd:P.natDegree≤a
  · exact marked_atom_sum ψ f b a H r ds u c w P hc hp hp' hd
  · have hnot:P.natDegree∉ds:=by intro h;obtain ⟨m,he⟩:=Multiset.exists_cons_of_mem h;rw [he,Multiset.sum_cons] at hds;omega
    rw [filtered_absent ψ f b a H r ds u c w P hnot,marked_absent ψ f b a H ds u c w P hp hp' hnot]
theorem W_mark (f g:K[X]→ℂ) (A:K[X]) (ha:A≠0) (hs:Squarefree A) :
    W (fun p=>f p*g p) A = W f A*(∏p∈Score5Weighted.supp A,g p) := by
  unfold W
  have hn := (squarefree_iff_nodup_normalizedFactors ha).mp hs
  rw [Score5Weighted.supp,Finset.prod_eq_multiset_prod,Multiset.toFinset_val,hn.dedup]
  induction normalizedFactors A using Multiset.induction_on with
  | empty => simp
  | cons p l ih => simp only [Multiset.map_cons,Multiset.prod_cons,ih];ring
theorem atom_mark (ψ:K→ℂ) (f g:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w:K[X]) (v:K[X]×K[X]) (hv:v.1≠0) :
    atom ψ (fun p=>f p*g p) b a H r ds u c w v =
      atom ψ f b a H r ds u c w v * ∏p∈Score5Weighted.supp v.1,g p := by
  unfold atom;split_ifs
  · by_cases h:Squarefree v.1 ∧ dt v.1=ds
    · simp only [term,if_pos h,W_mark f g _ hv h.1];ring
    · simp [term,h]
  · simp
theorem atom_undo (ψ:K→ℂ) (f g:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w:K[X]) (v:K[X]×K[X]) (hv:v.1≠0) :
    (5:ℂ)^ds.card*atom ψ (Seat6Marks.marked 5 f g) b a H r ds u c w v =
      atom ψ f b a H r ds u c w v * ∏p∈Score5Weighted.supp v.1,g p := by
  rw [←atom_mark ψ f g b a H r ds u c w v hv]
  unfold atom;split_ifs
  · rw [←Seat6Marks.term_scale];congr 1;funext p;unfold Seat6Marks.marked;push_cast;ring
  · simp
theorem row_weight_factor (ψ:K→ℂ) (f g:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ)
    (u c w:K[X]) (k:Fin 4) (v:K[X]×K[X]) (hv:v.1.Monic) :
    DSWWeak.pick4 k (atom ψ f b a H r ds u c w v) * (∏ p∈Score5Weighted.supp v.1,g p) =
    (5:ℂ)^ds.card * DSWWeak.pick4 k (atom ψ (fun P=>f P*(if k.val<2 then g P else conj (g P))/5)
        b a H r ds u c w v) := by
  have hm (G:K[X]→ℂ) : Seat6Marks.marked 5 f G = (fun P=>f P*G P/5) := by
    funext P;unfold Seat6Marks.marked;norm_num
  have h5 : conj (5:ℂ) = 5 := map_natCast (starRingEnd ℂ) 5
  by_cases hs:k.val<2
  · simpa only [DSWWeak.pick4,hs,if_true,hm] using
      (atom_undo ψ f g b a H r ds u c w v hv.ne_zero).symm
  · have h:=congrArg (fun x:ℂ=>conj x) ((atom_undo ψ f (fun P=>conj (g P)) b a H r ds u c w v hv.ne_zero).symm)
    simpa [DSWWeak.pick4,hs,hm,h5] using h
end Seat6Gate
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedPairAggregation4
namespace BreachPort
section
-- SharedPairAggregation4
open Finset Polynomial DSWSharedEnd
open scoped Classical
noncomputable section
namespace Score4DSW
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem pair_perm (i l:Fin 4) (hil:i<l) :
 ∃ k m:Fin 4,∀ f g:Fin 4→ℝ,(∏t:Fin 4, if t=i ∨ t=l then f t else g t)=(f i*f l)*(g k*g m) := by
  fin_cases i <;> fin_cases l <;> try (norm_num at hil; done)
  · exact ⟨2,3,by intro f g;norm_num [Fin.prod_univ_four];ring⟩
  · exact ⟨1,3,by intro f g;norm_num [Fin.prod_univ_four];ring⟩
  · exact ⟨1,2,by intro f g;norm_num [Fin.prod_univ_four];ring⟩
  · exact ⟨0,3,by intro f g;norm_num [Fin.prod_univ_four];ring⟩
  · exact ⟨0,2,by intro f g;norm_num [Fin.prod_univ_four];ring⟩
  · exact ⟨0,1,by intro f g;norm_num [Fin.prod_univ_four];ring⟩
def pairNorm (ψ:K→ℂ) (b:K→ℂ) (a H d r:ℕ) (ds:Multiset ℕ)
 (F:Fin 4→K[X]→ℂ) (i l:Fin 4) (P:K[X]) (x:Seat6Mixed.Obs K) : ℝ :=
 ∏ k:Fin 4,if k=i ∨ k=l then ‖markedRow ψ (F k) b a H d ds P x.1 x.2.1 x.2.2‖
          else ‖Seat6Mixed.valR ψ b a H r ds (F k) x‖
lemma pair_pos (ψ:K→ℂ) (b:K→ℂ) (a H d r:ℕ) (ds:Multiset ℕ)
 (F:Fin 4→K[X]→ℂ) (i l:Fin 4) (P:K[X]) (x:Seat6Mixed.Obs K) :
  0≤pairNorm ψ b a H d r ds F i l P x :=by
  unfold pairNorm;apply prod_nonneg;intro k _;split <;> apply norm_nonneg
lemma degree_to_mixed (ψ:K→ℂ) (b:K→ℂ) (a H d r j:ℕ) (ds:Multiset ℕ)
 (F:Fin 4→K[X]→ℂ) (i l:Fin 4) (hil:i<l) :
 ∃ k m:Fin 4,(∑P∈primes K d,∑x∈Seat6Conclude.sample K r j,pairNorm ψ b a H d r ds F i l P x) =
 mixedMark ψ (F i) (F l) (F k) (F m) b a H d r j ds * (Fintype.card K:ℝ)^(4*(a+H)+r+j) :=by
  obtain ⟨k,m,hkm⟩:=pair_perm i l hil
  refine ⟨k,m,?_⟩
  unfold mixedMark
  rw [div_mul_cancel₀ _ (by positivity),sum_comm]
  apply sum_congr rfl;intro x _
  rw [sum_mul]
  apply sum_congr rfl;intro P _
  exact hkm (fun k=>‖markedRow ψ (F k) b a H d ds P x.1 x.2.1 x.2.2‖)
   (fun k=>‖Seat6Mixed.valR ψ b a H r ds (F k) x‖)
theorem pairs_mixed_bound (ψ:K→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ)
 (F:Fin 4→K[X]→ℂ) (hF:∀k p,‖F k p‖≤1) (Z:ℝ) (hZ:0≤Z)
 (hM:∀d∈ds,∀f₀ f₁ f₂ f₃:K[X]→ℂ,(∀p,‖f₀ p‖≤1)→(∀p,‖f₁ p‖≤1)→(∀p,‖f₂ p‖≤1)→
 (∀p,‖f₃ p‖≤1)→mixedMark ψ f₀ f₁ f₂ f₃ b a H d r j ds ≤ Z) :
 (∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑d∈ds.toFinset,∑P∈primes K d,
  ∑x∈Seat6Conclude.sample K r j,pairNorm ψ b a H d r ds F i l P x)
   ≤ 6*(max 1 ds.card:ℕ)*Z*(Fintype.card K:ℝ)^(4*(a+H)+r+j) :=by
  let Q:ℝ:=(Fintype.card K:ℝ)^(4*(a+H)+r+j)
  have hQ:0≤Q:=by dsimp [Q];positivity
  have h1(i l:Fin 4)(hil:i<l)(d:ℕ)(hd:d∈ds.toFinset) :
    (∑P∈primes K d,∑x∈Seat6Conclude.sample K r j,pairNorm ψ b a H d r ds F i l P x)≤Z*Q :=by
    obtain ⟨k,m,e⟩:=degree_to_mixed ψ b a H d r j ds F i l hil
    rw [e]
    exact mul_le_mul_of_nonneg_right (hM d (Multiset.mem_toFinset.mp hd) _ _ _ _ (hF i) (hF l) (hF k) (hF m)) hQ
  have cnt : ∑i:Fin 4,(univ.filter (fun l:Fin 4=>i<l)).card=6 :=by decide
  have hcard : (ds.toFinset.card:ℝ)≤(max 1 ds.card:ℕ) :=by exact_mod_cast ds.toFinset_card_le.trans (Nat.le_max_right 1 _)
  calc
    _ ≤ ∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑d∈ds.toFinset,Z*Q :=
      sum_le_sum fun i _=>sum_le_sum fun l hl=>sum_le_sum fun d hd=>h1 i l (mem_filter.mp hl).2 d hd
    _ = 6*(ds.toFinset.card:ℝ)*(Z*Q) :=by
      simp only [Finset.sum_const,nsmul_eq_mul]
      simp_rw [←mul_assoc]
      rw [←sum_mul,←sum_mul,←sum_mul,←Nat.cast_sum,cnt];norm_num
    _ ≤ _ :=by
      change _ ≤ 6 * _ * Z * Q
      have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num :0≤(6:ℝ))) (mul_nonneg hZ hQ)
      linarith
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedPairExact6
namespace BreachPort
section
-- SharedPairExact6
open Finset Polynomial UniqueFactorizationMonoid DSWWeak
open scoped Classical ComplexConjugate
noncomputable section
namespace SharedRecip3
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def liftMark (a:ℕ) (g:Score5Pool.pool (K:=K) a→ℂ) (P:K[X]) : ℂ :=
  if h:P∈Score5Pool.pool (K:=K) a then g ⟨P,h⟩ else 0
def rowF (a:ℕ) (f:K[X]→ℂ) (g:Score5Pool.pool (K:=K) a→ℂ) (k:Fin 4) (P:K[X]) : ℂ :=
  f P*(if k.val<2 then liftMark a g P else conj (liftMark a g P))/5
theorem rowF_bound (a:ℕ) (f:K[X]→ℂ) (g:Score5Pool.pool (K:=K) a→ℂ)
    (hf:∀P,‖f P‖≤1) (hg:∀p,‖g p‖=5) (k:Fin 4) (P:K[X]) : ‖rowF a f g k P‖≤1 := by
  have hb: ‖liftMark a g P‖≤5 := by unfold liftMark;split <;> simp [hg]
  unfold rowF
  have hcon:‖(if k.val<2 then liftMark a g P else conj (liftMark a g P))‖≤5 := by
    split <;> simpa using hb
  rw [norm_div,norm_mul]
  rw [show ‖(5:ℂ)‖=(5:ℝ) by norm_num]
  apply (div_le_iff₀ (by norm_num)).mpr
  exact mul_le_mul (hf P) hcon (norm_nonneg _) zero_le_one
lemma prod_labels6 (a H:ℕ) (v:K[X]×K[X]) (hv:v∈Seat6Partition.rows K a H)
  (g:Score5Pool.pool (K:=K) a→ℂ) :
  (∏q∈labels a v,g q)=∏q∈Score5Weighted.supp v.1,liftMark a g q := by
  have hsub:=Score5Pool.in_pool (mem_product.mp hv).1
  apply prod_bij (fun q _=>q.val)
  · intro q hq;simpa [labels] using hq
  · intro p _ q _ h;exact Subtype.ext h
  · intro p hp;exact ⟨⟨p,hsub hp⟩,by simpa [labels] using hp,rfl⟩
  · intro q _;simp [liftMark,q.property]
lemma pick_sum6 {V:Type*} (s:Finset V) (k:Fin 4) (F:V→ℂ) :
    (∑v∈s,pick4 k (F v))=pick4 k (∑v∈s,F v) := by
  by_cases h:k.val<2 <;> simp [pick4,h]
lemma atom_prod6 (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ)
    (o:Seat6Mixed.Obs K) (k:Fin 4) (v:K[X]×K[X]) (hv:v∈Seat6Partition.rows K a H)
    (g:Score5Pool.pool (K:=K) a→ℂ) :
    Aobs ψ f b a H r ds o k v * (∏p∈labels a v,g p) =
    (5:ℂ)^ds.card * Aobs ψ (rowF a f g k) b a H r ds o k v := by
  rw [prod_labels6 a H v hv]
  exact Seat6Gate.row_weight_factor ψ f (liftMark a g) b a H r ds o.1 o.2.1 o.2.2 k v
    (Mi.miff.mp (mem_product.mp hv).1).1
lemma row_norm6 (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ)
    (hds:ds.sum=a) (o:Seat6Mixed.Obs K) (ho:o∈Seat6Conclude.sample K r j) (i l k:Fin 4)
    (p:Score5Pool.pool (K:=K) a) (g:Score5Pool.pool (K:=K) a→ℂ) :
    ‖∑v∈Seat6Partition.rows K a H,
      if (k=i ∨ k=l) ∧ p∉labels a v then 0 else Aobs ψ f b a H r ds o k v*∏q∈labels a v,g q‖ =
    (5:ℝ)^ds.card * (if k=i ∨ k=l then ‖Score4DSW.markedRow ψ (rowF a f g k) b a H p.val.natDegree ds p.val o.1 o.2.1 o.2.2‖
      else ‖Seat6Mixed.valR ψ b a H r ds (rowF a f g k) o‖) := by
  let A := fun v => DSWSharedReal.atom ψ (rowF a f g k) b a H r ds o.1 o.2.1 o.2.2 v
  have normPick (z:ℂ) : ‖pick4 k z‖=‖z‖ := by by_cases h:k.val<2 <;> simp [pick4,h]
  have liftSum (s:Finset (K[X]×K[X])) :
     (∑v∈s,(5:ℂ)^ds.card * Aobs ψ (rowF a f g k) b a H r ds o k v) =
     (5:ℂ)^ds.card * pick4 k (∑v∈s,A v) := by
       rw [←mul_sum];exact congrArg ((5:ℂ)^ds.card * ·) (pick_sum6 s k A)
  by_cases hk:k=i ∨ k=l
  · obtain ⟨B,hB,hp⟩:=mem_biUnion.mp p.property
    have hfac := (Polynomial.mem_normalizedFactors_iff (Mi.miff.mp hB).1.ne_zero).mp (Multiset.mem_toFinset.mp hp)
    have hval:=Seat6Gate.marked_atom_exact ψ (rowF a f g k) b a H r ds o.1 o.2.1 o.2.2 p.val
        (Seat6Conclude.c_mem ho) hfac.2.1 hfac.1 hds
    simp only [hk,true_and,ite_true]
    have eq:(∑v∈Seat6Partition.rows K a H,if p∉labels a v then 0 else Aobs ψ f b a H r ds o k v*∏q∈labels a v,g q) =
      ∑v∈(Seat6Partition.rows K a H).filter (fun v=>p.val∈Score5Weighted.supp v.1),
        (5:ℂ)^ds.card*Aobs ψ (rowF a f g k) b a H r ds o k v := by
      rw [sum_filter];apply sum_congr rfl;intro v hv
      by_cases hm:p.val∈Score5Weighted.supp v.1
      · simpa [labels,hm] using atom_prod6 ψ f b a H r ds o k v hv g
      · simp [labels,hm]
    rw [eq,liftSum,show (∑v∈(Seat6Partition.rows K a H).filter (fun v=>p.val∈Score5Weighted.supp v.1),A v)=_ from hval,norm_mul,norm_pow,normPick]
    norm_num
  · simp only [hk,false_and,ite_false]
    rw [sum_congr rfl (fun v hv=>atom_prod6 ψ f b a H r ds o k v hv g),liftSum]
    rw [show (∑v∈Seat6Partition.rows K a H,A v)=_ from Seat6Gate.atom_sum ψ (rowF a f g k) b a H r ds o.1 o.2.1 o.2.2,norm_mul,norm_pow,normPick]
    norm_num
theorem pairValue_norm (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ)
    (hds:ds.sum=a) (o:Seat6Mixed.Obs K) (ho:o∈Seat6Conclude.sample K r j) (i l:Fin 4)
    (p:Score5Pool.pool (K:=K) a) (g:Score5Pool.pool (K:=K) a→ℂ) :
   ‖pairValue ψ f b a H r ds o i l p g‖ = (5:ℝ)^(4*ds.card)*Score4DSW.pairNorm ψ b a H p.val.natDegree r ds (rowF a f g) i l p.val o := by
  unfold pairValue pairRow Score4DSW.pairNorm
  rw [norm_prod]
  simp_rw [row_norm6 ψ f b a H r j ds hds o ho i l _ p g]
  rw [prod_mul_distrib];simp [←pow_mul,Nat.mul_comm]
end SharedRecip3
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedPoolAggregate4
namespace BreachPort
section
-- SharedPoolAggregate4
open Finset Polynomial DSWSharedEnd DSWWeak
open scoped Classical
noncomputable section
namespace Score4DSW
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
lemma marked_wrong_degree (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (P u c w:K[X])
 (hP:P.Monic) (hi:Irreducible P) (hbad:P.natDegree∉ds) :
 markedRow ψ f b a H P.natDegree ds P u c w=0 :=by
  unfold markedRow
  apply sum_eq_zero
  intro v hv
  obtain ⟨hm,_⟩:=Mi.miff.mp (mem_product.mp hv).1
  have hf:= (Polynomial.mem_normalizedFactors_iff (mul_ne_zero hP.ne_zero hm.ne_zero)).mpr
               ⟨hi,hP,dvd_mul_right P v.1⟩
  have hne : Seat6PrimitiveRow.dt (P*v.1) ≠ ds :=by
    intro h;apply hbad;rw [←h]
    exact Multiset.mem_map.mpr ⟨P,hf,rfl⟩
  simp [wtA,rowweight,hne]
lemma pool_degree_bound (a:ℕ) (ds:Multiset ℕ) (G:K[X]→ℝ) (hG:∀p,0≤G p)
 (hbad:∀p,p.Monic→Irreducible p→p.natDegree∉ds→G p=0) :
 (∑p:Score5Pool.pool (K:=K) a,G p)≤∑ d∈ds.toFinset,∑p∈primes K d,G p :=by
  classical
  let U:=Score5Pool.pool (K:=K) a
  let V:=U.filter fun p=>p.natDegree∈ds
  let W:=ds.toFinset.biUnion (primes K)
  have hU {p:K[X]} (hp:p∈U) : p.Monic ∧ Irreducible p :=by
    obtain ⟨A,hA,hp'⟩:=Finset.mem_biUnion.mp hp
    obtain ⟨hi,hm,_⟩:=(Polynomial.mem_normalizedFactors_iff (Mi.miff.mp hA).1.ne_zero).mp (Multiset.mem_toFinset.mp hp')
    exact ⟨hm,hi⟩
  have hUV : (∑p∈U,G p)=(∑p∈V,G p) :=by
    symm;apply sum_subset (filter_subset ..);intro p hp hp'
    exact hbad p (hU hp).1 (hU hp).2 (by intro e;exact hp' (mem_filter.mpr ⟨hp,e⟩))
  have hVW : V⊆W :=by
    intro p hp;obtain ⟨hp,hpd⟩:=mem_filter.mp hp
    exact mem_biUnion.mpr ⟨p.natDegree,Multiset.mem_toFinset.mpr hpd,mem_filter.mpr ⟨Mi.miff.mpr ⟨(hU hp).1,rfl⟩,(hU hp).2⟩⟩
  rw [Finset.sum_coe_sort]
  calc
    _ = ∑p∈V,G p := hUV
    _ ≤ ∑p∈W,G p :=sum_le_sum_of_subset_of_nonneg hVW (fun _ _ _=>hG _)
    _ = _ :=by
      apply sum_biUnion
      intro i _ j _ hij;apply disjoint_left.mpr
      intro P hP hP';apply hij
      exact (Mi.miff.mp (mem_filter.mp hP).1).2.symm.trans (Mi.miff.mp (mem_filter.mp hP').1).2
theorem pool_pairs_bound (ψ:K→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ)
 (F:Fin 4→K[X]→ℂ) (hF:∀k p,‖F k p‖≤1) (Z:ℝ) (hZ:0≤Z)
 (hM:∀d∈ds,∀f₀ f₁ f₂ f₃:K[X]→ℂ,(∀p,‖f₀ p‖≤1)→(∀p,‖f₁ p‖≤1)→(∀p,‖f₂ p‖≤1)→
 (∀p,‖f₃ p‖≤1)→mixedMark ψ f₀ f₁ f₂ f₃ b a H d r j ds ≤ Z) :
 (∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑P:Score5Pool.pool (K:=K) a,
  ∑x∈Seat6Conclude.sample K r j,pairNorm ψ b a H (P.val.natDegree) r ds F i l P.val x)
   ≤ 6*(max 1 ds.card:ℕ)*Z*(Fintype.card K:ℝ)^(4*(a+H)+r+j) :=by
  refine le_trans ?_ (pairs_mixed_bound ψ b a H r j ds F hF Z hZ hM)
  apply sum_le_sum;intro i _
  apply sum_le_sum;intro l _
  let G:=fun (P:K[X])=>∑x∈Seat6Conclude.sample K r j,pairNorm ψ b a H P.natDegree r ds F i l P x
  have hG:∀p,0≤G p :=fun p=>sum_nonneg fun x _=>pair_pos ..
  have hbad (p:K[X]) (hm:p.Monic) (hi:Irreducible p) (hd:p.natDegree∉ds) : G p=0 :=by
    apply sum_eq_zero;intro x _
    unfold pairNorm;apply prod_eq_zero (mem_univ i)
    simp only [true_or,or_true,eq_self,ite_true]
    rw [marked_wrong_degree ψ _ b a H ds p _ _ _ hm hi hd,norm_zero]
  refine (pool_degree_bound a ds G hG hbad).trans_eq ?_
  apply sum_congr rfl;intro d _
  apply sum_congr rfl;intro p hp
  dsimp only [G];rw [(Mi.miff.mp (mem_filter.mp hp).1).2]
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SelectorTriangle4
namespace BreachPort
section
-- SelectorTriangle4
open Finset Polynomial DSWSharedEnd
open scoped Classical
noncomputable section
namespace Score4DSW
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem pairNorm_cost (ψ:K→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ)
 (W:Seat6Mixed.Obs K→Fin 4→Fin 4→Score5Pool.pool (K:=K) a→ℂ)
 (F:Fin 4→K[X]→ℂ) (hF:∀k p,‖F k p‖≤1) (Z:ℝ) (hZ:0≤Z)
 (hM:∀d∈ds,∀f₀ f₁ f₂ f₃:K[X]→ℂ,(∀p,‖f₀ p‖≤1)→(∀p,‖f₁ p‖≤1)→(∀p,‖f₂ p‖≤1)→
 (∀p,‖f₃ p‖≤1)→mixedMark ψ f₀ f₁ f₂ f₃ b a H d r j ds ≤ Z)
 (hW:∀o∈Seat6Conclude.sample K r j,∀i l:Fin 4,i<l→∀p:Score5Pool.pool (K:=K) a,
 ‖W o i l p‖≤(5:ℝ)^(4*ds.card)*pairNorm ψ b a H p.val.natDegree r ds F i l p.val o) :
 (∑o∈Seat6Conclude.sample K r j,∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p,‖W o i l p‖)
  ≤ (6*(5:ℝ)^(4*ds.card)*(max 1 ds.card:ℕ)*Z)*(Fintype.card K:ℝ)^(4*(a+H)+r+j) :=by
  let Ω:=Seat6Conclude.sample K r j
  let U:=Score5Pool.pool (K:=K) a
  let sc:ℝ:=5^(4*ds.card)
  let V:=fun (i l:Fin 4) (p:U) (o:Seat6Mixed.Obs K)=>pairNorm ψ b a H p.val.natDegree r ds F i l p.val o
  have bound:=pool_pairs_bound ψ b a H r j ds F hF Z hZ hM
  calc
   _ ≤ ∑o∈Ω,∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p:U,sc*V i l p o :=
    sum_le_sum fun o ho=>sum_le_sum fun i _=>sum_le_sum fun l hl=>sum_le_sum fun p _=>hW o ho i l (mem_filter.mp hl).2 p
   _ = sc*(∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p:U,∑o∈Ω,V i l p o) := by
    simp only [mul_sum]
    rw [sum_comm (s:=Ω) (t:=univ)]
    apply sum_congr rfl;intro i _
    rw [sum_comm (s:=Ω) (t:=univ.filter _)]
    apply sum_congr rfl;intro l _
    rw [sum_comm (s:=Ω) (t:=univ)]
   _ ≤ _ :=by
     refine (mul_le_mul_of_nonneg_left bound (by dsimp[sc];positivity)).trans_eq ?_
     dsimp [sc];ring
theorem cost_shift (m:ℕ) (Z:ℝ) : ((24*m+1:ℕ):ℝ)*(6*(5:ℝ)^(4*m)*(max 1 m:ℕ)*Z)=selectorCost m*Z :=by
  unfold selectorCost;push_cast;ring
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedSelectorAssembly4
namespace BreachPort
section
-- SharedSelectorAssembly4
open Finset Polynomial DSWSharedEnd SharedRecip3
open scoped Classical
noncomputable section
namespace Score4DSW
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def lawPairs (ψ:K→ℂ) : Prop := ∀ f:K[X]→ℂ, ∀ b:K→ℂ, ∀ a H r j:ℕ,∀ ds:Multiset ℕ,∀cost:ℝ,0≤cost→
  (∀g:Score5Pool.pool (K:=K) a→ℂ,(∀p,‖g p‖=5) →
   (∑o∈Seat6Conclude.sample K r j,∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p,‖pairValue ψ f b a H r ds o i l p g‖)≤
    cost*(Fintype.card K:ℝ)^(4*(a+H)+r+j)) →
  |DSWSharedReal.sample (fun x=>¬DSWSharedReal.pairwise x) ψ f b a H ds r j| ≤ (24*ds.card+1:ℕ)*cost
theorem selector_of_pairNorm (ψ:K→ℂ) (hLaw:lawPairs ψ)
 (rowF:(a:ℕ)→(K[X]→ℂ)→(Score5Pool.pool (K:=K) a→ℂ)→Fin 4→K[X]→ℂ)
 (hF:∀a f g,(∀p,‖f p‖≤1)→(∀p,‖g p‖=5)→∀k p,‖rowF a f g k p‖≤1)
 (hV:∀(f:K[X]→ℂ)(b:K→ℂ)(a H r j:ℕ)(ds:Multiset ℕ), ds.sum=a →
  ∀o∈Seat6Conclude.sample K r j,∀i l:Fin 4,∀p:Score5Pool.pool (K:=K) a,∀g:Score5Pool.pool (K:=K) a→ℂ,
   ‖pairValue ψ f b a H r ds o i l p g‖ = (5:ℝ)^(4*ds.card)*pairNorm ψ b a H p.val.natDegree r ds (rowF a f g) i l p.val o) :
  DSWSharedEnd.selector ψ :=by
  intro f b a H r j ds hd hf Z hZ hM
  let cost:ℝ:=6*5^(4*ds.card)*(max 1 ds.card:ℕ)*Z
  have hc:0≤cost:=by dsimp [cost];positivity
  refine (hLaw f b a H r j ds cost hc ?_).trans_eq (cost_shift ds.card Z)
  intro g hg
  exact pairNorm_cost ψ b a H r j ds (fun o i l p=>pairValue ψ f b a H r ds o i l p g)
    (rowF a f g) (hF a f g hf hg) Z hZ hM (fun o ho i l _ p=>(hV f b a H r j ds hd o ho i l p g).le)
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedSelectorCertified4
namespace BreachPort
section
-- SharedSelectorCertified4
open Polynomial
noncomputable section
namespace Score4DSW
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem selector_certified (ψ:K→ℂ) : DSWSharedEnd.selector ψ :=
  selector_of_pairNorm ψ (SharedRecip3.sample_via_pairs ψ) SharedRecip3.rowF
   SharedRecip3.rowF_bound (SharedRecip3.pairValue_norm ψ)
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.DSWFinal5
namespace BreachPort
section
-- DSWFinal5
namespace Score5Final
theorem frozen_solution : Seat6DSW.ExactOriginal := by
  apply original_of_shared
  intro K field finite dec ψ ha hn hne hodd κ hk hk'
  apply DSWSharedEnd.shared_of_selector ψ ha hn hne κ hk
  first | exact Score4DSW.selector_certified ψ ha hn hne | exact Score4DSW.selector_certified ψ

theorem literal_solution : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let V := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun x => ∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun n : ℕ => (V n).image (fun x => Polynomial.X ^ n + x)
    ∀ ψ : K → ℂ, (∀ x y, ψ (x+y) = ψ x * ψ y) → (∀ x, ‖ψ x‖ = 1) → (∃ x, ψ x ≠ 1) →
    let E := fun c x : Polynomial K => ψ ((x % c).coeff (c.natDegree - 1))
    Odd q → ∀ κ ε : ℝ, 0 < κ → κ < 1/10 → 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a H r j : ℕ, 1 ≤ H → H ≤ a → a ≤ n → 1 ≤ r →
    ∀ ds : Multiset ℕ, (∀ d ∈ ds, κ*n < (d : ℝ)) →
    ∀ (f : Polynomial K → ℂ) (b : K → ℂ), (∀ P, ‖f P‖ ≤ 1) → (∀ x, ‖b x‖ ≤ 1) →
    let fac := fun A : Polynomial K => UniqueFactorizationMonoid.normalizedFactors A
    let den := (M a).filter (fun A => Squarefree A ∧ (fac A).map Polynomial.natDegree = ds)
    let row := fun u c w : Polynomial K =>
      ∑ A ∈ den, ∑ z ∈ (V r).filter (fun z => c ∣ A*z-1), ∑ t ∈ (V H).erase 0,
        ((fac A).map f).prod * b (t.coeff (H-1)) * E c (w*t*z) * E A (Polynomial.X^(a-H)*u*t)
    let τ := min (4*(H : ℝ)) (min (2*((a : ℝ)+H)-r) (max 0 ((r : ℝ)+H-a+j)))
    (∑ u ∈ V j, ∑ c ∈ M r, ∑ w ∈ (V r).filter (fun w => IsCoprime w c), ‖row u c w‖^4) /
      (q : ℝ)^(4*(a+H)+r+j) ≤ Real.rpow (q : ℝ) (ε*n-τ)) := frozen_solution
end Score5Final
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment
namespace BreachPort
-- Du, Shen and Wang, Theorem 6.2(i), Section 7. This is the rough fourth-moment input for the breach cut, not the entire parent theorem.
-- DswStepRamanujanRoughCoeff supplies finite-field residue and character identities; DswStepSharedPrimeFourierMarker separates shared factors.
-- The primitive weak bound full_primitive_weak, the two shell estimates, and strong_from_two_shell_bounds establish the primitive moment.
-- The gcd descent claim_of_primitive restores the unrestricted short variable while retaining the signed middle saving.
theorem Conjectures.Goldbach.DswStepRoughFourthMoment : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let V := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun x => ∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun n : ℕ => (V n).image (fun x => Polynomial.X ^ n + x)
    ∀ ψ : K → ℂ, (∀ x y, ψ (x+y) = ψ x * ψ y) → (∀ x, ‖ψ x‖ = 1) → (∃ x, ψ x ≠ 1) →
    let E := fun c x : Polynomial K => ψ ((x % c).coeff (c.natDegree - 1))
    Odd q → ∀ κ ε : ℝ, 0 < κ → κ < 1/10 → 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a H r j : ℕ, 1 ≤ H → H ≤ a → a ≤ n → 1 ≤ r →
    ∀ ds : Multiset ℕ, (∀ d ∈ ds, κ*n < (d : ℝ)) →
    ∀ (f : Polynomial K → ℂ) (b : K → ℂ), (∀ P, ‖f P‖ ≤ 1) → (∀ x, ‖b x‖ ≤ 1) →
    let fac := fun A : Polynomial K => UniqueFactorizationMonoid.normalizedFactors A
    let den := (M a).filter (fun A => Squarefree A ∧ (fac A).map Polynomial.natDegree = ds)
    let row := fun u c w : Polynomial K =>
      ∑ A ∈ den, ∑ z ∈ (V r).filter (fun z => c ∣ A*z-1), ∑ t ∈ (V H).erase 0,
        ((fac A).map f).prod * b (t.coeff (H-1)) * E c (w*t*z) * E A (Polynomial.X^(a-H)*u*t)
    let τ := min (4*(H : ℝ)) (min (2*((a : ℝ)+H)-r) (max 0 ((r : ℝ)+H-a+j)))
    (∑ u ∈ V j, ∑ c ∈ M r, ∑ w ∈ (V r).filter (fun w => IsCoprime w c), ‖row u c w‖^4) /
      (q : ℝ)^(4*(a+H)+r+j) ≤ Real.rpow (q : ℝ) (ε*n-τ)) := by
  exact Score5Final.literal_solution
end BreachPort

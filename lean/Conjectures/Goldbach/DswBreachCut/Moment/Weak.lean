import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Int.Order.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.DswBreachCut.Moment.Ramanujan

-- SPDX-License-Identifier: Apache-2.0
-- Source by jj0826, revision fd8f59286b. Adapted below with renamed namespaces
-- and consolidated modules for the polynomial fourth moment.
-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WeakElementary
namespace BreachPort
section
-- FiniteFilters
namespace Score5Filter
open Finset Polynomial
private theorem geom (z : ℂ) (n : ℕ) : (∑ j ∈ range n, z ^ j) * (z-1)=z^n-1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,add_mul,ih]; ring
theorem orth (z : ℂ) {N i k : ℕ} (hz : IsPrimitiveRoot z N) (hi : i<N) (hk : k<N) :
   (∑ j ∈ range N, (z^k*(z^i)⁻¹)^j) = if k=i then (N:ℂ) else 0 := by
  have hn : N≠0 := Nat.ne_zero_of_lt hi
  have hzi := pow_ne_zero i (hz.ne_zero hn)
  by_cases h : k=i
  · subst k; simp [hzi]
  · rw [if_neg h]
    let a := z^k*(z^i)⁻¹
    have h1 : a ≠ 1 := by
      intro hh
      have : z^k=z^i := by
        calc
         _ = a*z^i := by dsimp [a]; rw [mul_assoc,inv_mul_cancel₀ hzi,mul_one]
         _ = _ := by rw [hh,one_mul]
      exact h (hz.pow_inj hk hi this)
    have hpow : a^N=1 := by
      dsimp [a]
      rw [mul_pow, ← pow_mul, mul_comm k N, pow_mul, hz.pow_eq_one, one_pow, one_mul,
        inv_pow, ← pow_mul, mul_comm i N, pow_mul, hz.pow_eq_one, one_pow, inv_one]
    have H := geom a N
    rw [hpow,sub_self] at H
    exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr h1)

theorem coeff_extract (p : Polynomial ℂ) (z : ℂ) {N i : ℕ} (hz : IsPrimitiveRoot z N)
    (hdeg : p.natDegree < N) (hi : i < N) :
  (∑ j ∈ range N, p.eval (z^j) * ((z^i)⁻¹)^j) / (N : ℂ) = p.coeff i := by
  have nz : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hi)
  apply (div_eq_iff nz).2
  calc
    _ = ∑ j ∈ range N, ∑ k ∈ range N, p.coeff k * (z^k * (z^i)⁻¹)^j := by
      apply sum_congr rfl; intro j hj
      rw [Polynomial.eval_eq_sum_range' hdeg,Finset.sum_mul]
      apply sum_congr rfl; intro k hk
      rw [mul_pow,←pow_mul, show j*k=k*j from Nat.mul_comm .., pow_mul]; ring
    _ = ∑ k ∈ range N, p.coeff k * (∑ j ∈ range N, (z^k * (z^i)⁻¹)^j) := by
      rw [sum_comm]; apply sum_congr rfl; intro k hk; rw [mul_sum]
    _ = _ := by
      calc
        _ = ∑ k ∈ range N, if k=i then p.coeff k*(N:ℂ) else 0 := by
          apply sum_congr rfl; intro k hk
          rw [orth z hz hi (mem_range.mp hk)]; split_ifs <;> simp
        _ = _ := by simp [hi]
theorem truncated_prime_bound (z z' : ℂ) (hz : ‖z‖=1) (hz' : ‖z'‖=1)
    (d K : ℕ) :
   ‖(1-z'^d)*(∑ u ∈ range (K+1),z^(u*d))‖ ≤ 2*(K+1:ℕ) := by
  rw [norm_mul]
  have h1 : ‖1-z'^d‖ ≤ 2 := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖z'^d‖ := norm_sub_le _ _
      _ = _ := by norm_num [hz']
  have h2 : ‖∑ u ∈ range (K+1),z^(u*d)‖ ≤ (K+1:ℕ) := by
    calc
      _ ≤ ∑ u ∈ range (K+1), ‖z^(u*d)‖ := norm_sum_le _ _
      _ = _ := by simp [hz]
  exact_mod_cast mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
theorem bi_extract (p q : Polynomial ℂ) (z : ℂ) {N i h : ℕ} (hz : IsPrimitiveRoot z N)
    (hp : p.natDegree < N) (hq : q.natDegree < N) (hi : i<N) (hh : h<N) :
    (∑ s ∈ range N, ∑ t ∈ range N,
        (p.eval (z^s)*((z^i)⁻¹)^s)*(q.eval (z^t)*((z^h)⁻¹)^t)) / (N:ℂ)^2 =
      p.coeff i * q.coeff h := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, pow_two, mul_div_mul_comm, coeff_extract p z hz hp hi,
    coeff_extract q z hz hq hh]
end Score5Filter

end
section
-- FourRowMarker
open Finset
namespace Score5Markers
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def multiplicity (S : Fin 4 → Finset ι) (p : ι) : ℕ :=
  ∑ r : Fin 4, if p ∈ S r then 1 else 0

theorem defactor (S : Fin 4 → Finset ι) (x : ι → ℂ) :
    ∏ r : Fin 4, ∏ p ∈ S r, x p = ∏ p, x p ^ multiplicity S p := by
  classical
  calc
    _ = ∏ r : Fin 4, ∏ p, x p ^ (if p ∈ S r then 1 else 0 : ℕ) := by
      apply prod_congr rfl; intro r _
      calc
        _ = ∏ p ∈ S r, x p ^ (if p∈S r then 1 else 0 : ℕ) :=
          prod_congr rfl (fun p hp => by simp [hp])
        _ = _ := prod_subset (subset_univ _) (fun p _ hp => by simp [hp])
    _ = _ := by rw [prod_comm]; apply prod_congr rfl; intro p _; rw [prod_pow_eq_pow_sum];rfl



theorem four_row_tensor {T : Type} [Fintype T] (S : Fin 4 → Finset ι)
    (mu : ι → T → ℂ) (z : ι → T → ℂ) (weight : ι → ℂ)
    (hm : ∀ p k, k≤4 → (∑ t, mu p t * z p t ^ k) = if k=0 then 1 else if k=1 then weight p else 0) :
    (∑ pick : ι → T, (∏ p, mu p (pick p)) *
      (∏ r : Fin 4, ∏ p ∈ S r, z p (pick p))) =
    ∏ p, if multiplicity S p = 0 then 1 else if multiplicity S p=1 then weight p else 0 := by
  classical
  simp_rw [defactor S, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => T) (fun p t => mu p t * z p t ^ multiplicity S p)]
  apply prod_congr rfl;intro p _
  apply hm
  unfold multiplicity
  rw [Fin.sum_univ_four]
  split_ifs <;> decide
end
end Score5Markers
end
section
-- WeakOffdiag
open Finset Polynomial
open scoped Classical
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]



theorem full (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y) (hn : ∀ x, ‖ψ x‖=1)
    (hne : ∃ x, ψ x ≠ 1) (D X : Polynomial K) (n : ℕ) :
    (∑ c ∈ (Mi.M K n).filter (fun c => IsCoprime c D),
      ∑ w ∈ Mi.V K n, Mi.E ψ c (w*X)) =
    (Fintype.card K : ℂ)^n *
      ((((Mi.M K n).filter (fun c => IsCoprime c D)).filter (fun c => c ∣ X)).card : ℂ) := by
  have h0 : ψ 0 = 1 := by
    have hne0 : ψ 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    exact mul_left_cancel₀ hne0 (by rw [mul_one, ← ha, add_zero])
  let U := (Mi.M K n).filter (fun c => IsCoprime c D)
  calc
    _ = ∑ c ∈ U.filter (fun c => c ∣ X), ∑ w ∈ Mi.V K n, Mi.E ψ c (w*X) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro c hc hc'
      have hnd : ¬c ∣ X := fun hd => hc' (mem_filter.mpr ⟨hc,hd⟩)
      obtain ⟨hcm,hcn⟩ := Mi.miff.mp (mem_filter.mp hc).1
      have hz := Mi.cancel ψ ha hne c X hcm hnd
      rw [hcn] at hz
      simpa only [mul_comm X] using hz
    _ = ∑ _c ∈ U.filter (fun c => c ∣ X), (Fintype.card K : ℂ)^n := by
      refine sum_congr rfl ?_
      intro c hc
      have hd := (mem_filter.mp hc).2
      have hw (w : Polynomial K) : Mi.E ψ c (w*X) = 1 := by
        unfold Mi.E
        rw [EuclideanDomain.mod_eq_zero.mpr (dvd_mul_of_dvd_right hd w),coeff_zero,h0]
      simp [hw,Mi.cardV]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

set_option maxHeartbeats 800000 in
theorem restricted_ramanujan (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x ≠ 1) (D X : Polynomial K) (r : ℕ) :
    let q : ℂ := Fintype.card K
    let U := fun i => (Mi.M K i).filter (fun c => IsCoprime c D)
    let d := fun i => (((U i).filter (fun c => c ∣ X)).card : ℂ)
    let B := fun i => (((Mi.M K i).filter (fun F => ∀ P : Polynomial K,
        Irreducible P → P ∣ F → P ∣ D)).card : ℂ)
    (∑ c ∈ U r, ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*X)) =
     ∑ i ∈ range (r+1), q^(r-i) * B i * (d (r-i) - if i=r then 0 else d (r-i-1)) := by
  let U (i : ℕ) := (Mi.M K i).filter (fun c => IsCoprime c D)
  let d (i : ℕ) : ℂ := ((U i).filter (fun c => c ∣ X)).card
  let B (i : ℕ) : ℂ := ((Mi.M K i).filter (fun F => ∀ P : Polynomial K, Irreducible P → P ∣ F → P ∣ D)).card
  let S (i : ℕ) := ∑ c ∈ U i, ∑ w ∈ (Mi.V K i).filter (fun w => IsCoprime w c), Mi.E ψ c (w*X)
  exact Mi.conv (Fintype.card K : ℂ) (fun i => (U i).card) B S d (Mi.cardConv D)
    (fun n => (Mi.reidx ψ D X n).trans (full ψ ha hn hne D X n)) r


theorem short_cancel (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hne : ∃ x, ψ x ≠ 1) {A θ : Polynomial K} (hA : A.Monic) {a H : ℕ}
    (hd : A.natDegree=a) (hle : H≤a) (hH : 0 < H)
    (hlarge : ¬ (θ % A).degree < (↑(a-H:ℕ) : WithBot ℕ)) :
    (∑ t ∈ Mi.V K H, Mi.E ψ A (θ*t)) = 0 := by
  have hdg : (θ % A).degree < (a : WithBot ℕ) := by
    simpa [degree_eq_natDegree hA.ne_zero,hd] using degree_mod_lt θ hA.ne_zero
  have hk : a-H<a := by omega
  have hy : (θ % A + X^(a-H)).degree < (a : WithBot ℕ) :=
    (degree_add_le _ _).trans_lt (max_lt hdg (by rw [degree_X_pow];exact WithBot.coe_lt_coe.mpr hk))
  obtain ⟨v,hv⟩ := hne
  obtain ⟨l,hl,he⟩ := Mi.pick A (θ % A+X^(a-H)) (a-H) a hA hd hk hy
    (by simpa only [add_sub_cancel_right] using hlarge) v
  rw [add_sub_cancel_right] at he
  have hh : a-(a-H)=H := by omega
  rw [hh] at hl
  have heq : θ*l % A = l*(θ % A) % A := by
    rw [mul_comm θ, Polynomial.mul_mod l θ A, Polynomial.mul_mod l (θ % A) A,
      (Polynomial.mod_eq_self_iff hA.ne_zero).mpr (degree_mod_lt θ hA.ne_zero)]
  refine Mi.orth _ (fun t => Mi.E ψ A (θ*t)) l ?_ ?_ ?_
  · unfold Mi.E
    rwa [heq,hd,he]
  · intro t
    rw [mul_add,Mi.eadd ψ ha]
  · intro t ht
    exact Mi.memV.mpr ((degree_add_le _ _).trans_lt (max_lt (Mi.memV.mp ht) hl))

end DSWWeak

namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem smallres_count (den : Finset (Polynomial K)) (θ : Polynomial K) (k T : ℕ)
    (h : ∀ b ∈ Mi.V K k, (den.filter (fun A => A ∣ θ-b)).card ≤ T) :
    (den.filter (fun A => (θ % A).degree < k)).card ≤ (Fintype.card K)^k * T := by
  classical
  let S (b : Polynomial K) := den.filter (fun A => A ∣ θ-b)
  refine (card_le_card (show den.filter (fun A => (θ % A).degree < k) ⊆
      (Mi.V K k).biUnion S from ?_)).trans ?_
  · intro A hA
    obtain ⟨hm,hs⟩ := mem_filter.mp hA
    refine mem_biUnion.mpr ⟨θ % A,Mi.memV.mpr hs,mem_filter.mpr ⟨hm,?_⟩⟩
    refine ⟨θ/A,?_⟩
    rw [EuclideanDomain.mod_eq_sub_mul_div,sub_sub_cancel]
  · simpa [Mi.cardV] using card_biUnion_le_card_mul (Mi.V K k) S T h



theorem short_total (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x ≠1)
    (den : Finset (Polynomial K)) {a H : ℕ} (hle : H≤a) (hH : 0<H)
    (hden : ∀ A ∈ den, A.Monic ∧ A.natDegree=a) (θ : Polynomial K) (T : ℕ)
    (hfib : ∀ b ∈ Mi.V K (a-H), (den.filter (fun A => A ∣ θ-b)).card ≤ T) :
    ‖∑ A ∈ den, ∑ t ∈ Mi.V K H, Mi.E ψ A (θ*t)‖ ≤ (Fintype.card K : ℝ)^a*T := by
  classical
  let S := den.filter (fun A => (θ % A).degree < (a-H:ℕ))
  have heq : ∑ A ∈ den, ∑ t ∈ Mi.V K H, Mi.E ψ A (θ*t) =
      ∑ A ∈ S, ∑ t ∈ Mi.V K H, Mi.E ψ A (θ*t) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro A hA hnot
    exact short_cancel ψ ha hne (hden A hA).1 (hden A hA).2 hle hH
      (fun h => hnot (mem_filter.mpr ⟨hA,h⟩))
  rw [heq]
  calc
    _ ≤ ∑ A ∈ S, ∑ t ∈ Mi.V K H, ‖Mi.E ψ A (θ*t)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ = (S.card : ℝ) * (Fintype.card K : ℝ)^H := by simp [Mi.E,hn,Mi.cardV]
    _ ≤ ((Fintype.card K : ℝ)^(a-H)*T) * (Fintype.card K : ℝ)^H := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast smallres_count den θ (a-H) T hfib
    _ = _ := by rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hle]

end DSWWeak

namespace DSWWeak


lemma abs_inversion (q T : ℝ) (hq : 0<q) {r : ℕ} (B d : ℕ → ℕ)
    (h : ∀ i ≤ r, (d i : ℝ) ≤ T) :
    ‖∑ i ∈ range (r+1), (q:ℂ)^(r-i) * (B i : ℂ) *
       ((d (r-i) : ℂ) - if i=r then 0 else (d (r-i-1) : ℂ))‖ ≤
    q^r * (2*T) * ∑ i ∈ range (r+1), ((B i:ℝ) / q^i) := by
  have hT : 0≤T := (Nat.cast_nonneg _).trans (h 0 (Nat.zero_le _))
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  have hir : i≤r := by simpa using mem_range.mp hi
  have hx : ‖(d (r-i):ℂ) - (if i=r then 0 else (d (r-i-1):ℂ))‖ ≤ 2*T := by
    refine (norm_sub_le _ _).trans ?_
    have hleft : ‖(d (r-i):ℂ)‖ ≤ T := by simpa using h (r-i) (by omega)
    have hright : ‖(if i=r then 0 else (d (r-i-1):ℂ))‖ ≤ T := by
      split_ifs <;> simp_all [h (r-i-1) (by omega)]
    linarith
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq,
    Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_
  have hpp : q^r=q^(r-i)*q^i := by rw [←pow_add,Nat.sub_add_cancel hir]
  rw [hpp]
  field_simp
end DSWWeak
end
end
section
-- WeakPolyDivisor
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma fac_card_le (X : Polynomial K) : (normalizedFactors X).card ≤ X.natDegree := by
  have p : ∀ t ∈ (normalizedFactors X).map natDegree, 1 ≤ t := by
    intro t ht
    obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp ht
    exact (irreducible_of_normalized_factor P hP).natDegree_pos
  have h := Multiset.card_nsmul_le_sum p
  simpa [sum_natDegree_normalizedFactors] using h

theorem divisor_split (X : Polynomial K) (hX : X ≠ 0) (s k : ℕ) :
    ((Mi.M K s).filter (fun A => A ∣ X)).card ≤
      (X.natDegree+1)^((Mi.V K k).card) *
      2^(((normalizedFactors X).filter (fun P => P ∉ Mi.V K k)).card) := by
  classical
  let V := Mi.V K k
  let S := (Mi.M K s).filter (fun A => A ∣ X)
  let hi (A : Polynomial K) := (normalizedFactors A).filter (fun P => P ∉ V)
  let F (A : Polynomial K) (P : V) : Fin (X.natDegree+1) :=
    Fin.ofNat _ ((normalizedFactors A).count P.val)
  have hcount (A : Polynomial K) (hA : A ∈ S) (P : Polynomial K) :
      (normalizedFactors A).count P < X.natDegree+1 := by
    have ha := (Mi.miff.mp (mem_filter.mp hA).1).1
    have hfac := (dvd_iff_normalizedFactors_le_normalizedFactors ha.ne_zero hX).mp (mem_filter.mp hA).2
    exact Nat.lt_succ_of_le (((Multiset.count_le_card P _).trans (Multiset.card_le_card hfac)).trans (fac_card_le X))
  let T := (univ : Finset (V → Fin (X.natDegree+1))) ×ˢ (hi X).powerset.toFinset
  have hiT : S.card ≤ T.card := by
    apply card_le_card_of_injOn (fun A => (F A,hi A))
    · intro A hA
      have ha := (Mi.miff.mp (mem_filter.mp hA).1).1
      have he := (dvd_iff_normalizedFactors_le_normalizedFactors ha.ne_zero hX).mp (mem_filter.mp hA).2
      apply mem_product.mpr
      refine ⟨mem_univ _,Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr ?_)⟩
      exact Multiset.filter_le_filter (fun P => P ∉ V) he
    · intro A hA B hB eq
      have e1 := congrArg Prod.fst eq
      have e2 := congrArg Prod.snd eq
      have e : normalizedFactors A = normalizedFactors B := by
        apply Multiset.ext.mpr
        intro P
        by_cases hP : P ∈ V
        · have hx := congrArg Fin.val (congrFun e1 ⟨P,hP⟩)
          simpa [F,Fin.ofNat,Nat.mod_eq_of_lt (hcount _ hA P),Nat.mod_eq_of_lt (hcount _ hB P)] using hx
        · have hx := congrArg (Multiset.count P) e2
          simpa [hi,Multiset.count_filter,hP] using hx
      obtain ⟨ha,_⟩ := Mi.miff.mp (mem_filter.mp hA).1
      obtain ⟨hb,_⟩ := Mi.miff.mp (mem_filter.mp hB).1
      have eqp := congrArg Multiset.prod e
      simpa [prod_normalizedFactors_eq ha.ne_zero,prod_normalizedFactors_eq hb.ne_zero,
        ha.normalize_eq_self,hb.normalize_eq_self] using eqp
  refine hiT.trans ?_
  unfold T
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  refine Nat.mul_le_mul_left _ ?_
  have h := Multiset.card_le_card (Multiset.dedup_le ((hi X).powerset))
  simpa [Multiset.card_toFinset,Multiset.card_powerset, hi,V] using h

end DSWWeak

namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem high_card_mul (X : Polynomial K) (k : ℕ) :
    ((normalizedFactors X).filter (fun P => P ∉ Mi.V K k)).card * k ≤ X.natDegree := by
  classical
  let S := (normalizedFactors X).filter (fun P => P ∉ Mi.V K k)
  have hp : ∀ t ∈ S.map natDegree, k≤t := by
    intro t ht
    obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp ht
    obtain ⟨_,hle⟩ := Multiset.mem_filter.mp hP
    by_contra! lt
    exact hle (Mi.memV.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr lt)))
  have hc := Multiset.card_nsmul_le_sum hp
  have hsum : (S.map natDegree).sum ≤ ((normalizedFactors X).map natDegree).sum := by
    obtain ⟨t,ht⟩ := exists_add_of_le (Multiset.filter_le (fun P => P ∉ Mi.V K k) (normalizedFactors X))
    change (S.map natDegree).sum ≤ _
    conv_rhs => rw [ht,Multiset.map_add,Multiset.sum_add]
    exact Nat.le_add_right _ _
  exact (show S.card*k ≤ (S.map natDegree).sum by simpa using hc).trans
    (hsum.trans_eq (sum_natDegree_normalizedFactors X))




theorem monic_divisor_count (X : Polynomial K) (hX : X ≠ 0) (s k : ℕ) (hk : 0<k) :
    ((Mi.M K s).filter (fun A => A ∣ X)).card ≤
      (X.natDegree+1)^((Fintype.card K)^k) * 2^(X.natDegree/k) := by
  have h := divisor_split X hX s k
  rw [Mi.cardV] at h
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  exact Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le hk).mpr (high_card_mul X k))
end DSWWeak

namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]


theorem smooth_count (D : Polynomial K) (hD : D≠0) (i : ℕ) :
    ((Mi.M K i).filter (fun F => ∀ P : Polynomial K, Irreducible P → P ∣ F → P ∣ D)).card ≤
       (i+1)^(normalizedFactors D).toFinset.card := by
  classical
  let primes := (normalizedFactors D).toFinset
  let S := (Mi.M K i).filter (fun F => ∀ P : Polynomial K, Irreducible P → P ∣ F → P ∣ D)
  let f (A : Polynomial K) (P : primes) : Fin (i+1) :=
    Fin.ofNat _ ((normalizedFactors A).count P.val)
  have hshort (A : Polynomial K) (ha : A∈S) (P : Polynomial K) :
      (normalizedFactors A).count P < i+1 := by
    obtain ⟨_,hi⟩ := Mi.miff.mp (mem_filter.mp ha).1
    exact Nat.lt_succ_of_le (((Multiset.count_le_card _ _).trans (fac_card_le A)).trans_eq hi)
  have hzero (A : Polynomial K) (ha : A∈S) (P : Polynomial K) (hp : P∉primes) :
      (normalizedFactors A).count P = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro hm
    obtain ⟨hir,hmon,hdvd⟩ := (Polynomial.mem_normalizedFactors_iff (Mi.miff.mp (mem_filter.mp ha).1).1.ne_zero).mp hm
    exact hp (Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hD).mpr
      ⟨hir,hmon,(mem_filter.mp ha).2 _ hir hdvd⟩))
  have he : S.card ≤ (univ : Finset (primes → Fin (i+1))).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro A hA B hB e
    have ed : normalizedFactors A = normalizedFactors B := by
      apply Multiset.ext.mpr
      intro p
      by_cases hp : p ∈ primes
      · have h := congrArg Fin.val (congrFun e ⟨p,hp⟩)
        simpa [f,Fin.ofNat,Nat.mod_eq_of_lt (hshort _ hA _),Nat.mod_eq_of_lt (hshort _ hB _)] using h
      · rw [hzero _ hA _ hp,hzero _ hB _ hp]
    have a := (Mi.miff.mp (mem_filter.mp hA).1).1
    have b := (Mi.miff.mp (mem_filter.mp hB).1).1
    simpa [prod_normalizedFactors_eq a.ne_zero,prod_normalizedFactors_eq b.ne_zero,a.normalize_eq_self,b.normalize_eq_self] using congrArg Multiset.prod ed
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using he
end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WeakCounting
namespace BreachPort
section
-- WeakRamanujanBound
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
noncomputable section

namespace DSWWeak
def primeConstant (m : ℕ) : ℝ := ∑' i : ℕ, ((i:ℝ)+1)^m / 2^i

lemma summable_shifted (m : ℕ) : Summable (fun i : ℕ => ((i:ℝ)+1)^m / 2^i) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) m (r:=(2:ℝ)⁻¹) (by norm_num)
  have hs := ((summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)^m * ((2:ℝ)⁻¹)^n) 1).mpr h).mul_left (2:ℝ)
  refine hs.congr (fun i => ?_)
  simp only [Nat.cast_add,Nat.cast_one,pow_succ,inv_pow,div_eq_mul_inv]
  ring

lemma mass_bound (m r : ℕ) (q : ℝ) (hq : 2≤q) (B : ℕ→ℕ)
    (h : ∀ i≤r, B i ≤ (i+1)^m) :
    (∑ i ∈ range (r+1), (B i:ℝ) / q^i) ≤ primeConstant m := by
  calc
    _ ≤ ∑ i ∈ range (r+1), ((i:ℝ)+1)^m/2^i := by
      apply sum_le_sum
      intro i hi
      have hi' : i≤r := by simpa using mem_range.mp hi
      apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ (by norm_num) hq i)
      exact_mod_cast h i hi'
    _ ≤ _ := (summable_shifted m).sum_le_tsum _ (by intros;positivity)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]



theorem ramanujan_bound (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x ≠ 1) (D X : Polynomial K)
    (hD : D≠0) (hX : X≠0) (r k m : ℕ) (hk : 0<k)
    (hm : (normalizedFactors D).toFinset.card ≤ m) :
    let q : ℝ := Fintype.card K
    let tau : ℕ := (X.natDegree+1)^((Fintype.card K)^k) * 2^(X.natDegree/k)
    ‖∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c D),
       ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*X)‖ ≤
      q^r * (2*tau) * primeConstant m := by
  let q : ℝ := Fintype.card K
  let U (i : ℕ) := (Mi.M K i).filter (fun c => IsCoprime c D)
  let d (i : ℕ) := ((U i).filter (fun c => c ∣ X)).card
  let B (i : ℕ) := ((Mi.M K i).filter (fun F => ∀ P : Polynomial K, Irreducible P → P ∣ F → P ∣ D)).card
  let T : ℕ := (X.natDegree+1)^((Fintype.card K)^k) * 2^(X.natDegree/k)
  have hd (i : ℕ) : d i ≤ T := by
    refine (card_le_card (show (U i).filter (fun c => c ∣ X) ⊆ (Mi.M K i).filter (fun c => c ∣ X) from ?_)).trans (monic_divisor_count X hX i k hk)
    exact fun c hc => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hc).1).1,(mem_filter.mp hc).2⟩
  have hB (i : ℕ) : B i ≤ (i+1)^m := (smooth_count D hD i).trans (Nat.pow_le_pow_right (by omega) hm)
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hq : (2:ℝ) ≤ q := by dsimp [q]; exact_mod_cast hq2
  have eq := restricted_ramanujan ψ ha hn hne D X r
  change ‖_‖ ≤ q^r*(2*(T:ℝ))*primeConstant m
  rw [eq]
  change ‖∑ i ∈ range (r+1), (q:ℂ)^(r-i) * (B i:ℂ) *
    ((d (r-i):ℂ) - if i=r then 0 else (d (r-i-1):ℂ))‖ ≤ _
  refine (abs_inversion q T (by linarith) B d (fun i _ => by exact_mod_cast hd i)).trans ?_
  exact mul_le_mul_of_nonneg_left (mass_bound m r q hq B (fun i _ => hB i)) (by positivity)
end DSWWeak
end
end
section
-- WeakTruePhase
open Finset Polynomial
open scoped Classical
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma char_zero (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y) (hn : ∀ x, ‖ψ x‖=1) :
    ψ 0=1 := by
  have hne : ψ 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hn];norm_num)
  exact mul_left_cancel₀ hne (by rw [mul_one,←ha,add_zero])




theorem common_phase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y) (hn : ∀ x, ‖ψ x‖=1)
    (A z : ι → Polynomial K) (hA : ∀ i, (A i).Monic) (θ : Polynomial K) :
    (∏ i, Mi.E ψ (A i) (θ*z i)) =
    Mi.E ψ (∏ i, A i) (θ*(∑ i, z i *∏ k ∈ univ.erase i, A k)) := by
  classical
  let D := ∏ i, A i
  have e0 : Mi.E ψ D 0 = 1 := by simp [Mi.E,char_zero ψ ha hn]
  have addall (s : Finset ι) (x : ι → Polynomial K) :
      Mi.E ψ D (∑ i ∈ s, x i) = ∏ i ∈ s, Mi.E ψ D (x i) := by
    induction s using Finset.induction_on with
    | empty => simpa using e0
    | insert i s h ih => simp only [sum_insert h,prod_insert h,Mi.eadd ψ ha,ih]
  rw [mul_sum,addall]
  apply prod_congr rfl
  intro i _
  let B := ∏ k ∈ univ.erase i, A k
  have hb : B.Monic := monic_prod_of_monic _ _ (fun j _ => hA j)
  have eq : B*A i = D := Finset.prod_erase_mul _ _ (mem_univ i)
  have h := Mi.liftE ψ B (A i) (θ*z i) hb (hA i)
  rw [eq] at h
  simpa only [mul_left_comm,mul_assoc,mul_comm] using h.symm




theorem numerator_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A z t : ι → Polynomial K) (c : Polynomial K) (hz : ∀ i, c ∣ A i*z i-1) :
    c ∣ (∏ i, A i)*(∑ i, t i*z i) - ∑ i, t i * ∏ k ∈ univ.erase i, A k := by
  classical
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  let B := ∏ k ∈ univ.erase i, A k
  have h : B*A i=∏ k, A k := Finset.prod_erase_mul _ _ (mem_univ i)
  rw [←h]
  change c ∣ B*A i*(t i*z i)-t i*B
  rw [show B*A i*(t i*z i)-t i*B=(t i*B)*(A i*z i-1) by ring]
  exact dvd_mul_of_dvd_right (hz i) _

end DSWWeak
end
end
section
-- WeakRoughDegree
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem length_bound (ds : Multiset ℕ) (κ : ℝ) (n M : ℕ)
    (hn : 0<n) (hκ : 0<κ) (hM : 1≤κ*(M:ℝ))
    (hd : ∀ d∈ds, κ*(n:ℝ)<(d:ℝ)) (hs : ds.sum ≤ n) : ds.card ≤ M := by
  let z := ds.map (fun d : ℕ => (d:ℝ))
  have hem : ∀ d∈z, κ*(n:ℝ)≤d := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ht
    exact (hd i hi).le
  have h := Multiset.card_nsmul_le_sum hem
  have zeq : z.sum = (ds.sum:ℝ) := by
    dsimp [z]
    induction ds using Multiset.induction_on with
    | empty => simp
    | cons i d ih => simp [ih]
  have hbase : (ds.card:ℝ)*(κ*(n:ℝ)) ≤ n := by
    simpa [z,zeq] using (show (z.card:ℝ)*(κ*(n:ℝ)) ≤ n from
      (by simpa only [nsmul_eq_mul] using h : (z.card:ℝ)*(κ*(n:ℝ)) ≤ z.sum).trans
        (zeq.trans_le (by exact_mod_cast hs)))
  have nf : (0:ℝ)<n := by exact_mod_cast hn
  have hmn : (n:ℝ)≤κ*(M:ℝ)*n := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hM nf.le
  have hg : (ds.card:ℝ) ≤ M := by
    apply le_of_mul_le_mul_right _ (mul_pos hκ nf)
    calc
      _ ≤ (n:ℝ) := hbase
      _ ≤ κ*(M:ℝ)*n := hmn
      _ = _ := by ring
  exact_mod_cast hg

theorem prod_factors_length (A : Fin 4→Polynomial K)
    (ha : ∀ i, A i≠0) (M : ℕ) (h : ∀ i, (normalizedFactors (A i)).card ≤ M) :
    (normalizedFactors (∏ i,A i)).toFinset.card ≤ 4*M := by
  have z0 := ha (0:Fin 4)
  have z1 := ha (1:Fin 4)
  have z2 := ha (2:Fin 4)
  have z3 := ha (3:Fin 4)
  have hb : ((normalizedFactors (∏ i,A i)).toFinset.card) ≤ (normalizedFactors (∏ i,A i)).card := by
    simpa only [Multiset.card_toFinset] using Multiset.card_le_card (Multiset.dedup_le (normalizedFactors (∏ i,A i)))
  refine hb.trans ?_
  rw [Fin.prod_univ_four,normalizedFactors_mul (mul_ne_zero (mul_ne_zero z0 z1) z2) z3,
    normalizedFactors_mul (mul_ne_zero z0 z1) z2,normalizedFactors_mul z0 z1]
  simp only [Multiset.card_add]
  have h0:= h (0:Fin 4)
  have h1:= h (1:Fin 4)
  have h2:= h (2:Fin 4)
  have h3:= h (3:Fin 4)
  omega

end DSWWeak
end
end
section
-- WeakTauGrowth
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWWeak



theorem tau_uniform {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (δ : ℝ) (hδ : 0<δ) (C : ℕ) :
    ∃ k : ℕ, 0<k ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d≤C*n →
      ((d:ℝ)+1)^((Fintype.card K)^k) * (2:ℝ)^(d/k) ≤
          (Fintype.card K : ℝ) ^ (δ*(n:ℝ)) := by
  let q : ℝ := Fintype.card K
  have hq2n : 2≤Fintype.card K := Fintype.one_lt_card
  have hq : 2≤q := by dsimp [q]; exact_mod_cast hq2n
  have hqpos : 0<q := by linarith
  have hq1 : 1<q := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt ((2*(C:ℝ))/δ)
  have hK : (0:ℝ)<k := lt_of_le_of_lt (by positivity) hk
  have hki : 0<k := by exact_mod_cast hK
  have heps : (C:ℝ) ≤ δ/2*k := by
    have h := (div_lt_iff₀ hδ).mp hk
    nlinarith
  let v := (Fintype.card K)^k
  let c : ℝ := (C:ℝ)+1
  have hc : 0<c := by dsimp [c]; positivity
  let b : ℝ := δ/2*Real.log q
  have hb : 0<b := mul_pos (by positivity) (Real.log_pos hq1)
  have ho := ((isLittleO_pow_exp_pos_mul_atTop v hb).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show 0<1/c^v by positivity)
  refine ⟨k,hki,?_⟩
  filter_upwards [ho,eventually_ge_atTop (1:ℕ)] with n h hn
  intro d hd
  have hlow (d : ℕ) (hd' : d≤C*n) :
      ((d:ℝ)+1)^v ≤ Real.exp (b*(n:ℝ)) := by
    have hd'' : (d:ℝ)≤(C:ℝ)*n := by exact_mod_cast hd'
    have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    have hne : 0≤(n:ℝ)^v := by positivity
    have h' : (n:ℝ)^v ≤ (1/c^v)*Real.exp (b*(n:ℝ)) := by
      simpa only [Function.comp_apply, Real.norm_eq_abs,abs_of_nonneg hne,
        abs_of_pos (Real.exp_pos _)] using h
    have ha : (d:ℝ)+1 ≤ c*(n:ℝ) := by dsimp [c]; nlinarith
    calc
      _ ≤ (c*(n:ℝ))^v := pow_le_pow_left₀ (by positivity) ha _
      _ = c^v*(n:ℝ)^v := mul_pow _ _ _
      _ ≤ c^v*((1/c^v)*Real.exp (b*(n:ℝ))) := by gcongr
      _ = _ := by field_simp
  have high : ((d/k : ℕ):ℝ) ≤ δ/2*(n:ℝ) := by
    have hl : ((d/k : ℕ):ℝ)*(k:ℝ) ≤ (d:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self d k
    have hd' : (d:ℝ) ≤ (C:ℝ)*n := by exact_mod_cast hd
    apply (le_of_mul_le_mul_right _ hK)
    calc
      _ ≤ (C:ℝ)*n := hl.trans hd'
      _ ≤ (δ/2*k)*(n:ℝ) := mul_le_mul_of_nonneg_right heps (by positivity)
      _ = _ := by ring
  have eh : Real.exp (b*(n:ℝ))=q^(δ/2*(n:ℝ)) := by
    rw [Real.rpow_def_of_pos hqpos];congr 1;dsimp [b];ring
  have hx' : (2:ℝ)^(d/k) ≤ q^(δ/2*(n:ℝ)) := by
    calc
      _ ≤ q^(d/k) := pow_le_pow_left₀ (by norm_num) hq _
      _ = q^((d/k : ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1.le high
  calc
    _ ≤ q^(δ/2*(n:ℝ)) * q^(δ/2*(n:ℝ)) :=
      mul_le_mul ((hlow _ hd).trans_eq eh) hx' (by positivity) (Real.rpow_nonneg hqpos.le _)
    _ = _ := by rw [←Real.rpow_add hqpos];congr 1;ring
end DSWWeak
end
end
section
-- WeakInfinity
open Finset Polynomial
open scoped Classical
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem shift_minus (k j : ℕ) {u b : Polynomial K} (hu : u∈Mi.V K j) (hu0 : u ≠0)
    (hb : b∈Mi.V K k) :
    X^k*u-b ≠ 0 ∧ (X^k*u-b).natDegree ≤ k+j := by
  have hθ : (X^k:Polynomial K)*u ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu0
  have hθd : ((X^k:Polynomial K)*u).natDegree = u.natDegree+k := natDegree_X_pow_mul _ hu0
  have hu' := Mi.memV.mp hu
  rw [degree_eq_natDegree hu0] at hu'
  have hud : u.natDegree < j := WithBot.coe_lt_coe.mp hu'
  have hb' := Mi.memV.mp hb
  constructor
  · intro he
    have eq := sub_eq_zero.mp he
    rw [← eq,degree_eq_natDegree hθ] at hb'
    have hh : ((X^k:Polynomial K)*u).natDegree < k := WithBot.coe_lt_coe.mp hb'
    omega
  · refine natDegree_sub_le _ _ |>.trans (max_le ?_ ?_)
    · omega
    · by_cases hz : b=0
      · simp [hz]
      · rw [degree_eq_natDegree hz] at hb'
        have hh : b.natDegree < k := WithBot.coe_lt_coe.mp hb'
        omega

theorem fourth_infinity_bound (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x ≠1) (a H j k : ℕ)
    (hH : 0<H) (hle : H≤a) (hk : 0<k) (den : Finset (Polynomial K))
    (hes : den ⊆ Mi.M K a) :
    let q : ℝ := Fintype.card K
    let deg := (a-H)+j
    let B : ℕ := (deg+1)^((Fintype.card K)^k) * 2^(deg/k)
    (∑ u ∈ Mi.V K j,
        ‖∑ A ∈ den, ∑ t ∈ Mi.V K H, Mi.E ψ A (X^(a-H)*u*t)‖^4)
      ≤ q^(4*(a+H)) + q^j * (q^a*(B:ℝ))^4 := by
  let q : ℝ := Fintype.card K
  let d := (a-H)+j
  let B : ℕ := (d+1)^((Fintype.card K)^k) * 2^(d/k)
  let S (u : Polynomial K) := ‖∑ A ∈ den, ∑ t ∈ Mi.V K H, Mi.E ψ A (X^(a-H)*u*t)‖
  have hpos : 0≤q := Nat.cast_nonneg _
  have hmax (u : Polynomial K) : S u ≤ q^(a+H) := by
    calc
      _ ≤ ∑ A ∈ den, ∑ t ∈ Mi.V K H, ‖Mi.E ψ A (X^(a-H)*u*t)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
      _ = (den.card:ℝ)*q^H := by simp [Mi.E,hn,Mi.cardV,q]
      _ ≤ q^a*q^H := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hpos H)
        dsimp [q]; exact_mod_cast (card_le_card hes).trans_eq (Mi.cardM K a)
      _ = _ := (pow_add _ _ _).symm
  have hsmall (u : Polynomial K) (hu : u∈Mi.V K j) (h0 : u≠0) : S u ≤ q^a*B := by
    apply short_total ψ ha hn hne den hle hH (fun A hA => Mi.miff.mp (hes hA))
    intro b hb
    obtain ⟨hx, hdeg⟩ := shift_minus (a-H) j hu h0 hb
    refine (card_le_card (show den.filter (fun A => A ∣ X^(a-H)*u-b) ⊆
      (Mi.M K a).filter (fun A => A ∣ X^(a-H)*u-b) from fun A h => mem_filter.mpr
        ⟨hes (mem_filter.mp h).1,(mem_filter.mp h).2⟩)).trans ?_
    refine (monic_divisor_count _ hx a k hk).trans ?_
    apply Nat.mul_le_mul
    · exact Nat.pow_le_pow_left (by omega) _
    · exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right hdeg)
  have mem0 : (0:Polynomial K)∈Mi.V K j := Mi.memV.mpr (by simp)
  change (∑ u ∈ Mi.V K j, (S u)^4) ≤ _
  rw [← add_sum_erase _ _ mem0]
  apply add_le_add
  · have h := pow_le_pow_left₀ (norm_nonneg _) (hmax 0) 4
    change (S 0)^4 ≤ q^(4*(a+H))
    simpa only [←pow_mul,Nat.mul_comm 4] using h
  · calc
      _ ≤ ∑ _u ∈ (Mi.V K j).erase 0, (q^a*B)^4 := by
        refine sum_le_sum fun u hu => pow_le_pow_left₀ (norm_nonneg _) (hsmall u (mem_erase.mp hu).2 (mem_erase.mp hu).1) _
      _ = (((Mi.V K j).erase 0).card:ℝ)*(q^a*B)^4 := by simp
      _ ≤ q^j*(q^a*B)^4 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [q]; exact_mod_cast (card_le_card (erase_subset (0:Polynomial K) (Mi.V K j))).trans_eq (Mi.cardV K j)
end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.ZeroLossAbsorb
namespace BreachPort
section
-- ZeroLossAbsorb
open Filter
open scoped Topology
noncomputable section
namespace DSWWeak

theorem absorb_zero_coeff (q κ δ : ℝ) (hq : 1<q) (hκ : 0<κ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ a H : ℕ, H≤a → a≤n → ∀ ds : Multiset ℕ, ds.sum≤n →
    (∀ d∈ds, κ*(n:ℝ)<(d:ℝ)) →
    (((2*(a+H)+1)*16^(4*ds.card):ℕ):ℝ) ≤ q^(δ*(n:ℝ)) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (1/κ)
  have hM' : 1 ≤ κ*(M:ℝ) := by have h := (div_lt_iff₀ hκ).mp hM; linarith
  let C := (16:ℝ)^(4*M)
  have hC : 0<C := by dsimp[C]; positivity
  let B := δ*Real.log q
  have hB : 0<B := mul_pos hδ (Real.log_pos hq)
  have little := ((isLittleO_pow_exp_pos_mul_atTop 1 hB).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show 0<(5*C)⁻¹ by positivity)
  filter_upwards [little,eventually_ge_atTop (1:ℕ)] with n hn hn1
  intro a H hha han ds hd hrough
  have hs := length_bound ds κ n M hn1 hκ hM' hrough hd
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn1
  have h1 : (n:ℝ) ≤ (5*C)⁻¹*Real.exp (B*n) := by
    simpa only [Function.comp_apply,pow_one,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg n),abs_of_pos (Real.exp_pos _)] using hn
  have h2 : (16:ℝ)^(4*ds.card) ≤ C :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hs)
  have ha' : ((2*(a+H)+1:ℕ):ℝ) ≤ 5*n := by
    exact_mod_cast (show 2*(a+H)+1 ≤ 5*n by omega)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ (5*n)*C := mul_le_mul ha' h2 (by positivity) (by positivity)
    _ ≤ (5*((5*C)⁻¹*Real.exp (B*n)))*C := by gcongr
    _ = Real.exp (B*n) := by field_simp
    _ = q^(δ*(n:ℝ)) := by rw [Real.rpow_def_of_pos (zero_lt_one.trans hq)];congr 1;dsimp [B];ring
end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.CoprimeCost3
namespace BreachPort
section
-- CoprimeCost3
open Filter
open scoped Topology
noncomputable section
namespace DSWStrong
theorem coprime_cost {q κ δ:ℝ} (hq:1<q) (hκ:0<κ) (hδ:0<δ) (m:ℕ) (hm:4≤κ*(m:ℝ)) :
    ∃ N:ℕ, ∀ n≥N, ∀ ds:Multiset ℕ, ds.sum≤n → (∀d∈ds,κ*(n:ℝ)<(d:ℝ)) →
      2*(4*(n:ℝ)+1)^3*((5*(2*(m+1):ℕ):ℝ)^(4*ds.card)) ≤ q^(δ*(n:ℝ)) := by
  let K:ℝ:=5*(2*(m+1):ℕ)
  have hk:1≤K:=by dsimp[K];push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  let C:ℝ:=250*K^(4*m)
  have hC:0<C:=by dsimp [C];positivity
  let b:=δ*Real.log q
  have hb:0<b:=mul_pos hδ (Real.log_pos hq)
  have h := ((isLittleO_pow_exp_pos_mul_atTop 3 hb).comp_tendsto
      (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show 0<C⁻¹ by positivity)
  apply eventually_atTop.mp
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hn'
  intro ds hd hrough
  have hcard:=DSWWeak.length_bound ds κ n m hn' hκ (by linarith) hrough hd
  have powers:K^(4*ds.card)≤K^(4*m):=pow_le_pow_right₀ hk (Nat.mul_le_mul_left _ hcard)
  have npos:(1:ℝ)≤n:=by exact_mod_cast hn'
  have hc:(4*(n:ℝ)+1)^3≤(5*(n:ℝ))^3:=pow_le_pow_left₀ (by positivity) (by linarith) _
  have hu:(n:ℝ)^3≤C⁻¹*Real.exp (b*n):=by
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (show 0≤(n:ℝ)^3 by positivity),abs_of_pos (Real.exp_pos _)] using hn
  change 2*(4*(n:ℝ)+1)^3*K^(4*ds.card)≤_
  calc
    _ ≤ 2*(5*(n:ℝ))^3*K^(4*m) := by gcongr
    _ = C*(n:ℝ)^3 := by dsimp[C];ring
    _ ≤ C*(C⁻¹*Real.exp (b*n)) := mul_le_mul_of_nonneg_left hu hC.le
    _ = Real.exp (b*n) := by field_simp
    _ = q^(δ*(n:ℝ)) := by rw [Real.rpow_def_of_pos (zero_lt_one.trans hq)];congr 1;dsimp[b];ring
end DSWStrong
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WindowScaling
namespace BreachPort
section
-- WindowScaling
namespace Score5Window

def tau (a H r j : ℤ) : ℤ := min (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j)))
theorem descendant (a H R J t j i h l e : ℤ)
    (ht : t = tau a H R J) (hi : 0≤ i) (hh : 0≤h) (he : 0≤e)
    (hLB : a-H+t-j ≤ 2*(a+H)-t)
    (hlo : a-H+t-j-i ≤ l) (hhi : l < a-H+t-j+i) :
    t-i-h ≤ tau a H (l-h) (j+e) := by
  have h4 : t ≤ 4*H := ht ▸ min_le_left _ _
  unfold tau
  refine le_min (by omega) (le_min (by omega) ?_)
  exact le_trans (by omega : t-i-h ≤ l-h+H-a+(j+e)) (le_max_right _ _)
theorem zero_leaf (a H t j i h l : ℤ)
    (hH : H≤a) (hlo : a-H+t-j-i ≤ l) (hz : l-h=0) :
    t ≤ j+i+h := by omega
theorem negative_leaf (a H t j i h l : ℤ)
    (hLB : a-H+t-j ≤ 2*(a+H)-t) (hhi : l < a-H+t-j+i) :
    (l-h) - 2*(a+H) < i -t-h := by omega
end Score5Window
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.DescendantSaving
namespace BreachPort
section
-- DescendantSaving
namespace Score5Descend



theorem shrink {q η κ n t child K M : ℝ} (I h:ℕ) (hq:1<q) (he:0≤η) (he':η≤1)
    (hi:κ*n≤I) (hc:t-(I:ℝ)-h≤child) (hK:0≤K) (hM:0≤M)
    (hp:q^((1-η)*child)*K≤M) :
    q^((1-η)*t)*(K/q^(I+h)) ≤ q^(-η*κ*n)*M := by
  have hq0 := zero_lt_one.trans hq
  have eh : (1-η)*t - ((I:ℝ)+h) ≤ -η*κ*n + (1-η)*child := by
    have h1 := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr he')
    have h2 := mul_le_mul_of_nonneg_left hi he
    have h3 := mul_nonneg he (Nat.cast_nonneg h : 0≤(h:ℝ))
    nlinarith only [h1,h2,h3]
  have hpow := Real.rpow_le_rpow_of_exponent_le hq.le eh
  calc
    _ = q^((1-η)*t-((I:ℝ)+h))*K := by
      rw [Real.rpow_sub hq0, ← Nat.cast_add, Real.rpow_natCast]
      ring
    _ ≤ q^(-η*κ*n+(1-η)*child)*K := mul_le_mul_of_nonneg_right hpow hK
    _ = q^(-η*κ*n)*(q^((1-η)*child)*K) := by rw [Real.rpow_add hq0,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (Real.rpow_pos_of_pos hq0 _).le


theorem large_diagonal {q η t r N:ℝ} (i h:ℕ) (hq:1<q) (ht:0≤t) (he:0≤η)
    (hd:r-2*N ≤ (i:ℝ)-t-h) :
    q^((1-η)*t) * (q^(r-2*N)/q^(i+h)) ≤ 1 := by
  have hq0 := zero_lt_one.trans hq
  rw [←Real.rpow_natCast q (i+h), ←Real.rpow_sub hq0, ←Real.rpow_add hq0]
  apply Real.rpow_le_one_of_one_le_of_nonpos hq.le
  push_cast
  nlinarith [mul_nonneg he ht]
end Score5Descend
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.RecoveryCore
namespace BreachPort
section
-- Seat6Pair
namespace Seat6Pair
open Polynomial Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def Valid (a H : ℕ) (A t : K[X]) (z : K[X] × K[X] × K[X]) : Prop :=
  z.1.Monic ∧ z.2.1.Monic ∧ z.1*z.2.1=A ∧ z.1*z.2.2=t ∧ IsCoprime z.2.2 z.2.1 ∧
  z.1.natDegree<H ∧ z.2.1 ∈ Mi.M K (a-z.1.natDegree) ∧
  z.2.2 ∈ Mi.V K (H-z.1.natDegree) ∧ z.2.2≠0

theorem uniq_split (a H : ℕ) (A t : K[X]) (hA : A ∈ Mi.M K a)
    (ht : t ∈ Mi.V K H) (hne : t ≠ 0) :
    ∃! z : K[X] × K[X] × K[X], Valid a H A t z := by
  obtain ⟨hm,hd⟩ := Mi.miff.mp hA
  obtain ⟨V,B,s,hV,hB,h1,h2,h3⟩ := Mi.factor A t hm
  have hs : s≠0 := by intro he; apply hne; rw [← h2,he,mul_zero]
  have hdA : V.natDegree+B.natDegree=a := by rw [← natDegree_mul hV.ne_zero hB.ne_zero,h1,hd]
  have hdt : V.natDegree+s.natDegree=t.natDegree := by rw [← natDegree_mul hV.ne_zero hs,h2]
  have htN : t.natDegree < H := (natDegree_lt_iff_degree_lt hne).mpr (Mi.memV.mp ht)
  refine ⟨(V,B,s), ⟨hV,hB,h1,h2,h3,by dsimp;omega,Mi.miff.mpr ⟨hB,by dsimp;omega⟩,
    Mi.memV.mpr ((natDegree_lt_iff_degree_lt hs).mp (by dsimp;omega)),hs⟩,?_⟩
  rintro ⟨V',B',s'⟩ ⟨hV',hB',h1',h2',h3',_⟩
  obtain ⟨he₁,he₂,he₃⟩ := Mi.unique V B s V' B' s' hV hV' hB (h1.trans h1'.symm)
    (h2.trans h2'.symm) h3 h3'
  subst V'; subst B'; subst s';rfl

end Seat6Pair
end
section
-- Seat6Partition
noncomputable section
open Polynomial Finset
open scoped Classical
namespace Seat6Partition
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
abbrev Poly := Polynomial K
def rows (K : Type) [Field K] [Fintype K] [DecidableEq K] (a H : ℕ) :=
  (Mi.M K a) ×ˢ ((Mi.V K H).erase 0)
def slices (K : Type) [Field K] [Fintype K] [DecidableEq K] (a H : ℕ) :=
  ((range H).biUnion fun v => (Mi.M K v) ×ˢ ((Mi.M K (a-v)) ×ˢ ((Mi.V K (H-v)).erase 0))).filter
    (fun z => IsCoprime z.2.2 z.2.1)
def undo (z : Polynomial K × Polynomial K × Polynomial K) := (z.1*z.2.1,z.1*z.2.2)

theorem maps_in {a H : ℕ} (hH : H ≤ a) {z : Polynomial K × Polynomial K × Polynomial K}
    (hz : z ∈ slices K a H) :
    (undo z ∈ rows K a H) ∧ Seat6Pair.Valid a H (undo z).1 (undo z).2 z := by
  obtain ⟨⟨v,hvr,hm⟩,hcop⟩ := (show (∃ v ∈ range H,
      z ∈ (Mi.M K v) ×ˢ ((Mi.M K (a-v)) ×ˢ ((Mi.V K (H-v)).erase 0))) ∧ _ by
        simpa only [slices,mem_filter,mem_biUnion] using hz)
  obtain ⟨hV,hB,hSne,hS⟩ := (show z.1 ∈ Mi.M K v ∧ z.2.1 ∈ Mi.M K (a-v) ∧
      z.2.2≠0 ∧ z.2.2 ∈ Mi.V K (H-v) by simpa only [mem_product,mem_erase] using hm)
  have hvH := mem_range.mp hvr
  obtain ⟨hVm,hVd⟩ := Mi.miff.mp hV
  obtain ⟨hBm,hBd⟩ := Mi.miff.mp hB
  have hsd := (natDegree_lt_iff_degree_lt hSne).mpr (Mi.memV.mp hS)
  have hnon := mul_ne_zero hVm.ne_zero hSne
  have hprod : z.1*z.2.2 ∈ Mi.V K H := by
    apply Mi.memV.mpr
    apply (natDegree_lt_iff_degree_lt hnon).mp
    rw [natDegree_mul hVm.ne_zero hSne,hVd];omega
  constructor
  · refine mem_product.mpr ⟨Mi.miff.mpr ⟨hVm.mul hBm,?_⟩,mem_erase.mpr ⟨hnon,hprod⟩⟩
    dsimp [undo];rw [natDegree_mul hVm.ne_zero hBm.ne_zero,hVd,hBd];omega
  · refine ⟨hVm,hBm,rfl,rfl,hcop,?_,?_,?_,hSne⟩ <;> rw [hVd] <;> assumption

theorem sum_partition {T : Type*} [AddCommMonoid T] (a H : ℕ) (hH : H ≤ a)
    (F : Polynomial K × Polynomial K → T) :
    ∑ z ∈ slices K a H, F (undo z) = ∑ u ∈ rows K a H, F u := by
  classical
  apply Finset.sum_bij (fun z _ => undo z)
  · exact fun z hz => (maps_in hH hz).1
  · intro z hz z' hz' he
    have hU := (maps_in hH hz).1
    obtain ⟨hma,htne,ht⟩ := (show (undo z).1 ∈ Mi.M K a ∧ (undo z).2≠0 ∧
      (undo z).2 ∈ Mi.V K H by simpa only [rows,mem_product,mem_erase] using hU)
    exact (Seat6Pair.uniq_split a H _ _ hma ht htne).unique (maps_in hH hz).2 (by
      rw [he];exact (maps_in hH hz').2)
  · rintro ⟨A,t⟩ hu
    obtain ⟨hm,hne,ht⟩ := (show A ∈ Mi.M K a ∧ t≠0 ∧ t ∈ Mi.V K H by
      simpa only [rows,mem_product,mem_erase] using hu)
    obtain ⟨z,hz,_⟩ := Seat6Pair.uniq_split a H A t hm ht hne
    obtain ⟨hVm,hBm,h₁,h₂,hco,hvH,hB,hs,hn⟩ := hz
    refine ⟨z,mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,mem_range.mpr hvH,
      mem_product.mpr ⟨Mi.miff.mpr ⟨hVm,rfl⟩,mem_product.mpr ⟨hB,mem_erase.mpr ⟨hn,hs⟩⟩⟩⟩,hco⟩,
      Prod.ext h₁ h₂⟩
  · exact fun _ _ => rfl
end Seat6Partition
end
end
section
-- Seat6ByDegree
namespace Seat6ByDegree
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem unfold_slices (a H : ℕ) (F : K[X] × K[X] × K[X] → ℂ) :
    ∑ z ∈ Seat6Partition.slices K a H, F z =
    ∑ v ∈ range H, ∑ V ∈ Mi.M K v, ∑ A ∈ Mi.M K (a-v), ∑ t ∈ (Mi.V K (H-v)).erase 0,
      if IsCoprime t A then F (V,A,t) else 0 := by
  classical
  unfold Seat6Partition.slices
  rw [sum_filter,sum_biUnion]
  · simp only [sum_product]
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro z h1 h2
    exact hij ((Mi.miff.mp (mem_product.mp h1).1).2.symm.trans (Mi.miff.mp (mem_product.mp h2).1).2)
end
end Seat6ByDegree
end
section
-- Seat6ReducedResidue

noncomputable section
open Polynomial
namespace Seat6ReducedResidue
variable {K : Type} [Field K] [DecidableEq K]

theorem remainder_diff (x c : K[X]) : c ∣ x - x % c := by
  refine ⟨x / c, ?_⟩
  rw [EuclideanDomain.mod_eq_sub_mul_div]; ring

theorem div_bezout (B V W c : K[X]) (h : B*V+W*c=1) : c ∣ B*V-1 := by
  refine ⟨-W,?_⟩
  rw [← h]; ring

theorem mul_rem_cancel (B V z c : K[X]) (hc : c ≠ 0)
    (hz : z.degree<c.degree) (inv : c ∣ B*V-1) :
    (B*((V*z) % c)) % c=z := by
  have hreduce : (B*((V*z) % c)) % c=(B*V*z) % c := by
    symm
    apply Polynomial.mod_eq_of_dvd_sub
    convert dvd_mul_of_dvd_right (remainder_diff (V*z) c) B using 1 <;> ring
  rw [hreduce]
  calc
    (B*V*z) % c = z % c := Polynomial.mod_eq_of_dvd_sub (by
      convert dvd_mul_of_dvd_left inv z using 1 <;> ring)
    _ = z := (Polynomial.mod_eq_self_iff hc).mpr hz

def reducedResidues (c : K[X]) := {z : K[X] // z.degree<c.degree}

noncomputable def mulPerm (V c : K[X]) (hc : c ≠ 0) (hVc : IsCoprime V c) :
    Equiv.Perm (reducedResidues c) := by
  let B : K[X] := Classical.choose hVc
  let W := Classical.choose (Classical.choose_spec hVc)
  have hW : B*V+W*c=1 := Classical.choose_spec (Classical.choose_spec hVc)
  have inv : c ∣ B*V-1 := div_bezout B V W c hW
  exact { toFun := fun z => ⟨(V*z.val) % c, Polynomial.degree_mod_lt _ hc⟩
          invFun := fun z => ⟨(B*z.val) % c, Polynomial.degree_mod_lt _ hc⟩
          left_inv := fun z => Subtype.ext (mul_rem_cancel B V z.val c hc z.property inv)
          right_inv := fun z => Subtype.ext (mul_rem_cancel V B z.val c hc z.property (mul_comm B V ▸ inv)) }

end Seat6ReducedResidue
end
end
section
-- Seat6FiniteRow
namespace Seat6FiniteRow
open Polynomial Finset
open scoped Classical
open Seat6ReducedResidue
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem coprime_of_inverse (V A z c : K[X]) (h : c ∣ V*A*z-1) : IsCoprime V c := by
  obtain ⟨k,hk⟩ := h
  refine ⟨A*z,-k,?_⟩
  calc
    (A*z)*V+(-k)*c = V*A*z-c*k := by ring
    _ = 1 := by rw [← hk]; ring

theorem reduced_inverse_iff (V A z c : K[X]) :
    c ∣ (V*A)*z - 1 ↔ c ∣ A*((V*z) % c)-1 := by
  have hd := dvd_mul_of_dvd_right (remainder_diff (V*z) c) A
  have hEq : (V*A)*z-1=(A*((V*z) % c)-1)+A*(V*z-(V*z) % c) := by ring
  rw [hEq]
  exact dvd_add_left hd

theorem finite_inverse_reindex (V A c : K[X]) (r : ℕ) (hc : c.Monic)
    (hr : c.natDegree=r) (hv : IsCoprime V c) (F : K[X] → ℂ) :
    ∑ z ∈ (Mi.V K r).filter (fun z => c ∣ (V*A)*z-1), F ((V*z) % c) =
    ∑ w ∈ (Mi.V K r).filter (fun w => c ∣ A*w-1), F w := by
  classical
  obtain ⟨B,W,hBW⟩ := hv
  have hBV := div_bezout B V W c hBW
  have hVB : c ∣ V*B-1 := by simpa [mul_comm] using hBV
  have hdeg : c.degree=(r : WithBot ℕ) := (degree_eq_natDegree hc.ne_zero).trans (by rw [hr])
  have win (z : K[X]) : z % c ∈ Mi.V K r := Mi.memV.mpr ((Polynomial.degree_mod_lt z hc.ne_zero).trans_eq hdeg)
  have low {z : K[X]} (hz : z ∈ Mi.V K r) : z.degree<c.degree := by rw [hdeg]; exact Mi.memV.mp hz
  apply Finset.sum_nbij' (fun z => (V*z) % c) (fun w => (B*w) % c)
  · intro z hz
    have hm := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨win _, (reduced_inverse_iff V A z c).mp hm⟩
  · intro w hw
    obtain ⟨hm,hd⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨win _, (reduced_inverse_iff V A _ c).mpr ?_⟩
    rwa [mul_rem_cancel V B w c hc.ne_zero (low hm) hVB]
  · intro z hz
    exact mul_rem_cancel B V z c hc.ne_zero (low (mem_filter.mp hz).1) hBV
  · intro w hw
    exact mul_rem_cancel V B w c hc.ne_zero (low (mem_filter.mp hw).1) hVB
  · intro z hz
    rfl
end Seat6FiniteRow
end
section
-- Seat6SliceWeights
noncomputable section
open Polynomial UniqueFactorizationMonoid
open scoped Classical
namespace Seat6SliceWeights
variable {K : Type} [Field K]
def mask (V : K[X]) (f : K[X] → ℂ) (P : K[X]) : ℂ := by
  classical exact if P ∣ V then 0 else f P

lemma maskedBound (V : K[X]) (f : K[X] → ℂ) (hf : ∀ P, ‖f P‖≤1) (P : K[X]) :
    ‖mask V f P‖≤1 := by
  classical
  by_cases h : P∣V <;> simp [mask,h,hf]

lemma maskWeight (V A : K[X]) (f : K[X] → ℂ) (ha : A≠0) :
    ((normalizedFactors A).map (mask V f)).prod =
      (if IsRelPrime A V then ((normalizedFactors A).map f).prod else 0) := by
  classical
  by_cases h : IsRelPrime A V
  · rw [if_pos h]
    congr 1
    refine Multiset.map_congr rfl ?_
    intro p hp
    have hnd : ¬ p ∣ V := fun hpV => (prime_of_normalized_factor p hp).not_isUnit
      (h (dvd_of_mem_normalizedFactors hp) hpV)
    simp [mask,hnd]
  · rw [if_neg h]
    rw [isRelPrime_iff_no_prime_factors ha] at h
    push_neg at h
    obtain ⟨p,hpA,hpV,hip⟩ := h
    obtain ⟨P,hP,hAssoc⟩ := exists_mem_normalizedFactors_of_dvd ha hip.irreducible hpA
    have hPv : P ∣ V := hAssoc.dvd_iff_dvd_left.mp hpV
    apply Multiset.prod_eq_zero
    exact Multiset.mem_map.mpr ⟨P,hP,by simp [mask,hPv]⟩

lemma degreeType_split (V A : K[X]) (hv : V≠0) (ha : A≠0) :
    (normalizedFactors (V*A)).map Polynomial.natDegree =
      (normalizedFactors V).map Polynomial.natDegree + (normalizedFactors A).map Polynomial.natDegree := by
  rw [normalizedFactors_mul hv ha,Multiset.map_add]

end Seat6SliceWeights
end
end
section
-- Seat6MaskContext
noncomputable section
open Polynomial UniqueFactorizationMonoid Seat6SliceWeights
open scoped Classical
namespace Seat6MaskContext
variable {K : Type} [Field K] [DecidableEq K]
lemma maskWeight (V A : K[X]) (f : K[X] → ℂ) (ha : A≠0) :
    ((normalizedFactors A).map (mask V f)).prod =
      (if IsRelPrime A V then ((normalizedFactors A).map f).prod else 0) := by
  classical
  by_cases h : IsRelPrime A V
  · rw [if_pos h]
    congr 1
    refine Multiset.map_congr rfl ?_
    intro p hp
    have hnd : ¬ p ∣ V := fun hpV => (prime_of_normalized_factor p hp).not_isUnit
      (h (dvd_of_mem_normalizedFactors hp) hpV)
    simp [mask,hnd]
  · rw [if_neg h]
    rw [isRelPrime_iff_no_prime_factors ha] at h
    push_neg at h
    obtain ⟨p,hpA,hpV,hip⟩ := h
    obtain ⟨P,hP,hAssoc⟩ := exists_mem_normalizedFactors_of_dvd ha hip.irreducible hpA
    have hPv : P ∣ V := hAssoc.dvd_iff_dvd_left.mp hpV
    apply Multiset.prod_eq_zero
    exact Multiset.mem_map.mpr ⟨P,hP,by simp [mask,hPv]⟩


end Seat6MaskContext
end
end
section
-- Seat6Phase

noncomputable section
open Polynomial
namespace Seat6GcdRow
variable {K : Type} [Field K] [DecidableEq K]

theorem remainder_diff (x c : K[X]) : c ∣ x - x % c := by
  refine ⟨x / c, ?_⟩
  rw [EuclideanDomain.mod_eq_sub_mul_div]; ring

theorem reduced_inverse_iff (V A z c : K[X]) :
    c ∣ (V*A)*z - 1 ↔ c ∣ A*((V*z) % c)-1 := by
  have hd := dvd_mul_of_dvd_right (remainder_diff (V*z) c) A
  have hEq : (V*A)*z-1=(A*((V*z) % c)-1)+A*(V*z-(V*z) % c) := by ring
  rw [hEq]
  exact dvd_add_left hd

theorem reduced_norm_phase (ψ : K → ℂ) (w t z V c : K[X]) :
    Mi.E ψ c (w*(V*t)*z) = Mi.E ψ c (w*t*((V*z) % c)) := by
  have h : (w*(V*t)*z) % c = (w*t*((V*z) % c)) % c := by
    apply Polynomial.mod_eq_of_dvd_sub
    rw [show w*(V*t)*z - w*t*((V*z) % c) = (w*t)*(V*z-(V*z) % c) by ring]
    exact dvd_mul_of_dvd_right (remainder_diff (V*z) c) (w*t)
  simpa only [Mi.E,h]

theorem reduced_den_phase (ψ : K → ℂ) (u t V A : K[X]) (d H v : ℕ)
    (hv : v ≤ H) (hH : H ≤ d) (hV : V.Monic) (hA : A.Monic) :
    Mi.E ψ (V*A) (X^(d-H)*u*(V*t)) =
      Mi.E ψ A (X^(d-v-(H-v))*u*t) := by
  rw [show d-v-(H-v)=d-H by omega]
  rw [show X^(d-H)*u*(V*t)=V*(X^(d-H)*u*t) by ring]
  exact Mi.liftE ψ V A _ hV hA

theorem reduced_top_digit (V t : K[X]) (H v : ℕ) (hv : v < H)
    (hV : V.Monic) (hd : V.natDegree=v) (ht : t.natDegree<H-v) :
    (V*t).coeff (H-1)=t.coeff (H-v-1) := by
  rw [show H-1=v+(H-v-1) by omega, ← hd,
      coeff_mul_add_eq_of_natDegree_le (le_refl _) (by omega), hV.coeff_natDegree, one_mul]

theorem common_squarefree_weight (f : K[X] → ℂ) (V A : K[X]) (hV : V ≠ 0) (hA : A ≠ 0) :
    ((UniqueFactorizationMonoid.normalizedFactors (V*A)).map f).prod =
    ((UniqueFactorizationMonoid.normalizedFactors V).map f).prod *
    ((UniqueFactorizationMonoid.normalizedFactors A).map f).prod := by
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hV hA, Multiset.map_add, Multiset.prod_add]

def saving (a H r j : ℝ) := min (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j)))

theorem saving_shift (a H r j v : ℝ) (hv : 0 ≤ v) :
    saving a H r j - 4*v ≤ saving (a-v) (H-v) r j := by
  unfold saving
  have h1 := min_le_left (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j)))
  have h2 := (min_le_right (4*H) _).trans (min_le_left (2*(a+H)-r) (max 0 (r+H-a+j)))
  have h3 := (min_le_right (4*H) _).trans (min_le_right (2*(a+H)-r) (max 0 (r+H-a+j)))
  refine le_min (by linarith only [h1]) (le_min (by linarith only [h2]) ?_)
  rw [show r+(H-v)-(a-v)+j=r+H-a+j by ring]
  linarith only [h3,hv]

end Seat6GcdRow
end
end
section
-- Seat6PrimitiveRow
noncomputable section
namespace Seat6PrimitiveRow
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def dt (A : K[X]) := (normalizedFactors A).map Polynomial.natDegree
def W (f : K[X] → ℂ) (A : K[X]) := ((normalizedFactors A).map f).prod

def term (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w A t : K[X]) : ℂ :=
  if Squarefree A ∧ dt A = ds then
    W f A * b (t.coeff (H-1)) * Mi.E ψ A (X^(a-H)*u*t) *
      ∑ z ∈ (Mi.V K r).filter (fun z => c ∣ A*z-1), Mi.E ψ c (w*t*z)
  else 0

theorem term_descent (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H v r : ℕ)
    (ds : Multiset ℕ) (u c w V A t : K[X]) (hV : V.Monic) (hvd : V.natDegree=v)
    (hA : A.Monic) (hc : c.Monic) (hcd : c.natDegree = r)
    (hv : v<H) (ha : H≤a) (ht : t.natDegree < H-v) :
    term ψ f b a H r ds u c w (V*A) (V*t) =
    if Squarefree V ∧ dt V ≤ ds ∧ IsCoprime V c then
      W f V * term ψ (Seat6SliceWeights.mask V f) b (a-v) (H-v) r (ds-dt V) u c w A t
    else 0 := by
  classical
  have hdt : dt (V*A) = dt V + dt A := by
    simp only [dt,normalizedFactors_mul hV.ne_zero hA.ne_zero,Multiset.map_add]
  have htiff : dt (V*A)=ds ↔ dt V≤ds ∧ dt A=ds-dt V := by
    rw [hdt]
    constructor
    · rintro rfl
      exact ⟨le_add_of_nonneg_right zero_le, (add_tsub_cancel_left _ _).symm⟩
    · rintro ⟨h,h'⟩
      rw [h',add_tsub_cancel_of_le h]
  have hsq : Squarefree (V*A) ↔ IsRelPrime A V ∧ Squarefree V ∧ Squarefree A := by
    rw [squarefree_mul_iff,@isRelPrime_comm _ _ V A]
  by_cases hcop : IsCoprime V c
  · have hz :
        (∑ z ∈ (Mi.V K r).filter (fun z => c ∣ (V*A)*z-1), Mi.E ψ c (w*(V*t)*z)) =
        ∑ z ∈ (Mi.V K r).filter (fun z => c ∣ A*z-1), Mi.E ψ c (w*t*z) := by
      simp_rw [Seat6GcdRow.reduced_norm_phase]
      exact Seat6FiniteRow.finite_inverse_reindex V A c r hc hcd hcop (fun z => Mi.E ψ c (w*t*z))
    have hw : W (Seat6SliceWeights.mask V f) A = if IsRelPrime A V then W f A else 0 :=
      Seat6MaskContext.maskWeight V A f hA.ne_zero
    have hweight : W f (V*A) = W f V * W f A :=
      Seat6GcdRow.common_squarefree_weight f V A hV.ne_zero hA.ne_zero
    unfold term
    simp only [hsq,htiff,hweight,hw,hz,Seat6GcdRow.reduced_den_phase ψ u t V A a H v hv.le ha hV hA,
        Seat6GcdRow.reduced_top_digit V t H v hv hV hvd ht]
    by_cases hs : Squarefree V <;> by_cases hd : dt V≤ds <;> by_cases hA : Squarefree A <;>
      by_cases hB : dt A = ds-dt V <;> by_cases hC : IsRelPrime A V <;>
      simp [hs,hd,hA,hB,hC,hcop,mul_assoc]
  · have hz : (∑ z ∈ (Mi.V K r).filter (fun z => c ∣ (V*A)*z-1), Mi.E ψ c (w*(V*t)*z))=0 := by
      apply Finset.sum_eq_zero; intro z h
      exact (hcop (Seat6FiniteRow.coprime_of_inverse V A z c (mem_filter.mp h).2)).elim
    simp [term,hz,hcop]
end Seat6PrimitiveRow
end
end
section
-- Seat6ExactRow
noncomputable section
namespace Seat6ExactRow
open Polynomial Finset Seat6PrimitiveRow
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def raw (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : K[X]) : ℂ :=
  ∑ A ∈ Mi.M K a, ∑ t ∈ (Mi.V K H).erase 0, term ψ f b a H r ds u c w A t
def prim (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : K[X]) : ℂ :=
  ∑ A ∈ Mi.M K a, ∑ t ∈ (Mi.V K H).erase 0, if IsCoprime t A then term ψ f b a H r ds u c w A t else 0

theorem exact_row_recovery (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : K[X]) (hHa : H ≤ a) (hc : c ∈ Mi.M K r) :
    raw ψ f b a H r ds u c w =
    ∑ v ∈ range H, ∑ V ∈ Mi.M K v,
      if Squarefree V ∧ dt V ≤ ds ∧ IsCoprime V c then
        W f V * prim ψ (Seat6SliceWeights.mask V f) b (a-v) (H-v) r (ds-dt V) u c w else 0 := by
  classical
  let F : K[X] × K[X] → ℂ := fun z => term ψ f b a H r ds u c w z.1 z.2
  have hf : raw ψ f b a H r ds u c w = ∑ z ∈ Seat6Partition.rows K a H, F z := by
    simp only [raw,Seat6Partition.rows,sum_product,F]
  rw [hf,← Seat6Partition.sum_partition a H hHa F,Seat6ByDegree.unfold_slices]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro V hV
  obtain ⟨hVm,hVd⟩ := Mi.miff.mp hV
  obtain ⟨hcm,hcd⟩ := Mi.miff.mp hc
  have key (A t : K[X]) (hA : A∈Mi.M K (a-v)) (ht : t∈(Mi.V K (H-v)).erase 0) :
      F (Seat6Partition.undo (V,A,t)) =
        (if Squarefree V ∧ dt V≤ds ∧ IsCoprime V c then W f V *
          term ψ (Seat6SliceWeights.mask V f) b (a-v) (H-v) r (ds-dt V) u c w A t else 0) :=
    term_descent ψ f b a H v r ds u c w V A t hVm hVd (Mi.miff.mp hA).1 hcm hcd
      (mem_range.mp hv) hHa ((natDegree_lt_iff_degree_lt (mem_erase.mp ht).1).mpr (Mi.memV.mp (mem_erase.mp ht).2))
  by_cases hg : Squarefree V ∧ dt V ≤ ds ∧ IsCoprime V c
  · simp only [if_pos hg,prim,mul_sum]
    apply sum_congr rfl; intro A hA
    apply sum_congr rfl; intro t ht
    by_cases h : IsCoprime t A
    · simp only [h,if_true]; simpa only [if_pos hg] using key A t hA ht
    · simp [h]
  · rw [if_neg hg]
    apply sum_eq_zero; intro A hA
    apply sum_eq_zero; intro t ht
    by_cases h : IsCoprime t A
    · simp only [h,if_true];simpa only [if_neg hg] using key A t hA ht
    · simp [h]
end Seat6ExactRow
end
end
section
-- Seat6FrozenRows
noncomputable section
namespace Seat6FrozenRows
open Polynomial Finset Seat6PrimitiveRow Seat6ExactRow
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def official (primitive : Bool) (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : K[X]) : ℂ :=
  ∑ A ∈ (Mi.M K a).filter (fun A => Squarefree A ∧ dt A=ds),
    ∑ z ∈ (Mi.V K r).filter (fun z => c ∣ A*z-1),
      ∑ t ∈ ((Mi.V K H).erase 0).filter (fun t => primitive=true → IsCoprime t A),
        W f A * b (t.coeff (H-1)) * Mi.E ψ c (w*t*z) * Mi.E ψ A (X^(a-H)*u*t)

theorem work_eq_official (primitive : Bool) (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : K[X]) :
    (if primitive then prim ψ f b a H r ds u c w else raw ψ f b a H r ds u c w) =
      official primitive ψ f b a H r ds u c w := by
  classical
  have row (A : K[X]) (S : Finset K[X]) (h : Squarefree A ∧ dt A=ds) :
      (∑ t ∈ S, term ψ f b a H r ds u c w A t) =
      ∑ z ∈ (Mi.V K r).filter (fun z => c ∣ A*z-1), ∑ t ∈ S,
        W f A * b (t.coeff (H-1)) * Mi.E ψ c (w*t*z) * Mi.E ψ A (X^(a-H)*u*t) := by
    symm
    rw [sum_comm]
    apply sum_congr rfl; intro t ht
    simp only [term,if_pos h,mul_sum]
    apply sum_congr rfl; intro z hz; ring
  cases primitive
  · simp only [Bool.false_eq_true,ite_false,official,false_implies,filter_true_of_mem,raw]
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl; intro A hA
    by_cases h : Squarefree A ∧ dt A=ds
    · simpa [h] using row A ((Mi.V K H).erase 0) h
    · simp [term,h]
  · simp only [Bool.true_eq,true_implies,ite_true,prim,official]
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl; intro A hA
    by_cases h : Squarefree A ∧ dt A=ds
    · rw [if_pos h]
      have he := row A (((Mi.V K H).erase 0).filter (fun t => IsCoprime t A)) h
      conv_lhs at he => rw [sum_filter]
      exact he
    · simp [term,h]
end Seat6FrozenRows
end
end
section
-- Seat6Budget
namespace Seat6Budget
lemma perSlice (q delta tau tau' v : ℝ) (hq : 1 ≤ q) (hτ : tau-4*v ≤ tau') :
    ((q ^ (-2*v))^4 * q^(delta-tau')) ≤ q^(delta-tau) / (q^v)^4 := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  apply (le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos hq0 _) 4)).mpr
  rw [←Real.rpow_mul_natCast hq0.le,←Real.rpow_mul_natCast hq0.le,←Real.rpow_add hq0,←Real.rpow_add hq0]
  apply Real.rpow_le_rpow_of_exponent_le hq
  norm_num
  linarith only [hτ]
end Seat6Budget
end
section
-- Seat6Loss
noncomputable section
namespace Seat6Loss
def exponent (a H r j : ℕ) (delta : ℝ) : ℝ :=
  4*((a:ℝ)+(H:ℝ)) + r + j + delta - Seat6GcdRow.saving a H r j
theorem byDegree (q delta : ℝ) (a H r j v : ℕ) (hq : 1 ≤ q) (hv : v ≤ H) (hH : H ≤ a) :
    q ^ exponent (a-v) (H-v) r j delta ≤
      q ^ exponent a H r j delta / (q^v)^4 := by
  have hq0 := lt_of_lt_of_le zero_lt_one hq
  have hqv : 0 < (q^v)^4 := pow_pos (pow_pos hq0 _) _
  apply (le_div_iff₀ hqv).mpr
  rw [← Real.rpow_natCast q v, ← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0]
  apply Real.rpow_le_rpow_of_exponent_le hq
  unfold exponent
  rw [Nat.cast_sub (hv.trans hH),Nat.cast_sub hv]
  have h := Seat6GcdRow.saving_shift (a:ℝ) (H:ℝ) (r:ℝ) (j:ℝ) (v:ℝ) (Nat.cast_nonneg _)
  norm_num
  linarith only [h]
end Seat6Loss
end
end
section
-- Seat6Normalize
open Filter
open scoped Topology
namespace Seat6Normalize
theorem cost_eventually {q e : ℝ} (hq : 1<q) (he : 0<e) :
    ∃ M:ℕ, ∀ n≥M, (n:ℝ)^4 ≤ q^(e*n) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 4 (Real.one_lt_rpow hq he)).eventually_lt_const (show (0:ℝ)<1 by norm_num)
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  refine ⟨M,fun n hn => ?_⟩
  have hh := (div_lt_iff₀ (pow_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hq) e) n)).mp (hM n hn)
  simpa [Real.rpow_mul_natCast (zero_lt_one.trans hq).le] using hh.le
theorem unscale {q E delta : ℝ} (hq : 0<q) (a H r j : ℕ) :
    E / q^(4*(a+H)+r+j) ≤ q^(delta-Seat6GcdRow.saving a H r j) ↔
    E ≤ q^Seat6Loss.exponent a H r j delta := by
  rw [div_le_iff₀ (pow_pos hq _), ←Real.rpow_natCast q (4*(a+H)+r+j), ←Real.rpow_add hq]
  congr 2
  unfold Seat6Loss.exponent
  push_cast
  ring
theorem absorb {q e : ℝ} (hq : 0<q) (a H r j n : ℕ) (hH : H≤n)
    (hc : (n:ℝ)^4≤q^((e/2)*n)) :
    (H:ℝ)^4 * q^Seat6Loss.exponent a H r j ((e/2)*n) ≤
      q^Seat6Loss.exponent a H r j (e*n) := by
  have h : (H:ℝ)^4≤q^((e/2)*n) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hH) 4).trans hc
  calc
    _ ≤ q^((e/2)*n) * q^Seat6Loss.exponent a H r j ((e/2)*n) :=
      mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hq _).le
    _ = _ := by rw [← Real.rpow_add hq];congr 1;unfold Seat6Loss.exponent;ring
end Seat6Normalize
end
section
-- Seat6Moment

noncomputable section
open Finset
namespace Seat6Gcd
lemma real_sq_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * (∑ i ∈ s, f i^2) := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

lemma complex_fourth_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖^4 ≤ (s.card : ℝ)^3 * (∑ i ∈ s, ‖f i‖^4) := by
  have h1 := real_sq_sum_le s (fun i => ‖f i‖)
  have h2 := real_sq_sum_le s (fun i => ‖f i‖^2)
  simp_rw [← pow_mul, show 2*2=4 by decide] at h2
  calc
    ‖∑ i ∈ s, f i‖^4 ≤ (∑ i ∈ s, ‖f i‖)^4 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = ((∑ i ∈ s, ‖f i‖)^2)^2 := by ring
    _ ≤ ((s.card : ℝ)*(∑ i ∈ s, ‖f i‖^2))^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (s.card:ℝ)^2 * (∑ i ∈ s, ‖f i‖^2)^2 := mul_pow _ _ _
    _ ≤ (s.card:ℝ)^2 * ((s.card:ℝ) * ∑ i ∈ s, ‖f i‖^4) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

lemma grouped_fourth_sum_le {ι β : Type*} (s : Finset ι) (t : ι → Finset β)
    (f : ι → β → ℂ) :
    ‖∑ i ∈ s, ∑ b ∈ t i, f i b‖^4 ≤
      (s.card : ℝ)^3 * ∑ i ∈ s, ((t i).card : ℝ)^3 * ∑ b ∈ t i, ‖f i b‖^4 := by
  refine (complex_fourth_sum_le s _).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => complex_fourth_sum_le (t i) (f i)) (by positivity)

end Seat6Gcd
end
end
section
-- Seat6Transfer
namespace Seat6Gcd
open Finset
noncomputable section
theorem transfer_row_moment {Ω ι γ : Type*}
    (samples : Finset Ω) (I : Finset ι) (G : ι → Finset γ)
    (F : Ω → ι → γ → ℂ) (B : ℝ) (Q : ι → ℝ)
    (hq : ∀ i ∈ I, 0 < Q i) (hc : ∀ i ∈ I, ((G i).card:ℝ) ≤ Q i) (hB : 0 ≤ B)
    (hbudget : ∀ i ∈ I, ∀ g ∈ G i, ∑ e ∈ samples, ‖F e i g‖^4 ≤ B/(Q i)^4) :
    (∑ e ∈ samples, ‖∑ i ∈ I, ∑ g ∈ G i, F e i g‖^4) ≤ (I.card:ℝ)^4 * B := by
  calc
    _ ≤ ∑ e ∈ samples, (I.card:ℝ)^3 *
        ∑ i ∈ I, ((G i).card : ℝ)^3 * ∑ g ∈ G i, ‖F e i g‖^4 :=
          Finset.sum_le_sum (fun e _ => grouped_fourth_sum_le I G (F e))
    _ = (I.card:ℝ)^3 * ∑ i ∈ I, ((G i).card:ℝ)^3 * ∑ g ∈ G i, ∑ e ∈ samples, ‖F e i g‖^4 := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl;intro i hi
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (I.card:ℝ)^3 * ∑ _i ∈ I, B := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum;intro i hi
      have hpos := hq i hi
      have hci := hc i hi
      have hbd : (∑ g ∈ G i, ∑ e ∈ samples, ‖F e i g‖^4) ≤
          (G i).card * (B/(Q i)^4) := by
        simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun g hg => hbudget i hi g hg)
      calc
        _ ≤ ((G i).card:ℝ)^3 * ((G i).card * (B/(Q i)^4)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = ((G i).card:ℝ)^4 * (B/(Q i)^4) := by ring
        _ ≤ (Q i)^4 * (B/(Q i)^4) := by
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hci 4) (div_nonneg hB (by positivity))
        _ = B := by field_simp
    _ = _ := by simp [nsmul_eq_mul];ring
end
end Seat6Gcd
end
section
-- Seat6Terminal
noncomputable section
namespace Seat6Terminal
open Polynomial Finset Seat6PrimitiveRow Seat6ExactRow
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
lemma coef_bound (f : K[X] → ℂ) (hf : ∀ P, ‖f P‖≤1) (V : K[X]) : ‖W f V‖≤1 := by
  unfold W
  induction UniqueFactorizationMonoid.normalizedFactors V using Multiset.induction_on with
  | empty => simp
  | cons P s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact (mul_le_mul (hf P) ih (norm_nonneg _) zero_le_one).trans (by norm_num)

theorem unrestricted_moment_of_primitive {Ω : Type*} (S : Finset Ω) (u c w : Ω → K[X])
    (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r j : ℕ) (ds : Multiset ℕ)
    (Y delta : ℝ) (hHa : H≤a) (hc : ∀ e∈S, c e ∈ Mi.M K r)
    (hds : ∀ d ∈ ds, Y < (d:ℝ)) (hf : ∀ P, ‖f P‖≤1)
    (hprim : ∀ v<H, ∀ ds' : Multiset ℕ, (∀ d ∈ ds', Y < (d:ℝ)) →
      ∀ f' : K[X] → ℂ, (∀ P, ‖f' P‖≤1) →
      (∑ e∈S, ‖prim ψ f' b (a-v) (H-v) r ds' (u e) (c e) (w e)‖^4)
        ≤ (Fintype.card K:ℝ) ^ Seat6Loss.exponent (a-v) (H-v) r j delta) :
    (∑ e∈S, ‖raw ψ f b a H r ds (u e) (c e) (w e)‖^4)
      ≤ (H:ℝ)^4 * (Fintype.card K:ℝ)^Seat6Loss.exponent a H r j delta := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 1≤q := by
    dsimp [q];exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := K)))
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let B : ℝ := q ^ Seat6Loss.exponent a H r j delta
  have hB : 0≤B := (Real.rpow_pos_of_pos hq0 _).le
  let F (e : Ω) (v : ℕ) (V : K[X]) : ℂ := if Squarefree V ∧ dt V≤ds ∧ IsCoprime V (c e) then
      W f V * prim ψ (Seat6SliceWeights.mask V f) b (a-v) (H-v) r (ds-dt V) (u e) (c e) (w e) else 0
  have heq (e) (he : e∈S) :
      raw ψ f b a H r ds (u e) (c e) (w e) = ∑ v∈range H, ∑ V∈Mi.M K v, F e v V :=
    exact_row_recovery ψ f b a H r ds (u e) (c e) (w e) hHa (hc e he)
  calc
    _ = ∑ e∈S, ‖∑ v∈range H, ∑ V∈Mi.M K v, F e v V‖^4 := by
      apply sum_congr rfl;intro e he;rw [heq e he]
    _ ≤ ((range H).card:ℝ)^4 * B := by
      apply Seat6Gcd.transfer_row_moment S (range H) (Mi.M K) F B (fun v => q^v)
      · exact fun v _ => pow_pos hq0 _
      · intro v _;rw [Mi.cardM];simp [q]
      · exact hB
      · intro v hv V hV
        have hvH := mem_range.mp hv
        have hds' : ∀ d ∈ ds-dt V, Y < (d:ℝ) :=
          fun d hd => hds d (Multiset.mem_of_le (Multiset.sub_le_self _ _) hd)
        let R (e : Ω) := prim ψ (Seat6SliceWeights.mask V f) b (a-v) (H-v) r (ds-dt V) (u e) (c e) (w e)
        calc
          _ ≤ ∑ e∈S, ‖R e‖^4 := by
            apply sum_le_sum; intro e he
            unfold F
            split_ifs
            · apply pow_le_pow_left₀ (norm_nonneg _)
              rw [norm_mul]
              simpa only [one_mul,R] using mul_le_mul_of_nonneg_right (coef_bound f hf V) (norm_nonneg (R e))
            · simp [norm_nonneg]
          _ ≤ q ^ Seat6Loss.exponent (a-v) (H-v) r j delta :=
            hprim v hvH _ hds' _ (Seat6SliceWeights.maskedBound V f hf)
          _ ≤ B/(q^v)^4 := Seat6Loss.byDegree q delta a H r j v hq hvH.le hHa
    _ = _ := by simp only [card_range,B,q]
end Seat6Terminal
end
end
section
-- Seat6Conclude
noncomputable section
namespace Seat6Conclude
open Polynomial Finset Seat6PrimitiveRow Seat6ExactRow Seat6FrozenRows
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def sample (K : Type) [Field K] [Fintype K] [DecidableEq K] (r j : ℕ) :=
  (Mi.V K j) ×ˢ (((Mi.M K r) ×ˢ (Mi.V K r)).filter (fun p => IsCoprime p.2 p.1))
lemma c_mem {r j : ℕ} {x : K[X] × K[X] × K[X]} (hx : x ∈ sample K r j) : x.2.1 ∈ Mi.M K r :=
  (mem_product.mp (mem_filter.mp (mem_product.mp hx).2).1).1
def mass (p : Bool) (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r j : ℕ) (ds : Multiset ℕ) : ℝ :=
  ∑ u∈Mi.V K j, ∑ c∈Mi.M K r, ∑ w∈(Mi.V K r).filter (fun w => IsCoprime w c),
    ‖official p ψ f b a H r ds u c w‖^4
lemma sampled (p : Bool) (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r j : ℕ) (ds : Multiset ℕ) :
    (∑ x∈sample K r j, ‖if p then prim ψ f b a H r ds x.1 x.2.1 x.2.2 else raw ψ f b a H r ds x.1 x.2.1 x.2.2‖^4) =
    mass p ψ f b a H r j ds := by
  simp only [work_eq_official,sample,mass,sum_product,sum_filter]
def claim (p : Bool) (ψ : K → ℂ) (κ : ℝ) := ∀ ε : ℝ, 0<ε →
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ a H r j : ℕ, 1≤H → H≤a → a≤n → 1≤r →
    ∀ ds : Multiset ℕ, (∀ d∈ds, κ*n < (d:ℝ)) →
    ∀ (f : K[X]→ℂ) (b : K→ℂ), (∀ P, ‖f P‖≤1) → (∀ x, ‖b x‖≤1) →
    mass p ψ f b a H r j ds / (Fintype.card K:ℝ)^(4*(a+H)+r+j) ≤
      (Fintype.card K:ℝ)^(ε*n-Seat6GcdRow.saving a H r j)

theorem claim_of_primitive (ψ : K → ℂ) (κ : ℝ) (hprim : claim true ψ κ) : claim false ψ κ := by
  classical
  intro e he
  let q : ℝ := Fintype.card K
  have hq : 1 < q := by dsimp [q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hnq := zero_lt_one.trans hq
  have hd : 0 < e/2 := half_pos he
  obtain ⟨N,hN⟩ := hprim (e/2) hd
  obtain ⟨M,hM⟩ := Seat6Normalize.cost_eventually hq hd
  refine ⟨max N M,?_⟩
  intro n hn a H r j hH hHa han hr ds hds f b hf hb
  have hnN : N≤n := (le_max_left _ _).trans hn
  have hnM : M≤n := (le_max_right _ _).trans hn
  apply (Seat6Normalize.unscale hnq a H r j).mpr
  have hlast := Seat6Terminal.unrestricted_moment_of_primitive (sample K r j)
    (fun x=>x.1) (fun x=>x.2.1) (fun x=>x.2.2) ψ f b a H r j ds (κ*n) (e/2*n)
    hHa (fun _ hx => c_mem hx) hds hf (by
      intro v hv ds' hd' f' hf'
      have h := (Seat6Normalize.unscale hnq (a-v) (H-v) r j).mp
        (hN n hnN (a-v) (H-v) r j (by omega) (by omega) (by omega) hr ds' hd' f' b hf' hb)
      simpa only [← sampled true ψ f' b (a-v) (H-v) r j ds',ite_true] using h)
  have hmass := sampled false ψ f b a H r j ds
  simp only [Bool.false_eq_true,ite_false] at hmass
  rw [← hmass]
  exact hlast.trans (Seat6Normalize.absorb hnq a H r j n (hHa.trans han) (hM n hnM))
end Seat6Conclude
end
end
section
-- Seat6FrozenTerminal
noncomputable section
namespace Seat6DSW

def ExactOriginal : Prop := by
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
      (q : ℝ)^(4*(a+H)+r+j) ≤ Real.rpow (q : ℝ) (ε*n-τ)

def ExactPrimitive : Prop := by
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
      ∑ A ∈ den, ∑ z ∈ (V r).filter (fun z => c ∣ A*z-1), ∑ t ∈ ((V H).erase 0).filter (fun t => IsCoprime t A),
        ((fac A).map f).prod * b (t.coeff (H-1)) * E c (w*t*z) * E A (Polynomial.X^(a-H)*u*t)
    let τ := min (4*(H : ℝ)) (min (2*((a : ℝ)+H)-r) (max 0 ((r : ℝ)+H-a+j)))
    (∑ u ∈ V j, ∑ c ∈ M r, ∑ w ∈ (V r).filter (fun w => IsCoprime w c), ‖row u c w‖^4) /
      (q : ℝ)^(4*(a+H)+r+j) ≤ Real.rpow (q : ℝ) (ε*n-τ)

set_option maxHeartbeats 1800000 in
theorem frozen_from_primitive (hp : ExactPrimitive) : ExactOriginal := by
  intro K ff ft
  dsimp only
  intro ψ hsum hnorm hchar hodd κ ε hκ hκ' he
  classical
  letI : DecidableEq K := Classical.decEq K
  have hprim : Seat6Conclude.claim true ψ κ := by
    intro e he'
    obtain ⟨N,hN⟩ := hp K ψ hsum hnorm hchar hodd κ e hκ hκ' he'
    refine ⟨N,?_⟩
    intro n hn a H r j h1 h2 h3 h4 ds hds f b hf hb
    have hh := hN n hn a H r j h1 h2 h3 h4 ds hds f b hf hb
    dsimp only at hh
    simp only [Seat6Conclude.mass,Seat6FrozenRows.official,true_implies,Seat6PrimitiveRow.dt,
      Seat6PrimitiveRow.W,Mi.V,Mi.M,Mi.E,Seat6GcdRow.saving]
    convert! hh using 14 <;> first | rfl | apply Subsingleton.elim
  obtain ⟨N,hN⟩ := Seat6Conclude.claim_of_primitive ψ κ hprim ε he
  refine ⟨N,?_⟩
  intro n hn a H r j h1 h2 h3 h4 ds hds f b hf hb
  have hout := hN n hn a H r j h1 h2 h3 h4 ds hds f b hf hb
  simp only [Seat6Conclude.mass,Seat6FrozenRows.official,Bool.false_eq_true,false_implies,
    Seat6PrimitiveRow.dt,Seat6PrimitiveRow.W,Mi.V,Mi.M,Mi.E,Seat6GcdRow.saving,
    Finset.filter_true] at hout
  convert! hout using 14 <;> first | rfl | apply Subsingleton.elim
end Seat6DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.CoreTransfer
namespace BreachPort
section
-- CoreTransfer
open Polynomial Finset
namespace Score5DSW
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def divis (x : Polynomial K) (k : ℕ) := (Mi.M K k).filter (fun A => A ∣ x)

theorem degreeComplement (x : Polynomial K) (hx : x ≠ 0) (k : ℕ) (hk : k ≤ x.natDegree) :
    (divis x k).card = (divis x (x.natDegree-k)).card := by
  classical
  let y := normalize x
  have hy : y.Monic := Polynomial.monic_normalize hx
  have hn : y.natDegree = x.natDegree := by simp [y]
  have flip {i : ℕ} {p : Polynomial K} (hp : p ∈ divis x i) :
      y / p ∈ divis x (x.natDegree - i) ∧ y / (y/p) = p := by
    obtain ⟨hpM,hpd⟩ := mem_filter.mp hp
    obtain ⟨hm,hi⟩ := Mi.miff.mp hpM
    have hpd' : p ∣ y := by simpa [y] using hpd
    have he : p*(y/p) = y := EuclideanDomain.mul_div_cancel' hm.ne_zero hpd'
    have hm' := hm.of_mul_monic_left (he ▸ hy)
    have hd' : p.natDegree + (y/p).natDegree = x.natDegree := by
      rw [← Polynomial.natDegree_mul hm.ne_zero hm'.ne_zero, he, hn]
    constructor
    · apply mem_filter.mpr
      refine ⟨Mi.miff.mpr ⟨hm', by omega⟩, ?_⟩
      have h : y/p ∣ y := ⟨p, by rw [mul_comm,he]⟩
      simpa [y] using h
    · exact (EuclideanDomain.eq_div_of_mul_eq_left hm'.ne_zero he).symm
  let hdeg : x.natDegree-(x.natDegree-k) = k := by omega
  exact card_bij' (fun p _ => y/p) (fun p _ => y/p) (fun _ h => (flip h).1)
    (fun _ h => hdeg ▸ (flip h).1) (fun _ h => (flip h).2) (fun _ h => (flip h).2)

def smooth (D : Polynomial K) (i : ℕ) : ℕ :=
 ((Mi.M K i).filter (fun A => ∀ P : Polynomial K, Irreducible P → P ∣ A → P ∣ D)).card

def summed (ψ : K → ℂ) (D x : Polynomial K) (r : ℕ) : ℂ :=
 (∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c D),
   ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*x)) / (Fintype.card K : ℂ)^r

set_option maxHeartbeats 550000 in
theorem normalizedRamanujan (ψ : K → ℂ)
    (ha : ∀ x y, ψ (x+y)=ψ x*ψ y) (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x ≠ 1)
    (D x : Polynomial K) (hD : D ≠ 0) (hx : x ≠ 0) (hDx : IsCoprime D x) (r : ℕ) :
    summed ψ D x r = ∑ i ∈ Finset.range (r+1),
      ((smooth D i : ℂ) / (Fintype.card K : ℂ)^i) *
      (((divis x (r-i)).card : ℂ) - if r-i=0 then 0 else ((divis x ((r-i)-1)).card : ℂ)) := by
  classical
  let q : ℂ := Fintype.card K
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold summed
  rw [show (∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c D),
    ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*x)) =
    ∑ i ∈ Finset.range (r+1), q^(r-i)*(smooth D i : ℂ)*
      (((divis x (r-i)).card : ℂ) - if i=r then 0 else ((divis x (r-i-1)).card : ℂ)) from
      (by
        let U (i : ℕ) := (Mi.M K i).filter fun a => IsCoprime a D
        let S (i : ℕ) := ∑ b ∈ U i, ∑ v ∈ (Mi.V K i).filter (fun v => IsCoprime v b), Mi.E ψ b (v*x)
        exact Mi.conv q (fun i => ((U i).card:ℂ)) (fun i => (smooth D i:ℂ)) S
          (fun i => ((divis x i).card:ℂ)) (Mi.cardConv D)
          (fun n => (Mi.reidx ψ D x n).trans (Mi.full ψ ha hn hne D x hDx n)) r),
      div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have he : (i=r) ↔ (r-i=0) := by omega
  simp only [he]
  change _ * (q^r)⁻¹ = (_ /q^i) * _
  rw [show q^r = q^(r-i)*q^i by rw [←pow_add,Nat.sub_add_cancel hi']]
  field_simp [hq] <;> ring

theorem bootstrap_absorb (M C t : ℝ) (hM : 0 ≤ M) (hC : 1 ≤ C)
    (ht : C*t ≤ 1/2) (h : M ≤ C * (1 + Real.sqrt M + t*M)) : M ≤ 9*C^2 := by
  have hsq := Real.sq_sqrt hM
  have hs := Real.sqrt_nonneg M
  have htm := mul_le_mul_of_nonneg_right ht hM
  nlinarith [sq_nonneg (Real.sqrt M - 2*C), mul_nonneg (show 0≤C by linarith) (show 0≤C-1 by linarith)]

theorem smooth_zero (D : Polynomial K) : smooth D 0 = 1 := by
  classical
  unfold smooth
  have he : ((Mi.M K 0).filter (fun A => ∀ P : Polynomial K, Irreducible P → P ∣ A → P ∣ D)) = {1} := by
    ext A
    simp only [mem_filter, mem_singleton, Mi.miff]
    constructor
    · intro h; exact eq_one_of_monic_natDegree_zero h.1.1 h.1.2
    · rintro rfl; exact ⟨⟨monic_one,natDegree_one⟩,fun P hP hd => False.elim (hP.not_isUnit (isUnit_of_dvd_one hd))⟩
  simp [he]

theorem rough_support (D : Polynomial K) (k L : ℕ) (hk : 0<k) (hkL : k≤L)
    (hr : ∀ P : Polynomial K, Irreducible P → P ∣ D → L < P.natDegree) : smooth D k = 0 := by
  classical
  unfold smooth
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A h
  obtain ⟨hm,h⟩ := mem_filter.mp h
  obtain ⟨hm,hk'⟩ := Mi.miff.mp hm
  obtain ⟨P,hP,hPA⟩ := WfDvdMonoid.exists_irreducible_factor
    (Polynomial.not_isUnit_of_natDegree_pos A (by omega)) hm.ne_zero
  have h1 := hr P hP (h P hP hPA)
  have h2 := Polynomial.natDegree_le_of_dvd hPA hm.ne_zero
  omega

def renorm (D : Polynomial K) (i : ℕ) : ℂ := (smooth D i : ℂ) / (Fintype.card K : ℂ)^i
def undo (D : Polynomial K) (h : ℕ) : ℂ :=
    PowerSeries.coeff h ((PowerSeries.mk (renorm D))⁻¹)

theorem undo_convolution (D : Polynomial K) (r : ℕ) :
    (∑ i ∈ Finset.range (r+1), undo D i * renorm D (r-i)) = if r=0 then 1 else 0 := by
  classical
  have h0 : PowerSeries.constantCoeff (PowerSeries.mk (renorm D)) ≠ 0 := by
    simp [PowerSeries.constantCoeff_mk,renorm,smooth_zero]
  have he := congrArg (PowerSeries.coeff (R := ℂ) r)
    (PowerSeries.inv_mul_cancel (PowerSeries.mk (renorm D)) h0)
  simpa only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk, undo, PowerSeries.coeff_one] using he

end
end Score5DSW
end
end BreachPort

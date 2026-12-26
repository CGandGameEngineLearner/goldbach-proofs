import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- SPDX-License-Identifier: Apache-2.0
   The parity and dyadic estimates below are adapted from EscapeParityCode,
   EscapeSuffixCode and EscapeHighError in the public goldbach-proofs repo
   at 4a0cd49048bca5382b383499de55dc42c6fc9897. The two-scale logarithm and floor estimate, clipping
   decomposition and the endpoint estimate use the BandClippedWeight argument. -/
namespace ClipBand
open Finset
private theorem parityCode : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); ∀ k a : ℕ, Set.InjOn (W k) (Set.Ico a (a + 2 ^ k)))) := by
  classical
  intro T Tn W
  have Tn_shift : ∀ (j : ℕ) (x : ℕ), Tn (j + 1) x = Tn j (T x) := by
    intro j
    induction j with
    | zero =>
      intro x
      simp [Tn]
    | succ j ih =>
      intro x
      have h1 : Tn (j + 1 + 1) x = T (Tn (j + 1) x) := by simp [Tn]
      have h2 : Tn (j + 1) (T x) = T (Tn j (T x)) := by simp [Tn]
      rw [h1, h2, ih x]
  have step : ∀ (k u v : ℕ), u % 2 = v % 2 →
      Nat.ModEq (2 ^ k) (T u) (T v) → Nat.ModEq (2 ^ (k + 1)) u v := by
    intro k u v hpar hmod
    rcases Nat.mod_two_eq_zero_or_one u with hu | hu
    · have hv : v % 2 = 0 := by omega
      have hTu : T u = u / 2 := by simp [T, hu]
      have hTv : T v = v / 2 := by simp [T, hv]
      rw [hTu, hTv] at hmod
      have h2 := hmod.mul_left' 2
      have hu2 : 2 * (u / 2) = u := by omega
      have hv2 : 2 * (v / 2) = v := by omega
      rw [hu2, hv2] at h2
      have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      rwa [hpow] at h2
    · have hv : v % 2 = 1 := by omega
      have hTu : T u = (3 * u + 1) / 2 := by simp [T, hu]
      have hTv : T v = (3 * v + 1) / 2 := by simp [T, hv]
      rw [hTu, hTv] at hmod
      have h2 := hmod.mul_left' 2
      have hu2 : 2 * ((3 * u + 1) / 2) = 3 * u + 1 := by omega
      have hv2 : 2 * ((3 * v + 1) / 2) = 3 * v + 1 := by omega
      rw [hu2, hv2] at h2
      have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      rw [hpow] at h2
      have h3' : 1 + 3 * u ≡ 1 + 3 * v [MOD 2 ^ (k + 1)] := by
        simpa [add_comm] using h2
      have h3 : 3 * u ≡ 3 * v [MOD 2 ^ (k + 1)] := Nat.ModEq.add_left_cancel' 1 h3'
      have hdvd0 := (Nat.modEq_iff_dvd).mp h3
      have hdvd : ((2 : ℤ) ^ (k + 1)) ∣ (3 * (v : ℤ) - 3 * (u : ℤ)) := by
        push_cast at hdvd0
        exact hdvd0
      have hdvd' : ((2 : ℤ) ^ (k + 1)) ∣ 3 * ((v : ℤ) - (u : ℤ)) := by
        have heq : 3 * (v : ℤ) - 3 * (u : ℤ) = 3 * ((v : ℤ) - (u : ℤ)) := by ring
        rwa [heq] at hdvd
      have hcop : IsCoprime ((2 : ℤ) ^ (k + 1)) 3 :=
        (show IsCoprime (2 : ℤ) 3 by exact ⟨-1, 1, by norm_num⟩).pow_left
      have hdvd2 : ((2 : ℤ) ^ (k + 1)) ∣ ((v : ℤ) - (u : ℤ)) :=
        hcop.dvd_of_dvd_mul_left hdvd'
      have hdvd2' : (((2 ^ (k + 1) : ℕ)) : ℤ) ∣ (v : ℤ) - (u : ℤ) := by
        push_cast
        exact hdvd2
      exact (Nat.modEq_iff_dvd).mpr hdvd2'
  have key : ∀ (k : ℕ) (x y : ℕ), W k x = W k y → Nat.ModEq (2 ^ k) x y := by
    intro k
    induction k with
    | zero =>
      intro x y hW
      simpa using (Nat.modEq_one : x ≡ y [MOD 1])
    | succ k ih =>
      intro x y hW
      have h0 : (x % 2 = 1) ↔ (y % 2 = 1) := by
        have hmem := congrArg (fun S : Finset ℕ => (0 : ℕ) ∈ S) hW
        simpa [W, Tn] using hmem
      have hpar : x % 2 = y % 2 := by
        rcases Nat.mod_two_eq_zero_or_one x with hx | hx
        · have hxnot : x % 2 ≠ 1 := by omega
          have hynot : y % 2 ≠ 1 := fun hy1 => hxnot (h0.mpr hy1)
          rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> omega
        · have hy1 : y % 2 = 1 := h0.mp hx
          omega
      have hW' : W k (T x) = W k (T y) := by
        ext j
        by_cases hj : j < k
        · have h1 : (j ∈ W k (T x)) ↔ (Tn (j + 1) x % 2 = 1) := by
            simp [W, hj, Tn_shift j x]
          have h2 : (j ∈ W k (T y)) ↔ (Tn (j + 1) y % 2 = 1) := by
            simp [W, hj, Tn_shift j y]
          have h3 : (Tn (j + 1) x % 2 = 1) ↔ (Tn (j + 1) y % 2 = 1) := by
            have hmem := congrArg (fun S : Finset ℕ => (j + 1) ∈ S) hW
            simp only [W, Finset.mem_filter, Finset.mem_range] at hmem
            constructor
            · intro hodd
              exact (hmem.mp ⟨by omega, hodd⟩).2
            · intro hodd
              exact (hmem.mpr ⟨by omega, hodd⟩).2
          rw [h1, h2, h3]
        · have h1 : j ∉ W k (T x) := by simp [W, hj]
          have h2 : j ∉ W k (T y) := by simp [W, hj]
          simp [h1, h2]
      exact step k x y hpar (ih (T x) (T y) hW')
  intro k a x hx y hy hxy
  have hmod : Nat.ModEq (2 ^ k) x y := key k x y hxy
  simp only [Set.mem_Ico] at hx hy
  rcases le_total x y with hle | hle
  · have hdvd : 2 ^ k ∣ y - x := (Nat.modEq_iff_dvd' hle).mp hmod
    have hlt : y - x < 2 ^ k := by omega
    have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  · have hdvd : 2 ^ k ∣ x - y := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    have hlt : x - y < 2 ^ k := by omega
    have hzero : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
private def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def W (x n : ℕ) := ((range n).filter (fun i => T^[i] x % 2 = 1)).card

private lemma count_succ (x j : ℕ) : W x (j+1) = W x j + T^[j] x % 2 := by
  have h : j ∉ (range j).filter (fun i => T^[i] x % 2 = 1) := by simp
  unfold W
  rw [range_add_one, filter_insert]
  rcases Nat.mod_two_eq_zero_or_one (T^[j] x) with h0 | h1
  · simp [h0]
  · simp [h1, h]


noncomputable section

private def c : ℝ := 38637 / 20000
private def q : ℝ := 12 / 7

private lemma hc : 1 ≤ c := by norm_num [c]
private lemma hq : 1 ≤ q := by norm_num [q]
private lemma numerical : (1+q)^233 ≤ c^233 * q^147 := by norm_num [q,c]
private lemma numerical' : q^294 ≤ 2^233 := by
  rw [show 294 = (147:ℕ)+147 by decide,pow_add]
  norm_num [q]
private lemma tight : c^20 ≤ 2^19 := by norm_num [c]

private lemma exponent (k m : ℕ) (h : 2^k ≤ 4*3^m) : 147*k ≤ 233*m + 294 := by
  have hp : 2^(k-2) ≤ 3^m := by
    by_cases hk : k < 2
    · rw [Nat.sub_eq_zero_of_le hk.le,pow_zero]
      exact Nat.one_le_pow _ _ (by decide)
    apply Nat.le_of_mul_le_mul_left (c := 2^2) _ (by decide)
    rw [←pow_add,Nat.add_sub_of_le (by omega)]
    exact h
  have h3 : 3^147 ≤ (2:ℕ)^233 := by decide +kernel
  have e : 147*(k-2) ≤ m*233 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
    calc
      _ = ((3:ℕ)^147)^(k-2) := pow_mul _ _ _
      _ ≤ ((2:ℕ)^233)^(k-2) := Nat.pow_le_pow_left h3 _
      _ = ((2:ℕ)^(k-2))^233 := by rw [←pow_mul,Nat.mul_comm,pow_mul]
      _ ≤ ((3:ℕ)^m)^233 := Nat.pow_le_pow_left hp _
      _ = _ := (pow_mul _ _ _).symm
  omega

private lemma weight (k m : ℕ) (h : 2^k ≤ 4*3^m) :
    (1+q)^k ≤ (2*c^k)*q^m := by
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have hc' : 0 < c := zero_lt_one.trans_le hc
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 233 ≠ 0)).mp
  calc
    _ = ((1+q)^233)^k := by rw [←pow_mul,Nat.mul_comm,pow_mul]
    _ ≤ (c^233*q^147)^k := pow_le_pow_left₀ (by positivity) numerical k
    _ = c^(k*233)*q^(147*k) := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm 233 k]
    _ ≤ c^(k*233)*q^(233*m+294) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (exponent k m h)) (by positivity)
    _ = c^(k*233)*q^(233*m)*q^294 := by rw [pow_add,mul_assoc]
    _ ≤ c^(k*233)*q^(233*m)*2^233 :=
      mul_le_mul_of_nonneg_left numerical' (by positivity)
    _ = _ := by rw [mul_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm m 233]; ring

private lemma drop (z k : ℕ) (hz : z < 2^k) : T^[k] z < 2*3^(W z k) := by
  have hu : 2^k*T^[k] z < 3^(W z k)*(z+2^k) := by
    clear hz
    induction k with
    | zero => simp [W]
    | succ k ih =>
      rw [count_succ,pow_succ (2:ℕ) k,Function.iterate_succ_apply']
      have hp : 2^k ≤ 3^(W z k)*2^k := Nat.le_mul_of_pos_left _ (by positivity)
      rcases Nat.mod_two_eq_zero_or_one (T^[k] z) with he|he
      · have ht : 2*T (T^[k] z) = T^[k] z := by simp [T,he]; omega
        rw [he,Nat.add_zero,Nat.mul_assoc,ht]
        linarith only [ih,hp,Nat.zero_le (2^k)]
      · have ht : 2*T (T^[k] z) = 3*T^[k] z+1 := by simp [T,he]; omega
        rw [he,pow_succ (3:ℕ),Nat.mul_assoc,ht]
        linarith only [ih,hp,Nat.zero_le (2^k)]
  apply Nat.lt_of_mul_lt_mul_left (a := 2^k)
  exact hu.trans_le (by linarith only [Nat.mul_le_mul_left (3^W z k) hz.le])

private def bits (k z : ℕ) := (range k).filter (fun i => T^[i] z % 2 = 1)

private lemma inj_bits (k : ℕ) : Set.InjOn (bits k) (Set.Ico 0 (2^k)) := by
  have hp := parityCode k 0
  let it (n x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n
  have he (n x : ℕ) : it n x = T^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',← ih]
  change Set.InjOn (fun x => (range k).filter (fun i => it i x % 2 = 1))
    (Set.Ico 0 (0+2^k)) at hp
  simp only [he, Nat.zero_add] at hp
  exact hp

private lemma total (k : ℕ) : ∑ s ∈ (range k).powerset, q^s.card = (1+q)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [range_add_one,sum_powerset_insert (by simp),ih,pow_succ,mul_add,mul_one,←ih,sum_mul]
    congr 1
    apply sum_congr rfl
    intro s hs
    have h : k ∉ s := fun hk => notMem_range_self (mem_powerset.mp hs hk)
    rw [card_insert_of_notMem h,pow_succ]


private def simple (x N : ℕ) := ∀ i j : ℕ, i < j → j ≤ N → T^[i] x ≠ T^[j] x

private lemma heavy (x N k : ℕ) (hs : simple x N) (s : Finset ℕ)
    (hsub : s ⊆ range N) (hl : ∀ i ∈ s, T^[i] x < 2^k)
    (hh : ∀ i ∈ s, 2^k ≤ 4*3^W (T^[i] x) k) :
    (s.card : ℝ) ≤ 2*c^k := by
  let f (i : ℕ) := bits k (T^[i] x)
  have hi : Set.InjOn f (↑s : Set ℕ) := by
    intro i hi j hj he
    have hi' := mem_range.mp (hsub hi)
    have hj' := mem_range.mp (hsub hj)
    have h := inj_bits k (x₁ := T^[i] x) (x₂ := T^[j] x)
      ⟨Nat.zero_le _,hl i hi⟩ ⟨Nat.zero_le _,hl j hj⟩ he
    rcases lt_trichotomy i j with h'|h'|h'
    · exact (hs _ _ h' hj'.le h).elim
    · exact h'
    · exact (hs _ _ h' hi'.le h.symm).elim
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have him : s.image f ⊆ (range k).powerset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_powerset.mpr (filter_subset _ _)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1+q)^k)
  calc
    _ = ∑ _i ∈ s, (1+q)^k := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, 2*c^k*q^(f i).card :=
        sum_le_sum fun i hi => weight k (W (T^[i] x) k) (hh i hi)
    _ = 2*c^k * ∑ a ∈ s.image f, q^a.card := by rw [sum_image hi,mul_sum]
    _ ≤ 2*c^k * ∑ a ∈ (range k).powerset, q^a.card := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg him (fun _ _ _ => by positivity)) (by positivity)
    _ = _ := by rw [total]

private def box (x N k : ℕ) := (range N).filter (fun i => T^[i] x < 2^k)

private lemma recurrence (x N k : ℕ) (hs : simple x N) :
    ((box x N (k+1)).card : ℝ) ≤ ((box x N k).card : ℝ) + (k+1:ℕ) + 2*c^(k+1) := by
  let s := box x N (k+1)
  let big (i : ℕ) := 2^(k+1) ≤ 4*3^W (T^[i] x) (k+1)
  let small := s.filter (fun i => ¬big i)
  let early (i : ℕ) := i+(k+1) < N
  have base (i : ℕ) (hi : i ∈ s) : i ∈ range N ∧ T^[i] x < 2^(k+1) :=
    mem_filter.mp hi
  have hh : ((s.filter big).card : ℝ) ≤ 2*c^(k+1) :=
    heavy x N (k+1) hs _ (fun {i} hi => (base i (mem_filter.mp hi).1).1)
      (fun i hi => (base i (mem_filter.mp hi).1).2) (fun _ hi => (mem_filter.mp hi).2)
  have he : (small.filter early).card ≤ (box x N k).card := by
    apply card_le_card_of_injOn (fun i => i+(k+1))
    · intro i hi
      obtain ⟨hi,ht⟩ := mem_filter.mp hi
      obtain ⟨hi,hn⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_range.mpr ht,?_⟩
      change T^[i+(k+1)] x < 2^k
      rw [Nat.add_comm i (k+1),Function.iterate_add_apply]
      have hd := drop _ _ (base i hi).2
      unfold big at hn
      rw [pow_succ (2:ℕ) k] at hn
      omega
    · intro i _ j _ h
      dsimp only at h
      omega
  have ht : (small.filter (fun i => ¬ early i)).card ≤ k+1 := by
    refine le_trans ?_ (card_range (k+1)).le
    apply card_le_card_of_injOn (fun i => N-1-i)
    · intro i hi
      have hn := (mem_filter.mp hi).2
      unfold early at hn
      exact mem_range.mpr (by dsimp only; omega)
    · intro i hi j hj he
      dsimp only at he
      have hi' := mem_range.mp (base i (mem_filter.mp (mem_filter.mp hi).1).1).1
      have hj' := mem_range.mp (base j (mem_filter.mp (mem_filter.mp hj).1).1).1
      omega
  have hl : small.card ≤ (box x N k).card + (k+1) := by
    rw [←card_filter_add_card_filter_not early]
    exact Nat.add_le_add he ht
  change (s.card : ℝ) ≤ _
  rw [←card_filter_add_card_filter_not big,Nat.cast_add,add_comm]
  apply add_le_add _ hh
  exact_mod_cast hl

private lemma short (k : ℕ) : ((k+1:ℕ) : ℝ) ≤ 2*c^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    have hp : 1 ≤ c^k := one_le_pow₀ hc
    unfold c at *
    linarith

private lemma box_bound (x N : ℕ) (hs : simple x N)
    (hp : ∀ i < N, 0 < T^[i] x) (k : ℕ) :
    ((box x N k).card : ℝ) ≤ 7*c^k := by
  induction k with
  | zero =>
    have e : box x N 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      have h' := hp i (mem_range.mp hi)
      simp only [pow_zero] at h
      omega
    rw [e]
    norm_num
  | succ k ih =>
    refine (recurrence x N k hs).trans ?_
    have he := short k
    have hp' : 1 ≤ c^k := one_le_pow₀ hc
    rw [pow_succ]
    unfold c at *
    linarith

private lemma dyadic (x N : ℕ) (hs : simple x N) (hp : ∀ i < N, 0 < T^[i] x)
    (p k : ℕ) (s : Finset ℕ) (hsu : s ⊆ range N)
    (hl : ∀ i ∈ s, 2^k ≤ T^[i] x) (hu : ∀ i ∈ s, T^[i] x < 2^(k+p)) :
    ∑ i ∈ s, 1 / (T^[i] x : ℝ) ≤ 400 * (c / 2)^k := by
  have hc' := zero_lt_one.trans_le hc
  induction p generalizing k s with
  | zero =>
    have e : s = ∅ := eq_empty_of_forall_notMem fun i hi => (hu i hi).not_ge (hl i hi)
    rw [e,sum_empty]
    positivity
  | succ p ih =>
    let P (i : ℕ) := T^[i] x < 2^(k+1)
    have hm : s.filter P ⊆ box x N (k+1) := by
      intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hsu hi,h⟩
    have hc1 : ((s.filter P).card : ℝ) ≤ 7*c^(k+1) :=
      (Nat.cast_le.mpr (card_le_card hm)).trans (box_bound x N hs hp (k+1))
    have low : ∑ i ∈ s.filter P, 1 / (T^[i] x : ℝ) ≤ 7*c*(c/2)^k := by
      calc
        _ ≤ ∑ _i ∈ s.filter P, 1 / (2:ℝ)^k := by
          apply sum_le_sum
          intro i hi
          have h := hl i (mem_filter.mp hi).1
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
        _ = ((s.filter P).card : ℝ) * (1 / (2:ℝ)^k) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ 7*c^(k+1) * (1 / (2:ℝ)^k) := mul_le_mul_of_nonneg_right hc1 (by positivity)
        _ = _ := by rw [div_pow,pow_succ]; ring
    have high := ih (k+1) (s.filter fun i => ¬P i) ((filter_subset _ _).trans hsu)
      (fun i hi => le_of_not_gt (mem_filter.mp hi).2)
      (fun i hi => by rw [show k+1+p = k+(p+1) by omega]; exact hu i (mem_filter.mp hi).1)
    rw [← sum_filter_add_sum_filter_not s P]
    refine (add_le_add low high).trans ?_
    have hr : 0 ≤ (c/2)^k := by positivity
    rw [pow_succ]
    unfold c at *
    linarith


private theorem clipped (x n k : ℕ) (hx : 0 < x) (hs : simple x n) :
    (∑ i ∈ range (n+1), min (1:ℝ) (2^k / (T^[i] x : ℝ))) ≤ 420*c^k := by
  have hp (i : ℕ) : 0 < T^[i] x := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have step (y : ℕ) (h : 0 < y) : 0 < T y := by
        unfold T
        split <;> omega
      exact step _ ih
  let f (i : ℕ) := min (1:ℝ) (2^k / (T^[i] x : ℝ))
  let P (i : ℕ) := T^[i] x < 2^k
  let A := (range n).filter fun i => ¬ P i
  have low : ∑ i ∈ (range n).filter P, f i ≤ 7*c^k := by
    calc
      _ ≤ ∑ _i ∈ (range n).filter P, (1:ℝ) := sum_le_sum fun i _ => min_le_left _ _
      _ = ((box x n k).card:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one];rfl
      _ ≤ _ := box_bound _ _ hs (fun i _ => hp i) k
  let p := (range n).sup fun i => T^[i] x
  have hi (i) (h : i ∈ A) : T^[i] x < 2^(k+p) := by
    have e : T^[i] x ≤ p := le_sup (f:=fun i => T^[i] x) (mem_filter.mp h).1
    exact (e.trans_lt Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hu := dyadic x n hs (fun i _ => hp i) p k A (filter_subset _ _)
    (fun i h => le_of_not_gt (mem_filter.mp h).2) hi
  have upper : ∑ i ∈ A, f i ≤ 400*c^k := by
    calc
      _ ≤ ∑ i ∈ A, (2:ℝ)^k / (T^[i] x : ℝ) := sum_le_sum fun i _ => min_le_right _ _
      _ = 2^k * ∑ i ∈ A, 1 / (T^[i] x : ℝ) := by simp only [mul_sum,← mul_div_assoc,mul_one]
      _ ≤ 2^k * (400*(c/2)^k) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by rw [← mul_assoc,mul_comm _ (400:ℝ),mul_assoc,← mul_pow];ring_nf
  have last : f n ≤ 1 := min_le_left _ _
  change (∑ i ∈ range (n+1), f i) ≤ _
  rw [sum_range_succ,←sum_filter_add_sum_filter_not (range n) P]
  have h1 : 1 ≤ c^k := one_le_pow₀ hc
  change (∑ i ∈ (range n).filter P, f i) + (∑ i ∈ A, f i) + f n ≤ _
  linarith only [low,upper,last,h1]

open Filter
open scoped Topology

private lemma gaplog (y : ℝ) (hy : 0 < y) :
    1 / (3*y) - 1 / y ^ 2 ≤ Real.log (1 + 1 / (3*y)) ∧
    Real.log (1 + 1 / (3*y)) ≤ 1 / (3*y) := by
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
    field_simp
    nlinarith
  · refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    linarith

private lemma price (y h k : ℕ) (hh : 0 < h) (hy : h ≤ y) (hk : h ≤ 2^k) :
    (h:ℝ) * |Real.log (1+1/(3*(y:ℝ))) - ((h^20/(3*y):ℕ):ℝ)/(h:ℝ)^20| ≤
     min 1 ((2:ℝ)^k/(y:ℝ)) / (h:ℝ) +
     min 1 ((2:ℝ)^(20*k)/(y:ℝ)) / (h:ℝ)^19 := by
  let v := (h^20/(3*y):ℕ)
  have yp : 0 < y := lt_of_lt_of_le hh hy
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have yh : (h:ℝ) ≤ y := by exact_mod_cast hy
  have ht : (h:ℝ) ≤ 2^k := by exact_mod_cast hk
  have yr : 0 < (y:ℝ) := hp.trans_le yh
  have vk : (v:ℝ)*(3*y) ≤ (h:ℝ)^20 := by exact_mod_cast Nat.div_mul_le_self (h^20) (3*y)
  have vl : (h:ℝ)^20 < (v:ℝ)*(3*y)+3*y := by
    exact_mod_cast (Nat.lt_div_mul_add (a:=h^20) (b:=3*y) (by positivity))
  have va : (v:ℝ)/(h:ℝ)^20 ≤ 1/(3*(y:ℝ)) := by field_simp; linarith
  have vb : 1/(3*(y:ℝ)) - (v:ℝ)/(h:ℝ)^20 ≤ 1/(h:ℝ)^20 := by field_simp;linarith
  have e := gaplog y yr
  have ba : (h:ℝ) * (1/(y:ℝ)^2) ≤ min 1 ((2:ℝ)^k/(y:ℝ)) / (h:ℝ) := by
    apply (le_div_iff₀ hp).mpr
    apply le_min
    · field_simp
      nlinarith
    · field_simp
      nlinarith [mul_le_mul ht yh hp.le (by positivity)]
  have bb : (h:ℝ) * (1/(3*(y:ℝ)) - (v:ℝ)/(h:ℝ)^20) ≤
      min 1 ((2:ℝ)^(20*k)/(y:ℝ)) / (h:ℝ)^19 := by
    apply (le_div_iff₀ (by positivity : 0 < (h:ℝ)^19)).mpr
    rw [mul_comm (h:ℝ),mul_assoc,←pow_succ']
    apply le_min
    · exact (le_div_iff₀ (by positivity : 0 < (h:ℝ)^20)).mp vb
    · have gt : 1/(3*(y:ℝ)) - (v:ℝ)/(h:ℝ)^20 ≤ 1/(y:ℝ) := by
        apply (sub_le_self _ (by positivity)).trans
        exact one_div_le_one_div_of_le yr (by linarith)
      refine (mul_le_mul gt (pow_le_pow_left₀ hp.le ht 20) (by positivity) (by positivity)).trans ?_
      rw [Nat.mul_comm 20 k,pow_mul]
      exact le_of_eq (by ring)
  have na : 0 ≤ min 1 ((2:ℝ)^k/(y:ℝ)) / (h:ℝ) := by positivity
  have nb : 0 ≤ min 1 ((2:ℝ)^(20*k)/(y:ℝ)) / (h:ℝ)^19 := by positivity
  change (h:ℝ) * |Real.log _ - (v:ℝ)/(h:ℝ)^20| ≤ _
  rw [← abs_of_pos hp,← abs_mul,abs_le,abs_of_pos hp]
  constructor
  · have l := mul_le_mul_of_nonneg_left (show - (1/(y:ℝ)^2) ≤ Real.log (1+1/(3*(y:ℝ))) - (v:ℝ)/(h:ℝ)^20 by linarith [e.1]) hp.le
    linarith
  · refine le_trans ?_ (bb.trans (le_add_of_nonneg_left na))
    exact mul_le_mul_of_nonneg_left (sub_le_sub e.2 (le_refl _)) hp.le

private lemma scaled (k h a b : ℕ) (hh : 0 < h) (hk : (2:ℝ)^k ≤ 2*(h:ℝ)) :
    420*c^(a*k) / (h:ℝ)^b ≤ (420*2^b) * (c^a/2^b)^k := by
  have hc' : 0 < c := zero_lt_one.trans_le hc
  rw [div_pow,← pow_mul,← pow_mul,← mul_div_assoc]
  rw [Nat.mul_comm b k,pow_mul (2:ℝ) k b]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 420*c^(a*k)*(2*(h:ℝ))^b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk b) (by positivity)
    _ = _ := by rw [mul_pow];ring

private lemma decay (q : ℕ) :
    Tendsto (fun k : ℕ => (k:ℝ)^q *
      ((420*2^1) * (c^1/2^1)^k + (420*2^19)*(c^20/2^19)^k)) atTop (𝓝 0) := by
  have a := tendsto_pow_const_mul_const_pow_of_lt_one q
    (r:=c^1/2^1) (by norm_num [c]) (by norm_num [c])
  have b := tendsto_pow_const_mul_const_pow_of_lt_one q
    (r:=c^20/2^19) (by norm_num [c]) (by norm_num [c])
  have t := (a.const_mul (420*2^1)).add (b.const_mul (420*2^19))
  simp only [mul_zero,add_zero] at t
  refine t.congr' (Eventually.of_forall ?_)
  intro k
  dsimp
  ring

private lemma total_price (h x n k : ℕ) (hh : 0 < h) (hx : 0 < x) (hs : simple x n)
    (hk : h ≤ 2^k) (hk' : 2^k ≤ 2*h) (I : Finset ℕ)
    (hi : ∀ i ∈ I, i ≤ n ∧ h ≤ T^[i] x) :
    (h:ℝ) * |(∑ i ∈ I, Real.log (1+1/(3*(T^[i] x:ℝ)))) -
        ((∑ i ∈ I, h^20/(3*T^[i] x) : ℕ):ℝ)/(h:ℝ)^20| ≤
        (420*2^1) * (c^1/2^1)^k + (420*2^19)*(c^20/2^19)^k := by
  let f (i : ℕ) := Real.log (1+1/(3*(T^[i] x:ℝ))) -
      ((h^20/(3*T^[i] x):ℕ):ℝ)/(h:ℝ)^20
  let w (m i : ℕ) := min (1:ℝ) (2^m / (T^[i] x : ℝ))
  have sub : I ⊆ range (n+1) := fun _ h => mem_range.mpr (Nat.lt_succ_of_le (hi _ h).1)
  have cl (m : ℕ) : ∑ i ∈ I, w m i ≤ 420*c^m := by
    apply le_trans _ (clipped x n m hx hs)
    exact sum_le_sum_of_subset_of_nonneg sub fun i _ _ => by dsimp [w];positivity
  have hk2 : (2:ℝ)^k ≤ 2*h := by exact_mod_cast hk'
  have term (a b : ℕ) : (∑ i ∈ I, w (a*k) i / (h:ℝ)^b) ≤
      420*2^b * (c^a/2^b)^k := by
    rw [← sum_div]
    exact (div_le_div_of_nonneg_right (cl _) (by positivity)).trans (scaled k h a b hh hk2)
  rw [Nat.cast_sum,sum_div,←sum_sub_distrib]
  change (h:ℝ) * |∑ i ∈ I, f i| ≤ _
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs f I) (Nat.cast_nonneg h)).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (add_le_add (term 1 1) (term 20 19))
  rw [← sum_add_distrib,one_mul,pow_one]
  exact sum_le_sum fun i hI => price (T^[i] x) h k hh (hi i hI).2 hk

end
end ClipBand
open ClipBand Filter
open scoped Topology

private theorem uniformBand : (by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let S : ℕ → ℕ → Prop := fun x n => Set.InjOn (X x) (Set.Iic n);
    let L : ℕ → ℕ := fun h => Nat.log 2 h + 1;
    let err : ℕ → ℕ → Finset ℕ → ℝ := fun h x I =>
      (∑ i ∈ I, Real.log (1 + 1 / (3 * (X x i : ℝ)))) -
      ((∑ i ∈ I, h ^ 20 / (3 * X x i) : ℕ) : ℝ) / (h : ℝ) ^ 20;
    ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∃ H : ℕ,
      ∀ h x n : ℕ, H ≤ h → 0 < h → 0 < x → S x n →
      ∀ I : Finset ℕ, (∀ i ∈ I, i ≤ n ∧ h ≤ X x i) →
        (L h : ℝ) ^ q * (h : ℝ) * |err h x I| ≤ ε)) := by
  dsimp only
  intro q ε he
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((decay q).eventually (gt_mem_nhds he))
  refine ⟨2^K,?_⟩
  intro h x n hH hh hx hs I hi
  let k := Nat.log 2 h + 1
  have big : K ≤ k := (Nat.le_log_of_pow_le (by decide : 1 < 2) hH).trans (Nat.le_succ _)
  have hk : h ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) h).le
  have hk' : 2^k ≤ 2*h := by
    rw [show k=Nat.log 2 h+1 from rfl,pow_succ',Nat.mul_comm 2 h]
    exact (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ hh.ne')).trans (Nat.mul_comm _ _).le
  have si : simple x n := by
    intro i j hij hj eq
    exact hij.ne (hs (show i ≤ n by omega) hj eq)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (total_price h x n k hh hx si hk hk' I hi)
    (by positivity : 0 ≤ (k:ℝ)^q)).trans (le_of_lt (hK k big))

/- SPDX-License-Identifier: Apache-2.0
   The correction bound is adapted from the Goldbach project, BridgeTailSieve.
   We telescope the log of 3*x+1, so the correction is indexed from 1 to d. -/
open Finset
namespace ArcLiftGap
private noncomputable def inc (z : ℕ) : ℝ := Real.log ((3 * (z : ℝ) + 1) / (3 * (z : ℝ)))

private theorem correction (S : Finset ℕ) (m : ℕ) (hm : 3 ≤ m)
    (hs : ∀ z ∈ S, m ≤ z ∧ z % 2 = 1) :
    (∑ z ∈ S, (1 / (3 * (z : ℝ)) - inc z)) ≤ 1 / (8 * (m : ℝ)) := by
  induction S using Finset.induction_on_min generalizing m with
  | empty => rw [sum_empty]; positivity
  | insert a S lt ih =>
    obtain ⟨ma, odd⟩ := hs a (mem_insert_self _ _)
    have tail := ih (a+2) (by omega) (by
      intro z hz
      have hz' := hs z (mem_insert_of_mem hz)
      have := lt z hz
      omega)
    push_cast at tail
    have ap : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have lo : 1 / (3 * (a : ℝ) + 1) ≤ inc a := by
      unfold inc
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
      rw [inv_div]
      field_simp
      linarith
    have diff : 1 / (3 * (a : ℝ)) - 1 / (3 * (a : ℝ) + 1) ≤
        1 / (8 * (a : ℝ)) - 1 / (8 * ((a : ℝ)+2)) := by
      field_simp
      linarith only [show (3 : ℝ) ≤ a by exact_mod_cast (show 3 ≤ a by omega)]
    have mono : 1 / (8 * (a : ℝ)) ≤ 1 / (8 * (m : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    rw [sum_insert (fun ha => (lt_irrefl a) (lt a ha))]
    linarith only [lo, diff, tail, mono]


private theorem hop (u v a : ℕ) (hv : 0 < v) (e : 2^a*v=3*u+1) :
    (a:ℝ)*Real.log 2 - Real.log 3 =
      Real.log (3*(u:ℝ)+1) - Real.log (3*(v:ℝ)+1) + inc v := by
  have hr : (2:ℝ)^a*v=3*(u:ℝ)+1 := by exact_mod_cast e
  unfold inc
  rw [←hr,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity)]
  ring

private theorem tunnel (d : ℕ) (x a : ℕ → ℕ)
    (ho : ∀ i ≤ d, x i % 2 = 1)
    (hr : ∀ i < d, 0 < a i ∧ 2^a i*x (i+1) = 3*x i+1) :
    (((∑ i ∈ range d, a i : ℕ):ℝ)-2)*Real.log 2 - (d:ℝ)*Real.log 3 =
     Real.log ((3*(x 0:ℝ)+1)/(4*(3*(x d:ℝ)+1))) + ∑ i ∈ Icc 1 d, inc (x i) := by
  have eq := sum_congr (s₁:=range d) rfl (fun i hi => hop (x i) (x (i+1)) (a i)
    (by have := ho (i+1) (mem_range.mp hi);omega) (hr i (mem_range.mp hi)).2)
  have sumI : (∑ i ∈ range d, inc (x (i+1))) = ∑ i ∈ Icc 1 d, inc (x i) := by
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi; exact mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩
    · intro i _ j _ he;omega
    · intro j hj
      obtain ⟨hl,hu⟩ := mem_Icc.mp hj
      exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
  rw [sum_sub_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul,sum_add_distrib,
    sum_range_sub' (fun i => Real.log (3*(x i:ℝ)+1)),sumI] at eq
  have lc : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
  rw [Nat.cast_sum,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),lc]
  linarith

private theorem rounding (z s : ℕ) (hz : 0 < z) (hs : 0 < s) :
    let f := ((s / (3*z):ℕ):ℝ) / (s:ℝ)
    f ≤ 1 / (3*(z:ℝ)) ∧ inc z ≤ f + 1/(s:ℝ) := by
  intro f
  have e : ((s / (3*z):ℕ):ℝ) * (3*z) ≤ s := by exact_mod_cast Nat.div_mul_le_self s (3*z)
  have l : (s:ℝ) < ((s / (3*z):ℕ):ℝ) * (3*z) + 3*z := by
    exact_mod_cast Nat.lt_div_mul_add (a:=s) (b:=3*z) (by positivity)
  constructor
  · unfold f
    field_simp
    linarith
  · unfold inc f
    refine le_trans (Real.log_le_sub_one_of_pos (by positivity)) ?_
    field_simp
    linarith

private theorem distinct_cost (d : ℕ) (x : ℕ → ℕ) (inj : Set.InjOn x (Set.Iic d))
    (ho : ∀ i ≤ d, x i % 2 = 1) (lo : ∀ i < d, x d < x i) (big : 3 ≤ x d) :
    (∑ i ∈ Icc 1 d, (1 / (3 * (x i : ℝ)) - inc (x i))) ≤ 1 / (8 * (x d : ℝ)) := by
  have ji : Set.InjOn x (↑(Icc 1 d : Finset ℕ) : Set ℕ) :=
    fun _ hi _ hj eq => inj (mem_Icc.mp hi).2 (mem_Icc.mp hj).2 eq
  have c := correction ((Icc 1 d).image x) (x d) big (by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have l := (mem_Icc.mp hi).2
    exact ⟨(lt_or_eq_of_le l).elim (fun h => (lo i h).le) (fun e => by rw [e]), ho i l⟩)
  rw [sum_image ji] at c
  exact c

private theorem residue (X y a z : ℕ) (h : 4*y ≤ X) (hy : y % 2 = 1)
    (ha : 3 ≤ a) (he : 2^a*z=3*X+1) (ne : X ≠ 4*y+1) : 4*y+9 ≤ X := by
  have dv : 8 ∣ 3*X+1 := by
    rw [← he]
    exact dvd_mul_of_dvd_left (show 2^3 ∣ 2^a from pow_dvd_pow 2 ha) _
  obtain ⟨k,hk⟩ := dv
  omega

private theorem large_log (X y : ℕ) (hi : X ≤ 5*y) (big : 4*y+9 ≤ X) :
    (3:ℝ)/2 ≤ (y:ℝ) * Real.log ((3*(X:ℝ)+1)/(4*(3*(y:ℝ)+1))) := by
  have hy : 1 ≤ (y:ℝ) := by exact_mod_cast (show 1 ≤ y by omega)
  have h1 : 4*(y:ℝ)+9 ≤ X := by exact_mod_cast big
  have h2 : (X:ℝ) ≤ 5*y := by exact_mod_cast hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (by positivity)) (Nat.cast_nonneg y))
  rw [inv_div]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg y)]

private theorem lower (d : ℕ) (x a : ℕ → ℕ) (hd : 0 < d) (inj : Set.InjOn x (Set.Iic d))
    (ho : ∀ i ≤ d, x i % 2 = 1) (hr : ∀ i < d, 0 < a i ∧ 2^a i*x (i+1) = 3*x i+1)
    (lo : ∀ i < d, x d < x i) (h1 : 4*x d ≤ x 0) (h2 : x 0 ≤ 5*x d) (ha : 3 ≤ a 0)
    (s : ℕ) (hs : 0 < s) (ne : x 0 ≠ 4*x d+1) :
    1 ≤ (x d:ℝ) * ((((∑ i ∈ range d, a i : ℕ):ℝ)-2)*Real.log 2 - (d:ℝ)*Real.log 3 -
          ((∑ i ∈ Icc 1 d, s/(3*x i) : ℕ):ℝ)/(s:ℝ)) := by
  have big := residue _ _ _ _ h1 (ho d le_rfl) ha (hr 0 hd).2 ne
  have l := large_log _ _ h2 big
  have b : 3 ≤ x d := by omega
  have p : 0 < (x d:ℝ) := by exact_mod_cast (show 0 < x d by omega)
  have cor := distinct_cost d x inj ho lo b
  rw [sum_sub_distrib] at cor
  have sums : (∑ i ∈ Icc 1 d, ((s/(3*x i):ℕ):ℝ)/(s:ℝ)) ≤ ∑ i ∈ Icc 1 d, 1/(3*(x i:ℝ)) := by
    apply sum_le_sum
    intro i hi
    have := ho i (mem_Icc.mp hi).2
    exact (rounding _ _ (by omega) hs).1
  have mulc := mul_le_mul_of_nonneg_left cor p.le
  have eq : (x d:ℝ) * (1/(8*(x d:ℝ))) = 1/8 := by field_simp
  rw [eq] at mulc
  rw [tunnel d x a ho hr,Nat.cast_sum,sum_div]
  linarith only [l,mulc,mul_le_mul_of_nonneg_left sums p.le]

private theorem jump_realize (u v a : ℕ) (hu : u % 2 = 1) (ha : 0 < a)
    (e : 2^a*v=3*u+1) : ClipBand.T^[a] u=v := by
  have aux (e v : ℕ) : ClipBand.T^[e] (2^e*v) = v := by
    induction e with
    | zero => simp
    | succ e ih =>
      have step (z : ℕ) : ClipBand.T (2*z) = z := by simp [ClipBand.T]
      rw [Function.iterate_succ_apply,pow_succ',mul_assoc,step,ih]
  obtain ⟨j,rfl⟩ : ∃ j, a=j+1 := ⟨a-1,by omega⟩
  rw [pow_succ',mul_assoc] at e
  have eq : ClipBand.T u = 2^j*v := by
    simp [ClipBand.T,hu]
    omega
  rw [Function.iterate_succ_apply,eq,aux]

private theorem actual_return (d : ℕ) (x a : ℕ → ℕ) (hd : 0 < d)
    (ho : ∀ i ≤ d, x i % 2 = 1) (hr : ∀ i < d, 0 < a i ∧ 2^a i*x (i+1) = 3*x i+1)
    (ha : 3 ≤ a 0) (e : x 0 = 4*x d+1) :
    ∃ t : ℕ, 0 < t ∧ ClipBand.T^[t] (x d) = x d := by
  have go : ∀ j : ℕ, 0 < j → j ≤ d → ∃ t : ℕ, 0 < t ∧ ClipBand.T^[t] (x d) = x j := by
    intro j
    induction j with
    | zero => intro h;omega
    | succ j ih =>
      intro _ h
      by_cases hj : j = 0
      · subst j
        have ej := (hr 0 hd).2
        rw [e,show a 0 = 2+(a 0-2) by omega,pow_add,mul_assoc] at ej
        refine ⟨a 0-2,by omega,jump_realize _ _ _ (ho d le_rfl) (by omega) ?_⟩
        apply Nat.eq_of_mul_eq_mul_left (show 0 < (2:ℕ)^2 by decide)
        rw [ej];ring
      · obtain ⟨t,ht,et⟩ := ih (by omega) (by omega)
        refine ⟨a j+t,by omega,?_⟩
        rw [Function.iterate_add_apply,et]
        exact jump_realize _ _ _ (ho j (by omega)) (hr j h).1 (hr j h).2
  exact go d hd le_rfl

end ArcLiftGap
open ArcLiftGap

/- The orbit-minimum construction is adapted from the Apache-2.0
  Goldbach proof ArcLiftFiniteness at commit 4a0cd49048bca5382b383499de55dc42c6fc9897.
  Here the contradiction uses the uniform logarithmic error at the period. -/

theorem Conjectures.Collatz.ArcLiftHistogram : (by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let D : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun d x a =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧ (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1) ∧
      (∀ i < d, x d < x i) ∧ 4 * x d ≤ x 0 ∧ x 0 ≤ 5 * x d ∧ 3 ≤ a 0;
    let A : ℕ → (ℕ → ℕ) → ℕ := fun d a => ∑ i ∈ Finset.range d, a i;
    let Q : ℕ → ℕ → (ℕ → ℕ) → ℕ := fun s d x =>
      ∑ i ∈ Finset.Icc 1 d, s / (3 * x i);
    let Z : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℝ := fun s d x a =>
      (x d : ℝ) * (((A d a : ℝ) - 2) * Real.log 2 - (d : ℝ) * Real.log 3 -
        (Q s d x : ℝ) / (s : ℝ));
    let Gap : Prop := ∃ Y : ℕ, ∀ (d : ℕ) (x a : ℕ → ℕ), D d x a → Y ≤ x d →
      1 ≤ Z (x d ^ 20) d x a;
    let F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → X x p = x → x ≤ M;
    (Gap ↔ F))) := by
  classical
  intro T X D A0 Q Z Gap F0
  constructor
  · intro gap
    obtain ⟨Y0,hY0⟩ := gap
    obtain ⟨H,hH⟩ := uniformBand 0 (1/2) (by norm_num)
    let Y := max Y0 H
    let path := fun (d : ℕ) (x a : ℕ → ℕ) =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧
      (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1)
    let drop := fun (d : ℕ) (x a : ℕ → ℕ) =>
      path d x a ∧ (∀ i < d, x d < x i) ∧ 4 * x d ≤ x 0 ∧ x 0 ≤ 5 * x d ∧ 3 ≤ a 0

    have evenStep (n : ℕ) (h : n % 2 = 0) : n = 2 * T n := by
      simp only [T, ite_eq_left h]
      omega
    have oddStep (n : ℕ) (h : n % 2 = 1) : 3 * n + 1 = 2 * T n := by
      have hn : n % 2 ≠ 0 := by omega
      simp only [T, ite_eq_right hn]
      omega
    have stepPos (n : ℕ) (h : 0 < n) : 0 < T n := by
      by_cases he : n % 2 = 0
      · have := evenStep n he
        omega
      · have := oddStep n (by omega)
        omega
    have iterPos (n : ℕ) (hn : 0 < n) (i : ℕ) : 0 < T^[i] n := by
      induction i with
      | zero => exact hn
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact stepPos _ ih
    have splitPos : ∀ n : ℕ, 0 < n → ∃ e u : ℕ, u % 2 = 1 ∧ n = 2 ^ e * u := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        by_cases he : n % 2 = 0
        · have hs := evenStep n he
          have hlt : T n < n := by omega
          obtain ⟨e, u, hu, hfac⟩ := ih (T n) hlt (stepPos n hn)
          refine ⟨e + 1, u, hu, ?_⟩
          rw [pow_succ', mul_assoc, ← hfac]
          exact hs
        · exact ⟨0, n, by omega, by simp⟩
    have split (n : ℕ) : ∃ e u : ℕ, u % 2 = 1 ∧ (0 < n → n = 2 ^ e * u) := by
      by_cases hn : 0 < n
      · obtain ⟨e, u, hu, he⟩ := splitPos n hn
        exact ⟨e, u, hu, fun _ => he⟩
      · exact ⟨0, 1, rfl, fun h => (hn h).elim⟩
    let E (n : ℕ) : ℕ := (split n).choose
    let O (n : ℕ) : ℕ := (split n).choose_spec.choose
    have oddO (n : ℕ) : O n % 2 = 1 := (split n).choose_spec.choose_spec.1
    have fac (n : ℕ) (hn : 0 < n) : n = 2 ^ E n * O n :=
      (split n).choose_spec.choose_spec.2 hn
    have unique : ∀ a b u v : ℕ, u % 2 = 1 → v % 2 = 1 →
        2 ^ a * u = 2 ^ b * v → a = b ∧ u = v := by
      intro a
      induction a with
      | zero =>
        intro b u v hu hv he
        cases b with
        | zero => exact ⟨rfl, by simpa only [pow_zero, one_mul] using he⟩
        | succ b =>
          simp only [pow_zero, one_mul, pow_succ', mul_assoc] at he
          omega
      | succ a ih =>
        intro b u v hu hv he
        cases b with
        | zero =>
          simp only [pow_zero, one_mul, pow_succ', mul_assoc] at he
          omega
        | succ b =>
          simp only [pow_succ', mul_assoc] at he
          have h : 2 ^ a * u = 2 ^ b * v := mul_left_cancel₀ (by decide : (2 : ℕ) ≠ 0) he
          obtain ⟨hab, huv⟩ := ih b u v hu hv h
          exact ⟨congrArg Nat.succ hab, huv⟩
    have oddPartOdd (n : ℕ) (hn : n % 2 = 1) : O n = n := by
      have he : 2 ^ E n * O n = 2 ^ (0 : ℕ) * n := by
        simpa only [pow_zero, one_mul] using (fac n (by omega)).symm
      exact (unique _ _ _ _ (oddO n) hn he).2
    have oddPartEven (n : ℕ) (hn : 0 < n) (he : n % 2 = 0) : O (T n) = O n := by
      have h : n = 2 ^ (E (T n) + 1) * O (T n) := by
        rw [pow_succ', mul_assoc, ← fac (T n) (stepPos n hn)]
        exact evenStep n he
      exact (unique _ _ _ _ (oddO (T n)) (oddO n) (h.symm.trans (fac n hn))).2
    let U (n : ℕ) : ℕ := O (T n)
    let A (n : ℕ) : ℕ := E (T n) + 1
    have aPos (n : ℕ) : 0 < A n := Nat.succ_pos _
    have jump (n : ℕ) (hn : n % 2 = 1) : 2 ^ A n * U n = 3 * n + 1 := by
      change 2 ^ (E (T n) + 1) * O (T n) = _
      rw [pow_succ', mul_assoc, ← fac (T n) (stepPos n (by omega))]
      exact (oddStep n hn).symm
    have halve (v : ℕ) : T (2 * v) = v := by
      have hv : (2 * v) % 2 = 0 := by omega
      have := evenStep (2 * v) hv
      omega
    have dividePow (e v : ℕ) : T^[e] (2 ^ e * v) = v := by
      induction e with
      | zero => simp
      | succ e ih =>
        rw [Function.iterate_succ_apply, pow_succ', mul_assoc, halve]
        exact ih
    have reachJump (n : ℕ) (hn : n % 2 = 1) : T^[A n] n = U n := by
      change T^[(E (T n)).succ] n = O (T n)
      rw [Function.iterate_succ_apply]
      exact (congrArg (T^[E (T n)]) (fac (T n) (stepPos n (by omega)))).trans
        (dividePow _ _)
    have orbitOdd (n : ℕ) (hn : n % 2 = 1) (i : ℕ) : (U^[i] n) % 2 = 1 := by
      cases i with
      | zero => exact hn
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact oddO _
    have reachOrbit (n : ℕ) (hn : n % 2 = 1) (i : ℕ) : ∃ j : ℕ, T^[j] n = U^[i] n := by
      induction i with
      | zero => exact ⟨0, rfl⟩
      | succ i ih =>
        obtain ⟨j, hj⟩ := ih
        refine ⟨A (U^[i] n) + j, ?_⟩
        rw [Function.iterate_add_apply, hj, Function.iterate_succ_apply' U i n]
        exact reachJump _ (orbitOdd n hn i)
    have project (k n : ℕ) (hn : 0 < n) : ∃ j : ℕ, O (T^[k] n) = U^[j] (O n) := by
      induction k generalizing n with
      | zero => exact ⟨0, rfl⟩
      | succ k ih =>
        obtain ⟨j, hj⟩ := ih (T n) (stepPos n hn)
        by_cases he : n % 2 = 0
        · refine ⟨j, ?_⟩
          rw [Function.iterate_succ_apply, hj, oddPartEven n hn he]
        · have ho : n % 2 = 1 := by omega
          refine ⟨j + 1, ?_⟩
          rw [Function.iterate_succ_apply T k n, hj, Function.iterate_succ_apply U j (O n),
            oddPartOdd n ho] <;> rfl
    let orbitMax (m : ℕ) : ℕ :=
      (Finset.range (Function.minimalPeriod T m)).sup (fun i => T^[i] m)
    refine ⟨(Finset.range Y).sup orbitMax, ?_⟩
    intro z k hz hk hzret
    change T^[k] z = z at hzret
    have hzper' : Function.IsPeriodicPt T k z := hzret
    have hex : ∃ n : ℕ, ∃ j : ℕ, T^[j] z = n := ⟨z, 0, rfl⟩
    let m := Nat.find hex
    obtain ⟨j, hj⟩ : ∃ j : ℕ, T^[j] z = m := Nat.find_spec hex
    have hm : 0 < m := hj ▸ iterPos z hz j
    have least (i : ℕ) : m ≤ T^[i] m := by
      have h : m ≤ T^[i + j] z := Nat.find_min' hex ⟨i + j, rfl⟩
      simpa only [Function.iterate_add_apply, hj] using h
    have hmo : m % 2 = 1 := by
      have h := least 1
      rw [Function.iterate_one] at h
      by_contra hn
      have he := evenStep m (by omega)
      omega
    have hmper : Function.IsPeriodicPt T k m := hj ▸ hzper'.apply_iterate j
    have hmret : T^[k] m = m := hmper
    obtain ⟨v, hv⟩ := project (k - 1) (T m) (stepPos m hm)
    have huper : Function.IsPeriodicPt U (v + 1) m := by
      change U^[v + 1] m = m
      rw [Function.iterate_succ_apply]
      change U^[v] (O (T m)) = m
      rw [← hv, ← Function.iterate_succ_apply T (k - 1) m,
        show (k - 1).succ = k by omega, hmret, oddPartOdd m hmo]
    let d := Function.minimalPeriod U m
    let w (i : ℕ) : ℕ := U^[i] m
    have hd : 0 < d := huper.minimalPeriod_pos (Nat.succ_pos _)
    have hdper : Function.IsPeriodicPt U d m := Function.isPeriodicPt_minimalPeriod U m
    have hw0 : w 0 = m := rfl
    have hwd : w d = m := hdper
    have hwNext (i : ℕ) : w (i + 1) = U (w i) := Function.iterate_succ_apply' U i m
    have hwOdd (i : ℕ) : w i % 2 = 1 := orbitOdd m hmo i
    have hwMin (i : ℕ) : m ≤ w i := by
      obtain ⟨s, hs⟩ := reachOrbit m hmo i
      change m ≤ U^[i] m
      rw [← hs]
      exact least s
    have hwInj {i l : ℕ} (hi : i < d) (hl : l < d) (h : w i = w l) : i = l :=
      (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hl).mp h
    have hwStrict (i : ℕ) (hi : 0 < i) (hid : i < d) : m < w i := by
      apply lt_of_le_of_ne (hwMin i)
      intro he
      have := hwInj hd hid (hw0.trans he)
      omega
    have hmY : m < Y := by
      by_contra hnY
      have hYm : Y ≤ m := by omega
      let L := 4 * m + 1
      have hLo : L % 2 = 1 := by dsimp only [L]; omega
      have hLm : m < L := by dsimp only [L]; omega
      have hLeq : 2 ^ (A m + 2) * U m = 3 * L + 1 := by
        calc
          _ = 4 * (2 ^ A m * U m) := by rw [pow_add]; norm_num <;> ring
          _ = _ := by rw [jump m hmo]; dsimp only [L]; ring
      have hLU : U L = U m :=
        (unique _ _ _ _ (oddO (T L)) (oddO (T m)) ((jump L hLo).trans hLeq.symm)).2
      have hLne (i : ℕ) : L ≠ w i := by
        intro he
        have hi : Function.IsPeriodicPt U d (w i) := hdper.apply_iterate i
        have hperL : Function.IsPeriodicPt U d L := he.symm ▸ hi
        have h : L = m := hperL.eq_of_apply_eq_same hdper hd hLU
        omega
      let p (i : ℕ) : ℕ := if i = 0 then L else w i
      let b (i : ℕ) : ℕ := A (w i) + (if i = 0 then 2 else 0)
      have hp0 : p 0 = L := ite_eq_left rfl
      have hpne (i : ℕ) (hi : i ≠ 0) : p i = w i := ite_eq_right hi
      have hpd : p d = m := (hpne d hd.ne').trans hwd
      have hb0 : b 0 = A m + 2 :=
        congrArg₂ Nat.add (congrArg A hw0)
          (ite_eq_left (show (0 : ℕ) = 0 from rfl) :
            (if (0 : ℕ) = 0 then (2 : ℕ) else 0) = 2)
      have hbne (i : ℕ) (hi : i ≠ 0) : b i = A (w i) := by
        change A (w i) + (if i = 0 then 2 else 0) = A (w i)
        rw [ite_eq_right hi, Nat.add_zero]
      have hdrop : drop d p b := by
        refine ⟨⟨hd, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · intro i hi l hl he
          change i ≤ d at hi
          change l ≤ d at hl
          by_cases hi0 : i = 0
          · by_cases hl0 : l = 0
            · exact hi0.trans hl0.symm
            · rw [hi0, hp0, hpne l hl0] at he
              exact (hLne l he).elim
          · by_cases hl0 : l = 0
            · rw [hl0, hpne i hi0, hp0] at he
              exact (hLne i he.symm).elim
            · rw [hpne i hi0, hpne l hl0] at he
              by_cases hid : i = d
              · by_cases hld : l = d
                · exact hid.trans hld.symm
                · rw [hid] at he
                  have h0l : w 0 = w l := hw0.trans (hwd.symm.trans he)
                  exact (hl0 (hwInj hd (lt_of_le_of_ne hl hld) h0l).symm).elim
              · by_cases hld : l = d
                · rw [hld] at he
                  have hi0' : w i = w 0 := he.trans (hwd.trans hw0.symm)
                  exact (hi0 (hwInj (lt_of_le_of_ne hi hid) hd hi0')).elim
                · exact hwInj (lt_of_le_of_ne hi hid) (lt_of_le_of_ne hl hld) he
        · intro i _
          by_cases hi : i = 0
          · rw [hi, hp0]
            exact hLo
          · rw [hpne i hi]
            exact hwOdd i
        · intro i _
          rw [hpne (i + 1) (Nat.succ_ne_zero i), hwNext]
          by_cases hi0 : i = 0
          · subst i
            rw [hp0, hb0, hw0]
            exact ⟨by have := aPos m; omega, hLeq⟩
          · rw [hpne i hi0, hbne i hi0]
            exact ⟨aPos _, jump _ (hwOdd i)⟩
        · intro i hi
          rw [hpd]
          by_cases hi0 : i = 0
          · rw [hi0, hp0]
            exact hLm
          · rw [hpne i hi0]
            exact hwStrict i (Nat.pos_of_ne_zero hi0) hi
        · rw [hpd, hp0]
          dsimp only [L]
          omega
        · rw [hpd, hp0]
          dsimp only [L]
          omega
        · rw [hb0]
          have := aPos m
          omega

      have dp : D d p b := ⟨hdrop.1.1,hdrop.1.2.1,hdrop.1.2.2.1,hdrop.1.2.2.2,hdrop.2⟩
      have ly := le_trans (le_max_left Y0 H) hYm
      have fH := le_trans (le_max_right Y0 H) hYm
      have gg := hY0 d p b dp (hpd.symm ▸ ly)
      dsimp only [Z,A0,Q] at gg
      have tel := tunnel d p b hdrop.1.2.2.1 hdrop.1.2.2.2
      rw [tel,hpd,hp0] at gg
      have rat : (3*(L:ℝ)+1)/(4*(3*(m:ℝ)+1)) = 1 := by
        dsimp [L];push_cast;field_simp;ring
      rw [rat,Real.log_one,zero_add] at gg
      let R := Function.minimalPeriod T m
      have rp : 0 < R := hmper.minimalPeriod_pos hk
      have simpR : Set.InjOn (fun i => T^[i] m) (Set.Iic (R-1)) := by
        intro i hi j hj he
        change i ≤ R-1 at hi
        change j ≤ R-1 at hj
        exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
          (show i < R by omega) (show j < R by omega)).mp he
      let date (i : ℕ) := (reachOrbit m hmo i).choose % R
      have dt (i : ℕ) : date i < R := Nat.mod_lt _ rp
      have mapdate (i : ℕ) : T^[date i] m = w i :=
        ((Function.isPeriodicPt_minimalPeriod T m).iterate_mod_apply _).trans (reachOrbit m hmo i).choose_spec
      let J := Finset.Icc 1 d
      have ed (i : ℕ) (hi : i ∈ J) : T^[date i] m = p i := by
        rw [mapdate,hpne _ (by have := (mem_Icc.mp hi).1;omega)]
      have jin : Set.InjOn date (J : Set ℕ) := by
        intro i hi l hl he
        apply hdrop.1.2.1 (mem_Icc.mp hi).2 (mem_Icc.mp hl).2
        rw [← ed i hi,← ed l hl,he]
      have z := hH m m (R-1) fH hm hm simpR (J.image date) (by
        intro r hr
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
        exact ⟨Nat.le_sub_one_of_lt (dt i),least _⟩)
      change (((Nat.log 2 m+1:ℕ):ℝ)^0 * (m:ℝ)) *
        |(∑ j ∈ J.image date, Real.log (1+1/(3*(T^[j] m:ℝ)))) -
          ((∑ j ∈ J.image date, m^20/(3*T^[j] m):ℕ):ℝ)/(m:ℝ)^20| ≤ 1/2 at z
      rw [pow_zero,one_mul,sum_image jin,sum_image jin] at z
      have ez : (∑ i ∈ J, Real.log (1+1/(3*(T^[date i] m:ℝ)))) =
          ∑ i ∈ J, inc (p i) := by
        apply sum_congr rfl
        intro i hi
        have op := hdrop.1.2.2.1 i (mem_Icc.mp hi).2
        have pi : 0 < p i := by omega
        rw [ed i hi,inc]
        congr 1
        field_simp
      have en : (∑ i ∈ J, m^20/(3*T^[date i] m)) = ∑ i ∈ J, m^20/(3*p i) :=
        sum_congr rfl (fun i hi => by rw [ed i hi])
      rw [ez,en] at z
      rw [Nat.cast_pow] at gg
      have bad := (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg m)).trans z
      exact (not_le.mpr (by norm_num : (1:ℝ)/2 < 1)) (gg.trans bad)

    let q := j % k
    have hq : q < k := Nat.mod_lt j hk
    have hqm : T^[q] z = m := (hzper'.iterate_mod_apply j).trans hj
    have hback : T^[k - q] m = z := by
      rw [← hqm, ← Function.iterate_add_apply, show k - q + q = k by omega, hzret]
    let r := (k - q) % Function.minimalPeriod T m
    have hr : r < Function.minimalPeriod T m := Nat.mod_lt _ (hmper.minimalPeriod_pos hk)
    have hrz : T^[r] m = z :=
      ((Function.isPeriodicPt_minimalPeriod T m).iterate_mod_apply (k - q)).trans hback
    have hzle : z ≤ orbitMax m := by
      rw [← hrz]
      exact Finset.le_sup (f := fun i : ℕ => T^[i] m) (Finset.mem_range.mpr hr)
    exact hzle.trans (Finset.le_sup (f := orbitMax) (Finset.mem_range.mpr hmY))

  · rintro ⟨M,hM⟩
    refine ⟨M+1,?_⟩
    intro d x a h big
    rcases h with ⟨hd,inj,ho,hr,lo,h1,h2,ha⟩
    have pp : 0 < x d := by have := ho d le_rfl;omega
    have ne : x 0 ≠ 4*x d+1 := by
      intro e
      obtain ⟨t,ht,et⟩ := actual_return d x a hd ho hr ha e
      have := hM (x d) t pp ht et
      omega
    exact lower d x a hd inj ho hr lo h1 h2 ha _ (by positivity) ne

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Prod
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
   at 4a0cd49048bca5382b383499de55dc42c6fc9897. The minimum-point and radius estimates use CrossPeriodic
   from the same source, with the periodic sampling and finite-endpoint cutoff added here. -/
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

end
end ClipBand
namespace PeriodicCut

private def step (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

private theorem bounds (h x n : ℕ) (lo : ∀ i < n, h ≤ step^[i] x) :
    ∃ s ≤ n, 3^s*x ≤ 2^n * step^[n] x ∧
      2^n * step^[n] x * (3*h) ≤ 3^s*x*(3*h) + 2^n * step^[n] x * s := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨s,hs,hl,hu⟩ := ih fun i hi => lo i (by omega)
    rw [Function.iterate_succ_apply']
    have hy := lo n (by omega)
    generalize step^[n] x = y at *
    by_cases e : y % 2 = 0
    · have he : 2^(n+1)*step y = 2^n*y := by
        rw [pow_succ, mul_assoc, show 2 * step y = y by unfold step; rw [ite_eq_left e]; omega]
      rw [he]
      exact ⟨s,by omega,hl,hu⟩
    · have he : 2^(n+1)*step y = 3*(2^n*y) + 2^n := by
        rw [pow_succ, mul_assoc, show 2 * step y = 3*y+1 by unfold step; rw [ite_eq_right e]; omega]
        ring
      rw [he]
      refine ⟨s+1,by omega,?_,?_⟩ <;> rw [pow_succ]
      · nlinarith only [hl, Nat.zero_le (2^n)]
      · nlinarith only [hu, Nat.mul_le_mul_left (2^n) hy,
          Nat.zero_le (2^n*s), Nat.zero_le (2^n)]

private theorem growth (x i : ℕ) : step^[i] x ≤ 2^i*x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    generalize step^[i] x = y at *
    unfold step
    split <;> omega

private theorem multBound (P Q r b : ℕ) (hle : Q ≤ P) (hc : r*P ≤ r*Q+b*P) (k : ℕ) :
    r*P^k ≤ r*Q^k+b*k*P^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    nlinarith only [Nat.mul_le_mul_right P ih, Nat.mul_le_mul_right (Q^k) hc,
      Nat.mul_le_mul_left (b*P) (Nat.pow_le_pow_left hle k)]

private theorem above (n h a b : ℕ) (hb : 0 < b) (hbn : b ≤ 2*n)
    (hi : 3^b < 2^a) (he : (h+b)*2^a ≤ (h+b)*3^b + b*2^a) :
    h ≤ (Finset.Ioc n (2*n)).sup (fun d => d*3^d/(2^(Nat.log 2 (3^d)+1)-3^d)) + n := by
  let k := n / b + 1
  let d := b*k
  have ld : n < d := Nat.lt_mul_div_succ n hb
  have ud : d ≤ 2*n := by
    unfold d k
    by_cases t : n < b
    · simpa [Nat.div_eq_of_lt t] using hbn
    rw [mul_add, mul_one]
    have := Nat.mul_div_le n b
    omega
  have dv : d ≤ n+b := by
    unfold d k
    rw [mul_add, mul_one]
    have := Nat.mul_div_le n b
    omega
  have p := multBound (2^a) (3^b) (h+b) b hi.le he k
  rw [← pow_mul, ← pow_mul] at p
  change (h+b)*2^(a*k) ≤ (h+b)*3^d + d*2^(a*k) at p
  have hq : 3^d < 2^(a*k) := by
    unfold d
    rw [pow_mul,pow_mul]
    exact Nat.pow_lt_pow_left hi (Nat.succ_ne_zero _)
  have lg := Nat.log_lt_of_lt_pow (by positivity) hq
  have small := Nat.pow_le_pow_right (n:=2) (by decide) (show Nat.log 2 (3^d)+1 ≤ a*k from lg)
  have pos : 0 < 2^(Nat.log 2 (3^d)+1)-3^d :=
    Nat.sub_pos_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have hj : h-n ≤ d*3^d/(2^(Nat.log 2 (3^d)+1)-3^d) := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    apply le_trans (Nat.mul_le_mul_left (h-n) (Nat.sub_le_sub_right small (3^d)))
    by_cases e : h ≤ n
    · simp [Nat.sub_eq_zero_of_le e]
    have eq : h-n+n = h := Nat.sub_add_cancel (by omega)
    have eq' : 2^(a*k) - 3^d + 3^d = 2^(a*k) := Nat.sub_add_cancel hq.le
    nlinarith only [p, congrArg (fun z => z * (2^(a*k) - 3^d)) eq,
      congrArg (fun z => (h+b)*z) eq', congrArg (fun z => d*z) eq', Nat.mul_le_mul_right (2^(a*k)-3^d) dv]
  have t := Finset.le_sup (f:=fun u => u*3^u/(2^(Nat.log 2 (3^u)+1)-3^u))
    (Finset.mem_Ioc.mpr ⟨ld,ud⟩)
  exact (Nat.sub_le_iff_le_add).mp (hj.trans t)


private theorem minimumBound (y n : ℕ) (hy : 0 < y) (hn : 0 < n)
    (e : step^[n+1] y = y) (low : ∀ i < n+1, y ≤ step^[i] y) :
    y ≤ (Finset.Ioc n (2*n)).sup (fun d => d*3^d/(2^(Nat.log 2 (3^d)+1)-3^d)) + n := by
  obtain ⟨s,hs,hg,hu⟩ := bounds y y (n+1) low
  rw [e] at hg hu
  have hi : 3^s < 2^(n+1) := by
    apply (Nat.le_of_mul_le_mul_right hg hy).lt_of_ne
    intro w
    have q : Even (2^(n+1) : ℕ) := Nat.even_pow.mpr ⟨by decide, Nat.succ_ne_zero _⟩
    rw [← w] at q
    exact Nat.not_even_iff_odd.mpr (show Odd ((3:ℕ)^s) from Odd.pow (by decide : Odd (3:ℕ))) q
  have hh : 3*y*2^(n+1) ≤ 3*y*3^s+s*2^(n+1) := by
    apply Nat.le_of_mul_le_mul_right _ hy
    nlinarith only [hu]
  have hp : 0 < s := by
    by_contra! h
    have z := Nat.mul_lt_mul_of_pos_left hi (show 0 < 3*y by omega)
    have : s=0 := by omega
    rw [this,zero_mul] at hh
    rw [this] at z
    omega
  by_cases hm : y ≤ n
  · exact hm.trans (Nat.le_add_left _ _)
  apply above n y (n+1) s hp (by omega) hi
  nlinarith only [hh,Nat.mul_le_mul_right (2^(n+1)-3^s) (show y+s ≤ 3*y by omega),
    congrArg (fun v => (y+s)*v) (Nat.sub_add_cancel hi.le),
    congrArg (fun v => (3*y)*v) (Nat.sub_add_cancel hi.le)]

end PeriodicCut
open PeriodicCut Function


namespace WindowCount
open Finset Filter ClipBand
open scoped Topology

private theorem scale :
    ∃ H : ℕ, ∀ m v : ℕ, H ≤ m → 0 < m →
      (v:ℝ) ≤ 420*c^(Nat.log 2 m+1+1) → v^20 ≤ m^19 := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 0
    (r:=c^20/2^19) (by norm_num [c]) (by norm_num [c])
  have u := ht.const_mul ((420*c)^20*2^19)
  simp only [pow_zero,one_mul,mul_zero] at u
  obtain ⟨K,hK⟩ := eventually_atTop.mp (u.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))
  refine ⟨2^K,?_⟩
  intro m v hm mp hv
  let k := Nat.log 2 m+1
  have kk : K ≤ k := (Nat.le_log_of_pow_le (by decide : 1<2) hm).trans (Nat.le_succ _)
  have p : (2:ℝ)^k ≤ 2*m := by
    have e := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 mp.ne')
    rw [← pow_succ'] at e
    exact_mod_cast e
  have b : (420*c)^20*2^19*(c^20/2^19)^k ≤ 1 := le_of_lt (hK k kk)
  rw [div_pow,← mul_div_assoc,div_le_one (by positivity),←pow_mul (2:ℝ),Nat.mul_comm 19 k,
    pow_mul (2:ℝ)] at b
  have bv : (v:ℝ)^20*2^19 ≤ (m:ℝ)^19*2^19 := by
    calc
      _ ≤ (420*c^(k+1))^20*2^19 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hv 20) (by positivity)
      _ = (420*c)^20*2^19*(c^20)^k := by
        rw [pow_succ c k,← pow_mul c 20 k,Nat.mul_comm 20 k,pow_mul c]
        ring
      _ ≤ (2^k:ℝ)^19 := b
      _ ≤ (2*(m:ℝ))^19 := pow_le_pow_left₀ (by positivity) p 19
      _ = _ := by rw [mul_pow,mul_comm]
  exact_mod_cast (le_of_mul_le_mul_right bv (by positivity : (0:ℝ)<2^19))

private theorem endpoints (x y : ℕ) : ∃ t : ℕ, ∀ n : ℕ,
    Set.InjOn (fun i => step^[i] x) (Set.Iic n) → step^[n] x = y → n ≤ t := by
  by_cases h : ∃ n : ℕ, step^[n] x = y
  · obtain ⟨t,ht⟩ := h
    refine ⟨t,fun n inj en => ?_⟩
    by_contra hn
    exact hn (le_of_eq (inj (show n ≤ n from le_rfl) (show t ≤ n by omega) (en.trans ht.symm)))
  · exact ⟨0,fun n _ e => (h ⟨n,e⟩).elim⟩

private theorem long_end (B : ℕ) : ∃ N, ∀ x n : ℕ,
    Set.InjOn (fun i => step^[i] x) (Set.Iic n) →
    max x (step^[n] x) ≤ 2 * min x (step^[n] x) → N ≤ n → B < min x (step^[n] x) := by
  let f (p : ℕ × ℕ) := (endpoints p.1 p.2).choose
  let S := (range (2*B+1)).product (range (2*B+1))
  refine ⟨S.sup f+1,?_⟩
  intro x n h e hn
  by_contra bad
  have mem : (x,step^[n] x) ∈ S := mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have l : n ≤ f (x,step^[n] x) := (endpoints x _).choose_spec n h rfl
  have := l.trans (le_sup (f:=f) mem)
  omega

private theorem on_prefix (x n M : ℕ) (last : M < step^[n] x)
    (fin : ∀ y p : ℕ, 0 < y → 0 < p → step^[p] y = y → y ≤ M) :
    simple x n := by
  intro i j h h' eq
  change step^[i] x = step^[j] x at eq
  have per : IsPeriodicPt step (j-i) (step^[i] x) := by
    change step^[j-i] (step^[i] x) = _
    rw [← iterate_add_apply,Nat.sub_add_cancel h.le,eq]
  have pp := per.apply_iterate (n-i)
  rw [← iterate_add_apply,Nat.sub_add_cancel (h.le.trans h')] at pp
  exact last.not_ge (fin (step^[n] x) (j-i) (by omega) (by omega) pp)

private theorem few (m x M : ℕ) (s : Finset ℕ) (hx : 0 < x) (hm : M < m)
    (he : ∀ i ∈ s, m ≤ step^[i] x ∧ step^[i] x ≤ 2*m)
    (fin : ∀ y p : ℕ, 0 < y → 0 < p → step^[p] y = y → y ≤ M) :
    (s.card:ℝ) ≤ 420*c^(Nat.log 2 m+1+1) := by
  have hc0 := zero_lt_one.trans_le hc
  by_cases emp : s.Nonempty
  · let n := s.max' emp
    let k := Nat.log 2 m+1+1
    have en : n ∈ s := max'_mem _ _
    have sub : s ⊆ range (n+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hi))
    have ss := on_prefix x n M (hm.trans_le (he n en).1) fin
    let f (i : ℕ) := min (1:ℝ) (2^k/(step^[i] x:ℝ))
    have hf (i : ℕ) (hi : i ∈ s) : 1 ≤ f i := by
      obtain ⟨l,h⟩ := he i hi
      have u : step^[i] x ≤ 2^k := by
        rw [show k=Nat.log 2 m+1+1 from rfl,pow_succ']
        exact h.trans (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1<2) m).le)
      refine le_min le_rfl ((one_le_div (by exact_mod_cast (show 0 < step^[i] x by omega) :
        (0:ℝ)<(step^[i] x:ℝ))).mpr ?_)
      exact_mod_cast u
    calc
      _ = ∑ _i ∈ s, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ s, f i := sum_le_sum hf
      _ ≤ ∑ i ∈ range (n+1), f i := sum_le_sum_of_subset_of_nonneg sub
        (fun i _ _ => by unfold f;positivity)
      _ ≤ _ := clipped x n k hx ss
  · rw [not_nonempty_iff_eq_empty.mp emp,card_empty,Nat.cast_zero]
    positivity

end WindowCount
open WindowCount

theorem Conjectures.Collatz.CrossWindowTest : (by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let S : ℕ → ℕ → Prop := fun x n => Set.InjOn (X x) (Set.Iic n);
    let b : ℕ → ℕ := fun h => (Finset.range (h + 1)).sup (fun j => if j ^ 20 ≤ h ^ 19 then j else 0);
    let A : ℕ → ℕ := fun d => Nat.log 2 (3 ^ d) + 1;
    let J : ℕ → ℕ := fun d => (d * 3 ^ d) / (2 ^ (A d) - 3 ^ d);
    let U : ℕ → ℕ := fun d => (d * 3 ^ d) / (3 ^ d - 2 ^ (A d - 1));
    let R : ℕ → ℕ := fun n =>
      max ((Finset.Ioc n (2 * n)).sup J + n) ((Finset.Icc 1 (2 * n)).sup U);
    let m : ℕ → ℕ → ℕ := fun x n => min x (X x n);
    let Q : ℕ → ℕ → Prop := fun x n =>
      0 < x ∧ 0 < n ∧ S x n ∧ (∀ i : ℕ, i ≤ n → m x n ≤ X x i) ∧
      max x (X x n) ≤ 2 * m x n ∧ m x n ≤ R n;
    let V : ℕ → ℕ → ℕ := fun x n =>
      ((Finset.range ((n + 1) * b (m x n) + 1)).filter
        (fun i => m x n ≤ X x i ∧ X x i ≤ 2 * m x n)).card;
    let Test : Prop := ∃ N : ℕ, ∀ x n : ℕ, Q x n → N ≤ n → V x n ≤ b (m x n);
    let F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → X x p = x → x ≤ M;
    (Test ↔ F))) := by
  classical
  intro T X S b A J U R m Q V Test F
  constructor
  · rintro ⟨N,cut⟩
    refine ⟨2^N * (2*N * 3^(2*N) + N),?_⟩
    intro x d hx hd cycle
    change step^[d] x = x at cycle
    let K := fun n : ℕ => (Finset.Ioc n (2*n)).sup J
    let Y := 2*N*3^(2*N)+N
    have crude (n : ℕ) (hn : n ≤ N) : R n ≤ Y := by
      have f (b : ℕ) (t : b ≤ 2*n) : b*3^b ≤ 2*N*3^(2*N) := by
        have eb : b ≤ 2*N := by omega
        exact Nat.mul_le_mul eb (Nat.pow_le_pow_right (by decide) eb)
      apply max_le
      · exact Nat.add_le_add (Finset.sup_le fun b hb =>
          (Nat.div_le_self _ _).trans (f b (Finset.mem_Ioc.mp hb).2)) hn
      · exact Finset.sup_le fun b hb => (Nat.div_le_self _ _).trans
          ((f b (Finset.mem_Icc.mp hb).2).trans (Nat.le_add_right _ _))
    classical
    have hp : IsPeriodicPt step d x := cycle
    have ex : ∃ y, ∃ i : ℕ, step^[i] x = y := ⟨x,0,rfl⟩
    let y := Nat.find ex
    obtain ⟨i,hi⟩ := Nat.find_spec ex
    change step^[i] x = y at hi
    have back : step^[d-i % d] y = x := by
      rw [←hi, ← hp.iterate_mod_apply i, ← iterate_add_apply, Nat.sub_add_cancel (Nat.mod_lt i hd).le]
      exact cycle
    have hy : 0 < y := by
      by_contra! h
      have e0 : y=0 := by omega
      rw [e0] at back
      have z0 : IsFixedPt step 0 := by rfl
      exact hx.ne ((z0.iterate (d-i % d) : step^[d-i % d] 0 = 0).symm.trans back)
    have py : IsPeriodicPt step d y := by
      change step^[d] y = y
      rw [←hi, ← iterate_add_apply, add_comm, iterate_add_apply, show step^[d] x = x from cycle]
    let n := minimalPeriod step y - 1
    have ep : n+1 = minimalPeriod step y := Nat.sub_add_cancel (py.minimalPeriod_pos hd)
    have endp : step^[n+1] y = y := by rw [ep,iterate_minimalPeriod]
    have hn : 0 < n := by
      by_contra! hh
      rw [show n=0 by omega] at endp
      change step y = y at endp
      unfold step at endp
      split at endp <;> omega
    have below (k : ℕ) : y ≤ step^[k] y := by
      apply Nat.find_min' ex
      exact ⟨k+i,by rw [iterate_add_apply,hi]⟩
    have hsmall : y ≤ K n+n := minimumBound y n hy hn endp (fun k _ => below k)
    have good : Q y n := by
      have high : step^[n] y ≤ 2*y := by
        rw [iterate_succ_apply'] at endp
        generalize step^[n] y = u at endp ⊢
        unfold step at endp
        split at endp <;> omega
      change 0 < y ∧ 0 < n ∧ Set.InjOn (fun i : ℕ => step^[i] y) (Set.Iic n) ∧
        (∀ i : ℕ, i ≤ n → min y (step^[n] y) ≤ step^[i] y) ∧
        max y (step^[n] y) ≤ 2 * min y (step^[n] y) ∧ min y (step^[n] y) ≤ R n
      rw [min_eq_left (below n),max_eq_right (below n)]
      refine ⟨hy,hn,iterate_injOn_Iio_minimalPeriod.mono ?_,fun i _ => below i,
        high,hsmall.trans (le_max_left _ _)⟩
      intro i h
      exact Set.mem_Iio.mpr (by rw [← ep];exact Nat.lt_succ_of_le h)
    have ht : n ≤ N := by
      by_contra big
      have cap := cut y n good (by omega)
      let l := b (m y n)
      let W := (Finset.range ((n+1)*l+1)).filter
        (fun i => m y n ≤ X y i ∧ X y i ≤ 2*m y n)
      have md : m y n = y := min_eq_left (below n)
      have cyclic (t : ℕ) : X y ((n+1)*t) = y := by
        change step^[(n+1)*t] y = y
        induction t with
        | zero => simp
        | succ t ih => rw [Nat.mul_succ,iterate_add_apply,endp,ih]
      have cards : (Finset.range (l+1)).card ≤ W.card := by
        apply Finset.card_le_card_of_injOn (fun z => (n+1)*z)
        · intro r hr
          have rle : r ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ rle)),?_⟩
          dsimp only
          rw [cyclic,md]
          omega
        · intro r _ s _ e
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n+1) e
      rw [Finset.card_range] at cards
      change W.card ≤ l at cap
      omega
    have sm : y ≤ Y := hsmall.trans
      ((le_max_left _ _ : K n+n ≤ R n).trans (crude n ht))
    let j := (d-i % d) % minimalPeriod step y
    have ej : step^[j] y = x := iterate_mod_minimalPeriod_eq.trans back
    have hj : j ≤ n := by
      have h : j < minimalPeriod step y := Nat.mod_lt _ (py.minimalPeriod_pos hd)
      omega
    exact ej ▸ (growth y j).trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (hj.trans ht)) sm)
  · rintro ⟨M,fin⟩
    obtain ⟨H,hH⟩ := WindowCount.scale
    obtain ⟨N,hN⟩ := long_end (max M H)
    refine ⟨N,?_⟩
    intro x n good hn
    obtain ⟨hx,_,si,_,hl,_⟩ := good
    have high : max M H < m x n := hN x n si hl hn
    have mh : M < m x n := (le_max_left _ _).trans_lt high
    have hh : H ≤ m x n := (le_max_right _ _).trans high.le
    let W := (Finset.range ((n+1)*b (m x n)+1)).filter
      (fun i => m x n ≤ X x i ∧ X x i ≤ 2*m x n)
    have est : (V x n)^20 ≤ (m x n)^19 := by
      apply hH _ _ hh (by omega)
      exact few (m x n) x M W hx mh (fun i hi => (Finset.mem_filter.mp hi).2) fin
    have wle : V x n ≤ m x n := by
      apply (Nat.pow_le_pow_iff_left (by decide : 20 ≠ 0)).mp
      exact est.trans (Nat.pow_le_pow_right (by omega) (by decide))
    have sup := Finset.le_sup (f:=fun j : ℕ => if j^20 ≤ (m x n)^19 then j else 0)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le wle))
    rw [ite_eq_left est] at sup
    exact sup

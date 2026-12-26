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
   at 4a0cd49048bca5382b383499de55dc42c6fc9897. The final clipping
   decomposition and the endpoint estimate are for the present problem. -/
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
open ClipBand

theorem Conjectures.Collatz.BandClippedWeight : (by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let S : ℕ → ℕ → Prop := fun x n => Set.InjOn (X x) (Set.Iic n);
    ∀ x n k : ℕ, 0 < x → S x n →
      (∑ i ∈ Finset.range (n + 1), min (1 : ℝ) ((2 : ℝ) ^ k / (X x i : ℝ))) ≤
        420 * ((38637 : ℝ) / 20000) ^ k)) := by
  dsimp only
  intro x n k hx hs
  apply clipped x n k hx
  intro i j hij hj eq
  exact hij.ne (hs (show i ≤ n by omega) hj eq)

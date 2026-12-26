import Mathlib
import Conjectures.Collatz.EscapeParityCode
import Conjectures.Collatz.EscapeSuffixCode

/- SPDX-License-Identifier: Apache-2.0
Adapted from jinyouzhi, Conjectures.Collatz.EscapeHighError (259759599).
Use the private dyadic and box bounds to estimate the two parts of the clipped sum. -/
namespace ClipEscape
open Finset EscapeSuffix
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
  have hp := Conjectures.Collatz.EscapeParityCode k 0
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

end
end ClipEscape
open ClipEscape Finset EscapeSuffix

private theorem clippedMy : (by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let S : ℕ → ℕ → Prop := fun x n => Set.InjOn (X x) (Set.Iic n);
    ∀ x n k : ℕ, 0 < x → S x n →
      (∑ i ∈ Finset.range (n + 1), min (1 : ℝ) ((2 : ℝ) ^ k / (X x i : ℝ))) ≤
        420 * ((38637 : ℝ) / 20000) ^ k)) := by
  classical
  intro T0 X S x n k hx hs
  have hinj : simple x n := fun i j hij hj e => hij.ne (hs (hij.le.trans hj) hj e)
  have hp (i : ℕ) : 0 < T^[i] x := by
    induction i with
    | zero => exact hx
    | succ i h =>
      rw [Function.iterate_succ_apply']
      have pos (z : ℕ) (h : 0 < z) : 0 < T z := by unfold T; split <;> omega
      exact pos _ h
  let p := (range n).sup (fun i => T^[i] x)
  let P := fun i => T^[i] x < 2^k
  let A := (range n).filter fun i => ¬ P i
  let f := fun i => min (1 : ℝ) (2^k / (T^[i] x : ℝ))
  have h1 : ∑ i ∈ (range n).filter P, f i ≤ 7*c^k := by
    refine le_trans (sum_le_sum (fun i _ => min_le_left _ _)) ?_
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact box_bound x n hinj (fun i _ => hp i) k
  have h2 : ∑ i ∈ A, f i ≤ 400*c^k := by
    have d := dyadic x n hinj (fun i _ => hp i) p k A (filter_subset _ _)
      (fun i hi => le_of_not_gt (mem_filter.mp hi).2)
      (fun i hi => by
        have hi' : T^[i] x ≤ p := le_sup (f := fun i => T^[i] x) (mem_filter.mp hi).1
        exact (hi'.trans_lt Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    calc
      _ ≤ ∑ i ∈ A, (2:ℝ)^k * (1 / (T^[i] x : ℝ)) := by
        apply sum_le_sum
        intro i _
        rw [← mul_div_assoc, mul_one]
        exact min_le_right _ _
      _ ≤ 2^k * (400 * (c / 2)^k) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left d (by positivity)
      _ = _ := by rw [div_pow]; field_simp
  change (∑ i ∈ range (n+1), f i) ≤ 420*c^k
  rw [sum_range_succ, ← sum_filter_add_sum_filter_not (range n) P]
  have h3 : f n ≤ 1 := min_le_left _ _
  have h4 : 1 ≤ c ^ k := one_le_pow₀ hc
  exact (add_le_add (add_le_add h1 h2) h3).trans (by linarith only [h4]) 
open Filter
noncomputable section
private def ratB : ℝ := 38637/20000
private def clipB (k z : ℕ) : ℝ := min 1 ((2:ℝ)^k / (z:ℝ))
private lemma localB (h z l : ℕ) (hp : 0 < h) (hz : h ≤ z) (hl : (h:ℝ) ≤ 2^l) :
    |Real.log (1 + 1/(3*(z:ℝ))) - (↑(h^20 / (3*z) : ℕ):ℝ)/(h:ℝ)^20| ≤
      1/(h:ℝ)^2 * clipB l z + 1/(h:ℝ)^20 * clipB (l*20) z := by
  let a : ℝ := ↑(h^20 / (3*z) : ℕ)
  have h0 : 0 < (h:ℝ) := by positivity
  have hz' : (h:ℝ) ≤ z := by exact_mod_cast hz
  have z0 := h0.trans_le hz'
  have au : a*(3*z) ≤ (h:ℝ)^20 := by unfold a; exact_mod_cast Nat.div_mul_le_self (h^20) (3*z)
  have ad : (h:ℝ)^20 < (3*(z:ℝ))*(a+1) := by
    unfold a; exact_mod_cast Nat.lt_mul_div_succ (h^20) (show 0 < 3*z by omega)
  have a0 : 0 ≤ a := by unfold a; positivity
  have g := Real.log_le_sub_one_of_pos (show 0 < 1 + 1/(3*(z:ℝ)) by positivity)
  have g' := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 1/(3*(z:ℝ)) by positivity)
  have c1 : 1/(z:ℝ) ≤ 1/(h:ℝ) * clipB l z := by
    unfold clipB
    rw [mul_min_of_nonneg _ _ (by positivity)]
    apply le_min
    · rw [mul_one]; exact one_div_le_one_div_of_le h0 hz'
    · field_simp; exact hl
  have c2 : 1/(3*(z:ℝ)) - a/(h:ℝ)^20 ≤ 1/(h:ℝ)^20 * clipB (l*20) z := by
    rw [clipB, mul_min_of_nonneg _ _ (by positivity)]
    apply le_min
    · field_simp
      linarith only [ad]
    · rw [pow_mul]
      have hh := pow_le_pow_left₀ h0.le hl 20
      field_simp
      nlinarith only [hh,mul_nonneg a0 z0.le, pow_nonneg h0.le 20]
  have lo : 1/(3*(z:ℝ)) - Real.log (1+1/(3*(z:ℝ))) ≤ 1/(h:ℝ)^2 * clipB l z := by
    have h1 : 1/(3*(z:ℝ)) - (1-(1+1/(3*(z:ℝ)))⁻¹) ≤ (1/(h:ℝ))*(1/(z:ℝ)) := by
      field_simp
      nlinarith
    rw [show (1:ℝ)/h^2 = (1/h)*(1/h) by ring, mul_assoc]
    exact le_trans (by linarith only [h1,g']) (mul_le_mul_of_nonneg_left c1 (by positivity))
  have up : a/(h:ℝ)^20 ≤ 1/(3*(z:ℝ)) := by field_simp; linarith only [au]
  have cp (k : ℕ) : 0 ≤ clipB k z := by unfold clipB; positivity
  apply abs_le.mpr
  change _ ≤ _ - a / _ ∧ _ - a / _ ≤ _
  constructor
  · linarith only [lo,up,mul_nonneg (show 0 ≤ 1/(h:ℝ)^20 by positivity) (cp (l*20))]
  · linarith only [g,c2,mul_nonneg (show 0 ≤ 1/(h:ℝ)^2 by positivity) (cp l)]

set_option maxHeartbeats 1200000 in
theorem Conjectures.Collatz.BandLogRounding : (by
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
  classical
  intro T0 X S L err q ε he
  have t1 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one q
    (show |ratB/2| < 1 by norm_num [ratB])).const_mul 840
  have t2 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one q
    (show |ratB^20/2^19| < 1 by norm_num [ratB])).const_mul (420*2^19)
  have t := t1.add t2
  simp only [mul_zero, add_zero] at t
  obtain ⟨K,hK⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds he))
  refine ⟨2^K, ?_⟩
  intro h x n hk hh hx hs I hi
  let l := L h
  have h0 : 0 < (h:ℝ) := by positivity
  have hu : (h:ℝ) ≤ 2^l := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) h).le
  have hl : (2:ℝ)^l ≤ 2*(h:ℝ) := by
    dsimp [l,L]
    rw [pow_succ',mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast Nat.pow_log_le_self 2 hh.ne'
  have lim := hK l (le_trans (Nat.le_log_of_pow_le (by decide) hk) (Nat.le_succ _))
  have cb : 0 < ratB := by norm_num [ratB]
  have bound (j : ℕ) : (∑ i ∈ I, clipB j (X x i)) ≤ 420 * ratB^j := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (t := range (n+1)) ?_ ?_) ?_
    · exact fun i ii => mem_range.mpr (Nat.lt_succ_of_le (hi i ii).1)
    · intro i _ _
      unfold clipB
      positivity
    · exact clippedMy x n j hx hs
  have he' : |err h x I| ≤ 1/(h:ℝ)^2 * (420*ratB^l) + 1/(h:ℝ)^20 * (420*ratB^(l*20)) := by
    dsimp only [err]
    rw [Nat.cast_sum, Finset.sum_div, ← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_sum (fun i ii => localB h (X x i) l hh (hi i ii).2 hu)) ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (bound _) (by positivity))
      (mul_le_mul_of_nonneg_left (bound _) (by positivity))
  refine (mul_le_mul_of_nonneg_left he' (by positivity)).trans ?_
  apply le_trans _ lim.le
  change (l:ℝ)^q*h*_ ≤ 840*((l:ℝ)^q*(ratB/2)^l) + (420*2^19)*((l:ℝ)^q*(ratB^20/2^19)^l)
  have lp : 0 < l := Nat.succ_pos _
  rw [mul_add]
  apply add_le_add
  · rw [div_pow]
    field_simp
    linarith only [hl]
  · rw [div_pow, pow_right_comm ratB 20 l,pow_right_comm (2:ℝ) 19 l, pow_mul]
    have a := pow_le_pow_left₀ (by positivity) hl 19
    rw [mul_pow] at a
    field_simp
    linarith only [a]

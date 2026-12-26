import Mathlib
import Conjectures.Collatz.EscapeParityCode
import Conjectures.Collatz.EscapeSuffixCode

namespace HighEscape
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

private lemma scale (k h : ℕ) (hu : h < 2^(k+1)) :
    (c/2)^k * (h:ℝ)^(1/20:ℝ) ≤ 4/3 := by
  have hc' := zero_lt_one.trans_le hc
  have hR : (c/2)^20 ≤ 1/2 := by
    rw [div_pow]
    have he := tight
    norm_num at he ⊢
    linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 20 ≠ 0)).mp
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg h),
    show (1/20:ℝ)*(↑(20:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  calc
    _ = ((c/2)^20)^k * (h:ℝ) := by rw [←pow_mul,Nat.mul_comm,pow_mul]
    _ ≤ (1/2:ℝ)^k * 2^(k+1) := by
      have hh : (h:ℝ) ≤ 2^(k+1) := by exact_mod_cast hu.le
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hR k) hh
        (by positivity) (by positivity)
    _ = 2 := by rw [pow_succ,←mul_assoc,←mul_pow]; norm_num
    _ ≤ _ := by norm_num

private lemma harmonic (x N h : ℕ) (hs : simple x N)
    (hh : 0 < h) (hl : ∀ i ≤ N, h ≤ T^[i] x) :
    (∑ i ∈ range N, 1 / (T^[i] x : ℝ)) / 3 ≤ 180 / ((h:ℝ)^(1/20:ℝ)) := by
  let k := Nat.log 2 h
  let p := (range N).sup (fun i => T^[i] x)
  have hu (i) (hi : i ∈ range N) : T^[i] x < 2^(k+p) := by
    have hp : T^[i] x ≤ p := le_sup (f := fun i => T^[i] x) hi
    exact (hp.trans_lt Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hd := dyadic x N hs (fun i hi => hh.trans_le (hl i hi.le)) p k (range N) (Subset.refl _)
    (fun i hi => (Nat.pow_log_le_self 2 hh.ne').trans (hl i (mem_range.mp hi).le)) hu
  have hr : 0 < (h:ℝ)^(1/20:ℝ) := by positivity
  have ht := scale k h (Nat.lt_pow_succ_log_self (by decide) h)
  rw [le_div_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_right hd hr.le,ht]


open Real

private def err (x i : ℕ) :=
  (i:ℝ) * log 2 - (W x i:ℝ) * log 3 - log x + log (T^[i] x)

private lemma one_step (u : ℕ) (hu : 0 < u) :
    let e := log 2 - ((u % 2:ℕ):ℝ)*log 3 - log u + log (T u)
    0 ≤ e ∧ e ≤ (1/(u:ℝ))/3 := by
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have ht : 0 < T u := by unfold T; split <;> omega
  have hlog := Real.log_mul (by norm_num : (2:ℝ) ≠ 0)
    (by positivity : (T u:ℝ) ≠ 0)
  dsimp only
  rcases Nat.mod_two_eq_zero_or_one u with h|h
  · have he : 2*T u = u := by simp [T,h];omega
    have he' : 2*(T u:ℝ) = u := by exact_mod_cast he
    rw [he'] at hlog
    rw [h,Nat.cast_zero,zero_mul]
    have hp : 0 ≤ (1/(u:ℝ))/3 := by positivity
    constructor <;> linarith
  · have he : 2*T u = 3*u+1 := by simp [T,h];omega
    have he' : 2*(T u:ℝ) = 3*u+1 := by exact_mod_cast he
    have hv : 0 < 1/(3*(u:ℝ)) := by positivity
    have hw : 0 < 1 + 1/(3*(u:ℝ)) := by positivity
    have hf : 3*(u:ℝ)+1 = 3*(u:ℝ)*(1 + 1/(3*(u:ℝ))) := by field_simp
    rw [he',hf,Real.log_mul (by positivity) hw.ne',
      Real.log_mul (by norm_num) hu'.ne'] at hlog
    rw [h,Nat.cast_one,one_mul]
    have h₁ := Real.log_nonneg (show 1 ≤ 1 + 1/(3*(u:ℝ)) by linarith)
    have h₂ := Real.log_le_sub_one_of_pos hw
    rw [show (1/(u:ℝ))/3 = 1/(3*(u:ℝ)) by ring]
    constructor <;> linarith

private lemma telescope (x N : ℕ) (hp : ∀ i ≤ N, 0 < T^[i] x) :
    0 ≤ err x N ∧ err x N ≤ (∑ i ∈ range N, 1 / (T^[i] x:ℝ))/3 := by
  induction N with
  | zero => simp [err,W]
  | succ N ih =>
    obtain ⟨ha,hb⟩ := ih (fun i hi => hp i (by omega))
    obtain ⟨hs,ht⟩ := one_step _ (hp N (by omega))
    unfold err at *
    rw [sum_range_succ,count_succ,Function.iterate_succ_apply',Nat.cast_add,
      Nat.cast_add,Nat.cast_one]
    constructor <;> linarith


private lemma estimate (x N h : ℕ) (hh : 0 < h) (hs : simple x N)
    (hl : ∀ i ≤ N, h ≤ T^[i] x) :
    0 ≤ err x N ∧ err x N ≤ 180 / ((h:ℝ)^(1/20:ℝ)) := by
  have he := telescope x N (fun i hi => hh.trans_le (hl i hi))
  exact ⟨he.1,he.2.trans (harmonic x N h hs hh hl)⟩

end
end HighEscape

open HighEscape

theorem Conjectures.Collatz.EscapeHighError : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card; ∀ x y i j h k : ℕ, 0 < h → 0 < k → S x i → S y j → (∀ a : ℕ, a ≤ i → h ≤ T^[a] x) → (∀ b : ℕ, b ≤ j → k ≤ T^[b] y) → T^[i] x = T^[j] y → let E : ℝ := ((i : ℝ) - (j : ℝ)) * Real.log 2 - ((W x i : ℝ) - (W y j : ℝ)) * Real.log 3 - Real.log ((x : ℝ) / (y : ℝ)); -(180 / ((k : ℝ) ^ (1 / 20 : ℝ))) ≤ E ∧ E ≤ 180 / ((h : ℝ) ^ (1 / 20 : ℝ)))) := by
  classical
  intro T S W x y i j h k hh hk hs ht ha hb he E
  obtain ⟨hx,hx'⟩ := estimate x i h hh hs ha
  obtain ⟨hy,hy'⟩ := estimate y j k hk ht hb
  have hx0 : 0 < x := hh.trans_le (ha 0 (Nat.zero_le _))
  have hy0 : 0 < y := hk.trans_le (hb 0 (Nat.zero_le _))
  have hd : E = err x i - err y j := by
    change EscapeSuffix.T^[i] x = EscapeSuffix.T^[j] y at he
    unfold E err
    rw [Real.log_div (by positivity) (by positivity),he]
    change ((i:ℝ)-j)*Real.log 2 - ((EscapeSuffix.W x i : ℝ)-EscapeSuffix.W y j)*Real.log 3 -
      (Real.log x - Real.log y) = _
    ring
  rw [hd]
  constructor <;> linarith

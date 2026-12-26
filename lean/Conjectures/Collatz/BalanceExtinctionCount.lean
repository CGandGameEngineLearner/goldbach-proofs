import Mathlib

import Conjectures.Collatz.BalanceRoundingLoss

/- For the counting estimate 17 and 10 are integer weights for odd and even steps.
   The threshold 429/680 follows the entropy constants of BalanceRoundingLoss. -/
open Finset DropLoss
namespace BalExtDec26
noncomputable section

def low (x n : ℕ) : Prop := ∀ i : ℕ, i ≤ n → x ≤ X x i
def D (n : ℕ) : Finset ℕ := @Finset.filter ℕ (fun x => low x n ∧ Y x n = 0)
  (fun _ => Classical.propDecidable _) (Finset.Icc 1 n)

lemma memD (x n : ℕ) : x ∈ D n ↔ (1 ≤ x ∧ x ≤ n) ∧ low x n ∧ Y x n = 0 := by
  simp only [D, Finset.mem_filter, Finset.mem_Icc]

lemma cost_step (x i : ℕ) (hx : 0 < x) (h0 : x ≤ X x i) (h1 : x ≤ X x (i+1)) :
    (3*x+1)*(Y x i * X x (i+1)) ≤ (3*x+1)*(X x i * Y x (i+1)) + 2*(X x i * X x (i+1)) := by
  have hs := le_Y x i
  by_cases h : X x i % 2 = 0
  · have e : 2 * X x (i+1) = X x i := by rw [step]; unfold T; rw [ite_eq_left h]; omega
    have f : Y x i ≤ 2 * Y x (i+1) + 1 := by rw [stepY]; unfold c; rw [ite_eq_left h]; omega
    have a := Nat.mul_le_mul_right (X x i) f
    have b : 3*x+1 ≤ 4*X x (i+1) := by omega
    have z : Y x i * X x (i+1) * 2 ≤ X x i * Y x (i+1) * 2 + X x i := by
      linarith only [a, congrArg (fun t : ℕ => t * Y x i) e]
    linarith only [Nat.mul_le_mul_left (3*x+1) z, Nat.mul_le_mul_left (X x i) b]
  · have e : 2 * X x (i+1) = 3*X x i+1 := by rw [step]; unfold T; rw [ite_eq_right h]; omega
    have f : 3 * Y x i ≤ 2 * Y x (i+1) + 1 := by rw [stepY]; unfold c; rw [ite_eq_right h]; omega
    have z : Y x i * X x (i+1) ≤ X x i * Y x (i+1) + X x i := by
      linarith only [hs, Nat.mul_le_mul_right (X x i) f, congrArg (fun t : ℕ => t * Y x i) e]
    have b : 3*x+1 ≤ 2*X x (i+1) := by omega
    linarith only [Nat.mul_le_mul_left (3*x+1) z, Nat.mul_le_mul_left (X x i) b]

lemma cost (x n : ℕ) (hx : 0 < x) (hl : low x n) (hy : Y x n = 0) : 3*x+1 ≤ 2*n := by
  have A (i : ℕ) (hi : i ≤ n) :
      (3*x+1)*X x i ≤ (3*x+1)*Y x i + 2*i*X x i := by
    induction i with
    | zero => change (3*x+1)*x ≤ (3*x+1)*x + 2*0*x; simp
    | succ i ih =>
      have h0 := hl i (by omega)
      have h1 := hl (i+1) hi
      apply Nat.le_of_mul_le_mul_left _ (pos hx i)
      linarith only [Nat.mul_le_mul_right (X x (i+1)) (ih (by omega)), cost_step x i hx h0 h1]
  have a := A n le_rfl
  rw [hy, mul_zero, zero_add] at a
  exact Nat.le_of_mul_le_mul_right a (pos hx n)

def J : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, i+1 => J (T x) i + (if x % 2 = 0 then 0 else 1)
lemma J_step (x i : ℕ) : J x (i+1) = J (T x) i + (if x % 2 = 0 then 0 else 1) := by rw [J]
lemma J_zero (x : ℕ) : J x 0 = 0 := by rw [J]
lemma J_bound (x k : ℕ) : J x k ≤ k := by
  induction k generalizing x with
  | zero => simp [J_zero]
  | succ k ih =>
    rw [J_step]
    have := ih (T x)
    split <;> omega

def wt (x k : ℕ) : ℕ := 17 ^ (J x k) * 10 ^ (k - J x k)

lemma weight_sum (k a b : ℕ) (ha : a % 2 = 1) :
    (∑ i ∈ Finset.range (2^k), wt (a*i+b) k) = 27^k := by
  have pair_sum (f : ℕ → ℕ) (n : ℕ) :
      (∑ i ∈ Finset.range (2*n), f i) =
        ∑ i ∈ Finset.range n, (f (2*i) + f (2*i+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n+1) = 2*n+1+1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.add_assoc]
  induction k generalizing a b with
  | zero => simp [wt, J_zero]
  | succ k ih =>
    have half (d : ℕ) :
        (∑ i ∈ Finset.range (2^k), wt (2*(a*i)+d) (k+1)) =
          (if d % 2 = 0 then 10 else 17) * 27^k := by
      by_cases hd : d % 2 = 0
      · rw [ite_eq_left hd, ← ih a (T d) ha, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        have hc : (2*(a*i)+d) % 2 = 0 := by omega
        have ht : T (2*(a*i)+d) = a*i + T d := by
          unfold T
          rw [ite_eq_left hc, ite_eq_left hd]
          omega
        have hj := J_bound (a*i + T d) k
        unfold wt
        rw [J_step, ite_eq_left hc, Nat.add_zero, ht,
          show k+1 - J (a*i + T d) k = k - J (a*i + T d) k + 1 by omega, pow_succ]
        ring
      · rw [ite_eq_right hd, ← ih (3*a) (T d) (by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        have hc : (2*(a*i)+d) % 2 ≠ 0 := by omega
        have ht : T (2*(a*i)+d) = 3*a*i + T d := by
          unfold T
          rw [ite_eq_right hc, ite_eq_right hd, Nat.mul_assoc 3 a i]
          omega
        unfold wt
        rw [J_step, ite_eq_right hc, ht,
          show k+1 - (J (3*a*i + T d) k + 1) = k - J (3*a*i + T d) k by omega,
          pow_succ]
        ring
    rw [show (2:ℕ)^(k+1) = 2 * 2^k by rw [pow_succ, Nat.mul_comm], pair_sum]
    have even_arg (i : ℕ) : a*(2*i)+b = 2*(a*i)+b := by ring
    have odd_arg (i : ℕ) : a*(2*i+1)+b = 2*(a*i)+(a+b) := by ring
    simp_rw [even_arg, odd_arg]
    rw [Finset.sum_add_distrib, half b, half (a+b), pow_succ]
    by_cases hb : b % 2 = 0
    · rw [ite_eq_left hb, ite_eq_right (show (a+b) % 2 ≠ 0 by omega)]
      ring
    · rw [ite_eq_right hb, ite_eq_left (show (a+b) % 2 = 0 by omega)]
      ring

lemma keep_zero {x m : ℕ} (h : Y x m = 0) : ∀ n ≥ m, Y x n = 0 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => rw [stepY, ih, mul_zero, Nat.zero_div]

def mass (x i : ℕ) := 2 * X x i + 1

lemma loss_step (x i : ℕ) (hi : 0 < Y x i) :
    Y x (i+1) * mass x i < Y x i * mass x (i+1) := by
  have a : 2 * mass x (i+1) = c (X x i) * mass x i + 1 := by
    unfold mass
    rw [step]
    unfold T c
    split <;> omega
  have b : 2 * Y x (i+1) ≤ c (X x i) * Y x i := by rw [stepY]; omega
  linarith only [hi, Nat.mul_le_mul_right (mass x i) b,
    congrArg (fun t : ℕ => Y x i * t) a]

lemma extinct {x p : ℕ} (_hx : 0 < x) (hp : 0 < p) (he : X x p = x) :
    ∃ N, ∀ n ≥ N, Y x n = 0 := by
  classical
  have h : ∃ v : ℕ, ∃ i, X x i = x ∧ Y x i = v := ⟨x, 0, rfl, rfl⟩
  obtain ⟨i, hi, hy⟩ := Nat.find_spec h
  refine ⟨i, keep_zero ?_⟩
  by_contra hn
  have hip : X x (i+p) = x := by
    change T^[i+p] x = x
    rw [Function.iterate_add_apply, show T^[p] x = x from he]
    exact hi
  have hmin : Y x i ≤ Y x (i+p) := hy.le.trans (Nat.find_min' h ⟨i+p, hip, rfl⟩)
  have pos' : 0 < Y x (i+p) := lt_of_lt_of_le (Nat.pos_of_ne_zero hn) hmin
  have gt (j : ℕ) (hj : i < j) (jup : j ≤ i+p) :
      Y x j * mass x i < Y x i * mass x j := by
    induction j, hj using Nat.le_induction with
    | base => exact loss_step x i (by omega)
    | succ j hj ih =>
      have yj : 0 < Y x j := Nat.pos_of_ne_zero fun e =>
        (Nat.ne_of_gt pos') (keep_zero e _ (by omega))
      have e := loss_step x j yj
      have a := ih (by omega)
      have p1 (t : ℕ) : 0 < mass x t := by unfold mass; omega
      apply Nat.lt_of_mul_lt_mul_left (a := mass x j)
      linarith only [Nat.mul_lt_mul_of_pos_left e (p1 i),
        Nat.mul_lt_mul_of_pos_left a (p1 (j+1))]
  have z := gt (i+p) (by omega) le_rfl
  have eq : mass x (i+p) = mass x i := by unfold mass; rw [hip,hi]
  rw [eq] at z
  exact (not_lt_of_ge (Nat.mul_le_mul_right (mass x i) hmin)) z

open DropLoss Finset in
lemma reverse_bound (hm : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → D n ⊆ D (n+1))
    (hc : ∃ C : ℕ, ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ (D n).card ≤ C) :
    ∃ B : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → X x p = x → x ≤ B := by
  classical
  obtain ⟨n₀, hm⟩ := hm
  obtain ⟨C, hc⟩ := hc
  have sub (a b : ℕ) (ha : n₀ ≤ a) (hab : a ≤ b) : D a ⊆ D b := by
    induction b, hab using Nat.le_induction with
    | base => exact fun _ h => h
    | succ b h ih => exact fun _ hv => hm b (ha.trans h) (ih hv)
  let U := (range (C+1)).filter (fun k => ∃ n, n₀ ≤ n ∧ (D n).card = k)
  have hu (n : ℕ) (hn : n₀ ≤ n) : (D n).card ∈ U := by
    obtain ⟨m, hnm, hcm⟩ := hc n
    have hcn := (card_le_card (sub n m hn hnm)).trans hcm
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hcn), n, hn, rfl⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image U id ⟨_, hu n₀ le_rfl⟩
  obtain ⟨M, hM, heq⟩ := (mem_filter.mp hv).2
  have stable (n : ℕ) (hn : M ≤ n) : D M = D n := by
    apply Finset.eq_of_subset_of_card_le (sub M n hM hn)
    rw [heq]
    exact hmax _ (hu n (hM.trans hn))
  have add (z i j : ℕ) : X z (i+j) = X (X z j) i :=
    Function.iterate_add_apply T i j z
  have wrap (z p : ℕ) (hp : 0 < p) (hz : X z p = z) (i : ℕ) :
      ∃ j < p, X z j = X z i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i < p
      · exact ⟨i, hi, rfl⟩
      obtain ⟨j, hj, hj'⟩ := ih (i-p) (by omega)
      refine ⟨j, hj, hj'.trans ?_⟩
      calc
        X z (i-p) = X z (i-p+p) := by rw [add, hz]
        _ = X z i := by rw [Nat.sub_add_cancel (by omega : p ≤ i)]
  have orbit (z : ℕ) : ∃ b : ℕ, (∃ p : ℕ, 0 < p ∧ X z p = z) →
      ∀ i, X z i ≤ b := by
    by_cases h : ∃ p : ℕ, 0 < p ∧ X z p = z
    · obtain ⟨p, hp, he⟩ := h
      refine ⟨(range p).sup (X z), fun _ i => ?_⟩
      obtain ⟨j, hj, hji⟩ := wrap z p hp he i
      rw [← hji]
      exact Finset.le_sup (f := X z) (mem_range.mpr hj)
    · exact ⟨0, fun he => (h he).elim⟩
  choose B hB using orbit
  refine ⟨(D M).sup B, fun y p hy hp hper => ?_⟩
  have hit : ∃ x : ℕ, ∃ i, X y i = x := ⟨y, 0, rfl⟩
  let x := Nat.find hit
  obtain ⟨i, hi⟩ : ∃ i, X y i = x := Nat.find_spec hit
  obtain ⟨j, hj, hji⟩ := wrap y p hp hper i
  have hxy : X y j = x := hji.trans hi
  have hx : 0 < x := hxy ▸ DropLoss.pos hy j
  have xp : X x p = x := by
    rw [← hxy, ← add, Nat.add_comm p j, add, hper]
  have lx (n : ℕ) : low x n := by
    intro t _
    exact Nat.find_min' hit ⟨t+j, (add y t j).trans (by rw [hxy])⟩
  obtain ⟨N, hN⟩ := extinct hx hp xp
  let n := M + N + x
  have hmem : x ∈ D M := by
    rw [stable n (by unfold n; omega)]
    exact (memD x n).mpr ⟨⟨hx, by unfold n; omega⟩, lx n, hN n (by unfold n; omega)⟩
  have back : X x (p-j) = y := by
    rw [← hxy, ← add, Nat.sub_add_cancel hj.le, hper]
  have hb := hB x ⟨p, hp, xp⟩ (p-j)
  rw [back] at hb
  exact hb.trans (Finset.le_sup (f := B) hmem)

def Loss : Prop :=
  ∃ H₀ : ℕ, ∀ H x n : ℕ, H₀ ≤ H → 0 < x → Set.InjOn (X x) (Set.Iic n) →
    (∀ i ≤ n, H ≤ X x i) → Y x n ≤ X x n ∧ H*(X x n-Y x n)^20 ≤ (X x n)^20

lemma high (hL : Loss) :
    ∃ H : ℕ, ∀ n x : ℕ, x ∈ D n → H ≤ x →
    low x (n+1) ∧ ∃ z p : ℕ, x ≤ z ∧ 0 < p ∧ X z p = z := by
  obtain ⟨H, h⟩ := hL
  refine ⟨H+2, fun n x hx hb => ?_⟩
  obtain ⟨⟨hp,_⟩,hl,hy⟩ := (memD x n).mp hx
  have hi : ¬Set.InjOn (X x) (Set.Iic n) := by
    intro hf
    have w := (h x x n (by omega) hp hf hl).2
    rw [hy,Nat.sub_zero] at w
    have z : 0 < X x n ^ 20 := pow_pos (pos hp n) _
    have u : x ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa only [one_mul] using w) z
    omega
  have dup : ∃ i j, i < j ∧ j ≤ n ∧ X x i = X x j := by
    by_contra! hn
    apply hi
    intro i hi j hj he
    rcases lt_trichotomy i j with l|l|l
    · exact (hn _ _ l hj he).elim
    · exact l
    · exact (hn _ _ l hi he.symm).elim
  obtain ⟨i,j,hij,hj,he⟩ := dup
  have xa (a b : ℕ) : X x (a+b) = X (X x b) a :=
    Function.iterate_add_apply T a b x
  constructor
  · intro t ht
    by_cases ht' : t ≤ n
    · exact hl t ht'
    rw [← Nat.sub_add_cancel (show j ≤ t by omega), xa, ← he, ← xa]
    exact hl _ (by omega)
  · refine ⟨X x i,j-i,hl i (by omega),by omega,?_⟩
    rw [← xa, Nat.sub_add_cancel hij.le, he]

lemma monoD (hL : Loss) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → D n ⊆ D (n+1) := by
  classical
  obtain ⟨H,hH⟩ := high hL
  have cut (x : ℕ) : ∃ k : ℕ, ∀ n ≥ k, low x n → low x (n+1) := by
    by_cases hx : ∀ n, low x n
    · exact ⟨0, fun n _ _ => hx (n+1)⟩
    push Not at hx
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, fun n hn he => (hm fun t ht => he t (ht.trans hn)).elim⟩
  choose k hk using cut
  refine ⟨(range H).sup k, fun n hn x hx => ?_⟩
  obtain ⟨⟨hp,hxn⟩,hl,hy⟩ := (memD x n).mp hx
  refine (memD x (n+1)).mpr ⟨⟨hp,by omega⟩,?_,keep_zero hy _ (by omega)⟩
  rcases lt_or_ge x H with h|h
  · exact hk x n ((Finset.le_sup (f:=k) (mem_range.mpr h)).trans hn) hl
  · exact (hH n x hx h).1

lemma forward (hL : Loss) (hb : ∃ B : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → X x p = x → x ≤ B) :
    ∃ C : ℕ, ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ (D n).card ≤ C := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨H,hH⟩ := high hL
  refine ⟨H+B+1,fun n => ⟨n, le_rfl, ?_⟩⟩
  have sub : D n ⊆ range (H+B+1) := by
    intro x hx
    rw [mem_range]
    have hp := ((memD x n).mp hx).1.1
    by_cases h : H ≤ x
    · obtain ⟨z,p,hz,hs,he⟩ := (hH n x hx h).2
      have := hB z p (by omega) hs he
      omega
    · omega
  simpa only [card_range] using card_le_card sub

lemma growth (z k : ℕ) (h : ∀ i ≤ k, 10000 ≤ X z i) :
    2^k * 10000^(J z k) * X z k ≤ 30001^(J z k)*z := by
  induction k generalizing z with
  | zero => simp [J_zero, X]
  | succ k ih =>
    have hx : 10000 ≤ z := h 0 (Nat.zero_le _)
    have eq (i : ℕ) : X z (i+1) = X (T z) i := Function.iterate_succ_apply T i z
    have a := ih (T z) fun i hi => by rw [← eq]; exact h _ (by omega)
    rw [eq, J_step]
    by_cases he : z % 2 = 0
    · have g : 2 * T z = z := by unfold T; rw [ite_eq_left he]; omega
      rw [ite_eq_left he, add_zero, pow_succ]
      linarith only [a,congrArg (fun t : ℕ => 30001^(J (T z) k) * t) g]
    · have g : 2 * 10000 * T z ≤ 30001*z := by unfold T; rw [ite_eq_right he]; omega
      rw [ite_eq_right he, pow_succ 2, pow_succ 10000, pow_succ 30001]
      linarith only [a, Nat.mul_le_mul_left (30001^(J (T z) k)) g]

lemma odds (x n k : ℕ) (hx : 10000 ≤ x) (hl : low x n) (hk : k ≤ n) :
    429*k ≤ 680*J x k := by
  have a := growth x k (fun i hi => hx.trans (hl i (hi.trans hk)))
  have g : 2^k * 10000^(J x k) ≤ 30001^(J x k) :=
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ (hl k hk)).trans a) (by omega : 0 < x)
  have num : (30001:ℕ)^429 ≤ 2^680 * 10000^429 := by decide +kernel
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 10000 ^ (429*J x k) by positivity)
  calc
    _ = (2^k * 10000^(J x k)) ^ 429 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 429 k, mul_comm 429 (J x k)]
    _ ≤ (30001^(J x k))^429 := Nat.pow_le_pow_left g _
    _ = (30001^429)^(J x k) := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (2^680 * 10000^429)^(J x k) := Nat.pow_le_pow_left num _
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

lemma weight_bound (x k : ℕ) (h : 429*k ≤ 680*J x k) :
    (27^k)^680 ≤ (2^k)^646 * (wt x k)^680 := by
  let j := J x k
  have h0 : 429*k ≤ j*680 := by change 429*k ≤ J x k * 680; omega
  have hj : j ≤ k := J_bound _ _
  have a : (27:ℕ)^680 ≤ 2^646 * 17^429 * 10^251 := by decide +kernel
  have b : 17^(429*k)*10^(251*k) ≤ (wt x k)^680 := by
    let u := j*680 - 429*k
    have eu : 251*k = u+(k-j)*680 := by unfold u; omega
    have ej : j*680 = 429*k+u := by unfold u; omega
    change _ ≤ (17^j * 10^(k-j)) ^ 680
    rw [mul_pow, ← pow_mul, ← pow_mul, eu, ej, pow_add, pow_add 17, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
  calc
    _ = (27^680)^k := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (2^646 * 17^429 * 10^251)^k := Nat.pow_le_pow_left a _
    _ = (2^k)^646 * (17^(429*k) * 10^(251*k)) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_comm 646 k, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ b

lemma card_large (n k : ℕ) (S : Finset ℕ) (hs : S ⊆ range (2^k))
    (hc : ∀ x ∈ S, 10000 ≤ x ∧ low x n) (hk : k ≤ n) : S.card^20 ≤ (2^k)^19 := by
  by_cases hem : S.Nonempty
  · obtain ⟨x,hx,hmin⟩ := exists_min_image S (fun z => wt z k) hem
    have hsum : S.card * wt x k ≤ 27^k := by
      calc
        _ = ∑ _y ∈ S, wt x k := by simp
        _ ≤ ∑ y ∈ S, wt y k := sum_le_sum hmin
        _ ≤ ∑ y ∈ range (2^k), wt y k := sum_le_sum_of_subset hs
        _ = _ := by simpa using weight_sum k 1 0 (by decide)
    have w := weight_bound x k (odds x n k (hc x hx).1 (hc x hx).2 hk)
    have a := (Nat.pow_le_pow_left hsum 680).trans w
    rw [mul_pow] at a
    have hw : 0 < (wt x k)^680 := by unfold wt; positivity
    have b := Nat.le_of_mul_le_mul_right a hw
    apply (Nat.pow_le_pow_iff_left (by decide : (34:ℕ) ≠ 0)).mp
    rw [← pow_mul, ← pow_mul]
    exact b
  · rw [Finset.not_nonempty_iff_eq_empty.mp hem, card_empty, zero_pow (by decide)]
    exact Nat.zero_le _

lemma card_all : ∃ C : ℕ, ∀ n : ℕ, (D n).card ^ 20 ≤ C * n ^ 19 := by
  refine ⟨10001^20 * 2^19, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    have h : D 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      have := ((memD x 0).mp hx).1
      omega
    simp [h]
  let k := Nat.log 2 n + 1
  have hk : k ≤ n := Nat.log_lt_self 2 hn
  have hn' : n < 2^k := Nat.lt_pow_succ_log_self (by decide) n
  let S := (D n).filter (fun x => 10000 ≤ x)
  have sub : S ⊆ range (2^k) := fun x h =>
    mem_range.mpr (lt_of_le_of_lt (((memD x n).mp (mem_filter.mp h).1).1.2) hn')
  have hS := card_large n k S sub (fun x hx =>
    ⟨(mem_filter.mp hx).2, ((memD x n).mp (mem_filter.mp hx).1).2.1⟩) hk
  have hsub : D n ⊆ S ∪ range 10000 := by
    intro x hx
    rcases le_or_gt 10000 x with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_range.mpr h)
  have hb := (card_le_card hsub).trans (card_union_le S (range 10000))
  rw [card_range] at hb
  have hc : (D n).card ≤ 10001 * max S.card 1 := by omega
  have hd : (max S.card 1)^20 ≤ (2^k)^19 := by
    rcases le_total 1 S.card with h|h
    · rwa [max_eq_left h]
    · rw [max_eq_right h, one_pow]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have he : 2^k ≤ 2*n := by
    unfold k
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn)
  calc
    _ ≤ (10001 * max S.card 1)^20 := Nat.pow_le_pow_left hc _
    _ = 10001^20 * (max S.card 1)^20 := mul_pow _ _ _
    _ ≤ 10001^20 * (2*n)^19 := Nat.mul_le_mul_left _ (hd.trans (Nat.pow_le_pow_left he _))
    _ = _ := by rw [mul_pow, mul_assoc]

end
end BalExtDec26

theorem Conjectures.Collatz.BalanceExtinctionCount : (by
  classical
  exact (let T : ℕ → ℕ := fun z => if z % 2 = 0 then z / 2 else (3*z+1)/2;
    let c : ℕ → ℕ := fun z => if z % 2 = 0 then 1 else 3;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let Y : ℕ → ℕ → ℕ := fun x n => Nat.rec (motive := fun _ => ℕ) x (fun i u => c (X x i) * u / 2) n;
    let low : ℕ → ℕ → Prop := fun x n => ∀ i : ℕ, i ≤ n → x ≤ X x i;
    let D : ℕ → Finset ℕ := fun (n : ℕ) => @Finset.filter ℕ (fun (x : ℕ) => low x n ∧ Y x n = 0) (fun _ => Classical.propDecidable _) (Finset.Icc 1 n);
    (∀ x n : ℕ, 0 < x → low x n → Y x n = 0 → 3*x+1 ≤ 2*n) ∧
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → D n ⊆ D (n+1)) ∧
    (∃ C : ℕ, ∀ n : ℕ, (D n).card ^ 20 ≤ C * n ^ 19) ∧
    ((∃ B : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → T^[p] x = x → x ≤ B) ↔ (∃ C : ℕ, ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ (D n).card ≤ C)))) := by
  classical
  have hL : BalExtDec26.Loss := Conjectures.Collatz.BalanceRoundingLoss
  have hm := BalExtDec26.monoD hL
  exact ⟨BalExtDec26.cost, hm, BalExtDec26.card_all,
    BalExtDec26.forward hL, BalExtDec26.reverse_bound hm⟩

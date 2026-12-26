import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

noncomputable section
open Finset
namespace SubBias

def bp (p : ℝ) (n k : ℕ) : ℝ := (n.choose k:ℝ)*p^k*(1-p)^(n-k)

variable {p : ℝ} {n k m j : ℕ}

lemma bp_nonneg (hp : 0 ≤ p) (hq : p ≤ 1) (n k : ℕ) : 0 ≤ bp p n k := by
  have h := sub_nonneg.mpr hq
  unfold bp
  positivity

lemma bp_lt (p : ℝ) (h : n < k) : bp p n k = 0 := by
  simp [bp,Nat.choose_eq_zero_of_lt h]

lemma bp_rec (p : ℝ) (n k : ℕ) :
    bp p (n+1) (k+1) = p * bp p n k + (1-p)*bp p n (k+1) := by
  by_cases h : k < n
  · unfold bp
    rw [Nat.choose_succ_succ',Nat.cast_add,Nat.succ_sub_succ_eq_sub, pow_succ p k,
        show n-k=n-(k+1)+1 by omega,pow_succ (1-p)]
    ring
  by_cases he : k = n
  · subst k
    rw [bp_lt _ (by omega : n < n+1)]
    simp [bp,pow_succ,mul_comm]
  rw [bp_lt _ (show n+1 < k+1 by omega),bp_lt _ (show n<k by omega),
    bp_lt _ (show n < k+1 by omega)]
  ring

lemma bp_zero (p : ℝ) (n : ℕ) : bp p n 0 = (1-p)^n := by simp [bp]

lemma bp_sum (p : ℝ) (n : ℕ) : ∑ i ∈ range (n+1), bp p n i = 1 := by
  have h := add_pow p (1-p) n
  rw [show p+(1-p)=1 by ring,one_pow] at h
  refine Eq.trans ?_ h.symm
  apply sum_congr rfl
  intro i hi
  unfold bp
  ring

lemma bp_sum_extend (p : ℝ) (hn : n < m) : ∑ i ∈ range m, bp p n i = 1 := by
  rw [← bp_sum p n]
  exact (sum_subset (range_mono (show n+1 ≤ m by omega))
    (fun i _ hi => bp_lt _ (by simp only [mem_range] at hi; omega))).symm

lemma bp_step (p : ℝ) (n j : ℕ) :
    (1-p)*(j+1:ℝ)*bp p n (j+1) = p * (↑(n-j:ℕ):ℝ) * bp p n j := by
  by_cases h : j < n
  · have e : (n.choose (j+1):ℝ) * (j+1:ℝ) = (n.choose j:ℝ) * (↑(n-j:ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n j
    unfold bp
    rw [pow_succ p,show n-j=n-(j+1)+1 by omega,pow_succ (1-p)]
    rw [show n-j=n-(j+1)+1 by omega] at e
    linear_combination p * p^j * (1-p) * (1-p)^(n-(j+1)) * e
  rw [bp_lt _ (show n<j+1 by omega),Nat.sub_eq_zero_of_le (by omega : n ≤ j)]
  simp

lemma bp_up (hp : 0 < p) (hq : p < 1) (hj : (j:ℝ)+1 ≤ (n+1:ℝ)*p) :
    bp p n j ≤ bp p n (j+1) := by
  have a := bp_nonneg hp.le hq.le n j
  apply le_of_mul_le_mul_left _ (show 0<(1-p)*(j+1:ℝ) by have := sub_pos.mpr hq; positivity)
  rw [bp_step]
  apply mul_le_mul_of_nonneg_right _ a
  have t : (n:ℝ) - j ≤ (↑(n-j:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n ≤ n-j+j by omega)
  linarith [mul_le_mul_of_nonneg_left t hp.le]

lemma bp_down (hp : 0 < p) (hq : p < 1) (hj : (n+1:ℝ)*p ≤ (j:ℝ)+1) :
    bp p n (j+1) ≤ bp p n j := by
  by_cases h : j ≤ n
  · have a := bp_nonneg hp.le hq.le n j
    apply le_of_mul_le_mul_left _ (show 0<(1-p)*(j+1:ℝ) by have := sub_pos.mpr hq; positivity)
    rw [bp_step,Nat.cast_sub h]
    apply mul_le_mul_of_nonneg_right _ a
    linarith
  · rw [bp_lt _ (show n < j+1 by omega)]
    exact bp_nonneg hp.le hq.le ..

lemma bp_mono (hp : 0 < p) (hq : p < 1) (h : j ≤ k) (hk : (k:ℝ) ≤ (n+1:ℝ)*p) :
    bp p n j ≤ bp p n k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    rw [Nat.cast_succ] at hk
    exact (ih (by linarith)).trans (bp_up hp hq hk)

lemma bp_mode (hp : 0 < p) (hq : p < 1) (hl : (j:ℝ) ≤ (n+1:ℝ)*p)
    (hu : (n+1:ℝ)*p ≤ (j:ℝ)+1) (i : ℕ) : bp p n i ≤ bp p n j := by
  rcases le_total i j with h|h
  · exact bp_mono hp hq h hl
  induction i,h using Nat.le_induction with
  | base => exact le_rfl
  | succ i h ih =>
    exact (bp_down hp hq (show (n+1:ℝ)*p ≤ (i:ℝ)+1 by
      linarith [show (j:ℝ) ≤ i by exact_mod_cast h])).trans ih

lemma bp_mul (p : ℝ) (n k : ℕ) :
    ((k:ℝ)+1)*bp p (n+1) (k+1) = ((n:ℝ)+1)*p*bp p n k := by
  have e : ((n:ℝ)+1)*n.choose k = ((n+1).choose (k+1):ℝ)*(k+1:ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  unfold bp
  rw [pow_succ p,Nat.succ_sub_succ_eq_sub]
  linear_combination -p^(k+1)*(1-p)^(n-k)*e

lemma bp_mean (p : ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), (i:ℝ)*bp p n i = (n:ℝ)*p := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_succ,bp_mul]
    rw [← mul_sum,bp_sum,mul_one]

lemma bp_peak (hp : 0 < p) (hq : p < 1) (j : ℕ) :
    ∃ n, 1 ≤ (4*(j:ℝ)+2)*bp p n j := by
  let n := ⌊(j:ℝ)/p⌋₊
  have h1 : (n:ℝ)*p ≤ j := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity : 0 ≤ (j:ℝ)/p))
  have h2 : (j:ℝ) < (n+1:ℝ)*p := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have hm := bp_mode hp hq h2.le (show (n+1:ℝ)*p ≤ (j:ℝ)+1 by linarith)
  let F := fun i : ℕ => if i < 2*j+1 then bp p n j else 0
  have hu : (∑ i ∈ range (n+1), F i) ≤ (2*(j:ℝ)+1)*bp p n j := by
    have hs : ((range (n+1)).filter (fun i => i < 2*j+1)).card ≤ 2*j+1 :=
      (card_le_card (show _ ⊆ range (2*j+1) from fun i h =>
        mem_range.mpr (mem_filter.mp h).2)).trans (card_range _).le
    unfold F
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (bp_nonneg hp.le hq.le ..)
  have h : (2*(j:ℝ)+1) * ∑ i ∈ range (n+1), bp p n i ≤
      (2*(j:ℝ)+1)*(∑ i ∈ range (n+1), F i) + ∑ i ∈ range (n+1), (i:ℝ)*bp p n i := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hx := bp_nonneg hp.le hq.le n i
    unfold F
    split
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hm i) (by positivity)) (by positivity)
    next u =>
      rw [mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2*j+1 ≤ i by omega)) hx
  rw [bp_sum,bp_mean] at h
  refine ⟨n,?_⟩
  have v := h.trans (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) h1)
  apply le_of_mul_le_mul_left _ (show 0 < 2*(j:ℝ)+1 by positivity)
  linarith only [v]

lemma bp_dated (p : ℝ) (h : k ≤ n) :
    ((n:ℝ)+1-k)*bp p (n+1) k = ((n:ℝ)+1)*(1-p)*bp p n k := by
  have e : (n.choose k:ℝ)*(n+1:ℝ) = ((n+1).choose k:ℝ)*((n:ℝ)+1-k) := by
    have a := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at a
    exact a
  unfold bp
  rw [show n+1-k=n-k+1 by omega,pow_succ (1-p)]
  linear_combination -p^k*(1-p)^(n-k)*(1-p)*e

lemma bp_time_peak (hp : 0 < p) (hq : p < 1) (he : n*p = (k:ℝ)) (m : ℕ) :
    bp p m k ≤ bp p n k := by
  rcases le_total m n with h|h
  · induction n,h using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have up : ∀ l ≤ n, bp p l k ≤ bp p (l+1) k := by
        intro l hl
        by_cases hv : k ≤ l
        · have h1 : (l+1:ℝ)*p ≤ k := by
            rw [← he, Nat.cast_succ]
            exact mul_le_mul_of_nonneg_right (by gcongr) hp.le
          have h2 : (k:ℝ) ≤ l := by exact_mod_cast hv
          apply le_of_mul_le_mul_left _ (show 0 < (l:ℝ)+1-k by linarith)
          rw [bp_dated _ hv]
          exact mul_le_mul_of_nonneg_right (by linarith) (bp_nonneg hp.le hq.le ..)
        · rw [bp_lt _ (show l < k by omega)]
          exact bp_nonneg hp.le hq.le ..
      have t {v : ℕ} (hv : m ≤ v) (hw : v ≤ n+1) : bp p m k ≤ bp p v k := by
        induction v,hv using Nat.le_induction with
        | base => exact le_rfl
        | succ v hv iv => exact (iv (by omega)).trans (up v (by omega))
      exact t (by omega) le_rfl
  · have hk : k ≤ n := by
      have e : (k:ℝ) ≤ n := by rw [← he]; nlinarith [Nat.cast_nonneg (α:=ℝ) n]
      exact_mod_cast e
    induction m,h using Nat.le_induction with
    | base => exact le_rfl
    | succ m h ih =>
      have h1 : (k:ℝ) ≤ (m+1:ℝ)*p := by
        rw [← he]
        exact mul_le_mul_of_nonneg_right (by linarith [show (n:ℝ) ≤ m by exact_mod_cast h]) hp.le
      have h2 : (k:ℝ) ≤ m := by exact_mod_cast hk.trans h
      refine le_trans ?_ ih
      apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)+1-k by linarith)
      rw [bp_dated _ (hk.trans h)]
      exact mul_le_mul_of_nonneg_right (by linarith) (bp_nonneg hp.le hq.le ..)

lemma bp_join (hp : 0 < p) (hq : p < 1) (n k m j : ℕ) :
    bp p n k * bp p m j ≤ bp p (n+m) (k+j) := by
  by_cases h : k ≤ n ∧ j ≤ m
  · have ht : n.choose k * m.choose j ≤ (n+m).choose (k+j) := by
      rw [Nat.add_choose_eq]
      exact single_le_sum (f:=fun ab : ℕ × ℕ => n.choose ab.1 * m.choose ab.2)
        (fun _ _ => Nat.zero_le _) (show (k,j) ∈ antidiagonal (k+j) by simp)
    have hq' := sub_pos.mpr hq
    unfold bp
    rw [show n+m-(k+j)=(n-k)+(m-j) by omega,pow_add,pow_add]
    calc
      _ = ((n.choose k:ℝ)*m.choose j) * (p^k*p^j) * ((1-p)^(n-k)*(1-p)^(m-j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast ht) (by positivity)) (by positivity)
  · have e := bp_nonneg hp.le hq.le (n+m) (k+j)
    rcases not_and_or.mp h with h|h
    · rw [bp_lt p (show n < k by omega),zero_mul]; exact e
    · rw [bp_lt p (show m < j by omega),mul_zero]; exact e

theorem bp_compare (hp : 0 < p) (hq : p < 1) (he : n*p = (k:ℝ)) (hj : j ≤ k) (m : ℕ) :
    bp p m (k-j) ≤ (4*(j:ℝ)+2)*bp p n k := by
  obtain ⟨u,hu⟩ := bp_peak hp hq j
  have e := bp_join hp hq u j m (k-j)
  rw [Nat.add_sub_of_le hj] at e
  calc
    _ ≤ (4*(j:ℝ)+2)*bp p u j * bp p m (k-j) :=
      le_mul_of_one_le_left (bp_nonneg hp.le hq.le ..) hu
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (e.trans (bp_time_peak hp hq he _)) (by positivity)

end SubBias

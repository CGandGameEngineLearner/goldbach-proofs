import Conjectures.Collatz.InverseSublinearBias.Kernel
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
open Finset
namespace SubBias

/-- 从标号零开始的 n 个位置中精确选择 k 个。 -/
def amp (k n : ℕ) (y : ℝ) := amplitude (k+1) (n+1) y

lemma amp_zero (n : ℕ) (y : ℝ) : amp 0 n y = 1 := by
  simp [amp,amplitude,digits,ep_zero]

lemma amp_empty (k : ℕ) (y : ℝ) : amp (k+1) 0 y = 0 := by
  have e : (range 0).powersetCard (k+1) = ∅ := by
    rw [← card_eq_zero,card_powersetCard,card_range,Nat.choose_eq_zero_of_lt (by omega)]
  simp only [amp,amplitude,Nat.add_sub_cancel,e,sum_empty]

lemma amp_step (k n : ℕ) (y : ℝ) :
    amp (k+1) (n+1) y = amp (k+1) n y + ep (y*2^n) * amp k n (3*y) :=
  amplitude_next k n y

lemma amp_one (n : ℕ) (y : ℝ) : amp 1 n y = ∑ i ∈ range n, ep (y*2^i) := by
  induction n with
  | zero => rw [amp_empty,sum_range_zero]
  | succ n ih => rw [amp_step,ih,amp_zero,mul_one,sum_range_succ]

lemma amp_flat (k n : ℕ) : amp k n 0 = (n.choose k:ℂ) := by
  simp [amp,amplitude,card_powersetCard,ep_zero]

lemma amp_bound (k n : ℕ) (y : ℝ) : ‖amp k n y‖ ≤ n.choose k := by
  unfold amp amplitude
  exact (norm_sum_le _ _).trans_eq (by simp [ep_norm,card_powersetCard])

lemma amp_split (k n m : ℕ) (y : ℝ) :
    amp k (n+m) y = ∑ j ∈ range (k+1), amp (k-j) n (3^j*y) * amp j m (2^n*y) := by
  induction m generalizing k y with
  | zero =>
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp [amp_zero]
    · intro i _ hi
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [amp_empty,mul_zero]
  | succ m ih =>
    cases k with
    | zero => simp [amp_zero]
    | succ k =>
      rw [← Nat.add_assoc,amp_step,ih,ih,mul_sum,sum_range_succ' (n:=k+1),
        sum_range_succ' (n:=k+1),add_right_comm,← sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro j _
        rw [amp_step j m,pow_succ (3:ℝ) j,mul_assoc ((3:ℝ)^j),Nat.succ_sub_succ_eq_sub,
          show y*2^(n+m) = 2^n*y*2^m by ring]
        ring
      · rw [amp_zero,amp_zero]

lemma choose_split (k n m : ℕ) : ((n+m).choose k:ℝ) =
    ∑ j ∈ range (k+1), (n.choose (k-j):ℝ) * m.choose j := by
  rw [Nat.add_choose_eq,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  simp only [show k+1-1-i=k-i by omega,show k-(k-i)=i by omega]

lemma choose_split' (k n m : ℕ) : ((n+m).choose k:ℝ) =
    ∑ j ∈ range (k+1), (n.choose j:ℝ) * m.choose (k-j) := by
  rw [Nat.add_comm,choose_split]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma amp_split' (k n m : ℕ) (y : ℝ) :
    amp k (n+m) y = ∑ i ∈ range (k+1), amp i n (3^(k-i)*y) * amp (k-i) m (2^n*y) := by
  rw [amp_split,← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (by omega : i ≤ k)]

end SubBias

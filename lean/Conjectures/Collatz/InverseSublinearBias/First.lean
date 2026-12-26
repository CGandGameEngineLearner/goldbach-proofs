import Conjectures.Collatz.InverseSublinearBias.Minor

noncomputable section
open Finset
namespace SubBias

variable {d k r h a n : ℕ} {x : ℝ} {c : ℤ}

lemma isolated (hd : k ≤ d) (he : x*3^(d+1) = c) (hc : ¬(3:ℤ)^(d+1-k) ∣ c) (n : ℕ) :
    ‖amp k n x‖ ≤ cost 2 (2*3^d) 1 k n := by
  let y : ℕ → ℝ := fun i => if i=0 then 0 else x
  have hs : Sep 2 (2*3^d) k y := by
    apply sep_of_gap hd
    intro i hi j hj hij
    have ih := mem_range.mp hi
    have jh := mem_range.mp hj
    rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨-c,by simp [y,he],by simpa using hc⟩
    · exact ⟨c,by simp [y,he],hc⟩
  have e := joint (by positivity) hs n
  simp only [sum_range_succ,sum_range_zero,zero_add,y,ite_true,Nat.succ_ne_zero,ite_false,
    amp_flat,Complex.norm_natCast] at e
  exact le_of_add_le_add_left e

lemma coeff_amp (k n : ℕ) (x : ℝ) : ‖coeff k (n+1) x‖ = ‖amp (k-1) n (-2*x)‖ := by
  simp [coeff_norm,amp,amplitude]

lemma coeff_small (hk : 0 < k) (hh : h < k) (x : ℝ) : coeff k h x = 0 := by
  cases h with
  | zero => simp [coeff]
  | succ n =>
    apply norm_eq_zero.mp
    rw [coeff_amp]
    have e := amp_bound (k-1) n (-2*x)
    rw [Nat.choose_eq_zero_of_lt (by omega : n < k-1),Nat.cast_zero] at e
    exact le_antisymm e (norm_nonneg _)

lemma cost_minor (hk : 14 ≤ k) (hh : k ≤ n+1) (A H : ℕ) :
    cost A H 1 (k-1) n ≤ room A H^k * minor k (n+1) := by
  rw [cost,minor,ite_eq_right (by omega),Nat.sub_add_cancel (by omega : 1 ≤ k),Nat.cast_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (by omega))
    (pow_nonneg (zero_le_one.trans (room_one ..)) _)

lemma firstCoeff (hk : 14 ≤ k) (ha : a % 3 ≠ 0) (h : ℕ) :
    ‖coeff k h (root k 0 a)‖ ≤ room 2 (2*3^(k-1))^k * minor k h := by
  by_cases hh : h < k
  · rw [coeff_small (by omega) hh,norm_zero,minor,ite_eq_left hh,mul_zero]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  have he : -2*root k 0 a*3^(k-1+1) = (↑(-(2*(a:ℤ))):ℝ) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k),root]
    push_cast
    field_simp
    ring
  have ht : ¬(3:ℤ)^(k-1+1-(k-1)) ∣ -(2*(a:ℤ)) := by
    rw [Nat.add_sub_cancel_left,pow_one,dvd_neg]
    intro t
    have v := (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by norm_num⟩).dvd_of_dvd_mul_left t
    exact ha (Nat.mod_eq_zero_of_dvd (by exact_mod_cast v))
  rw [coeff_amp]
  exact (isolated le_rfl he ht n).trans (cost_minor hk (by omega) ..)

def firstC (r : ℕ) : ℝ := ∑ k ∈ range (2*r+1), room 2 (2*3^(k-1))^k * price k

lemma firstC_nonneg (r : ℕ) : 0 ≤ firstC r :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (zero_le_one.trans (room_one ..)) _)
    (price_nonneg _)

theorem first_estimate (hr : 14 ≤ r) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    firstBound r (firstC r) p := by
  intro k hk hu a ha n
  have hb : room 2 (2*3^(k-1))^k * price k ≤ firstC r :=
    single_le_sum (f:=fun j => room 2 (2*3^(j-1))^j * price j)
      (fun _ _ => mul_nonneg (pow_nonneg (zero_le_one.trans (room_one ..)) _) (price_nonneg _))
      (mem_range.mpr (by omega : k < 2*r+1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (dust_sum hp hq (by omega : 7 ≤ k) n)
    (pow_nonneg (zero_le_one.trans (room_one ..)) _))
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  rw [dust,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (firstCoeff (by omega) ha h) (wt_nonneg hp hq ..)

end SubBias

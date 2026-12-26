import Conjectures.Collatz.DriftWeightedBoundary.Entropy

noncomputable section
open Finset
namespace DWB

def R : ℝ := r / (r-1)

theorem R_one : 1 ≤ R := by
  unfold R
  apply (le_div_iff₀ (sub_pos.mpr one_lt_r)).mpr
  linarith

theorem R_pos : 0 < R := zero_lt_one.trans_le R_one

private theorem R_mul : R * r = R + r := by
  have h : R * (r-1) = r := div_mul_cancel₀ _ (sub_pos.mpr one_lt_r).ne'
  linarith

theorem r_one_pow (j : ℕ) : 1 ≤ r ^ j := one_le_pow₀ one_lt_r.le

theorem rj_pos (j : ℕ) : 0 < r ^ j := zero_lt_one.trans_le (r_one_pow j)

theorem index_bound (j : ℕ) : (j:ℝ) + 1 ≤ R * r ^ j := by
  induction j with
  | zero => simpa using R_one
  | succ j ih =>
    push_cast
    rw [pow_succ]
    have h : R * (r ^ j * r) = R * r ^ j + r ^ (j+1) := by
      rw [show R * (r ^ j * r) = R * r * r ^ j by ring, R_mul, pow_succ]
      ring
    linarith [r_one_pow (j+1)]

private theorem rising (m : ℕ) :
    (∑ j ∈ range m, (r^j)^19) ≤ R * (r^m)^19 := by
  induction m with
  | zero => simpa using R_pos.le
  | succ m ih =>
    rw [sum_range_succ, pow_succ r m, mul_pow]
    refine (add_le_add_left ih _).trans ?_
    have hm : R+1 ≤ R * r^19 := by
      have hh : r ≤ r ^ 19 := le_self_pow₀ one_lt_r.le (by decide)
      exact (show R + 1 ≤ R * r by rw [R_mul]; linarith [one_lt_r]).trans
        (mul_le_mul_of_nonneg_left hh R_pos.le)
    convert mul_le_mul_of_nonneg_right hm (pow_nonneg (rj_pos m).le 19) using 1 <;> ring

private theorem falling (m n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∑ j ∈ range n, a / r^(m+j)) ≤ R * (a / r^m) := by
  have hr := r_pos
  have e (j : ℕ) :
      a / r^(m+j) = R * (a / r^(m+j)) - R * (a / r^(m+(j+1))) := by
    rw [← Nat.add_assoc, pow_succ r (m+j)]
    field_simp
    nlinarith [congrArg (fun t : ℝ => a * t) R_mul]
  rw [sum_congr rfl (fun j _ => e j), sum_range_sub', Nat.add_zero]
  exact sub_le_self _ (mul_nonneg R_pos.le (by positivity))

private theorem middle {H : ℕ} {m : ℕ} (hm : H ≤ 2^(m+1)) :
    Real.sqrt H / r^m ≤ 2 * (r^m)^19 := by
  have hh : (H:ℝ) ≤ 2^m * 2 := by exact_mod_cast (by simpa [pow_succ] using hm : H ≤ 2 ^ m * 2)
  rw [← r_scale] at hh
  rw [div_le_iff₀ (rj_pos m), Real.sqrt_le_iff]
  have h := rj_pos m
  exact ⟨by positivity, hh.trans (by
    rw [show (2 * (r ^ m) ^ 19 * r ^ m) ^ 2 = (r^m)^40 * 4 by ring]
    gcongr; norm_num)⟩

def budget (H : ℕ) (B : ℝ) (j : ℕ) : ℝ :=
  min ((r^j)^19) (Real.sqrt H / r^j) + B / r^j

theorem budget_nonneg (H : ℕ) {B : ℝ} (hB : 0 ≤ B) (j : ℕ) : 0 ≤ budget H B j := by
  have hr := r_pos
  unfold budget
  positivity

theorem sum_budget (n H : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (∑ j ∈ range n, budget H B j) ≤ R * (3 * (r^(Nat.log 2 H))^19 + B) := by
  let m := Nat.log 2 H
  have hm : H ≤ 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).le
  unfold budget
  rw [sum_add_distrib]
  have hmin :
      (∑ j ∈ range n, min ((r^j)^19) (Real.sqrt H / r^j)) ≤ R * (3 * (r^m)^19) := by
    have hs : range n ⊆ range (m+n) := range_mono (by omega)
    refine (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => ?_)).trans ?_
    · have hr := r_pos
      positivity
    rw [sum_range_add]
    refine (add_le_add (sum_le_sum (fun _ _ => min_le_left _ _))
      (sum_le_sum (fun _ _ => min_le_right _ _))).trans ?_
    have he := (falling m n (Real.sqrt H) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (middle hm) R_pos.le)
    linarith only [he, rising m]
  have hh : (∑ j ∈ range n, B / r^j) ≤ R * B := by simpa using falling 0 n B hB
  rw [mul_add]
  exact add_le_add hmin hh

theorem last_scale {H : ℕ} (hH : 0 < H) :
    (H:ℝ) * ((r^(Nat.log 2 H))^19)^2 ≤ (H:ℝ)^(39/20:ℝ) := by
  let m := Nat.log 2 H
  have hp := rj_pos m
  have hs : (r^m)^40 ≤ (H:ℝ) := by
    rw [r_scale]
    exact_mod_cast Nat.pow_log_le_self 2 hH.ne'
  have hpow : ((r^m)^19)^2 = ((r^m)^40)^(19/20:ℝ) := by
    rw [← Real.rpow_natCast_mul hp.le]
    norm_num
    rw [← pow_mul]
  rw [hpow, show (39/20:ℝ) = 1 + (19/20:ℝ) by norm_num,
    Real.rpow_add (by positivity : (0:ℝ)<H), Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hs (by norm_num))
    (by positivity)

end DWB
end

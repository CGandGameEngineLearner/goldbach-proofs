import Mathlib
namespace SC32
open Finset
open scoped Classical
noncomputable section

open Filter
lemma root_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (L : ℕ)
    (h : ∀ n : ℕ, 0 < n → a^n ≤ ((n:ℝ)+1)^L * b^n) : a ≤ b := by
  by_contra! hh
  have pa := hb.trans_lt hh
  have pb : 0 < b := by
    by_contra! hn
    have he := le_antisymm hn hb
    simpa [he,not_le.mpr pa] using h 1 (by decide)
  let r := a / b
  have hr : 1 < r := (one_lt_div pb).mpr hh
  have ht := tendsto_pow_const_div_const_pow_of_one_lt L hr
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (1:ℕ)).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/r by positivity)))).exists
  change (n:ℝ)^L / r^n < 1/r at he
  obtain _|j := n
  · omega
  have hj := h j (by omega)
  have eq : r^j ≤ ((j:ℝ)+1)^L := by
    dsimp [r]
    rw [div_pow]
    exact (div_le_iff₀ (by positivity)).mpr hj
  rw [Nat.cast_succ,pow_succ, div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at he
  exact (not_lt.mpr (mul_le_mul_of_nonneg_right eq (by positivity))) he

lemma choose_bound (n m k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (((n*m).choose (n*k) : ℕ) : ℝ) ≤
      (Real.exp 1 * ((m:ℝ) / k))^(n*k) := by
  refine (Nat.choose_le_pow_div (n*k) (n*m)).trans ?_
  have e : ((n*m : ℕ) : ℝ) = ((n*k : ℕ) : ℝ) * ((m:ℝ) / k) := by
    push_cast
    field_simp
  rw [e,mul_pow,mul_pow,mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  convert Real.pow_div_factorial_le_exp ((n*k : ℕ) : ℝ) (by positivity) (n*k) using 1
  rw [← Real.exp_nat_mul,mul_one]


end
end SC32

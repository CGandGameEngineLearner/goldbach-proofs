import Conjectures.Collatz.DriftArcCoverage.Base

/- The gain from layer size is 2^(-j/20). The exponential moment can be
   paid for by multiplying the j-th term by (41/40)^j. -/
noncomputable section
open Finset CollatzDriftPairs DWB MeasureTheory
namespace DAC

def q : ℝ := 41/40

theorem q_pos : 0 < q := by norm_num [q]

theorem ratio_small : q / r^2 < 1 := by
  have hr := r_pos
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < r^2)).mpr
  rw [one_mul]
  by_contra! h
  have ht := pow_le_pow_left₀ (sq_nonneg _) h 20
  rw [←pow_mul, show 2*20=40 by decide, r_pow] at ht
  norm_num [q] at ht

def C : ℝ := 1 / (1 - q / r^2)

theorem C_pos : 0 < C := one_div_pos.mpr (sub_pos.mpr ratio_small)

private theorem exp_base : Real.exp (1 / 50) ≤ q := by
  apply (Real.le_log_iff_exp_le q_pos).mp
  exact (show (1:ℝ) / 50 ≤ 1 - q⁻¹ by norm_num [q]).trans
    (Real.one_sub_inv_le_log_of_pos q_pos)

private theorem exp_step {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1) :
    Real.exp (v / 50) - 1 ≤ v := by
  have hp : 0 < 1+v := by positivity
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have hs : v / 50 ≤ 1 - (1+v)⁻¹ := by
    field_simp
    nlinarith
  linarith [(Real.le_log_iff_exp_le hp).mp (hs.trans hl)]

theorem exp_sum (f : ℕ → ℝ) (n : ℕ) (hf : ∀ j < n, 0 ≤ f j ∧ f j ≤ 1) :
    Real.exp ((∑ j ∈ range n, f j) / 50) - 1 ≤ ∑ j ∈ range n, q^j * f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk (j : ℕ) (h : j < n) := hf j (by omega)
    have h0 := ih hk
    have hs : ∑ j ∈ range n, f j ≤ (n:ℝ) := by
      simpa using sum_le_sum (s:=range n) (f:=f) (g:=fun _ => (1:ℝ))
        (fun j hj => (hk j (mem_range.mp hj)).2)
    have h1 : Real.exp ((∑ j ∈ range n, f j) / 50) ≤ q^n := by
      calc
        _ ≤ Real.exp ((n:ℝ)*(1/50)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (1/50))^n := Real.exp_nat_mul _ _
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp_base n
    obtain ⟨hn0,hn1⟩ := hf n n.lt_succ_self
    have h2 := mul_le_mul_of_nonneg_left (exp_step hn0 hn1)
      (Real.exp_pos ((∑ j ∈ range n, f j) / 50)).le
    rw [sum_range_succ, sum_range_succ, add_div, Real.exp_add]
    linarith only [h0,h2,mul_le_mul_of_nonneg_right h1 hn0]

def charge (n : ℕ) (f : ℕ → ℝ → ℝ) (a : ℝ) : ℝ :=
  ∑ j ∈ range n, q ^ j * f j a

theorem charge_int (n : ℕ) (f : ℕ → ℝ → ℝ)
    (hi : ∀ j, IntervalIntegrable (f j) volume 0 1) :
    IntervalIntegrable (charge n f) volume 0 1 := by
  have he : charge n f = ∑ j ∈ range n, (fun a => q^j * f j a) := by
    funext a
    exact (Finset.sum_apply a (range n) (fun j a => q^j * f j a)).symm
  rw [he]
  exact IntervalIntegrable.sum _ (fun j _ => (hi j).const_mul _)

theorem charge_bound (n : ℕ) (f : ℕ → ℝ → ℝ)
    (hi : ∀ j, IntervalIntegrable (f j) volume 0 1)
    {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ j < n, (∫ a in (0:ℝ)..1, f j a) ≤ A / (r^j)^2) :
    (∫ a in (0:ℝ)..1, charge n f a) ≤ A*C := by
  have hr := r_pos
  have hq := q_pos
  unfold charge
  rw [intervalIntegral.integral_finsetSum
    (f:=fun j a => q^j * f j a) (fun j _ => (hi j).const_mul _)]
  calc
    _ ≤ ∑ j ∈ range n, A * (q / r^2)^j := by
      refine sum_le_sum fun j hj => ?_
      rw [intervalIntegral.integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (hb j (mem_range.mp hj)) (by positivity)).trans ?_
      rw [div_pow, ←pow_mul r 2 j, Nat.mul_comm 2 j, pow_mul]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ ha
      apply (le_div_iff₀ (sub_pos.mpr ratio_small)).mpr
      rw [geom_sum_mul_neg]
      exact sub_le_self _ (by positivity)

theorem cutoff {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ m : ℕ, b * (r^m)^40 ≤ 1 ∧
      1 / (r^m)^2 ≤ r^2 * b^(1/20:ℝ) := by
  let m := Nat.log 2 ⌊1/b⌋₊
  have hn : 1 ≤ ⌊1/b⌋₊ := Nat.le_floor (by simpa using (one_le_div hb).mpr hb1)
  refine ⟨m,?_,?_⟩
  · rw [r_scale, mul_comm, ← le_div_iff₀ hb]
    apply le_trans _ (Nat.floor_le (by positivity : 0 ≤ 1/b))
    exact_mod_cast Nat.pow_log_le_self 2 (show ⌊1/b⌋₊ ≠ 0 by omega)
  · have hl : 1 / b < (2 : ℝ)^(m+1) := by
      have ht : ⌊1/b⌋₊ < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
      exact_mod_cast (Nat.floor_lt (by positivity : 0 ≤ 1/b)).mp ht
    have hr := r_pos
    apply le_of_pow_le_pow_left₀ (n:=20) (by decide) (by positivity)
    rw [div_pow, one_pow, mul_pow, ← pow_mul (r^m) 2 20, ←pow_mul r 2 20,
      show 2*20=40 by decide, r_pow, r_scale, ←Real.rpow_mul_natCast hb.le]
    norm_num
    rw [← one_div, div_le_iff₀ (by positivity)]
    rw [pow_succ, div_lt_iff₀ hb] at hl
    linarith

end DAC
end

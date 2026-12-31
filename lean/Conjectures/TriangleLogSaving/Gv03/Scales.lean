import Conjectures.TriangleLogSaving.Gv03.Defs

open Filter Real
namespace CellP

private theorem absorb (D : ℝ) (d : ℕ) :
    ∀ᶠ s : ℝ in atTop, D * s^d ≤ (2:ℝ)^⌈s⌉₊ := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [((isLittleO_pow_exp_pos_mul_atTop d hl).const_mul_left D).bound
    (show (0:ℝ) < 1 by norm_num)] with s hs
  simp only [Real.norm_eq_abs, abs_of_pos (exp_pos _), one_mul] at hs
  refine (le_abs_self _).trans (hs.trans ?_)
  rw [← exp_log (show (0:ℝ) < 2 by norm_num), ← exp_nat_mul, log_exp, mul_comm (log 2)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.le_ceil s) hl.le)

private theorem cost (s : ℝ) (hs : 16 ≤ s) :
    (⌈s⌉₊ : ℝ) * (s^2) ≤ s^4 ∧
    ((2 * ⌈s⌉₊ : ℕ) : ℝ) * (s^2) + (⌈s⌉₊ : ℝ) * log 2 ≤ s^4 / 2 := by
  have h0 : 0 ≤ s := by linarith
  have h1 : (⌈s⌉₊ : ℝ) ≤ 2*s := by linarith [Nat.ceil_lt_add_one h0]
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
  have h3 := mul_le_mul_of_nonneg_right hs (show 0 ≤ s^3 by positivity)
  have h4 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have h5 : s ≤ s^3 := by nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg s)]
  push_cast
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) ⌈s⌉₊)]

private theorem budget (n : ℕ) (hn : 0 < (n:ℝ)) (s : ℝ) (hs : 16 ≤ s)
    (ht : tau n = s^2) (hl : log n = s^4) :
    (boundP n)^⌈s⌉₊ ≤ n ∧
    Real.sqrt n * (boundP n:ℝ)^(2*⌈s⌉₊) * 2^⌈s⌉₊ ≤ n := by
  obtain ⟨h₁, h₂⟩ := cost s hs
  have hb (r : ℕ) : (boundP n:ℝ)^r ≤ exp ((r:ℝ)*s^2) := by
    rw [exp_nat_mul, ← ht]
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (exp_pos _).le) _
  constructor
  · have he := (hb ⌈s⌉₊).trans (exp_le_exp.mpr h₁)
    rw [← hl, exp_log hn] at he
    exact_mod_cast he
  · have ha : Real.sqrt n = exp (s^4/2) := by rw [← hl, Real.exp_half, exp_log hn]
    calc
      _ ≤ Real.sqrt n * exp (((2*⌈s⌉₊ : ℕ):ℝ)*s^2) * 2^⌈s⌉₊ := by
        gcongr
        exact hb _
      _ = exp (s^4/2 + ((2*⌈s⌉₊ : ℕ):ℝ)*s^2 + (⌈s⌉₊:ℝ)*log 2) := by
        rw [ha, exp_add, exp_add, exp_nat_mul (log 2), exp_log (by norm_num : (0:ℝ) < 2)]
      _ ≤ exp (log n) := exp_le_exp.mpr (by linarith)
      _ = _ := exp_log hn

private theorem total (n a b d q e : ℝ) (hn : 0 ≤ n) (hd : 0 < d) (hb : 0 ≤ b) (hq : 0 ≤ q)

    (h₁ : 4 * a * q ≤ d) (h₂ : 4 * b * q ≤ d) (h₃ : e * d ≤ n) :
    (2*n*a/d + 2*b*e)*q ≤ n := by
  apply le_of_mul_le_mul_right _ hd
  rw [add_mul, add_mul, mul_right_comm (2*n*a/d) q d, div_mul_cancel₀ _ hd.ne']
  linarith only [mul_le_mul_of_nonneg_left h₁ hn, mul_le_mul_of_nonneg_left h₂ hn, mul_le_mul_of_nonneg_left h₃ (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hb) hq),
    mul_le_mul_of_nonneg_right h₃ hd.le]

theorem scales (C : ℝ) (hc : 0 < C) (k : ℕ) : ∀ᶠ n : ℕ in atTop,
  ∃ K : ℕ, (boundP n)^K ≤ n ∧
    (2 * (n:ℝ) * (12 * tau n)^(4*k) / 2^K +
      2 * (C * tau n ^ 4 * Real.sqrt n) * (boundP n:ℝ)^(2*K)) *
       ((12 * tau n)^k) * (12 * tau n) * tau n ≤ n := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt (tau n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop (1:ℕ), ht.eventually (eventually_ge_atTop 16),
    ht.eventually (absorb (4 * 12^(4*k) * 12^k * 12) (2*(4*k)+2*k+4)),
    ht.eventually (absorb (4 * C * 12^k * 12) (2*k+12))] with n hn hs ha hb
  let s := Real.sqrt (tau n)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have htau : tau n = s^2 := (Real.sq_sqrt (by unfold tau; positivity)).symm
  have hl : log n = s^4 := by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    calc
      _ = (tau n)^2 := (Real.sq_sqrt (Real.log_nonneg hn1)).symm
      _ = _ := by rw [htau]; ring
  obtain ⟨h₁, h₂⟩ := budget n hn' s hs htau hl
  refine ⟨⌈s⌉₊, h₁, ?_⟩
  let q := (12 * tau n)^k * (12 * tau n) * tau n
  have ht0 : 0 ≤ tau n := by unfold tau; positivity
  have ha' : 4 * (12 * tau n)^(4*k) * q ≤ (2:ℝ)^⌈s⌉₊ := by
    refine le_trans (le_of_eq ?_) ha
    unfold q
    change _ = 4 * 12^(4*k) * 12^k * 12 * s^(2*(4*k)+2*k+4)
    rw [htau, mul_pow, mul_pow, pow_add, pow_add, pow_mul, pow_mul]
    ring
  have hb' : 4 * (C * tau n^4) * q ≤ (2:ℝ)^⌈s⌉₊ := by
    refine le_trans (le_of_eq ?_) hb
    unfold q
    change _ = 4 * C * 12^k * 12 * s^(2*k+12)
    rw [htau, mul_pow, pow_add, pow_mul]
    ring
  refine le_trans (le_of_eq ?_) (total _ _ _ _ _ _ hn'.le (by positivity)
    (mul_nonneg hc.le (by positivity)) (by unfold q; positivity) ha' hb' h₂)
  unfold q
  ring

end CellP

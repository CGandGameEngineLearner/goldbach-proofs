import Lib.Shimura.WeakNeron.TorsionDegree.CoordinateGrowth
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Degree of a map from the growth of coordinate functions -/

noncomputable section

namespace New.WeakNeron.TorsionDegree

theorem le_of_pow_le_poly_mul_pow (A B K a g : ℕ)
    (H : ∀ k, A ^ k ≤ K * B ^ k * (1 + k * a) ^ g) : A ≤ B := by
  rcases Nat.eq_zero_or_pos B with hB | hB
  · have := H 1
    simp [hB] at this
    omega
  by_contra hAB
  push Not at hAB
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hr : (1 : ℝ) < (A : ℝ) / B := by
    rw [one_lt_div hBr]; exact_mod_cast hAB
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt g hr).const_mul
    ((K : ℝ) * (1 + a) ^ g)
  rw [mul_zero] at ht
  have h1 : ∀ᶠ k : ℕ in Filter.atTop,
      (1 : ℝ) ≤ ((K : ℝ) * (1 + a) ^ g) * ((k : ℝ) ^ g / ((A : ℝ) / B) ^ k) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk' : A ^ k ≤ K * B ^ k * ((1 + a) * k) ^ g := by
      refine (H k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
      nlinarith
    have hk2 : (A : ℝ) ^ k ≤ K * (B : ℝ) ^ k * ((1 + a) * k) ^ g := by exact_mod_cast hk'
    have hA : (0 : ℝ) < A := by exact_mod_cast (hB.trans hAB)
    rw [div_pow, ← mul_div_assoc, div_div_eq_mul_div, one_le_div (by positivity)]
    refine hk2.trans (le_of_eq ?_)
    rw [mul_pow]; ring
  have := ge_of_tendsto ht h1
  linarith

/-- If `d` independent translates of the coordinate functions of degree `t`
fit in degree `q*t+a`, the exponential growth of iterated pullback bounds `d`
by `q^g`. Only the upper polynomial growth estimate is needed. -/
theorem degree_le_of_growth {h : ℕ → ℕ} {g C a d q : ℕ}
    (hq : 1 ≤ q) (h1 : 1 ≤ h 1) (upper : ∀ t, 1 ≤ t → h t ≤ C * t ^ g)
    (step : ∀ t, d * h t ≤ h (q * t + a)) : d ≤ q ^ g := by
  let t : ℕ → ℕ := Nat.rec 1 fun _ n ↦ q * n + a
  have t0 : t 0 = 1 := rfl
  have ts n : t (n+1) = q * t n + a := rfl
  have hpos n : 1 ≤ t n := by
    induction n with
    | zero => exact le_of_eq t0.symm
    | succ n ih => rw [ts]; exact (Nat.mul_pos hq ih).trans_le (Nat.le_add_right _ _)
  have lo n : d ^ n ≤ h (t n) := by
    induction n with
    | zero => simpa [t0] using h1
    | succ n ih =>
      rw [pow_succ',ts]
      exact (Nat.mul_le_mul_left d ih).trans (step _)
  have hi n : t n ≤ q ^ n * (1 + n * a) := by
    induction n with
    | zero => simp [t0]
    | succ n ih =>
      have hq' : 1 ≤ q ^ (n+1) := Nat.one_le_pow _ _ hq
      calc t (n + 1) = q * t n + a := ts n
        _ ≤ q * (q ^ n * (1 + n * a)) + q ^ (n+1) * a :=
          Nat.add_le_add (Nat.mul_le_mul_left q ih) (Nat.le_mul_of_pos_left _ hq')
        _ = q ^ (n+1) * (1 + (n+1) * a) := by ring
  apply le_of_pow_le_poly_mul_pow d (q ^ g) C a g
  intro n
  calc d ^ n ≤ h (t n) := lo n
    _ ≤ C * t n ^ g := upper _ (hpos n)
    _ ≤ C * (q ^ n * (1+n*a)) ^ g := by gcongr; exact hi _
    _ = C * (q ^ g) ^ n * (1+n*a) ^ g := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm n g]; ring

end New.WeakNeron.TorsionDegree

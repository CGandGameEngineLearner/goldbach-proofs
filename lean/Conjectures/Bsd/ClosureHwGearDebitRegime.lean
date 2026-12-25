import Mathlib
import Conjectures.Bsd.ClosureHwGearGainBracketUpper



theorem Conjectures.Bsd.ClosureHwGearDebitRegime : (∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r), 0 < r → G.g ≤ (r + G.m) * Real.exp (-(r / G.m)) ∧ G.g ≤ G.m ∧ (G.m ≤ r → G.g ≤ r) ∧ (r ≤ G.m → G.g ≤ 2 * G.m * Real.exp (-(r / G.m))) ∧ (G.v ≤ -(r / G.m) → G.g ≤ G.m * Real.exp (-(r / G.m))) ∧ 2 * r ≤ G.charge ∧ G.charge ≤ 15 * r ∧ (∀ ε : ℝ, 0 < ε → G.g ^ 2 / (1000000 * ε) ≤ G.m ^ 2 / (1000000 * ε)) ∧ (G.m ≤ r → ∀ ε : ℝ, 0 < ε → ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε) ≤ r ^ 2 / (1000000 * ε)) ∧ (r ≤ G.m → ∀ ε : ℝ, 0 < ε → ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε) ≤ (2 * G.m * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ∧ (G.m ≤ r → r ≤ 250000 → G.g ^ 2 / 500000 ≤ G.charge / 2)) := by
  intro r G hr
  obtain ⟨a,_,b,lo,hi,done⟩ := Conjectures.Bsd.ClosureHwGearGainBracketUpper.2 G hr
  have hm : 0 < G.m := lt_of_lt_of_le zero_lt_one G.hm
  have e : (r+G.m) * Real.exp (-(r/G.m)) ≤ G.m := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r/G.m)) hm.le
    rw [mul_add,mul_div_cancel₀ _ hm.ne',mul_one] at h
    exact h
  have f (h : r ≤ G.m) : (r+G.m) * Real.exp (-(r/G.m)) ≤ 2 * G.m * Real.exp (-(r/G.m)) :=
    mul_le_mul_of_nonneg_right (by linarith only [h]) (Real.exp_pos _).le
  have sq {x y : ℝ} (px : 0 < x) (h : x ≤ y) (ε : ℝ) (p : 0 < ε) :
      x^2 / (1000000*ε) ≤ y^2 / (1000000*ε) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ px.le h 2) (by positivity)
  refine ⟨b,b.trans e,fun h => (b.trans e).trans h,fun h => b.trans (f h),?_,lo,hi,
    sq G.hg (b.trans e),fun h => sq (by positivity) (e.trans h),
    fun h => sq (by positivity) (f h),?_⟩
  · intro v
    exact a.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [v])) hm.le)
  · intro h z
    apply done
    apply le_trans (pow_le_pow_left₀ (by positivity) (e.trans h) 2)
    nlinarith only [lo,hr,z]

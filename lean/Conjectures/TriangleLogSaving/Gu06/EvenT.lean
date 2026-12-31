import Conjectures.TriangleLogSaving.Gu06.Upper
import Conjectures.TriangleLogSaving.Gu06.Cost

open Filter Real
namespace RoughH

theorem eventual (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∃ t : ℝ, 1 ≤ t ∧ 100000000*C ≤ t ∧ t^24 = Real.log n ∧
    2*t^24 ≤ n ∧ (Real.log n)^((5:ℝ)/6) = t^20 ∧ Cap n t := by
  filter_upwards [clouds, (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop ((100000000*C)^24)), tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).bound
      (show (0:ℝ) < 1/2 by norm_num))] with n h hn hl
  change (100000000*C)^24 ≤ log n at hn
  have hp : 0 ≤ log n := le_trans (by positivity) hn
  let t := (log n)^((1:ℝ)/24)
  have powT (d : ℕ) : t^d = (log n)^((1:ℝ)/24*d) := by
    rw [Real.rpow_mul hp, Real.rpow_natCast]
  have ht : t^24 = log n := by rw [powT]; norm_num
  have hc : 100000000*C ≤ t := le_of_pow_le_pow_left₀ (n := 24) (by decide)
    (by unfold t; positivity) (ht.symm ▸ hn)
  have he : (log n)^((5:ℝ)/6) = t^20 := by rw [powT]; norm_num
  refine ⟨t, by linarith, hc, ht, ?_, he, ?_⟩
  · simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hp, Nat.abs_cast] at hl
    rw [ht]
    linarith
  · intro D hd hu ha
    have eq : t^(20*D.card-1) = (log n)^(((5:ℝ)/6)*D.card-1/24) := by
      rw [powT, Nat.cast_sub (by omega)]
      push_cast
      congr 1
      ring
    rw [eq, ← he]
    exact h D hd hu ha

end RoughH

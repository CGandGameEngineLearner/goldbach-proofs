import Mathlib
import Conjectures.Bsd.ClosureHwCelltestsRadial.Part1

theorem Conjectures.Bsd.ClosureHwRewardPolyBound : (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (P : Conjectures.Bsd.SeedTests.Window.Palette) (χ : Conjectures.Bsd.SeedTests.Window.Color) (q : Conjectures.Bsd.SeedTests.Window.PPIdx) (X x y i t : ℝ) (a : Conjectures.Bsd.SeedTests.Window.Two), q.1 ∈ S → 1 ≤ X → P.cap ≤ 4 * X^4 → |i| ≤ 1 → |P.reward X R χ q x y i t a| ≤ 10^12 * X^8 * Conjectures.Bsd.SeedTests.Window.width) := by
  classical
  open Conjectures.Bsd.SeedTests.Window MeasureTheory in
    intro S θ R P χ q X x y i t a hp hX hP hi
    have hx : 0 < X := by linarith
    have hue1 : |i * hue χ q| ≤ 1 := by
      rw [abs_mul, hue, abs_pow]
      split <;> simpa using hi
    have bound (s : Style) : |P.C s| ≤ 8 * X^4 := by
      rw [abs_of_pos (P.C_pos s)]
      linarith [P.C_le s]
    have hj := jitter_pos X
    have est (b : Two) (u v : ℝ) : |P.payoff X (i * hue χ q) b u v| ≤ 10^12 * X^8 := by
      have base : |P.b X b.1 * P.b X b.2| ≤ (bank X * 2) ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul (P.abs_b X _) (P.abs_b X _) (abs_nonneg _)
          (mul_nonneg (bank_nonneg X) (by norm_num))
      have cc := mul_le_mul (bound b.1) (bound b.2) (abs_nonneg _) (by positivity)
      have main : |i * hue χ q * (clip (P.C b.1) u * clip (P.C b.2) v)| ≤
          1 * (8 * X^4 * (8 * X^4)) := by
        rw [abs_mul]
        exact mul_le_mul hue1 ((clip_prod_le ..).trans cc) (abs_nonneg _) zero_le_one
      have err : |jitWeight X * (clip (P.C b.1 / jitter X) u *
          clip (P.C b.2 / jitter X) v)| ≤ 8 * X^4 * (8 * X^4) / 3 := by
        rw [abs_mul, abs_of_nonneg (jitWeight_nonneg X)]
        refine (mul_le_mul_of_nonneg_left (clip_prod_le ..) (jitWeight_nonneg X)).trans ?_
        rw [abs_div, abs_div, abs_of_pos hj, jitWeight]
        calc
          _ = |P.C b.1| * |P.C b.2| / 3 := by field_simp
          _ ≤ _ := div_le_div_of_nonneg_right cc (by norm_num)
      rw [Palette.payoff, abs_mul, abs_of_pos (P.ff_pos _)]
      refine (mul_le_mul (P.ff_le b)
        ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add base main))
          err)) (abs_nonneg _) (by norm_num)).trans ?_
      unfold bank
      linarith [show 0 ≤ X^8 by positivity]
    rw [Palette.reward, Tracks.strip, dite_eq_left hp]
    unfold stripe
    refine abs_int_bound (fun _ => 10^12 * X^8) (integrable_const _) (fun z => est _ _ _) ?_
    rw [integral_const, smul_eq_mul, Measure.real, Rail.strip_univ _ measurableSet_Ioc,
        Real.volume_Ioc, ENNReal.toReal_ofReal', mul_comm]
    refine mul_le_mul_of_nonneg_left (max_le ?_ width_pos.le) (by positivity)
    linarith [show min x (y - shift q) ≤ max x (y - shift q) from min_le_max]

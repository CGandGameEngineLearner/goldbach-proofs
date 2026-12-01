import Lib.General.NumberTheory.CarryWeight
import Mathlib

/-!
# The radius of the carry recursion as a series

For a prime `p` (here any integer `p ≥ 2`), a period `h ≥ 1` and a function `b` on residues
modulo `h`, the radius `New.CarryWeight.radius p h b i` is the unique periodic solution of the
recursion `p * r i = r (i + 1) + b (i + 1)`. This file identifies it with the convergent series
`∑ b (i + n + 1) * p⁻¹ ^ (n + 1)` (`hasSum_radius`).

When `b` takes only the values `0` and `1`, the complementary radius `1 / (p - 1) - r i` is the
sum of `p⁻¹ ^ n` over the set of `n ≥ 1` with `b (i + n) = 0`
(`one_div_sub_radius_eq_tsum_indicator`), and `rpow_neg_one_div_sub_radius` restates this for
the power of `p` with that exponent.
-/

open New.CarryWeight

namespace Tate.RadiusTsum

variable {p : ℕ}

/-- The series `∑ b (i + n + 1) * p⁻¹ ^ (n + 1)` converges, because only the finitely many
values of `b` on residues modulo `h` occur and the geometric series converges. -/
theorem summable_radius_series (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (i : ℕ) :
    Summable (fun n : ℕ ↦ ((b ((i + n + 1) % h) : ℚ) : ℝ) * ((p : ℝ)⁻¹) ^ (n + 1)) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp'
  have hgeo : Summable
      (fun n : ℕ ↦ (∑ j ∈ Finset.range h, |(b j : ℝ)|) * ((p : ℝ)⁻¹) ^ (n + 1)) :=
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq0 hq1)).mul_left _
  refine Summable.of_norm_bounded hgeo fun n ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq0 _)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
  exact Finset.single_le_sum (f := fun j ↦ |(b j : ℝ)|) (fun j _ ↦ abs_nonneg _)
    (Finset.mem_range.2 (Nat.mod_lt _ hh))

/-- The sum of the series `∑ b (i + n + 1) * p⁻¹ ^ (n + 1)`. -/
private noncomputable def series (p h : ℕ) (b : ℕ → ℚ) (i : ℕ) : ℝ :=
  ∑' n : ℕ, ((b ((i + n + 1) % h) : ℚ) : ℝ) * ((p : ℝ)⁻¹) ^ (n + 1)

/-- The series satisfies the carry recursion: `p * f i = b (i + 1) + f (i + 1)`. -/
private theorem mul_series (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (i : ℕ) :
    (p : ℝ) * series p h b i = (b ((i + 1) % h) : ℝ) + series p h b (i + 1) := by
  have hp0 : (p : ℝ) ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp
    positivity
  unfold series
  rw [(summable_radius_series hp hh b i).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  congr 1
  · rw [add_zero, zero_add, pow_one]
    field_simp
  · refine tsum_congr fun n ↦ ?_
    rw [show i + (n + 1) + 1 = i + 1 + n + 1 by ring, pow_succ ((p : ℝ)⁻¹) (n + 1)]
    field_simp

/-- The series only depends on `i` modulo `h`. -/
private theorem series_add_period (p h : ℕ) (b : ℕ → ℚ) (i : ℕ) :
    series p h b (i + h) = series p h b i := by
  unfold series
  refine tsum_congr fun n ↦ ?_
  rw [show i + h + n + 1 = i + n + 1 + h by ring, Nat.add_mod_right]

/-- The series equals the radius: their difference is multiplied by `p` under `i ↦ i + 1` and
is periodic of period `h`, hence vanishes. -/
private theorem series_eq_radius (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (i : ℕ) :
    series p h b i = ((radius p h b i : ℚ) : ℝ) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hstep : ∀ j, (p : ℝ) * (series p h b j - (radius p h b j : ℝ)) =
      series p h b (j + 1) - (radius p h b (j + 1) : ℝ) := by
    intro j
    have h1 := mul_series hp hh b j
    have h2 : (p : ℝ) * (radius p h b j : ℝ) =
        (radius p h b (j + 1) : ℝ) + (b ((j + 1) % h) : ℝ) := by
      have h3 := mul_radius hp hh b j
      rw [radius_mod] at h3
      exact_mod_cast h3
    linear_combination h1 - h2
  have hpow : ∀ k j, (p : ℝ) ^ k * (series p h b j - (radius p h b j : ℝ)) =
      series p h b (j + k) - (radius p h b (j + k) : ℝ) := by
    intro k
    induction k with
    | zero => intro j; rw [pow_zero, one_mul, add_zero]
    | succ k ih =>
      intro j
      rw [pow_succ, mul_assoc, hstep, ih, show j + 1 + k = j + (k + 1) by ring]
  have hper : (radius p h b (i + h) : ℚ) = radius p h b i := by
    rw [← radius_mod h b (i + h), Nat.add_mod_right, radius_mod]
  have hmain := hpow h i
  rw [series_add_period, hper] at hmain
  have hne : (p : ℝ) ^ h - 1 ≠ 0 := sub_ne_zero.2 (one_lt_pow₀ hp' hh.ne').ne'
  have hzero : ((p : ℝ) ^ h - 1) * (series p h b i - (radius p h b i : ℝ)) = 0 := by
    linear_combination hmain
  exact sub_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_left hne)

/-- **The radius as a series.** For `p ≥ 2`, `h ≥ 1` and any `b`, the radius of the carry
recursion is the sum of the series `∑ b (i + n + 1) * p⁻¹ ^ (n + 1)` over `n ≥ 0`. -/
theorem hasSum_radius (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (i : ℕ) :
    HasSum (fun n : ℕ ↦ ((b ((i + n + 1) % h) : ℚ) : ℝ) * ((p : ℝ)⁻¹) ^ (n + 1))
      ((radius p h b i : ℚ) : ℝ) := by
  rw [← series_eq_radius hp hh b i]
  exact (summable_radius_series hp hh b i).hasSum

/-- **The complementary radius as a sum over the exit set.** If `b` takes only the values `0`
and `1` on residues modulo `h`, then `1 / (p - 1)` minus the radius is the sum of `p⁻¹ ^ n`
over those `n ≥ 1` with `b (i + n) = 0`. -/
theorem one_div_sub_radius_eq_tsum_indicator (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ)
    (hb : ∀ k < h, b k = 0 ∨ b k = 1) (i : ℕ) :
    1 / ((p : ℝ) - 1) - ((radius p h b i : ℚ) : ℝ) =
      ∑' n : ℕ, Set.indicator {n : ℕ | 1 ≤ n ∧ b ((i + n) % h) = 0}
        (fun n ↦ ((p : ℝ)⁻¹) ^ n) n := by
  have hc : HasSum
      (fun n : ℕ ↦ ((1 - b ((i + n + 1) % h) : ℚ) : ℝ) * ((p : ℝ)⁻¹) ^ (n + 1))
      ((radius p h (fun k ↦ 1 - b k) i : ℚ) : ℝ) :=
    hasSum_radius hp hh (fun k ↦ 1 - b k) i
  have hrad : ((radius p h (fun k ↦ 1 - b k) i : ℚ) : ℝ) =
      1 / ((p : ℝ) - 1) - (radius p h b i : ℝ) := by
    have h1 := radius_add_radius_compl hp hh b i
    have h2 : ((radius p h b i + radius p h (fun k ↦ 1 - b k) i : ℚ) : ℝ) =
        ((1 / ((p : ℚ) - 1) : ℚ) : ℝ) := by rw [h1]
    push_cast at h2
    linarith
  rw [hrad] at hc
  have hpt : ∀ n : ℕ, Set.indicator {n : ℕ | 1 ≤ n ∧ b ((i + n) % h) = 0}
      (fun n ↦ ((p : ℝ)⁻¹) ^ n) (n + 1) =
      ((1 - b ((i + n + 1) % h) : ℚ) : ℝ) * ((p : ℝ)⁻¹) ^ (n + 1) := by
    intro n
    rcases hb _ (Nat.mod_lt (i + n + 1) hh) with h0 | h1
    · rw [Set.indicator_of_mem (show n + 1 ∈ {n : ℕ | 1 ≤ n ∧ b ((i + n) % h) = 0} from
        ⟨Nat.le_add_left 1 n, h0⟩), h0]
      simp
    · rw [Set.indicator_of_notMem (show n + 1 ∉ {n : ℕ | 1 ≤ n ∧ b ((i + n) % h) = 0} from
        fun hm ↦ one_ne_zero (h1.symm.trans hm.2)), h1]
      simp
  have hc' : HasSum (fun n : ℕ ↦ Set.indicator {n : ℕ | 1 ≤ n ∧ b ((i + n) % h) = 0}
      (fun n ↦ ((p : ℝ)⁻¹) ^ n) (n + 1)) (1 / ((p : ℝ) - 1) - (radius p h b i : ℝ)) := by
    simp only [hpt]
    exact hc
  have hsum := (hasSum_nat_add_iff 1).1 hc'
  rw [hsum.tsum_eq]
  simp

/-- **The norm shape of the complementary radius.** Under the hypothesis of
`one_div_sub_radius_eq_tsum_indicator`, the power of `p` with exponent minus the complementary
radius is the power of `p` with exponent minus the sum of `p⁻¹ ^ n` over the exit set. -/
theorem rpow_neg_one_div_sub_radius (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ)
    (hb : ∀ k < h, b k = 0 ∨ b k = 1) (i : ℕ) :
    (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - ((radius p h b i : ℚ) : ℝ))) =
      (p : ℝ) ^ (-(∑' n : ℕ, Set.indicator {n : ℕ | 1 ≤ n ∧ b ((i + n) % h) = 0}
        (fun n ↦ ((p : ℝ)⁻¹) ^ n) n)) := by
  rw [one_div_sub_radius_eq_tsum_indicator hp hh b hb i]

end Tate.RadiusTsum

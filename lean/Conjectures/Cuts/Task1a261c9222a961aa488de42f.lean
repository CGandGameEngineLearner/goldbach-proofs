import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Main

/-!
# The starting-segment exceptional count at the exponent `4 / 7 + e`

The assigned statement is the route target `L-goldbach-exception-four-sevenths-unconditional` on the
starting segment `[4, X / 2]`.  The verified module `Conjectures.Goldbach.GrhGoldbachExceptionDensity`
turns the zero-line statement for the Dirichlet `L`-functions into the bound `E(X) <= C * X ^ (1 / 2 + e)`
for the number of even integers `4 <= n <= X` with no two-prime representation.  The completed GRH
module of this repository (`Main`) supplies that zero-line statement as `LFunction_eq_zero_re`, so the
exponent `1 / 2 + e` is available, and `1 / 2 <= 4 / 7` turns it into the assigned exponent by
monotonicity of `x ^ y` in `y` for `x >= 1`.

The counted finset of the statement is the exceptional set on `[4, X / 2]`: `x8` ranges over
`Finset.range (x7 + 1)`, so `x8 <= x7` and `x7 - x8` is the honest difference, and the filter predicate
of `GrhGoldbachExceptionDensity` (a zero cardinality of the prime-pair finset) is the negation of the
existence statement used here.

Adapted from the closing step drafted by worker w125 (attempt 22 of this lease), which was checked
there with the GRH theorem replaced by a local stub of the same statement.
-/

namespace Conjectures.Cuts.Task1a261c9222a961aa488de42f_aux

/-- The assigned statement from the zero-line hypothesis for the Dirichlet `L`-functions. -/
theorem task_of_grh
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 →
      ↑{x7 ∈ Finset.Icc (4 : ℕ) (x5 / (2 : ℕ)) | (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1) := by
  intro x1 hx1
  obtain ⟨C, X₀, hC, hE⟩ := Conjectures.Goldbach.GrhGoldbachExceptionDensity hGRH x1 hx1
  refine ⟨C, max 1 X₀, hC, ?_⟩
  intro x5 hx5
  have h1x : 1 ≤ x5 := le_trans (le_max_left 1 X₀) hx5
  have hX₀ : X₀ ≤ x5 := le_trans (le_max_right 1 X₀) hx5
  have hE5 : (((Finset.range (x5 + 1)).filter (fun n =>
      4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
        Nat.Prime p ∧ Nat.Prime (n - p))).card = 0)).card : ℝ) ≤ C * (x5 : ℝ) ^ ((1 / 2 : ℝ) + x1) :=
    hE x5 hX₀
  have hsub : {x7 ∈ Finset.Icc (4 : ℕ) (x5 / (2 : ℕ)) | (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)} ⊆
      (Finset.range (x5 + 1)).filter (fun n =>
        4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
          Nat.Prime p ∧ Nat.Prime (n - p))).card = 0) := by
    intro n hn
    obtain ⟨hnIcc, h4, hev, hno⟩ := Finset.mem_filter.mp hn
    obtain ⟨_, hle⟩ := Finset.mem_Icc.mp hnIcc
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h4, ?_, ?_⟩
    · rw [← Nat.dvd_iff_mod_eq_zero, ← even_iff_two_dvd]
      exact hev
    · have hemp : (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hpp
        exact hno ⟨p, hp, hpp.1, hpp.2⟩
      rw [hemp, Finset.card_empty]
  have hcard : (↑{x7 ∈ Finset.Icc (4 : ℕ) (x5 / (2 : ℕ)) | (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card : ℝ) ≤
      (((Finset.range (x5 + 1)).filter (fun n =>
        4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
          Nat.Prime p ∧ Nat.Prime (n - p))).card = 0)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hrpow : (x5 : ℝ) ^ ((1 / 2 : ℝ) + x1) ≤ (x5 : ℝ) ^ ((4 / 7 : ℝ) + x1) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1x) (by norm_num)
  calc (↑{x7 ∈ Finset.Icc (4 : ℕ) (x5 / (2 : ℕ)) | (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card : ℝ)
    _ ≤ (((Finset.range (x5 + 1)).filter (fun n =>
        4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
          Nat.Prime p ∧ Nat.Prime (n - p))).card = 0)).card : ℝ) := hcard
    _ ≤ C * (x5 : ℝ) ^ ((1 / 2 : ℝ) + x1) := hE5
    _ ≤ C * (x5 : ℝ) ^ ((4 / 7 : ℝ) + x1) := mul_le_mul_of_nonneg_left hrpow hC.le

end Conjectures.Cuts.Task1a261c9222a961aa488de42f_aux

/-- The assigned statement. -/
theorem Conjectures.Cuts.Task1a261c9222a961aa488de42f :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 →
      ↑{x7 ∈ Finset.Icc (4 : ℕ) (x5 / (2 : ℕ)) | (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1) :=
  Conjectures.Cuts.Task1a261c9222a961aa488de42f_aux.task_of_grh (fun N _ χ s => LFunction_eq_zero_re N χ s)

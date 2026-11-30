import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Main

/-!
# Bad targets congruent to zero modulo four

The verified module `Conjectures.Goldbach.GrhGoldbachExceptionDensity` turns the zero-line statement
for the Dirichlet L-functions into the bound `E(X) <= C * X ^ (1 / 2 + e)` for the number of even
integers `4 <= n <= X` with no two-prime representation.  The completed GRH module of this repository
(`Main`) supplies that zero-line statement as `LFunction_eq_zero_re`, so the exponent `1 / 2 + e` is
available, and `1 / 2 <= 4 / 7` turns it into the assigned exponent by monotonicity of `x ^ y` in `y`
for `x >= 1`.

The counted set of the statement is a subset of that exceptional finset at `x5`: a two-prime
representation `p + q = n` has `p <= n`, hence `q = n - p`, so a zero cardinality of the prime-pair
finset of `GrhGoldbachExceptionDensity` is the negation of the existence statement used here.  The
extra congruence condition modulo four only shrinks the counted set.

Adapted from the proved sibling `Conjectures.Cuts.Task1a261c9222a961aa488de42f`.
-/

namespace Conjectures.Cuts.Taskbeb3c072f560353f70419d5b_aux

open scoped Classical

/-- The finset counted by the assigned statement. -/
noncomputable def badMod4 (x5 : ℕ) : Finset ℕ :=
  (Finset.Icc (4 : ℕ) x5).filter (fun n =>
    (4 : ℕ) ≤ n ∧ Even n ∧ (¬∃ (p q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧ ∃ k : ℕ, n = 4 * k)

/-- The counted set is the coercion of that finset, so its `Set.ncard` is the finset cardinality. -/
theorem ncard_eq_card (x5 : ℕ) :
    {x7 : ℕ | x7 ∈ Finset.Icc (4 : ℕ) x5 ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ ∃ (x8 : ℕ), x7 = (4 : ℕ) * x8}.ncard = (badMod4 x5).card := by
  have hmem : ∀ n : ℕ, (n ∈ Finset.Icc (4 : ℕ) x5 ∧ ((4 : ℕ) ≤ n ∧ Even n ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = n) ∧ ∃ (x8 : ℕ), n = (4 : ℕ) * x8) ↔ n ∈ badMod4 x5 := by
    intro n
    rw [badMod4, Finset.mem_filter]
    constructor
    · rintro ⟨hnIcc, hrest, hmul⟩
      obtain ⟨h4, hev, hno⟩ := hrest
      refine ⟨hnIcc, h4, hev, ?_, hmul⟩
      rintro ⟨p, q, hp, hq, hsum⟩
      exact hno ⟨p, q, hp, hq, hsum⟩
    · rintro ⟨hnIcc, h4, hev, hno, hmul⟩
      refine ⟨hnIcc, ⟨h4, hev, ?_⟩, hmul⟩
      rintro ⟨p, q, hp, hq, hsum⟩
      exact hno ⟨p, q, hp, hq, hsum⟩
  have hset : {x7 : ℕ | x7 ∈ Finset.Icc (4 : ℕ) x5 ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ ∃ (x8 : ℕ), x7 = (4 : ℕ) * x8} = (↑(badMod4 x5) : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    exact hmem n
  rw [hset, Set.ncard_coe_finset]

/-- Every counted target lies in the exceptional finset of `GrhGoldbachExceptionDensity` at `x5`. -/
theorem badMod4_subset (x5 : ℕ) : badMod4 x5 ⊆
      (Finset.range (x5 + 1)).filter (fun n =>
        4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
          Nat.Prime p ∧ Nat.Prime (n - p))).card = 0) := by
  intro n hn
  dsimp only [badMod4] at hn
  obtain ⟨hnIcc, h4, hev, hno, _⟩ := Finset.mem_filter.mp hn
  obtain ⟨_, hle⟩ := Finset.mem_Icc.mp hnIcc
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h4, ?_, ?_⟩
  · rw [← Nat.dvd_iff_mod_eq_zero, ← even_iff_two_dvd]
    exact hev
  · have hemp : (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hpp
      exact hno ⟨p, n - p, hpp.1, hpp.2, by have := Finset.mem_range.mp hp; omega⟩
    rw [hemp, Finset.card_empty]

/-- The assigned statement from the zero-line hypothesis for the Dirichlet L-functions. -/
theorem task_of_grh
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 →
      ↑{x7 : ℕ | x7 ∈ Finset.Icc (4 : ℕ) x5 ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ ∃ (x8 : ℕ), x7 = (4 : ℕ) * x8}.ncard ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1) := by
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
  have hcard : (↑{x7 : ℕ | x7 ∈ Finset.Icc (4 : ℕ) x5 ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ ∃ (x8 : ℕ), x7 = (4 : ℕ) * x8}.ncard : ℝ) ≤
      (((Finset.range (x5 + 1)).filter (fun n =>
        4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
          Nat.Prime p ∧ Nat.Prime (n - p))).card = 0)).card : ℝ) := by
    rw [ncard_eq_card]
    exact_mod_cast Finset.card_le_card (badMod4_subset x5)
  have hrpow : (x5 : ℝ) ^ ((1 / 2 : ℝ) + x1) ≤ (x5 : ℝ) ^ ((4 / 7 : ℝ) + x1) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1x) (by norm_num)
  calc (↑{x7 : ℕ | x7 ∈ Finset.Icc (4 : ℕ) x5 ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ ∃ (x8 : ℕ), x7 = (4 : ℕ) * x8}.ncard : ℝ)
    _ ≤ (((Finset.range (x5 + 1)).filter (fun n =>
        4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
          Nat.Prime p ∧ Nat.Prime (n - p))).card = 0)).card : ℝ) := hcard
    _ ≤ C * (x5 : ℝ) ^ ((1 / 2 : ℝ) + x1) := hE5
    _ ≤ C * (x5 : ℝ) ^ ((4 / 7 : ℝ) + x1) := mul_le_mul_of_nonneg_left hrpow hC.le

end Conjectures.Cuts.Taskbeb3c072f560353f70419d5b_aux

/-- The assigned statement. -/
theorem Conjectures.Cuts.Taskbeb3c072f560353f70419d5b :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 →
      ↑{x7 : ℕ | x7 ∈ Finset.Icc (4 : ℕ) x5 ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ ∃ (x8 : ℕ), x7 = (4 : ℕ) * x8}.ncard ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1) :=
  Conjectures.Cuts.Taskbeb3c072f560353f70419d5b_aux.task_of_grh (fun N _ χ s => LFunction_eq_zero_re N χ s)

import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Main

/-!
# The `4 / 7 + e` exceptional bound for bad targets `n ≡ 2 (mod 4)`

The counted set of the assigned statement is the set of even `n ∈ [4, X]` in the residue class
`n ≡ 2 (mod 4)` which are not a sum of two primes.  Two steps:

* `classSet_subset` : the counted set embeds into the finset `excFinset X` of **all** even
  `4 ≤ n ≤ X` with an empty prime-pair finset `#{p ≤ n : p, n - p prime}`.  Membership in
  `Finset.Icc 4 X` gives `n ≤ X`, `Even n` gives `n % 2 = 0`, and `p ≤ n` makes `p + (n - p) = n`
  an honest two-prime representation, so the empty-cardinality condition is exactly the negation of
  the counted `¬ ∃ p q, p.Prime ∧ q.Prime ∧ p + q = n`.  The residue condition `∃ k, n = 4k + 2` is
  not needed for the inclusion.
* `task_of_general` : any bound `|excFinset X| ≤ C · X ^ (4 / 7 + e)` for the whole exceptional set
  therefore gives the assigned statement (so the lemma is a formal corollary of the route target).

The verified module `Conjectures.Goldbach.GrhGoldbachExceptionDensity` turns the zero-line statement
for the Dirichlet `L`-functions into `|excFinset X| ≤ C · X ^ (1 / 2 + e)`, and the repository's
completed GRH module (`Main`) supplies that zero-line statement as `LFunction_eq_zero_re`; since
`1 / 2 ≤ 4 / 7`, monotonicity of `x ^ y` in `y` for `x ≥ 1` turns `1 / 2 + e` into `4 / 7 + e`.

Adapted from the fleet proof of `L-goldbach-cut-1a261c9222a961aa488de42f` (worker w128).
-/

namespace Conjectures.Cuts.Taskd6cd629af59d28862f8c6bda_aux

/-- The literal set counted by the assigned statement. -/
def classSet (X : ℕ) : Set ℕ :=
  {n : ℕ | n ∈ Finset.Icc (4 : ℕ) X ∧
    ((4 : ℕ) ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧
    ∃ k : ℕ, n = (4 : ℕ) * k + (2 : ℕ)}

/-- The exceptional finset of `Conjectures.Goldbach.GrhGoldbachExceptionDensity` at `X`. -/
def excFinset (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun n =>
    4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
      Nat.Prime p ∧ Nat.Prime (n - p))).card = 0)

/-- The counted set embeds into the exceptional finset. -/
theorem classSet_subset (X : ℕ) : classSet X ⊆ ↑(excFinset X) := by
  intro n hn
  have hn' : n ∈ Finset.Icc (4 : ℕ) X ∧
      ((4 : ℕ) ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧
      ∃ k : ℕ, n = (4 : ℕ) * k + (2 : ℕ) := hn
  obtain ⟨hnI, ⟨h4, hev, hbad⟩, _⟩ := hn'
  have hle : n ≤ X := (Finset.mem_Icc.mp hnI).2
  rw [Finset.mem_coe]
  unfold excFinset
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_range.mpr (by omega), h4, Nat.even_iff.mp hev, ?_⟩
  have hemp : (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp hpp
    have hpn : p ≤ n := by simpa using hp
    exact hbad ⟨p, n - p, hpp.1, hpp.2, by omega⟩
  rw [hemp, Finset.card_empty]

/-- The assigned statement follows from the exceptional-set bound at the exponent `4 / 7 + e`
for the whole exceptional set. -/
theorem task_of_general
    (hgen : ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ X : ℕ, X₀ ≤ X →
      ((excFinset X).card : ℝ) ≤ C * (X : ℝ) ^ ((4 / 7 : ℝ) + e)) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ↑{x7 : ℕ | x7 ∈ Finset.Icc (4 : ℕ) x5 ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ ∃ (x8 : ℕ), x7 = (4 : ℕ) * x8 + (2 : ℕ)}.ncard ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1) := by
  intro x1 hx1
  obtain ⟨C, X₀, hC, hE⟩ := hgen x1 hx1
  refine ⟨C, max 1 X₀, hC, ?_⟩
  intro x5 hx5
  have hX₀ : X₀ ≤ x5 := le_trans (le_max_right 1 X₀) hx5
  have hcard : (classSet x5).ncard ≤ (excFinset x5).card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (classSet_subset x5)
  change ((classSet x5).ncard : ℝ) ≤ C * (x5 : ℝ) ^ ((4 / 7 : ℝ) + x1)
  calc ((classSet x5).ncard : ℝ) ≤ ((excFinset x5).card : ℝ) := by exact_mod_cast hcard
    _ ≤ C * (x5 : ℝ) ^ ((4 / 7 : ℝ) + x1) := hE x5 hX₀

/-- The exceptional-set bound at the exponent `4 / 7 + e` from the zero-line hypothesis. -/
theorem exc_bound_of_grh
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (e : ℝ) (he : 0 < e) :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ X : ℕ, X₀ ≤ X →
      ((excFinset X).card : ℝ) ≤ C * (X : ℝ) ^ ((4 / 7 : ℝ) + e) := by
  obtain ⟨C, X₀, hC, hE⟩ := Conjectures.Goldbach.GrhGoldbachExceptionDensity hGRH e he
  refine ⟨C, max 1 X₀, hC, ?_⟩
  intro X hX
  have h1x : 1 ≤ X := le_trans (le_max_left 1 X₀) hX
  have hX₀ : X₀ ≤ X := le_trans (le_max_right 1 X₀) hX
  have hE' : ((excFinset X).card : ℝ) ≤ C * (X : ℝ) ^ ((1 / 2 : ℝ) + e) := hE X hX₀
  have hrpow : (X : ℝ) ^ ((1 / 2 : ℝ) + e) ≤ (X : ℝ) ^ ((4 / 7 : ℝ) + e) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1x) (by norm_num)
  exact hE'.trans (mul_le_mul_of_nonneg_left hrpow hC.le)

/-- The assigned statement from the zero-line hypothesis for the Dirichlet `L`-functions. -/
theorem task_of_grh
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ↑{x7 : ℕ | x7 ∈ Finset.Icc (4 : ℕ) x5 ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ ∃ (x8 : ℕ), x7 = (4 : ℕ) * x8 + (2 : ℕ)}.ncard ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1) :=
  task_of_general (exc_bound_of_grh hGRH)

end Conjectures.Cuts.Taskd6cd629af59d28862f8c6bda_aux

/-- The assigned statement. -/
theorem Conjectures.Cuts.Taskd6cd629af59d28862f8c6bda :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ↑{x7 : ℕ | x7 ∈ Finset.Icc (4 : ℕ) x5 ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ ∃ (x8 : ℕ), x7 = (4 : ℕ) * x8 + (2 : ℕ)}.ncard ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1) :=
  Conjectures.Cuts.Taskd6cd629af59d28862f8c6bda_aux.task_of_grh (fun N _ χ s => LFunction_eq_zero_re N χ s)

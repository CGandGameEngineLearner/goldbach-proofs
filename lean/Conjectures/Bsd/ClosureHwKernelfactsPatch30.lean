import Mathlib
import Conjectures.Bsd.ClosureHwPatchChebyshevUniform

/- Alignment of the uniform patch constant `C = 30` with the
`KernelFacts` input: the patch sum is at most `30 exp (d/2)` for
every real `d` (the patch is empty below `-1`), so the
`patch_mass` field of `KernelFacts` holds unconditionally for
every `S`, and `KernelFacts S` is equivalent to its remaining
two fields `poly_Z` and `lap_Z`.  The scalar kernel with a
bounded coefficient function is then at most
`3 B exp (d/2)`.  Uniform Budgets itself is not proved: the
polynomial and Laplace inputs on `Z` remain. -/

noncomputable section

open MeasureTheory Real Filter
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwKernelfactsPatch30Aux

lemma patch_empty_of_lt {S : Set Nat.Primes} {d : ℝ}
    (hd : d < -1) : patch S d = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  have hmem : q.1 ∈ S ∧ |d - shift q| ≤ 1 := by
    have h := hq
    unfold patch at h
    rw [Set.Finite.mem_toFinset] at h
    exact h
  have hshift : (1 : ℝ) / 2 ≤ shift q :=
    (half_le_logp q.1).trans (logp_le_shift q)
  have habs := abs_le.mp hmem.2
  linarith only [hd, hshift, habs.1]

lemma patch_sum_le (S : Set Nat.Primes) (d : ℝ) :
    (∑ q ∈ patch S d, weight q) ≤ 30 * Real.exp (d / 2) := by
  by_cases hd : -1 ≤ d
  · exact (Conjectures.Bsd.ClosureHwPatchChebyshevUniform.2.2.2.1
      S d hd)
  · push_neg at hd
    rw [patch_empty_of_lt hd]
    simp only [Finset.sum_empty]
    have h := Real.exp_pos (d / 2)
    positivity

lemma tent_le_tenth (x : ℝ) : tent x ≤ 1 / 10 := by
  unfold tent width
  exact max_le (by linarith only [abs_nonneg x]) (by norm_num)

lemma tent_nonneg_aux (x : ℝ) : 0 ≤ tent x := by
  unfold tent
  exact le_max_right _ _

end ClosureHwKernelfactsPatch30Aux

open ClosureHwKernelfactsPatch30Aux in
theorem Conjectures.Bsd.ClosureHwKernelfactsPatch30 :
    (∀ (S : Set Nat.Primes) (d : ℝ), (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) ≤ 30 * Real.exp (d / 2)) ∧ (∀ (S : Set Nat.Primes), ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) ≤ C * Real.exp (d / 2)) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S ↔ Conjectures.Bsd.SeedTests.Window.polyBound (Conjectures.Bsd.SeedTests.Window.Z S) ∧ (∃ C : ℝ, 0 < C ∧ Filter.Eventually (fun σ : ℝ => |Conjectures.Bsd.SeedTests.Window.lap (Conjectures.Bsd.SeedTests.Window.Z S) σ| ≤ C) (nhdsWithin 0 (Set.Ioi 0)))) ∧ (∀ (S : Set Nat.Primes) (f : Conjectures.Bsd.SeedTests.Window.PPIdx → ℝ) (B d : ℝ), 0 ≤ B → (∀ q, |f q| ≤ B) → |Conjectures.Bsd.SeedTests.Window.kernel S f d| ≤ 3 * B * Real.exp (d / 2)) ∧ (∀ (S : Set Nat.Primes) (d : ℝ), Conjectures.Bsd.SeedTests.Window.mass S d ≤ 30 * Real.exp (d / 2)) := by
  refine ⟨patch_sum_le, ?_, ?_, ?_, ?_⟩
  · intro S
    exact ⟨30, by norm_num, patch_sum_le S⟩
  · intro S
    constructor
    · intro h
      exact ⟨h.poly_Z, h.lap_Z⟩
    · rintro ⟨hpoly, hlap⟩
      exact ⟨⟨30, by norm_num, patch_sum_le S⟩, hpoly, hlap⟩
  · intro S f B d hB hf
    have hterm : ∀ q ∈ patch S d,
        |weight q * tent (d - shift q) * f q| ≤
          (B / 10) * weight q := by
      intro q _
      have hw := (weight_pos q).le
      have ht := tent_nonneg_aux (d - shift q)
      have ht10 := tent_le_tenth (d - shift q)
      calc |weight q * tent (d - shift q) * f q|
          = weight q * tent (d - shift q) * |f q| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hw,
              abs_of_nonneg ht]
        _ ≤ weight q * (1 / 10) * B := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left ht10 hw)
              (hf q) (abs_nonneg _)
              (mul_nonneg hw (by norm_num))
        _ = (B / 10) * weight q := by ring
    calc |kernel S f d|
        ≤ ∑ q ∈ patch S d, |weight q * tent (d - shift q) * f q| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ patch S d, (B / 10) * weight q :=
          Finset.sum_le_sum hterm
      _ = (B / 10) * ∑ q ∈ patch S d, weight q := by
          rw [Finset.mul_sum]
      _ ≤ (B / 10) * (30 * Real.exp (d / 2)) :=
          mul_le_mul_of_nonneg_left (patch_sum_le S d)
            (by linarith only [hB])
      _ = 3 * B * Real.exp (d / 2) := by ring
  · intro S d
    exact patch_sum_le S d

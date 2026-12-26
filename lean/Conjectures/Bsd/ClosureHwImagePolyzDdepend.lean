import Mathlib
import Conjectures.Bsd.ClosureHwPatchCountInterface
import Conjectures.Bsd.ClosureHwPolyFiniteKernel
import Conjectures.Bsd.ClosureHwKernelPatchCount

/- Joining the image count with the d-dependence
of poly_Z.  Under KernelFacts the image count is
sandwiched between exp (d - 1 / 2) / (80 (d + 1))
and (C / log 2) exp (d + 1 / 2), the kernel is
sandwiched between half and twice the tentMoment
main term, and the normalized kernel error is at
most A (1 + d) ^ n / exp (d / 2) from poly_Z.
polyBound alone already forces the exponential
image lower bound.  poly_Z itself remains a
genuine input and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real Filter
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwImagePolyzDdependAux

lemma image_lower_of_poly {S : Set Nat.Primes}
    (hpoly : polyBound (Z S)) :
    ∃ D : ℝ, 2 ≤ D ∧ ∀ d : ℝ, D ≤ d →
      Real.exp (d - 1 / 2) / (80 * (d + 1)) ≤
        (((patch S d).image Prod.fst).card : ℝ) ∧
      (tentMoment / 2) * Real.exp (d / 2) ≤
        kernel S (fun _ => 1) d ∧
      kernel S (fun _ => 1) d ≤
        2 * tentMoment * Real.exp (d / 2) := by
  obtain ⟨D, hD⟩ :=
    Conjectures.Bsd.ClosureHwPolyFiniteKernel.2.1 S hpoly
  obtain ⟨D2, hD2⟩ :=
    Conjectures.Bsd.ClosureHwKernelPatchCount.2.1 S hpoly
  refine ⟨max (max D D2) 2, le_max_right _ 2, fun d hd => ?_⟩
  have hdD : D ≤ d :=
    le_trans (le_trans (le_max_left D D2) (le_max_left _ 2)) hd
  have hdD2 : D2 ≤ d :=
    le_trans (le_trans (le_max_right D D2) (le_max_left _ 2)) hd
  have hd2 : (2 : ℝ) ≤ d := le_trans (le_max_right _ 2) hd
  obtain ⟨hk_lo, hk_hi⟩ := hD d hdD
  have hpatch_exp := (hD2 d hdD2).2.2.1
  have hcard2 : ((patch S d).card : ℝ) ≤
      2 * (((patch S d).image Prod.fst).card : ℝ) :=
    (Conjectures.Bsd.ClosureHwPatchCountInterface.1 S d hd2).2.1
  have himage_lower : Real.exp (d - 1 / 2) /
        (80 * (d + 1)) ≤
      (((patch S d).image Prod.fst).card : ℝ) := by
    have hd1 : (0 : ℝ) < 80 * (d + 1) := by
      linarith only [hd2]
    rw [div_le_iff₀ hd1]
    have hmul := mul_le_mul_of_nonneg_left hcard2
      (by linarith only [hd2] : (0 : ℝ) ≤ d + 1)
    nlinarith only [hpatch_exp, hmul, hd2]
  exact ⟨himage_lower, hk_lo, hk_hi⟩

end ClosureHwImagePolyzDdependAux

open ClosureHwImagePolyzDdependAux in
theorem Conjectures.Bsd.ClosureHwImagePolyzDdepend :
    ((∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C D A : ℝ, ∃ n : ℕ, 0 < C ∧ 2 ≤ D ∧ 0 < A ∧ (∀ d : ℝ, 0 ≤ d → |Conjectures.Bsd.SeedTests.Window.Z S d| ≤ A * (1 + d) ^ n) ∧ ∀ d : ℝ, D ≤ d → Real.exp (d - 1 / 2) / (80 * (d + 1)) ≤ (((Conjectures.Bsd.SeedTests.Window.patch S d).image Prod.fst).card : ℝ) ∧ (((Conjectures.Bsd.SeedTests.Window.patch S d).image Prod.fst).card : ℝ) ≤ (C / Real.log 2) * Real.exp (d + 1 / 2) ∧ ((Conjectures.Bsd.SeedTests.Window.patch S d).card : ℝ) ≤ 2 * (((Conjectures.Bsd.SeedTests.Window.patch S d).image Prod.fst).card : ℝ) ∧ (Conjectures.Bsd.SeedTests.Window.tentMoment / 2) * Real.exp (d / 2) ≤ Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) d ∧ Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) d ≤ 2 * Conjectures.Bsd.SeedTests.Window.tentMoment * Real.exp (d / 2) ∧ |Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) d / Real.exp (d / 2) - Conjectures.Bsd.SeedTests.Window.tentMoment * (1 + Real.exp (-d))| ≤ A * (1 + d) ^ n / Real.exp (d / 2) ∧ ∀ p ∈ ((Conjectures.Bsd.SeedTests.Window.patch S d).image Prod.fst), p ∈ S ∧ (d - 1) / 2 ≤ Conjectures.Bsd.SeedTests.Window.logp p ∧ Conjectures.Bsd.SeedTests.Window.logp p ≤ d + 1) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.polyBound (Conjectures.Bsd.SeedTests.Window.Z S) → ∃ D : ℝ, 2 ≤ D ∧ ∀ d : ℝ, D ≤ d → Real.exp (d - 1 / 2) / (80 * (d + 1)) ≤ (((Conjectures.Bsd.SeedTests.Window.patch S d).image Prod.fst).card : ℝ) ∧ (Conjectures.Bsd.SeedTests.Window.tentMoment / 2) * Real.exp (d / 2) ≤ Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) d ∧ Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) d ≤ 2 * Conjectures.Bsd.SeedTests.Window.tentMoment * Real.exp (d / 2))) := by
  constructor
  · intro S hKF
    obtain ⟨C, D, hC, hD2, hmass, hC_ge, hC40, hD⟩ :=
      Conjectures.Bsd.ClosureHwPatchCountInterface.2 S hKF
    obtain ⟨A, n, hA, hbound⟩ := hKF.poly_Z
    obtain ⟨D', hD'2, hD'⟩ := image_lower_of_poly hKF.poly_Z
    refine ⟨C, max D D', A, n, hC, le_trans hD2 (le_max_left D D'),
      hA, hbound, fun d hd => ?_⟩
    have hdD : D ≤ d := le_trans (le_max_left D D') hd
    have hdD' : D' ≤ d := le_trans (le_max_right D D') hd
    have hd2 : (2 : ℝ) ≤ d := le_trans hD2 hdD
    obtain ⟨-, hpatch_upper, himage_lower, hcard2, -, -⟩ :=
      hD d hdD
    obtain ⟨-, hk_lo, hk_hi⟩ := hD' d hdD'
    have himage_upper : (((patch S d).image Prod.fst).card : ℝ) ≤
        (C / Real.log 2) * Real.exp (d + 1 / 2) := by
      have hle : (((patch S d).image Prod.fst).card : ℝ) ≤
          ((patch S d).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      linarith only [hle, hpatch_upper]
    have hnorm : |kernel S (fun _ => 1) d / Real.exp (d / 2) -
          tentMoment * (1 + Real.exp (-d))| ≤
        A * (1 + d) ^ n / Real.exp (d / 2) := by
      have hd0 : (0 : ℝ) ≤ d := by linarith only [hd2]
      have hZ := hbound d hd0
      have heq : kernel S (fun _ => 1) d / Real.exp (d / 2) -
            tentMoment * (1 + Real.exp (-d)) =
          Z S d / Real.exp (d / 2) := by
        unfold Z
        have hexp : Real.exp (-d / 2) =
            Real.exp (d / 2) * Real.exp (-d) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        field_simp [Real.exp_pos (d / 2) |>.ne']
      rw [heq, abs_div, abs_of_pos (Real.exp_pos (d / 2))]
      exact div_le_div_of_nonneg_right hZ (Real.exp_pos _).le
    have hprimes := (Conjectures.Bsd.ClosureHwPatchCountInterface.1
      S d hd2).2.2
    exact ⟨himage_lower, himage_upper, hcard2, hk_lo, hk_hi,
      hnorm, hprimes⟩
  · intro S hpoly
    exact image_lower_of_poly hpoly

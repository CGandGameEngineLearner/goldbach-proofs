import Mathlib
import Conjectures.Bsd.ClosureHwPatchMassCLower2357

/- Explicit upper bound for the patch-mass constant for finite `S`:
the patch sum is at most the total weight over `S`, and a nonempty
patch forces `d >= -1`.  Combined with the `3 / 2 <= C` lower bound
when `2, 3, 5, 7 ∈ S`.  No upper bound for unbounded `S` is claimed. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwPatchMassCUpperFiniteAux

lemma exp_log_div_two (x : ℝ) (hx : 0 < x) :
    Real.exp (Real.log x / 2) = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  congr 1
  ring

lemma exp_logp (p : Nat.Primes) :
    Real.exp (logp p) = (p.val : ℝ) := by
  unfold logp
  exact Real.exp_log (by exact_mod_cast p.property.pos)

lemma weight_false (p : Nat.Primes) :
    weight (p, false) = logp p / Real.sqrt (p.val : ℝ) := by
  have hshift : shift (p, false) = logp p := by
    unfold shift ppow
    simp
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hexp : Real.exp (-logp p / 2) =
      (Real.sqrt (p.val : ℝ))⁻¹ := by
    rw [show -logp p / 2 = -(Real.log (p.val : ℝ) / 2) by
        unfold logp; ring, Real.exp_neg, exp_log_div_two _ hp]
  unfold weight
  rw [hshift, hexp, div_eq_mul_inv]

lemma weight_true (p : Nat.Primes) :
    weight (p, true) = logp p / (p.val : ℝ) := by
  have hshift : shift (p, true) = 2 * logp p := by
    unfold shift ppow
    simp
  have hexp : Real.exp (-(2 * logp p) / 2) =
      ((p.val : ℝ))⁻¹ := by
    rw [show -(2 * logp p) / 2 = -logp p by ring,
      Real.exp_neg, exp_logp]
  unfold weight
  rw [hshift, hexp, div_eq_mul_inv]

lemma shift_pos (q : PPIdx) : 0 < shift q := by
  unfold shift ppow
  split
  · have h := logp_pos q.1
    push_cast
    linarith only [h]
  · have h := logp_pos q.1
    push_cast
    linarith only [h]

end ClosureHwPatchMassCUpperFiniteAux

open ClosureHwPatchMassCUpperFiniteAux in
theorem Conjectures.Bsd.ClosureHwPatchMassCUpperFinite : (∀ (S : Set Nat.Primes) (hS : S.Finite), ∃ C : ℝ, 0 < C ∧ C = Real.exp (1 / 2) * (∑ p ∈ hS.toFinset, (Conjectures.Bsd.SeedTests.Window.logp p / Real.sqrt (p.val : ℝ) + Conjectures.Bsd.SeedTests.Window.logp p / (p.val : ℝ))) + 1 ∧ ∀ d : ℝ, (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) ≤ C * Real.exp (d / 2)) ∧ (∀ (S : Set Nat.Primes), S.Finite → ∀ (p2 p3 p5 p7 : Nat.Primes), p2.val = 2 → p3.val = 3 → p5.val = 5 → p7.val = 7 → p2 ∈ S → p3 ∈ S → p5 ∈ S → p7 ∈ S → ∃ C : ℝ, 3 / 2 ≤ C ∧ ∀ d : ℝ, (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) ≤ C * Real.exp (d / 2)) := by
  have hmain : ∀ (S : Set Nat.Primes) (hS : S.Finite),
      ∃ C : ℝ, 0 < C ∧
      C = Real.exp (1 / 2) * (∑ p ∈ hS.toFinset,
        (logp p / Real.sqrt (p.val : ℝ) +
          logp p / (p.val : ℝ))) + 1 ∧
      ∀ d : ℝ, (∑ q ∈ patch S d, weight q) ≤
        C * Real.exp (d / 2) := by
    intro S hS
    set W : ℝ := ∑ p ∈ hS.toFinset,
      (logp p / Real.sqrt (p.val : ℝ) +
        logp p / (p.val : ℝ)) with hWdef
    have hW_nonneg : 0 ≤ W := by
      rw [hWdef]
      refine Finset.sum_nonneg fun p _ => ?_
      have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
      exact add_nonneg
        (div_nonneg (logp_pos p).le (Real.sqrt_nonneg _))
        (div_nonneg (logp_pos p).le hp.le)
    refine ⟨Real.exp (1 / 2) * W + 1, by positivity, rfl, ?_⟩
    intro d
    have hsum_le : (∑ q ∈ patch S d, weight q) ≤ W := by
      have hsub : patch S d ⊆ hS.toFinset ×ˢ Finset.univ := by
        intro q hq
        rw [mem_patch S] at hq
        rw [Finset.mem_product]
        exact ⟨by rw [Set.Finite.mem_toFinset]; exact hq.1,
          Finset.mem_univ q.2⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun q _ _ => (weight_pos q).le)
      refine le_trans hle (le_of_eq ?_)
      rw [Finset.sum_product, hWdef]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fintype.sum_bool, weight_false, weight_true, add_comm]
    by_cases hempty : patch S d = ∅
    · rw [hempty]
      simp only [Finset.sum_empty]
      positivity
    · obtain ⟨q, hq⟩ := Finset.nonempty_of_ne_empty hempty
      rw [mem_patch S] at hq
      have hd : (-1 : ℝ) ≤ d := by
        have h1 := (abs_le.mp hq.2).1
        have h2 := shift_pos q
        linarith only [h1, h2]
      have hexp : Real.exp (-1 / 2) ≤ Real.exp (d / 2) :=
        Real.exp_le_exp.mpr (by linarith only [hd])
      have hC : (0:ℝ) ≤ Real.exp (1 / 2) * W + 1 := by positivity
      have hstep : W ≤ (Real.exp (1 / 2) * W + 1) *
          Real.exp (-1 / 2) := by
        have hmul : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
          rw [← Real.exp_add]
          norm_num
        have hpos : (0:ℝ) < Real.exp (-1 / 2) := Real.exp_pos _
        nlinarith only [hmul, hpos, hW_nonneg]
      exact le_trans hsum_le (le_trans hstep
        (mul_le_mul_of_nonneg_left hexp hC))
  refine ⟨hmain, ?_⟩
  intro S hS p2 p3 p5 p7 hp2 hp3 hp5 hp7 hp2S hp3S hp5S hp7S
  obtain ⟨C, -, -, hpatch⟩ := hmain S hS
  have hlower := (Conjectures.Bsd.ClosureHwPatchMassCLower2357.1
    S C hpatch p2 p3 p5 p7 hp2 hp3 hp5 hp7
    hp2S hp3S hp5S hp7S).1
  exact ⟨C, hlower, hpatch⟩

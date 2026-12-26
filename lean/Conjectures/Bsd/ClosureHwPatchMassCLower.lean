import Mathlib
import Conjectures.Bsd.ClosureHwPairCoeffThresholds

/- Lower bound for the patch-mass constant `C` behind
`KernelFacts.patch_mass`: when the primes `2` and `3` lie in `S`,
the patch at `d = log 2` already forces `5 / 9 <= C`, so the
`error = 0` cover frontier condition `2 * C < 1 - 2 * eps` can never
hold for a patch-sourced `C` in that case. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwPatchMassCLower : (∀ (S : Set Nat.Primes) (C : ℝ), (∀ d : ℝ, (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) ≤ C * Real.exp (d / 2)) → ∀ (p2 p3 : Nat.Primes), p2.val = 2 → p3.val = 3 → p2 ∈ S → p3 ∈ S → 5 / 9 ≤ C ∧ 1 < 2 * C ∧ ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → δ < 2 → ¬ (4 * C / δ + 2 * ε ≤ 1) ∧ ¬ (2 * C < 1 - 2 * ε)) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∀ (p2 p3 : Nat.Primes), p2.val = 2 → p3.val = 3 → p2 ∈ S → p3 ∈ S → ∃ C : ℝ, 0 < C ∧ (∀ d : ℝ, (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) ≤ C * Real.exp (d / 2)) ∧ 5 / 9 ≤ C) := by
  have hmain : ∀ (S : Set Nat.Primes) (C : ℝ),
      (∀ d : ℝ, (∑ q ∈ patch S d, weight q) ≤ C * Real.exp (d / 2)) →
      ∀ (p2 p3 : Nat.Primes), p2.val = 2 → p3.val = 3 →
      p2 ∈ S → p3 ∈ S → 5 / 9 ≤ C ∧ 1 < 2 * C ∧
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → δ < 2 →
      ¬ (4 * C / δ + 2 * ε ≤ 1) ∧ ¬ (2 * C < 1 - 2 * ε) := by
    intro S C hpatch p2 p3 hp2 hp3 hp2S hp3S
    have hlogp2 : logp p2 = Real.log 2 := by
      unfold logp
      rw [hp2]
      norm_num
    have hlogp3 : logp p3 = Real.log 3 := by
      unfold logp
      rw [hp3]
      norm_num
    have hshift2 : shift (p2, false) = Real.log 2 := by
      unfold shift ppow
      simp [hlogp2]
    have hshift3 : shift (p3, false) = Real.log 3 := by
      unfold shift ppow
      simp [hlogp3]
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := half_le_logp p2
      rw [hlogp2] at h
      exact h
    have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
      have h : Real.log (Real.exp 1) ≤ Real.log 3 :=
        Real.log_le_log (exp_pos 1)
          (by linarith only [Real.exp_one_lt_d9])
      rw [Real.log_exp] at h
      exact h
    have hexp2_sq : (Real.exp (Real.log 2 / 2)) ^ 2 = 2 := by
      rw [← Real.exp_nat_mul]
      have heq : ((2 : ℕ) : ℝ) * (Real.log 2 / 2) = Real.log 2 := by
        push_cast
        ring
      rw [heq, Real.exp_log (by norm_num)]
    have hexp3_sq : (Real.exp (Real.log 3 / 2)) ^ 2 = 3 := by
      rw [← Real.exp_nat_mul]
      have heq : ((2 : ℕ) : ℝ) * (Real.log 3 / 2) = Real.log 3 := by
        push_cast
        ring
      rw [heq, Real.exp_log (by norm_num)]
    have hexp2 : Real.exp (Real.log 2 / 2) ≤ 3 / 2 := by
      nlinarith only [exp_pos (Real.log 2 / 2), hexp2_sq]
    have hexp3 : Real.exp (Real.log 3 / 2) ≤ 2 := by
      nlinarith only [exp_pos (Real.log 3 / 2), hexp3_sq]
    have hweight2 : (1 : ℝ) / 3 ≤ weight (p2, false) := by
      unfold weight
      rw [hlogp2, hshift2]
      have hinv : (2 : ℝ) / 3 ≤ Real.exp (-Real.log 2 / 2) := by
        have hneg : -Real.log 2 / 2 = -(Real.log 2 / 2) := by ring
        rw [hneg, Real.exp_neg]
        have h := inv_anti₀ (exp_pos (Real.log 2 / 2)) hexp2
        norm_num at h ⊢
        exact h
      have h := mul_le_mul hlog2 hinv (by norm_num)
        (by linarith only [hlog2])
      norm_num at h ⊢
      linarith only [h]
    have hweight3 : (1 : ℝ) / 2 ≤ weight (p3, false) := by
      unfold weight
      rw [hlogp3, hshift3]
      have hinv : (1 : ℝ) / 2 ≤ Real.exp (-Real.log 3 / 2) := by
        have hneg : -Real.log 3 / 2 = -(Real.log 3 / 2) := by ring
        rw [hneg, Real.exp_neg]
        have h := inv_anti₀ (exp_pos (Real.log 3 / 2)) hexp3
        norm_num at h ⊢
        exact h
      have h := mul_le_mul hlog3 hinv (by norm_num)
        (by linarith only [hlog3])
      norm_num at h ⊢
      linarith only [h]
    have hmem2 : (p2, false) ∈ patch S (Real.log 2) := by
      unfold patch
      rw [Set.Finite.mem_toFinset]
      refine ⟨hp2S, ?_⟩
      rw [hshift2]
      simp
    have hmem3 : (p3, false) ∈ patch S (Real.log 2) := by
      unfold patch
      rw [Set.Finite.mem_toFinset]
      refine ⟨hp3S, ?_⟩
      rw [hshift3]
      rw [abs_le]
      constructor
      · have hlog32 : Real.log 3 - Real.log 2 ≤ 1 := by
          have h1 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
            have h := Real.log_le_sub_one_of_pos
              (show (0 : ℝ) < 3 / 2 by norm_num)
            norm_num at h
            linarith only [h]
          rw [Real.log_div (by norm_num) (by norm_num)] at h1
          linarith only [h1]
        linarith only [hlog32]
      · have hle : Real.log 2 ≤ Real.log 3 :=
          Real.log_le_log (by norm_num) (by norm_num)
        linarith only [hle, hlog2]
    have hne : (p2, false) ≠ (p3, false) := by
      intro h
      have hfst : p2 = p3 := congrArg Prod.fst h
      have hval : p2.val = p3.val := congrArg Subtype.val hfst
      rw [hp2, hp3] at hval
      norm_num at hval
    have hsum_ge : weight (p2, false) + weight (p3, false) ≤
        ∑ q ∈ patch S (Real.log 2), weight q := by
      have hsub : ({(p2, false), (p3, false)} :
          Finset (Nat.Primes × Bool)) ⊆ patch S (Real.log 2) := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact hmem2
        · exact hmem3
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun q _ _ => (weight_pos q).le)
      rw [Finset.sum_pair hne] at h
      exact h
    have hpatch2 := hpatch (Real.log 2)
    have hCpos : 0 < C := by
      have hpos : (0 : ℝ) < C * Real.exp (Real.log 2 / 2) := by
        linarith only [hsum_ge, hweight2, hweight3, hpatch2]
      exact pos_of_mul_pos_left hpos (exp_pos _).le
    have hC_ge : 5 / 9 ≤ C := by
      have hmul : C * Real.exp (Real.log 2 / 2) ≤ C * (3 / 2) :=
        mul_le_mul_of_nonneg_left hexp2 hCpos.le
      linarith only [hsum_ge, hweight2, hweight3, hpatch2, hmul]
    refine ⟨hC_ge, by linarith only [hC_ge], fun ε hε δ hδ hδ2 => ?_⟩
    constructor
    · intro hle
      have hgt : 2 * C < 4 * C / δ := by
        rw [lt_div_iff₀ hδ]
        nlinarith only [hCpos, hδ2]
      linarith only [hle, hgt, hC_ge, hε]
    · intro hlt
      linarith only [hlt, hC_ge, hε]
  refine ⟨hmain, fun S hKF p2 p3 hp2 hp3 hp2S hp3S => ?_⟩
  obtain ⟨C, hC, hpatch⟩ := hKF.patch_mass
  exact ⟨C, hC, hpatch,
    (hmain S C hpatch p2 p3 hp2 hp3 hp2S hp3S).1⟩

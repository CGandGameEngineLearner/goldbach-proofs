import Mathlib
import Conjectures.Bsd.ClosureHwPolylapEmptyZ
import Conjectures.Bsd.ClosureHwPatchMassCLower2357

/- Necessary structure for the polynomial cancellation
in Z.  For finite S the patch is empty at large d, the
kernel vanishes there and Z is the negative tentMoment
exponential term, so a polynomial bound on Z fails and
KernelFacts fails.  Conversely a polynomial bound on Z
forces the kernel at large d to lie between
(tentMoment / 2) exp (d / 2) and 2 tentMoment exp (d / 2):
the kernel must supply cancellation of the same order
as the tentMoment main term, and KernelFacts forces S
infinite.  The cancellation for infinite S is not
proved and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real Filter
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwPolyFiniteKernelAux

lemma tentMoment_pos' : 0 < tentMoment := by
  have h := Conjectures.Bsd.ClosureHwPolylapEmptyZ.1
  linarith only [h.1]

lemma patch_empty_of_finite {S : Set Nat.Primes}
    (hS : S.Finite) :
    ∃ M : ℝ, ∀ d : ℝ, M < d → patch S d = ∅ := by
  obtain ⟨M, hM⟩ := (hS.image logp).bddAbove
  refine ⟨2 * M + 1, fun d hd => ?_⟩
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  have hmem : q.1 ∈ S ∧ |d - shift q| ≤ 1 := by
    have h := hq
    unfold patch at h
    rw [Set.Finite.mem_toFinset] at h
    exact h
  have hle : logp q.1 ≤ M := hM ⟨q.1, hmem.1, rfl⟩
  have hshift : shift q ≤ 2 * logp q.1 := by
    cases hb : q.2 with
    | false =>
      have hq : q = (q.1, false) := by
        have h := (Prod.eta q).symm
        rw [hb] at h
        exact h
      rw [hq,
        ClosureHwPatchMassCLower2357Aux.shift_false q.1]
      have hpos := logp_pos q.1
      linarith only [hpos]
    | true =>
      have hq : q = (q.1, true) := by
        have h := (Prod.eta q).symm
        rw [hb] at h
        exact h
      rw [hq,
        ClosureHwPatchMassCLower2357Aux.shift_true q.1]
  have habs := abs_le.mp hmem.2
  linarith only [hle, hshift, habs.2, hd]

lemma Z_eq_of_patch_empty {S : Set Nat.Primes} {d : ℝ}
    (h : patch S d = ∅) :
    Z S d = -tentMoment *
      (Real.exp (d / 2) + Real.exp (-d / 2)) := by
  unfold Z kernel
  rw [h]
  simp

lemma exp_pow_le (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (x / 2) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) ≤
      Real.exp (x / 2) := by
  have h := Real.sum_le_exp_of_nonneg
    (show (0 : ℝ) ≤ x / 2 by linarith only [hx]) (n + 2)
  have hterm : (x / 2) ^ (n + 1) /
        (Nat.factorial (n + 1) : ℝ) ≤
      ∑ i ∈ Finset.range (n + 2),
        (x / 2) ^ i / (Nat.factorial i : ℝ) := by
    apply Finset.single_le_sum
      (f := fun i => (x / 2) ^ i / (Nat.factorial i : ℝ))
    · intro i _
      positivity
    · simp
  exact le_trans hterm h

lemma poly_le_half_tent_exp {C : ℝ} (hC : 0 < C) (n : ℕ) :
    ∃ D : ℝ, ∀ d : ℝ, D ≤ d →
      C * (1 + d) ^ n ≤
        (tentMoment / 2) * Real.exp (d / 2) := by
  set K : ℝ := C * 2 ^ n * 2 ^ (n + 1) *
    (Nat.factorial (n + 1) : ℝ) / (tentMoment / 2) with hKdef
  refine ⟨max (K + 1) 1, fun d hd => ?_⟩
  have hdK : K < d := by
    have h := le_trans (le_max_left (K + 1) 1) hd
    linarith only [h]
  have hd1 : (1 : ℝ) ≤ d := le_trans (le_max_right (K + 1) 1) hd
  have hd0 : (0 : ℝ) ≤ d := by linarith only [hd1]
  have hfact_pos : (0 : ℝ) < Nat.factorial (n + 1) := by
    exact_mod_cast Nat.factorial_pos (n + 1)
  have hdn_pos : (0 : ℝ) < d ^ n :=
    pow_pos (by linarith only [hd1]) n
  have hkey : C * (1 + d) ^ n <
      (tentMoment / 2) * ((d / 2) ^ (n + 1) /
        (Nat.factorial (n + 1) : ℝ)) := by
    have h1 : (1 + d) ^ n ≤ (2 * d) ^ n :=
      pow_le_pow_left₀ (by linarith only [hd1])
        (by linarith only [hd1]) n
    have h2 : C * (1 + d) ^ n ≤ C * 2 ^ n * d ^ n := by
      have h := mul_le_mul_of_nonneg_left h1 hC.le
      have heq : C * (2 * d) ^ n = C * 2 ^ n * d ^ n := by
        rw [mul_pow]
        ring
      linarith only [h, heq]
    have h3 : C * 2 ^ n * d ^ n <
        (tentMoment / 2) * ((d / 2) ^ (n + 1) /
          (Nat.factorial (n + 1) : ℝ)) := by
      have hrhs : (tentMoment / 2) * ((d / 2) ^ (n + 1) /
            (Nat.factorial (n + 1) : ℝ)) =
          d ^ n * ((tentMoment / 2) * d /
            (2 ^ (n + 1) * (Nat.factorial (n + 1) : ℝ))) := by
        rw [div_pow, pow_succ, pow_succ]
        field_simp
      rw [hrhs]
      have hcoef : C * 2 ^ n <
          (tentMoment / 2) * d /
            (2 ^ (n + 1) * (Nat.factorial (n + 1) : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]
        have hKd : C * 2 ^ n * 2 ^ (n + 1) *
            (Nat.factorial (n + 1) : ℝ) / (tentMoment / 2) < d :=
          hdK
        rw [div_lt_iff₀ (by
          linarith only [tentMoment_pos'])] at hKd
        nlinarith only [hKd, tentMoment_pos', hC, hfact_pos,
          hd1]
      have h := mul_lt_mul_of_pos_left hcoef hdn_pos
      have heq : C * 2 ^ n * d ^ n = d ^ n * (C * 2 ^ n) := by
        ring
      linarith only [h, heq]
    linarith only [h2, h3]
  have hle : (tentMoment / 2) * ((d / 2) ^ (n + 1) /
        (Nat.factorial (n + 1) : ℝ)) ≤
      (tentMoment / 2) * Real.exp (d / 2) :=
    mul_le_mul_of_nonneg_left (exp_pow_le d hd0 n)
      (by linarith only [tentMoment_pos'])
  linarith only [hkey, hle]

lemma not_polyBound_of_finite {S : Set Nat.Primes}
    (hS : S.Finite) : ¬ polyBound (Z S) := by
  rintro ⟨C, n, hC, hbound⟩
  obtain ⟨M, hM⟩ := patch_empty_of_finite hS
  obtain ⟨D, hD⟩ := poly_le_half_tent_exp hC n
  set d : ℝ := max (max M D) 1 + 1 with hddef
  have hdM : M < d := by
    rw [hddef]
    have h := le_max_left (max M D) (1 : ℝ)
    have h2 := le_max_left M D
    linarith only [h, h2]
  have hdD : D ≤ d := by
    rw [hddef]
    have h := le_max_left (max M D) (1 : ℝ)
    have h2 := le_max_right M D
    linarith only [h, h2]
  have hd1 : (1 : ℝ) ≤ d := by
    rw [hddef]
    have h := le_max_right (max M D) (1 : ℝ)
    linarith only [h]
  have hd0 : (0 : ℝ) ≤ d := by linarith only [hd1]
  have hZ : tentMoment * Real.exp (d / 2) ≤ |Z S d| := by
    rw [Z_eq_of_patch_empty (hM d hdM)]
    have hsum_pos : (0 : ℝ) ≤
        Real.exp (d / 2) + Real.exp (-d / 2) := by positivity
    rw [abs_mul, abs_neg, abs_of_pos tentMoment_pos',
      abs_of_nonneg hsum_pos]
    have h := mul_le_mul_of_nonneg_left
      (show Real.exp (d / 2) ≤
        Real.exp (d / 2) + Real.exp (-d / 2) by
        have := Real.exp_pos (-d / 2)
        linarith only [this]) tentMoment_pos'.le
    linarith only [h]
  have hpoly := hbound d hd0
  have hsmall := hD d hdD
  have hexp_pos := Real.exp_pos (d / 2)
  nlinarith only [hZ, hpoly, hsmall, tentMoment_pos',
    hexp_pos]

end ClosureHwPolyFiniteKernelAux

open ClosureHwPolyFiniteKernelAux in
theorem Conjectures.Bsd.ClosureHwPolyFiniteKernel :
    ((∀ (S : Set Nat.Primes), S.Finite → ¬ Conjectures.Bsd.SeedTests.Window.polyBound (Conjectures.Bsd.SeedTests.Window.Z S) ∧ ¬ Conjectures.Bsd.SeedTests.Window.KernelFacts S) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.polyBound (Conjectures.Bsd.SeedTests.Window.Z S) → ∃ D : ℝ, ∀ d : ℝ, D ≤ d → (Conjectures.Bsd.SeedTests.Window.tentMoment / 2) * Real.exp (d / 2) ≤ Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) d ∧ Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) d ≤ 2 * Conjectures.Bsd.SeedTests.Window.tentMoment * Real.exp (d / 2)) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → S.Infinite)) := by
  refine ⟨fun S hS => ⟨not_polyBound_of_finite hS, fun h =>
      not_polyBound_of_finite hS h.poly_Z⟩, ?_, ?_⟩
  · intro S hpoly
    obtain ⟨C, n, hC, hbound⟩ := hpoly
    obtain ⟨D, hD⟩ := poly_le_half_tent_exp hC n
    refine ⟨max D 1, fun d hd => ?_⟩
    have hdD : D ≤ d := le_trans (le_max_left D 1) hd
    have hd1 : (1 : ℝ) ≤ d := le_trans (le_max_right D 1) hd
    have hd0 : (0 : ℝ) ≤ d := by linarith only [hd1]
    have hZabs : |Z S d| ≤
        (tentMoment / 2) * Real.exp (d / 2) :=
      le_trans (hbound d hd0) (hD d hdD)
    have heq : kernel S (fun _ => 1) d =
        Z S d + tentMoment *
          (Real.exp (d / 2) + Real.exp (-d / 2)) := by
      unfold Z
      ring
    have hexp_neg_le : Real.exp (-d / 2) ≤
        Real.exp (d / 2) / 2 := by
      have hneg : -d / 2 = -(d / 2) := by ring
      rw [hneg, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      have h1 : Real.exp 1 ≤ Real.exp d :=
        Real.exp_le_exp.mpr hd1
      have h2 : (2 : ℝ) < Real.exp 1 := by
        have h := Real.exp_one_gt_d9
        linarith only [h]
      have h3 : Real.exp (d / 2) * Real.exp (d / 2) =
          Real.exp d := by
        rw [← Real.exp_add]
        congr 1
        ring
      nlinarith only [h1, h2, h3, Real.exp_pos (d / 2)]
    have hZlo : -((tentMoment / 2) * Real.exp (d / 2)) ≤
        Z S d := neg_le_of_abs_le hZabs
    have hZhi : Z S d ≤
        (tentMoment / 2) * Real.exp (d / 2) :=
      le_of_abs_le hZabs
    constructor
    · rw [heq]
      have hterm : (0 : ℝ) ≤
          tentMoment * Real.exp (-d / 2) :=
        mul_nonneg tentMoment_pos'.le (Real.exp_pos _).le
      nlinarith only [hZlo, hterm, tentMoment_pos',
        Real.exp_pos (d / 2)]
    · rw [heq]
      have hterm : tentMoment * Real.exp (-d / 2) ≤
          tentMoment * (Real.exp (d / 2) / 2) :=
        mul_le_mul_of_nonneg_left hexp_neg_le
          tentMoment_pos'.le
      nlinarith only [hZhi, hterm, tentMoment_pos',
        Real.exp_pos (d / 2)]
  · intro S hKF hfin
    exact not_polyBound_of_finite hfin hKF.poly_Z

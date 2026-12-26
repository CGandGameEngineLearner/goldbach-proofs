import Mathlib
import Conjectures.Bsd.ClosureHwKernelPatchCount
import Conjectures.Bsd.ClosureHwPolylapEmptyZ
import Conjectures.Bsd.ClosureHwPatchMassCLower2357

/- Interface of patch count upper and lower bounds.
Every patch weight is at least
log 2 exp (-(d + 1) / 2), the projection of the
patch to its primes is at most two-to-one, and
those primes lie in S with logp between (d - 1) / 2
and d + 1.  Under KernelFacts the patch_mass
constant C dominates the main-term lower bound,
5 tentMoment <= C, and at large d the patch
cardinality is sandwiched between the exponential
lower bound and (C / log 2) exp (d + 1 / 2), with
the prime image carrying the isolated counting
input.  The cancellation for infinite S is not
proved and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real Filter
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwPatchCountInterfaceAux

lemma patch_mem {S : Set Nat.Primes} {d : ℝ} {q : PPIdx}
    (hq : q ∈ patch S d) :
    q.1 ∈ S ∧ |d - shift q| ≤ 1 :=
  ClosureHwKernelPatchCountAux.patch_mem hq

lemma logp_le_shift (q : PPIdx) : logp q.1 ≤ shift q :=
  ClosureHwKernelPatchCountAux.logp_le_shift q

lemma weight_ge_of_mem {S : Set Nat.Primes} {d : ℝ}
    {q : PPIdx} (hq : q ∈ patch S d) :
    Real.log 2 * Real.exp (-(d + 1) / 2) ≤ weight q := by
  have hmem := patch_mem hq
  have habs := abs_le.mp hmem.2
  have hp2 : (2 : ℝ) ≤ (q.1.val : ℝ) := by
    have h := q.1.2.two_le
    exact_mod_cast h
  have hlogp_ge : Real.log 2 ≤ logp q.1 := by
    unfold logp
    exact Real.log_le_log (by norm_num) hp2
  have hexp_ge : Real.exp (-(d + 1) / 2) ≤
      Real.exp (-shift q / 2) := by
    apply Real.exp_le_exp.mpr
    linarith only [habs.1]
  unfold weight
  exact mul_le_mul hlogp_ge hexp_ge (Real.exp_pos _).le
    (logp_pos q.1).le

lemma card_le_two_image {S : Set Nat.Primes} {d : ℝ} :
    ((patch S d).card : ℝ) ≤
      2 * (((patch S d).image Prod.fst).card : ℝ) := by
  have hsub : patch S d ⊆
      ((patch S d).image Prod.fst) ×ˢ Finset.univ := by
    intro q hq
    simp only [Finset.mem_product, Finset.mem_image,
      Finset.mem_univ, and_true]
    exact ⟨q, hq, rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product] at hcard
  simp at hcard
  have h : (patch S d).card ≤
      2 * ((patch S d).image Prod.fst).card := by
    omega
  exact_mod_cast h

lemma image_prime_bounds {S : Set Nat.Primes} {d : ℝ}
    (hd : 2 ≤ d) {p : Nat.Primes}
    (hp : p ∈ (patch S d).image Prod.fst) :
    p ∈ S ∧ (d - 1) / 2 ≤ logp p ∧ logp p ≤ d + 1 := by
  simp only [Finset.mem_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hmem := patch_mem hq
  have habs := abs_le.mp hmem.2
  have hlogp_le : logp q.1 ≤ d + 1 := by
    have h1 := logp_le_shift q
    linarith only [h1, habs.1]
  have hshift_ge : d - 1 ≤ shift q := by
    linarith only [habs.2]
  have hlogp_ge : (d - 1) / 2 ≤ logp q.1 := by
    cases hb : q.2 with
    | false =>
      have hq_eq : q = (q.1, false) := by
        have h := (Prod.eta q).symm
        rw [hb] at h
        exact h
      rw [hq_eq, ClosureHwPatchMassCLower2357Aux.shift_false q.1]
        at hshift_ge
      linarith only [hshift_ge, hd]
    | true =>
      have hq_eq : q = (q.1, true) := by
        have h := (Prod.eta q).symm
        rw [hb] at h
        exact h
      rw [hq_eq, ClosureHwPatchMassCLower2357Aux.shift_true q.1]
        at hshift_ge
      linarith only [hshift_ge]
  exact ⟨hmem.1, hlogp_ge, hlogp_le⟩

end ClosureHwPatchCountInterfaceAux

open ClosureHwPatchCountInterfaceAux in
theorem Conjectures.Bsd.ClosureHwPatchCountInterface :
    ((∀ (S : Set Nat.Primes) (d : ℝ), 2 ≤ d → ((Conjectures.Bsd.SeedTests.Window.patch S d).card : ℝ) * (Real.log 2 * Real.exp (-(d + 1) / 2)) ≤ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.patch S d), Conjectures.Bsd.SeedTests.Window.weight q) ∧ ((Conjectures.Bsd.SeedTests.Window.patch S d).card : ℝ) ≤ 2 * (((Conjectures.Bsd.SeedTests.Window.patch S d).image Prod.fst).card : ℝ) ∧ ∀ p ∈ ((Conjectures.Bsd.SeedTests.Window.patch S d).image Prod.fst), p ∈ S ∧ (d - 1) / 2 ≤ Conjectures.Bsd.SeedTests.Window.logp p ∧ Conjectures.Bsd.SeedTests.Window.logp p ≤ d + 1) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C D : ℝ, 0 < C ∧ 2 ≤ D ∧ (∀ d : ℝ, (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.patch S d), Conjectures.Bsd.SeedTests.Window.weight q) ≤ C * Real.exp (d / 2)) ∧ 5 * Conjectures.Bsd.SeedTests.Window.tentMoment ≤ C ∧ 1 / 40 ≤ C ∧ ∀ d : ℝ, D ≤ d → Real.exp (d - 1 / 2) ≤ 40 * (d + 1) * ((Conjectures.Bsd.SeedTests.Window.patch S d).card : ℝ) ∧ ((Conjectures.Bsd.SeedTests.Window.patch S d).card : ℝ) ≤ (C / Real.log 2) * Real.exp (d + 1 / 2) ∧ Real.exp (d - 1 / 2) / (80 * (d + 1)) ≤ (((Conjectures.Bsd.SeedTests.Window.patch S d).image Prod.fst).card : ℝ) ∧ ((Conjectures.Bsd.SeedTests.Window.patch S d).card : ℝ) ≤ 2 * (((Conjectures.Bsd.SeedTests.Window.patch S d).image Prod.fst).card : ℝ) ∧ 5 * Conjectures.Bsd.SeedTests.Window.tentMoment * Real.exp (d / 2) ≤ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.patch S d), Conjectures.Bsd.SeedTests.Window.weight q) ∧ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.patch S d), Conjectures.Bsd.SeedTests.Window.weight q) ≤ C * Real.exp (d / 2))) := by
  constructor
  · intro S d hd
    have hwsum_ge : ((patch S d).card : ℝ) *
          (Real.log 2 * Real.exp (-(d + 1) / 2)) ≤
        ∑ q ∈ patch S d, weight q := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun q hq => weight_ge_of_mem hq
    exact ⟨hwsum_ge, card_le_two_image,
      fun p hp => image_prime_bounds hd hp⟩
  · intro S hKF
    obtain ⟨C, hC, hmass⟩ := hKF.patch_mass
    obtain ⟨D, hD⟩ :=
      Conjectures.Bsd.ClosureHwKernelPatchCount.2.2 S hKF
    have hC_ge : 5 * tentMoment ≤ C := by
      have hd0 : D ≤ max D 2 := le_max_left D 2
      have hmain := hD (max D 2) hd0
      have hexp_pos : (0 : ℝ) < Real.exp (max D 2 / 2) :=
        Real.exp_pos _
      have hform : (5 * tentMoment) * Real.exp (max D 2 / 2) ≤
          C * Real.exp (max D 2 / 2) := by
        have heq : 5 * tentMoment * Real.exp (max D 2 / 2) =
            (5 * tentMoment) * Real.exp (max D 2 / 2) := by ring
        rw [← heq]
        linarith only [hmain.2.1, hmass (max D 2)]
      exact le_of_mul_le_mul_right hform hexp_pos
    have hC40 : (1 : ℝ) / 40 ≤ C := by
      have htent : (1 : ℝ) / 200 ≤ tentMoment :=
        Conjectures.Bsd.ClosureHwPolylapEmptyZ.1.1
      linarith only [hC_ge, htent]
    refine ⟨C, max D 2, hC, le_max_right D 2, hmass, hC_ge, hC40,
      fun d hd => ?_⟩
    have hdD : D ≤ d := le_trans (le_max_left D 2) hd
    have hd2 : (2 : ℝ) ≤ d := le_trans (le_max_right D 2) hd
    have hmain := hD d hdD
    have hwsum_ge : ((patch S d).card : ℝ) *
          (Real.log 2 * Real.exp (-(d + 1) / 2)) ≤
        ∑ q ∈ patch S d, weight q := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun q hq => weight_ge_of_mem hq
    have hcard_upper : ((patch S d).card : ℝ) ≤
        (C / Real.log 2) * Real.exp (d + 1 / 2) := by
      have hlog2 : (0 : ℝ) < Real.log 2 :=
        Real.log_pos (by norm_num)
      have hX : (0 : ℝ) < Real.log 2 * Real.exp (-(d + 1) / 2) :=
        mul_pos hlog2 (Real.exp_pos _)
      have hform : ((patch S d).card : ℝ) *
            (Real.log 2 * Real.exp (-(d + 1) / 2)) ≤
          ((C / Real.log 2) * Real.exp (d + 1 / 2)) *
            (Real.log 2 * Real.exp (-(d + 1) / 2)) := by
        have heq : ((C / Real.log 2) * Real.exp (d + 1 / 2)) *
              (Real.log 2 * Real.exp (-(d + 1) / 2)) =
            C * Real.exp (d / 2) := by
          have hexp : Real.exp (d + 1 / 2) *
                Real.exp (-(d + 1) / 2) = Real.exp (d / 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
          have hfactor : ((C / Real.log 2) *
                Real.exp (d + 1 / 2)) *
                (Real.log 2 * Real.exp (-(d + 1) / 2)) =
              C * (Real.exp (d + 1 / 2) *
                Real.exp (-(d + 1) / 2)) := by
            field_simp [hlog2.ne']
          rw [hfactor, hexp]
        rw [heq]
        linarith only [hwsum_ge, hmass d]
      exact le_of_mul_le_mul_right hform hX
    have himage_lower : Real.exp (d - 1 / 2) /
          (80 * (d + 1)) ≤
        (((patch S d).image Prod.fst).card : ℝ) := by
      have hd1 : (0 : ℝ) < 80 * (d + 1) := by
        linarith only [hd2]
      rw [div_le_iff₀ hd1]
      have h := card_le_two_image (S := S) (d := d)
      have hmul := mul_le_mul_of_nonneg_left h
        (by linarith only [hd2] : (0 : ℝ) ≤ d + 1)
      nlinarith only [hmain.2.2.1, hmul, hd2]
    exact ⟨hmain.2.2.1, hcard_upper, himage_lower,
      card_le_two_image, hmain.2.1, hmass d⟩

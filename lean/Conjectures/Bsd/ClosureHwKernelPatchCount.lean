import Mathlib
import Conjectures.Bsd.ClosureHwPolyFiniteKernel
import Conjectures.Bsd.ClosureHwPolylapEmptyZ
import Conjectures.Bsd.ClosureHwPatchMassCLower2357

/- Patch count lower bound for the kernel main term.
For d at least 2 every patch element has shift within
1 of d and logp at most its shift, so its weight is
at most (d + 1) / exp ((d - 1) / 2) and its kernel
term, with tent at most width 1 / 10, is at most a
tenth of that.  A polynomial bound on Z, or
KernelFacts, forces the kernel at large d to be at
least (tentMoment / 2) exp (d / 2); comparing the two
sides gives the patch weight sum at least
5 tentMoment exp (d / 2) and
exp (d - 1 / 2) at most 40 (d + 1) times the patch
cardinality, so the cancellation needs exponentially
many patch elements.  The cancellation for infinite
S is not proved and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real Filter
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwKernelPatchCountAux

lemma tentMoment_ge : (1 : ℝ) / 200 ≤ tentMoment :=
  Conjectures.Bsd.ClosureHwPolylapEmptyZ.1.1

lemma patch_mem {S : Set Nat.Primes} {d : ℝ} {q : PPIdx}
    (hq : q ∈ patch S d) :
    q.1 ∈ S ∧ |d - shift q| ≤ 1 := by
  have h := hq
  unfold patch at h
  rw [Set.Finite.mem_toFinset] at h
  exact h

lemma logp_le_shift (q : PPIdx) : logp q.1 ≤ shift q := by
  cases hb : q.2 with
  | false =>
    have hq : q = (q.1, false) := by
      have h := (Prod.eta q).symm
      rw [hb] at h
      exact h
    rw [hq, ClosureHwPatchMassCLower2357Aux.shift_false q.1]
  | true =>
    have hq : q = (q.1, true) := by
      have h := (Prod.eta q).symm
      rw [hb] at h
      exact h
    rw [hq, ClosureHwPatchMassCLower2357Aux.shift_true q.1]
    have hpos := logp_pos q.1
    linarith only [hpos]

lemma tent_le (x : ℝ) : tent x ≤ 1 / 10 := by
  unfold tent width
  apply max_le _ (by norm_num)
  have h := abs_nonneg x
  linarith only [h]

lemma tent_nonneg (x : ℝ) : (0 : ℝ) ≤ tent x := by
  unfold tent
  exact le_max_right _ _

lemma weight_nonneg (q : PPIdx) : (0 : ℝ) ≤ weight q := by
  unfold weight
  exact mul_nonneg (logp_pos q.1).le (Real.exp_pos _).le

lemma weight_le_of_mem {S : Set Nat.Primes} {d : ℝ}
    (hd : 2 ≤ d) {q : PPIdx} (hq : q ∈ patch S d) :
    weight q ≤ (d + 1) / Real.exp ((d - 1) / 2) := by
  have hmem := patch_mem hq
  have habs := abs_le.mp hmem.2
  have hlogp_le : logp q.1 ≤ d + 1 := by
    have h1 := logp_le_shift q
    linarith only [h1, habs.1]
  have hexp_le : Real.exp (-shift q / 2) ≤
      (Real.exp ((d - 1) / 2))⁻¹ := by
    rw [← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    linarith only [habs.2]
  unfold weight
  rw [div_eq_mul_inv]
  calc logp q.1 * Real.exp (-shift q / 2) ≤
        (d + 1) * Real.exp (-shift q / 2) :=
      mul_le_mul_of_nonneg_right hlogp_le (Real.exp_pos _).le
    _ ≤ (d + 1) * (Real.exp ((d - 1) / 2))⁻¹ :=
      mul_le_mul_of_nonneg_left hexp_le (by linarith only [hd])

lemma kernel_bounds {S : Set Nat.Primes} {d : ℝ} (hd : 2 ≤ d) :
    kernel S (fun _ => 1) d ≤
        ((patch S d).card : ℝ) *
          ((d + 1) / 10 / Real.exp ((d - 1) / 2)) ∧
      kernel S (fun _ => 1) d ≤
        (1 / 10) * ∑ q ∈ patch S d, weight q ∧
      (∑ q ∈ patch S d, weight q) ≤
        ((patch S d).card : ℝ) *
          ((d + 1) / Real.exp ((d - 1) / 2)) := by
  have hterm : ∀ q ∈ patch S d,
      weight q * tent (d - shift q) * (fun _ => (1 : ℝ)) q ≤
        (d + 1) / 10 / Real.exp ((d - 1) / 2) := by
    intro q hq
    have hw := weight_le_of_mem hd hq
    have ht := tent_le (d - shift q)
    have htn := tent_nonneg (d - shift q)
    have hwn := weight_nonneg q
    rw [show (fun _ => (1 : ℝ)) q = 1 from rfl, mul_one]
    have h1 : weight q * tent (d - shift q) ≤
        weight q * (1 / 10) :=
      mul_le_mul_of_nonneg_left ht hwn
    have h2 : weight q * (1 / 10) ≤
        ((d + 1) / Real.exp ((d - 1) / 2)) * (1 / 10) :=
      mul_le_mul_of_nonneg_right hw (by norm_num)
    have heq : ((d + 1) / Real.exp ((d - 1) / 2)) * (1 / 10) =
        (d + 1) / 10 / Real.exp ((d - 1) / 2) := by
      field_simp
    linarith only [h1, h2, heq]
  have hsum_w : (∑ q ∈ patch S d, weight q) ≤
      ((patch S d).card : ℝ) *
        ((d + 1) / Real.exp ((d - 1) / 2)) := by
    have h : (∑ q ∈ patch S d, weight q) ≤
        ∑ _q ∈ patch S d, (d + 1) / Real.exp ((d - 1) / 2) :=
      Finset.sum_le_sum fun q hq => weight_le_of_mem hd hq
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  constructor
  · unfold kernel
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  constructor
  · unfold kernel
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have ht := tent_le (d - shift q)
    have hwn := weight_nonneg q
    have h1 : weight q * tent (d - shift q) ≤
        weight q * (1 / 10) :=
      mul_le_mul_of_nonneg_left ht hwn
    rw [show (fun _ => (1 : ℝ)) q = 1 from rfl, mul_one]
    linarith only [h1]
  · exact hsum_w

lemma main_of_poly {S : Set Nat.Primes}
    (hpoly : polyBound (Z S)) :
    ∃ D : ℝ, ∀ d : ℝ, D ≤ d →
      (tentMoment / 2) * Real.exp (d / 2) ≤
          kernel S (fun _ => 1) d ∧
        5 * tentMoment * Real.exp (d / 2) ≤
          ∑ q ∈ patch S d, weight q ∧
        Real.exp (d - 1 / 2) ≤
          40 * (d + 1) * ((patch S d).card : ℝ) ∧
        (patch S d).Nonempty := by
  obtain ⟨D, hD⟩ :=
    Conjectures.Bsd.ClosureHwPolyFiniteKernel.2.1 S hpoly
  refine ⟨max D 2, fun d hd => ?_⟩
  have hdD : D ≤ d := le_trans (le_max_left D 2) hd
  have hd2 : (2 : ℝ) ≤ d := le_trans (le_max_right D 2) hd
  have hlower := (hD d hdD).1
  obtain ⟨hkcard, hkweight, -⟩ := kernel_bounds (S := S) hd2
  have hwsum : 5 * tentMoment * Real.exp (d / 2) ≤
      ∑ q ∈ patch S d, weight q := by
    linarith only [hlower, hkweight]
  have hcard : Real.exp (d - 1 / 2) ≤
      40 * (d + 1) * ((patch S d).card : ℝ) := by
    have hE : (0 : ℝ) < Real.exp ((d - 1) / 2) :=
      Real.exp_pos _
    have hF : (0 : ℝ) < Real.exp (d / 2) := Real.exp_pos _
    have h1 : Real.exp (d / 2) / 400 ≤
        ((patch S d).card : ℝ) *
          ((d + 1) / 10 / Real.exp ((d - 1) / 2)) := by
      have htent : (1 : ℝ) / 400 * Real.exp (d / 2) ≤
          (tentMoment / 2) * Real.exp (d / 2) := by
        have h := tentMoment_ge
        nlinarith only [h, hF]
      linarith only [htent, hlower, hkcard]
    have h2 : Real.exp (d / 2) / 400 ≤
        (((patch S d).card : ℝ) * ((d + 1) / 10)) /
          Real.exp ((d - 1) / 2) := by
      rw [← mul_div_assoc] at h1
      exact h1
    rw [le_div_iff₀ hE] at h2
    have hexp_eq : Real.exp (d - 1 / 2) =
        Real.exp (d / 2) * Real.exp ((d - 1) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_eq]
    nlinarith only [h2]
  have hnonempty : (patch S d).Nonempty := by
    rw [← Finset.card_pos]
    have hexp_pos : (0 : ℝ) < Real.exp (d - 1 / 2) :=
      Real.exp_pos _
    have hcard_pos : (0 : ℝ) < ((patch S d).card : ℝ) := by
      by_contra hcon
      push Not at hcon
      have hcard0 : ((patch S d).card : ℝ) = 0 :=
        le_antisymm hcon (by positivity)
      rw [hcard0] at hcard
      simp at hcard
      linarith only [hcard, hexp_pos]
    exact_mod_cast hcard_pos
  exact ⟨hlower, hwsum, hcard, hnonempty⟩

end ClosureHwKernelPatchCountAux

open ClosureHwKernelPatchCountAux in
theorem Conjectures.Bsd.ClosureHwKernelPatchCount :
    ((∀ (S : Set Nat.Primes) (d : ℝ), 2 ≤ d → Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) d ≤ ((Conjectures.Bsd.SeedTests.Window.patch S d).card : ℝ) * ((d + 1) / 10 / Real.exp ((d - 1) / 2)) ∧ Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) d ≤ (1 / 10) * (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.patch S d), Conjectures.Bsd.SeedTests.Window.weight q) ∧ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.patch S d), Conjectures.Bsd.SeedTests.Window.weight q) ≤ ((Conjectures.Bsd.SeedTests.Window.patch S d).card : ℝ) * ((d + 1) / Real.exp ((d - 1) / 2))) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.polyBound (Conjectures.Bsd.SeedTests.Window.Z S) → ∃ D : ℝ, ∀ d : ℝ, D ≤ d → (Conjectures.Bsd.SeedTests.Window.tentMoment / 2) * Real.exp (d / 2) ≤ Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) d ∧ 5 * Conjectures.Bsd.SeedTests.Window.tentMoment * Real.exp (d / 2) ≤ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.patch S d), Conjectures.Bsd.SeedTests.Window.weight q) ∧ Real.exp (d - 1 / 2) ≤ 40 * (d + 1) * ((Conjectures.Bsd.SeedTests.Window.patch S d).card : ℝ) ∧ (Conjectures.Bsd.SeedTests.Window.patch S d).Nonempty) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ D : ℝ, ∀ d : ℝ, D ≤ d → (Conjectures.Bsd.SeedTests.Window.tentMoment / 2) * Real.exp (d / 2) ≤ Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) d ∧ 5 * Conjectures.Bsd.SeedTests.Window.tentMoment * Real.exp (d / 2) ≤ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.patch S d), Conjectures.Bsd.SeedTests.Window.weight q) ∧ Real.exp (d - 1 / 2) ≤ 40 * (d + 1) * ((Conjectures.Bsd.SeedTests.Window.patch S d).card : ℝ) ∧ (Conjectures.Bsd.SeedTests.Window.patch S d).Nonempty)) := by
  refine ⟨fun S d hd => kernel_bounds hd,
    fun S hpoly => main_of_poly hpoly,
    fun S hKF => main_of_poly hKF.poly_Z⟩

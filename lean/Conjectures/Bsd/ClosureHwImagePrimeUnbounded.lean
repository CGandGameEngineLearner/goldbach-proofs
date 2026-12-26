import Mathlib
import Conjectures.Bsd.ClosureHwKernelPatchCount
import Conjectures.Bsd.ClosureHwPatchMassCLower2357

/- Isolation of the image prime counting input.
Under KernelFacts the patch prime image at large d
has cardinality at least exp (d - 1 / 2) /
(80 (d + 1)) and its primes lie in S with logp
between (d - 1) / 2 and d + 1, so logp is
unbounded on S and S is infinite; finite S rules
out KernelFacts.  The poly_Z cancellation for
infinite S itself is not proved and uniform
Budgets is not proved. -/

noncomputable section

open MeasureTheory Real Filter
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwImagePrimeUnboundedAux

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

end ClosureHwImagePrimeUnboundedAux

open ClosureHwImagePrimeUnboundedAux in
theorem Conjectures.Bsd.ClosureHwImagePrimeUnbounded :
    ((∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → (∀ B : ℝ, ∃ p ∈ S, B ≤ Conjectures.Bsd.SeedTests.Window.logp p) ∧ S.Infinite ∧ ∃ D : ℝ, 2 ≤ D ∧ ∀ d : ℝ, D ≤ d → Real.exp (d - 1 / 2) / (80 * (d + 1)) ≤ (((Conjectures.Bsd.SeedTests.Window.patch S d).image Prod.fst).card : ℝ) ∧ ((Conjectures.Bsd.SeedTests.Window.patch S d).card : ℝ) ≤ 2 * (((Conjectures.Bsd.SeedTests.Window.patch S d).image Prod.fst).card : ℝ) ∧ ∀ p ∈ ((Conjectures.Bsd.SeedTests.Window.patch S d).image Prod.fst), p ∈ S ∧ (d - 1) / 2 ≤ Conjectures.Bsd.SeedTests.Window.logp p ∧ Conjectures.Bsd.SeedTests.Window.logp p ≤ d + 1) ∧ (∀ (S : Set Nat.Primes), S.Finite → ¬ Conjectures.Bsd.SeedTests.Window.KernelFacts S)) := by
  have hmain : ∀ (S : Set Nat.Primes), KernelFacts S →
      ∃ D : ℝ, 2 ≤ D ∧ ∀ d : ℝ, D ≤ d →
        Real.exp (d - 1 / 2) / (80 * (d + 1)) ≤
          (((patch S d).image Prod.fst).card : ℝ) ∧
        ((patch S d).card : ℝ) ≤
          2 * (((patch S d).image Prod.fst).card : ℝ) ∧
        ∀ p ∈ (patch S d).image Prod.fst,
          p ∈ S ∧ (d - 1) / 2 ≤ logp p ∧ logp p ≤ d + 1 := by
    intro S hKF
    obtain ⟨D, hD⟩ :=
      Conjectures.Bsd.ClosureHwKernelPatchCount.2.2 S hKF
    refine ⟨max D 2, le_max_right D 2, fun d hd => ?_⟩
    have hdD : D ≤ d := le_trans (le_max_left D 2) hd
    have hd2 : (2 : ℝ) ≤ d := le_trans (le_max_right D 2) hd
    have h := hD d hdD
    have himage_lower : Real.exp (d - 1 / 2) /
          (80 * (d + 1)) ≤
        (((patch S d).image Prod.fst).card : ℝ) := by
      have hd1 : (0 : ℝ) < 80 * (d + 1) := by
        linarith only [hd2]
      rw [div_le_iff₀ hd1]
      have hcard := card_le_two_image (S := S) (d := d)
      have hmul := mul_le_mul_of_nonneg_left hcard
        (by linarith only [hd2] : (0 : ℝ) ≤ d + 1)
      nlinarith only [h.2.2.1, hmul, hd2]
    exact ⟨himage_lower, card_le_two_image,
      fun p hp => image_prime_bounds hd2 hp⟩
  constructor
  · intro S hKF
    obtain ⟨D, hD2, hD⟩ := hmain S hKF
    have hunbounded : ∀ B : ℝ, ∃ p ∈ S, B ≤ logp p := by
      intro B
      set d : ℝ := max D (2 * B + 1) with hddef
      have hdD : D ≤ d := le_max_left D _
      have hdB : 2 * B + 1 ≤ d := le_max_right D _
      obtain ⟨himage_lower, -, hprimes⟩ := hD d hdD
      have hpos : (0 : ℝ) <
          (((patch S d).image Prod.fst).card : ℝ) := by
        have h1 : (0 : ℝ) < Real.exp (d - 1 / 2) /
            (80 * (d + 1)) := by
          apply div_pos (Real.exp_pos _)
          linarith only [hD2, hdD]
        linarith only [h1, himage_lower]
      have hcard_pos : 0 < ((patch S d).image Prod.fst).card := by
        exact_mod_cast hpos
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
      obtain ⟨hpS, hplo, -⟩ := hprimes p hp
      exact ⟨p, hpS, by linarith only [hplo, hdB]⟩
    have hinfinite : S.Infinite := by
      intro hfin
      obtain ⟨p, hpS, hpB⟩ := hunbounded
        ((∑ q ∈ hfin.toFinset, logp q) + 1)
      have hle : logp p ≤ ∑ q ∈ hfin.toFinset, logp q :=
        Finset.single_le_sum
          (fun q _ => (logp_pos q).le)
          (Set.Finite.mem_toFinset hfin |>.mpr hpS)
      linarith only [hpB, hle]
    exact ⟨hunbounded, hinfinite, D, hD2, hD⟩
  · intro S hfin hKF
    obtain ⟨D, hD2, hD⟩ := hmain S hKF
    have hunbounded : ∀ B : ℝ, ∃ p ∈ S, B ≤ logp p := by
      intro B
      set d : ℝ := max D (2 * B + 1) with hddef
      have hdD : D ≤ d := le_max_left D _
      have hdB : 2 * B + 1 ≤ d := le_max_right D _
      obtain ⟨himage_lower, -, hprimes⟩ := hD d hdD
      have hpos : (0 : ℝ) <
          (((patch S d).image Prod.fst).card : ℝ) := by
        have h1 : (0 : ℝ) < Real.exp (d - 1 / 2) /
            (80 * (d + 1)) := by
          apply div_pos (Real.exp_pos _)
          linarith only [hD2, hdD]
        linarith only [h1, himage_lower]
      have hcard_pos : 0 < ((patch S d).image Prod.fst).card := by
        exact_mod_cast hpos
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
      obtain ⟨hpS, hplo, -⟩ := hprimes p hp
      exact ⟨p, hpS, by linarith only [hplo, hdB]⟩
    obtain ⟨p, hpS, hpB⟩ := hunbounded
      ((∑ q ∈ hfin.toFinset, logp q) + 1)
    have hle : logp p ≤ ∑ q ∈ hfin.toFinset, logp q :=
      Finset.single_le_sum
        (fun q _ => (logp_pos q).le)
        (Set.Finite.mem_toFinset hfin |>.mpr hpS)
    linarith only [hpB, hle]

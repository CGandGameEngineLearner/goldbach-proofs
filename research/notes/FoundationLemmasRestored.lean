/-
Copyright (c) 2026 Goldbach proof teams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Restoring the foundation lemmas that lost their sources

The research catalogue records nine foundation lemmas of the `foundation` program as proved,
but the current tree contains no Lean file for them: their registered paths are absent, and no
generated task under `lean/Conjectures/Cuts/` carries them either. This file re-proves the
elementary ones from the frozen statements in `research/gaps.json` so that the claims again
have machine-checked proofs in the repository.

Each theorem below restates the registered statement verbatim and then proves it with
`Mathlib` only. Nothing here depends on the analytic routes; these are the bookkeeping lemmas
an analytic proof quotes when it converts error budgets, geometric phases and weighted
convolutions into inequalities.
-/
import Mathlib

namespace GoldbachResearch.Foundation

/-! ## `L-goldbach-euler-loss-unit-disc` -/

/-- The Euler factor `1 - z` never vanishes on the open unit disc. -/
theorem euler_loss_unit_disc : ∀ z : ℂ, ‖z‖ < 1 → 1 - z ≠ 0 := by
  intro z hz h
  have hz1 : z = 1 := by linear_combination -h
  rw [hz1] at hz
  simp at hz

/-! ## `L-goldbach-arc-error-budget` -/

/-- An absolute error `e` for a major-arc value together with a lower budget `-h` for the
minor part still leaves a positive total once `e + h < M`. -/
theorem arc_error_budget : ∀ M A B e h : ℝ, |A - M| ≤ e → -h ≤ B → e + h < M → 0 < A + B := by
  intro M A B e h hAM hB heh
  have hlow : M - e ≤ A := by
    have := (abs_le.mp hAM).1
    linarith
  linarith

/-! ## `L-goldbach-cyclic-alias-free` -/

/-- On the cyclic group of order `2n+1`, two representatives `a, b ≤ n` add to the middle
element `n` only in the honest integer sense. -/
theorem cyclic_alias_free : ∀ n a b : ℕ, a ≤ n → b ≤ n → ((a + b) % (2 * n + 1) = n ↔ a + b = n) := by
  intro n a b ha hb
  have hsum : a + b ≤ 2 * n := by omega
  constructor
  · intro h
    have hlt : a + b < 2 * n + 1 := by omega
    rw [Nat.mod_eq_of_lt hlt] at h
    exact h
  · intro h
    rw [h, Nat.mod_eq_of_lt (by omega : n < 2 * n + 1)]

/-! ## `L-goldbach-euler-loss-inv-loss` -/

/-- The loss in inverting `1 - z` is at most `r / (1 - r)` on the disc of radius `r < 1`. -/
theorem euler_loss_inv_loss : ∀ (z : ℂ) (r : ℝ), ‖z‖ ≤ r → r < 1 → ‖(1 - z)⁻¹ - 1‖ ≤ r / (1 - r) := by
  intro z r hzr hr
  have hr1 : (0:ℝ) < 1 - r := by linarith
  have hr0 : (0:ℝ) ≤ r := le_trans (norm_nonneg z) hzr
  have hne : (1 : ℂ) - z ≠ 0 := by
    intro h
    have hz1 : z = 1 := by linear_combination -h
    rw [hz1] at hzr
    simp at hzr
    linarith
  have hnorm : (1:ℝ) - r ≤ ‖(1:ℂ) - z‖ := by
    have h := norm_sub_norm_le (1:ℂ) z
    simp only [norm_one] at h
    linarith
  have hpos : (0:ℝ) < ‖(1:ℂ) - z‖ := lt_of_lt_of_le hr1 hnorm
  have hEq : (1 - z)⁻¹ - 1 = z * (1 - z)⁻¹ := by
    field_simp
    ring
  have hinv : ‖(1 - z)⁻¹‖ ≤ (1 - r)⁻¹ := by
    rw [norm_inv]
    exact (inv_le_inv₀ hpos hr1).mpr (by simpa using hnorm)
  rw [hEq, norm_mul]
  calc ‖z‖ * ‖(1 - z)⁻¹‖ ≤ r * (1 - r)⁻¹ := mul_le_mul hzr hinv (norm_nonneg _) hr0
    _ = r / (1 - r) := by rw [div_eq_mul_inv]

/-! ## `L-goldbach-phase-add` -/

/-- The additive character `x ↦ exp (2π i x)` is multiplicative. -/
theorem phase_add :
    (let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
     ∀ s t, E (s + t) = E s * E t) := by
  dsimp only
  intro s t
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ## `L-goldbach-euler-telescope` -/

/-- The Euler product over the first `m` factors telescopes to `(m+2)/(2(m+1))`. -/
theorem euler_telescope :
    ∀ m : ℕ,
      Finset.prod (Finset.range m) (fun j => 1 - 1 / ((j : ℝ) + 2) ^ 2) =
        ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1)) := by
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [Finset.prod_range_succ, ih]
      have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((m : ℝ) + 2) ≠ 0 := by positivity
      have h3 : ((m : ℝ) + 3) ≠ 0 := by positivity
      push_cast
      field_simp
      ring

/-! ## `L-goldbach-euler-subproduct` -/

/-- A product of numbers in `[0, 1]` is at most one.  (Stated here because `Real` is not a
`MulLeftMono` monoid: left multiplication by a negative number reverses the order.) -/
private lemma prod_le_one_of_bounds {s : Finset ℕ} {f : ℕ → ℝ}
    (h1 : ∀ i ∈ s, f i ≤ 1) (h0 : ∀ i ∈ s, 0 ≤ f i) : Finset.prod s f ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
      have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
      have hP1 : Finset.prod s f ≤ 1 :=
        ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
          (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have hP0 : 0 ≤ Finset.prod s f :=
        Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hP1)]

/-- Every subproduct of the telescoping Euler product is at least one half, because the
factors lie in `(0, 1]`. -/
theorem euler_subproduct :
    ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Finset.range m →
      (1 / 2 : ℝ) ≤ Finset.prod A (fun j => 1 - 1 / ((j : ℝ) + 2) ^ 2) := by
  intro m A hA
  set f : ℕ → ℝ := fun j => 1 - 1 / ((j : ℝ) + 2) ^ 2 with hf
  have hnonneg : ∀ j ∈ Finset.range m, 0 ≤ f j := by
    intro j _
    have h1 : (0:ℝ) < ((j : ℝ) + 2) ^ 2 := by positivity
    have h2 : 1 / ((j : ℝ) + 2) ^ 2 ≤ 1 := by
      rw [div_le_one h1]
      have : (2:ℝ) ≤ (j : ℝ) + 2 := by
        have : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      nlinarith
    simp only [hf]
    linarith
  have hle_one : ∀ j ∈ Finset.range m, f j ≤ 1 := by
    intro j _
    have h1 : (0:ℝ) < ((j : ℝ) + 2) ^ 2 := by positivity
    have h2 : (0:ℝ) ≤ 1 / ((j : ℝ) + 2) ^ 2 := by positivity
    simp only [hf]
    linarith
  have hcompl : Finset.prod (Finset.range m \ A) f ≤ 1 :=
    prod_le_one_of_bounds
      (fun i hi => hle_one i (Finset.mem_sdiff.mp hi).1)
      (fun i hi => hnonneg i (Finset.mem_sdiff.mp hi).1)
  have hsplit : Finset.prod (Finset.range m \ A) f * Finset.prod A f = Finset.prod (Finset.range m) f :=
    Finset.prod_sdiff hA
  have hApos : (0:ℝ) ≤ Finset.prod A f :=
    Finset.prod_nonneg (fun i hi => hnonneg i (hA hi))
  have hfull : (1 / 2 : ℝ) ≤ Finset.prod (Finset.range m) f := by
    rw [show Finset.prod (Finset.range m) f
          = Finset.prod (Finset.range m) (fun j => 1 - 1 / ((j : ℝ) + 2) ^ 2) from rfl]
    rw [euler_telescope m]
    have hc : (0:ℝ) < 2 * ((m : ℝ) + 1) := by
      have : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    rw [le_div_iff₀ hc]
    have hm : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  calc (1 / 2 : ℝ) ≤ Finset.prod (Finset.range m) f := hfull
    _ = Finset.prod (Finset.range m \ A) f * Finset.prod A f := by rw [hsplit]
    _ ≤ 1 * Finset.prod A f := mul_le_mul_of_nonneg_right hcompl hApos
    _ = Finset.prod A f := one_mul _

/-! ## `L-goldbach-exception-ltwo-split` -/

/-- The `ℓ²` splitting inequality for a decomposition `e + h`. -/
theorem exception_ltwo_split :
    ∀ (I : Finset ℕ) (e h : ℕ → ℝ),
      Finset.sum I (fun n => (e n + h n) ^ 2) ≤
        2 * (Finset.sum I (fun n => (e n) ^ 2) + Finset.sum I (fun n => (h n) ^ 2)) := by
  intro I e h
  calc Finset.sum I (fun n => (e n + h n) ^ 2)
      ≤ Finset.sum I (fun n => 2 * ((e n) ^ 2) + 2 * ((h n) ^ 2)) := by
        refine Finset.sum_le_sum (fun n _ => ?_)
        nlinarith [sq_nonneg (e n - h n)]
    _ = 2 * (Finset.sum I (fun n => (e n) ^ 2) + Finset.sum I (fun n => (h n) ^ 2)) := by
        rw [Finset.sum_add_distrib]
        have e1 : Finset.sum I (fun n => 2 * ((e n) ^ 2)) = 2 * Finset.sum I (fun n => (e n) ^ 2) := by
          rw [Finset.mul_sum]
        have e2 : Finset.sum I (fun n => 2 * ((h n) ^ 2)) = 2 * Finset.sum I (fun n => (h n) ^ 2) := by
          rw [Finset.mul_sum]
        rw [e1, e2, mul_add]

/-! ## `L-goldbach-exception-zero-weight` -/

/-- The log weight of a prime integer. -/
private noncomputable def primeWeight (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

/-- The primes `p ≤ n` for which `n - p` is prime as well. -/
private def pairReps (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))

private lemma primeWeight_pos {k : ℕ} (hk : Nat.Prime k) : 0 < primeWeight k := by
  have hval : primeWeight k = Real.log (k : ℝ) := by
    unfold primeWeight
    simp [hk]
  rw [hval]
  have h1 : (1 : ℝ) < (k : ℝ) := by
    have := Nat.Prime.two_le hk
    exact_mod_cast (by omega : (1 : ℕ) < k)
  exact Real.log_pos h1

private lemma primeWeight_eq_zero_iff {k : ℕ} : primeWeight k = 0 ↔ ¬ Nat.Prime k := by
  by_cases hk : Nat.Prime k
  · have hval : primeWeight k = Real.log (k : ℝ) := by
      unfold primeWeight
      simp [hk]
    have h1 : (1 : ℝ) < (k : ℝ) := by
      have := Nat.Prime.two_le hk
      exact_mod_cast (by omega : (1 : ℕ) < k)
    have hpos : 0 < Real.log (k : ℝ) := Real.log_pos h1
    rw [hval]
    constructor
    · intro h
      exact absurd h (ne_of_gt hpos)
    · intro h
      exact absurd hk h
  · have hval : primeWeight k = 0 := by
      unfold primeWeight
      simp [hk]
    exact iff_of_true hval hk

private lemma primeWeight_nonneg (k : ℕ) : 0 ≤ primeWeight k := by
  by_cases hk : Nat.Prime k
  · exact le_of_lt (primeWeight_pos hk)
  · rw [(primeWeight_eq_zero_iff).mpr hk]

/-- A target that is never a sum of two primes has zero log-weighted convolution, and
conversely. -/
theorem exception_zero_weight :
    (let reps := fun n : ℕ => (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))
     let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
     let conv := fun (u v : ℕ → ℝ) (n : ℕ) => Finset.sum (Finset.range (n + 1)) (fun k => u k * v (n - k))
     ∀ n, (reps n).card = 0 ↔ conv w w n = 0) := by
  dsimp only
  intro n
  change (pairReps n).card = 0 ↔
    Finset.sum (Finset.range (n + 1)) (fun k => primeWeight k * primeWeight (n - k)) = 0
  constructor
  · intro hcard
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hklt : k < n + 1 := Finset.mem_range.mp hk
    by_contra hne
    have hk1 : Nat.Prime k := by
      by_contra hk'
      have hz : primeWeight k = 0 := (primeWeight_eq_zero_iff).mpr hk'
      rw [hz, zero_mul] at hne
      exact hne rfl
    have hk2 : Nat.Prime (n - k) := by
      by_contra hk'
      have hz : primeWeight (n - k) = 0 := (primeWeight_eq_zero_iff).mpr hk'
      rw [hz, mul_zero] at hne
      exact hne rfl
    have hmem : k ∈ pairReps n := Finset.mem_filter.mpr ⟨hk, hk1, hk2⟩
    have hpos : 0 < (pairReps n).card := Finset.card_pos.mpr ⟨k, hmem⟩
    omega
  · intro hzero
    by_contra hcard
    have hpos : 0 < (pairReps n).card := Nat.pos_of_ne_zero hcard
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    obtain ⟨-, hpp, hpq⟩ := Finset.mem_filter.mp hp
    have hterm : 0 < primeWeight p * primeWeight (n - p) :=
      mul_pos (primeWeight_pos hpp) (primeWeight_pos hpq)
    have hnonneg : ∀ k ∈ Finset.range (n + 1), 0 ≤ primeWeight k * primeWeight (n - k) :=
      fun k _ => mul_nonneg (primeWeight_nonneg k) (primeWeight_nonneg (n - k))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
    have hmem : p ∈ Finset.range (n + 1) := (Finset.mem_filter.mp hp).1
    have hzero' := hall p hmem
    linarith

end GoldbachResearch.Foundation

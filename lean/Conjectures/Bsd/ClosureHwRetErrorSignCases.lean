import Mathlib
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- Sign cases and exact bounds for `Return.error`, the source of the
`K * ret.error` term in the cover coefficient condition of the
absorbed scalar bound behind `ClutchGameSupply`: the error is at most
`sqrt 2 + 1/10`, it is at least `eta > 0` in the `zeta = -1` case,
and it vanishes exactly in the `zeta = 1`, `cos (2 k theta_p) = -1`
case. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwRetErrorSignCases : ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (θ : Nat.Primes → ℝ), 0 ≤ L.ret.error L.d θ ∧ L.ret.error L.d θ ≤ Real.sqrt 2 + L.d.η ∧ L.ret.error L.d θ ≤ Real.sqrt 2 + 1 / 10 ∧ (L.ret.ζ = 1 → L.ret.error L.d θ = Real.sqrt (1 + Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)) ∧ L.ret.error L.d θ ≤ Real.sqrt 2) ∧ (L.ret.ζ = -1 → L.ret.error L.d θ = Real.sqrt (1 - Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)) + L.d.η ∧ L.d.η ≤ L.ret.error L.d θ ∧ 0 < L.ret.error L.d θ) ∧ (L.ret.error L.d θ = 0 → L.ret.ζ = 1 ∧ Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p) = -1) ∧ (L.ret.ζ = 1 → Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p) = -1 → L.ret.error L.d θ = 0) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ = L.ret.error L.d θ * L.cover ∧ 0 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ ≤ (Real.sqrt 2 + 1 / 10) * L.cover ∧ (∀ (S : Set Nat.Primes), L.Legal S → L.d.rank = true → L.ret.ζ = 1 ∧ L.ret.error L.d θ = Real.sqrt (1 + Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p))) := by
  intro I E _ _ L θ
  have hηpos : (0 : ℝ) < L.d.η := L.d.jitter
  have hηle : L.d.η ≤ 1 / 10 := L.d.small
  have hcos_le : Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p) ≤ 1 :=
    Real.cos_le_one _
  have hcos_ge : (-1 : ℝ) ≤ Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p) :=
    Real.neg_one_le_cos _
  have hsqrt_le : Real.sqrt
        (1 + L.ret.ζ * Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)) ≤
      Real.sqrt 2 := by
    apply Real.sqrt_le_sqrt
    rcases L.ret.sign with h | h <;> rw [h] <;> linarith only
      [hcos_le, hcos_ge]
  have herr_eq : L.ret.error L.d θ =
      Real.sqrt (1 + L.ret.ζ * Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)) +
        (1 - L.ret.ζ) / 2 * L.d.η := rfl
  have hsecond_nonneg : (0 : ℝ) ≤ (1 - L.ret.ζ) / 2 * L.d.η := by
    rcases L.ret.sign with h | h <;> rw [h] <;> norm_num
    exact hηpos.le
  have hsecond_le : (1 - L.ret.ζ) / 2 * L.d.η ≤ L.d.η := by
    rcases L.ret.sign with h | h <;> rw [h] <;> norm_num
    linarith only [hηpos]
  have herr_nonneg : (0 : ℝ) ≤ L.ret.error L.d θ := by
    rw [herr_eq]
    exact add_nonneg (Real.sqrt_nonneg _) hsecond_nonneg
  have herr_le : L.ret.error L.d θ ≤ Real.sqrt 2 + L.d.η := by
    rw [herr_eq]
    linarith only [hsqrt_le, hsecond_le]
  have herr_le' : L.ret.error L.d θ ≤ Real.sqrt 2 + 1 / 10 := by
    linarith only [herr_le, hηle]
  have hcase1 : L.ret.ζ = 1 →
      L.ret.error L.d θ =
        Real.sqrt (1 + Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)) ∧
      L.ret.error L.d θ ≤ Real.sqrt 2 := by
    intro hζ
    have heq : L.ret.error L.d θ =
        Real.sqrt (1 + Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)) := by
      rw [herr_eq, hζ]
      norm_num
    refine ⟨heq, ?_⟩
    rw [heq]
    apply Real.sqrt_le_sqrt
    linarith only [hcos_le]
  have hcase2 : L.ret.ζ = -1 →
      L.ret.error L.d θ =
        Real.sqrt (1 - Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)) +
          L.d.η ∧
      L.d.η ≤ L.ret.error L.d θ ∧ 0 < L.ret.error L.d θ := by
    intro hζ
    have heq : L.ret.error L.d θ =
        Real.sqrt (1 - Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)) +
          L.d.η := by
      rw [herr_eq, hζ]
      norm_num
      ring
    refine ⟨heq, ?_, ?_⟩ <;> rw [heq] <;>
      linarith only [Real.sqrt_nonneg
        (1 - Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)), hηpos]
  have hzero : L.ret.error L.d θ = 0 →
      L.ret.ζ = 1 ∧ Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p) = -1 := by
    intro h0
    rcases L.ret.sign with hζ | hζ
    · refine ⟨hζ, ?_⟩
      have heq := (hcase1 hζ).1
      rw [h0] at heq
      have harg : (0 : ℝ) ≤
          1 + Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p) := by
        linarith only [hcos_ge]
      have hsq := Real.sq_sqrt harg
      rw [← heq] at hsq
      norm_num at hsq
      linarith only [hsq]
    · have hpos := (hcase2 hζ).2.2
      linarith only [h0, hpos]
  have hzero' : L.ret.ζ = 1 →
      Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p) = -1 →
      L.ret.error L.d θ = 0 := by
    intro hζ hcos
    rw [(hcase1 hζ).1, hcos]
    norm_num
  have hcover_nonneg : (0 : ℝ) ≤ L.cover :=
    (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).1
  have hlayout_eq : layoutError L θ = L.ret.error L.d θ * L.cover := rfl
  have hlayout_nonneg : (0 : ℝ) ≤ layoutError L θ :=
    (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).2.1
  have hlayout_le : layoutError L θ ≤
      (Real.sqrt 2 + 1 / 10) * L.cover := by
    rw [hlayout_eq]
    exact mul_le_mul_of_nonneg_right herr_le' hcover_nonneg
  have hrank : ∀ (S : Set Nat.Primes), L.Legal S → L.d.rank = true →
      L.ret.ζ = 1 ∧ L.ret.error L.d θ =
        Real.sqrt (1 + Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)) := by
    intro S hL hrank
    have hζ : L.ret.ζ = 1 := (hL.rank hrank).1
    exact ⟨hζ, (hcase1 hζ).1⟩
  exact ⟨herr_nonneg, herr_le, herr_le', hcase1, hcase2, hzero, hzero',
    hlayout_eq, hlayout_nonneg, hlayout_le, hrank⟩

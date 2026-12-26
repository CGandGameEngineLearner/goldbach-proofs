import Mathlib
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- Downstream necessary conditions from `Budgets` in the scalar bound
behind `ClutchGameSupply`: a `Budgets` witness gives one `K >= 1`
that works for both colors and every legal layout, and that `K` must
exceed the reward excess divided by `cost + layoutError` for every
such layout.  This is the uniformity that per-layout large-`K`
absorption does not provide. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwBudgetsNecessaryKAux

lemma fee_pos (d : Recipe) : 0 < d.fee := by
  unfold Recipe.fee
  split
  · exact pow_pos d.jitter 2
  · norm_num

lemma slot_cost_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.cost d := by
  unfold Strip.cost
  have h := Conjectures.Bsd.ClosureHwClutchScalarKmono.1 q d
  have hN : (0 : ℝ) ≤ d.N := Nat.cast_nonneg _
  have hdiag : (0 : ℝ) ≤ (d.N : ℝ) * q.diag d :=
    mul_nonneg hN h.2.2.2.2.1
  linarith only [hdiag, h.2.2.2.2.2, (fee_pos d).le]

lemma slot_cost_pos (q : Strip) (d : Recipe) : 0 < q.cost d := by
  unfold Strip.cost
  have h := Conjectures.Bsd.ClosureHwClutchScalarKmono.1 q d
  have hN : (0 : ℝ) ≤ d.N := Nat.cast_nonneg _
  have hdiag : (0 : ℝ) ≤ (d.N : ℝ) * q.diag d :=
    mul_nonneg hN h.2.2.2.2.1
  linarith only [hdiag, h.2.2.2.2.2, fee_pos d]

lemma cost_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) : 0 ≤ L.cost := by
  unfold Layout.cost
  exact Finset.sum_nonneg fun i _ => slot_cost_nonneg (L.slot i) L.d

lemma cost_pos {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) [Nonempty I] : 0 < L.cost := by
  obtain ⟨i0⟩ := ‹Nonempty I›
  unfold Layout.cost
  refine Finset.sum_pos (fun i _ => slot_cost_pos (L.slot i) L.d) ?_
  exact ⟨(i0, false), Finset.mem_univ _⟩

end ClosureHwBudgetsNecessaryKAux

open ClosureHwBudgetsNecessaryKAux in
theorem Conjectures.Bsd.ClosureHwBudgetsNecessaryK : ∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (r : ℝ), OAI.NumberTheory.RankCircuits.Assembly.Budgets S θ χ r → ∀ G : OAI.NumberTheory.RankCircuits.Assembly.Gear r, ∃ (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (K : ℝ), 1 ≤ K ∧ OAI.NumberTheory.RankCircuits.Assembly.Budget G R Conjectures.Bsd.SeedTests.Window.clear K ∧ OAI.NumberTheory.RankCircuits.Assembly.Budget G R χ K ∧ ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (L.d.rank = true → χ = Conjectures.Bsd.SeedTests.Window.clear) → L.Bound G R χ K ∧ L.Bound G R Conjectures.Bsd.SeedTests.Window.clear K ∧ L.reward R χ - L.cover - G.charge * (1 + 30 / (L.d.N : ℝ)) + L.debit G ≤ K * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ∧ 0 ≤ L.cost ∧ 0 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ ∧ ([Nonempty I] → 0 < L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ ∧ (L.reward R χ - L.cover - G.charge * (1 + 30 / (L.d.N : ℝ)) + L.debit G) / (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ K) ∧ (∀ K' : ℝ, K ≤ K' → L.Bound G R χ K') := by
  intro S θ χ r hbudgets G
  obtain ⟨R, K, hK1, hclear, hχ⟩ := hbudgets G
  refine ⟨R, K, hK1, hclear, hχ, fun {I E} _ _ L hL hχcond => ?_⟩
  have hbound : L.Bound G R χ K := hχ L hL hχcond
  have hbound_clear : L.Bound G R clear K :=
    hclear L hL (fun _ => rfl)
  have herr0 : (0 : ℝ) ≤ layoutError L θ :=
    (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).2.1
  have hcost0 : (0 : ℝ) ≤ L.cost := cost_nonneg L
  have hnecessary : L.reward R χ - L.cover -
        G.charge * (1 + 30 / (L.d.N : ℝ)) + L.debit G ≤
      K * (L.cost + layoutError L θ) := by
    have h := hbound
    unfold Layout.Bound at h
    have heq : L.ret.error L.d θ * L.cover = layoutError L θ := rfl
    rw [heq] at h
    linarith only [h]
  refine ⟨hbound, hbound_clear, hnecessary, hcost0, herr0, ?_, ?_⟩
  · intro hI
    have hpos : 0 < L.cost + layoutError L θ := by
      have hc := @cost_pos I E _ _ L hI
      linarith only [hc, herr0]
    refine ⟨hpos, ?_⟩
    rw [div_le_iff₀ hpos]
    linarith only [hnecessary]
  · intro K' hKK
    unfold Layout.Bound at hbound ⊢
    have heq : L.ret.error L.d θ * L.cover = layoutError L θ := rfl
    rw [heq] at hbound ⊢
    have hcoeff : (0 : ℝ) ≤ L.cost + layoutError L θ := by
      linarith only [hcost0, herr0]
    have hmul := mul_le_mul_of_nonneg_right hKK hcoeff
    linarith only [hbound, hmul]

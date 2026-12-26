import Mathlib
import Conjectures.Bsd.ClosureHwBadPairDiagAbsorption
import Conjectures.Bsd.ClosureHwDiagBlemishTaxFactor
import Conjectures.Bsd.ClosureHwCoverDebitAggregate
import Conjectures.Bsd.ClosureHwGearGainBracketUpper
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- Conditional uniform assembly for one gear in the scalar bound
behind `ClutchGameSupply`: layout-independent cover and
layoutBlemish-coefficient ratio bounds against
`cost + layoutError` give a single `K` (depending only on the
ratio constants) with `Budget` for both colors.  The ratio
hypotheses themselves are not proved here. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwUniformBudgetsAssemblyAux

lemma debit_le {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (S : Set Nat.Primes) (hL : L.Legal S)
    {r : ℝ} (G : Gear r) (hr : 0 < r) (hg : G.g ≤ r)
    (hr_le : r ≤ 31250) :
    L.debit G ≤ L.cover / 4 + G.charge / 4 := by
  obtain ⟨hA2, hmass_le, -⟩ :=
    Conjectures.Bsd.ClosureHwCoverDebitAggregate.1 L S hL
  set A : ℝ := ∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
    (L.slot (i, false)).ℓ with hAdef
  have hA_nonneg : (0 : ℝ) ≤ A := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hb : (0 : ℝ) < (L.slot (i, false)).b :=
      lt_of_lt_of_le zero_lt_one (L.slot (i, false)).bank_one
    exact mul_nonneg (mul_nonneg (L.slot (i, false)).weight.le hb.le)
      (L.slot (i, false)).pos.le
  have hcharge_ge : 2 * r ≤ G.charge :=
    (Conjectures.Bsd.ClosureHwGearGainBracketUpper.2 G hr).2.2.2.1
  have hg_sq : G.g ^ 2 / 62500 ≤ G.charge / 4 := by
    have h1 : G.g ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ G.hg.le hg 2
    have h2 : r ^ 2 ≤ 31250 * r := by
      calc r ^ 2 = r * r := by ring
        _ ≤ 31250 * r := mul_le_mul_of_nonneg_right hr_le hr.le
    linarith only [h1, h2, hcharge_ge]
  have hmass_eq : L.mass = ∑ j, (L.slot j).mass := rfl
  have hdebit_le : L.debit G ≤ G.g * A / 250 := by
    unfold Layout.debit
    by_cases hrank : L.d.rank = true
    · rw [if_pos hrank]
      have hN : (1 : ℝ) ≤ L.d.N := L.d.casts
      have hcoeff : (2 : ℝ) - 2 / L.d.N ≤ 2 := by
        have h : (0 : ℝ) ≤ 2 / (L.d.N : ℝ) := by positivity
        linarith only [h]
      have hmass_nonneg : (0 : ℝ) ≤ L.mass :=
        (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L
          (fun _ => 0)).2.2.1
      have h1 : (2 - 2 / (L.d.N : ℝ)) * G.g * L.mass ≤
          2 * G.g * (A / 500) := by
        have hstep : (2 - 2 / (L.d.N : ℝ)) * G.g * L.mass ≤
            2 * G.g * L.mass := by
          have h := mul_le_mul_of_nonneg_right hcoeff
            (mul_nonneg G.hg.le hmass_nonneg)
          linarith only [h]
        have hstep2 : 2 * G.g * L.mass ≤ 2 * G.g * (A / 500) := by
          have h := mul_le_mul_of_nonneg_left
            (show L.mass ≤ A / 500 by
              rw [hmass_eq]; exact hmass_le)
            (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) G.hg.le)
          linarith only [h]
        linarith only [hstep, hstep2]
      linarith only [h1]
    · have hrank' : L.d.rank = false := by
        cases h : L.d.rank with
        | false => rfl
        | true => exact absurd h hrank
      rw [if_neg (by simp [hrank'])]
      have h : (0 : ℝ) ≤ G.g * A / 250 :=
        div_nonneg (mul_nonneg G.hg.le hA_nonneg) (by norm_num)
      exact h
  have hyoung : G.g * A / 250 ≤ L.cover / 4 + G.g ^ 2 / 62500 := by
    have hsq : (0 : ℝ) ≤ (A / 2 - G.g / 250) ^ 2 := sq_nonneg _
    nlinarith only [hsq, hA2]
  linarith only [hdebit_le, hyoung, hg_sq]

end ClosureHwUniformBudgetsAssemblyAux

open ClosureHwUniformBudgetsAssemblyAux in
theorem Conjectures.Bsd.ClosureHwUniformBudgetsAssembly : ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → G.g ≤ r → r ≤ 31250 → ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → (∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → L.cover ≤ A * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ)) → (∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ B * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ)) → ∃ K : ℝ, 1 ≤ K ∧ K ≤ 1 + 4 * C * A + B + A / 4 ∧ OAI.NumberTheory.RankCircuits.Assembly.Budget G R Conjectures.Bsd.SeedTests.Window.clear K ∧ OAI.NumberTheory.RankCircuits.Assembly.Budget G R χ K := by
  intro S hKF
  obtain ⟨C, hC, hθ⟩ :=
    Conjectures.Bsd.ClosureHwBadPairDiagAbsorption S hKF
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hlay⟩ := hθ θ
  refine ⟨R, hgauss, fun {r} G χ hr hg hr_le A B hA hB
    hcover_ratio hlb_ratio => ?_⟩
  set K : ℝ := 1 + 4 * C * A + B + A / 4 with hKdef
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hKdef]
    have h1 : (0 : ℝ) ≤ 4 * C * A := by positivity
    linarith only [h1, hB, hA]
  have hbound : ∀ (χ' : Color), Budget G R χ' K := by
    intro χ' I E _ _ L hL _
    letI : DecidableEq I := Classical.decEq I
    have hreward := (hlay L hL χ').2.1
    have hdiag_sq := (Conjectures.Bsd.ClosureHwDiagBlemishTaxFactor.2
      L).2.1
    have hcoeff_nonneg : (0 : ℝ) ≤
        2 * C + 2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
          Real.log 2 := by
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : (0 : ℝ) ≤ 2 * C *
          Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2 :=
        div_nonneg (by positivity) hlog2.le
      linarith only [hC, h1]
    have hlb_term : (2 * C + 2 * C *
        Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2) *
        (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
        B * (L.cost + layoutError L θ) := by
      have h1 : (2 * C + 2 * C *
          Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2) *
          (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
          (2 * C + 2 * C *
            Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
              Real.log 2) *
            (((Finset.univ : Finset (I × Bool)).card : ℝ) *
              (((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
                (32 * Real.log 20)) * layoutBlemish L)) :=
        mul_le_mul_of_nonneg_left hdiag_sq hcoeff_nonneg
      have h2 := hlb_ratio L hL
      have heq : (2 * C + 2 * C *
          Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2) *
          (((Finset.univ : Finset (I × Bool)).card : ℝ) *
            (((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
              (32 * Real.log 20)) * layoutBlemish L)) =
          (2 * C + 2 * C *
            Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2) *
            ((Finset.univ : Finset (I × Bool)).card : ℝ) *
            ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
              (32 * Real.log 20)) * layoutBlemish L := by ring
      linarith only [h1, h2, heq]
    have hcover0 : (0 : ℝ) ≤ L.cover :=
      (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).1
    have hcover_term : 4 * C * L.cover ≤
        4 * C * A * (L.cost + layoutError L θ) := by
      have h := hcover_ratio L hL
      have hmul := mul_le_mul_of_nonneg_left h
        (show (0 : ℝ) ≤ 4 * C by linarith only [hC])
      linarith only [hmul]
    have hdebit := debit_le L S hL G hr hg hr_le
    have hcharge_ge : 2 * r ≤ G.charge :=
      (Conjectures.Bsd.ClosureHwGearGainBracketUpper.2 G hr).2.2.2.1
    have hcharge_pos : (0 : ℝ) < G.charge := by
      linarith only [hcharge_ge, hr]
    have hN : (1 : ℝ) ≤ L.d.N := L.d.casts
    have hcharge_term : G.charge ≤
        G.charge * (1 + 30 / (L.d.N : ℝ)) := by
      have h : (0 : ℝ) ≤ G.charge * (30 / (L.d.N : ℝ)) :=
        mul_nonneg hcharge_pos.le
          (div_nonneg (by norm_num) (Nat.cast_nonneg _))
      linarith only [h]
    have hcover_debit : L.cover / 4 ≤
        (A / 4) * (L.cost + layoutError L θ) := by
      have h := hcover_ratio L hL
      have hmul := mul_le_mul_of_nonneg_left h
        (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      have heq : (1 / 4 : ℝ) * (A * (L.cost + layoutError L θ)) =
          (A / 4) * (L.cost + layoutError L θ) := by ring
      linarith only [hmul, heq]
    have hcost_err_nonneg : (0 : ℝ) ≤ L.cost + layoutError L θ := by
      have hcost : (0 : ℝ) ≤ L.cost := by
        unfold Layout.cost
        refine Finset.sum_nonneg fun j _ => ?_
        unfold Strip.cost
        have h := Conjectures.Bsd.ClosureHwClutchScalarKmono.1
          (L.slot j) L.d
        have hN' : (0 : ℝ) ≤ L.d.N := Nat.cast_nonneg _
        have hdiag : (0 : ℝ) ≤ (L.d.N : ℝ) * (L.slot j).diag L.d :=
          mul_nonneg hN' h.2.2.2.2.1
        have hfee : (0 : ℝ) ≤ L.d.fee := by
          unfold Recipe.fee
          split
          · exact (pow_pos L.d.jitter 2).le
          · norm_num
        linarith only [hdiag, h.2.2.2.2.2, hfee]
      have herr0 : (0 : ℝ) ≤ layoutError L θ :=
        (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).2.1
      linarith only [hcost, herr0]
    have hAE_nonneg : (0 : ℝ) ≤
        (A / 4) * (L.cost + layoutError L θ) :=
      mul_nonneg (by linarith only [hA]) hcost_err_nonneg
    unfold Layout.Bound
    have heq : L.ret.error L.d θ * L.cover = layoutError L θ := rfl
    rw [heq, hKdef]
    nlinarith only [hreward, hlb_term, hcover_term, hdebit,
      hcharge_term, hcover_debit, hcover0, hcharge_pos,
      hcost_err_nonneg, hAE_nonneg]
  exact ⟨K, hK1, le_refl K, hbound clear, hbound χ⟩

import Mathlib
import Conjectures.Bsd.ClosureHwPairDiagCostReward
import Conjectures.Bsd.ClosureHwCardFeeCostTradeoff
import Conjectures.Bsd.ClosureHwBadPairBandSqrtp
import Conjectures.Bsd.ClosureHwCoverCostSharpSqrtp
import Conjectures.Bsd.ClosureHwBadPairDecomposition

/- Pair-factor / N frontier: the diag sum obeys both the
pair-factor bound `pairFactor * (cost / N)` and the fee bound
`cost^2 / (N fee)`, hence also their geometric mean, which
halves the card exponent at the price of `cost^(3/2)`.  In
the joint assembly the constant
`K = 8 C exp (1/20) sqrt p / (N log 200) +
(2 C + 4 C sqrt p / log 2) pairFactor / N`
(the sharp cover bound removes the `logp` factor from the
earlier assembly) is at most
`8 C exp (1/20) / log 200 + 2 C + 4 C / log 2` once
`sqrt p <= N` and `pairFactor * (1 + sqrt p) <= N`:
large `N` absorbs both the `sqrt p` and the card factor.
Outside that regime `K` still depends on `p`, card and `N`;
uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwPairfactorNFrontier :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * (L.cost / (L.d.N : ℝ)) ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee) ∧ ((∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2) ^ 2 ≤ ((((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * (L.cost / (L.d.N : ℝ))) * (L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee)) ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ Real.sqrt (((((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * (L.cost / (L.d.N : ℝ))) * (L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee))) ∧ ((((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ (L.d.N : ℝ) → (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ L.cost)) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ∧ L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * Real.sqrt (((((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * (L.cost / (L.d.N : ℝ))) * (L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee))) ∧ L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee)) ∧ L.reward R χ ≤ (8 * C * Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) / ((L.d.N : ℝ) * Real.log 200) + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) / (L.d.N : ℝ)) * L.cost ∧ (Real.sqrt (L.ret.p.val : ℝ) ≤ (L.d.N : ℝ) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * (1 + Real.sqrt (L.ret.p.val : ℝ)) ≤ (L.d.N : ℝ) → L.reward R χ ≤ (8 * C * Real.exp (1 / 20) / Real.log 200 + (2 * C + 4 * C / Real.log 2)) * L.cost)) := by
  refine ⟨?_, ?_⟩
  · intro I E _ _ S L hL
    obtain ⟨-, hpair, -, -, -⟩ :=
      Conjectures.Bsd.ClosureHwPairDiagCostReward.1 L hL
    obtain ⟨-, -, -, -, -, -, hfee, -, -⟩ :=
      Conjectures.Bsd.ClosureHwCardFeeCostTradeoff.1 L
    set D : ℝ := (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 with hDdef
    set PF : ℝ := ((Finset.univ : Finset I).card : ℝ) *
      ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
        (1 + Real.exp (-L.ret.gap))) with hPFdef
    have hD_nonneg : (0 : ℝ) ≤ D := sq_nonneg _
    have hA_nonneg : (0 : ℝ) ≤ PF * (L.cost / (L.d.N : ℝ)) :=
      hD_nonneg.trans hpair
    have hB_nonneg : (0 : ℝ) ≤ L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee) :=
      hD_nonneg.trans hfee
    have hgeo : D ≤ Real.sqrt ((PF * (L.cost / (L.d.N : ℝ))) *
        (L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee))) := by
      have hsq : D ^ 2 ≤ (PF * (L.cost / (L.d.N : ℝ))) *
          (L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee)) := by
        rw [pow_two]
        exact mul_le_mul hpair hfee hD_nonneg hA_nonneg
      calc D = Real.sqrt (D ^ 2) := (Real.sqrt_sq hD_nonneg).symm
        _ ≤ Real.sqrt ((PF * (L.cost / (L.d.N : ℝ))) *
              (L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee))) :=
            Real.sqrt_le_sqrt hsq
    refine ⟨hpair, hfee, ?_, hgeo, ?_⟩
    · have h := mul_le_mul hpair hfee hD_nonneg hA_nonneg
      rwa [← pow_two] at h
    · intro hN
      have hcost_nonneg : (0 : ℝ) ≤ L.cost := by
        have hNpos' : (0 : ℝ) < L.d.N := by
          have h := L.d.casts
          linarith only [h]
        have hdiag_sum := (Conjectures.Bsd.ClosureHwPairDiagCostReward.1
          L hL).1
        have hsum_nonneg : (0 : ℝ) ≤ ∑ j, (L.slot j).diag L.d :=
          Finset.sum_nonneg fun j _ =>
            ClosureHwBadPairDecompositionAux.diag_nonneg _ _
        have hdiv_nonneg : (0 : ℝ) ≤ L.cost / (L.d.N : ℝ) :=
          hsum_nonneg.trans hdiag_sum
        have hmul := mul_nonneg hdiv_nonneg hNpos'.le
        rwa [div_mul_cancel₀ _ hNpos'.ne'] at hmul
      have hNpos : (0 : ℝ) < L.d.N := by
        have h := L.d.casts
        linarith only [h]
      calc D ≤ PF * (L.cost / (L.d.N : ℝ)) := hpair
        _ ≤ (L.d.N : ℝ) * (L.cost / (L.d.N : ℝ)) :=
            mul_le_mul_of_nonneg_right hN
              (div_nonneg hcost_nonneg hNpos.le)
        _ = L.cost := by field_simp [hNpos.ne']
  · intro S hKF
    obtain ⟨C, hC, hθ⟩ :=
      Conjectures.Bsd.ClosureHwBadPairBandSqrtp S hKF
    refine ⟨C, hC, fun θ => ?_⟩
    obtain ⟨R, hgauss, hlay⟩ := hθ θ
    refine ⟨R, hgauss, ?_⟩
    intro I E _ _ _ L hL χ
    obtain ⟨-, hreward_diag, -, -, -, -⟩ := hlay L hL χ
    have hcover_sharp : L.cover ≤
        (2 * Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) /
          ((L.d.N : ℝ) * Real.log 200)) * L.cost :=
      (Conjectures.Bsd.ClosureHwCoverCostSharpSqrtp L S hL).2.1
    set PF : ℝ := ((Finset.univ : Finset I).card : ℝ) *
      ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
        (1 + Real.exp (-L.ret.gap))) with hPFdef
    set COEF : ℝ := 2 * C + 4 * C *
      Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 with hCOEFdef
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog200 : (0 : ℝ) < Real.log 200 :=
      Real.log_pos (by norm_num)
    have hlogp : (0 : ℝ) < logp L.ret.p := logp_pos L.ret.p
    have hs_pos : (0 : ℝ) < Real.sqrt (L.ret.p.val : ℝ) := by
      apply Real.sqrt_pos.mpr
      exact_mod_cast L.ret.p.property.pos
    have hNpos : (0 : ℝ) < L.d.N := by
      have h := L.d.casts
      linarith only [h]
    have hPF_nonneg : (0 : ℝ) ≤ PF := by
      rw [hPFdef]
      apply mul_nonneg (Nat.cast_nonneg _)
      apply div_nonneg (sq_nonneg _)
      have he := Real.exp_pos (-L.ret.gap)
      linarith only [he]
    have hCOEF_nonneg : (0 : ℝ) ≤ COEF := by
      rw [hCOEFdef]
      have h1 : (0 : ℝ) ≤ 4 * C *
          Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 :=
        div_nonneg (by positivity) hlog2.le
      linarith only [hC, h1]
    obtain ⟨-, hpair, -, -, -⟩ :=
      Conjectures.Bsd.ClosureHwPairDiagCostReward.1 L hL
    obtain ⟨-, -, -, -, -, -, hfee, -, -⟩ :=
      Conjectures.Bsd.ClosureHwCardFeeCostTradeoff.1 L
    have hD_nonneg : (0 : ℝ) ≤
        (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := sq_nonneg _
    have hgeo : (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
        Real.sqrt ((PF * (L.cost / (L.d.N : ℝ))) *
          (L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee))) := by
      have hsq : ((∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2) ^ 2 ≤
          (PF * (L.cost / (L.d.N : ℝ))) *
            (L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee)) := by
        rw [pow_two]
        exact mul_le_mul hpair hfee hD_nonneg
          (hD_nonneg.trans hpair)
      calc (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2
          = Real.sqrt (((∑ j,
              Real.sqrt ((L.slot j).diag L.d)) ^ 2) ^ 2) :=
            (Real.sqrt_sq hD_nonneg).symm
        _ ≤ Real.sqrt ((PF * (L.cost / (L.d.N : ℝ))) *
              (L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee))) :=
            Real.sqrt_le_sqrt hsq
    have hcost_nonneg : (0 : ℝ) ≤ L.cost := by
      have hdiag_sum := (Conjectures.Bsd.ClosureHwPairDiagCostReward.1
        L hL).1
      have hsum_nonneg : (0 : ℝ) ≤ ∑ j, (L.slot j).diag L.d :=
        Finset.sum_nonneg fun j _ =>
          ClosureHwBadPairDecompositionAux.diag_nonneg _ _
      have hdiv_nonneg : (0 : ℝ) ≤ L.cost / (L.d.N : ℝ) :=
        hsum_nonneg.trans hdiag_sum
      have hmul := mul_nonneg hdiv_nonneg hNpos.le
      rwa [div_mul_cancel₀ _ hNpos.ne'] at hmul
    have hKcost : L.reward R χ ≤
        (8 * C * Real.exp (1 / 20) *
          Real.sqrt (L.ret.p.val : ℝ) /
          ((L.d.N : ℝ) * Real.log 200) +
          COEF * PF / (L.d.N : ℝ)) * L.cost := by
      have hcover_term : 4 * C * L.cover ≤
          (8 * C * Real.exp (1 / 20) *
            Real.sqrt (L.ret.p.val : ℝ) /
            ((L.d.N : ℝ) * Real.log 200)) * L.cost := by
        have h := mul_le_mul_of_nonneg_left hcover_sharp
          (by linarith only [hC] : (0 : ℝ) ≤ 4 * C)
        refine h.trans_eq ?_
        ring
      have hdiag_term : COEF *
            (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
          (COEF * PF / (L.d.N : ℝ)) * L.cost := by
        have h := mul_le_mul_of_nonneg_left hpair hCOEF_nonneg
        refine h.trans_eq ?_
        ring
      calc L.reward R χ
          ≤ 4 * C * L.cover + COEF *
              (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 :=
            hreward_diag
        _ ≤ (8 * C * Real.exp (1 / 20) *
              Real.sqrt (L.ret.p.val : ℝ) /
              ((L.d.N : ℝ) * Real.log 200)) * L.cost +
              (COEF * PF / (L.d.N : ℝ)) * L.cost :=
            by linarith only [hcover_term, hdiag_term]
        _ = (8 * C * Real.exp (1 / 20) *
              Real.sqrt (L.ret.p.val : ℝ) /
              ((L.d.N : ℝ) * Real.log 200) +
              COEF * PF / (L.d.N : ℝ)) * L.cost := by ring
    refine ⟨hreward_diag, ?_, ?_, hKcost, ?_⟩
    · calc L.reward R χ
          ≤ 4 * C * L.cover + COEF *
              (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 :=
            hreward_diag
        _ ≤ 4 * C * L.cover + COEF *
              Real.sqrt ((PF * (L.cost / (L.d.N : ℝ))) *
                (L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee))) := by
            have h := mul_le_mul_of_nonneg_left hgeo hCOEF_nonneg
            linarith only [h]
    · calc L.reward R χ
          ≤ 4 * C * L.cover + COEF *
              (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 :=
            hreward_diag
        _ ≤ 4 * C * L.cover + COEF *
              (L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee)) := by
            have h := mul_le_mul_of_nonneg_left hfee hCOEF_nonneg
            linarith only [h]
    · rintro ⟨hN1, hN2⟩
      have hK_le : 8 * C * Real.exp (1 / 20) *
            Real.sqrt (L.ret.p.val : ℝ) /
            ((L.d.N : ℝ) * Real.log 200) +
            COEF * PF / (L.d.N : ℝ) ≤
          8 * C * Real.exp (1 / 20) / Real.log 200 +
            (2 * C + 4 * C / Real.log 2) := by
        have hterm1 : 8 * C * Real.exp (1 / 20) *
              Real.sqrt (L.ret.p.val : ℝ) /
              ((L.d.N : ℝ) * Real.log 200) ≤
            8 * C * Real.exp (1 / 20) / Real.log 200 := by
          rw [div_le_div_iff₀
            (mul_pos hNpos hlog200) hlog200]
          have h1 := mul_le_mul_of_nonneg_left hN1
            (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8)
              hC.le) (Real.exp_pos (1 / 20 : ℝ)).le)
          have h2 := mul_le_mul_of_nonneg_right h1 hlog200.le
          nlinarith only [h2]
        have hterm2 : COEF * PF / (L.d.N : ℝ) ≤
            2 * C + 4 * C / Real.log 2 := by
          rw [div_le_iff₀ hNpos]
          have hcoef_le : COEF ≤ (2 * C + 4 * C / Real.log 2) *
              (1 + Real.sqrt (L.ret.p.val : ℝ)) := by
            have hs := hs_pos.le
            have h3 : (0 : ℝ) ≤ 4 * C / Real.log 2 :=
              div_nonneg (by linarith only [hC]) hlog2.le
            have h4 : (0 : ℝ) ≤ 2 * C *
                Real.sqrt (L.ret.p.val : ℝ) :=
              mul_nonneg (by linarith only [hC]) hs
            have hexp : (2 * C + 4 * C / Real.log 2) *
                (1 + Real.sqrt (L.ret.p.val : ℝ)) =
                COEF + (4 * C / Real.log 2 + 2 * C *
                  Real.sqrt (L.ret.p.val : ℝ)) := by
              rw [hCOEFdef]
              ring
            rw [hexp]
            linarith only [h3, h4]
          calc COEF * PF
              ≤ ((2 * C + 4 * C / Real.log 2) *
                  (1 + Real.sqrt (L.ret.p.val : ℝ))) * PF :=
                mul_le_mul_of_nonneg_right hcoef_le hPF_nonneg
            _ = (2 * C + 4 * C / Real.log 2) *
                  (PF * (1 + Real.sqrt (L.ret.p.val : ℝ))) := by ring
            _ ≤ (2 * C + 4 * C / Real.log 2) * (L.d.N : ℝ) :=
                mul_le_mul_of_nonneg_left hN2
                  (add_nonneg (by linarith only [hC])
                    (div_nonneg (by linarith only [hC]) hlog2.le))
        linarith only [hterm1, hterm2]
      calc L.reward R χ
          ≤ (8 * C * Real.exp (1 / 20) *
              Real.sqrt (L.ret.p.val : ℝ) /
              ((L.d.N : ℝ) * Real.log 200) +
              COEF * PF / (L.d.N : ℝ)) * L.cost := hKcost
        _ ≤ (8 * C * Real.exp (1 / 20) / Real.log 200 +
              (2 * C + 4 * C / Real.log 2)) * L.cost :=
            mul_le_mul_of_nonneg_right hK_le hcost_nonneg

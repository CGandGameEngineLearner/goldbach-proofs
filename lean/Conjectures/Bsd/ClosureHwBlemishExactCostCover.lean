import Mathlib
import Conjectures.Bsd.ClosureHwStripMomentMass
import Conjectures.Bsd.ClosureHwBlemishBuylossAbsorption
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- Exact blemish formula with cost and cover comparison for the
two-color scalar bound behind `ClutchGameSupply`.  A single slot has
`blemish = 64 (m b)^2 (1 - exp (-ell)) log (2 / ell)` exactly, at most
`64 diag` and `64 cost`, with `diag, lin >= 0`, `cost > 0` and
`cost = N diag + lin + fee`.  Hence `layoutBlemish` is the sum of the
exact per-slot formulas and at most `64 * L.cost`, so the LedgerCert
`K * layoutBlemish` budget is controlled by the Bound `K * cost`
budget up to factor 64; `cover` contains at least the diagonal sum of
`(m b)^2 ell (1 - exp (-ell))`.  The missing uniform
cover/layoutBlemish ratio is therefore exactly the per-slot factor
`ell / (64 log (2 / ell))`: small `ell` must be absorbed by the
`exp (|dx| / 2)` factor in cover cross terms or by `taxLog` in cost. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwBlemishExactCostCoverAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by linarith [q.bank, q.clip]

lemma fee_pos (d : Recipe) : 0 < d.fee := by
  by_cases h : d.rank = true
  · unfold Recipe.fee
    rw [if_pos h]
    exact pow_pos d.jitter 2
  · unfold Recipe.fee
    rw [if_neg h]
    norm_num

lemma blemish_exact (q : Strip) :
    blemish q = 64 * (q.m * q.b) ^ 2 * (1 - Real.exp (-q.ℓ)) *
      Real.log (2 / q.ℓ) := by
  have hamp2 : q.amp ^ 2 = 64 * (q.m * q.b) ^ 2 * Real.exp q.x := by
    unfold Strip.amp Strip.s
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Real.exp_pos q.x).le]
    ring
  have hinv : invWidth q = (Real.exp q.x)⁻¹ * (1 - Real.exp (-q.ℓ)) := by
    unfold invWidth Strip.s
    rw [Real.exp_add, mul_inv_rev]
    simp only [Real.exp_neg]
    ring
  have hprod : q.amp * hor q =
      64 * (q.m * q.b) ^ 2 * (1 - Real.exp (-q.ℓ)) := by
    unfold hor
    rw [hinv, ← mul_assoc, ← sq, hamp2]
    field_simp
  unfold blemish
  rw [hprod]

lemma diag_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.diag d := by
  have htax : 0 ≤ q.taxLog d := by
    unfold Strip.taxLog
    apply Real.log_nonneg
    rw [le_div_iff₀ (mul_pos d.jitter q.pos)]
    have h1 : d.η * q.ℓ ≤ 1 / 100 := by
      calc d.η * q.ℓ ≤ (1 / 10) * (1 / 10) :=
            mul_le_mul d.small q.short q.pos.le (by norm_num)
        _ = 1 / 100 := by norm_num
    have h2 : (2 : ℝ) ≤ 2 * (d.N : ℝ) := by linarith [d.casts]
    linarith only [h1, h2]
  unfold Strip.diag
  exact mul_nonneg (mul_nonneg q.pos.le (sq_nonneg _)) htax

lemma lin_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.lin d := by
  unfold Strip.lin Strip.tail
  have hb := strip_b_pos q
  have hN : (0 : ℝ) ≤ d.N := by linarith [d.casts]
  refine mul_nonneg (mul_nonneg (mul_nonneg q.pos.le q.weight.le) hb.le) ?_
  refine add_nonneg (add_nonneg (div_nonneg hb.le hN) ?_) (Real.sqrt_nonneg _)
  exact inv_nonneg.mpr (pow_nonneg (by linarith [q.clip]) 2)

lemma cost_eq (q : Strip) (d : Recipe) :
    q.cost d = (d.N : ℝ) * q.diag d + q.lin d + d.fee := rfl

lemma diag_le_cost (q : Strip) (d : Recipe) : q.diag d ≤ q.cost d := by
  rw [cost_eq]
  have h1 : q.diag d ≤ (d.N : ℝ) * q.diag d := by
    calc q.diag d = 1 * q.diag d := by ring
      _ ≤ (d.N : ℝ) * q.diag d :=
          mul_le_mul_of_nonneg_right d.casts (diag_nonneg q d)
  linarith only [h1, lin_nonneg q d, (fee_pos d).le]

end ClosureHwBlemishExactCostCoverAux

open ClosureHwBlemishExactCostCoverAux in
theorem Conjectures.Bsd.ClosureHwBlemishExactCostCover : (∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip) (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe), Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish q = 64 * (q.m * q.b) ^ 2 * (1 - Real.exp (-q.ℓ)) * Real.log (2 / q.ℓ) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish q ≤ 64 * q.diag d ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish q ≤ 64 * q.cost d ∧ 0 ≤ q.diag d ∧ 0 ≤ q.lin d ∧ 0 < q.cost d ∧ q.cost d = (d.N : ℝ) * q.diag d + q.lin d + d.fee) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L = ∑ i, 64 * ((L.slot i).m * (L.slot i).b) ^ 2 * (1 - Real.exp (-(L.slot i).ℓ)) * Real.log (2 / (L.slot i).ℓ) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ 64 * L.cost ∧ (∑ j, ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ * (1 - Real.exp (-(L.slot j).ℓ))) ≤ L.cover ∧ L.cost = ∑ j, (L.slot j).cost L.d) := by
  constructor
  · intro q d
    have hdiag := (Conjectures.Bsd.ClosureHwBlemishBuylossAbsorption.1 q d).1
    refine ⟨blemish_exact q, hdiag, ?_, diag_nonneg q d, lin_nonneg q d,
      ?_, cost_eq q d⟩
    · calc blemish q ≤ 64 * q.diag d := hdiag
        _ ≤ 64 * q.cost d :=
            mul_le_mul_of_nonneg_left (diag_le_cost q d) (by norm_num)
    · rw [cost_eq]
      have h1 : 0 ≤ (d.N : ℝ) * q.diag d :=
        mul_nonneg (by linarith [d.casts]) (diag_nonneg q d)
      linarith only [h1, lin_nonneg q d, fee_pos d]
  · intro I E _ _ L
    have hcost_sum : L.cost = ∑ j, (L.slot j).cost L.d := rfl
    refine ⟨?_, ?_, ?_, hcost_sum⟩
    · unfold layoutBlemish
      exact Finset.sum_congr rfl fun i _ => blemish_exact (L.slot i)
    · calc layoutBlemish L = ∑ i, blemish (L.slot i) := rfl
        _ ≤ ∑ i, 64 * (L.slot i).cost L.d := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hdiag :=
              (Conjectures.Bsd.ClosureHwBlemishBuylossAbsorption.1
                (L.slot i) L.d).1
            calc blemish (L.slot i) ≤ 64 * (L.slot i).diag L.d := hdiag
              _ ≤ 64 * (L.slot i).cost L.d :=
                  mul_le_mul_of_nonneg_left (diag_le_cost _ _) (by norm_num)
        _ = 64 * L.cost := by rw [hcost_sum, Finset.mul_sum]
    · -- cover diagonal
      have hprod : ∀ j : I × Bool,
          (L.slot j).moment (-1 / 2) * (L.slot j).moment (1 / 2) =
            ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ *
              (1 - Real.exp (-(L.slot j).ℓ)) := by
        intro j
        have h := (Conjectures.Bsd.ClosureHwStripMomentMass.1 (L.slot j)).2.2.2.1
        exact h
      have ha_nn : ∀ j : I × Bool, 0 ≤ (L.slot j).moment (-1 / 2) := by
        intro j
        have h := (Conjectures.Bsd.ClosureHwStripMomentMass.1 (L.slot j)).2.2.1
        rw [h]
        have hb := strip_b_pos (L.slot j)
        have h1 : 0 ≤ 1 - Real.exp (-(L.slot j).ℓ) := by
          have he : Real.exp (-(L.slot j).ℓ) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [(L.slot j).pos])
          linarith only [he]
        exact mul_nonneg (mul_nonneg (mul_nonneg (L.slot j).weight.le hb.le)
          (Real.exp_pos _).le) h1
      have hb_nn : ∀ j : I × Bool, 0 ≤ (L.slot j).moment (1 / 2) := by
        intro j
        have h := (Conjectures.Bsd.ClosureHwStripMomentMass.1 (L.slot j)).2.1
        rw [h]
        have hb := strip_b_pos (L.slot j)
        exact mul_nonneg (mul_nonneg (mul_nonneg (L.slot j).weight.le hb.le)
          (Real.exp_pos _).le) (L.slot j).pos.le
      have hcover : L.cover =
          (∑ j, (L.slot j).moment (-1 / 2)) *
            (∑ j, (L.slot j).moment (1 / 2)) := rfl
      rw [hcover, Finset.sum_mul_sum]
      calc (∑ j, ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ *
              (1 - Real.exp (-(L.slot j).ℓ)))
          = ∑ j, (L.slot j).moment (-1 / 2) * (L.slot j).moment (1 / 2) :=
            Finset.sum_congr rfl fun j _ => (hprod j).symm
        _ ≤ ∑ j, ∑ k, (L.slot j).moment (-1 / 2) *
              (L.slot k).moment (1 / 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact Finset.single_le_sum
              (fun k _ => mul_nonneg (ha_nn j) (hb_nn k))
              (Finset.mem_univ j)

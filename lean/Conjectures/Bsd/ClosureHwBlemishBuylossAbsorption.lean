import Mathlib
import Conjectures.Bsd.ClosureHwCoverDebitAggregate
import Conjectures.Bsd.ClosureHwClutchScalarKmono
import Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound

/- Quadratic absorption for the two-color scalar bound behind
`ClutchGameSupply`.  Per slot `blemish <= 64 * diag`, since
`taxLog` absorbs `log (2 / ell)`, and `buy * loss = 8 * N * diag + lin`,
so `blemish <= 8 * (buy * loss) / N` and
`layoutBlemish <= 8 * (buy-loss sum) / N`: the `K` buy-loss budget
absorbs a proportional share of the `K * layoutBlemish` term.  Also
`rush none = 16 * fee >= 0`, and the debit constant `g^2 / 500000`
is compared exactly with the tour margin `charge / 2`: debit is at
most `cover / 2 + charge / 2 + max (g^2 - 250000 * charge) 0 / 500000`,
so `g^2 <= 250000 * charge` (in particular `g^2 <= 500000 * r`, as
`charge >= 2 * r`) makes the tour margin absorb the debit constant. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwBlemishBuylossAbsorptionAux

lemma invWidth_le (q : Strip) : invWidth q ≤ q.ℓ / q.s := by
  have he := Real.add_one_le_exp (-q.ℓ)
  rw [Real.exp_neg] at he
  unfold invWidth
  rw [Real.exp_add, mul_inv_rev, ← Strip.s, div_eq_mul_inv]
  have h : 1 - (Real.exp q.ℓ)⁻¹ ≤ q.ℓ := by linarith only [he]
  simpa only [sub_mul, one_mul] using
    mul_le_mul_of_nonneg_right h (inv_nonneg.mpr q.s_pos.le)

lemma blemish_le_diag (q : Strip) (d : Recipe) :
    blemish q ≤ 64 * q.diag d := by
  have hl := q.pos
  have hη := d.jitter
  have hlog : 0 ≤ Real.log (2 / q.ℓ) :=
    Real.log_nonneg ((le_div_iff₀ hl).mpr (by linarith only [q.short]))
  have htax : Real.log (2 / q.ℓ) ≤ q.taxLog d := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hl (mul_pos hη hl)]
    have hηn : d.η ≤ (d.N : ℝ) := by linarith only [d.small, d.casts]
    linarith only [mul_le_mul_of_nonneg_right hηn hl.le]
  have hamp : q.amp * (q.amp * (q.ℓ / q.s)) =
      64 * (q.ℓ * (q.b * q.m) ^ 2) := by
    have hs := Real.sqrt_pos.mpr q.s_pos
    unfold Strip.amp
    rw [← Real.sq_sqrt q.s_pos.le]
    simp only [Real.sqrt_sq hs.le]
    field_simp <;> ring
  calc blemish q ≤ q.amp * (q.amp * (q.ℓ / q.s)) * Real.log (2 / q.ℓ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (invWidth_le q) q.amp_pos.le)
        q.amp_pos.le) hlog
    _ ≤ 64 * q.diag d := by
      rw [hamp, Strip.diag, mul_assoc (64 : ℝ)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htax (by positivity)) (by norm_num)

lemma fee_nonneg (d : Recipe) : 0 ≤ d.fee := by
  unfold Recipe.fee
  split <;> positivity

end ClosureHwBlemishBuylossAbsorptionAux

open ClosureHwBlemishBuylossAbsorptionAux in
theorem Conjectures.Bsd.ClosureHwBlemishBuylossAbsorption : (∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip) (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe), Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish q ≤ 64 * q.diag d ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish q ≤ 8 * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy q * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss q d) / (d.N : ℝ) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish q ≤ 8 * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy q * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss q d) ∧ 0 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy q * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss q d ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush d none = 16 * d.fee ∧ 0 ≤ d.fee) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ 8 * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) / (L.d.N : ℝ) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ 8 * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) ∧ 0 ≤ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d)) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (S : Set Nat.Primes), L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r), 0 < r → 2 * r ≤ G.charge ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ L.cover / 2 + G.g ^ 2 / 500000 ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ L.cover / 2 + G.charge / 2 + max (G.g ^ 2 - 250000 * G.charge) 0 / 500000 ∧ (G.g ^ 2 ≤ 250000 * G.charge → (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ L.cover / 2 + G.charge / 2) ∧ (G.g ^ 2 ≤ 500000 * r → (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ L.cover / 2 + G.charge / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q d
    obtain ⟨-, hbuy, hloss, heq, hdiag, hlin⟩ :=
      Conjectures.Bsd.ClosureHwClutchScalarKmono.1 q d
    have hb := blemish_le_diag q d
    have hN : (1 : ℝ) ≤ d.N := d.casts
    have hNpos : (0 : ℝ) < d.N := by linarith only [hN]
    have hbl0 : 0 ≤ buy q * loss q d := mul_nonneg hbuy.le hloss
    have hdiv : blemish q ≤ 8 * (buy q * loss q d) / (d.N : ℝ) := by
      rw [le_div_iff₀ hNpos]
      have hprod : 0 ≤ (64 * q.diag d - blemish q) * (d.N : ℝ) :=
        mul_nonneg (sub_nonneg.mpr hb) hNpos.le
      nlinarith only [hprod, heq, hlin]
    have hplain : blemish q ≤ 8 * (buy q * loss q d) := by
      nlinarith only [hb, heq, hdiag, hlin, hN,
        mul_nonneg hdiag (sub_nonneg.mpr hN)]
    exact ⟨hb, hdiv, hplain, hbl0, rfl, fee_nonneg d⟩
  · intro I E _ _ L
    have hN : (1 : ℝ) ≤ L.d.N := L.d.casts
    have hNpos : (0 : ℝ) < L.d.N := by linarith only [hN]
    have hsum0 : 0 ≤ ∑ i, buy (L.slot i) * loss (L.slot i) L.d := by
      refine Finset.sum_nonneg fun i _ => ?_
      obtain ⟨-, hbuy, hloss, -, -, -⟩ :=
        Conjectures.Bsd.ClosureHwClutchScalarKmono.1 (L.slot i) L.d
      exact mul_nonneg hbuy.le hloss
    have hdiv : layoutBlemish L ≤
        8 * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) / (L.d.N : ℝ) := by
      rw [le_div_iff₀ hNpos]
      have h1 : layoutBlemish L * (L.d.N : ℝ) ≤
          ∑ i, 8 * (buy (L.slot i) * loss (L.slot i) L.d) := by
        unfold layoutBlemish
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨-, hbuy, hloss, heq, hdiag, hlin⟩ :=
          Conjectures.Bsd.ClosureHwClutchScalarKmono.1 (L.slot i) L.d
        have hb := blemish_le_diag (L.slot i) L.d
        have hprod : 0 ≤ (64 * (L.slot i).diag L.d - blemish (L.slot i)) *
            (L.d.N : ℝ) :=
          mul_nonneg (sub_nonneg.mpr hb) hNpos.le
        nlinarith only [hprod, heq, hlin]
      have h2 : (∑ i, 8 * (buy (L.slot i) * loss (L.slot i) L.d)) =
          8 * ∑ i, buy (L.slot i) * loss (L.slot i) L.d := by
        rw [Finset.mul_sum]
      linarith only [h1, h2]
    have hplain : layoutBlemish L ≤
        8 * ∑ i, buy (L.slot i) * loss (L.slot i) L.d := by
      have h1 : 8 * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) /
            (L.d.N : ℝ) ≤
          8 * ∑ i, buy (L.slot i) * loss (L.slot i) L.d := by
        rw [div_le_iff₀ hNpos]
        nlinarith only [hsum0, hN,
          mul_nonneg hsum0 (sub_nonneg.mpr hN)]
      exact hdiv.trans h1
    exact ⟨hdiv, hplain, hsum0⟩
  · intro I E _ _ L S hL r G hr
    have hcharge : 2 * r ≤ G.charge :=
      Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound.2.2.1 G hr
    have hdebit : (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
        L.cover / 2 + G.g ^ 2 / 500000 :=
      (Conjectures.Bsd.ClosureHwCoverDebitAggregate.2.1 L S hL G).2.2
    have hmax : (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
        L.cover / 2 + G.charge / 2 +
          max (G.g ^ 2 - 250000 * G.charge) 0 / 500000 := by
      have h1 : G.g ^ 2 / 500000 ≤
          G.charge / 2 + max (G.g ^ 2 - 250000 * G.charge) 0 / 500000 := by
        have h2 : G.g ^ 2 - 250000 * G.charge ≤
            max (G.g ^ 2 - 250000 * G.charge) 0 := le_max_left _ _
        linarith only [h2]
      linarith only [hdebit, h1]
    refine ⟨hcharge, hdebit, hmax, ?_, ?_⟩
    · intro hg
      have h1 : G.g ^ 2 / 500000 ≤ G.charge / 2 := by linarith only [hg]
      linarith only [hdebit, h1]
    · intro hg
      have h1 : G.g ^ 2 / 500000 ≤ G.charge / 2 := by
        linarith only [hg, hcharge]
      linarith only [hdebit, h1]

import Mathlib
import Conjectures.Bsd.ClosureHwBlemishExactCostCover
import Conjectures.Bsd.ClosureHwPairDiagCostReward

/- Cross terms between the `(b m)^2 taxLog` sum and the
linear and cover parts of the ledger.  Per slot the linear
part dominates both `ell b^2 m / N` and `ell m b sqrt eta`,
while the diagonal cover term dominates
`(m b)^2 ell^2 / 2`; hence `(b m)^2 taxLog` is at most
`(m N taxLog / ell)` times the linear part and at most
`(2 taxLog / ell^2)` times the diagonal cover term, with the
small-ell blow-up made explicit.  Summed, the ell-squared
weighted `(b m)^2` sum is at most twice the cover, the
ell-squared weighted `(b m)^2 taxLog` sum is at most a tenth
of `cost / N`, and the geometric cross sum of diag against
the diagonal cover term is at most `sqrt ((cost / N) cover)`.
Uniform Budgets is not proved: the unweighted
`(b m)^2 taxLog` sum still carries the explicit
`taxLog / ell` and `taxLog / ell^2` prices. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwTaxlogLinCoverCrossAux

lemma strip_b_nonneg (q : Strip) : 0 ≤ q.b :=
  le_trans zero_le_one q.bank_one

lemma taxLog_nonneg (q : Strip) (d : Recipe) :
    0 ≤ q.taxLog d := by
  unfold Strip.taxLog
  apply Real.log_nonneg
  rw [le_div_iff₀ (mul_pos d.jitter q.pos)]
  have h1 : d.η * q.ℓ ≤ 1 / 100 := by
    calc d.η * q.ℓ ≤ (1 / 10) * (1 / 10) :=
          mul_le_mul d.small q.short q.pos.le (by norm_num)
      _ = 1 / 100 := by norm_num
  have h2 : (2 : ℝ) ≤ 2 * (d.N : ℝ) := by linarith only [d.casts]
  linarith only [h1, h2]

lemma diag_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.diag d :=
  (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1 q d).2.2.2.1

lemma one_sub_exp_ge {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    ℓ / 2 ≤ 1 - Real.exp (-ℓ) := by
  have hexp : ℓ + 1 ≤ Real.exp ℓ := Real.add_one_le_exp ℓ
  have hneg : Real.exp (-ℓ) ≤ (ℓ + 1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith only [hℓ]) hexp
  have hdiv : ℓ / 2 ≤ ℓ / (1 + ℓ) := by
    apply div_le_div_of_nonneg_left hℓ.le (by linarith only [hℓ])
    linarith only [hℓ1]
  have heq : (1 : ℝ) - (ℓ + 1)⁻¹ = ℓ / (1 + ℓ) := by
    field_simp
    ring
  linarith only [hneg, hdiv, heq]

lemma lin_ge_bsq (q : Strip) (d : Recipe) :
    q.ℓ * q.b ^ 2 * q.m / (d.N : ℝ) ≤ q.lin d := by
  have hN : (0 : ℝ) < d.N := by linarith only [d.casts]
  have hb := strip_b_nonneg q
  have htail : q.b / (d.N : ℝ) ≤
      q.b / (d.N : ℝ) + q.tail + Real.sqrt d.η := by
    have h1 : (0 : ℝ) ≤ q.tail := by
      unfold Strip.tail
      exact inv_nonneg.mpr
        (pow_nonneg (by linarith only [q.clip]) 2)
    have h2 : (0 : ℝ) ≤ Real.sqrt d.η := Real.sqrt_nonneg _
    linarith only [h1, h2]
  have hlin_eq : q.lin d = q.ℓ * q.m * q.b *
      (q.b / (d.N : ℝ) + q.tail + Real.sqrt d.η) := rfl
  rw [hlin_eq]
  have hcoef : (0 : ℝ) ≤ q.ℓ * q.m * q.b :=
    mul_nonneg (mul_nonneg q.pos.le q.weight.le) hb
  have h := mul_le_mul_of_nonneg_left htail hcoef
  have heq : q.ℓ * q.b ^ 2 * q.m / (d.N : ℝ) =
      (q.ℓ * q.m * q.b) * (q.b / (d.N : ℝ)) := by
    field_simp
  linarith only [h, heq]

lemma lin_ge_sqrt_eta (q : Strip) (d : Recipe) :
    q.ℓ * q.m * q.b * Real.sqrt d.η ≤ q.lin d := by
  have hb := strip_b_nonneg q
  have htail : Real.sqrt d.η ≤
      q.b / (d.N : ℝ) + q.tail + Real.sqrt d.η := by
    have hN : (0 : ℝ) < d.N := by linarith only [d.casts]
    have h1 : (0 : ℝ) ≤ q.b / (d.N : ℝ) :=
      div_nonneg hb hN.le
    have h2 : (0 : ℝ) ≤ q.tail := by
      unfold Strip.tail
      exact inv_nonneg.mpr
        (pow_nonneg (by linarith only [q.clip]) 2)
    linarith only [h1, h2]
  have hlin_eq : q.lin d = q.ℓ * q.m * q.b *
      (q.b / (d.N : ℝ) + q.tail + Real.sqrt d.η) := rfl
  rw [hlin_eq]
  have hcoef : (0 : ℝ) ≤ q.ℓ * q.m * q.b :=
    mul_nonneg (mul_nonneg q.pos.le q.weight.le) hb
  have h := mul_le_mul_of_nonneg_left htail hcoef
  have heq : q.ℓ * q.m * q.b * Real.sqrt d.η =
      (q.ℓ * q.m * q.b) * Real.sqrt d.η := by ring
  linarith only [h, heq]

lemma coverterm_ge (q : Strip) :
    (q.m * q.b) ^ 2 * q.ℓ ^ 2 / 2 ≤
      (q.m * q.b) ^ 2 * q.ℓ * (1 - Real.exp (-q.ℓ)) := by
  have h1 : q.ℓ / 2 ≤ 1 - Real.exp (-q.ℓ) :=
    one_sub_exp_ge q.pos (by linarith only [q.short])
  have hcoef : (0 : ℝ) ≤ (q.m * q.b) ^ 2 * q.ℓ :=
    mul_nonneg (sq_nonneg _) q.pos.le
  have h := mul_le_mul_of_nonneg_left h1 hcoef
  have heq : (q.m * q.b) ^ 2 * q.ℓ ^ 2 / 2 =
      ((q.m * q.b) ^ 2 * q.ℓ) * (q.ℓ / 2) := by ring
  have heq2 : (q.m * q.b) ^ 2 * q.ℓ * (1 - Real.exp (-q.ℓ)) =
      ((q.m * q.b) ^ 2 * q.ℓ) * (1 - Real.exp (-q.ℓ)) := by ring
  linarith only [h, heq, heq2]

lemma bm_tax_le_lin (q : Strip) (d : Recipe) :
    (q.b * q.m) ^ 2 * q.taxLog d ≤
      (q.m * (d.N : ℝ) * q.taxLog d / q.ℓ) * q.lin d := by
  have hN : (0 : ℝ) < d.N := by linarith only [d.casts]
  have hlin := lin_ge_bsq q d
  have hcoef : (0 : ℝ) ≤ q.m * (d.N : ℝ) * q.taxLog d / q.ℓ :=
    div_nonneg (mul_nonneg (mul_nonneg q.weight.le hN.le)
      (taxLog_nonneg q d)) q.pos.le
  have h := mul_le_mul_of_nonneg_left hlin hcoef
  have heq : (q.m * (d.N : ℝ) * q.taxLog d / q.ℓ) *
        (q.ℓ * q.b ^ 2 * q.m / (d.N : ℝ)) =
      (q.b * q.m) ^ 2 * q.taxLog d := by
    field_simp [q.pos.ne', hN.ne']
  linarith only [h, heq]

lemma bm_tax_le_coverterm (q : Strip) (d : Recipe) :
    (q.b * q.m) ^ 2 * q.taxLog d ≤
      (2 * q.taxLog d / q.ℓ ^ 2) *
        ((q.m * q.b) ^ 2 * q.ℓ * (1 - Real.exp (-q.ℓ))) := by
  have hct := coverterm_ge q
  have hcoef : (0 : ℝ) ≤ 2 * q.taxLog d / q.ℓ ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) (taxLog_nonneg q d))
      (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left hct hcoef
  have heq : (2 * q.taxLog d / q.ℓ ^ 2) *
        ((q.m * q.b) ^ 2 * q.ℓ ^ 2 / 2) =
      (q.b * q.m) ^ 2 * q.taxLog d := by
    field_simp [q.pos.ne']
  linarith only [h, heq]

end ClosureHwTaxlogLinCoverCrossAux

open ClosureHwTaxlogLinCoverCrossAux in
theorem Conjectures.Bsd.ClosureHwTaxlogLinCoverCross :
    (∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip) (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe), q.ℓ * q.b ^ 2 * q.m / (d.N : ℝ) ≤ q.lin d ∧ q.ℓ * q.m * q.b * Real.sqrt d.η ≤ q.lin d ∧ (q.m * q.b) ^ 2 * q.ℓ ^ 2 / 2 ≤ (q.m * q.b) ^ 2 * q.ℓ * (1 - Real.exp (-q.ℓ)) ∧ (q.b * q.m) ^ 2 * q.taxLog d ≤ (q.m * (d.N : ℝ) * q.taxLog d / q.ℓ) * q.lin d ∧ (q.b * q.m) ^ 2 * q.taxLog d ≤ (2 * q.taxLog d / q.ℓ ^ 2) * ((q.m * q.b) ^ 2 * q.ℓ * (1 - Real.exp (-q.ℓ)))) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), (∑ j, (L.slot j).ℓ ^ 2 * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ 2 * L.cover ∧ (∑ j, (L.slot j).ℓ ^ 2 * ((L.slot j).b * (L.slot j).m) ^ 2 * (L.slot j).taxLog L.d) ≤ (1 / 10) * (L.cost / (L.d.N : ℝ)) ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d * (((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ * (1 - Real.exp (-(L.slot j).ℓ))))) ≤ Real.sqrt ((L.cost / (L.d.N : ℝ)) * L.cover)) := by
  refine ⟨fun q d => ⟨lin_ge_bsq q d, lin_ge_sqrt_eta q d,
    coverterm_ge q, bm_tax_le_lin q d,
    bm_tax_le_coverterm q d⟩, ?_⟩
  intro I E _ _ L
  have hcover_diag : (∑ j, ((L.slot j).m * (L.slot j).b) ^ 2 *
        (L.slot j).ℓ * (1 - Real.exp (-(L.slot j).ℓ))) ≤
      L.cover :=
    (Conjectures.Bsd.ClosureHwBlemishExactCostCover.2 L).2.2.1
  have hdiag_sum : (∑ j, (L.slot j).diag L.d) ≤
      L.cost / (L.d.N : ℝ) := by
    have hN : (0 : ℝ) < L.d.N := by linarith only [L.d.casts]
    rw [le_div_iff₀ hN]
    have hcost_sum : L.cost = ∑ j, (L.slot j).cost L.d := rfl
    rw [hcost_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcost_eq := (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1
      (L.slot j) L.d).2.2.2.2.2.2
    have hlin := (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1
      (L.slot j) L.d).2.2.2.2.1
    have hfee : (0 : ℝ) ≤ L.d.fee := by
      by_cases h : L.d.rank = true
      · unfold Recipe.fee
        rw [if_pos h]
        exact (pow_pos L.d.jitter 2).le
      · unfold Recipe.fee
        rw [if_neg h]
        norm_num
    rw [hcost_eq]
    have heq : (L.slot j).diag L.d * (L.d.N : ℝ) =
        (L.d.N : ℝ) * (L.slot j).diag L.d := by ring
    linarith only [hlin, hfee, heq]
  have hcover_nonneg : (0 : ℝ) ≤ L.cover :=
    le_trans (Finset.sum_nonneg fun j _ => by
      have h1 : (0 : ℝ) ≤ 1 - Real.exp (-(L.slot j).ℓ) := by
        have he : Real.exp (-(L.slot j).ℓ) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith only [(L.slot j).pos])
        linarith only [he]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (L.slot j).pos.le) h1)
      hcover_diag
  have hcost_nonneg : (0 : ℝ) ≤ L.cost / (L.d.N : ℝ) :=
    le_trans (Finset.sum_nonneg fun j _ => diag_nonneg _ _) hdiag_sum
  have hellsq : (∑ j, (L.slot j).ℓ ^ 2 *
        ((L.slot j).b * (L.slot j).m) ^ 2) ≤ 2 * L.cover := by
    have hterm : ∀ j : I × Bool, (L.slot j).ℓ ^ 2 *
          ((L.slot j).b * (L.slot j).m) ^ 2 ≤
        2 * (((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ *
          (1 - Real.exp (-(L.slot j).ℓ))) := by
      intro j
      have h := coverterm_ge (L.slot j)
      nlinarith only [h]
    calc (∑ j, (L.slot j).ℓ ^ 2 *
            ((L.slot j).b * (L.slot j).m) ^ 2)
        ≤ ∑ j, 2 * (((L.slot j).m * (L.slot j).b) ^ 2 *
            (L.slot j).ℓ * (1 - Real.exp (-(L.slot j).ℓ))) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = 2 * ∑ j, ((L.slot j).m * (L.slot j).b) ^ 2 *
            (L.slot j).ℓ * (1 - Real.exp (-(L.slot j).ℓ)) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * L.cover :=
          mul_le_mul_of_nonneg_left hcover_diag (by norm_num)
  have hellsq_tax : (∑ j, (L.slot j).ℓ ^ 2 *
        ((L.slot j).b * (L.slot j).m) ^ 2 *
        (L.slot j).taxLog L.d) ≤
      (1 / 10) * (L.cost / (L.d.N : ℝ)) := by
    have hterm : ∀ j : I × Bool, (L.slot j).ℓ ^ 2 *
          ((L.slot j).b * (L.slot j).m) ^ 2 *
          (L.slot j).taxLog L.d ≤
        (1 / 10) * (L.slot j).diag L.d := by
      intro j
      have hdiag_eq : (L.slot j).diag L.d =
          (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 *
            (L.slot j).taxLog L.d := by
        unfold Strip.diag
        ring
      have hcoef : (0 : ℝ) ≤ (L.slot j).ℓ *
          ((L.slot j).b * (L.slot j).m) ^ 2 *
          (L.slot j).taxLog L.d :=
        mul_nonneg (mul_nonneg (L.slot j).pos.le (sq_nonneg _))
          (taxLog_nonneg _ _)
      have h := mul_le_mul_of_nonneg_left (L.slot j).short hcoef
      rw [hdiag_eq]
      nlinarith only [h]
    calc (∑ j, (L.slot j).ℓ ^ 2 *
            ((L.slot j).b * (L.slot j).m) ^ 2 *
            (L.slot j).taxLog L.d)
        ≤ ∑ j, (1 / 10) * (L.slot j).diag L.d :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (1 / 10) * ∑ j, (L.slot j).diag L.d := by
          rw [Finset.mul_sum]
      _ ≤ (1 / 10) * (L.cost / (L.d.N : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiag_sum (by norm_num)
  have hcross : (∑ j, Real.sqrt ((L.slot j).diag L.d *
        (((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ *
          (1 - Real.exp (-(L.slot j).ℓ))))) ≤
      Real.sqrt ((L.cost / (L.d.N : ℝ)) * L.cover) := by
    have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => Real.sqrt ((L.slot j).diag L.d))
      (fun j => Real.sqrt (((L.slot j).m * (L.slot j).b) ^ 2 *
        (L.slot j).ℓ * (1 - Real.exp (-(L.slot j).ℓ))))
    have hterm_eq : ∀ j : I × Bool,
        Real.sqrt ((L.slot j).diag L.d) *
          Real.sqrt (((L.slot j).m * (L.slot j).b) ^ 2 *
            (L.slot j).ℓ * (1 - Real.exp (-(L.slot j).ℓ))) =
        Real.sqrt ((L.slot j).diag L.d *
          (((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ *
            (1 - Real.exp (-(L.slot j).ℓ)))) := by
      intro j
      rw [← Real.sqrt_mul (diag_nonneg _ _)]
    rw [Finset.sum_congr rfl fun j _ => hterm_eq j] at hcauchy
    have hdiag_sq : (∑ j, Real.sqrt ((L.slot j).diag L.d) ^ 2) =
        ∑ j, (L.slot j).diag L.d :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (diag_nonneg _ _)
    have hct_nonneg : ∀ j : I × Bool, (0 : ℝ) ≤
        ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ *
          (1 - Real.exp (-(L.slot j).ℓ)) := by
      intro j
      have h1 : (0 : ℝ) ≤ 1 - Real.exp (-(L.slot j).ℓ) := by
        have he : Real.exp (-(L.slot j).ℓ) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith only [(L.slot j).pos])
        linarith only [he]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (L.slot j).pos.le) h1
    have hct_sq : (∑ j, Real.sqrt (((L.slot j).m * (L.slot j).b) ^ 2 *
          (L.slot j).ℓ * (1 - Real.exp (-(L.slot j).ℓ))) ^ 2) =
        ∑ j, ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ *
          (1 - Real.exp (-(L.slot j).ℓ)) :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hct_nonneg j)
    rw [hdiag_sq, hct_sq] at hcauchy
    have hprod_le : (∑ j, (L.slot j).diag L.d) *
          (∑ j, ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ *
            (1 - Real.exp (-(L.slot j).ℓ))) ≤
        (L.cost / (L.d.N : ℝ)) * L.cover :=
      mul_le_mul hdiag_sum hcover_diag
        (Finset.sum_nonneg fun j _ => hct_nonneg j) hcost_nonneg
    have hsq_le : (∑ j, Real.sqrt ((L.slot j).diag L.d *
          (((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ *
            (1 - Real.exp (-(L.slot j).ℓ))))) ^ 2 ≤
        (L.cost / (L.d.N : ℝ)) * L.cover :=
      le_trans hcauchy hprod_le
    have h := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun j _ =>
      Real.sqrt_nonneg _)] at h
  exact ⟨hellsq, hellsq_tax, hcross⟩

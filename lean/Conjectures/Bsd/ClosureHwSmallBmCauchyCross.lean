import Mathlib
import Conjectures.Bsd.ClosureHwBlemishExactCostCover
import Conjectures.Bsd.ClosureHwTaxlogTruncation

/- Cauchy prices for the small-slot sum of `b m` in three
currencies.  Per slot `(b m)^2 / diag = 1 / (ell taxLog)`,
`(b m)^2` over the diagonal cover term is at most
`2 / ell^2`, and `(b m)^2 / lin <= m N / ell`; Cauchy then
bounds the square of the small-slot `b m` sum by `cost / N`,
`cover`, and `cost` times the corresponding explicit price
sums.  The truncation factor from the small-ell diag split
multiplies the first bound.  Every price still blows up as
`ell -> 0`; the small-slot sum is quantified, not absorbed,
and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwSmallBmCauchyCrossAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

lemma taxLog_pos (q : Strip) (d : Recipe) :
    0 < q.taxLog d := by
  have h := (Conjectures.Bsd.ClosureHwTaxlogTruncation.1 q d).2.1
  have h200 : (0 : ℝ) < Real.log 200 :=
    Real.log_pos (by norm_num)
  linarith only [h, h200]

lemma diag_pos (q : Strip) (d : Recipe) : 0 < q.diag d := by
  have heq : q.diag d =
      q.ℓ * (q.b * q.m) ^ 2 * q.taxLog d := by
    unfold Strip.diag
    ring
  rw [heq]
  exact mul_pos (mul_pos q.pos
    (pow_pos (mul_pos (strip_b_pos q) q.weight) 2))
    (taxLog_pos q d)

lemma tail_nonneg (q : Strip) : 0 ≤ q.tail := by
  unfold Strip.tail
  exact inv_nonneg.mpr (pow_nonneg (by linarith only [q.clip]) 2)

lemma lin_pos (q : Strip) (d : Recipe) : 0 < q.lin d := by
  have hN : (0 : ℝ) < d.N := by linarith only [d.casts]
  have heq : q.lin d = q.ℓ * q.m * q.b *
      (q.b / (d.N : ℝ) + q.tail + Real.sqrt d.η) := rfl
  rw [heq]
  apply mul_pos (mul_pos (mul_pos q.pos q.weight)
    (strip_b_pos q))
  have h1 : (0 : ℝ) < q.b / (d.N : ℝ) :=
    div_pos (strip_b_pos q) hN
  have h2 := tail_nonneg q
  have h3 : (0 : ℝ) ≤ Real.sqrt d.η := Real.sqrt_nonneg _
  linarith only [h1, h2, h3]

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
    field_simp <;> ring
  linarith only [hneg, hdiv, heq]

lemma coverterm_pos (q : Strip) :
    0 < (q.m * q.b) ^ 2 * q.ℓ * (1 - Real.exp (-q.ℓ)) := by
  have h1 : q.ℓ / 2 ≤ 1 - Real.exp (-q.ℓ) :=
    one_sub_exp_ge q.pos (by linarith only [q.short])
  exact mul_pos (mul_pos (pow_pos (mul_pos q.weight
    (strip_b_pos q)) 2) q.pos) (by linarith only [h1, q.pos])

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

lemma lin_ge_bsq (q : Strip) (d : Recipe) :
    q.ℓ * q.b ^ 2 * q.m / (d.N : ℝ) ≤ q.lin d := by
  have hN : (0 : ℝ) < d.N := by linarith only [d.casts]
  have htail : q.b / (d.N : ℝ) ≤
      q.b / (d.N : ℝ) + q.tail + Real.sqrt d.η := by
    have h1 := tail_nonneg q
    have h2 : (0 : ℝ) ≤ Real.sqrt d.η := Real.sqrt_nonneg _
    linarith only [h1, h2]
  have heq : q.lin d = q.ℓ * q.m * q.b *
      (q.b / (d.N : ℝ) + q.tail + Real.sqrt d.η) := rfl
  rw [heq]
  have hcoef : (0 : ℝ) ≤ q.ℓ * q.m * q.b :=
    mul_nonneg (mul_nonneg q.pos.le q.weight.le)
      (strip_b_pos q).le
  have h := mul_le_mul_of_nonneg_left htail hcoef
  have heq2 : q.ℓ * q.b ^ 2 * q.m / (d.N : ℝ) =
      (q.ℓ * q.m * q.b) * (q.b / (d.N : ℝ)) := by
    field_simp
  linarith only [h, heq2]

/-- Generic Cauchy price bound on a finset. -/
lemma cauchy_price {ι : Type} (s : Finset ι)
    (a w p : ι → ℝ) (hw : ∀ j ∈ s, 0 < w j)
    (hp : ∀ j ∈ s, a j ^ 2 / w j ≤ p j) :
    (∑ j ∈ s, a j) ^ 2 ≤
      (∑ j ∈ s, w j) * (∑ j ∈ s, p j) := by
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun j => Real.sqrt (w j))
    (fun j => a j / Real.sqrt (w j))
  have hfg : (∑ j ∈ s, Real.sqrt (w j) *
        (a j / Real.sqrt (w j))) = ∑ j ∈ s, a j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_div_cancel₀]
    exact Real.sqrt_ne_zero'.mpr (hw j hj)
  have hf : (∑ j ∈ s, Real.sqrt (w j) ^ 2) =
      ∑ j ∈ s, w j :=
    Finset.sum_congr rfl fun j hj =>
      Real.sq_sqrt (hw j hj).le
  have hg : (∑ j ∈ s, (a j / Real.sqrt (w j)) ^ 2) ≤
      ∑ j ∈ s, p j := by
    refine Finset.sum_le_sum fun j hj => ?_
    have heq : (a j / Real.sqrt (w j)) ^ 2 =
        a j ^ 2 / w j := by
      rw [div_pow, Real.sq_sqrt (hw j hj).le]
    rw [heq]
    exact hp j hj
  rw [hfg, hf] at hcauchy
  have hw_nonneg : (0 : ℝ) ≤ ∑ j ∈ s, w j :=
    Finset.sum_nonneg fun j hj => (hw j hj).le
  exact le_trans hcauchy
    (mul_le_mul_of_nonneg_left hg hw_nonneg)

end ClosureHwSmallBmCauchyCrossAux

open ClosureHwSmallBmCauchyCrossAux in
theorem Conjectures.Bsd.ClosureHwSmallBmCauchyCross :
    (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 → (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m) ^ 2 ≤ (L.cost / (L.d.N : ℝ)) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), 1 / ((L.slot j).ℓ * (L.slot j).taxLog L.d)) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m) ^ 2 ≤ L.cover * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), 2 / (L.slot j).ℓ ^ 2) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m) ^ 2 ≤ ((L.d.N : ℝ) * L.cost) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).m / (L.slot j).ℓ) ∧ (δ * (Real.log (2 / δ) + Real.log ((L.d.N : ℝ) / L.d.η))) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m) ^ 2 ≤ (δ * (Real.log (2 / δ) + Real.log ((L.d.N : ℝ) / L.d.η))) * ((L.cost / (L.d.N : ℝ)) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), 1 / ((L.slot j).ℓ * (L.slot j).taxLog L.d)))) := by
  intro I E _ _ L δ hδpos hδ
  have hN : (0 : ℝ) < L.d.N := by linarith only [L.d.casts]
  set SMALL : Finset (I × Bool) :=
    Finset.univ.filter (fun j => (L.slot j).ℓ < δ) with hSMALL
  -- sum bounds for the three currencies
  have hfee : (0 : ℝ) ≤ L.d.fee := by
    by_cases h : L.d.rank = true
    · unfold Recipe.fee
      rw [if_pos h]
      exact (pow_pos L.d.jitter 2).le
    · unfold Recipe.fee
      rw [if_neg h]
      norm_num
  have hslot_cost : ∀ j : I × Bool,
      (L.slot j).cost L.d =
        (L.d.N : ℝ) * (L.slot j).diag L.d +
          (L.slot j).lin L.d + L.d.fee := by
    intro j
    exact (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1
      (L.slot j) L.d).2.2.2.2.2.2
  have hdiag_sum : (∑ j ∈ SMALL, (L.slot j).diag L.d) ≤
      L.cost / (L.d.N : ℝ) := by
    rw [le_div_iff₀ hN]
    have hcost_sum : L.cost = ∑ j, (L.slot j).cost L.d := rfl
    rw [hcost_sum, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ SMALL)
      (fun j _ _ => mul_nonneg (diag_pos (L.slot j) L.d).le hN.le)) ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hslot_cost j]
    have hlin := (lin_pos (L.slot j) L.d).le
    nlinarith only [hlin, hfee, hN.le]
  have hlin_sum : (∑ j ∈ SMALL, (L.slot j).lin L.d) ≤
      L.cost := by
    have hcost_sum : L.cost = ∑ j, (L.slot j).cost L.d := rfl
    rw [hcost_sum]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ SMALL)
      (fun j _ _ => (lin_pos (L.slot j) L.d).le)) ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hslot_cost j]
    have hdiag := (diag_pos (L.slot j) L.d).le
    nlinarith only [hdiag, hfee, hN.le]
  have hct_sum : (∑ j ∈ SMALL,
        ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ *
          (1 - Real.exp (-(L.slot j).ℓ))) ≤ L.cover := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ SMALL)
      (fun j _ _ => (coverterm_pos (L.slot j)).le)) ?_
    exact (Conjectures.Bsd.ClosureHwBlemishExactCostCover.2
      L).2.2.1
  have hbm_sq : ∀ j : I × Bool,
      ((L.slot j).b * (L.slot j).m) ^ 2 =
        (L.slot j).b ^ 2 * (L.slot j).m ^ 2 := fun j => by ring
  -- diag currency
  have hdiag_price : (∑ j ∈ SMALL, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      (L.cost / (L.d.N : ℝ)) *
        (∑ j ∈ SMALL, 1 / ((L.slot j).ℓ *
          (L.slot j).taxLog L.d)) := by
    have h := cauchy_price SMALL
      (fun j => (L.slot j).b * (L.slot j).m)
      (fun j => (L.slot j).diag L.d)
      (fun j => 1 / ((L.slot j).ℓ * (L.slot j).taxLog L.d))
      (fun j _ => diag_pos (L.slot j) L.d)
      (fun j _ => by
        have heq : (L.slot j).diag L.d =
            (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 *
              (L.slot j).taxLog L.d := by
          unfold Strip.diag
          ring
        rw [heq]
        have hpos : (0 : ℝ) < (L.slot j).ℓ *
            ((L.slot j).b * (L.slot j).m) ^ 2 *
            (L.slot j).taxLog L.d :=
          mul_pos (mul_pos (L.slot j).pos
            (pow_pos (mul_pos (strip_b_pos _)
              (L.slot j).weight) 2))
            (taxLog_pos (L.slot j) L.d)
        rw [div_le_iff₀ hpos]
        have heq2 : 1 / ((L.slot j).ℓ *
              (L.slot j).taxLog L.d) *
            ((L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 *
              (L.slot j).taxLog L.d) =
            ((L.slot j).b * (L.slot j).m) ^ 2 := by
          field_simp [(L.slot j).pos.ne',
            (taxLog_pos (L.slot j) L.d).ne'] <;> ring
        linarith only [heq2])
    refine le_trans h ?_
    apply mul_le_mul_of_nonneg_right hdiag_sum
    refine Finset.sum_nonneg fun j _ => ?_
    exact div_nonneg zero_le_one
      (mul_nonneg (L.slot j).pos.le
        (taxLog_pos (L.slot j) L.d).le)
  -- cover currency
  have hcover_price : (∑ j ∈ SMALL, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      L.cover * (∑ j ∈ SMALL, 2 / (L.slot j).ℓ ^ 2) := by
    have h := cauchy_price SMALL
      (fun j => (L.slot j).b * (L.slot j).m)
      (fun j => ((L.slot j).m * (L.slot j).b) ^ 2 *
        (L.slot j).ℓ * (1 - Real.exp (-(L.slot j).ℓ)))
      (fun j => 2 / (L.slot j).ℓ ^ 2)
      (fun j _ => coverterm_pos (L.slot j))
      (fun j _ => by
        have hct := coverterm_ge (L.slot j)
        have hctpos := coverterm_pos (L.slot j)
        rw [div_le_div_iff₀ hctpos
          (pow_pos (L.slot j).pos 2)]
        have heq1 : ((L.slot j).b * (L.slot j).m) ^ 2 *
              (L.slot j).ℓ ^ 2 =
            2 * (((L.slot j).m * (L.slot j).b) ^ 2 *
              (L.slot j).ℓ ^ 2 / 2) := by ring
        nlinarith only [hct, heq1])
    refine le_trans h ?_
    apply mul_le_mul_of_nonneg_right hct_sum
    refine Finset.sum_nonneg fun j _ => ?_
    exact div_nonneg (by norm_num) (sq_nonneg _)
  -- lin currency
  have hlin_price : (∑ j ∈ SMALL, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      ((L.d.N : ℝ) * L.cost) *
        (∑ j ∈ SMALL, (L.slot j).m / (L.slot j).ℓ) := by
    have h := cauchy_price SMALL
      (fun j => (L.slot j).b * (L.slot j).m)
      (fun j => (L.slot j).lin L.d)
      (fun j => (L.slot j).m * (L.d.N : ℝ) / (L.slot j).ℓ)
      (fun j _ => lin_pos (L.slot j) L.d)
      (fun j _ => by
        have hlin := lin_ge_bsq (L.slot j) L.d
        have hlinpos := lin_pos (L.slot j) L.d
        rw [div_le_div_iff₀ hlinpos (L.slot j).pos]
        have hcoef : (0 : ℝ) ≤ (L.slot j).m * (L.d.N : ℝ) :=
          mul_nonneg (L.slot j).weight.le hN.le
        have hmul := mul_le_mul_of_nonneg_left hlin hcoef
        have heq : (L.slot j).m * (L.d.N : ℝ) *
              ((L.slot j).ℓ * (L.slot j).b ^ 2 * (L.slot j).m /
                (L.d.N : ℝ)) =
            ((L.slot j).b * (L.slot j).m) ^ 2 * (L.slot j).ℓ := by
          field_simp [hN.ne'] <;> ring
        nlinarith only [hmul, heq])
    have hprice_sum : (∑ j ∈ SMALL,
          (L.slot j).m * (L.d.N : ℝ) / (L.slot j).ℓ) =
        (L.d.N : ℝ) * ∑ j ∈ SMALL, (L.slot j).m / (L.slot j).ℓ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp <;> ring
    rw [hprice_sum] at h
    refine le_trans h ?_
    have hsum_nonneg : (0 : ℝ) ≤
        ∑ j ∈ SMALL, (L.slot j).m / (L.slot j).ℓ :=
      Finset.sum_nonneg fun j _ =>
        div_nonneg (L.slot j).weight.le (L.slot j).pos.le
    have hmul := mul_le_mul_of_nonneg_right hlin_sum
      (mul_nonneg hN.le hsum_nonneg)
    have heq : L.cost *
          ((L.d.N : ℝ) * ∑ j ∈ SMALL, (L.slot j).m / (L.slot j).ℓ) =
        ((L.d.N : ℝ) * L.cost) *
          ∑ j ∈ SMALL, (L.slot j).m / (L.slot j).ℓ := by ring
    linarith only [hmul, heq]
  refine ⟨hdiag_price, hcover_price, hlin_price, ?_⟩
  have htrunc_nonneg : (0 : ℝ) ≤
      δ * (Real.log (2 / δ) + Real.log ((L.d.N : ℝ) / L.d.η)) := by
    apply mul_nonneg hδpos.le
    have h1 : (0 : ℝ) ≤ Real.log (2 / δ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hδpos]
      linarith only [hδ]
    have h2 : (0 : ℝ) ≤ Real.log ((L.d.N : ℝ) / L.d.η) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ L.d.jitter]
      have hN1 : (1 : ℝ) ≤ L.d.N := L.d.casts
      nlinarith only [L.d.small, hN1, L.d.jitter]
    linarith only [h1, h2]
  exact mul_le_mul_of_nonneg_left hdiag_price htrunc_nonneg

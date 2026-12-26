import Mathlib
import Conjectures.Bsd.ClosureHwBlemishExactCostCover
import Conjectures.Bsd.ClosureHwTaxlogTruncation

/- Bank-strengthened linear part.  The bank field
`1000 (1 + C) <= b` with `0 < C` gives `1000 < b` and
`1000 C < b`, and the tail `((1 + C)^2)^-1` lies between
`10^6 / b^2` and `1`.  Hence per slot
`10^6 ell m / b <= lin` and
`ell m b 1000 (1 + C) / N <= lin`, and diag is at most lin
times each of `m N taxLog` and `b^3 m taxLog / 10^6`.
Summed, the lin sum is at most cost, `10^6 sum ell m / b`
and `sum ell b m / N` are at most cost, the `b m` sum
dominates `1000` times both the `m` sum and the `C m` sum,
and Cauchy prices the small-slot `m` sum by cost times
`sum m b / (10^6 ell)`.  The `b m` sum itself is not
absorbed; uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwBankTailLinAux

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

lemma diag_pos (q : Strip) (d : Recipe) : 0 < q.diag d := by
  have heq : q.diag d =
      q.ℓ * (q.b * q.m) ^ 2 * q.taxLog d := by
    unfold Strip.diag
    ring
  rw [heq]
  exact mul_pos (mul_pos q.pos
    (pow_pos (mul_pos (strip_b_pos q) q.weight) 2))
    (taxLog_pos q d)

lemma tail_bounds (q : Strip) :
    1000000 / q.b ^ 2 ≤ q.tail ∧ q.tail ≤ 1 := by
  have hb := strip_b_pos q
  have h1C : (1 : ℝ) < 1 + q.C := by linarith only [q.clip]
  constructor
  · unfold Strip.tail
    rw [div_le_iff₀ (pow_pos hb 2)]
    rw [le_inv_mul_iff₀ (pow_pos (by linarith only [q.clip]) 2)]
    have hbank : 1000 * (1 + q.C) ≤ q.b := q.bank
    have hsq : (1000 * (1 + q.C)) ^ 2 ≤ q.b ^ 2 :=
      pow_le_pow_left₀ (by linarith only [q.clip]) hbank 2
    nlinarith only [hsq]
  · unfold Strip.tail
    rw [inv_le_one_iff₀]
    right
    nlinarith only [q.clip]

lemma lin_ge_tail (q : Strip) (d : Recipe) :
    q.ℓ * q.m * q.b * q.tail ≤ q.lin d := by
  have hN : (0 : ℝ) < d.N := by linarith only [d.casts]
  have htail : q.tail ≤
      q.b / (d.N : ℝ) + q.tail + Real.sqrt d.η := by
    have h1 : (0 : ℝ) ≤ q.b / (d.N : ℝ) :=
      div_nonneg (strip_b_pos q).le hN.le
    have h2 : (0 : ℝ) ≤ Real.sqrt d.η := Real.sqrt_nonneg _
    linarith only [h1, h2]
  have heq : q.lin d = q.ℓ * q.m * q.b *
      (q.b / (d.N : ℝ) + q.tail + Real.sqrt d.η) := rfl
  rw [heq]
  have hcoef : (0 : ℝ) ≤ q.ℓ * q.m * q.b :=
    mul_nonneg (mul_nonneg q.pos.le q.weight.le)
      (strip_b_pos q).le
  exact mul_le_mul_of_nonneg_left htail hcoef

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

lemma lin_ge_bank (q : Strip) (d : Recipe) :
    1000000 * q.ℓ * q.m / q.b ≤ q.lin d := by
  have hb := strip_b_pos q
  have h1 := lin_ge_tail q d
  have h2 := (tail_bounds q).1
  have hcoef : (0 : ℝ) ≤ q.ℓ * q.m * q.b :=
    mul_nonneg (mul_nonneg q.pos.le q.weight.le) hb.le
  have hmul := mul_le_mul_of_nonneg_left h2 hcoef
  have heq : q.ℓ * q.m * q.b * (1000000 / q.b ^ 2) =
      1000000 * q.ℓ * q.m / q.b := by
    field_simp [hb.ne'] <;> ring
  linarith only [h1, hmul, heq]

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

end ClosureHwBankTailLinAux

open ClosureHwBankTailLinAux in
theorem Conjectures.Bsd.ClosureHwBankTailLin :
    (∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip) (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe), 1000 < q.b ∧ 1000 * q.C < q.b ∧ 1000000 / q.b ^ 2 ≤ q.tail ∧ q.tail ≤ 1 ∧ 1000000 * q.ℓ * q.m / q.b ≤ q.lin d ∧ q.ℓ * q.m * q.b * (1000 * (1 + q.C)) / (d.N : ℝ) ≤ q.lin d ∧ q.diag d ≤ q.lin d * (q.m * (d.N : ℝ) * q.taxLog d) ∧ q.diag d ≤ q.lin d * (q.b ^ 3 * q.m * q.taxLog d / 1000000)) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), (∑ j, (L.slot j).lin L.d) ≤ L.cost ∧ 1000000 * (∑ j, (L.slot j).ℓ * (L.slot j).m / (L.slot j).b) ≤ L.cost ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ (L.d.N : ℝ) * L.cost ∧ 1000 * (∑ j, (L.slot j).m) ≤ ∑ j, (L.slot j).b * (L.slot j).m ∧ 1000 * (∑ j, (L.slot j).C * (L.slot j).m) ≤ ∑ j, (L.slot j).b * (L.slot j).m ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 → (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).m) ^ 2 ≤ L.cost * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).m * (L.slot j).b / (1000000 * (L.slot j).ℓ))) := by
  refine ⟨fun q d => ?_, ?_⟩
  · have hb := strip_b_pos q
    have hN : (0 : ℝ) < d.N := by linarith only [d.casts]
    have hdiag_eq : q.diag d =
        q.ℓ * (q.b * q.m) ^ 2 * q.taxLog d := by
      unfold Strip.diag
      ring
    refine ⟨by linarith only [q.bank, q.clip],
      by linarith only [q.bank, q.clip],
      (tail_bounds q).1, (tail_bounds q).2,
      lin_ge_bank q d, ?_, ?_, ?_⟩
    · have h1 := lin_ge_bsq q d
      have hcoef : (0 : ℝ) ≤ q.ℓ * q.m / (d.N : ℝ) :=
        div_nonneg (mul_nonneg q.pos.le q.weight.le) hN.le
      have hbank : 1000 * (1 + q.C) * q.b ≤ q.b * q.b :=
        mul_le_mul_of_nonneg_right q.bank hb.le
      have hmul := mul_le_mul_of_nonneg_left hbank hcoef
      have heq1 : q.ℓ * q.m / (d.N : ℝ) *
            (1000 * (1 + q.C) * q.b) =
          q.ℓ * q.m * q.b * (1000 * (1 + q.C)) / (d.N : ℝ) := by
        field_simp <;> ring
      have heq2 : q.ℓ * q.m / (d.N : ℝ) * (q.b * q.b) =
          q.ℓ * q.b ^ 2 * q.m / (d.N : ℝ) := by
        field_simp <;> ring
      linarith only [h1, hmul, heq1, heq2]
    · have h1 := lin_ge_bsq q d
      have hcoef : (0 : ℝ) ≤ q.m * (d.N : ℝ) * q.taxLog d :=
        mul_nonneg (mul_nonneg q.weight.le hN.le)
          (taxLog_pos q d).le
      have hmul := mul_le_mul_of_nonneg_left h1 hcoef
      have heq : q.m * (d.N : ℝ) * q.taxLog d *
            (q.ℓ * q.b ^ 2 * q.m / (d.N : ℝ)) =
          q.diag d := by
        rw [hdiag_eq]
        field_simp [hN.ne'] <;> ring
      have heq2 : q.lin d * (q.m * (d.N : ℝ) * q.taxLog d) =
          q.m * (d.N : ℝ) * q.taxLog d * q.lin d := by ring
      linarith only [hmul, heq, heq2]
    · have h1 := lin_ge_bank q d
      have hcoef : (0 : ℝ) ≤
          q.b ^ 3 * q.m * q.taxLog d / 1000000 :=
        div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hb.le 3)
          q.weight.le) (taxLog_pos q d).le) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left h1 hcoef
      have heq : q.b ^ 3 * q.m * q.taxLog d / 1000000 *
            (1000000 * q.ℓ * q.m / q.b) = q.diag d := by
        rw [hdiag_eq]
        field_simp [hb.ne'] <;> ring
      have heq2 : q.lin d *
            (q.b ^ 3 * q.m * q.taxLog d / 1000000) =
          q.b ^ 3 * q.m * q.taxLog d / 1000000 * q.lin d := by
        ring
      linarith only [hmul, heq, heq2]
  · intro I E _ _ L
    have hN : (0 : ℝ) < L.d.N := by linarith only [L.d.casts]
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
    have hlin_sum : (∑ j, (L.slot j).lin L.d) ≤ L.cost := by
      have hcost_sum : L.cost = ∑ j, (L.slot j).cost L.d := rfl
      rw [hcost_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hslot_cost j]
      have hdiag := (diag_pos (L.slot j) L.d).le
      nlinarith only [hdiag, hfee, hN.le]
    have hcost_nonneg : (0 : ℝ) ≤ L.cost :=
      le_trans (Finset.sum_nonneg fun j _ =>
        (lin_pos (L.slot j) L.d).le) hlin_sum
    refine ⟨hlin_sum, ?_, ?_, ?_, ?_, ?_⟩
    · have hterm : ∀ j : I × Bool,
          1000000 * ((L.slot j).ℓ * (L.slot j).m / (L.slot j).b) ≤
            (L.slot j).lin L.d := by
        intro j
        have h := lin_ge_bank (L.slot j) L.d
        have heq : 1000000 * ((L.slot j).ℓ * (L.slot j).m /
              (L.slot j).b) =
            1000000 * (L.slot j).ℓ * (L.slot j).m /
              (L.slot j).b := by ring
        linarith only [h, heq]
      calc 1000000 * (∑ j, (L.slot j).ℓ * (L.slot j).m /
              (L.slot j).b)
          = ∑ j, 1000000 * ((L.slot j).ℓ * (L.slot j).m /
              (L.slot j).b) := by rw [Finset.mul_sum]
        _ ≤ ∑ j, (L.slot j).lin L.d :=
            Finset.sum_le_sum fun j _ => hterm j
        _ ≤ L.cost := hlin_sum
    · have hterm : ∀ j : I × Bool,
          (L.slot j).ℓ * (L.slot j).b * (L.slot j).m ≤
            (L.d.N : ℝ) * (L.slot j).lin L.d := by
        intro j
        have h1 := lin_ge_bsq (L.slot j) L.d
        have hmul := mul_le_mul_of_nonneg_left h1 hN.le
        have heq : (L.d.N : ℝ) *
              ((L.slot j).ℓ * (L.slot j).b ^ 2 * (L.slot j).m /
                (L.d.N : ℝ)) =
            (L.slot j).ℓ * (L.slot j).b ^ 2 * (L.slot j).m := by
          field_simp [hN.ne']
        have hb1 : (1 : ℝ) ≤ (L.slot j).b := by
          have h := (L.slot j).bank
          have hc := (L.slot j).clip
          linarith only [h, hc]
        have hcoef : (0 : ℝ) ≤
            (L.slot j).ℓ * (L.slot j).b * (L.slot j).m :=
          mul_nonneg (mul_nonneg (L.slot j).pos.le
            (strip_b_pos _).le) (L.slot j).weight.le
        have hmul2 := mul_le_mul_of_nonneg_left hb1 hcoef
        nlinarith only [hmul, heq, hmul2]
      calc (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)
          ≤ ∑ j, (L.d.N : ℝ) * (L.slot j).lin L.d :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (L.d.N : ℝ) * ∑ j, (L.slot j).lin L.d := by
            rw [Finset.mul_sum]
        _ ≤ (L.d.N : ℝ) * L.cost :=
            mul_le_mul_of_nonneg_left hlin_sum hN.le
    · calc 1000 * (∑ j, (L.slot j).m)
          = ∑ j, 1000 * (L.slot j).m := by rw [Finset.mul_sum]
        _ ≤ ∑ j, (L.slot j).b * (L.slot j).m := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hb1 : (1000 : ℝ) ≤ (L.slot j).b := by
              have h := (L.slot j).bank
              have hc := (L.slot j).clip
              linarith only [h, hc]
            exact mul_le_mul_of_nonneg_right hb1
              (L.slot j).weight.le
    · calc 1000 * (∑ j, (L.slot j).C * (L.slot j).m)
          = ∑ j, 1000 * ((L.slot j).C * (L.slot j).m) := by
            rw [Finset.mul_sum]
        _ ≤ ∑ j, (L.slot j).b * (L.slot j).m := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hbC : 1000 * (L.slot j).C ≤ (L.slot j).b := by
              have h := (L.slot j).bank
              have hc := (L.slot j).clip
              linarith only [h, hc]
            have hmul := mul_le_mul_of_nonneg_right hbC
              (L.slot j).weight.le
            have heq : 1000 * ((L.slot j).C * (L.slot j).m) =
                (1000 * (L.slot j).C) * (L.slot j).m := by ring
            linarith only [hmul, heq]
    · intro δ hδpos hδ
      set SMALL : Finset (I × Bool) :=
        Finset.univ.filter (fun j => (L.slot j).ℓ < δ) with hSMALL
      have h := cauchy_price SMALL
        (fun j => (L.slot j).m)
        (fun j => (L.slot j).lin L.d)
        (fun j => (L.slot j).m * (L.slot j).b /
          (1000000 * (L.slot j).ℓ))
        (fun j _ => lin_pos (L.slot j) L.d)
        (fun j _ => by
          have hlin := lin_ge_bank (L.slot j) L.d
          have hlinpos := lin_pos (L.slot j) L.d
          have hb := strip_b_pos (L.slot j)
          rw [div_le_div_iff₀ hlinpos
            (mul_pos (by norm_num) (L.slot j).pos)]
          have hcoef : (0 : ℝ) ≤ (L.slot j).m * (L.slot j).b :=
            mul_nonneg (L.slot j).weight.le hb.le
          have hmul := mul_le_mul_of_nonneg_left hlin hcoef
          have heq : (L.slot j).m * (L.slot j).b *
                (1000000 * (L.slot j).ℓ * (L.slot j).m /
                  (L.slot j).b) =
              (L.slot j).m ^ 2 * (1000000 * (L.slot j).ℓ) := by
            field_simp [hb.ne'] <;> ring
          nlinarith only [hmul, heq])
      refine le_trans h ?_
      apply mul_le_mul_of_nonneg_right _ _
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ SMALL)
          (fun j _ _ => (lin_pos (L.slot j) L.d).le)) hlin_sum
      · refine Finset.sum_nonneg fun j _ => ?_
        exact div_nonneg (mul_nonneg (L.slot j).weight.le
          (strip_b_pos _).le)
          (mul_nonneg (by norm_num) (L.slot j).pos.le)

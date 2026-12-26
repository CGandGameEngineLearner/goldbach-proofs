import Mathlib
import Conjectures.Bsd.ClosureHwBlemishExactCostCover

/- Exact strip moments and the ell-weighted b m sum
against cover.  The moment integrand at `a = 1 / 2` is the
constant `b m exp (x / 2)` on the band, so
`moment (1 / 2) = ell b m exp (x / 2)`; at `a = -1 / 2` it
is `b m exp (x / 2) exp (-y)`, so
`moment (-1 / 2) = b m exp (-x / 2) (1 - exp (-ell))`,
comparable to `ell b m exp (-x / 2)` within a factor two.
Cauchy with the position weights `exp (x / 2)` and
`exp (-x / 2)` then gives `(sum ell b m)^2 <= 2 cover`,
and the small-slot `b m` sum is priced by
`sqrt (2 cover) sum b m / ell`, truncation factor included.
The `1 / ell` price still blows up as `ell -> 0`; the
small-slot sum is quantified, not absorbed, and uniform
Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwMomentEllBmCoverAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

lemma one_sub_exp_bounds (q : Strip) :
    q.ℓ / 2 ≤ 1 - Real.exp (-q.ℓ) ∧
      1 - Real.exp (-q.ℓ) ≤ q.ℓ := by
  constructor
  · have hexp : q.ℓ + 1 ≤ Real.exp q.ℓ := Real.add_one_le_exp q.ℓ
    have hneg : Real.exp (-q.ℓ) ≤ (q.ℓ + 1)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith only [q.pos]) hexp
    have hdiv : q.ℓ / 2 ≤ q.ℓ / (1 + q.ℓ) := by
      apply div_le_div_of_nonneg_left q.pos.le
        (by linarith only [q.pos])
      linarith only [q.short]
    have heq : (1 : ℝ) - (q.ℓ + 1)⁻¹ = q.ℓ / (1 + q.ℓ) := by
      field_simp [show q.ℓ + 1 ≠ 0 by linarith only [q.pos],
        show (1 : ℝ) + q.ℓ ≠ 0 by linarith only [q.pos]] <;> ring
    linarith only [hneg, hdiv, heq]
  · have h := Real.add_one_le_exp (-q.ℓ)
    linarith only [h]

lemma integral_exp_neg_Ioc (x ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    (∫ y in Set.Ioc x (x + ℓ), Real.exp (-y)) =
      Real.exp (-x) - Real.exp (-(x + ℓ)) := by
  have h1 : (∫ y in Set.Ioc x (x + ℓ), Real.exp (-y)) =
      ∫ y in x..(x + ℓ), Real.exp (-y) := by
    rw [intervalIntegral.integral_of_le (by linarith only [hℓ])]
  rw [h1]
  have hderiv : ∀ y ∈ Set.uIcc x (x + ℓ),
      HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-y)) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t))
        (-Real.exp (-y)) y := by
      have h := (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
      simpa [Function.comp_def] using h
    have h2 := h1.neg
    convert h2 using 1
    simp
  have hint : IntervalIntegrable (fun y => Real.exp (-y))
      MeasureTheory.volume x (x + ℓ) :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

lemma moment_half (q : Strip) :
    q.moment (1 / 2) =
      q.ℓ * q.b * q.m * Real.exp (q.x / 2) := by
  unfold Strip.moment Strip.band Strip.f Strip.bankAt
  have hcongr : (∫ y in Set.Ioc q.x (q.x + q.ℓ),
        q.m * Real.exp (q.x - y) *
          (q.b * Real.exp ((y - q.x) / 2)) *
          Real.exp (1 / 2 * y)) =
      ∫ _y in Set.Ioc q.x (q.x + q.ℓ),
        q.b * q.m * Real.exp (q.x / 2) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      fun y _ => ?_
    have hexp : Real.exp (q.x - y) *
          Real.exp ((y - q.x) / 2) * Real.exp (1 / 2 * y) =
        Real.exp (q.x / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc q.m * Real.exp (q.x - y) *
            (q.b * Real.exp ((y - q.x) / 2)) *
            Real.exp (1 / 2 * y)
        = q.b * q.m * (Real.exp (q.x - y) *
            Real.exp ((y - q.x) / 2) *
            Real.exp (1 / 2 * y)) := by ring
      _ = q.b * q.m * Real.exp (q.x / 2) := by rw [hexp]
  rw [hcongr, MeasureTheory.setIntegral_const]
  simp only [MeasureTheory.Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith only [q.pos] :
      (0:ℝ) ≤ q.x + q.ℓ - q.x), smul_eq_mul]
  have heq : q.x + q.ℓ - q.x = q.ℓ := by ring
  rw [heq]
  ring

lemma moment_neg_half (q : Strip) :
    q.moment (-1 / 2) =
      q.b * q.m * Real.exp (-q.x / 2) *
        (1 - Real.exp (-q.ℓ)) := by
  unfold Strip.moment Strip.band Strip.f Strip.bankAt
  have hcongr : (∫ y in Set.Ioc q.x (q.x + q.ℓ),
        q.m * Real.exp (q.x - y) *
          (q.b * Real.exp ((y - q.x) / 2)) *
          Real.exp (-1 / 2 * y)) =
      ∫ y in Set.Ioc q.x (q.x + q.ℓ),
        (q.b * q.m * Real.exp (q.x / 2)) * Real.exp (-y) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      fun y _ => ?_
    have hexp : Real.exp (q.x - y) *
          Real.exp ((y - q.x) / 2) * Real.exp (-1 / 2 * y) =
        Real.exp (q.x / 2) * Real.exp (-y) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc q.m * Real.exp (q.x - y) *
            (q.b * Real.exp ((y - q.x) / 2)) *
            Real.exp (-1 / 2 * y)
        = q.b * q.m * (Real.exp (q.x - y) *
            Real.exp ((y - q.x) / 2) *
            Real.exp (-1 / 2 * y)) := by ring
      _ = (q.b * q.m * Real.exp (q.x / 2)) *
            Real.exp (-y) := by rw [hexp]; ring
  rw [hcongr, MeasureTheory.integral_const_mul,
    integral_exp_neg_Ioc q.x q.ℓ q.pos.le]
  have hexp1 : Real.exp (q.x / 2) * Real.exp (-q.x) =
      Real.exp (-q.x / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp2 : Real.exp (q.x / 2) * Real.exp (-(q.x + q.ℓ)) =
      Real.exp (-q.x / 2) * Real.exp (-q.ℓ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc q.b * q.m * Real.exp (q.x / 2) *
          (Real.exp (-q.x) - Real.exp (-(q.x + q.ℓ)))
      = q.b * q.m * (Real.exp (q.x / 2) * Real.exp (-q.x) -
          Real.exp (q.x / 2) * Real.exp (-(q.x + q.ℓ))) := by ring
    _ = q.b * q.m * Real.exp (-q.x / 2) *
          (1 - Real.exp (-q.ℓ)) := by rw [hexp1, hexp2]; ring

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

end ClosureHwMomentEllBmCoverAux

open ClosureHwMomentEllBmCoverAux in
theorem Conjectures.Bsd.ClosureHwMomentEllBmCover :
    (∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip), q.moment (1 / 2) = q.ℓ * q.b * q.m * Real.exp (q.x / 2) ∧ q.moment (-1 / 2) = q.b * q.m * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ)) ∧ 1 / 2 * (q.ℓ * q.b * q.m * Real.exp (-q.x / 2)) ≤ q.moment (-1 / 2) ∧ q.moment (-1 / 2) ≤ q.ℓ * q.b * q.m * Real.exp (-q.x / 2)) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.moment (1 / 2) = ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp ((L.slot j).x / 2) ∧ L.moment (-1 / 2) = ∑ j, (L.slot j).b * (L.slot j).m * Real.exp (-(L.slot j).x / 2) * (1 - Real.exp (-(L.slot j).ℓ)) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤ 2 * L.cover ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 → (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤ 2 * L.cover ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m) ^ 2 ≤ Real.sqrt (2 * L.cover) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m / (L.slot j).ℓ) ∧ (δ * (Real.log (2 / δ) + Real.log ((L.d.N : ℝ) / L.d.η))) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m) ^ 2 ≤ (δ * (Real.log (2 / δ) + Real.log ((L.d.N : ℝ) / L.d.η))) * (Real.sqrt (2 * L.cover) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m / (L.slot j).ℓ))) := by
  refine ⟨fun q => ?_, ?_⟩
  · have hb := strip_b_pos q
    have hcoef : (0 : ℝ) ≤ q.b * q.m * Real.exp (-q.x / 2) :=
      mul_nonneg (mul_nonneg hb.le q.weight.le)
        (Real.exp_pos _).le
    obtain ⟨hlo, hhi⟩ := one_sub_exp_bounds q
    refine ⟨moment_half q, moment_neg_half q, ?_, ?_⟩
    · rw [moment_neg_half q]
      have hmul := mul_le_mul_of_nonneg_left hlo hcoef
      have heq : q.b * q.m * Real.exp (-q.x / 2) * (q.ℓ / 2) =
          1 / 2 * (q.ℓ * q.b * q.m * Real.exp (-q.x / 2)) := by
        ring
      linarith only [hmul, heq]
    · rw [moment_neg_half q]
      have hmul := mul_le_mul_of_nonneg_left hhi hcoef
      have heq : q.b * q.m * Real.exp (-q.x / 2) * q.ℓ =
          q.ℓ * q.b * q.m * Real.exp (-q.x / 2) := by ring
      linarith only [hmul, heq]
  · intro I E _ _ L
    have hmom_pos : L.moment (1 / 2) =
        ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp ((L.slot j).x / 2) := by
      unfold Layout.moment
      exact Finset.sum_congr rfl fun j _ => moment_half (L.slot j)
    have hmom_neg : L.moment (-1 / 2) =
        ∑ j, (L.slot j).b * (L.slot j).m *
          Real.exp (-(L.slot j).x / 2) *
          (1 - Real.exp (-(L.slot j).ℓ)) := by
      unfold Layout.moment
      exact Finset.sum_congr rfl fun j _ =>
        moment_neg_half (L.slot j)
    have hcover_eq : L.cover =
        L.moment (-1 / 2) * L.moment (1 / 2) := rfl
    have hterm_pos : ∀ j : I × Bool, (0 : ℝ) <
        (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp ((L.slot j).x / 2) := fun j =>
      mul_pos (mul_pos (mul_pos (L.slot j).pos
        (strip_b_pos _)) (L.slot j).weight) (Real.exp_pos _)
    have hterm_neg_nonneg : ∀ j : I × Bool, (0 : ℝ) ≤
        (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp (-(L.slot j).x / 2) := fun j =>
      mul_nonneg (mul_nonneg (mul_nonneg (L.slot j).pos.le
        (strip_b_pos _).le) (L.slot j).weight.le)
        (Real.exp_pos _).le
    have hneg_le : (∑ j, (L.slot j).ℓ * (L.slot j).b *
          (L.slot j).m * Real.exp (-(L.slot j).x / 2)) ≤
        2 * L.moment (-1 / 2) := by
      rw [hmom_neg, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hb := strip_b_pos (L.slot j)
      have hcoef : (0 : ℝ) ≤ (L.slot j).b * (L.slot j).m *
          Real.exp (-(L.slot j).x / 2) :=
        mul_nonneg (mul_nonneg hb.le (L.slot j).weight.le)
          (Real.exp_pos _).le
      have hlo := (one_sub_exp_bounds (L.slot j)).1
      have hmul := mul_le_mul_of_nonneg_left hlo hcoef
      nlinarith only [hmul]
    have hmain : ∀ s : Finset (I × Bool),
        (∑ j ∈ s, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤
          2 * L.cover := by
      intro s
      have h := cauchy_price s
        (fun j => (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)
        (fun j => (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp ((L.slot j).x / 2))
        (fun j => (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp (-(L.slot j).x / 2))
        (fun j _ => hterm_pos j)
        (fun j _ => by
          have hpos := hterm_pos j
          rw [div_le_iff₀ hpos]
          have hexp : Real.exp (-(L.slot j).x / 2) *
                Real.exp ((L.slot j).x / 2) = 1 := by
            rw [← Real.exp_add]
            have h0 : -(L.slot j).x / 2 + (L.slot j).x / 2 = 0 := by
              ring
            rw [h0]
            simp
          have heq : (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
                Real.exp (-(L.slot j).x / 2) *
              ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
                Real.exp ((L.slot j).x / 2)) =
              ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 := by
            calc (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
                    Real.exp (-(L.slot j).x / 2) *
                  ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
                    Real.exp ((L.slot j).x / 2))
                = ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 *
                    (Real.exp (-(L.slot j).x / 2) *
                      Real.exp ((L.slot j).x / 2)) := by ring
              _ = ((L.slot j).ℓ * (L.slot j).b *
                    (L.slot j).m) ^ 2 := by rw [hexp]; ring
          linarith only [heq])
      have hw_le : (∑ j ∈ s, (L.slot j).ℓ * (L.slot j).b *
            (L.slot j).m * Real.exp ((L.slot j).x / 2)) ≤
          L.moment (1 / 2) := by
        rw [hmom_pos]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ s)
          (fun j _ _ => (hterm_pos j).le)
      have hp_le : (∑ j ∈ s, (L.slot j).ℓ * (L.slot j).b *
            (L.slot j).m * Real.exp (-(L.slot j).x / 2)) ≤
          2 * L.moment (-1 / 2) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ s)
          (fun j _ _ => hterm_neg_nonneg j)) hneg_le
      have hmom_pos_nonneg : (0 : ℝ) ≤ L.moment (1 / 2) :=
        le_trans (Finset.sum_nonneg fun j _ =>
          (hterm_pos j).le) (le_of_eq hmom_pos.symm)
      have hp_nonneg : (0 : ℝ) ≤ ∑ j ∈ s, (L.slot j).ℓ *
          (L.slot j).b * (L.slot j).m *
          Real.exp (-(L.slot j).x / 2) :=
        Finset.sum_nonneg fun j _ => hterm_neg_nonneg j
      refine le_trans h ?_
      have hmul := mul_le_mul hw_le hp_le hp_nonneg
        hmom_pos_nonneg
      rw [hcover_eq]
      nlinarith only [hmul]
    have hcover_nonneg : (0 : ℝ) ≤ L.cover := by
      have h := hmain Finset.univ
      nlinarith only [h, sq_nonneg
        (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)]
    have hsum_nonneg : (0 : ℝ) ≤
        ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (L.slot j).pos.le
          (strip_b_pos _).le) (L.slot j).weight.le
    refine ⟨hmom_pos, hmom_neg, hmain Finset.univ, ?_, ?_⟩
    · exact Real.le_sqrt_of_sq_le (hmain Finset.univ)
    · intro δ hδpos hδ
      set SMALL : Finset (I × Bool) :=
        Finset.univ.filter (fun j => (L.slot j).ℓ < δ) with hSMALL
      have hsmall_main := hmain SMALL
      have hsmall_nonneg : (0 : ℝ) ≤
          ∑ j ∈ SMALL, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (L.slot j).pos.le
            (strip_b_pos _).le) (L.slot j).weight.le
      have hsmall_le_sqrt :
          (∑ j ∈ SMALL, (L.slot j).ℓ * (L.slot j).b *
            (L.slot j).m) ≤ Real.sqrt (2 * L.cover) := by
        exact Real.le_sqrt_of_sq_le hsmall_main
      have hbm_price : (∑ j ∈ SMALL, (L.slot j).b * (L.slot j).m) ^ 2 ≤
          Real.sqrt (2 * L.cover) *
            (∑ j ∈ SMALL, (L.slot j).b * (L.slot j).m /
              (L.slot j).ℓ) := by
        have h := cauchy_price SMALL
          (fun j => (L.slot j).b * (L.slot j).m)
          (fun j => (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)
          (fun j => (L.slot j).b * (L.slot j).m / (L.slot j).ℓ)
          (fun j _ => mul_pos (mul_pos (L.slot j).pos
            (strip_b_pos _)) (L.slot j).weight)
          (fun j _ => by
            have hpos : (0 : ℝ) < (L.slot j).ℓ * (L.slot j).b *
                (L.slot j).m :=
              mul_pos (mul_pos (L.slot j).pos
                (strip_b_pos _)) (L.slot j).weight
            rw [div_le_iff₀ hpos]
            have heq : (L.slot j).b * (L.slot j).m / (L.slot j).ℓ *
                  ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m) =
                ((L.slot j).b * (L.slot j).m) ^ 2 := by
              field_simp [(L.slot j).pos.ne'] <;> ring
            linarith only [heq])
        refine le_trans h ?_
        apply mul_le_mul_of_nonneg_right hsmall_le_sqrt
        refine Finset.sum_nonneg fun j _ => ?_
        exact div_nonneg (mul_nonneg (strip_b_pos _).le
          (L.slot j).weight.le) (L.slot j).pos.le
      refine ⟨hsmall_main, hbm_price, ?_⟩
      have htrunc_nonneg : (0 : ℝ) ≤
          δ * (Real.log (2 / δ) +
            Real.log ((L.d.N : ℝ) / L.d.η)) := by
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
      exact mul_le_mul_of_nonneg_left hbm_price htrunc_nonneg

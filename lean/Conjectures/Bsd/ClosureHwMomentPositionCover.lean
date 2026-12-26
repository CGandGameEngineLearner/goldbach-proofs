import Mathlib
import Conjectures.Bsd.ClosureHwMomentEllBmCover

/- Position-weighted moments at general exponent.
For a in [-1 / 2, 1 / 2] the moment integrand of a strip
is b m exp (a x) exp ((a - 1 / 2) (y - x)) on the band,
and the second factor lies between exp (-1) and 1 there,
so moment a is comparable to ell b m exp (a x) within a
factor three, and likewise at -a.  Summing over slots,
the position-weighted ell b m sums are comparable to
the layout moments, Cauchy with the weights exp (a x)
and exp (-a x) gives (sum ell b m) ^ 2 at most
9 moment a moment (-a), at a = 0 the moment is
comparable to sum ell b m itself, and the small-slot
b m sum is priced by 3 sqrt (moment a moment (-a))
times the sum of b m / ell.  The 1 / ell price still
blows up as ell -> 0; the small-slot sum is quantified,
not absorbed, and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwMomentPositionCoverAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

lemma exp_neg_one_ge : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
  have h1 : Real.exp 1 ≤ 3 := by
    have h := Real.exp_one_lt_d9
    linarith only [h]
  rw [Real.exp_neg, show (1 : ℝ) / 3 = (3 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (Real.exp_pos 1) h1

lemma moment_bounds (q : Strip) (a : ℝ)
    (ha1 : -1 / 2 ≤ a) (ha2 : a ≤ 1 / 2) :
    1 / 3 * (q.ℓ * q.b * q.m * Real.exp (a * q.x)) ≤ q.moment a ∧
      q.moment a ≤ q.ℓ * q.b * q.m * Real.exp (a * q.x) := by
  have hcoef : (0 : ℝ) ≤ q.b * q.m * Real.exp (a * q.x) :=
    mul_nonneg (mul_nonneg (strip_b_pos q).le q.weight.le)
      (Real.exp_pos _).le
  have hInt : q.moment a =
      (q.b * q.m * Real.exp (a * q.x)) *
        ∫ y in q.x..(q.x + q.ℓ),
          Real.exp ((a - 1 / 2) * (y - q.x)) := by
    unfold Strip.moment Strip.band Strip.f Strip.bankAt
    rw [intervalIntegral.integral_of_le (by linarith only [q.pos])]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      fun y _ => ?_
    have hexp : Real.exp (q.x - y) *
          Real.exp ((y - q.x) / 2) * Real.exp (a * y) =
        Real.exp (a * q.x) *
          Real.exp ((a - 1 / 2) * (y - q.x)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc q.m * Real.exp (q.x - y) *
            (q.b * Real.exp ((y - q.x) / 2)) * Real.exp (a * y)
        = q.b * q.m * (Real.exp (q.x - y) *
            Real.exp ((y - q.x) / 2) * Real.exp (a * y)) := by ring
      _ = (q.b * q.m * Real.exp (a * q.x)) *
            Real.exp ((a - 1 / 2) * (y - q.x)) := by
          rw [hexp]; ring
  have hfactor : ∀ y ∈ Set.Ioc q.x (q.x + q.ℓ),
      (1 : ℝ) / 3 ≤ Real.exp ((a - 1 / 2) * (y - q.x)) ∧
        Real.exp ((a - 1 / 2) * (y - q.x)) ≤ 1 := by
    intro y hy
    have hy1 : (0 : ℝ) ≤ y - q.x := by linarith only [hy.1]
    have hy2 : y - q.x ≤ 1 := by
      have hℓ1 : q.ℓ ≤ 1 := by linarith only [q.short]
      linarith only [hy.2, hℓ1]
    have hexp_le : (a - 1 / 2) * (y - q.x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [ha2]) hy1
    have hexp_ge : (-1 : ℝ) ≤ (a - 1 / 2) * (y - q.x) := by
      have h1 : (1 / 2 - a) * (y - q.x) ≤ 1 * 1 :=
        mul_le_mul (by linarith only [ha1]) hy2 hy1 (by norm_num)
      nlinarith only [h1]
    constructor
    · exact le_trans exp_neg_one_ge (Real.exp_le_exp.mpr hexp_ge)
    · have h := Real.exp_le_exp.mpr hexp_le
      simpa using h
  have hint : IntervalIntegrable
      (fun y => Real.exp ((a - 1 / 2) * (y - q.x)))
      MeasureTheory.volume q.x (q.x + q.ℓ) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))
      ).intervalIntegrable _ _
  have hIoc : (∫ y in q.x..(q.x + q.ℓ),
        Real.exp ((a - 1 / 2) * (y - q.x))) =
      ∫ y in Set.Ioc q.x (q.x + q.ℓ),
        Real.exp ((a - 1 / 2) * (y - q.x)) :=
    intervalIntegral.integral_of_le (by linarith only [q.pos])
  have hintIoc : MeasureTheory.IntegrableOn
      (fun y => Real.exp ((a - 1 / 2) * (y - q.x)))
      (Set.Ioc q.x (q.x + q.ℓ)) MeasureTheory.volume :=
    hint.1
  have hInt_lo : q.ℓ * (1 / 3) ≤
      ∫ y in q.x..(q.x + q.ℓ),
        Real.exp ((a - 1 / 2) * (y - q.x)) := by
    rw [hIoc]
    have h := MeasureTheory.setIntegral_mono_on
      (intervalIntegrable_const.1)
      hintIoc measurableSet_Ioc (fun y hy => (hfactor y hy).1)
    have hconst : (∫ _y in Set.Ioc q.x (q.x + q.ℓ), (1 : ℝ) / 3) =
        q.ℓ * (1 / 3) := by
      rw [MeasureTheory.setIntegral_const]
      simp only [MeasureTheory.Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith only [q.pos] :
          (0 : ℝ) ≤ q.x + q.ℓ - q.x), smul_eq_mul]
      ring
    linarith only [h, hconst]
  have hInt_hi : (∫ y in q.x..(q.x + q.ℓ),
        Real.exp ((a - 1 / 2) * (y - q.x))) ≤ q.ℓ * 1 := by
    rw [hIoc]
    have h := MeasureTheory.setIntegral_mono_on
      hintIoc
      (intervalIntegrable_const.1) measurableSet_Ioc
      (fun y hy => (hfactor y hy).2)
    have hconst : (∫ _y in Set.Ioc q.x (q.x + q.ℓ), (1 : ℝ)) =
        q.ℓ * 1 := by
      rw [MeasureTheory.setIntegral_const]
      simp only [MeasureTheory.Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith only [q.pos] :
          (0 : ℝ) ≤ q.x + q.ℓ - q.x), smul_eq_mul]
      ring
    linarith only [h, hconst]
  constructor
  · rw [hInt]
    have hmul := mul_le_mul_of_nonneg_left hInt_lo hcoef
    nlinarith only [hmul]
  · rw [hInt]
    have hmul := mul_le_mul_of_nonneg_left hInt_hi hcoef
    nlinarith only [hmul]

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

end ClosureHwMomentPositionCoverAux

open ClosureHwMomentPositionCoverAux in
theorem Conjectures.Bsd.ClosureHwMomentPositionCover :
    (∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip), ∀ a : ℝ, -1 / 2 ≤ a → a ≤ 1 / 2 → 1 / 3 * (q.ℓ * q.b * q.m * Real.exp (a * q.x)) ≤ q.moment a ∧ q.moment a ≤ q.ℓ * q.b * q.m * Real.exp (a * q.x) ∧ 1 / 3 * (q.ℓ * q.b * q.m * Real.exp (-(a * q.x))) ≤ q.moment (-a) ∧ q.moment (-a) ≤ q.ℓ * q.b * q.m * Real.exp (-(a * q.x))) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), ∀ a : ℝ, -1 / 2 ≤ a → a ≤ 1 / 2 → L.moment a ≤ ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp (a * (L.slot j).x) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp (a * (L.slot j).x)) ≤ 3 * L.moment a ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤ 9 * (L.moment a * L.moment (-a)) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ 3 * Real.sqrt (L.moment a * L.moment (-a)) ∧ (1 / 3 * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ L.moment 0 ∧ L.moment 0 ≤ ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 → (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m) ^ 2 ≤ (3 * Real.sqrt (L.moment a * L.moment (-a))) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m / (L.slot j).ℓ)) := by
  refine ⟨fun q a ha1 ha2 => ?_, ?_⟩
  · have h1 := moment_bounds q a ha1 ha2
    have h2 := moment_bounds q (-a) (by linarith only [ha2])
      (by linarith only [ha1])
    have heq : -a * q.x = -(a * q.x) := by ring
    rw [heq] at h2
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  · intro I E _ _ L a ha1 ha2
    have hterm_nonneg : ∀ (c : ℝ) (j : I × Bool), (0 : ℝ) ≤
        (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp (c * (L.slot j).x) := fun c j =>
      mul_nonneg (mul_nonneg (mul_nonneg (L.slot j).pos.le
        (strip_b_pos _).le) (L.slot j).weight.le) (Real.exp_pos _).le
    have hmom_le : ∀ c : ℝ, -1 / 2 ≤ c → c ≤ 1 / 2 →
        L.moment c ≤ ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp (c * (L.slot j).x) := by
      intro c hc1 hc2
      unfold Layout.moment
      exact Finset.sum_le_sum fun j _ =>
        (moment_bounds (L.slot j) c hc1 hc2).2
    have hsum_le : ∀ c : ℝ, -1 / 2 ≤ c → c ≤ 1 / 2 →
        (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp (c * (L.slot j).x)) ≤ 3 * L.moment c := by
      intro c hc1 hc2
      have h : (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
            Real.exp (c * (L.slot j).x)) ≤
          ∑ j, 3 * (L.slot j).moment c := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hb := (moment_bounds (L.slot j) c hc1 hc2).1
        nlinarith only [hb]
      have heq : (∑ j, 3 * (L.slot j).moment c) = 3 * L.moment c := by
        unfold Layout.moment
        rw [Finset.mul_sum]
      linarith only [h, heq]
    have hmom_nonneg : ∀ c : ℝ, -1 / 2 ≤ c → c ≤ 1 / 2 →
        (0 : ℝ) ≤ L.moment c := by
      intro c hc1 hc2
      have h1 := hsum_le c hc1 hc2
      have h2 : (0 : ℝ) ≤ ∑ j, (L.slot j).ℓ * (L.slot j).b *
          (L.slot j).m * Real.exp (c * (L.slot j).x) :=
        Finset.sum_nonneg fun j _ => hterm_nonneg c j
      linarith only [h1, h2]
    have hmain : (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤
        9 * (L.moment a * L.moment (-a)) := by
      have h := cauchy_price Finset.univ
        (fun j => (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)
        (fun j => (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp (a * (L.slot j).x))
        (fun j => (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp (-(a * (L.slot j).x)))
        (fun j _ => mul_pos (mul_pos (mul_pos (L.slot j).pos
          (strip_b_pos _)) (L.slot j).weight) (Real.exp_pos _))
        (fun j _ => by
          have hpos : (0 : ℝ) < (L.slot j).ℓ * (L.slot j).b *
              (L.slot j).m * Real.exp (a * (L.slot j).x) :=
            mul_pos (mul_pos (mul_pos (L.slot j).pos
              (strip_b_pos _)) (L.slot j).weight) (Real.exp_pos _)
          rw [div_le_iff₀ hpos]
          have hexp : Real.exp (-(a * (L.slot j).x)) *
                Real.exp (a * (L.slot j).x) = 1 := by
            rw [← Real.exp_add]
            simp
          have heq : (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
                Real.exp (-(a * (L.slot j).x)) *
              ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
                Real.exp (a * (L.slot j).x)) =
              ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 := by
            calc (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
                    Real.exp (-(a * (L.slot j).x)) *
                  ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
                    Real.exp (a * (L.slot j).x))
                = ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 *
                    (Real.exp (-(a * (L.slot j).x)) *
                      Real.exp (a * (L.slot j).x)) := by ring
              _ = ((L.slot j).ℓ * (L.slot j).b *
                    (L.slot j).m) ^ 2 := by rw [hexp]; ring
          linarith only [heq])
      have hw_le := hsum_le a ha1 ha2
      have hp_le : (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
            Real.exp (-(a * (L.slot j).x))) ≤ 3 * L.moment (-a) := by
        have h2 := hsum_le (-a) (by linarith only [ha2])
          (by linarith only [ha1])
        have heq : ∀ j : I × Bool, -a * (L.slot j).x =
            -(a * (L.slot j).x) := fun j => by ring
        simp only [heq] at h2
        exact h2
      have hw_nonneg : (0 : ℝ) ≤ ∑ j, (L.slot j).ℓ * (L.slot j).b *
          (L.slot j).m * Real.exp (a * (L.slot j).x) :=
        Finset.sum_nonneg fun j _ => hterm_nonneg a j
      have hp_nonneg : (0 : ℝ) ≤ ∑ j, (L.slot j).ℓ * (L.slot j).b *
          (L.slot j).m * Real.exp (-(a * (L.slot j).x)) :=
        Finset.sum_nonneg fun j _ => by
          have h2 := hterm_nonneg (-a) j
          have heq : -a * (L.slot j).x = -(a * (L.slot j).x) := by ring
          rw [heq] at h2
          exact h2
      have hmom_a := hmom_nonneg a ha1 ha2
      have hmom_na := hmom_nonneg (-a) (by linarith only [ha2])
        (by linarith only [ha1])
      have hmul := mul_le_mul hw_le hp_le hp_nonneg
        (by linarith only [hmom_a] : (0 : ℝ) ≤ 3 * L.moment a)
      nlinarith only [h, hmul]
    have hsum_nonneg : (0 : ℝ) ≤
        ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (L.slot j).pos.le
          (strip_b_pos _).le) (L.slot j).weight.le
    have hprod_nonneg : (0 : ℝ) ≤ L.moment a * L.moment (-a) :=
      mul_nonneg (hmom_nonneg a ha1 ha2)
        (hmom_nonneg (-a) (by linarith only [ha2])
          (by linarith only [ha1]))
    have hsqrt_le : (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤
        3 * Real.sqrt (L.moment a * L.moment (-a)) := by
      have h := Real.le_sqrt_of_sq_le (x :=
        ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)
        (y := 9 * (L.moment a * L.moment (-a))) hmain
      have heq : Real.sqrt (9 * (L.moment a * L.moment (-a))) =
          3 * Real.sqrt (L.moment a * L.moment (-a)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]
        have h9 : Real.sqrt (9 : ℝ) = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num)
        rw [h9]
      linarith only [h, heq]
    refine ⟨hmom_le a ha1 ha2, hsum_le a ha1 ha2, hmain, hsqrt_le,
      ?_, ?_⟩
    · have h1 := hmom_le 0 (by norm_num) (by norm_num)
      have h2 := hsum_le 0 (by norm_num) (by norm_num)
      simp only [zero_mul, Real.exp_zero, mul_one] at h1 h2
      constructor <;> linarith only [h1, h2]
    · intro δ hδpos hδ
      set SMALL : Finset (I × Bool) :=
        Finset.univ.filter (fun j => (L.slot j).ℓ < δ) with hSMALL
      have hsmall_le : (∑ j ∈ SMALL, (L.slot j).ℓ * (L.slot j).b *
            (L.slot j).m) ≤ 3 * Real.sqrt (L.moment a * L.moment (-a)) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ SMALL) (fun j _ _ =>
            mul_nonneg (mul_nonneg (L.slot j).pos.le
              (strip_b_pos _).le) (L.slot j).weight.le)) hsqrt_le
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
      apply mul_le_mul_of_nonneg_right hsmall_le
      refine Finset.sum_nonneg fun j _ => ?_
      exact div_nonneg (mul_nonneg (strip_b_pos _).le
        (L.slot j).weight.le) (L.slot j).pos.le
